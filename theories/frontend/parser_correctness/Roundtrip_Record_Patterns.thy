theory Roundtrip_Record_Patterns
  imports Roundtrip_Record_Pattern_Reader
begin

context begin

private lemma scan_record_pattern_colon:
  assumes first: "\<not> lx_space c"
  shows "lx_scan (Suc (Suc n)) (CHR '':'' # CHR '' '' # c # cs) a st =
      lx_scan n (c # cs) (ty_sym '':'' # a) st"
proof -
  have colon: "lx_scan (Suc (Suc n)) (CHR '':'' # CHR '' '' # c # cs) a st =
      lx_scan (Suc n) (CHR '' '' # c # cs) (ty_sym '':'' # a) st"
    by (subst lx_scan.simps; simp add: lx_next_def lx_punctuation_def lx_space_def lx_name_start_def
      lx_digit_def lx_delim_def spelling_view_def Let_def ty_sym_def del: lx_scan.simps)
  show ?thesis by (rule trans[OF colon scan_space[OF first]])
qed

lemma scan_printed_pattern_field:
  assumes name: "printed_identifier s"
    and first: "child = c # cs" "\<not> lx_space c"
    and pattern: "scans_as steps child tokens"
  shows "scans_as (3 + steps) (s @ '': '' @ child) (Atom NameTok s # ty_sym '':'' # tokens)"
  unfolding scans_as_def
proof (intro allI impI)
  fix n :: nat and b :: char and rest :: string and a :: "lexeme list"
    and st :: "(delim \<times> lexeme list) list"
  assume boundary: "b = CHR '' '' \<or> b = CHR '')'' \<or> b = CHR '';'' \<or> b = CHR '','' \<or> b = CHR '']''"
  let ?budget = "steps + n"
  let ?tail = "b # rest"
  let ?name = "Atom NameTok s # a"
  let ?acc = "ty_sym '':'' # ?name"
  have prefix: "lx_scan (Suc (Suc (Suc ?budget))) (s @ '': '' @ child @ ?tail) a st =
     lx_scan (Suc (Suc ?budget)) ('': '' @ child @ ?tail) ?name st"
     using scan_printed_identifier_at_separator[OF name, of "CHR '':''" "Suc (Suc ?budget)"
       "CHR '' '' # child @ ?tail" a st]
     by (simp only: append_Cons append_Nil append_assoc simp_thms)
  have colon: "lx_scan (Suc (Suc ?budget)) ('': '' @ child @ ?tail) ?name st =
      lx_scan ?budget (child @ ?tail) ?acc st"
    unfolding first(1) by (simp only: append_Cons append_Nil scan_record_pattern_colon[OF first(2)])
  have cost: "3 + steps + n = Suc (Suc (Suc ?budget))" by simp
  show "lx_scan (3 + steps + n) ((s @ '': '' @ child) @ ?tail) a st =
      lx_scan n ?tail (rev (Atom NameTok s # ty_sym '':'' # tokens) @ a) st"
    using trans[OF prefix trans[OF colon scans[OF pattern boundary, of n rest ?acc st]]]
    by (simp only: cost append_assoc append_Cons append_Nil rev.simps)
qed

lemma scan_pattern_record_rest:
  "scans_as 1 ''..'' [ty_sym ''..'']"
  unfolding scans_as_def
proof (intro allI impI)
  fix n :: nat and c :: char and s :: string and a :: "lexeme list"
    and st :: "(delim \<times> lexeme list) list"
  assume boundary: "c = CHR '' '' \<or> c = CHR '')'' \<or> c = CHR '';'' \<or> c = CHR '','' \<or> c = CHR '']''"
  then have "c \<noteq> CHR ''=''" "c \<noteq> CHR ''.''" by auto
  then show "lx_scan (1 + n) (''..'' @ c # s) a st = lx_scan n (c # s) (rev [ty_sym ''..''] @ a) st"
    by (subst lx_scan.simps; simp add: lx_next_def lx_punctuation_def lx_space_def lx_name_start_def lx_digit_def
         lx_delim_def spelling_view_def Let_def ty_sym_def del: lx_scan.simps)
qed

datatype printed_record_pattern_part =
    RecordPatternField string sym_id match_rendered_pattern
  | RecordPatternRest

fun record_part_text where
  "record_part_text (RecordPatternField s i f) = s @ '': '' @ match_pattern_text f"
| "record_part_text RecordPatternRest = ''..''"

fun record_part_tokens where
  "record_part_tokens (RecordPatternField s i f) = Atom NameTok s # ty_sym '':'' # match_pattern_tokens f"
| "record_part_tokens RecordPatternRest = [ty_sym ''..'']"

fun record_part_steps where
  "record_part_steps (RecordPatternField s i f) = 3 + match_pattern_steps f"
| "record_part_steps RecordPatternRest = 1"

fun record_field_valid where
  "record_field_valid tab (RecordPatternField s i f) =
      (printed_identifier s \<and> decl_name s \<and> symbol tab s = Some i \<and>
         match_rendered_pattern_valid tab f \<and> comma_pattern_piece f)"
| "record_field_valid tab RecordPatternRest = False"

fun record_field_ast where
  "record_field_ast (RecordPatternField s i f) = Some (i,match_pattern_ast f)"
| "record_field_ast RecordPatternRest = None"

lemma record_part_lexed:
  assumes valid: "record_field_valid tab f \<or> f = RecordPatternRest"
  shows "scans_as (record_part_steps f) (record_part_text f) (record_part_tokens f)"
proof (cases f)
  case (RecordPatternField s i p)
  have name: "printed_identifier s" and p: "match_rendered_pattern_valid tab p"
    using valid unfolding RecordPatternField by simp_all
  obtain c cs where start: "match_pattern_text p = c # cs" "\<not> lx_space c"
    and scan: "scans_as (match_pattern_steps p) (match_pattern_text p) (match_pattern_tokens p)"
    using p unfolding match_rendered_pattern_valid_def by blast
  show ?thesis unfolding RecordPatternField record_part_steps.simps record_part_text.simps record_part_tokens.simps
    by (rule scan_printed_pattern_field[OF name start scan])
next
  case RecordPatternRest
  show ?thesis unfolding RecordPatternRest record_part_steps.simps record_part_text.simps record_part_tokens.simps
    by (rule scan_pattern_record_rest)
qed

lemma record_part_first:
  assumes valid: "record_field_valid tab f \<or> f = RecordPatternRest"
  shows "\<exists>c cs. record_part_text f = c # cs \<and> \<not> lx_space c"
proof (cases f)
  case (RecordPatternField s i p)
  have "printed_identifier s" using valid unfolding RecordPatternField by simp
  then obtain c cs where "s = c # cs" "\<not> lx_space c"
    by (cases s; auto simp: printed_identifier_def simple_identifier_def lx_name_start_def lx_space_def)
  then show ?thesis by (simp add: RecordPatternField)
next
  case RecordPatternRest
  then show ?thesis by (simp add: lx_space_def)
qed

lemma record_part_piece:
  assumes valid: "record_field_valid tab f \<or> f = RecordPatternRest"
  shows "piece_valid_before (CHR '' '') record_part_steps record_part_text record_part_tokens f"
proof -
  have "lexes_piece_before (CHR '' '') (record_part_steps f) (record_part_text f) (record_part_tokens f)"
    unfolding lexes_piece_before_def by (intro allI impI; rule scans[OF record_part_lexed[OF valid]]; blast)
  then show ?thesis unfolding piece_valid_before_def using record_part_first[OF valid] by blast
qed

lemma read_record_field_form:
  assumes valid: "record_field_valid tab f" and enough: "2 * weight (record_part_tokens f) + 1 \<le> n"
  shows "read_record_pattern_field tab (read_pattern n tab) (record_part_tokens f) = record_field_ast f"
proof (cases f)
  case (RecordPatternField s i p)
  have name: "decl_name s" "symbol tab s = Some i" and p: "match_rendered_pattern_valid tab p"
    using valid unfolding RecordPatternField by simp_all
  have fuel: "2 * weight (match_pattern_tokens p) + 1 \<le> n"
    using enough unfolding RecordPatternField record_part_tokens.simps by (simp add: ty_sym_def)
  have read: "read_pattern n tab (match_pattern_tokens p) = Some (match_pattern_ast p)"
    using p fuel unfolding match_rendered_pattern_valid_def by blast
  show ?thesis unfolding RecordPatternField record_part_tokens.simps record_field_ast.simps
    by (rule read_printed_record_pattern_field[OF name read])
qed (use valid in simp)

abbreviation field_parts where
  "field_parts fs rest \<equiv> fs @ (if rest then [RecordPatternRest] else [])"

abbreviation field_chunks where
  "field_chunks fs rest \<equiv> map record_part_tokens (field_parts fs rest)"

abbreviation field_body_tokens where
  "field_body_tokens fs rest \<equiv> join_tokens (ty_sym '','') (field_chunks fs rest)"

abbreviation field_body_text where
  "field_body_text fs rest \<equiv> comma_join (map record_part_text (field_parts fs rest))"

abbreviation field_body_steps where
  "field_body_steps fs rest \<equiv> comma_list_steps record_part_steps (field_parts fs rest)"

lemma scanned_record_pattern_body:
  assumes fields: "list_all (record_field_valid tab) fs"
  shows "scans_closed_piece (if field_body_text fs rest = [] then 2 else field_body_steps fs rest + 4)
          (braces (field_body_text fs rest)) [Group Curly (field_body_tokens fs rest)]"
proof -
  let ?forms = "field_parts fs rest"
  let ?text = "field_body_text fs rest"
  let ?toks = "field_body_tokens fs rest"
  let ?steps = "field_body_steps fs rest"
  have shapes: "list_all (\<lambda>f. record_field_valid tab f \<or> f = RecordPatternRest) ?forms"
    using fields by (cases rest; auto simp: list_all_iff)
  then have pieces: "list_all (piece_valid_before (CHR '' '') record_part_steps record_part_text record_part_tokens) ?forms"
    unfolding list_all_iff using record_part_piece by blast
  have empty: "?text = [] \<Longrightarrow> ?toks = []"
  proof -
    assume empty: "?text = []"
    show ?thesis
    proof (cases ?forms)
      case Nil
      then show ?thesis by simp
    next
      case (Cons f more)
      have first: "record_field_valid tab f \<or> f = RecordPatternRest" using shapes unfolding Cons by simp
      obtain c cs where "record_part_text f = c # cs" using record_part_first[OF first] by blast
      then show ?thesis using empty unfolding Cons by (cases more; simp add: comma_join_def)
    qed
  qed
  have start: "?text \<noteq> [] \<Longrightarrow> \<exists>c cs. ?text = c # cs \<and> \<not> lx_space c"
  proof -
    assume nonempty: "?text \<noteq> []"
    obtain f more where list: "?forms = f # more" using nonempty by (cases ?forms; auto simp: comma_join_def)
    have f: "record_field_valid tab f \<or> f = RecordPatternRest" using shapes unfolding list by simp
    obtain c cs where rendered: "record_part_text f = c # cs" "\<not> lx_space c"
      using record_part_first[OF f] by blast
    show ?thesis using rendered unfolding list by (cases more; simp add: comma_join_def)
  qed
  show ?thesis unfolding scans_closed_piece_def
  proof (intro allI)
    fix n :: nat and c :: char and s :: string and a :: "lexeme list"
      and st :: "(delim \<times> lexeme list) list"
    show "lx_scan ((if ?text = [] then 2 else ?steps + 4) + n) (braces ?text @ c # s) a st =
       lx_scan n (c # s) (rev [Group Curly ?toks] @ a) st"
      using scan_braced_items[OF empty start scan_comma_list_before[OF pieces], of n "c # s" a st] by simp
  qed
qed

lemma record_field_chunk:
  assumes field: "record_field_valid tab f \<or> f = RecordPatternRest"
  shows "record_part_tokens f \<noteq> [] \<and> opaque_angle_chunk (ty_sym '','') 0 (record_part_tokens f)"
proof (cases f)
  case (RecordPatternField s i p)
  have child: "opaque_angle_chunk (ty_sym '','') 0 (match_pattern_tokens p)"
  proof -
    have "comma_pattern_piece p" using field unfolding RecordPatternField by simp
    then show ?thesis unfolding comma_pattern_piece_def by blast
  qed
  have prefix: "opaque_angle_chunk (ty_sym '','') 0 [Atom NameTok s,ty_sym '':'']"
    by (rule flat_chunk_angle_opaque; simp add: flat_chunk_def ty_sym_def)
  have "opaque_angle_chunk (ty_sym '','') 0 ([Atom NameTok s,ty_sym '':''] @ match_pattern_tokens p)"
    by (rule opaque_angle_chunk_append[OF prefix child])
  then show ?thesis unfolding RecordPatternField by simp
next
  case RecordPatternRest
  have "opaque_angle_chunk (ty_sym '','') 0 [ty_sym ''..'']"
    by (rule flat_chunk_angle_opaque; simp add: flat_chunk_def ty_sym_def)
  then show ?thesis unfolding RecordPatternRest by simp
qed

lemma record_body_csv:
  assumes fields: "list_all (record_field_valid tab) fs"
  shows "ty_csv (field_body_tokens fs rest) = field_chunks fs rest"
proof -
  have parts: "list_all (\<lambda>f. record_field_valid tab f \<or> f = RecordPatternRest) (field_parts fs rest)"
    using fields by (cases rest; auto simp: list_all_iff)
  have valid: "list_all (\<lambda>ts. ts \<noteq> [] \<and> opaque_angle_chunk (ty_sym '','') 0 ts) (field_chunks fs rest)"
    unfolding list_all_iff
  proof (intro ballI)
    fix ts
    assume member: "ts \<in> set (field_chunks fs rest)"
    have image: "ts \<in> record_part_tokens ` set (field_parts fs rest)" using member by (simp only: set_map)
    from image obtain f where f: "f \<in> set (field_parts fs rest)" and ts: "ts = record_part_tokens f" by blast
    have "record_field_valid tab f \<or> f = RecordPatternRest" using parts f by (simp add: list_all_iff)
    then show "ts \<noteq> [] \<and> opaque_angle_chunk (ty_sym '','') 0 ts" unfolding ts by (rule record_field_chunk)
  qed
  show ?thesis by (rule csv_of_angle_chunks[OF valid])
qed

lemma record_body_rest:
  assumes fields: "list_all (record_field_valid tab) fs"
  shows "rest = (ty_csv (field_body_tokens fs rest) \<noteq> [] \<and>
       last (ty_csv (field_body_tokens fs rest)) = [ty_sym ''..''])"
proof (cases rest)
  case True
  then show ?thesis using record_body_csv[OF fields, of rest] by simp
next
  case False
  have no_rest: "record_part_tokens f \<noteq> [ty_sym ''..'']" if "f \<in> set fs" for f
    using fields that by (cases f; auto simp: list_all_iff ty_sym_def)
  have absent: "[ty_sym ''..''] \<notin> set (map record_part_tokens fs)"
  proof
    assume "[ty_sym ''..''] \<in> set (map record_part_tokens fs)"
    then obtain f where f: "f \<in> set fs" and eq: "record_part_tokens f = [ty_sym ''..'']" by auto
    show False using no_rest[OF f] eq by contradiction
  qed
  have "map record_part_tokens fs = [] \<or> last (map record_part_tokens fs) \<noteq> [ty_sym ''..'']"
  proof (cases "map record_part_tokens fs = []")
    case False
    have "last (map record_part_tokens fs) \<noteq> [ty_sym ''..'']"
      using last_in_set[OF False] absent by (intro notI; simp_all)
    then show ?thesis by simp
  qed simp
  then show ?thesis unfolding record_body_csv[OF fields] False by simp
qed

lemma read_record_body_fields:
  assumes fields: "list_all (record_field_valid tab) fs"
    and enough: "2 * weight (field_body_tokens fs rest) + 1 \<le> n"
  shows "ty_map_options (read_record_pattern_field tab (read_pattern n tab))
        (if rest then butlast (ty_csv (field_body_tokens fs rest)) else ty_csv (field_body_tokens fs rest)) =
      Some (map (the \<circ> record_field_ast) fs)"
proof -
  have chunks: "(if rest then butlast (ty_csv (field_body_tokens fs rest)) else ty_csv (field_body_tokens fs rest)) =
        map record_part_tokens fs"
    unfolding record_body_csv[OF fields] by (cases rest; simp)
  have read: "read_record_pattern_field tab (read_pattern n tab) (record_part_tokens f) =
      Some ((the \<circ> record_field_ast) f)" if f: "f \<in> set fs" for f
  proof -
    have valid: "record_field_valid tab f" using fields that unfolding list_all_iff by blast
    have member: "record_part_tokens f \<in> set (field_chunks fs rest)" using f by auto
    have fuel: "2 * weight (record_part_tokens f) + 1 \<le> n"
      using weight_join_contains[OF member, of "ty_sym '',''"] enough by arith
    show ?thesis using read_record_field_form[OF valid fuel] valid by (cases f; simp)
  qed
  show ?thesis unfolding chunks
    by (rule read_complete_list[where encode=record_part_tokens and expected="the \<circ> record_field_ast"]; simp add: list_all_iff read)
qed

definition printed_record_pattern :: "(string \<times> sym_id) list \<Rightarrow> printed_record_pattern_part list \<Rightarrow>
    bool \<Rightarrow> match_rendered_pattern" where
  "printed_record_pattern ns fs rest =
    \<lparr>match_pattern_ast = PStruct (source_path (map snd ns)) (map (the \<circ> record_field_ast) fs) rest,
     match_pattern_text = text_join ''::'' (map fst ns) @ '' '' @ braces (field_body_text fs rest),
     match_pattern_tokens = written_path_tokens ns @ [Group Curly (field_body_tokens fs rest)],
     match_pattern_steps = relative_path_steps ns + 1 +
       (if field_body_text fs rest = [] then 2 else field_body_steps fs rest + 4)\<rparr>"

private lemma record_body_print:
  assumes fields: "list_all (record_field_valid tab) fs"
  shows "field_body_text fs rest =
      comma_join (map (\<lambda>(i,p). name_text tab i @ '': '' @ pattern_text_in tab False p)
        (map (the \<circ> record_field_ast) fs) @ (if rest then [''..''] else []))"
proof -
  have item: "record_part_text f =
    (case (the \<circ> record_field_ast) f of (i,p) \<Rightarrow> name_text tab i @ '': '' @ pattern_text_in tab False p)"
    if "f \<in> set fs" for f
  proof (cases f)
    case (RecordPatternField s i p)
    have f: "record_field_valid tab f" using fields that by (simp add: list_all_iff)
    have name: "symbol tab s = Some i" and p: "match_rendered_pattern_valid tab p"
      using f unfolding RecordPatternField by simp_all
    have rendered: "pattern_text_in tab False (match_pattern_ast p) = match_pattern_text p"
      using p unfolding match_rendered_pattern_valid_def pattern_text_def by blast
    show ?thesis unfolding RecordPatternField by (simp add: printed_name[OF name] rendered)
  next
    case RecordPatternRest
    have "record_field_valid tab f" using fields that by (simp add: list_all_iff)
    then show ?thesis unfolding RecordPatternRest by simp
  qed
  have map: "map record_part_text fs = map (\<lambda>f. case (the \<circ> record_field_ast) f of
      (i,p) \<Rightarrow> name_text tab i @ '': '' @ pattern_text_in tab False p) fs"
    by (rule map_cong[OF refl]; rule item)
  show ?thesis by (simp add: map_map map split_def comp_def)
qed

private lemma scanned_record_path:
  assumes names: "list_all (\<lambda>n. printed_identifier (fst n)) ns"
    and fields: "list_all (record_field_valid tab) fs"
  shows "scans_closed_piece (match_pattern_steps (printed_record_pattern ns fs rest))
     (match_pattern_text (printed_record_pattern ns fs rest)) (match_pattern_tokens (printed_record_pattern ns fs rest))"
  unfolding printed_record_pattern_def match_rendered_pattern.select_convs scans_closed_piece_def
proof (intro allI)
  fix n :: nat and c :: char and s :: string and a :: "lexeme list"
    and st :: "(delim \<times> lexeme list) list"
  let ?body = "field_body_text fs rest"
  let ?tokens = "field_body_tokens fs rest"
  let ?steps = "if ?body = [] then 2 else field_body_steps fs rest + 4"
  let ?prefix = "text_join ''::'' (map fst ns)"
  let ?acc = "rev (written_path_tokens ns) @ a"
  obtain t where body: "braces ?body = CHR ''{'' # t" by (cases ?body; simp add: braces_def)
  have brace: "\<not> lx_space (CHR ''{'')" by (simp add: lx_space_def)
  have first: "lx_scan (relative_path_steps ns + Suc (?steps + n)) (?prefix @ '' '' @ braces ?body @ c # s) a st =
        lx_scan (Suc (?steps + n)) ('' '' @ braces ?body @ c # s) ?acc st"
    using scan_relative_path[OF names, of "CHR '' ''" "Suc (?steps + n)" "braces ?body @ c # s" a st] by simp
  have pad: "lx_scan (Suc (?steps + n)) ('' '' @ braces ?body @ c # s) ?acc st =
         lx_scan (?steps + n) (braces ?body @ c # s) ?acc st"
    unfolding body by (simp only: append_Cons append_Nil scan_space[OF brace])
  have body_scan: "scans_closed_piece ?steps (braces ?body) [Group Curly ?tokens]"
    by (rule scanned_record_pattern_body[OF fields])
  have inner: "lx_scan (?steps + n) (braces ?body @ c # s) ?acc st =
        lx_scan n (c # s) (Group Curly ?tokens # ?acc) st"
    using scans_closed_piece_at[OF body_scan, of n c s ?acc st]
    by (simp only: rev.simps append_Nil append_Cons)
  show "lx_scan (relative_path_steps ns + 1 + ?steps + n) ((?prefix @ '' '' @ braces ?body) @ c # s) a st =
         lx_scan n (c # s) (rev (written_path_tokens ns @ [Group Curly ?tokens]) @ a) st"
    using trans[OF first trans[OF pad inner]] by (simp add: add.assoc rev_append del: lx_scan.simps)
qed

private lemma record_part_width:
  assumes "record_field_valid tab f \<or> f = RecordPatternRest"
  shows "record_part_steps f \<le> length (record_part_text f)"
proof (cases f)
  case (RecordPatternField s i p)
  have name: "printed_identifier s" and p: "match_rendered_pattern_valid tab p"
    using assms unfolding RecordPatternField by simp_all
  have name: "1 \<le> length s" using name by (cases s; simp add: printed_identifier_def simple_identifier_def)
  have size: "match_pattern_steps p \<le> length (match_pattern_text p)"
    using p unfolding match_rendered_pattern_valid_def by blast
  show ?thesis using name size unfolding RecordPatternField by (simp; arith)
qed simp

lemma printed_record_pattern_valid:
  assumes path: "plain_path_valid tab (PlainRelative ns)"
    and fields: "list_all (record_field_valid tab) fs"
  shows "match_rendered_pattern_valid tab (printed_record_pattern ns fs rest)"
proof -
  let ?f = "printed_record_pattern ns fs rest"
  let ?ts = "match_pattern_tokens ?f"
  have ns: "ns \<noteq> []" and names: "written_path_names tab ns"
     and lex_names: "list_all (\<lambda>x. printed_identifier (fst x)) ns" using path by simp_all
  have path_text: "path_text tab (map snd ns) = text_join ''::'' (map fst ns)"
    by (rule print_relative_written_path[OF names])
  have printed: "pattern_text tab (match_pattern_ast ?f) = match_pattern_text ?f"
    unfolding printed_record_pattern_def match_rendered_pattern.select_convs pattern_text_def
    using record_body_print[OF fields, of rest]
    by (simp add: path_text map_map comp_def split_def)
  have scan: "scans_as (match_pattern_steps ?f) (match_pattern_text ?f) ?ts"
    using scanned_record_path[OF lex_names fields, of rest] unfolding scans_as_def scans_closed_piece_def by blast
  obtain h tail where stem: "ns = h # tail" using ns by (cases ns; auto)
  have "printed_identifier (fst h)" using lex_names unfolding stem by simp
  then obtain c cs where head: "fst h = c # cs" "\<not> lx_space c"
    by (cases "fst h"; auto simp: printed_identifier_def simple_identifier_def lx_name_start_def lx_space_def)
  have start: "\<exists>c cs. match_pattern_text ?f = c # cs \<and> \<not> lx_space c"
    using head unfolding printed_record_pattern_def match_rendered_pattern.select_convs stem
    by (cases tail; simp)
  have sizes: "list_all (\<lambda>f. record_part_steps f \<le> length (record_part_text f)) (field_parts fs rest)"
    using fields record_part_width by (cases rest; auto simp: list_all_iff)
  have body_cost: "field_body_steps fs rest \<le> length (field_body_text fs rest)"
    by (rule comma_list_fuel[OF sizes])
  have cost: "match_pattern_steps ?f \<le> length (match_pattern_text ?f)"
    using body_cost relative_path_fuel[OF lex_names]
    unfolding printed_record_pattern_def match_rendered_pattern.select_convs braces_def
    by (cases "field_body_text fs rest = []"; simp; arith)
  have no_bar: "\<not> ty_starts (ty_sym ''|'') ?ts"
    by (simp add: printed_record_pattern_def stem ty_sym_def)
  have guard: "fst entry \<noteq> ''if''" if "entry \<in> set ns" for entry
  proof -
    have "case entry of (s,i) \<Rightarrow> ty_ident s \<and> symbol tab s = Some i"
      using names that unfolding written_path_names_def list_all_iff by blast
    then show ?thesis by (cases entry; auto simp: ty_ident_def)
  qed
  have path_guard: "token_name ''if'' \<notin> set (written_path_tokens path)"
    if "list_all (\<lambda>entry. fst entry \<noteq> ''if'') path" for path
    using that by (induction path; auto simp: token_name_def ty_sym_def)
  have guards: "list_all (\<lambda>entry. fst entry \<noteq> ''if'') ns" by (simp add: list_all_iff guard)
  have safe: "token_name ''if'' \<notin> set ?ts" "ty_sym ''=>'' \<notin> set ?ts"
    using path_guard[OF guards] written_path_has_no_marker[of "''=>''" ns]
    by (simp_all add: printed_record_pattern_def token_name_def ty_sym_def)
  have read: "read_pattern n tab ?ts = Some (match_pattern_ast ?f)" if fuel: "2 * weight ?ts + 1 \<le> n" for n
  proof -
    obtain k where n: "n = Suc k" using fuel by (cases n; auto)
    let ?body = "field_body_tokens fs rest"
    let ?input = "written_path_tokens ns @ [Group Curly ?body]"
    have child: "2 * weight ?body + 1 \<le> k"
      using fuel unfolding n printed_record_pattern_def match_rendered_pattern.select_convs
      by (simp only: weight_append; simp add: group_token_count weight_def; arith)
    have head: "read_path tab ?input = Some (map snd ns, [Group Curly ?body])"
      by (rule read_relative_written_path[OF names ns]; simp)
    have mark: "ty_sym ''@'' \<notin> set ?input"
      using written_path_has_no_marker[of "''@''" ns] by (simp add: ty_sym_def)
    have reader: "other_pattern_reader tab k (read_pattern k tab) ?input =
        Some (match_pattern_ast ?f)"
      unfolding printed_record_pattern_def match_rendered_pattern.select_convs
      by (rule read_printed_record_pattern_fields[OF read_record_body_fields[OF fields child]
          record_body_rest[OF fields] head split_plain_without_marker[OF mark]])
    show ?thesis unfolding n printed_record_pattern_def match_rendered_pattern.select_convs
      using written_pattern_uses_path_reader[OF ns _ reader]
      by (simp add: printed_record_pattern_def)
  qed
  show ?thesis unfolding match_rendered_pattern_valid_def using printed scan start cost no_bar safe read by blast
qed

definition certified_record_field where
  "certified_record_field tab f x =
    (record_field_valid tab f \<and> printed_token_names_known tab (record_part_tokens f) \<and> record_field_ast f = Some x)"

private lemma certify_record_field:
  assumes name: "printed_identifier s" "decl_name s" "symbol tab s = Some i"
    and child: "certified_pattern_piece tab f p"
  shows "certified_record_field tab (RecordPatternField s i f) (i,p)"
proof -
  have not_lifetime: "hd s \<noteq> CHR 0x27" using name(2) by (simp add: decl_name_def ty_ident_def)
  show ?thesis using name child not_lifetime
    by (simp add: certified_record_field_def certified_pattern_piece_def printed_token_names_known_def ty_sym_def)
qed

private lemma shorthand_pattern_piece:
  assumes name: "printed_identifier s" "decl_name s" "symbol tab s = Some i"
  shows "certified_pattern_piece tab (match_binding_pattern (BindingHead (Named Shared s i))) (PRawIdent i)"
proof -
  let ?binder = "BindingHead (Named Shared s i)"
  let ?f = "match_binding_pattern ?binder"
  have valid: "binding_pattern_valid tab ?binder" using name by (simp add: binding_name_def)
  have comma: "comma_pattern_piece ?f"
    unfolding match_binding_pattern_def match_rendered_pattern.select_convs comma_pattern_piece_def binder_separators_clear_def
    by (auto simp: ty_sym_def flat_chunk_def intro!: flat_chunk_angle_opaque)
  have not_lifetime: "hd s \<noteq> CHR 0x27" using name(2) by (simp add: decl_name_def ty_ident_def)
  have "printed_token_names_known tab (match_pattern_tokens ?f)" using name(3) not_lifetime
    by (simp add: match_binding_pattern_def printed_token_names_known_def)
  then show ?thesis using match_binding_pattern_valid[OF valid] comma
    by (simp add: certified_pattern_piece_def match_binding_pattern_def)
qed

private lemma read_source_record_field_certified:
  assumes read: "read_record_pattern_field tab (read_pattern n tab) ts = Some (i,p)"
    and valid: "list_all (source_token_valid tab) ts"
    and recur: "\<And>rhs. read_pattern n tab rhs = Some p \<Longrightarrow> list_all (source_token_valid tab) rhs \<Longrightarrow>
          \<exists>f. certified_pattern_piece tab f p"
  shows "\<exists>f. certified_record_field tab f (i,p)"
proof (rule source_record_pattern_field[OF read valid])
  fix name
  assume name: "printed_identifier name" "decl_name name" "symbol tab name = Some i" and p: "p = PRawIdent i"
  show ?thesis unfolding p
    using certify_record_field[OF name shorthand_pattern_piece[OF name]] by blast
next
  fix name rhs
  assume name: "printed_identifier name" "decl_name name" "symbol tab name = Some i"
    and read: "read_pattern n tab rhs = Some p" and rhs_src: "list_all (source_token_valid tab) rhs"
  obtain f where "certified_pattern_piece tab f p" using recur[OF read rhs_src] by blast
  then show ?thesis using certify_record_field[OF name] by blast
qed

private lemma printed_record_piece:
  assumes ns: "ns \<noteq> []"
  shows "comma_pattern_piece (printed_record_pattern ns fs rest)"
proof -
  let ?ts = "written_path_tokens ns @ [Group Curly (field_body_tokens fs rest)]"
  have path: "flat_chunk (ty_sym '','') (written_path_tokens ns)"
    by (induction ns; simp add: flat_chunk_def ty_sym_def)
  have flat: "flat_chunk (ty_sym '','') ?ts"
    using path unfolding flat_chunk_def by (simp add: list_all_append ty_sym_def)
  have bars: "ty_sym ''|'' \<notin> set ?ts"
    using written_path_has_no_marker[of "''|''" ns] by (simp add: ty_sym_def)
  have clear: "binder_separators_clear ?ts"
    using written_path_has_no_marker[of "'';''" ns] written_path_has_no_marker[of "''=''" ns]
      written_path_has_no_marker[of "'':''" ns] written_path_has_no_marker[of "''=>''" ns]
    by (simp add: binder_separators_clear_def ty_sym_def)
  show ?thesis using bars flat_chunk_angle_opaque[OF flat] clear
    by (simp add: comma_pattern_piece_def printed_record_pattern_def)
qed

private lemma printed_record_names:
  assumes path: "plain_path_valid tab (PlainRelative ns)"
    and fields: "list_all (\<lambda>f. printed_token_names_known tab (record_part_tokens f)) fs"
  shows "printed_token_names_known tab (match_pattern_tokens (printed_record_pattern ns fs rest))"
proof -
  have names: "printed_token_names_known tab (written_path_tokens ns)"
    using plain_path_tokens_known[OF path] by simp
  have members: "list_all (printed_token_names_known tab) (map record_part_tokens fs)"
    using fields by (simp add: list_all_iff)
  have marker: "printed_token_names_known tab (record_part_tokens RecordPatternRest)"
    by (simp add: printed_token_names_known_def ty_sym_def)
  have pieces: "list_all (printed_token_names_known tab) (field_chunks fs rest)"
    using members marker by (cases rest; simp_all add: list_all_append)
  have join: "list_all (printed_token_names_known tab) ts \<Longrightarrow>
     printed_token_names_known tab (join_tokens (ty_sym '','') ts)" for ts
    by (induction ts; simp add: printed_token_names_known_def list_all_append ty_sym_def)
  show ?thesis using names join[OF pieces]
    by (simp add: printed_record_pattern_def printed_token_names_known_def list_all_append)
qed

lemma certify_source_record_pattern:
  assumes parsed: "read_pattern (Suc n) tab tokens = Some (PStruct p fields rest)"
    and source: "list_all (source_token_valid tab) tokens"
    and grouped: "\<And>inside. read_pattern n tab inside = Some (PStruct p fields rest) \<Longrightarrow>
         list_all (source_token_valid tab) inside \<Longrightarrow> \<exists>f. certified_pattern_piece tab f (PStruct p fields rest)"
    and child: "\<And>input pat. read_pattern n tab input = Some pat \<Longrightarrow>
         list_all (source_token_valid tab) input \<Longrightarrow>
         \<exists>f. certified_pattern_piece tab f pat"
  shows "\<exists>f. certified_pattern_piece tab f (PStruct p fields rest)"
proof (rule source_record_pattern_input[OF parsed])
  fix inside
  assume tokens: "tokens = [Group Round inside]" and read: "read_pattern n tab inside = Some (PStruct p fields rest)"
  have src: "list_all (source_token_valid tab) inside" using source unfolding tokens
    by (simp add: source_token_valid_def list_all_iff)
  show ?thesis by (rule grouped[OF read src])
next
  fix ids body
  assume prefix: "\<forall>s tail. tokens \<noteq> Atom PunctTok s # tail" and ast: "p = source_path ids"
    and parsed: "read_path tab tokens = Some (ids,[Group Curly body])"
    and list: "ty_map_options (read_record_pattern_field tab (read_pattern n tab))
       (if rest then butlast (ty_csv body) else ty_csv body) = Some fields"
  obtain path where form: "plain_path_valid tab path" "plain_type_ids path = ids"
    and input: "tokens = plain_type_tokens path @ [Group Curly body]"
    using read_path_image[OF parsed source] by blast
  obtain ns where path: "path = PlainRelative ns" using prefix input by (cases path; auto simp: ty_sym_def)
  have names: "plain_path_valid tab (PlainRelative ns)" and ns: "ns \<noteq> []"
    using form(1) unfolding path by simp_all
  have body: "list_all (source_token_valid tab) body" using source unfolding input
    by (simp add: list_all_append source_token_valid_def list_all_iff)
  have shapes: "list_all (list_all (source_token_valid tab)) (ty_csv body)"
    by (rule ty_csv_keeps_tokens[OF body])
  have fields: "list_all (list_all (source_token_valid tab)) (if rest then butlast (ty_csv body) else ty_csv body)"
    using shapes by (cases rest; auto simp: list_all_iff dest: in_set_butlastD)
  let ?valid = "\<lambda>f. record_field_valid tab f \<and> printed_token_names_known tab (record_part_tokens f)"
  have "\<exists>fs. list_all ?valid fs \<and> map (the \<circ> record_field_ast) fs = fields"
  proof (rule reader_list_images[OF list fields])
    fix chunk x
    assume chunk: "list_all (source_token_valid tab) chunk"
      and read: "read_record_pattern_field tab (read_pattern n tab) chunk = Some x"
    obtain i p where x: "x = (i,p)" by (cases x; simp)
    have step: "\<exists>f. certified_record_field tab f x"
      unfolding x by (rule read_source_record_field_certified[OF read[unfolded x] chunk]; rule child)
    then obtain f where f: "record_field_valid tab f" "printed_token_names_known tab (record_part_tokens f)"
      "record_field_ast f = Some x" unfolding certified_record_field_def by blast
    show "\<exists>f. ?valid f \<and> (the \<circ> record_field_ast) f = x"
      using f by (intro exI[of _ f]; simp)
  qed
  then obtain fs where fs: "list_all ?valid fs" "map (the \<circ> record_field_ast) fs = fields" by blast
  have forms: "list_all (record_field_valid tab) fs" "list_all (\<lambda>f. printed_token_names_known tab (record_part_tokens f)) fs"
    using fs(1) by (simp_all add: list_all_iff)
  let ?f = "printed_record_pattern ns fs rest"
  have cert: "match_rendered_pattern_valid tab ?f" by (rule printed_record_pattern_valid[OF names forms(1)])
  have known: "printed_token_names_known tab (match_pattern_tokens ?f)"
    by (rule printed_record_names[OF names forms(2)])
  have equal: "match_pattern_ast ?f = PStruct p fields rest"
    unfolding printed_record_pattern_def match_rendered_pattern.select_convs ast form(2)[symmetric] path
    using fs(2) by simp
  have piece: "comma_pattern_piece ?f" by (rule printed_record_piece[OF ns])
  have lex_names: "list_all (\<lambda>n. printed_identifier (fst n)) ns" using names by simp
  have safe: "flat_chunk (ty_sym '':'') (written_path_tokens ns)"
    by (induction ns; simp add: flat_chunk_def ty_sym_def)
  have flat: "flat_chunk (ty_sym '':'') (match_pattern_tokens ?f)"
    using safe by (simp add: flat_chunk_def printed_record_pattern_def list_all_append ty_sym_def)
  have front: "binder_front (match_pattern_text ?f)"
    unfolding printed_record_pattern_def match_rendered_pattern.select_convs by (rule binder_path_front[OF ns lex_names])
  have closed: "binder_pattern_form ?f"
    unfolding binder_pattern_form_def
    by (intro conjI front flat_chunk_angle_opaque[OF flat] closed_scan_binder[OF scanned_record_path[OF lex_names forms(1)]])
  show ?thesis unfolding certified_pattern_piece_def
    by (intro exI[of _ ?f] conjI cert known equal piece impI closed)
qed

end

end
