theory Roundtrip_Type_Angles
  imports Roundtrip_Delimited_Lists
begin

context begin

fun split_angle_atom :: "lexeme \<Rightarrow> lexeme list" where
  "split_angle_atom (Atom PunctTok s) =
     (if s = ''<<'' then [ty_sym ''<'', ty_sym ''<'']
      else if s = ''>>'' then [ty_sym ''>'',ty_sym ''>''] else [Atom PunctTok s])"
| "split_angle_atom t = [t]"

definition split_angle_tokens :: "lexeme list \<Rightarrow> lexeme list" where
  "split_angle_tokens ts = concat (map split_angle_atom ts)"

lemma split_angle_tokens_simps [simp]:
  "split_angle_tokens [] = []"
  "split_angle_tokens (t # ts) = split_angle_atom t @ split_angle_tokens ts"
  "split_angle_tokens (ts @ us) = split_angle_tokens ts @ split_angle_tokens us"
  by (simp_all add: split_angle_tokens_def)

private lemma split_angle_gt_replicate [simp]:
  "split_angle_tokens (replicate n (ty_sym ''>'')) = replicate n (ty_sym ''>'')"
  by (induction n; simp add: ty_sym_def)

lemma split_angle_take:
  "ty_take_angles k (rev (split_angle_tokens (rev acc))) (split_angle_tokens ts) =
     map_option (map_prod split_angle_tokens split_angle_tokens) (ty_take_angles k acc ts)"
proof (induction ts arbitrary: k acc)
  case Nil
  show ?case by simp
next
  case (Cons t ts)
  show ?case
  proof (cases t)
    case (Group d inner)
    then show ?thesis using Cons.IH[of k "t # acc"] by simp
  next
    case (Atom kind word)
    show ?thesis
    proof (cases kind)
      case PunctTok
      show ?thesis
      proof (cases "word = ''<<''")
        case True
        have token: "t = Atom PunctTok ''<<''" unfolding Atom PunctTok True ..
        show ?thesis using Cons.IH[of "k + 2" "t # acc"] by (simp add: token ty_sym_def)
      next
        case False
        note not_open = False
        show ?thesis
        proof (cases "word = ''>>''")
          case True
          have token: "t = Atom PunctTok ''>>''" unfolding Atom PunctTok True ..
          show ?thesis
          proof (cases k)
            case 0
            then show ?thesis by (simp add: token ty_sym_def)
          next
            case (Suc n)
            show ?thesis
            proof (cases n)
              case 0
              then show ?thesis by (simp add: Suc token ty_sym_def)
            next
              case (Suc m)
              have k: "k = Suc (Suc m)" using \<open>k = Suc n\<close> Suc by simp
              show ?thesis using Cons.IH[of m "t # acc"] unfolding k by (simp add: token ty_sym_def)
            qed
          qed
        next
          case False
          have token: "split_angle_atom t = [t]" unfolding Atom PunctTok using not_open False by simp
          obtain a b where split: "ty_angle_delta t = (a,b)" by (cases "ty_angle_delta t")
          show ?thesis
          proof (cases "b > k")
            case True
            then show ?thesis by (simp add: token split)
          next
            case False
            then show ?thesis using Cons.IH[of "k + a - b" "t # acc"] by (simp add: token split)
          qed
        qed
      qed
    qed (use Cons.IH[of k "t # acc"] Atom in simp_all)
  qed
qed

lemma split_angle_open:
  "ty_open_angles (split_angle_tokens ts) =
    map_option (map_prod split_angle_tokens split_angle_tokens) (ty_open_angles ts)"
proof (cases ts)
  case Nil
  then show ?thesis by simp
next
  case (Cons t ts)
  show ?thesis
  proof (cases t)
    case (Group d inner)
    then show ?thesis unfolding Cons by simp
  next
    case (Atom kind word)
    show ?thesis
    proof (cases kind)
      case PunctTok
      have prep: "rev (split_angle_tokens (rev [ty_sym ''<''])) = [ty_sym ''<'']"
        by (simp add: ty_sym_def)
      show ?thesis unfolding Cons Atom PunctTok
        using split_angle_take[of 0 "[]" ts] split_angle_take[of 1 "[ty_sym ''<'']" ts]
        by (cases "word = ''<<''"; cases "word = ''>>''"; simp add: prep ty_sym_def split: if_splits)
    qed (simp_all add: Cons Atom)
  qed
qed

private lemma angle_not_separator:
  "sep \<noteq> ty_sym s \<Longrightarrow> \<not> ty_same_atom (ty_sym s) sep"
  by (cases sep; auto simp: ty_sym_def)

lemma ty_split_aux_splits_angles:
  assumes sep: "sep \<noteq> ty_sym ''<''" "sep \<noteq> ty_sym ''>''"
    "sep \<noteq> ty_sym ''<<''" "sep \<noteq> ty_sym ''>>''"
  shows "ty_split_aux sep k (rev (split_angle_tokens (rev acc))) (split_angle_tokens ts) =
         map split_angle_tokens (ty_split_aux sep k acc ts)"
proof (induction ts arbitrary: k acc)
  case Nil
  show ?case by simp
next
  case (Cons t ts)
  have ordinary:
    "split_angle_atom t = [t] \<Longrightarrow>
       ty_split_aux sep k (rev (split_angle_tokens (rev acc))) (split_angle_tokens (t # ts)) =
          map split_angle_tokens (ty_split_aux sep k acc (t # ts))"
  proof -
    assume token: "split_angle_atom t = [t]"
    obtain a b where shift: "ty_angle_delta t = (a,b)" by (cases "ty_angle_delta t")
    have advance: "ty_split_aux sep (k+a-b) (t # rev (split_angle_tokens (rev acc))) (split_angle_tokens ts) =
        map split_angle_tokens (ty_split_aux sep (k+a-b) (t # acc) ts)"
      using Cons.IH[of "k+a-b" "t # acc"] by (simp only: rev.simps split_angle_tokens_simps token rev_append append_Nil append_Cons)
    have empty: "ty_split_aux sep 0 [] (split_angle_tokens ts) = map split_angle_tokens (ty_split_aux sep 0 [] ts)"
      using Cons.IH[of 0 "[]"] by (simp only: rev.simps split_angle_tokens_simps)
    show ?thesis
    proof (cases "k = 0 \<and> ty_same_atom t sep")
      case True
      show ?thesis by (simp only: split_angle_tokens_simps token append_Cons append_Nil
        ty_split_aux.simps True if_True empty list.map rev_rev_ident refl simp_thms)
    next
      case False
      show ?thesis by (simp only: split_angle_tokens_simps token append_Cons append_Nil
        ty_split_aux.simps False if_False shift Let_def prod.case advance)
    qed
  qed
  show ?case
  proof (cases t)
    case (Group d body)
    show ?thesis by (rule ordinary; simp add: Group)
  next
    case (Atom kind word)
    show ?thesis
    proof (cases kind)
      case PunctTok
      show ?thesis
      proof (cases "word = ''<<''")
        case True
        have token: "t = ty_sym ''<<''" unfolding Atom PunctTok True ty_sym_def ..
        show ?thesis using Cons.IH[of "k+2" "t # acc"] unfolding token
          by (simp add: angle_not_separator[OF sep(1), unfolded ty_sym_def] angle_not_separator[OF sep(3), unfolded ty_sym_def] ty_sym_def)
      next
        case False
        note open_ = False
        show ?thesis
        proof (cases "word = ''>>''")
          case True
          have token: "t = ty_sym ''>>''" unfolding Atom PunctTok True ty_sym_def ..
          have subtract: "k - Suc (Suc 0) = k - 2" by (simp only: numeral_2_eq_2)
          show ?thesis using Cons.IH[of "k-2" "t # acc"] unfolding token
            by (simp add: angle_not_separator[OF sep(2), unfolded ty_sym_def] angle_not_separator[OF sep(4), unfolded ty_sym_def] ty_sym_def diff_diff_left subtract)
        next
          case False
          show ?thesis by (rule ordinary; simp add: Atom PunctTok open_ False)
        qed
      qed
    qed (use ordinary Atom in simp_all)
  qed
qed

lemma ty_parts_split_angles:
  "sep \<noteq> ty_sym ''<'' \<Longrightarrow> sep \<noteq> ty_sym ''>'' \<Longrightarrow>
     sep \<noteq> ty_sym ''<<'' \<Longrightarrow> sep \<noteq> ty_sym ''>>'' \<Longrightarrow>
     ty_parts sep (split_angle_tokens ts) = map split_angle_tokens (ty_parts sep ts)"
  unfolding ty_parts_def using ty_split_aux_splits_angles[of sep 0 "[]" ts] by simp

private lemma ty_split_aux_has_parts:
  "ty_split_aux sep k acc ts \<noteq> []"
  by (induction ts arbitrary: k acc; simp split: if_splits prod.splits)

private lemma split_angle_atom_nonempty [simp]:
  "split_angle_atom t \<noteq> []"
proof (cases t)
  case (Atom kind word)
  show ?thesis unfolding Atom by (cases kind; auto)
qed simp

private lemma split_angle_tokens_is_empty [simp]:
  "split_angle_tokens ts = [] \<longleftrightarrow> ts = []"
  by (cases ts; simp split: lexeme.splits lex_kind.splits if_splits)

lemma ty_csv_split_angles:
  "ty_csv (split_angle_tokens ts) = map split_angle_tokens (ty_csv ts)"
proof -
  let ?parts = "ty_parts (ty_sym '','') ts"
  have parts: "ty_parts (ty_sym '','') (split_angle_tokens ts) = map split_angle_tokens ?parts"
    by (rule ty_parts_split_angles; simp add: ty_sym_def)
  have ok: "?parts \<noteq> []" unfolding ty_parts_def by (rule ty_split_aux_has_parts)
  show ?thesis using ok unfolding ty_csv_def parts Let_def
    by (simp add: last_map map_butlast)
qed

private lemma angle_free_atom_unchanged:
  assumes "ty_angle_delta (hd (split_angle_atom t)) = (0,0)"
  shows "split_angle_atom t = [t]"
proof (cases t)
  case (Atom k s)
  then show ?thesis using assms by (cases k; auto simp: ty_sym_def split: if_splits)
qed simp

lemma split_angle_prefix_without_brackets:
  assumes ready: "list_all (\<lambda>t. ty_angle_delta t = (0,0)) prefix"
    and expanded: "split_angle_tokens tokens = prefix @ rest"
  shows "\<exists>tail. tokens = prefix @ tail \<and> split_angle_tokens tail = rest"
  using ready expanded
proof (induction prefix arbitrary: tokens)
  case Nil
  then show ?case by simp
next
  case (Cons front prefix)
  obtain t ts where tokens: "tokens = t # ts" using Cons.prems(2) by (cases tokens) auto
  have equality: "split_angle_atom t @ split_angle_tokens ts = front # prefix @ rest"
    using Cons.prems(2) unfolding tokens by simp
  have first: "hd (split_angle_atom t) = front"
  proof -
    obtain first more where one: "split_angle_atom t = first # more"
      using split_angle_atom_nonempty[of t] by (cases "split_angle_atom t") auto
    show ?thesis using equality unfolding one by simp
  qed
  have delta: "ty_angle_delta front = (0,0)" and source: "list_all (\<lambda>t. ty_angle_delta t = (0,0)) prefix"
    using Cons.prems(1) by simp_all
  have same: "split_angle_atom t = [t]"
    by (rule angle_free_atom_unchanged; simp only: first delta)
  have ft: "t = front" and rest: "split_angle_tokens ts = prefix @ rest"
    using equality unfolding same by simp_all
  obtain tail where tail: "ts = prefix @ tail" "split_angle_tokens tail = rest"
    using Cons.IH[OF source rest] by blast
  show ?case unfolding tokens ft tail(1) using tail(2) by simp
qed

definition balanced_angles where
  "balanced_angles ts = (\<forall>k acc rest.
      ty_take_angles k acc (ts @ rest) = ty_take_angles k (rev ts @ acc) rest)"

definition opaque_angle_chunk where
  "opaque_angle_chunk sep base ts = (\<forall>k\<ge>base. \<forall>acc rest.
      ty_split_aux sep k acc (ts @ rest) = ty_split_aux sep k (rev ts @ acc) rest)"

lemma balanced_angles_append:
  "balanced_angles xs \<Longrightarrow> balanced_angles ys \<Longrightarrow> balanced_angles (xs @ ys)"
  unfolding balanced_angles_def by (simp only: append_assoc rev_append; blast)

lemma opaque_angle_chunk_append:
  assumes left: "opaque_angle_chunk sep base xs" and right: "opaque_angle_chunk sep base ys"
  shows "opaque_angle_chunk sep base (xs @ ys)"
  unfolding opaque_angle_chunk_def
proof (intro allI impI)
  fix k acc rest
  assume bound: "base \<le> k"
  have first: "ty_split_aux sep k acc (xs @ (ys @ rest)) =
      ty_split_aux sep k (rev xs @ acc) (ys @ rest)"
    using left[unfolded opaque_angle_chunk_def, rule_format, OF bound] .
  have second: "ty_split_aux sep k (rev xs @ acc) (ys @ rest) =
      ty_split_aux sep k (rev ys @ (rev xs @ acc)) rest"
    using right[unfolded opaque_angle_chunk_def, rule_format, OF bound] .
  show "ty_split_aux sep k acc ((xs @ ys) @ rest) = ty_split_aux sep k (rev (xs @ ys) @ acc) rest"
    unfolding rev_append append_assoc by (rule trans[OF first second])
qed

lemma balanced_angles_with_atom:
  assumes "ty_angle_delta t = (0,0)"
  shows "balanced_angles [t]"
  using assms by (simp add: balanced_angles_def)

lemma opaque_angle_chunk_with_atom:
  assumes "ty_angle_delta t = (0,0)" "base > 0 \<or> \<not> ty_same_atom t sep"
  shows "opaque_angle_chunk sep base [t]"
  using assms by (auto simp: opaque_angle_chunk_def)

lemma balanced_angles_bracket:
  assumes "balanced_angles ts"
  shows "balanced_angles (ty_sym ''<'' # ts @ [ty_sym ''>''])"
proof (unfold balanced_angles_def; intro allI)
  fix k acc rest
  have inside: "ty_take_angles (Suc k) (ty_sym ''<'' # acc) (ts @ ty_sym ''>'' # rest) =
      ty_take_angles (Suc k) (rev ts @ ty_sym ''<'' # acc) (ty_sym ''>'' # rest)"
    using assms unfolding balanced_angles_def by blast
  show "ty_take_angles k acc ((ty_sym ''<'' # ts @ [ty_sym ''>'']) @ rest) =
      ty_take_angles k (rev (ty_sym ''<'' # ts @ [ty_sym ''>'']) @ acc) rest"
    using inside unfolding ty_sym_def by (simp)
qed

lemma opaque_angle_chunk_bracket:
  assumes "opaque_angle_chunk sep 1 ts" "\<not> ty_same_atom (ty_sym ''<'') sep"
  shows "opaque_angle_chunk sep 0 (ty_sym ''<'' # ts @ [ty_sym ''>''])"
proof (unfold opaque_angle_chunk_def; intro allI impI)
  fix k :: nat and acc rest
  assume "0 \<le> k"
  have inside: "ty_split_aux sep (Suc k) (ty_sym ''<'' # acc) (ts @ ty_sym ''>'' # rest) =
      ty_split_aux sep (Suc k) (rev ts @ ty_sym ''<'' # acc) (ty_sym ''>'' # rest)"
    using assms(1) unfolding opaque_angle_chunk_def by force
  show "ty_split_aux sep k acc ((ty_sym ''<'' # ts @ [ty_sym ''>'']) @ rest) =
      ty_split_aux sep k (rev (ty_sym ''<'' # ts @ [ty_sym ''>'']) @ acc) rest"
    using inside assms(2) unfolding ty_sym_def by simp
qed

lemma open_balanced_angles:
  assumes "balanced_angles ts"
  shows "ty_open_angles (ty_sym ''<'' # ts @ ty_sym ''>'' # rest) = Some (ts,rest)"
proof -
  have pass: "ty_take_angles 0 [] (ts @ ty_sym ''>'' # rest) =
      ty_take_angles 0 (rev ts @ []) (ty_sym ''>'' # rest)"
    using assms unfolding balanced_angles_def by blast
  show ?thesis using pass unfolding ty_sym_def by simp
qed

lemma sliced_angle_chunk:
  assumes "opaque_angle_chunk sep 0 ts" "ty_same_atom sep sep"
  shows "ty_split_aux sep 0 [] (ts @ sep # rest) = ts # ty_split_aux sep 0 [] rest"
proof -
  have "ty_split_aux sep 0 [] (ts @ sep # rest) = ty_split_aux sep 0 (rev ts @ []) (sep # rest)"
    using assms(1) unfolding opaque_angle_chunk_def by blast
  then show ?thesis using assms(2) by simp
qed

lemma opaque_chunk_as_single_part:
  "opaque_angle_chunk sep 0 ts \<Longrightarrow> ty_parts sep ts = [ts]"
proof -
  assume valid: "opaque_angle_chunk sep 0 ts"
  have "ty_split_aux sep 0 [] (ts @ []) = ty_split_aux sep 0 (rev ts @ []) []"
    by (rule valid[unfolded opaque_angle_chunk_def, rule_format]; simp)
  then show ?thesis unfolding ty_parts_def by simp
qed

lemma split_opens_balanced_angles:
  assumes "split_angle_tokens actual = ty_sym ''<'' # ts @ ty_sym ''>'' # rest"
    and "balanced_angles ts"
  shows "\<exists>inside after. ty_open_angles actual = Some (inside,after) \<and>
      split_angle_tokens inside = ts \<and> split_angle_tokens after = rest"
proof -
  have "map_option (map_prod split_angle_tokens split_angle_tokens) (ty_open_angles actual) = Some (ts,rest)"
    using split_angle_open[of actual] open_balanced_angles[OF assms(2), of rest] unfolding assms(1) by simp
  then show ?thesis by (auto simp: map_option_eq_Some split: prod.splits)
qed

lemma split_angle_joined_parts:
  assumes ready: "list_all (opaque_angle_chunk sep 0) chunks" and nonempty: "chunks \<noteq> []"
    and separator: "ty_same_atom sep sep"
  shows "ty_parts sep (join_tokens sep chunks) = chunks"
  using ready nonempty
proof (induction chunks)
  case Nil
  then show ?case by simp
next
  case (Cons t ts)
  note ih = Cons.IH
  have item: "opaque_angle_chunk sep 0 t" and tail: "list_all (opaque_angle_chunk sep 0) ts"
    using Cons.prems(1) by simp_all
  show ?case
  proof (cases ts)
    case Nil
    show ?thesis using opaque_chunk_as_single_part[OF item] unfolding Nil by simp
  next
    case (Cons y ys)
    have nonempty: "ts \<noteq> []" unfolding Cons by simp
    have joined: "ty_parts sep (join_tokens sep ts) = ts" by (rule ih[OF tail nonempty])
    have divide: "ty_split_aux sep 0 [] (t @ sep # join_tokens sep ts) =
      t # ty_split_aux sep 0 [] (join_tokens sep ts)" by (rule sliced_angle_chunk[OF item separator])
    show ?thesis using divide joined unfolding Cons ty_parts_def by simp
  qed
qed

lemma csv_of_angle_chunks:
  assumes "list_all (\<lambda>x. x \<noteq> [] \<and> opaque_angle_chunk (ty_sym '','') 0 x) chunks"
  shows "ty_csv (join_tokens (ty_sym '','') chunks) = chunks"
proof (cases "chunks = []")
  case True
  show ?thesis unfolding True by (simp add: ty_csv_def ty_parts_def)
next
  case False
  have all: "list_all (opaque_angle_chunk (ty_sym '','') 0) chunks"
    using assms unfolding list_all_iff by blast
  have parts: "ty_parts (ty_sym '','') (join_tokens (ty_sym '','') chunks) = chunks"
    by (rule split_angle_joined_parts[OF all False]; simp add: ty_sym_def)
  have "last chunks \<in> set chunks" using False by (rule last_in_set)
  then have nonempty: "last chunks \<noteq> []" using assms unfolding list_all_iff by blast
  show ?thesis using nonempty by (simp add: ty_csv_def parts)
qed

fun closing_angle_tokens where
  "closing_angle_tokens 0 = []"
| "closing_angle_tokens (Suc 0) = [ty_sym ''>'']"
| "closing_angle_tokens (Suc (Suc n)) = ty_sym ''>>'' # closing_angle_tokens n"

lemma expand_closing_angles [simp]:
  "split_angle_tokens (closing_angle_tokens n) = replicate n (ty_sym ''>'')"
  by (induction n rule: closing_angle_tokens.induct; simp add: ty_sym_def)

lemma scan_one_closing_angle:
  assumes "c \<noteq> CHR ''>''" "c \<noteq> CHR ''=''"
  shows "lx_scan (Suc k) (CHR ''>'' # c # rest) a st =
      lx_scan k (c # rest) (ty_sym ''>'' # a) st"
  using assms by (cases rest; subst lx_scan.simps;
      simp add: lx_next_def lx_punctuation_def lx_space_def lx_digit_def lx_name_start_def
        lx_delim_def ty_sym_def Let_def spelling_view_def del: lx_scan.simps)

lemma scan_two_closing_angles:
  assumes "c \<noteq> CHR ''=''"
  shows "lx_scan (Suc k) (CHR ''>'' # CHR ''>'' # c # rest) a st =
      lx_scan k (c # rest) (ty_sym ''>>'' # a) st"
  using assms by (subst lx_scan.simps;
      simp add: lx_next_def lx_punctuation_def lx_space_def lx_digit_def lx_name_start_def
        lx_delim_def ty_sym_def Let_def spelling_view_def del: lx_scan.simps)

lemma scan_closing_angles:
  assumes stop: "c \<noteq> CHR ''>''" "c \<noteq> CHR ''=''"
  shows "lx_scan (length (closing_angle_tokens n) + k) (replicate n (CHR ''>'') @ c # rest) a st =
    lx_scan k (c # rest) (rev (closing_angle_tokens n) @ a) st"
proof (induction n arbitrary: a rule: closing_angle_tokens.induct)
  case 1
  show ?case by (simp only: closing_angle_tokens.simps list.size add_0 replicate.simps rev.simps append_Nil)
next
  case 2
  show ?case by (simp add: scan_one_closing_angle[OF stop] del: lx_scan.simps)
next
  case (3 n)
  let ?after = "replicate n (CHR ''>'') @ c # rest"
  have scanner: "lx_scan (Suc (length (closing_angle_tokens n) + k)) (CHR ''>'' # CHR ''>'' # ?after) a st =
    lx_scan (length (closing_angle_tokens n) + k) ?after (ty_sym ''>>'' # a) st"
  proof (cases n)
    case 0
    show ?thesis by (simp only: 0 replicate.simps append_Nil scan_two_closing_angles[OF stop(2)])
  next
    case (Suc m)
    have boundary: "CHR ''>'' \<noteq> CHR ''=''" by simp
    show ?thesis unfolding Suc replicate.simps append_Cons by (rule scan_two_closing_angles[OF boundary])
  qed
  have fuel: "length (closing_angle_tokens (Suc (Suc n))) + k =
    Suc (length (closing_angle_tokens n) + k)" by simp
  from scanner "3.IH"[of "ty_sym ''>>'' # a"] show ?case unfolding fuel
    by (simp only: closing_angle_tokens.simps list.size replicate.simps append_Cons add_Suc
        append_assoc rev.simps append_Nil)
qed

primrec expand_type_groups :: "lexeme \<Rightarrow> lexeme" where
  "expand_type_groups (Atom kind word) = Atom kind word"
| "expand_type_groups (Group d ts) = Group d (split_angle_tokens (map expand_type_groups ts))"

definition expand_type_tokens where
  "expand_type_tokens ts = split_angle_tokens (map expand_type_groups ts)"

lemma expand_type_tokens_simps [simp]:
  "expand_type_tokens [] = []"
  "expand_type_tokens (t # ts) = split_angle_atom (expand_type_groups t) @ expand_type_tokens ts"
  "expand_type_tokens (ts @ us) = expand_type_tokens ts @ expand_type_tokens us"
  by (simp_all add: expand_type_tokens_def)

lemma expand_type_group_token:
  "expand_type_tokens (Group d body # rest) = Group d (expand_type_tokens body) # expand_type_tokens rest"
  by (simp add: expand_type_tokens_def)

lemma expand_type_angle_delta [simp]:
  "ty_angle_delta (expand_type_groups token) = ty_angle_delta token"
  by (cases token; simp)

lemma expand_groups_atom_comparison [simp]:
  "ty_same_atom (expand_type_groups t) sep = ty_same_atom t sep"
  "ty_same_atom sep (expand_type_groups t) = ty_same_atom sep t"
  by (cases t; cases sep; simp_all)+

private lemma expand_groups_gt_replicate [simp]:
  "map expand_type_groups (replicate n (ty_sym ''>'')) = replicate n (ty_sym ''>'')"
  by (induction n; simp add: ty_sym_def)

private lemma angle_take_maps_groups:
  "ty_take_angles k (map expand_type_groups a) (map expand_type_groups ts) =
     map_option (map_prod (map expand_type_groups) (map expand_type_groups)) (ty_take_angles k a ts)"
proof (induction ts arbitrary: k a)
  case Nil
  show ?case by simp
next
  case (Cons t ts)
  obtain opened closed where delta: "ty_angle_delta t = (opened,closed)"
    by (cases "ty_angle_delta t")
  show ?case
    using Cons.IH[of "k+opened-closed" "t # a"]
    by (simp add: Let_def delta rev_map ty_sym_def)
qed

private lemma angle_open_maps_groups:
  "ty_open_angles (map expand_type_groups ts) =
    map_option (map_prod (map expand_type_groups) (map expand_type_groups)) (ty_open_angles ts)"
proof (cases ts)
  case Nil
  then show ?thesis by simp
next
  case (Cons t ts)
  show ?thesis
  proof (cases t)
    case (Atom kind word)
    show ?thesis unfolding Cons Atom
      using angle_take_maps_groups[of 0 "[]" ts] angle_take_maps_groups[of 1 "[ty_sym ''<'']" ts]
      by (cases kind; simp add: ty_sym_def)
  qed (simp add: Cons)
qed

lemma angle_open_expands_types:
  "ty_open_angles (expand_type_tokens ts) =
    map_option (map_prod expand_type_tokens expand_type_tokens) (ty_open_angles ts)"
  unfolding expand_type_tokens_def split_angle_open angle_open_maps_groups
  by (cases "ty_open_angles ts"; auto split: prod.splits)

private lemma split_aux_maps_groups:
  "ty_split_aux sep k (map expand_type_groups a) (map expand_type_groups ts) =
    map (map expand_type_groups) (ty_split_aux sep k a ts)"
proof (induction ts arbitrary: k a)
  case Nil
  show ?case by (simp add: rev_map)
next
  case (Cons t ts)
  obtain opened closed where delta: "ty_angle_delta t = (opened,closed)"
    by (cases "ty_angle_delta t")
  show ?case
    using Cons.IH[of "k+opened-closed" "t # a"] Cons.IH[of 0 "[]"]
    by (simp add: Let_def delta rev_map ty_sym_def)
qed

private lemma type_parts_map_groups:
  "ty_parts sep (map expand_type_groups ts) = map (map expand_type_groups) (ty_parts sep ts)"
  unfolding ty_parts_def using split_aux_maps_groups[of sep 0 "[]" ts] by simp

lemma type_parts_expand:
  assumes "sep \<noteq> ty_sym ''<''" "sep \<noteq> ty_sym ''>''" "sep \<noteq> ty_sym ''<<''" "sep \<noteq> ty_sym ''>>''"
  shows "ty_parts sep (expand_type_tokens ts) = map expand_type_tokens (ty_parts sep ts)"
  unfolding expand_type_tokens_def ty_parts_split_angles[OF assms] type_parts_map_groups
  by (simp only: map_map comp_def)

private lemma type_parts_not_empty:
  "ty_parts sep ts \<noteq> []"
proof -
  have "ty_split_aux sep k a ts \<noteq> []" for k a
    by (induction ts arbitrary: k a; simp split: prod.splits if_splits)
  then show ?thesis unfolding ty_parts_def .
qed

lemma expand_type_tokens_empty [simp]: "expand_type_tokens ts = [] \<longleftrightarrow> ts = []"
proof (cases ts)
  case Nil
  then show ?thesis by simp
next
  case (Cons t rest)
  have nz: "split_angle_atom t \<noteq> []" for t
  proof (cases t)
    case (Atom k s)
    show ?thesis unfolding Atom by (cases k; auto)
  qed simp
  show ?thesis unfolding Cons using nz[of "expand_type_groups t"] by simp
qed

lemma type_csv_expands:
  "ty_csv (expand_type_tokens ts) = map expand_type_tokens (ty_csv ts)"
proof -
  let ?parts = "ty_parts (ty_sym '','') ts"
  have parts: "ty_parts (ty_sym '','') (expand_type_tokens ts) = map expand_type_tokens ?parts"
    by (rule type_parts_expand; simp add: ty_sym_def)
  show ?thesis unfolding ty_csv_def parts Let_def using type_parts_not_empty[of "ty_sym '',''" ts]
    by (simp add: last_map map_butlast)
qed

private lemma split_aux_continues:
  assumes "\<And>t. ty_same_atom t sep \<Longrightarrow> t = sep"
  shows "join_tokens sep (ty_split_aux sep k a ts) = rev a @ ts"
proof (induction ts arbitrary: k a)
  case Nil
  show ?case by simp
next
  case (Cons t ts)
  show ?case
  proof (cases "k = 0 \<and> ty_same_atom t sep")
    case True
    have t: "t = sep" using True by (auto intro: assms)
    have rest: "ty_split_aux sep 0 [] ts \<noteq> []"
      using type_parts_not_empty[of sep ts] unfolding ty_parts_def .
    have split: "ty_split_aux sep k a (t # ts) = rev a # ty_split_aux sep 0 [] ts"
      by (subst ty_split_aux.simps(2); simp only: True if_True refl simp_thms)
    show ?thesis using Cons.IH[of 0 "[]"] unfolding split
      by (simp add: rest t)
  next
    case False
    obtain open_count close_count where delta: "ty_angle_delta t = (open_count, close_count)"
      by (cases "ty_angle_delta t")
    show ?thesis using Cons.IH[of "k + open_count - close_count" "t # a"]
      by (simp add: False delta Let_def)
  qed
qed

lemma parts_rejoin_same_tokens:
  assumes "\<And>t. ty_same_atom t sep \<Longrightarrow> t = sep"
  shows "join_tokens sep (ty_parts sep ts) = ts"
  unfolding ty_parts_def using split_aux_continues[OF assms, of 0 "[]" ts] by simp

lemma one_comma_part_enough:
  "ty_parts (ty_sym '','') (expand_type_tokens ts) = [expand_type_tokens ts] \<longleftrightarrow>
    ty_parts (ty_sym '','') ts = [ts]"
proof -
  have parts: "ty_parts (ty_sym '','') (expand_type_tokens ts) = map expand_type_tokens (ty_parts (ty_sym '','') ts)"
    by (rule type_parts_expand; simp add: ty_sym_def)
  have same: "ty_same_atom t (ty_sym '','') \<Longrightarrow> t = ty_sym '',''" for t
    by (cases t; simp add: ty_sym_def)
  from parts_rejoin_same_tokens[OF same, of ts] show ?thesis unfolding parts
    by (cases "ty_parts (ty_sym '','') ts"; auto split: list.splits)
qed

end

end
