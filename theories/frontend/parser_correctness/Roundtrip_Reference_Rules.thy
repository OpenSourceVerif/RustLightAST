theory Roundtrip_Reference_Rules
  imports RustLight_Syntax.Parser RustLight_Syntax.Printer
begin

context begin

fun prepend_reference where
  "prepend_reference (Atom PunctTok s # ts) =
    (if s = ''&&'' then ty_sym ''&&'' # prepend_reference ts
     else if s = ''&'' then ty_sym ''&&'' # ts
     else ty_sym ''&'' # Atom PunctTok s # ts)"
| "prepend_reference ts = ty_sym ''&'' # ts"

lemma prepend_reference_head:
  obtains s rest where "prepend_reference ts = Atom PunctTok s # rest" "s = ''&'' \<or> s = ''&&''"
proof (cases ts)
  case Nil
  then show ?thesis by (intro that[of "''&''" "[]"]; simp add: ty_sym_def)
next
  case (Cons first tail)
  show ?thesis
  proof (cases first)
    case (Atom kind s)
    show ?thesis
    proof (cases kind)
      case PunctTok
      show ?thesis
      proof (cases "s = ''&&''")
        case True
        show ?thesis by (rule that[of "''&&''" "prepend_reference tail"]; simp add: Cons Atom PunctTok True ty_sym_def)
      next
        case False
        note not_double = False
        show ?thesis
        proof (cases "s = ''&''")
          case True
          show ?thesis by (rule that[of "''&&''" tail]; simp add: Cons Atom PunctTok not_double True ty_sym_def)
        next
          case False
          show ?thesis by (rule that[of "''&''" "Atom PunctTok s # tail"];
              simp add: Cons Atom PunctTok not_double False ty_sym_def)
        qed
      qed
    qed (rule that[of "''&''" "Atom kind s # tail"]; simp add: Cons Atom ty_sym_def)+
  next
    case (Group d body)
    show ?thesis by (rule that[of "''&''" "Group d body # tail"]; simp add: Cons Group ty_sym_def)
  qed
qed

private lemma read_ref_before_punctuation:
  "read_type (Suc n) tab (ty_sym ''&'' # Atom PunctTok p # ts) =
     map_option (apfst (TyRef None Shared)) (read_type n tab (Atom PunctTok p # ts))"
  by (subst read_type.simps(2); simp add: ty_sym_def read_lifetime.simps apfst_def map_prod_def Let_def del: read_type.simps)

private lemma read_ref_double:
  "read_type (Suc n) tab (ty_sym ''&&'' # ts) =
     map_option (apfst (TyRef None Shared)) (read_type n tab (ty_sym ''&'' # ts))"
  by (subst read_type.simps(2); simp add: ty_sym_def del: read_type.simps)

lemma read_merged_references:
  "read_type n tab (prepend_reference ts) = read_type n tab (ty_sym ''&'' # ts)"
proof (induction ts arbitrary: n)
  case Nil
  then show ?case by simp
next
  case (Cons t ts)
  show ?case
  proof (cases t)
    case (Group d fields)
    then show ?thesis by simp
  next
    case (Atom kind word)
    show ?thesis
    proof (cases kind)
      case PunctTok
      show ?thesis
      proof (cases "word = ''&&''")
        case True
        show ?thesis
        proof (cases n)
          case 0
          then show ?thesis by simp
        next
          case (Suc k)
          obtain s rest where head: "prepend_reference ts = Atom PunctTok s # rest"
            by (rule prepend_reference_head)
          have merge: "read_type k tab (ty_sym ''&'' # prepend_reference ts) =
             read_type k tab (ty_sym ''&&'' # ts)"
          proof (cases k)
            case 0
            then show ?thesis by simp
          next
            case (Suc j)
            let ?m = "map_option (apfst (TyRef None Shared))"
            have first: "read_type (Suc j) tab (ty_sym ''&'' # prepend_reference ts) =
                ?m (read_type j tab (prepend_reference ts))"
              using read_ref_before_punctuation[of j tab s rest] unfolding head .
            show ?thesis unfolding Suc first read_ref_double Cons.IH ..
          qed
          have layout: "prepend_reference (ty_sym ''&&'' # ts) = ty_sym ''&&'' # prepend_reference ts"
            by (simp add: ty_sym_def)
          have unmerged: "read_type (Suc k) tab (ty_sym ''&'' # ty_sym ''&&'' # ts) =
              map_option (apfst (TyRef None Shared)) (read_type k tab (ty_sym ''&&'' # ts))"
            using read_ref_before_punctuation[of k tab "''&&''" ts] unfolding ty_sym_def .
          show ?thesis unfolding Suc Atom PunctTok True ty_sym_def[symmetric]
            by (simp only: layout read_ref_double merge unmerged)
        qed
      next
        case False
        note not_double = False
        show ?thesis
        proof (cases "word = ''&''")
          case True
          have layout: "prepend_reference (ty_sym ''&'' # ts) = ty_sym ''&&'' # ts" by (simp add: ty_sym_def)
          have equal: "read_type n tab (ty_sym ''&&'' # ts) = read_type n tab (ty_sym ''&'' # ty_sym ''&'' # ts)"
          proof (cases n)
            case 0
            then show ?thesis by (simp only: read_type.simps(1))
          next
            case (Suc k)
            have step: "read_type (Suc k) tab (ty_sym ''&'' # ty_sym ''&'' # ts) =
                map_option (apfst (TyRef None Shared)) (read_type k tab (ty_sym ''&'' # ts))"
              using read_ref_before_punctuation[of k tab "''&''" ts] unfolding ty_sym_def .
            show ?thesis unfolding Suc by (simp only: read_ref_double step)
          qed
          show ?thesis unfolding Atom PunctTok True ty_sym_def[symmetric] layout
            by (rule equal)
        next
          case False
          show ?thesis unfolding Atom PunctTok using not_double False by simp
        qed
      qed
    qed (use Atom in simp_all)
  qed
qed


fun reference_ampersands where
  "reference_ampersands 0 = []"
| "reference_ampersands (Suc 0) = [ty_sym ''&'']"
| "reference_ampersands (Suc (Suc k)) = ty_sym ''&&'' # reference_ampersands k"

private lemma scan_ref_amp:
  assumes "c \<noteq> CHR ''&''" "c \<noteq> CHR ''=''"
  shows "lx_scan (Suc n) (CHR ''&'' # c # rest) a st =
      lx_scan n (c # rest) (ty_sym ''&'' # a) st"
  using assms by (cases rest; subst lx_scan.simps;
      simp add: lx_next_def lx_space_def lx_name_start_def lx_digit_def lx_punctuation_def
          lx_delim_def spelling_view_def Let_def ty_sym_def del: lx_scan.simps)

private lemma scan_ref_amp_pair:
  "lx_scan (Suc n) (CHR ''&'' # CHR ''&'' # rest) a st =
      lx_scan n rest (ty_sym ''&&'' # a) st"
  by (cases rest; subst lx_scan.simps;
      simp add: lx_next_def lx_space_def lx_name_start_def lx_digit_def lx_punctuation_def
          lx_delim_def spelling_view_def Let_def ty_sym_def del: lx_scan.simps)

lemma scan_reference_run:
  assumes boundary: "c \<noteq> CHR ''&''" "c \<noteq> CHR ''=''"
  shows "lx_scan (length (reference_ampersands k) + n)
      (replicate k (CHR ''&'') @ c # rest) a st =
      lx_scan n (c # rest) (rev (reference_ampersands k) @ a) st"
proof (induction k arbitrary: a rule: reference_ampersands.induct)
  case 1
  show ?case by simp
next
  case 2
  show ?case by (simp add: scan_ref_amp[OF boundary] del: lx_scan.simps)
next
  case (3 k)
  show ?case by (simp add: scan_ref_amp_pair "3.IH" del: lx_scan.simps)
qed

lemma prepend_reference_run:
  assumes "ts = [] \<or> (\<exists>t rest. ts = t # rest \<and> t \<noteq> ty_sym ''&'' \<and> t \<noteq> ty_sym ''&&'')"
  shows "prepend_reference (reference_ampersands k @ ts) = reference_ampersands (Suc k) @ ts"
  using assms
proof (induction k rule: reference_ampersands.induct)
  case 1
  show ?case
  proof (cases ts)
    case Nil
    then show ?thesis by simp
  next
    case (Cons t rest)
    have not_amp: "t \<noteq> ty_sym ''&''" "t \<noteq> ty_sym ''&&''" using "1.prems" unfolding Cons by simp_all
    have "prepend_reference (t # rest) = ty_sym ''&'' # t # rest"
    proof (cases t)
      case (Atom kind word)
      show ?thesis using not_amp unfolding Atom by (cases kind; simp add: ty_sym_def)
    next
      case (Group d args)
      then show ?thesis by simp
    qed
    then show ?thesis unfolding Cons by simp
  qed
next
  case 2
  then show ?case by (simp add: ty_sym_def)
next
  case (3 k)
  then show ?case by (simp add: ty_sym_def)
qed


lemma reference_ampersands_weight:
  "k \<le> 2 * length (reference_ampersands k)"
  by (induction k rule: reference_ampersands.induct; simp)

fun starts_reference_target where
  "starts_reference_target tab [] = True"
| "starts_reference_target tab (t # ts) =
     (read_lifetime tab t = None \<and> t \<noteq> Atom NameTok ''mut'')"

lemma take_mut_preserves_reference_target:
  assumes valid: "starts_reference_target tab tokens"
  shows "take_mut tokens = (Shared,tokens)"
  proof (cases tokens)
    case Nil
    then show ?thesis by simp
  next
    case (Cons t ts)
    have not_mut: "t \<noteq> Atom NameTok ''mut''" using valid unfolding Cons by simp
    have "take_mut (t # ts) = (Shared,t # ts)"
    proof (cases t)
      case (Atom kind name)
      show ?thesis using not_mut unfolding Atom by (cases kind; simp)
    next
      case (Group d body)
      then show ?thesis by simp
    qed
    then show ?thesis unfolding Cons .
  qed

fun reference_type_cost where
  "reference_type_cost [] = 0"
| "reference_type_cost (t # ts) =
    (if t = ty_sym ''&'' then 1 else 2 * ty_node_count t) + reference_type_cost ts"

lemma reference_type_cost_append:
  "reference_type_cost (xs @ ys) = reference_type_cost xs + reference_type_cost ys"
  by (induction xs; simp)

lemma reference_type_cost_bound:
  "reference_type_cost ts \<le> 2 * ty_sum (map ty_node_count ts)"
proof (induction ts)
  case Nil
  show ?case by simp
next
  case (Cons t ts)
  then show ?case by (cases t; simp add: ty_sym_def split: if_splits)
qed

lemma reference_type_cost_prepend:
  "reference_type_cost (prepend_reference ts) = Suc (reference_type_cost ts)"
proof (induction ts)
  case Nil
  then show ?case by simp
next
  case (Cons t ts)
  show ?case
  proof (cases t)
    case (Atom k word)
    then show ?thesis using Cons.IH by (cases k; simp add: ty_sym_def)
  next
    case (Group d body)
    then show ?thesis by simp
  qed
qed

definition reference_lifetime_tokens where
  "reference_lifetime_tokens l = (case l of None \<Rightarrow> [] | Some (s,a) \<Rightarrow> [Atom NameTok (CHR 0x27 # s)])"

fun reference_mut_tokens where
  "reference_mut_tokens Shared = []"
| "reference_mut_tokens Mut = [Atom NameTok ''mut'']"

definition reference_type_tokens where
  "reference_type_tokens l m ts =
    prepend_reference (reference_lifetime_tokens l @ reference_mut_tokens m @ ts)"

lemma prepend_reference_append:
  assumes stops: "tail = [] \<or> (\<exists>a more. tail = a # more \<and> a \<noteq> ty_sym ''&'' \<and> a \<noteq> ty_sym ''&&'')"
  shows "prepend_reference (ts @ tail) = prepend_reference ts @ tail"
proof (induction ts)
  case Nil
  then show ?case using prepend_reference_run[OF stops, of 0] by simp
next
  case (Cons t ts)
  show ?case
  proof (cases t)
    case (Atom k word)
    then show ?thesis using Cons.IH by (cases k; simp add: ty_sym_def)
  next
    case (Group d fields)
    then show ?thesis by simp
  qed
qed


lemma explicit_reference_start:
  assumes "l \<noteq> None \<or> m = Mut"
  shows "\<exists>first rest. reference_lifetime_tokens l @ reference_mut_tokens m @ ts = first # rest
     \<and> first \<noteq> ty_sym ''&'' \<and> first \<noteq> ty_sym ''&&''"
  using assms by (cases l; cases m; simp add: reference_lifetime_tokens_def ty_sym_def split: prod.splits)

lemma reference_type_tokens_cost:
  "Suc (reference_type_cost ts) \<le> reference_type_cost (reference_type_tokens l m ts)"
  by (simp add: reference_type_tokens_def reference_type_cost_prepend reference_type_cost_append)

lemma canonical_reference_reader:
  assumes target: "starts_reference_target tab ts"
    and lifetime: "\<And>s a. l = Some (s,a) \<Longrightarrow> read_lifetime tab (Atom NameTok (CHR 0x27 # s)) = Some a"
    and parsed: "read_type n tab ts = Some (t,rest)"
  shows "read_type (Suc n) tab (reference_type_tokens l m ts) =
      Some (TyRef (map_option snd l) m t,rest)"
proof -
  have unchanged: "take_mut ts = (Shared,ts)"
    by (rule take_mut_preserves_reference_target[OF target])
  have mut: "take_mut (reference_mut_tokens m @ ts) = (m,ts)"
    by (cases m; simp add: unchanged)
  have after_lifetime: "(case reference_lifetime_tokens l @ reference_mut_tokens m @ ts of
      [] \<Rightarrow> (None, [])
    | tok # more \<Rightarrow> (case read_lifetime tab tok of None \<Rightarrow> (None, reference_lifetime_tokens l @ reference_mut_tokens m @ ts)
      | Some lt \<Rightarrow> (Some lt, more))) = (map_option snd l, reference_mut_tokens m @ ts)"
  proof (cases l)
    case None
    show ?thesis using target unfolding None
      by (cases m; cases ts; simp add: reference_lifetime_tokens_def)
  next
    case (Some p)
    obtain s a where p: "p = (s,a)" by (cases p)
    show ?thesis using lifetime[OF Some[unfolded p]] unfolding Some p
      by (simp add: reference_lifetime_tokens_def)
  qed
  show ?thesis unfolding reference_type_tokens_def read_merged_references
    by (subst read_type.simps(2); simp add: ty_sym_def after_lifetime mut parsed Let_def del: read_type.simps)
qed

end

end
