theory Roundtrip_Plain_Splits
  imports Roundtrip_Statements
begin

context begin

lemma split_plain_reassembles:
  "split_plain sep xs = (before,after) \<Longrightarrow> xs = before @ after"
proof (induction xs arbitrary: before after)
  case Nil
  then show ?case by simp
next
  case (Cons t ts)
  obtain ls rs where split: "split_plain sep ts = (ls,rs)" by (cases "split_plain sep ts")
  show ?case
  proof (cases "ty_same_atom sep t")
    case True
    then show ?thesis using Cons.prems by simp
  next
    case False
    have parts: "before = t # ls" "after = rs" using Cons.prems False by (simp_all add: split apfst_def)
    show ?thesis unfolding parts Cons.IH[OF split] by simp
  qed
qed

lemma split_plain_keeps_marker:
  assumes split: "split_plain (Atom kind name) xs = (before,after)"
  shows "after = [] \<or> (\<exists>tail. after = Atom kind name # tail)"
  using split
proof (induction xs arbitrary: before after)
  case Nil
  then show ?case by simp
next
  case (Cons t ts)
  obtain ls rs where parts: "split_plain (Atom kind name) ts = (ls,rs)" by (cases "split_plain (Atom kind name) ts")
  show ?case
  proof (cases "ty_same_atom (Atom kind name) t")
    case True
    then have t: "t = Atom kind name" by (cases t; simp)
    have after: "after = Atom kind name # ts" using Cons.prems True unfolding t by simp
    show ?thesis using after by blast
  next
    case False
    have after: "after = rs" using Cons.prems False by (simp add: parts apfst_def)
    show ?thesis unfolding after by (rule Cons.IH[OF parts])
  qed
qed

end

end
