theory Recursion_Control
  imports Main
begin
text \<open>The two selected branches both recurse. This relation models finite
  *normal* returns of the displayed tail-call fragment, with no base case.
  It neither imports the source termination admission nor equates a machine
  stack overflow with mathematical divergence.\<close>
inductive returns_f1 :: "nat \<Rightarrow> nat \<Rightarrow> bool" where
  at_zero: "returns_f1 1 r \<Longrightarrow> returns_f1 0 r"
| at_suc: "returns_f1 (Suc (Suc n)) r \<Longrightarrow> returns_f1 (Suc n) r"

lemma no_finite_return: "\<not> returns_f1 n r"
proof
  assume "returns_f1 n r"
  thus False by (induction rule: returns_f1.induct) assumption+
qed

fun prefix_f1 :: "nat \<Rightarrow> nat \<Rightarrow> nat" where
  "prefix_f1 0 n = n"
| "prefix_f1 (Suc k) 0 = prefix_f1 k 1"
| "prefix_f1 (Suc k) (Suc n) = prefix_f1 k (Suc (Suc n))"

lemma finite_prefix: "prefix_f1 k n = n + k"
proof (induction k arbitrary: n)
  case 0 show ?case by simp
next
  case (Suc k) then show ?case by (cases n) auto
qed

lemma equations_do_not_determine_result:
  "\<exists>f g::nat \<Rightarrow> nat. f \<noteq> g \<and> (\<forall>n. f n = f (Suc n)) \<and> (\<forall>n. g n = g (Suc n))"
  by (rule exI[of _ "\<lambda>_. 0"], rule exI[of _ "\<lambda>_. 1"]) (simp add: fun_eq_iff)

end
