theory UcosMemRefinement_Helpers
imports Main
begin

lemma to_exec_qty_lt_two [simp]:
"(of_nat n :: integer) < 2 = (n < 2)"
proof (cases n)
  case 0
  then show ?thesis by simp
next
  case (Suc k)
  then show ?thesis by (cases k; simp)
qed

lemma nat_of_integer_to_exec_qty [simp]:
"nat_of_integer (of_nat n :: integer) = n"
  by simp

lemma map_upt_add_mul_suc:
"map (\<lambda>k. a + of_nat k * b) [0..<Suc n] =
     a # map (\<lambda>k. (a + b) + of_nat k * b) [0..<n]"
  by (induct n; auto simp: algebra_simps upt_Suc)

lemma blockAddrs_map_step:
  fixes base blk_size :: integer
   shows "map (\<lambda>k. base + of_nat k * blk_size) [0..<Suc n] =
     base # map (\<lambda>k. (base + blk_size) + of_nat k * blk_size) [0..<n]"
   by (induction n) (auto simp: algebra_simps)

end
