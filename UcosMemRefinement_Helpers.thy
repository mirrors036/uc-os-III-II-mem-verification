theory UcosMemRefinement_Helpers
imports 
  UcosMemAbstract 
  UcosMemModel_H
  Main "HOL.Code_Numeral"
begin

(* Helper lemmas for refinement checking. *)

lemma of_nat_mod_4_eq_0_iff [simp]:
  "((of_nat n :: integer) mod 4 = 0) \<longleftrightarrow> (n mod 4 = 0)"
  by (metis of_nat_0_eq_iff of_nat_mod of_nat_numeral)

lemma of_nat_ge_4_iff [simp]:
  "(4 \<le> (of_nat n :: integer)) \<longleftrightarrow> 4 \<le> n"
  by (metis of_nat_le_iff of_nat_numeral)

end