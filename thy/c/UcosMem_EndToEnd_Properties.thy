theory UcosMem_EndToEnd_Properties
imports
  UcosMem_C_Refinement
  "UcosMemProof.UcosMem_Safety_Liveness"
begin

section "End-to-End Safety and Liveness Properties"

subsection "End-to-End Safety (Abstract -> Haskell -> C Real)"

lemma e2e_create_err_none:
  assumes "\<not> n_blks < 2"
      and "valid_create_addr base"
      and "valid_block_size blk_size"
      and "r_in = hs_mem_to_c_obs hs_in"
      and "cr_create_step r_in (to_exec_addr_opt p_name) (Some (to_exec_addr base))
            (to_exec_qty n_blks) (to_exec_size blk_size) = (r_out, r_err)"
  shows "r_err = CMemErrNone"
proof -
  obtain hs_out hs_err where hs_step:
    "UcosMemModel_H.osMemCreate hs_in (to_exec_addr_opt p_name) (Some (to_exec_addr base))
       (to_exec_qty n_blks) (to_exec_size blk_size) = (hs_out, hs_err)"
    by (cases "UcosMemModel_H.osMemCreate hs_in (to_exec_addr_opt p_name) (Some (to_exec_addr base))
                (to_exec_qty n_blks) (to_exec_size blk_size)") auto
  have hs_err_none:
    "hs_err = UcosMemModel_H.MemErrNone"
    using assms hs_step
    by (auto simp add: osMemCreate_success)
  have rel_hg: "hs_c_obs_rel hs_in r_in"
    using assms(4) by simp
  have rel_gr: "c_gen_real_state_rel r_in r_in"
    by simp
  have err_rel: "c_err_rel hs_err r_err"
    using haskell_to_real_c_create_refinement[OF rel_hg rel_gr hs_step assms(5)]
    by simp
  show ?thesis
    using err_rel hs_err_none
    by (cases r_err; simp add: c_err_rel_def)
qed

lemma e2e_get_nonempty_err_none:
  assumes "UcosMemModel_H.memFreeList hs_in = blk # rest"
      and "r_in = hs_mem_to_c_obs hs_in"
      and "cr_get_step (Some r_in) = (r_blk, r_out_opt, r_err)"
  shows "r_err = CMemErrNone \<and> r_blk = Some blk"
proof -
  have hs_step:
    "UcosMemModel_H.osMemGet (Some hs_in) =
      (Some blk, Some (UcosMemModel_H.withMemFreeList hs_in rest), UcosMemModel_H.MemErrNone)"
    using assms(1)
    by (simp add: osMemGet_nonempty)
  have rel_hg: "hs_c_obs_rel_opt (Some hs_in) (Some r_in)"
    using assms(2) by simp
  have rel_gr: "c_gen_real_state_rel_opt (Some r_in) (Some r_in)"
    by simp
  have ref:
    "Some blk = r_blk \<and>
     hs_c_obs_rel_opt (Some (UcosMemModel_H.withMemFreeList hs_in rest)) r_out_opt \<and>
     c_err_rel UcosMemModel_H.MemErrNone r_err"
    using haskell_to_real_c_get_refinement[OF rel_hg rel_gr hs_step assms(3)]
    by simp
  show ?thesis
    using ref
    by (cases r_err; simp add: c_err_rel_def)
qed

lemma e2e_put_full_err_full:
  assumes "UcosMemModel_H.memNbrFree hs_in \<ge> UcosMemModel_H.memNbrMax hs_in"
      and "r_in = hs_mem_to_c_obs hs_in"
      and "cr_put_step (Some r_in) (Some (to_exec_addr blk)) = (r_out_opt, r_err)"
  shows "r_err = CMemErrFull"
proof -
  have hs_step:
    "UcosMemModel_H.osMemPut (Some hs_in) (Some (to_exec_addr blk)) =
      (Some hs_in, UcosMemModel_H.MemErrFull)"
    using assms(1)
    by (simp add: osMemPut_full)
  have rel_hg: "hs_c_obs_rel_opt (Some hs_in) (Some r_in)"
    using assms(2) by simp
  have rel_gr: "c_gen_real_state_rel_opt (Some r_in) (Some r_in)"
    by simp
  have err_rel:
    "c_err_rel UcosMemModel_H.MemErrFull r_err"
    using haskell_to_real_c_put_refinement[OF rel_hg rel_gr hs_step assms(3)]
    by simp
  show ?thesis
    using err_rel
    by (cases r_err; simp add: c_err_rel_def)
qed

lemma e2e_put_success_err_none:
  assumes "UcosMemModel_H.memNbrFree hs_in < UcosMemModel_H.memNbrMax hs_in"
      and "r_in = hs_mem_to_c_obs hs_in"
      and "cr_put_step (Some r_in) (Some (to_exec_addr blk)) = (r_out_opt, r_err)"
  shows "r_err = CMemErrNone"
proof -
  have hs_step:
    "UcosMemModel_H.osMemPut (Some hs_in) (Some (to_exec_addr blk)) =
      (Some (UcosMemModel_H.withMemFreeList hs_in
              (to_exec_addr blk # UcosMemModel_H.memFreeList hs_in)), UcosMemModel_H.MemErrNone)"
    using assms(1)
    by (simp add: osMemPut_success)
  have rel_hg: "hs_c_obs_rel_opt (Some hs_in) (Some r_in)"
    using assms(2) by simp
  have rel_gr: "c_gen_real_state_rel_opt (Some r_in) (Some r_in)"
    by simp
  have err_rel:
    "c_err_rel UcosMemModel_H.MemErrNone r_err"
    using haskell_to_real_c_put_refinement[OF rel_hg rel_gr hs_step assms(3)]
    by simp
  show ?thesis
    using err_rel
    by (cases r_err; simp add: c_err_rel_def)
qed

subsection "End-to-End Liveness (Abstract -> Haskell -> C Real)"

lemma e2e_create_progress:
  assumes "\<not> n_blks < 2"
      and "valid_create_addr base"
      and "valid_block_size blk_size"
      and "r_in = hs_mem_to_c_obs hs_in"
  shows "\<exists>r_out. cr_create_step r_in (to_exec_addr_opt p_name) (Some (to_exec_addr base))
           (to_exec_qty n_blks) (to_exec_size blk_size) = (r_out, CMemErrNone)"
proof -
  obtain hs_out where hs_step:
    "UcosMemModel_H.osMemCreate hs_in (to_exec_addr_opt p_name) (Some (to_exec_addr base))
       (to_exec_qty n_blks) (to_exec_size blk_size) = (hs_out, UcosMemModel_H.MemErrNone)"
    using assms(1,2,3) by (auto simp add: osMemCreate_success)
  show ?thesis
    using assms hs_step
    unfolding cr_create_step_def cr_create_exec_def cr_err_to_c_mem_err_def
              hs_err_to_c_mem_err_def
    by simp
qed

lemma e2e_get_progress:
  assumes "UcosMemModel_H.memFreeList hs_in \<noteq> []"
      and "r_in = hs_mem_to_c_obs hs_in"
  shows "\<exists>blk r_out. cr_get_step (Some r_in) = (Some blk, Some r_out, CMemErrNone)"
proof -
  obtain blk hs_out where hs_step:
    "UcosMemModel_H.osMemGet (Some hs_in) =
      (Some blk, Some hs_out, UcosMemModel_H.MemErrNone)"
    using assms(1)
    by (cases "UcosMemModel_H.memFreeList hs_in")
       (auto simp add: osMemGet_nonempty)
  show ?thesis
    using assms hs_step
    unfolding cr_get_step_def cr_get_exec_def cr_err_to_c_mem_err_def
              hs_err_to_c_mem_err_def
    by simp
qed

lemma e2e_put_progress:
  assumes "UcosMemModel_H.memNbrFree hs_in < UcosMemModel_H.memNbrMax hs_in"
      and "r_in = hs_mem_to_c_obs hs_in"
  shows "\<exists>r_out. cr_put_step (Some r_in) (Some (to_exec_addr blk)) = (Some r_out, CMemErrNone)"
proof -
  obtain hs_out where hs_step:
    "UcosMemModel_H.osMemPut (Some hs_in) (Some (to_exec_addr blk)) =
      (Some hs_out, UcosMemModel_H.MemErrNone)"
    using assms(1)
    by (auto simp add: osMemPut_success)
  show ?thesis
    using assms hs_step
    unfolding cr_put_step_def cr_put_exec_def cr_err_to_c_mem_err_def
              hs_err_to_c_mem_err_def
    by simp
qed

end
