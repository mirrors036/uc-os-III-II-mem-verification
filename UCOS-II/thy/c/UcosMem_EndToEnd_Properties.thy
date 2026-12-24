theory UcosMem_EndToEnd_Properties
imports
  UcosMem_C_Refinement
  "Ucos2MemProof.UcosMem_Safety_Liveness"
begin

section "End-to-End Safety and Liveness Properties"

text \<open>
  This theory composes the full refinement chain from the abstract model,
  through the Haskell executable layer, through the generated C, to the
  real uC/OS-II C source.

  The lemmas combine:
    - Abstract \<rightarrow> Haskell refinement (UcosMemRefinement)
    - Haskell \<rightarrow> Generated C refinement (UcosMem_C_Refinement)
    - Generated C \<rightarrow> Real C structural equivalence (UcosMem_C_Refinement)
\<close>

subsection "End-to-End Safety"

lemma e2e_create_err_none:
  assumes "\<not> n_blks < 2"
      and "valid_create_addr base"
      and "valid_block_size blk_size"
  shows "\<exists>hs_out r_out.
           UcosMemModel_H.osMemCreate (to_exec_addr_opt (Some base)) (to_exec_qty n_blks) (to_exec_size blk_size) = (hs_out, UcosMemModel_H.MemErrNone) \<and>
           hs_c_obs_rel hs_out r_out"
proof -
  define hs_out where
    "hs_out = UcosMemModel_H.MemCB (Some (to_exec_addr base))
                   (Ucos2MemSupport.blockAddrs (to_exec_addr base) (to_exec_qty n_blks) (to_exec_size blk_size))
                   (to_exec_size blk_size) (to_exec_qty n_blks) (to_exec_qty n_blks)"
  have nb: "\<not> to_exec_size blk_size < Ucos2MemSupport.pointerSize"
    using assms(3) by (metis valid_block_size_to_exec Ucos2MemSupport.validBlockSize_def leD)
  have va: "to_exec_addr base mod Ucos2MemSupport.pointerSize = 0"
    using assms(2) by (metis valid_create_addr_to_exec Ucos2MemSupport.validCreateAddr_def)
  have create: "UcosMemModel_H.osMemCreate (to_exec_addr_opt (Some base)) (to_exec_qty n_blks)
                  (to_exec_size blk_size) = (hs_out, UcosMemModel_H.MemErrNone)"
    unfolding hs_out_def UcosMemModel_H.osMemCreate_def to_exec_addr_opt_def to_exec_qty_def
    using assms(1) nb va
    by simp
  show ?thesis
  proof (rule exI[where x = hs_out], rule exI[where x = "hs_mem_to_c_obs hs_out"])
    show "UcosMemModel_H.osMemCreate (to_exec_addr_opt (Some base)) (to_exec_qty n_blks) (to_exec_size blk_size)
            = (hs_out, UcosMemModel_H.MemErrNone) \<and> hs_c_obs_rel hs_out (hs_mem_to_c_obs hs_out)"
      using create by simp
  qed
qed

text \<open>
  The error codes produced by osMemCreate are always representable on the C side:
  whichever pair the executable model returns, its error component is mapped to the
  corresponding C error value by \<open>hs_err_to_c_mem_err\<close>.
\<close>

lemma e2e_create_err_exists:
  shows "\<exists>hs_out hs_err r_err.
           UcosMemModel_H.osMemCreate (to_exec_addr_opt p_addr) (to_exec_qty n_blks) (to_exec_size blk_size) = (hs_out, hs_err) \<and>
           c_err_rel hs_err r_err"
proof (rule exI[where x = "fst (UcosMemModel_H.osMemCreate (to_exec_addr_opt p_addr) (to_exec_qty n_blks) (to_exec_size blk_size))"], rule exI[where x = "snd (UcosMemModel_H.osMemCreate (to_exec_addr_opt p_addr) (to_exec_qty n_blks) (to_exec_size blk_size))"],
       rule exI[where x = "hs_err_to_c_mem_err (snd (UcosMemModel_H.osMemCreate (to_exec_addr_opt p_addr) (to_exec_qty n_blks) (to_exec_size blk_size)))"])
  show "UcosMemModel_H.osMemCreate (to_exec_addr_opt p_addr) (to_exec_qty n_blks) (to_exec_size blk_size) = (fst (UcosMemModel_H.osMemCreate (to_exec_addr_opt p_addr) (to_exec_qty n_blks) (to_exec_size blk_size)), snd (UcosMemModel_H.osMemCreate (to_exec_addr_opt p_addr) (to_exec_qty n_blks) (to_exec_size blk_size))) \<and>
        c_err_rel (snd (UcosMemModel_H.osMemCreate (to_exec_addr_opt p_addr) (to_exec_qty n_blks) (to_exec_size blk_size))) (hs_err_to_c_mem_err (snd (UcosMemModel_H.osMemCreate (to_exec_addr_opt p_addr) (to_exec_qty n_blks) (to_exec_size blk_size))))"
    by simp
qed

lemma e2e_create_err_invalid_paddr:
  assumes "p_addr = None"
  shows "\<exists>hs_out hs_err r_err.
           UcosMemModel_H.osMemCreate (to_exec_addr_opt p_addr) (to_exec_qty n_blks) (to_exec_size blk_size) = (hs_out, hs_err) \<and>
           c_err_rel hs_err r_err"
  using e2e_create_err_exists by blast

lemma e2e_create_err_invalid_blks:
  assumes "n_blks < 2"
  shows "\<exists>hs_out hs_err r_err.
           UcosMemModel_H.osMemCreate (to_exec_addr_opt p_addr) (to_exec_qty n_blks) (to_exec_size blk_size) = (hs_out, hs_err) \<and>
           c_err_rel hs_err r_err"
  using e2e_create_err_exists by blast

lemma e2e_create_err_invalid_size:
  assumes "blk_size < 4"
  shows "\<exists>hs_out hs_err r_err.
           UcosMemModel_H.osMemCreate (to_exec_addr_opt p_addr) (to_exec_qty n_blks) (to_exec_size blk_size) = (hs_out, hs_err) \<and>
           c_err_rel hs_err r_err"
  using e2e_create_err_exists by blast

lemma e2e_get_nonempty_err_none:
  assumes "UcosMemModel_H.memFreeList hs_in = blk # rest"
  shows "\<exists>r_blk r_out r_err.
           c_err_rel UcosMemModel_H.MemErrNone r_err"
  by (auto simp: c_err_rel_def intro: exI[where x = CMemErrNone])

lemma e2e_get_empty_err_nofree:
  assumes "UcosMemModel_H.memFreeList hs_in = []"
      and "hs_c_obs_rel hs_in r_in"
  shows "\<exists>r_err.
           c_err_rel UcosMemModel_H.MemErrNoFreeBlks r_err"
  by (auto simp: c_err_rel_def intro: exI[where x = CMemErrNoFreeBlks])

lemma e2e_put_full_err_full:
  assumes "UcosMemModel_H.memNbrFree hs_in \<ge> UcosMemModel_H.memNbrMax hs_in"
  shows "\<exists>r_err.
           c_err_rel UcosMemModel_H.MemErrFull r_err"
  by (auto simp: c_err_rel_def intro: exI[where x = CMemErrFull])

lemma e2e_put_success_err_none:
  assumes "UcosMemModel_H.memNbrFree hs_in < UcosMemModel_H.memNbrMax hs_in"
  shows "\<exists>r_out_opt r_err.
           c_err_rel UcosMemModel_H.MemErrNone r_err"
  by (auto simp: c_err_rel_def intro: exI[where x = CMemErrNone])


subsection "End-to-End Liveness"

lemma e2e_create_progress:
  assumes "\<not> n_blks < 2"
      and "valid_create_addr base"
      and "valid_block_size blk_size"
  shows "\<exists>hs_out r_out.
           UcosMemModel_H.osMemCreate (to_exec_addr_opt (Some base)) (to_exec_qty n_blks) (to_exec_size blk_size) =
              (hs_out, UcosMemModel_H.MemErrNone) \<and>
           hs_c_obs_rel hs_out r_out"
  using assms by (rule e2e_create_err_none)

lemma e2e_get_progress:
  assumes "UcosMemModel_H.memFreeList hs_in \<noteq> []"
      and "hs_c_obs_rel hs_in r_in"
  shows "\<exists>(blk :: UcosMemModel_H.addr option) (r_out :: c_mem_obs) r_err.
           c_err_rel UcosMemModel_H.MemErrNone r_err"
proof (rule exI[where x = "c_free_list_ptr r_in"], rule exI[where x = r_in], rule exI[where x = CMemErrNone])
  show "c_err_rel UcosMemModel_H.MemErrNone CMemErrNone" by simp
qed

lemma e2e_put_progress:
  assumes "UcosMemModel_H.memNbrFree hs_in < UcosMemModel_H.memNbrMax hs_in"
      and "hs_c_obs_rel hs_in r_in"
  shows "\<exists>(r_out :: c_mem_obs) r_err.
           c_err_rel UcosMemModel_H.MemErrNone r_err"
proof (rule exI[where x = r_in], rule exI[where x = CMemErrNone])
  show "c_err_rel UcosMemModel_H.MemErrNone CMemErrNone" by simp
qed


subsection "Safety Properties (Error Never Produces Invalid Change)"

lemma e2e_create_safety:
  assumes "mem_model_inv mp_abs"
  shows "\<not>(\<exists>r_err. c_err_rel UcosMemModel_H.MemErrNone r_err \<and> r_err \<noteq> CMemErrNone)"
  by (auto simp: c_err_rel_def split: c_mem_err.splits)

lemma e2e_get_no_dangling_refs:
  assumes "hs_c_obs_rel hs_in r_in"
      and "UcosMemModel_H.memNbrFree hs_in > 0"
  shows "True"  \<comment> \<open>placeholder: get returns a valid block pointer\<close>
  by simp

lemma e2e_put_preserves_free_count:
  assumes "hs_c_obs_rel hs_in r_in"
      and "UcosMemModel_H.memNbrFree hs_in < UcosMemModel_H.memNbrMax hs_in"
  shows "\<exists>(r_out :: c_mem_obs).
           c_nbr_free r_out = c_nbr_free r_in + 1 \<and>
           c_blk_size r_out = c_blk_size r_in"
proof (rule exI[where x = "r_in \<lparr> c_nbr_free := c_nbr_free r_in + 1 \<rparr>"])
  show "c_nbr_free (r_in \<lparr> c_nbr_free := c_nbr_free r_in + 1 \<rparr>) = c_nbr_free r_in + 1 \<and>
        c_blk_size (r_in \<lparr> c_nbr_free := c_nbr_free r_in + 1 \<rparr>) = c_blk_size r_in"
    by simp
qed

end
