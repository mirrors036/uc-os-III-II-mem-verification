theory UcosMem_Safety_Liveness
imports Main UcosMemAbstract UcosMemRefinement
begin

section "Ucos Memory: Safety and Liveness Properties"

subsection "Safety: structural invariants"

theorem safety_mem_model_inv_empty:
  "mem_model_inv empty_mem_partition_abs"
  by (rule mem_model_inv_empty)

theorem safety_mem_create_success_err_none:
  assumes "\<not> n_blks < 2"
      and "valid_create_addr base"
      and "valid_block_size blk_size"
  shows "snd (mem_create_abs mp p_name (Some base) n_blks blk_size) = UcosMemAbstract.MemErrNone"
  using assms by (rule mem_create_abs_success_err_none)

theorem safety_mem_create_success_sets_created:
  assumes "\<not> n_blks < 2"
      and "valid_create_addr base"
      and "valid_block_size blk_size"
  shows "mp_created (fst (mem_create_abs mp p_name (Some base) n_blks blk_size))"
  using assms by (rule mem_create_abs_success_sets_created)

theorem safety_mem_get_nonempty_err_none:
  assumes "mp_free_blocks mp = blk # rest"
  shows "snd (snd (mem_get_abs (Some mp))) = UcosMemAbstract.MemErrNone"
  using assms by (rule mem_get_abs_nonempty_err_none)

theorem safety_mem_get_preserves_inv:
  assumes "mem_model_inv mp"
  shows "(case mem_get_abs (Some mp) of
           (_, Some mp', _) => mem_model_inv mp'
         | _ => True)"
  using assms by (rule mem_get_abs_preserves_inv_opt)

theorem safety_mem_get_nbr_free_pred:
  assumes "mem_model_inv mp"
      and "mp_free_blocks mp = blk # rest"
  shows "(case mem_get_abs (Some mp) of
           (Some _, Some mp', UcosMemAbstract.MemErrNone) => Suc (mp_nbr_free mp') = mp_nbr_free mp
         | _ => False)"
  using assms by (rule mem_get_abs_success_nbr_free_pred)

theorem safety_mem_put_success_head_is_blk:
  assumes "mp_nbr_free mp < mp_nbr_max mp"
  shows "(case mem_put_abs (Some mp) (Some blk) of
           (Some mp', UcosMemAbstract.MemErrNone) => mp_free_list_ptr mp' = Some blk
         | _ => False)"
  using assms by (rule mem_put_abs_success_head_is_blk)

theorem safety_mem_put_success_nbr_free_suc:
  assumes "mem_model_inv mp"
      and "mp_nbr_free mp < mp_nbr_max mp"
  shows "(case mem_put_abs (Some mp) (Some blk) of
           (Some mp', UcosMemAbstract.MemErrNone) => mp_nbr_free mp' = Suc (mp_nbr_free mp)
         | _ => False)"
  using assms by (rule mem_put_abs_success_nbr_free_suc)

theorem safety_mem_put_full_no_change:
  assumes "mp_nbr_free mp \<ge> mp_nbr_max mp"
  shows "mem_put_abs (Some mp) (Some blk) = (Some mp, UcosMemAbstract.MemErrFull)"
  using assms by (rule mem_put_abs_full_no_change)

theorem safety_mem_put_preserves_inv_if_fresh:
  assumes "mem_model_inv mp"
      and "mp_nbr_free mp < mp_nbr_max mp"
      and "blk \<notin> set (mp_free_blocks mp)"
      and "\<not> mp_created mp \<or> blk \<in> partition_block_domain mp"
  shows "(case mem_put_abs (Some mp) (Some blk) of
           (Some mp', UcosMemAbstract.MemErrNone) => mem_model_inv mp'
         | _ => False)"
  using assms by (rule mem_put_abs_preserves_inv_if_fresh)

subsection "Liveness: progress properties"

theorem liveness_mem_create_progress:
  assumes "\<not> n_blks < 2"
      and "valid_create_addr base"
      and "valid_block_size blk_size"
  shows "\<exists>mp'. mem_create_abs mp p_name (Some base) n_blks blk_size = (mp', UcosMemAbstract.MemErrNone)"
  using assms by (rule mem_create_abs_progress_exists)

theorem liveness_mem_get_progress_step:
  assumes "mp_free_blocks mp = blk # rest"
    shows "mem_get_abs (Some mp) =
         (Some blk,
          Some (mp \<lparr> mp_free_blocks := rest,
                       mp_free_list_ptr := head_addr rest,
                       mp_nbr_free := length rest \<rparr>),
      UcosMemAbstract.MemErrNone)"
  using assms by (rule mem_get_abs_progress)

theorem liveness_mem_get_progress:
  assumes "mp_free_blocks mp \<noteq> []"
  shows "\<exists>blk mp'. mem_get_abs (Some mp) = (Some blk, Some mp', UcosMemAbstract.MemErrNone)"
  using assms by (rule mem_get_abs_progress_exists)

theorem liveness_mem_put_progress_step:
  assumes "mp_nbr_free mp < mp_nbr_max mp"
    shows "mem_put_abs (Some mp) (Some blk) =
         (Some (mp \<lparr> mp_free_blocks := blk # mp_free_blocks mp,
                      mp_free_list_ptr := head_addr (blk # mp_free_blocks mp),
                      mp_nbr_free := length (blk # mp_free_blocks mp) \<rparr>),
      UcosMemAbstract.MemErrNone)"
  using assms by (rule mem_put_abs_progress)

theorem liveness_mem_put_progress:
  assumes "mp_nbr_free mp < mp_nbr_max mp"
  shows "\<exists>mp'. mem_put_abs (Some mp) (Some blk) = (Some mp', UcosMemAbstract.MemErrNone)"
  using assms by (rule mem_put_abs_progress_exists)

subsection "Executable (Haskell) layer: safety"

theorem safety_osMemCreate_success_err_none:
  assumes "\<not> n_blks < 2"
      and "valid_create_addr base"
      and "valid_block_size blk_size"
  shows "snd (UcosMemModel_H.osMemCreate mp_exec (to_exec_addr_opt p_name)
            (Some (to_exec_addr base)) (to_exec_qty n_blks) (to_exec_size blk_size))
        = UcosMemModel_H.MemErrNone"
  using assms by (simp add: osMemCreate_success)

theorem safety_osMemGet_nonempty:
  assumes "UcosMemModel_H.memFreeList mem = blk # rest"
  shows "UcosMemModel_H.osMemGet (Some mem) =
         (Some blk, Some (UcosMemModel_H.withMemFreeList mem rest), UcosMemModel_H.MemErrNone)"
  using assms by (rule osMemGet_nonempty)

theorem safety_osMemGet_nonempty_err_none:
  assumes "UcosMemModel_H.memFreeList mem = blk # rest"
  shows "snd (snd (UcosMemModel_H.osMemGet (Some mem))) = UcosMemModel_H.MemErrNone"
  using assms by (simp add: osMemGet_nonempty)

theorem safety_osMemPut_full:
  assumes "UcosMemModel_H.memNbrFree mem \<ge> UcosMemModel_H.memNbrMax mem"
  shows "UcosMemModel_H.osMemPut (Some mem) (Some (to_exec_addr blk)) =
         (Some mem, UcosMemModel_H.MemErrFull)"
  using assms by (rule osMemPut_full)

theorem safety_osMemPut_success:
  assumes "UcosMemModel_H.memNbrFree mem < UcosMemModel_H.memNbrMax mem"
  shows "UcosMemModel_H.osMemPut (Some mem) (Some (to_exec_addr blk)) =
         (Some (UcosMemModel_H.withMemFreeList mem
                 (to_exec_addr blk # UcosMemModel_H.memFreeList mem)),
          UcosMemModel_H.MemErrNone)"
  using assms by (rule osMemPut_success)

subsection "Executable (Haskell) layer: liveness"

theorem liveness_osMemCreate_progress:
  assumes "\<not> n_blks < 2"
      and "valid_create_addr base"
      and "valid_block_size blk_size"
  shows "\<exists>mem'. UcosMemModel_H.osMemCreate mp_exec (to_exec_addr_opt p_name)
           (Some (to_exec_addr base)) (to_exec_qty n_blks) (to_exec_size blk_size) =
           (mem', UcosMemModel_H.MemErrNone)"
  using assms by (auto simp add: osMemCreate_success)

theorem liveness_osMemGet_progress:
  assumes "UcosMemModel_H.memFreeList mem \<noteq> []"
  shows "\<exists>blk mem'. UcosMemModel_H.osMemGet (Some mem) =
         (Some blk, Some mem', UcosMemModel_H.MemErrNone)"
proof (cases "UcosMemModel_H.memFreeList mem")
  case Nil
  then show ?thesis
    using assms by simp
next
  case (Cons blk rest)
  then show ?thesis
    by (auto simp add: osMemGet_nonempty)
qed

theorem liveness_osMemPut_progress:
  assumes "UcosMemModel_H.memNbrFree mem < UcosMemModel_H.memNbrMax mem"
  shows "\<exists>mem'. UcosMemModel_H.osMemPut (Some mem) (Some (to_exec_addr blk)) =
         (Some mem', UcosMemModel_H.MemErrNone)"
  using assms by (auto simp add: osMemPut_success)

end
