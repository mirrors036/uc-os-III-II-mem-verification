theory UcosMem_Safety_Liveness
imports
  UcosMemAbstract
  UcosMemRefinement
begin

lemma safety_mem_create_success_err_none:
  assumes "\<not> n_blks < 2" and "valid_create_addr base" and "valid_block_size blk_size"
  shows "snd (mem_create_abs mp p_name (Some base) n_blks blk_size) = UcosMemAbstract.MemErrNone"
  using assms by (simp add: mem_create_abs_def valid_create_addr_def valid_block_size_def)

lemma safety_mem_get_nonempty_err_none:
  assumes "mp_free_blocks mp = blk # rest"
  shows "snd (snd (mem_get_abs (Some mp))) = UcosMemAbstract.MemErrNone"
  using assms by (simp add: mem_get_abs_def split: option.splits)

lemma safety_osMemCreate_success_err_none:
  assumes "\<not> n_blks < 2" and "valid_create_addr base" and "valid_block_size blk_size"
  shows "snd (UcosMemModel_H.osMemCreate (to_exec_addr_opt (Some base))
           (to_exec_qty n_blks) (to_exec_size blk_size)) = UcosMemModel_H.MemErrNone"
  using assms by (auto simp: UcosMemModel_H.osMemCreate_def to_exec_addr_opt_def to_exec_qty_def to_exec_size_def to_exec_addr_def valid_create_addr_def valid_block_size_def mem_ptr_size_def Ucos2MemSupport.pointerSize_def Ucos2MemSupport.validCreateAddr_def Ucos2MemSupport.validBlockSize_def of_nat_less_iff split: option.splits if_splits)

lemma safety_osMemGet_nonempty:
  assumes "UcosMemModel_H.memFreeList mem = blk # rest"
  shows "snd (snd (UcosMemModel_H.osMemGet (Some mem))) = UcosMemModel_H.MemErrNone"
  using assms by (simp add: UcosMemModel_H.osMemGet_def)

lemma safety_osMemPut_full:
  assumes "UcosMemModel_H.memNbrFree mem \<ge> UcosMemModel_H.memNbrMax mem"
  shows "UcosMemModel_H.osMemPut (Some mem) (Some (to_exec_addr blk)) =
         (Some mem, UcosMemModel_H.MemErrFull)"
  using assms by (simp add: UcosMemModel_H.osMemPut_def)

lemma safety_osMemPut_success:
  assumes "UcosMemModel_H.memNbrFree mem < UcosMemModel_H.memNbrMax mem"
  shows "UcosMemModel_H.osMemPut (Some mem) (Some (to_exec_addr blk)) =
         (Some (mem \<lparr> UcosMemModel_H.memFreeList := to_exec_addr blk # UcosMemModel_H.memFreeList mem,
                     UcosMemModel_H.memNbrFree := UcosMemModel_H.memNbrFree mem + 1 \<rparr>),
           UcosMemModel_H.MemErrNone)"
  using assms by (simp add: UcosMemModel_H.osMemPut_def)

lemma liveness_mem_create_progress:
  assumes "\<not> n_blks < 2" and "valid_create_addr base" and "valid_block_size blk_size"
  shows "\<exists>mp'. mem_create_abs mp p_name (Some base) n_blks blk_size = (mp', UcosMemAbstract.MemErrNone)"
  using assms by (auto simp: mem_create_abs_def valid_create_addr_def valid_block_size_def)

lemma liveness_mem_get_progress:
  assumes "mp_free_blocks mp \<noteq> []"
  shows "\<exists>blk mp'. mem_get_abs (Some mp) = (Some blk, Some mp', UcosMemAbstract.MemErrNone)"
  using assms by (cases "mp_free_blocks mp") (auto simp: mem_get_abs_def)

lemma liveness_mem_put_progress:
  assumes "mp_nbr_free mp < mp_nbr_max mp"
  shows "\<exists>mp'. mem_put_abs (Some mp) (Some blk) = (Some mp', UcosMemAbstract.MemErrNone)"
  using assms by (auto simp: mem_put_abs_def)

end
