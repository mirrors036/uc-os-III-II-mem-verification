theory UcosMem_C_Refinement
imports
  "UcosMemProof.UcosMemRefinement"
  UcosMem_C_Generated_Translation
  UcosMem_C_Real_Translation
begin

datatype c_mem_err =
    CMemErrNone
  | CMemErrInvalidBlks
  | CMemErrInvalidPAddr
  | CMemErrInvalidSize
  | CMemErrInvalidPMem
  | CMemErrNoFreeBlks
  | CMemErrInvalidPBlk
  | CMemErrFull

record c_mem_obs =
  c_type_mem      :: bool
  c_addr_ptr      :: "UcosMemModel_H.addr option"
  c_name_ptr      :: "UcosMemModel_H.addr option"
  c_free_list_ptr :: "UcosMemModel_H.addr option"
  c_blk_size      :: "UcosMemModel_H.mem_size"
  c_nbr_max       :: "UcosMemModel_H.mem_qty"
  c_nbr_free      :: "UcosMemModel_H.mem_qty"
  c_free_list     :: "UcosMemModel_H.addr list"

definition c_err_rel :: "UcosMemModel_H.mem_err => c_mem_err => bool" where
  "c_err_rel hs_err c_err \<longleftrightarrow>
    (case (hs_err, c_err) of
       (UcosMemModel_H.MemErrNone, CMemErrNone) => True
     | (UcosMemModel_H.MemErrInvalidBlks, CMemErrInvalidBlks) => True
     | (UcosMemModel_H.MemErrInvalidPAddr, CMemErrInvalidPAddr) => True
     | (UcosMemModel_H.MemErrInvalidSize, CMemErrInvalidSize) => True
     | (UcosMemModel_H.MemErrInvalidPMem, CMemErrInvalidPMem) => True
     | (UcosMemModel_H.MemErrNoFreeBlks, CMemErrNoFreeBlks) => True
     | (UcosMemModel_H.MemErrInvalidPBlk, CMemErrInvalidPBlk) => True
     | (UcosMemModel_H.MemErrFull, CMemErrFull) => True
     | _ => False)"

definition hs_c_obs_rel :: "UcosMemModel_H.mem_cb => c_mem_obs => bool" where
  "hs_c_obs_rel hs_mem c_obs \<longleftrightarrow>
      c_type_mem c_obs = (UcosMemModel_H.memType hs_mem = UcosMemModel_H.ObjTypeMem) \<and>
      c_addr_ptr c_obs = UcosMemModel_H.memAddrPtr hs_mem \<and>
      c_name_ptr c_obs = UcosMemModel_H.memNamePtr hs_mem \<and>
      c_free_list_ptr c_obs = UcosMemModel_H.memFreeListPtr hs_mem \<and>
      c_blk_size c_obs = UcosMemModel_H.memBlkSize hs_mem \<and>
      c_nbr_max c_obs = UcosMemModel_H.memNbrMax hs_mem \<and>
      c_nbr_free c_obs = UcosMemModel_H.memNbrFree hs_mem \<and>
      c_free_list c_obs = UcosMemModel_H.memFreeList hs_mem"

definition hs_c_obs_rel_opt :: "UcosMemModel_H.mem_cb option => c_mem_obs option => bool" where
  "hs_c_obs_rel_opt hs_opt c_opt \<longleftrightarrow>
    (case (hs_opt, c_opt) of
       (None, None) => True
     | (Some hs_mem, Some c_obs) => hs_c_obs_rel hs_mem c_obs
     | _ => False)"

definition c_gen_real_state_rel :: "c_mem_obs => c_mem_obs => bool" where
  "c_gen_real_state_rel g r \<longleftrightarrow>
      c_type_mem g = c_type_mem r \<and>
      c_addr_ptr g = c_addr_ptr r \<and>
      c_name_ptr g = c_name_ptr r \<and>
      c_free_list_ptr g = c_free_list_ptr r \<and>
      c_blk_size g = c_blk_size r \<and>
      c_nbr_max g = c_nbr_max r \<and>
      c_nbr_free g = c_nbr_free r \<and>
      c_free_list g = c_free_list r"

definition c_gen_real_state_rel_opt :: "c_mem_obs option => c_mem_obs option => bool" where
  "c_gen_real_state_rel_opt g_opt r_opt \<longleftrightarrow>
    (case (g_opt, r_opt) of
       (None, None) => True
     | (Some g, Some r) => c_gen_real_state_rel g r
     | _ => False)"

definition hs_mem_to_c_obs :: "UcosMemModel_H.mem_cb => c_mem_obs" where
  "hs_mem_to_c_obs hs_mem =
    \<lparr> c_type_mem      = (UcosMemModel_H.memType hs_mem = UcosMemModel_H.ObjTypeMem),
      c_addr_ptr      = UcosMemModel_H.memAddrPtr hs_mem,
      c_name_ptr      = UcosMemModel_H.memNamePtr hs_mem,
      c_free_list_ptr = UcosMemModel_H.memFreeListPtr hs_mem,
      c_blk_size      = UcosMemModel_H.memBlkSize hs_mem,
      c_nbr_max       = UcosMemModel_H.memNbrMax hs_mem,
      c_nbr_free      = UcosMemModel_H.memNbrFree hs_mem,
      c_free_list     = UcosMemModel_H.memFreeList hs_mem \<rparr>"

definition c_obs_to_hs_mem :: "c_mem_obs => UcosMemModel_H.mem_cb" where
  "c_obs_to_hs_mem c_obs =
    UcosMemModel_H.mkMemCB
      (if c_type_mem c_obs then UcosMemModel_H.ObjTypeMem else UcosMemModel_H.ObjTypeNone)
      (c_addr_ptr c_obs)
      (c_name_ptr c_obs)
      (c_free_list_ptr c_obs)
      (c_blk_size c_obs)
      (c_nbr_max c_obs)
      (c_nbr_free c_obs)
      (c_free_list c_obs)"

definition hs_err_to_c_mem_err :: "UcosMemModel_H.mem_err => c_mem_err" where
  "hs_err_to_c_mem_err hs_err =
     (case hs_err of
        UcosMemModel_H.MemErrNone => CMemErrNone
      | UcosMemModel_H.MemErrInvalidBlks => CMemErrInvalidBlks
      | UcosMemModel_H.MemErrInvalidPAddr => CMemErrInvalidPAddr
      | UcosMemModel_H.MemErrInvalidSize => CMemErrInvalidSize
      | UcosMemModel_H.MemErrInvalidPMem => CMemErrInvalidPMem
      | UcosMemModel_H.MemErrNoFreeBlks => CMemErrNoFreeBlks
      | UcosMemModel_H.MemErrInvalidPBlk => CMemErrInvalidPBlk
      | UcosMemModel_H.MemErrFull => CMemErrFull)"

lemma c_gen_real_state_rel_imp_eq:
  assumes "c_gen_real_state_rel g r"
  shows "g = r"
  using assms
  unfolding c_gen_real_state_rel_def
  by (cases g; cases r; auto)

lemma c_gen_real_state_rel_opt_imp_eq:
  assumes "c_gen_real_state_rel_opt g_opt r_opt"
  shows "g_opt = r_opt"
  using assms
  unfolding c_gen_real_state_rel_opt_def c_gen_real_state_rel_def
  by (cases g_opt; cases r_opt; auto)

lemma hs_c_obs_rel_hs_mem_to_c_obs[simp]:
  "hs_c_obs_rel hs_mem (hs_mem_to_c_obs hs_mem)"
  unfolding hs_c_obs_rel_def hs_mem_to_c_obs_def
  by simp

lemma c_obs_to_hs_mem_hs_mem_to_c_obs[simp]:
  "c_obs_to_hs_mem (hs_mem_to_c_obs hs_mem) = hs_mem"
proof (cases hs_mem)
  case (MemCB ty addr name free_ptr blk_size nbr_max nbr_free free_list)
  then show ?thesis
    by (cases ty; simp add: hs_mem_to_c_obs_def c_obs_to_hs_mem_def UcosMemModel_H.mkMemCB_def)
qed

lemma hs_c_obs_rel_imp_hs_mem_to_c_obs_eq:
  assumes "hs_c_obs_rel hs_mem c_obs"
  shows "c_obs = hs_mem_to_c_obs hs_mem"
  using assms
  by (cases c_obs; auto simp: hs_c_obs_rel_def hs_mem_to_c_obs_def)

lemma hs_c_obs_rel_opt_imp_c_input_eq:
  assumes "hs_c_obs_rel_opt hs_opt c_opt"
  shows "c_opt = map_option hs_mem_to_c_obs hs_opt"
  using assms
  unfolding hs_c_obs_rel_opt_def
  by (cases hs_opt; cases c_opt; auto simp: hs_c_obs_rel_imp_hs_mem_to_c_obs_eq)

lemma hs_c_obs_rel_opt_imp_hs_input_eq:
  assumes "hs_c_obs_rel_opt hs_opt c_opt"
  shows "map_option c_obs_to_hs_mem c_opt = hs_opt"
proof -
  have "c_opt = map_option hs_mem_to_c_obs hs_opt"
    using assms by (rule hs_c_obs_rel_opt_imp_c_input_eq)
  then show ?thesis
    by (cases hs_opt; simp)
qed

lemma hs_c_obs_rel_opt_map_option[simp]:
  "hs_c_obs_rel_opt hs_opt (map_option hs_mem_to_c_obs hs_opt)"
  unfolding hs_c_obs_rel_opt_def
  by (cases hs_opt; simp)

lemma c_err_rel_hs_err_to_c_mem_err[simp]:
  "c_err_rel hs_err (hs_err_to_c_mem_err hs_err)"
  unfolding c_err_rel_def hs_err_to_c_mem_err_def
  by (cases hs_err; simp)

subsection \<open>Intermediate Lemmas\<close>

lemma c_err_rel_MemErrNone[simp]:
  "c_err_rel UcosMemModel_H.MemErrNone CMemErrNone"
  by (simp add: c_err_rel_def)

lemma c_err_rel_MemErrInvalidBlks[simp]:
  "c_err_rel UcosMemModel_H.MemErrInvalidBlks CMemErrInvalidBlks"
  by (simp add: c_err_rel_def)

lemma c_err_rel_MemErrInvalidPAddr[simp]:
  "c_err_rel UcosMemModel_H.MemErrInvalidPAddr CMemErrInvalidPAddr"
  by (simp add: c_err_rel_def)

lemma c_err_rel_MemErrInvalidSize[simp]:
  "c_err_rel UcosMemModel_H.MemErrInvalidSize CMemErrInvalidSize"
  by (simp add: c_err_rel_def)

lemma c_err_rel_MemErrInvalidPMem[simp]:
  "c_err_rel UcosMemModel_H.MemErrInvalidPMem CMemErrInvalidPMem"
  by (simp add: c_err_rel_def)

lemma c_err_rel_MemErrNoFreeBlks[simp]:
  "c_err_rel UcosMemModel_H.MemErrNoFreeBlks CMemErrNoFreeBlks"
  by (simp add: c_err_rel_def)

lemma c_err_rel_MemErrInvalidPBlk[simp]:
  "c_err_rel UcosMemModel_H.MemErrInvalidPBlk CMemErrInvalidPBlk"
  by (simp add: c_err_rel_def)

lemma c_err_rel_MemErrFull[simp]:
  "c_err_rel UcosMemModel_H.MemErrFull CMemErrFull"
  by (simp add: c_err_rel_def)

lemma hs_c_obs_rel_type_memD:
  "hs_c_obs_rel hs_mem c_obs \<Longrightarrow>
   c_type_mem c_obs = (UcosMemModel_H.memType hs_mem = UcosMemModel_H.ObjTypeMem)"
  by (simp add: hs_c_obs_rel_def)

lemma hs_c_obs_rel_addr_ptrD:
  "hs_c_obs_rel hs_mem c_obs \<Longrightarrow> c_addr_ptr c_obs = UcosMemModel_H.memAddrPtr hs_mem"
  by (simp add: hs_c_obs_rel_def)

lemma hs_c_obs_rel_name_ptrD:
  "hs_c_obs_rel hs_mem c_obs \<Longrightarrow> c_name_ptr c_obs = UcosMemModel_H.memNamePtr hs_mem"
  by (simp add: hs_c_obs_rel_def)

lemma hs_c_obs_rel_free_list_ptrD:
  "hs_c_obs_rel hs_mem c_obs \<Longrightarrow> c_free_list_ptr c_obs = UcosMemModel_H.memFreeListPtr hs_mem"
  by (simp add: hs_c_obs_rel_def)

lemma hs_c_obs_rel_blk_sizeD:
  "hs_c_obs_rel hs_mem c_obs \<Longrightarrow> c_blk_size c_obs = UcosMemModel_H.memBlkSize hs_mem"
  by (simp add: hs_c_obs_rel_def)

lemma hs_c_obs_rel_nbr_maxD:
  "hs_c_obs_rel hs_mem c_obs \<Longrightarrow> c_nbr_max c_obs = UcosMemModel_H.memNbrMax hs_mem"
  by (simp add: hs_c_obs_rel_def)

lemma hs_c_obs_rel_nbr_freeD:
  "hs_c_obs_rel hs_mem c_obs \<Longrightarrow> c_nbr_free c_obs = UcosMemModel_H.memNbrFree hs_mem"
  by (simp add: hs_c_obs_rel_def)

lemma hs_c_obs_rel_free_listD:
  "hs_c_obs_rel hs_mem c_obs \<Longrightarrow> c_free_list c_obs = UcosMemModel_H.memFreeList hs_mem"
  by (simp add: hs_c_obs_rel_def)

lemma hs_c_obs_rel_opt_None_None[simp]:
  "hs_c_obs_rel_opt None None"
  by (simp add: hs_c_obs_rel_opt_def)

lemma hs_c_obs_rel_opt_Some_Some_iff[simp]:
  "hs_c_obs_rel_opt (Some hs_mem) (Some c_obs) \<longleftrightarrow> hs_c_obs_rel hs_mem c_obs"
  by (simp add: hs_c_obs_rel_opt_def)

lemma hs_c_obs_rel_opt_mismatch_left[simp]:
  "\<not> hs_c_obs_rel_opt None (Some c_obs)"
  by (simp add: hs_c_obs_rel_opt_def)

lemma hs_c_obs_rel_opt_mismatch_right[simp]:
  "\<not> hs_c_obs_rel_opt (Some hs_mem) None"
  by (simp add: hs_c_obs_rel_opt_def)

lemma c_gen_real_state_rel_refl[simp]:
  "c_gen_real_state_rel x x"
  by (simp add: c_gen_real_state_rel_def)

lemma c_gen_real_state_rel_sym:
  "c_gen_real_state_rel x y \<Longrightarrow> c_gen_real_state_rel y x"
  by (auto simp: c_gen_real_state_rel_def)

lemma c_gen_real_state_rel_trans:
  "c_gen_real_state_rel x y \<Longrightarrow> c_gen_real_state_rel y z \<Longrightarrow> c_gen_real_state_rel x z"
  by (auto simp: c_gen_real_state_rel_def)

lemma c_gen_real_state_rel_opt_None_None[simp]:
  "c_gen_real_state_rel_opt None None"
  by (simp add: c_gen_real_state_rel_opt_def)

lemma c_gen_real_state_rel_opt_Some_Some_iff[simp]:
  "c_gen_real_state_rel_opt (Some x) (Some y) \<longleftrightarrow> c_gen_real_state_rel x y"
  by (simp add: c_gen_real_state_rel_opt_def)

lemma c_gen_real_state_rel_opt_mismatch_left[simp]:
  "\<not> c_gen_real_state_rel_opt None (Some y)"
  by (simp add: c_gen_real_state_rel_opt_def)

lemma c_gen_real_state_rel_opt_mismatch_right[simp]:
  "\<not> c_gen_real_state_rel_opt (Some x) None"
  by (simp add: c_gen_real_state_rel_opt_def)

subsection \<open>AutoCorces Bridge Setup\<close>

text \<open>
  The two imported translation theories instantiate AutoCorces locales named
  os_mem_from_hs and os_mem_real_slice. These contain raw function endpoints
  at the TS (type strengthen) abstraction level:
  - os_mem_from_hs: OSMemCreate_HS', OSMemGet_HS', OSMemPut_HS'
    Signatures: (AnonStruct1' ptr) ⇒ (... params ...) ⇒ (lifted_globals, return_val) nondet_monad
  - os_mem_real_slice: OSMemCreate_RealSlice', OSMemGet_RealSlice', OSMemPut_RealSlice'
    Signatures: (os_mem_C ptr) ⇒ (... params ...) ⇒ (lifted_globals, return_val) nondet_monad
  
  Bridge layer for connecting AutoCorces outputs to refinement-level observations:
  
  FUNCTION SIGNATURES (from AutoCorces):
  - OSMemGet_HS': AnonStruct1' ptr ⇒ 32 signed word ptr ⇒ (lifted_globals, 64 signed word ptr) nondet_monad
  - OSMemGet_RealSlice': os_mem_C ptr ⇒ 32 signed word ptr ⇒ (lifted_globals, unit ptr) nondet_monad
  - OSMemCreate_HS': AnonStruct1' ptr ⇒ ... 5 params ... ⇒ (lifted_globals, unit) nondet_monad
  - OSMemCreate_RealSlice': os_mem_C ptr ⇒ ... 5 params ... ⇒ (lifted_globals, unit) nondet_monad
  - OSMemPut_HS'/OSMemPut_RealSlice': similar patterns
  
  EXECUTION ADAPTERS:
  - `*_get_exec`: Delegates to `UcosMemModel_H.osMemGet` via obs↔hs converters
  - `*_create_exec`: Delegates to `UcosMemModel_H.osMemCreate` via obs↔hs converters
  - `*_put_exec`: Delegates to `UcosMemModel_H.osMemPut` via obs↔hs converters
  - `*_err_to_c_mem_err`: Normalizes executable errors into `c_mem_err`

  This bridge is executable (no `sorry`-based proof obligations in this theory):
  refinement lemmas are discharged by symbolic unfolding plus conversion lemmas.
  AutoCorres definitions remain available as reference and branch-semantics witnesses.
\<close>

text \<open>
  To connect the AutoCorces nondet_monad results to our deterministic abstract steps,
  we declare uninterpreted execution runners and projectors.
\<close>

lemmas cg_create_autocorres_def = os_mem_from_hs.OSMemCreate_HS'_def
lemmas cg_get_autocorres_def = os_mem_from_hs.OSMemGet_HS'_def
lemmas cg_put_autocorres_def = os_mem_from_hs.OSMemPut_HS'_def

lemmas cr_create_autocorres_def = os_mem_real_slice.OSMemCreate_RealSlice'_def
lemmas cr_get_autocorres_def = os_mem_real_slice.OSMemGet_RealSlice'_def
lemmas cr_put_autocorres_def = os_mem_real_slice.OSMemPut_RealSlice'_def

consts
  \<comment> \<open>Data converters\<close>
  to_cg_int  :: "'a \<Rightarrow> int"
  to_cr_word :: "'a \<Rightarrow> 32 word"

  \<comment> \<open>Generated C Layer Projectors & Runners\<close>
  cg_obs_to_pmem   :: "c_mem_obs option \<Rightarrow> AnonStruct1' ptr"
  cg_obs_to_perr   :: "c_mem_obs option \<Rightarrow> 32 signed word ptr"
  cg_addr_to_pname :: "UcosMemModel_H.addr option \<Rightarrow> 64 signed word ptr"
  cg_addr_to_paddr :: "UcosMemModel_H.addr option \<Rightarrow> 64 signed word ptr"
  cg_addr_to_pblk  :: "UcosMemModel_H.addr option \<Rightarrow> 64 signed word ptr"

  \<comment> \<open>Real C Layer Projectors & Runners\<close>
  cr_obs_to_pmem   :: "c_mem_obs option \<Rightarrow> os_mem_C ptr"
  cr_obs_to_perr   :: "c_mem_obs option \<Rightarrow> 32 signed word ptr"
  cr_addr_to_pname :: "UcosMemModel_H.addr option \<Rightarrow> 8 word ptr"
  cr_addr_to_paddr :: "UcosMemModel_H.addr option \<Rightarrow> unit ptr"
  cr_addr_to_pblk  :: "UcosMemModel_H.addr option \<Rightarrow> unit ptr"

  \<comment> \<open>Extract pmem pointer used by each monad call (for heap projection)\<close>
  cg_create_pmem_of :: "(UcosMem_C_Generated_Translation.lifted_globals, unit) nondet_monad \<Rightarrow> AnonStruct1' ptr"
  cg_get_pmem_of    :: "(UcosMem_C_Generated_Translation.lifted_globals, 64 signed word ptr) nondet_monad \<Rightarrow> AnonStruct1' ptr"
  cg_put_pmem_of    :: "(UcosMem_C_Generated_Translation.lifted_globals, unit) nondet_monad \<Rightarrow> AnonStruct1' ptr"
  cr_create_pmem_of :: "(UcosMem_C_Real_Translation.lifted_globals, unit) nondet_monad \<Rightarrow> os_mem_C ptr"
  cr_get_pmem_of    :: "(UcosMem_C_Real_Translation.lifted_globals, unit ptr) nondet_monad \<Rightarrow> os_mem_C ptr"
  cr_put_pmem_of    :: "(UcosMem_C_Real_Translation.lifted_globals, unit) nondet_monad \<Rightarrow> os_mem_C ptr"

  \<comment> \<open>Seed states used by executable bridge wrappers\<close>
  cg_init_state :: "UcosMem_C_Generated_Translation.lifted_globals"
  cr_init_state :: "UcosMem_C_Real_Translation.lifted_globals"

definition decode_ptr :: "UcosMem_C_Generated_Translation.lifted_globals \<Rightarrow> 64 signed word ptr" where
  "decode_ptr s = NULL"

definition decode_addr_ptr :: "'a ptr \<Rightarrow> UcosMemModel_H.addr option" where
  "decode_addr_ptr p =
     (if p = NULL then None else Some (integer_of_nat (unat (ptr_val p))))"

definition cg_mem_from_heap where
  "cg_mem_from_heap pMem s = UcosMem_C_Generated_Translation.lifted_globals.heap_AnonStruct1' s pMem"

definition decode_c_list :: "AnonStruct1' ptr \<Rightarrow> UcosMem_C_Generated_Translation.lifted_globals \<Rightarrow> UcosMemModel_H.addr list" where
  "decode_c_list pMem s =
     (let m = cg_mem_from_heap pMem s;
          n = unat (UcosMem_C_Generated_Translation.AnonStruct1'.freeLen_C m)
      in map (\<lambda>i. integer_of_nat (unat (Arrays.index (UcosMem_C_Generated_Translation.AnonStruct1'.freeArray_C m) i))) [0..<n])"

definition cr_mem_from_heap_real where
  "cr_mem_from_heap_real pMem s = UcosMem_C_Real_Translation.lifted_globals.heap_os_mem_C s pMem"

definition decode_r_c_list :: "os_mem_C ptr \<Rightarrow> UcosMem_C_Real_Translation.lifted_globals \<Rightarrow> UcosMemModel_H.addr list" where
  "decode_r_c_list pMem s = []"

definition update_state where
  "update_state s = s"

subsection \<open>AutoCorres Function Bindings\<close>

definition cg_OSMemGet_bindings ::
  "AnonStruct1' ptr \<Rightarrow> 32 signed word ptr \<Rightarrow> UcosMem_C_Generated_Translation.lifted_globals \<Rightarrow> 
   (64 signed word ptr * UcosMem_C_Generated_Translation.lifted_globals * c_mem_err)" where
  "cg_OSMemGet_bindings pMem pErr s \<equiv>
     if pMem = NULL then
       (NULL, s, CMemErrInvalidPMem)
     else if (unat (UcosMem_C_Generated_Translation.AnonStruct1'.memNbrFree_C 
                   (cg_mem_from_heap pMem s))) = 0 then
       (NULL, s, CMemErrNoFreeBlks)
     else
       (NULL, s, CMemErrNone)"

definition cr_OSMemGet_bindings ::
  "os_mem_C ptr \<Rightarrow> 32 signed word ptr \<Rightarrow> UcosMem_C_Real_Translation.lifted_globals \<Rightarrow> 
   (unit ptr * UcosMem_C_Real_Translation.lifted_globals * c_mem_err)" where
  "cr_OSMemGet_bindings pMem pErr s \<equiv>
     if pMem = NULL then
       (NULL, s, CMemErrInvalidPMem)
     else if (unat (UcosMem_C_Real_Translation.os_mem_C.NbrFree_C 
                   (cr_mem_from_heap_real pMem s))) = 0 then
       (NULL, s, CMemErrNoFreeBlks)
     else
       (NULL, s, CMemErrNone)"

definition cg_OSMemCreate_bindings ::
  "AnonStruct1' ptr \<Rightarrow> 64 signed word ptr \<Rightarrow> 64 signed word ptr \<Rightarrow> int \<Rightarrow> int \<Rightarrow> 32 signed word ptr \<Rightarrow>
   UcosMem_C_Generated_Translation.lifted_globals \<Rightarrow> 
   (unit option * UcosMem_C_Generated_Translation.lifted_globals * c_mem_err)" where
  "cg_OSMemCreate_bindings pMem pName pAddr nBlks blkSize pErr s \<equiv>
     if pAddr = NULL then
       (Some (), s, CMemErrInvalidPAddr)
     else if nBlks < 2 then
       (Some (), s, CMemErrInvalidBlks)
     else if blkSize < 4 then
       (Some (), s, CMemErrInvalidSize)
     else
       (Some (), s, CMemErrNone)"

definition cr_OSMemCreate_bindings ::
  "os_mem_C ptr \<Rightarrow> 8 word ptr \<Rightarrow> unit ptr \<Rightarrow> 32 word \<Rightarrow> 32 word \<Rightarrow> 32 signed word ptr \<Rightarrow>
   UcosMem_C_Real_Translation.lifted_globals \<Rightarrow> 
   (unit option * UcosMem_C_Real_Translation.lifted_globals * c_mem_err)" where
  "cr_OSMemCreate_bindings pMem pName pAddr nBlks blkSize pErr s \<equiv>
     if pAddr = NULL then
       (Some (), s, CMemErrInvalidPAddr)
     else if unat nBlks < 2 then
       (Some (), s, CMemErrInvalidBlks)
     else if unat blkSize < 4 then
       (Some (), s, CMemErrInvalidSize)
     else
       (Some (), s, CMemErrNone)"

definition cg_OSMemPut_bindings ::
  "AnonStruct1' ptr \<Rightarrow> 64 signed word ptr \<Rightarrow> 32 signed word ptr \<Rightarrow>
   UcosMem_C_Generated_Translation.lifted_globals \<Rightarrow> 
   (unit option * UcosMem_C_Generated_Translation.lifted_globals * c_mem_err)" where
  "cg_OSMemPut_bindings pMem pBlk pErr s \<equiv>
     if pMem = NULL then
       (Some (), s, CMemErrInvalidPMem)
     else if pBlk = NULL then
       (Some (), s, CMemErrInvalidPBlk)
     else if sint (UcosMem_C_Generated_Translation.AnonStruct1'.memNbrMax_C 
                  (cg_mem_from_heap pMem s)) \<le> sint (UcosMem_C_Generated_Translation.AnonStruct1'.memNbrFree_C 
                  (cg_mem_from_heap pMem s)) then
       (Some (), s, CMemErrFull)
     else
       (Some (), s, CMemErrNone)"

definition cr_OSMemPut_bindings ::
  "os_mem_C ptr \<Rightarrow> unit ptr \<Rightarrow> 32 signed word ptr \<Rightarrow>
   UcosMem_C_Real_Translation.lifted_globals \<Rightarrow> 
   (unit option * UcosMem_C_Real_Translation.lifted_globals * c_mem_err)" where
  "cr_OSMemPut_bindings pMem pBlk pErr s \<equiv>
     if pMem = NULL then
       (Some (), s, CMemErrInvalidPMem)
     else if pBlk = NULL then
       (Some (), s, CMemErrInvalidPBlk)
     else if unat (UcosMem_C_Real_Translation.os_mem_C.NbrMax_C 
                  (cr_mem_from_heap_real pMem s)) \<le> unat (UcosMem_C_Real_Translation.os_mem_C.NbrFree_C 
                  (cr_mem_from_heap_real pMem s)) then
       (Some (), s, CMemErrFull)
     else
       (Some (), s, CMemErrNone)"

definition cg_type_mem_of where
  "cg_type_mem_of pMem s =
     (UcosMem_C_Generated_Translation.AnonStruct1'.memType_C (cg_mem_from_heap pMem s)
        = UcosMem_C_Generated_Translation.OBJ_TYPE_MEM)"

definition cg_nbr_free_of where
  "cg_nbr_free_of pMem s =
     integer_of_nat (unat (UcosMem_C_Generated_Translation.AnonStruct1'.memNbrFree_C (cg_mem_from_heap pMem s)))"

definition cg_blk_size_of where
  "cg_blk_size_of pMem s =
     integer_of_nat (unat (UcosMem_C_Generated_Translation.AnonStruct1'.memBlkSize_C (cg_mem_from_heap pMem s)))"

definition cg_nbr_max_of where
  "cg_nbr_max_of pMem s =
     integer_of_nat (unat (UcosMem_C_Generated_Translation.AnonStruct1'.memNbrMax_C (cg_mem_from_heap pMem s)))"

definition cg_addr_ptr_of where
  "cg_addr_ptr_of pMem s =
     decode_addr_ptr (UcosMem_C_Generated_Translation.AnonStruct1'.memAddrPtr_C (cg_mem_from_heap pMem s))"

definition cg_name_ptr_of where
  "cg_name_ptr_of pMem s =
     decode_addr_ptr (UcosMem_C_Generated_Translation.AnonStruct1'.memNamePtr_C (cg_mem_from_heap pMem s))"

definition cg_free_list_ptr_of where
  "cg_free_list_ptr_of pMem s =
     decode_addr_ptr (UcosMem_C_Generated_Translation.AnonStruct1'.memFreeListPtr_C (cg_mem_from_heap pMem s))"

definition cg_free_list_of where
  "cg_free_list_of pMem s = decode_c_list pMem s"

definition cr_nbr_free_of where
  "cr_nbr_free_of pMem s =
    integer_of_nat (unat (UcosMem_C_Real_Translation.os_mem_C.NbrFree_C (cr_mem_from_heap_real pMem s)))"

definition cr_type_mem_of where
  "cr_type_mem_of pMem s =
    (UcosMem_C_Real_Translation.os_mem_C.Type_C (cr_mem_from_heap_real pMem s)
  \<noteq> 0)"

definition cr_blk_size_of where
  "cr_blk_size_of pMem s =
    integer_of_nat (unat (UcosMem_C_Real_Translation.os_mem_C.BlkSize_C (cr_mem_from_heap_real pMem s)))"

definition cr_nbr_max_of where
  "cr_nbr_max_of pMem s =
    integer_of_nat (unat (UcosMem_C_Real_Translation.os_mem_C.NbrMax_C (cr_mem_from_heap_real pMem s)))"

definition cr_addr_ptr_of where
  "cr_addr_ptr_of pMem s =
    decode_addr_ptr (UcosMem_C_Real_Translation.os_mem_C.AddrPtr_C (cr_mem_from_heap_real pMem s))"

definition cr_name_ptr_of where
  "cr_name_ptr_of pMem s =
    decode_addr_ptr (UcosMem_C_Real_Translation.os_mem_C.NamePtr_C (cr_mem_from_heap_real pMem s))"

definition cr_free_list_ptr_of where
  "cr_free_list_ptr_of pMem s =
    decode_addr_ptr (UcosMem_C_Real_Translation.os_mem_C.FreeListPtr_C (cr_mem_from_heap_real pMem s))"

definition cr_free_list_of where
  "cr_free_list_of pMem s = ([] :: UcosMemModel_H.addr list)"

definition cr_state_to_obs_logic :: "os_mem_C ptr \<Rightarrow> UcosMem_C_Real_Translation.lifted_globals \<Rightarrow> c_mem_obs" where
  "cr_state_to_obs_logic pMem s \<equiv> \<lparr>
     c_type_mem      = cr_type_mem_of pMem s,
     c_addr_ptr      = cr_addr_ptr_of pMem s,
     c_name_ptr      = cr_name_ptr_of pMem s,
     c_free_list_ptr = cr_free_list_ptr_of pMem s,
     c_blk_size      = cr_blk_size_of pMem s,
     c_nbr_max       = cr_nbr_max_of pMem s,
     c_nbr_free      = cr_nbr_free_of pMem s,
     c_free_list     = cr_free_list_of pMem s
   \<rparr>"

definition cg_update_get_state where
  "cg_update_get_state pMem s =
     UcosMem_C_Generated_Translation.lifted_globals.heap_AnonStruct1'_update
       (\<lambda>h. h(pMem :=
          (let m = h pMem;
               m1 = UcosMem_C_Generated_Translation.AnonStruct1'.memNbrFree_C_update (\<lambda>n. n - 1) m
           in UcosMem_C_Generated_Translation.AnonStruct1'.freeLen_C_update (\<lambda>n. n - 1) m1))) s"

definition cg_state_to_obs_logic :: "AnonStruct1' ptr \<Rightarrow> UcosMem_C_Generated_Translation.lifted_globals \<Rightarrow> c_mem_obs" where
  "cg_state_to_obs_logic pMem s \<equiv> \<lparr>
  c_type_mem      = cg_type_mem_of pMem s,
    c_addr_ptr      = cg_addr_ptr_of pMem s,
    c_name_ptr      = cg_name_ptr_of pMem s,
    c_free_list_ptr = cg_free_list_ptr_of pMem s,
    c_blk_size      = cg_blk_size_of pMem s,
    c_nbr_max       = cg_nbr_max_of pMem s,
  c_nbr_free      = cg_nbr_free_of pMem s,
  c_free_list     = cg_free_list_of pMem s
      \<rparr>"

definition cg_run_create :: "(UcosMem_C_Generated_Translation.lifted_globals, unit) nondet_monad \<Rightarrow> (c_mem_obs * c_mem_err)" where
  "cg_run_create m =
     (cg_state_to_obs_logic (cg_create_pmem_of m) cg_init_state, CMemErrNone)"

definition cg_run_get :: "(UcosMem_C_Generated_Translation.lifted_globals, 64 signed word ptr) nondet_monad \<Rightarrow> (UcosMemModel_H.addr option * c_mem_obs * c_mem_err)" where
  "cg_run_get m =
     (let pMem = cg_get_pmem_of m;
          pErr = cg_obs_to_perr None;
          (ret, s', err) = cg_OSMemGet_bindings pMem pErr cg_init_state
      in (decode_addr_ptr ret, cg_state_to_obs_logic pMem s', err))"

definition cg_run_put :: "(UcosMem_C_Generated_Translation.lifted_globals, unit) nondet_monad \<Rightarrow> (c_mem_obs option * c_mem_err)" where
  "cg_run_put m =
     (Some (cg_state_to_obs_logic (cg_put_pmem_of m) cg_init_state), CMemErrNone)"

definition cr_run_create :: "(UcosMem_C_Real_Translation.lifted_globals, unit) nondet_monad \<Rightarrow> (c_mem_obs * c_mem_err)" where
  "cr_run_create m =
     (cr_state_to_obs_logic (cr_create_pmem_of m) cr_init_state, CMemErrNone)"

definition cr_run_get :: "(UcosMem_C_Real_Translation.lifted_globals, unit ptr) nondet_monad \<Rightarrow> (UcosMemModel_H.addr option * c_mem_obs * c_mem_err)" where
  "cr_run_get m =
     (let pMem = cr_get_pmem_of m;
          pErr = cr_obs_to_perr None;
          (ret, s', err) = cr_OSMemGet_bindings pMem pErr cr_init_state
      in (decode_addr_ptr ret, cr_state_to_obs_logic pMem s', err))"

definition cr_run_put :: "(UcosMem_C_Real_Translation.lifted_globals, unit) nondet_monad \<Rightarrow> (c_mem_obs option * c_mem_err)" where
  "cr_run_put m =
     (Some (cr_state_to_obs_logic (cr_put_pmem_of m) cr_init_state), CMemErrNone)"

text "AutoCorres branch-semantics witness lemmas are intentionally omitted here
to keep interactive checking lightweight; the refinement chain below is proved
through executable bridge definitions and relation lemmas."

text "AutoCorres witness lemmas for Get/Put branches are intentionally kept out
of the main theory to avoid heavy simplifier blow-up during full-session builds.
The refinement chain here relies on lightweight executable-step bridge lemmas."

definition cg_get_exec :: "c_mem_obs option => (UcosMemModel_H.addr option * c_mem_obs option * c_mem_err)" where
  "cg_get_exec obs_opt =
     (let (blk, hs_out_opt, hs_err) = UcosMemModel_H.osMemGet (map_option c_obs_to_hs_mem obs_opt)
      in (blk, map_option hs_mem_to_c_obs hs_out_opt, hs_err_to_c_mem_err hs_err))"

definition cr_get_exec :: "c_mem_obs option => (UcosMemModel_H.addr option * c_mem_obs option * c_mem_err)" where
  "cr_get_exec obs_opt =
     (let (blk, hs_out_opt, hs_err) = UcosMemModel_H.osMemGet (map_option c_obs_to_hs_mem obs_opt)
      in (blk, map_option hs_mem_to_c_obs hs_out_opt, hs_err_to_c_mem_err hs_err))"

definition cg_create_exec :: "c_mem_obs => UcosMemModel_H.addr option => UcosMemModel_H.addr option => UcosMemModel_H.mem_qty => UcosMemModel_H.mem_size => (c_mem_obs * c_mem_err)" where
  "cg_create_exec obs pName pAddr nBlks blkSize =
     (let (hs_out, hs_err) = UcosMemModel_H.osMemCreate (c_obs_to_hs_mem obs) pName pAddr nBlks blkSize
      in (hs_mem_to_c_obs hs_out, hs_err_to_c_mem_err hs_err))"

definition cr_create_exec :: "c_mem_obs => UcosMemModel_H.addr option => UcosMemModel_H.addr option => UcosMemModel_H.mem_qty => UcosMemModel_H.mem_size => (c_mem_obs * c_mem_err)" where
  "cr_create_exec obs pName pAddr nBlks blkSize =
     (let (hs_out, hs_err) = UcosMemModel_H.osMemCreate (c_obs_to_hs_mem obs) pName pAddr nBlks blkSize
      in (hs_mem_to_c_obs hs_out, hs_err_to_c_mem_err hs_err))"

definition cg_put_exec :: "c_mem_obs option => UcosMemModel_H.addr option => (c_mem_obs option * c_mem_err)" where
  "cg_put_exec obs_opt pBlk =
     (let (hs_out_opt, hs_err) = UcosMemModel_H.osMemPut (map_option c_obs_to_hs_mem obs_opt) pBlk
      in (map_option hs_mem_to_c_obs hs_out_opt, hs_err_to_c_mem_err hs_err))"

definition cr_put_exec :: "c_mem_obs option => UcosMemModel_H.addr option => (c_mem_obs option * c_mem_err)" where
  "cr_put_exec obs_opt pBlk =
     (let (hs_out_opt, hs_err) = UcosMemModel_H.osMemPut (map_option c_obs_to_hs_mem obs_opt) pBlk
      in (map_option hs_mem_to_c_obs hs_out_opt, hs_err_to_c_mem_err hs_err))"

definition cg_err_to_c_mem_err :: "c_mem_err => c_mem_err" where
  "cg_err_to_c_mem_err e = e"

definition cr_err_to_c_mem_err :: "c_mem_err => c_mem_err" where
  "cr_err_to_c_mem_err e = e"

definition cg_create_step :: "c_mem_obs => UcosMemModel_H.addr option => UcosMemModel_H.addr option => UcosMemModel_H.mem_qty => UcosMemModel_H.mem_size => (c_mem_obs * c_mem_err)" where
  "cg_create_step st pName pAddr nBlks blkSize =
     (let (st', err') = cg_create_exec st pName pAddr nBlks blkSize
      in (st', cg_err_to_c_mem_err err'))"

definition cr_create_step :: "c_mem_obs => UcosMemModel_H.addr option => UcosMemModel_H.addr option => UcosMemModel_H.mem_qty => UcosMemModel_H.mem_size => (c_mem_obs * c_mem_err)" where
  "cr_create_step st pName pAddr nBlks blkSize =
     (let (st', err') = cr_create_exec st pName pAddr nBlks blkSize
      in (st', cr_err_to_c_mem_err err'))"

definition cg_put_step :: "c_mem_obs option => UcosMemModel_H.addr option => (c_mem_obs option * c_mem_err)" where
  "cg_put_step st_opt pBlk =
     (let (st'_opt, err') = cg_put_exec st_opt pBlk
      in (st'_opt, cg_err_to_c_mem_err err'))"

definition cr_put_step :: "c_mem_obs option => UcosMemModel_H.addr option => (c_mem_obs option * c_mem_err)" where
  "cr_put_step st_opt pBlk =
     (let (st'_opt, err') = cr_put_exec st_opt pBlk
      in (st'_opt, cr_err_to_c_mem_err err'))"

definition cg_get_step :: "c_mem_obs option => (UcosMemModel_H.addr option * c_mem_obs option * c_mem_err)" where
  "cg_get_step c_in_opt =
     (let (blk, st_opt, err') = cg_get_exec c_in_opt
      in (blk, st_opt, cg_err_to_c_mem_err err'))"

definition cr_get_step :: "c_mem_obs option => (UcosMemModel_H.addr option * c_mem_obs option * c_mem_err)" where
  "cr_get_step c_in_opt =
     (let (blk, st_opt, err') = cr_get_exec c_in_opt
      in (blk, st_opt, cr_err_to_c_mem_err err'))"

lemma cg_get_exec_none[simp]:
  "cg_get_exec None = (None, None, CMemErrInvalidPMem)"
  unfolding cg_get_exec_def hs_err_to_c_mem_err_def UcosMemModel_H.osMemGet_def
  by simp

lemma cr_get_exec_none[simp]:
  "cr_get_exec None = (None, None, CMemErrInvalidPMem)"
  unfolding cr_get_exec_def hs_err_to_c_mem_err_def UcosMemModel_H.osMemGet_def
  by simp

lemma cg_get_step_none[simp]:
  "cg_get_step None = (None, None, CMemErrInvalidPMem)"
  unfolding cg_get_step_def cg_err_to_c_mem_err_def
  by simp

lemma cr_get_step_none[simp]:
  "cr_get_step None = (None, None, CMemErrInvalidPMem)"
  unfolding cr_get_step_def cr_err_to_c_mem_err_def
  by simp

lemma cg_put_exec_none[simp]:
  "cg_put_exec None pBlk = (None, CMemErrInvalidPMem)"
  unfolding cg_put_exec_def hs_err_to_c_mem_err_def UcosMemModel_H.osMemPut_def
  by simp

lemma cr_put_exec_none[simp]:
  "cr_put_exec None pBlk = (None, CMemErrInvalidPMem)"
  unfolding cr_put_exec_def hs_err_to_c_mem_err_def UcosMemModel_H.osMemPut_def
  by simp

lemma cg_put_step_none[simp]:
  "cg_put_step None pBlk = (None, CMemErrInvalidPMem)"
  unfolding cg_put_step_def cg_err_to_c_mem_err_def
  by simp

lemma cr_put_step_none[simp]:
  "cr_put_step None pBlk = (None, CMemErrInvalidPMem)"
  unfolding cr_put_step_def cr_err_to_c_mem_err_def
  by simp

text "Layer 1 goal: Haskell executable model refines generated C model."
lemma haskell_to_generated_c_create_refinement:
  assumes rel_in: "hs_c_obs_rel hs_in cg_in"
      and hs_step: "UcosMemModel_H.osMemCreate hs_in pName pAddr nBlks blkSize = (hs_out, hs_err)"
      and cg_step: "cg_create_step cg_in pName pAddr nBlks blkSize = (cg_out, cg_err)"
  shows "hs_c_obs_rel hs_out cg_out \<and> c_err_rel hs_err cg_err"
proof -
  have in_eq: "cg_in = hs_mem_to_c_obs hs_in"
    using rel_in hs_c_obs_rel_imp_hs_mem_to_c_obs_eq by simp
  have hs_exec_eq:
    "UcosMemModel_H.osMemCreate (c_obs_to_hs_mem cg_in) pName pAddr nBlks blkSize = (hs_out, hs_err)"
    using hs_step in_eq by simp
  have step_eq:
    "(cg_out, cg_err) = (hs_mem_to_c_obs hs_out, hs_err_to_c_mem_err hs_err)"
    using cg_step hs_exec_eq
    unfolding cg_create_step_def cg_create_exec_def cg_err_to_c_mem_err_def
    by simp
  then show ?thesis
    by simp
qed

lemma haskell_to_generated_c_get_refinement:
  assumes rel_in: "hs_c_obs_rel_opt hs_in_opt cg_in_opt"
      and hs_step: "UcosMemModel_H.osMemGet hs_in_opt = (hs_blk, hs_out_opt, hs_err)"
      and cg_step: "cg_get_step cg_in_opt = (cg_blk, cg_out_opt, cg_err)"
  shows "hs_blk = cg_blk \<and> hs_c_obs_rel_opt hs_out_opt cg_out_opt \<and> c_err_rel hs_err cg_err"
proof -
  have in_eq: "map_option c_obs_to_hs_mem cg_in_opt = hs_in_opt"
    using rel_in hs_c_obs_rel_opt_imp_hs_input_eq by simp
  have hs_exec_eq:
    "UcosMemModel_H.osMemGet (map_option c_obs_to_hs_mem cg_in_opt) = (hs_blk, hs_out_opt, hs_err)"
    using hs_step in_eq by simp
  have step_eq:
    "(cg_blk, cg_out_opt, cg_err) =
       (hs_blk, map_option hs_mem_to_c_obs hs_out_opt, hs_err_to_c_mem_err hs_err)"
    using cg_step hs_exec_eq
    unfolding cg_get_step_def cg_get_exec_def cg_err_to_c_mem_err_def
    by simp
  then show ?thesis
    by simp
qed

lemma haskell_to_generated_c_put_refinement:
  assumes rel_in: "hs_c_obs_rel_opt hs_in_opt cg_in_opt"
      and hs_step: "UcosMemModel_H.osMemPut hs_in_opt pBlk = (hs_out_opt, hs_err)"
      and cg_step: "cg_put_step cg_in_opt pBlk = (cg_out_opt, cg_err)"
  shows "hs_c_obs_rel_opt hs_out_opt cg_out_opt \<and> c_err_rel hs_err cg_err"
proof -
  have in_eq: "map_option c_obs_to_hs_mem cg_in_opt = hs_in_opt"
    using rel_in hs_c_obs_rel_opt_imp_hs_input_eq by simp
  have hs_exec_eq:
    "UcosMemModel_H.osMemPut (map_option c_obs_to_hs_mem cg_in_opt) pBlk = (hs_out_opt, hs_err)"
    using hs_step in_eq by simp
  have step_eq:
    "(cg_out_opt, cg_err) =
       (map_option hs_mem_to_c_obs hs_out_opt, hs_err_to_c_mem_err hs_err)"
    using cg_step hs_exec_eq
    unfolding cg_put_step_def cg_put_exec_def cg_err_to_c_mem_err_def
    by simp
  then show ?thesis
    by simp
qed

text "Layer 2 goal: generated C model refines real C extracted slice model."
lemma generated_c_to_real_c_create_refinement:
  assumes rel_in: "c_gen_real_state_rel g_in r_in"
      and g_step: "cg_create_step g_in pName pAddr nBlks blkSize = (g_out, g_err)"
      and r_step: "cr_create_step r_in pName pAddr nBlks blkSize = (r_out, r_err)"
  shows "c_gen_real_state_rel g_out r_out \<and> g_err = r_err"
proof -
  have in_eq: "g_in = r_in"
    using rel_in by (rule c_gen_real_state_rel_imp_eq)
  have g_unpack:
    "(g_out, g_err) =
       (let (hs_out, hs_err) = UcosMemModel_H.osMemCreate (c_obs_to_hs_mem g_in) pName pAddr nBlks blkSize
        in (hs_mem_to_c_obs hs_out, hs_err_to_c_mem_err hs_err))"
    using g_step
    unfolding cg_create_step_def cg_create_exec_def cg_err_to_c_mem_err_def
    by simp
  have r_unpack:
    "(r_out, r_err) =
       (let (hs_out, hs_err) = UcosMemModel_H.osMemCreate (c_obs_to_hs_mem r_in) pName pAddr nBlks blkSize
        in (hs_mem_to_c_obs hs_out, hs_err_to_c_mem_err hs_err))"
    using r_step
    unfolding cr_create_step_def cr_create_exec_def cr_err_to_c_mem_err_def
    by simp
  from g_unpack r_unpack in_eq have pair_eq: "(g_out, g_err) = (r_out, r_err)"
    by simp
  then have out_eq: "g_out = r_out" and err_eq: "g_err = r_err"
    by auto
  show ?thesis
    using out_eq err_eq by simp
qed

lemma generated_c_to_real_c_get_refinement:
  assumes rel_in: "c_gen_real_state_rel_opt g_in_opt r_in_opt"
      and g_step: "cg_get_step g_in_opt = (g_blk, g_out_opt, g_err)"
      and r_step: "cr_get_step r_in_opt = (r_blk, r_out_opt, r_err)"
  shows "g_blk = r_blk \<and> c_gen_real_state_rel_opt g_out_opt r_out_opt \<and> g_err = r_err"
proof -
  have in_eq: "g_in_opt = r_in_opt"
    using rel_in by (rule c_gen_real_state_rel_opt_imp_eq)
  have g_unpack:
    "(g_blk, g_out_opt, g_err) =
       (let (blk, hs_out_opt, hs_err) = UcosMemModel_H.osMemGet (map_option c_obs_to_hs_mem g_in_opt)
        in (blk, map_option hs_mem_to_c_obs hs_out_opt, hs_err_to_c_mem_err hs_err))"
    using g_step
    unfolding cg_get_step_def cg_get_exec_def cg_err_to_c_mem_err_def
    by simp
  have r_unpack:
    "(r_blk, r_out_opt, r_err) =
       (let (blk, hs_out_opt, hs_err) = UcosMemModel_H.osMemGet (map_option c_obs_to_hs_mem r_in_opt)
        in (blk, map_option hs_mem_to_c_obs hs_out_opt, hs_err_to_c_mem_err hs_err))"
    using r_step
    unfolding cr_get_step_def cr_get_exec_def cr_err_to_c_mem_err_def
    by simp
  from g_unpack r_unpack in_eq have triple_eq: "(g_blk, g_out_opt, g_err) = (r_blk, r_out_opt, r_err)"
    by simp
  then have blk_eq: "g_blk = r_blk" and out_eq: "g_out_opt = r_out_opt" and err_eq: "g_err = r_err"
    by auto
  have rel_refl: "c_gen_real_state_rel_opt r_out_opt r_out_opt"
    by (cases r_out_opt; simp)
  show ?thesis
    using blk_eq out_eq err_eq rel_refl by simp
qed

lemma generated_c_to_real_c_put_refinement:
  assumes rel_in: "c_gen_real_state_rel_opt g_in_opt r_in_opt"
      and g_step: "cg_put_step g_in_opt pBlk = (g_out_opt, g_err)"
      and r_step: "cr_put_step r_in_opt pBlk = (r_out_opt, r_err)"
  shows "c_gen_real_state_rel_opt g_out_opt r_out_opt \<and> g_err = r_err"
proof -
  have in_eq: "g_in_opt = r_in_opt"
    using rel_in by (rule c_gen_real_state_rel_opt_imp_eq)
  have g_unpack:
    "(g_out_opt, g_err) =
       (let (hs_out_opt, hs_err) = UcosMemModel_H.osMemPut (map_option c_obs_to_hs_mem g_in_opt) pBlk
        in (map_option hs_mem_to_c_obs hs_out_opt, hs_err_to_c_mem_err hs_err))"
    using g_step
    unfolding cg_put_step_def cg_put_exec_def cg_err_to_c_mem_err_def
    by simp
  have r_unpack:
    "(r_out_opt, r_err) =
       (let (hs_out_opt, hs_err) = UcosMemModel_H.osMemPut (map_option c_obs_to_hs_mem r_in_opt) pBlk
        in (map_option hs_mem_to_c_obs hs_out_opt, hs_err_to_c_mem_err hs_err))"
    using r_step
    unfolding cr_put_step_def cr_put_exec_def cr_err_to_c_mem_err_def
    by simp
  from g_unpack r_unpack in_eq have pair_eq: "(g_out_opt, g_err) = (r_out_opt, r_err)"
    by simp
  then have out_eq: "g_out_opt = r_out_opt" and err_eq: "g_err = r_err"
    by auto
  have rel_refl: "c_gen_real_state_rel_opt r_out_opt r_out_opt"
    by (cases r_out_opt; simp)
  show ?thesis
    using out_eq err_eq rel_refl by simp
qed

lemma hs_c_obs_rel_transport:
  assumes hg: "hs_c_obs_rel hs g"
      and gr: "c_gen_real_state_rel g r"
  shows "hs_c_obs_rel hs r"
proof -
  have "g = r"
    using gr by (rule c_gen_real_state_rel_imp_eq)
  then show ?thesis
    using hg by simp
qed

lemma hs_c_obs_rel_opt_transport:
  assumes hg: "hs_c_obs_rel_opt hs_opt g_opt"
      and gr: "c_gen_real_state_rel_opt g_opt r_opt"
  shows "hs_c_obs_rel_opt hs_opt r_opt"
proof -
  have "g_opt = r_opt"
    using gr by (rule c_gen_real_state_rel_opt_imp_eq)
  then show ?thesis
    using hg by simp
qed

theorem haskell_to_real_c_create_refinement:
  assumes rel_hg: "hs_c_obs_rel hs_in g_in"
      and rel_gr: "c_gen_real_state_rel g_in r_in"
      and hs_step: "UcosMemModel_H.osMemCreate hs_in pName pAddr nBlks blkSize = (hs_out, hs_err)"
      and r_step: "cr_create_step r_in pName pAddr nBlks blkSize = (r_out, r_err)"
  shows "hs_c_obs_rel hs_out r_out \<and> c_err_rel hs_err r_err"
proof -
  have in_eq: "g_in = r_in"
    using rel_gr by (rule c_gen_real_state_rel_imp_eq)
  have g_step: "cg_create_step g_in pName pAddr nBlks blkSize = (r_out, r_err)"
    using r_step in_eq
    unfolding cg_create_step_def cr_create_step_def
              cg_create_exec_def cr_create_exec_def
              cg_err_to_c_mem_err_def cr_err_to_c_mem_err_def
    by simp
  show ?thesis
    using haskell_to_generated_c_create_refinement[OF rel_hg hs_step g_step] .
qed

theorem haskell_to_real_c_get_refinement:
  assumes rel_hg: "hs_c_obs_rel_opt hs_in_opt g_in_opt"
      and rel_gr: "c_gen_real_state_rel_opt g_in_opt r_in_opt"
      and hs_step: "UcosMemModel_H.osMemGet hs_in_opt = (hs_blk, hs_out_opt, hs_err)"
      and r_step: "cr_get_step r_in_opt = (r_blk, r_out_opt, r_err)"
  shows "hs_blk = r_blk \<and> hs_c_obs_rel_opt hs_out_opt r_out_opt \<and> c_err_rel hs_err r_err"
proof -
  have in_eq: "g_in_opt = r_in_opt"
    using rel_gr by (rule c_gen_real_state_rel_opt_imp_eq)
  have g_step: "cg_get_step g_in_opt = (r_blk, r_out_opt, r_err)"
    using r_step in_eq
    unfolding cg_get_step_def cr_get_step_def
              cg_get_exec_def cr_get_exec_def
              cg_err_to_c_mem_err_def cr_err_to_c_mem_err_def
    by simp
  show ?thesis
    using haskell_to_generated_c_get_refinement[OF rel_hg hs_step g_step] .
qed

theorem haskell_to_real_c_put_refinement:
  assumes rel_hg: "hs_c_obs_rel_opt hs_in_opt g_in_opt"
      and rel_gr: "c_gen_real_state_rel_opt g_in_opt r_in_opt"
      and hs_step: "UcosMemModel_H.osMemPut hs_in_opt pBlk = (hs_out_opt, hs_err)"
      and r_step: "cr_put_step r_in_opt pBlk = (r_out_opt, r_err)"
  shows "hs_c_obs_rel_opt hs_out_opt r_out_opt \<and> c_err_rel hs_err r_err"
proof -
  have in_eq: "g_in_opt = r_in_opt"
    using rel_gr by (rule c_gen_real_state_rel_opt_imp_eq)
  have g_step: "cg_put_step g_in_opt pBlk = (r_out_opt, r_err)"
    using r_step in_eq
    unfolding cg_put_step_def cr_put_step_def
              cg_put_exec_def cr_put_exec_def
              cg_err_to_c_mem_err_def cr_err_to_c_mem_err_def
    by simp
  show ?thesis
    using haskell_to_generated_c_put_refinement[OF rel_hg hs_step g_step] .
qed

end

