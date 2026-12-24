theory UcosMemRefinement
imports 
  UcosMemAbstract 
  UcosMemModel_H 
  UcosMemRefinement_Helpers
begin


type_synonym abs_addr = "UcosMemAbstract.addr"
type_synonym abs_qty = "UcosMemAbstract.mem_qty"
type_synonym abs_size = "UcosMemAbstract.mem_size"
type_synonym abs_err = "UcosMemAbstract.mem_err"
type_synonym abs_mem = "UcosMemAbstract.mem_partition_abs"

type_synonym exec_addr = "UcosMemModel_H.addr"
type_synonym exec_qty = "UcosMemModel_H.mem_qty"
type_synonym exec_size = "UcosMemModel_H.mem_size"
type_synonym exec_err = "UcosMemModel_H.mem_err"
type_synonym exec_mem = "UcosMemModel_H.mem_cb"

definition to_exec_addr :: "abs_addr => exec_addr" where
  "to_exec_addr a = of_nat a"

definition to_exec_addr_opt :: "abs_addr option => exec_addr option" where
  "to_exec_addr_opt p = map_option to_exec_addr p"

definition to_exec_addr_list :: "abs_addr list => exec_addr list" where
  "to_exec_addr_list xs = map to_exec_addr xs"

definition to_exec_qty :: "abs_qty => exec_qty" where
  "to_exec_qty n = of_nat n"

definition to_exec_size :: "abs_size => exec_size" where
  "to_exec_size n = of_nat n"

lemma nat_of_integer_to_exec_qty [simp]:
  "nat_of_integer (to_exec_qty n) = n"
  by (simp add: to_exec_qty_def)

lemma to_exec_qty_lt_two [simp]:
  "(to_exec_qty n < 2) = (n < 2)"
proof (cases n)
  case 0
  then show ?thesis
    by (simp add: to_exec_qty_def)
next
  case (Suc m)
  note n_suc = Suc
  show ?thesis
  proof (cases m)
    case 0
    with n_suc show ?thesis
      by (simp add: to_exec_qty_def)
  next
    case (Suc k)
    note m_suc = Suc
    from n_suc m_suc show ?thesis
      by (simp add: to_exec_qty_def)
  qed
qed

lemma valid_create_addr_to_exec [simp]:
  "valid_create_addr a \<longleftrightarrow> validCreateAddr (to_exec_addr a)"
  by (simp add: valid_create_addr_def validCreateAddr_def to_exec_addr_def
                mem_ptr_size_def pointerSize_def)

lemma valid_block_size_to_exec [simp]:
  "valid_block_size blk_size \<longleftrightarrow> validBlockSize (to_exec_size blk_size)"
  by (simp add: valid_block_size_def validBlockSize_def to_exec_size_def
                mem_ptr_size_def pointerSize_def)

fun to_exec_err :: "abs_err => exec_err" where
  "to_exec_err UcosMemAbstract.MemErrNone = UcosMemModel_H.MemErrNone"
| "to_exec_err UcosMemAbstract.MemErrInvalidBlks = UcosMemModel_H.MemErrInvalidBlks"
| "to_exec_err UcosMemAbstract.MemErrInvalidPAddr = UcosMemModel_H.MemErrInvalidPAddr"
| "to_exec_err UcosMemAbstract.MemErrInvalidSize = UcosMemModel_H.MemErrInvalidSize"
| "to_exec_err UcosMemAbstract.MemErrInvalidPMem = UcosMemModel_H.MemErrInvalidPMem"
| "to_exec_err UcosMemAbstract.MemErrNoFreeBlks = UcosMemModel_H.MemErrNoFreeBlks"
| "to_exec_err UcosMemAbstract.MemErrInvalidPBlk = UcosMemModel_H.MemErrInvalidPBlk"
| "to_exec_err UcosMemAbstract.MemErrFull = UcosMemModel_H.MemErrFull"

definition mem_err_rel :: "abs_err => exec_err => bool" where
  "mem_err_rel err_abs err_exec \<longleftrightarrow> to_exec_err err_abs = err_exec"

definition mem_state_rel :: "abs_mem => exec_mem => bool" where
  "mem_state_rel mp_abs mp_exec \<longleftrightarrow>
     UcosMemAbstract.mp_created mp_abs = (UcosMemModel_H.memType mp_exec = UcosMemModel_H.ObjTypeMem) \<and>
     UcosMemModel_H.memNamePtr mp_exec = to_exec_addr_opt (UcosMemAbstract.mp_name_ptr mp_abs) \<and>
     UcosMemModel_H.memAddrPtr mp_exec = to_exec_addr_opt (UcosMemAbstract.mp_addr_ptr mp_abs) \<and>
     UcosMemModel_H.memFreeListPtr mp_exec = to_exec_addr_opt (UcosMemAbstract.mp_free_list_ptr mp_abs) \<and>
     UcosMemModel_H.memBlkSize mp_exec = to_exec_size (UcosMemAbstract.mp_blk_size mp_abs) \<and>
     UcosMemModel_H.memNbrMax mp_exec = to_exec_qty (UcosMemAbstract.mp_nbr_max mp_abs) \<and>
     UcosMemModel_H.memNbrFree mp_exec = to_exec_qty (UcosMemAbstract.mp_nbr_free mp_abs) \<and>
     UcosMemModel_H.memFreeList mp_exec = to_exec_addr_list (UcosMemAbstract.mp_free_blocks mp_abs)"

definition mem_state_rel_opt :: "abs_mem option => exec_mem option => bool" where
  "mem_state_rel_opt mp_abs_opt mp_exec_opt \<longleftrightarrow>
     (case (mp_abs_opt, mp_exec_opt) of
        (None, None) => True
      | (Some mp_abs, Some mp_exec) => mem_state_rel mp_abs mp_exec
      | _ => False)"

definition mem_create_res_rel ::
  "(abs_mem * abs_err) => (exec_mem * exec_err) => bool"
where
  "mem_create_res_rel res_abs res_exec \<longleftrightarrow>
     mem_state_rel (fst res_abs) (fst res_exec) \<and> mem_err_rel (snd res_abs) (snd res_exec)"

definition mem_get_res_rel ::
  "(abs_addr option * abs_mem option * abs_err) =>
   (exec_addr option * exec_mem option * exec_err) => bool"
where
  "mem_get_res_rel res_abs res_exec \<longleftrightarrow>
     (case (res_abs, res_exec) of
        ((blk_abs, mp_abs_opt, err_abs), (blk_exec, mp_exec_opt, err_exec)) =>
           to_exec_addr_opt blk_abs = blk_exec \<and>
           mem_state_rel_opt mp_abs_opt mp_exec_opt \<and>
           mem_err_rel err_abs err_exec)"

definition mem_put_res_rel ::
  "(abs_mem option * abs_err) => (exec_mem option * exec_err) => bool"
where
  "mem_put_res_rel res_abs res_exec \<longleftrightarrow>
     mem_state_rel_opt (fst res_abs) (fst res_exec) \<and> mem_err_rel (snd res_abs) (snd res_exec)"

text "Basic simplification lemmas"

lemmas to_exec_addr_opt_simps =
  to_exec_addr_opt_def[simplified]

lemma block_addrs_from_length [simp]:
  "length (block_addrs_from base n blk_size) = n"
  by (induct n arbitrary: base) simp_all

lemma map_upt_add_mul_suc:
  "map (\<lambda>k. a + of_nat k * b) [0..<Suc n] =
     a # map (\<lambda>k. (a + b) + of_nat k * b) [0..<n]"
  by (induct n) (simp_all add: algebra_simps)

lemma blockAddrs_map_step:
  "map (\<lambda>k. to_exec_addr base + of_nat k * to_exec_size blk_size) [0..<Suc n] =
    to_exec_addr base #
    map (\<lambda>k. to_exec_addr (base + blk_size) + of_nat k * to_exec_size blk_size) [0..<n]"
  by (induct n) (simp_all add: to_exec_addr_def to_exec_size_def algebra_simps)


lemma blockAddrs_to_exec_aux [simp]:
  "map (\<lambda>k. of_nat base + of_nat k * of_nat blk_size) [0..<n] =
     map to_exec_addr (block_addrs_from base n blk_size)"
proof (induct n arbitrary: base)
  case 0
  show ?case by simp
next
  case (Suc n)
  (* passing to the next block shifts every index by one block size *)
  have shift: "map (\<lambda>k. (of_nat base :: exec_addr) + of_nat k * of_nat blk_size) (map Suc [0..<n]) =
               map (\<lambda>k. of_nat base + of_nat (Suc k) * of_nat blk_size) [0..<n]"
    by (induction n) simp_all
  have "map (\<lambda>k. (of_nat base :: exec_addr) + of_nat k * of_nat blk_size) [0..<Suc n] =
        of_nat base # map (\<lambda>k. of_nat base + of_nat k * of_nat blk_size) (map Suc [0..<n])"
    by (simp del: upt_Suc add: upt_conv_Cons map_Suc_upt)
  also have "\<dots> =
        of_nat base # map (\<lambda>k. of_nat (base + blk_size) + of_nat k * of_nat blk_size) [0..<n]"
    by (simp add: shift algebra_simps)
  also have "\<dots> = of_nat base # map to_exec_addr (block_addrs_from (base + blk_size) n blk_size)"
    by (simp only: Suc.hyps)
  also have "\<dots> = map to_exec_addr (block_addrs_from base (Suc n) blk_size)"
    by (simp add: to_exec_addr_def)
  finally show ?case .
qed


lemma blockAddrs_to_exec [simp]:
  "blockAddrs (to_exec_addr base) (to_exec_qty n) (to_exec_size blk_size) =
     to_exec_addr_list (block_addrs_from base n blk_size)"
  by (simp add: blockAddrs_def to_exec_addr_def to_exec_qty_def to_exec_size_def
                to_exec_addr_list_def)


lemma addrListLen_to_exec [simp]:
  "addrListLen (to_exec_addr_list xs) = to_exec_qty (length xs)"
  by (simp add: addrListLen_def to_exec_addr_list_def to_exec_qty_def)

                   
lemma head_addr_to_exec [simp]:
  "to_exec_addr_opt (head_addr xs) = headAddr (to_exec_addr_list xs)"
  by (cases xs) (simp_all add: to_exec_addr_opt_def to_exec_addr_list_def headAddr_def)
  
 
lemma empty_mem_refines:
  "mem_state_rel UcosMemAbstract.empty_mem_partition_abs UcosMemModel_H.emptyMemCB"
  unfolding mem_state_rel_def 
            UcosMemAbstract.empty_mem_partition_abs_def
            UcosMemModel_H.emptyMemCB_def UcosMemModel_H.mkMemCB_def
  by (simp add: to_exec_addr_opt_simps to_exec_size_def to_exec_qty_def to_exec_addr_list_def)

text "=== mem_create refinement ==="

lemma mem_create_abs_none:
  "UcosMemAbstract.mem_create_abs mp_abs p_name None n_blks blk_size =
     (mp_abs, UcosMemAbstract.MemErrInvalidPAddr)"
  by (simp add: UcosMemAbstract.mem_create_abs_def)

lemma osMemCreate_none:
  "UcosMemModel_H.osMemCreate mp_exec (to_exec_addr_opt p_name) None
      (to_exec_qty n_blks) (to_exec_size blk_size) =
     (mp_exec, UcosMemModel_H.MemErrInvalidPAddr)"
  by (simp add: UcosMemModel_H.osMemCreate_def)

lemma mem_create_none_rel:
  assumes "mem_state_rel mp_abs mp_exec"
  shows "mem_create_res_rel
           (UcosMemAbstract.mem_create_abs mp_abs p_name None n_blks blk_size)
           (UcosMemModel_H.osMemCreate mp_exec (to_exec_addr_opt p_name) None
              (to_exec_qty n_blks) (to_exec_size blk_size))"
  unfolding mem_create_res_rel_def mem_err_rel_def
  by (simp add: mem_create_abs_none osMemCreate_none to_exec_err.simps assms)

lemma mem_create_abs_invalid_blks:
  "n_blks < 2 ==> UcosMemAbstract.mem_create_abs mp_abs p_name (Some base) n_blks blk_size =
         (mp_abs, UcosMemAbstract.MemErrInvalidBlks)"
  by (simp add: UcosMemAbstract.mem_create_abs_def)

lemma osMemCreate_invalid_blks:
  "n_blks < 2 ==> UcosMemModel_H.osMemCreate mp_exec (to_exec_addr_opt p_name) (Some (to_exec_addr base))
      (to_exec_qty n_blks) (to_exec_size blk_size) =
     (mp_exec, UcosMemModel_H.MemErrInvalidBlks)"
  by (simp add: UcosMemModel_H.osMemCreate_def to_exec_qty_lt_two)

lemma mem_create_small_blks_rel:
  assumes "mem_state_rel mp_abs mp_exec" and "n_blks < 2"
  shows "mem_create_res_rel
           (UcosMemAbstract.mem_create_abs mp_abs p_name (Some base) n_blks blk_size)
           (UcosMemModel_H.osMemCreate mp_exec (to_exec_addr_opt p_name)
              (Some (to_exec_addr base)) (to_exec_qty n_blks) (to_exec_size blk_size))"
  unfolding mem_create_res_rel_def mem_err_rel_def
  by (simp add: mem_create_abs_invalid_blks osMemCreate_invalid_blks assms to_exec_err.simps)

lemma mem_create_abs_invalid_addr:
  "\<not> n_blks < 2 ==> \<not> valid_create_addr base ==>
   UcosMemAbstract.mem_create_abs mp_abs p_name (Some base) n_blks blk_size =
         (mp_abs, UcosMemAbstract.MemErrInvalidPAddr)"
  by (simp add: UcosMemAbstract.mem_create_abs_def)

lemma osMemCreate_invalid_addr:
  "\<not> n_blks < 2 ==> \<not> valid_create_addr base ==>
   UcosMemModel_H.osMemCreate mp_exec (to_exec_addr_opt p_name) (Some (to_exec_addr base))
      (to_exec_qty n_blks) (to_exec_size blk_size) =
     (mp_exec, UcosMemModel_H.MemErrInvalidPAddr)"
  unfolding UcosMemModel_H.osMemCreate_def
  by (auto split: option.split dest: valid_create_addr_to_exec[THEN iffD2])



lemma mem_create_invalid_addr_rel:
  assumes "mem_state_rel mp_abs mp_exec" 
      and "\<not> n_blks < 2" 
      and "\<not> valid_create_addr base"
  shows "mem_create_res_rel
           (UcosMemAbstract.mem_create_abs mp_abs p_name (Some base) n_blks blk_size)
           (UcosMemModel_H.osMemCreate mp_exec (to_exec_addr_opt p_name)
              (Some (to_exec_addr base)) (to_exec_qty n_blks) (to_exec_size blk_size))"
proof -
  have abs_step:
    "UcosMemAbstract.mem_create_abs mp_abs p_name (Some base) n_blks blk_size =
       (mp_abs, UcosMemAbstract.MemErrInvalidPAddr)"
    using assms(2, 3)
    by (rule mem_create_abs_invalid_addr)
  have exec_step:
    "UcosMemModel_H.osMemCreate mp_exec (to_exec_addr_opt p_name) (Some (to_exec_addr base))
       (to_exec_qty n_blks) (to_exec_size blk_size) =
       (mp_exec, UcosMemModel_H.MemErrInvalidPAddr)"
    using assms(2, 3)
    by (rule osMemCreate_invalid_addr)
  show ?thesis
    unfolding mem_create_res_rel_def mem_err_rel_def
    using assms(1) abs_step exec_step
    by simp
qed

lemma mem_create_abs_invalid_size:
  "\<not> n_blks < 2 ==> valid_create_addr base ==> \<not> valid_block_size blk_size ==>
   UcosMemAbstract.mem_create_abs mp_abs p_name (Some base) n_blks blk_size =
         (mp_abs, UcosMemAbstract.MemErrInvalidSize)"
  by (simp add: UcosMemAbstract.mem_create_abs_def)

lemma osMemCreate_invalid_size:
  "\<not> n_blks < 2 ==> valid_create_addr base ==> \<not> valid_block_size blk_size ==>
  osMemCreate mp_exec (to_exec_addr_opt p_name) (Some (to_exec_addr base))
      (to_exec_qty n_blks) (to_exec_size blk_size) =
     (mp_exec, MemErrInvalidSize)"
  unfolding UcosMemModel_H.osMemCreate_def
  by (auto split: option.split dest: valid_create_addr_to_exec[THEN iffD1] valid_block_size_to_exec[THEN iffD2])

lemma mem_create_invalid_size_rel:
  assumes "mem_state_rel mp_abs mp_exec"
      and "\<not> n_blks < 2" 
      and "valid_create_addr base" 
      and "\<not> valid_block_size blk_size"
  shows "mem_create_res_rel
           (UcosMemAbstract.mem_create_abs mp_abs p_name (Some base) n_blks blk_size)
           (UcosMemModel_H.osMemCreate mp_exec (to_exec_addr_opt p_name)
              (Some (to_exec_addr base)) (to_exec_qty n_blks) (to_exec_size blk_size))"
proof -
  have abs_step:
    "UcosMemAbstract.mem_create_abs mp_abs p_name (Some base) n_blks blk_size =
       (mp_abs, UcosMemAbstract.MemErrInvalidSize)"
    using assms(2, 3, 4)
    by (rule mem_create_abs_invalid_size)
  have exec_step:
    "UcosMemModel_H.osMemCreate mp_exec (to_exec_addr_opt p_name) (Some (to_exec_addr base))
       (to_exec_qty n_blks) (to_exec_size blk_size) =
       (mp_exec, UcosMemModel_H.MemErrInvalidSize)"
    using assms(2, 3, 4)
    by (rule osMemCreate_invalid_size)
  show ?thesis
    unfolding mem_create_res_rel_def mem_err_rel_def
    using assms(1) abs_step exec_step
    by simp
qed

lemma mem_create_abs_success:
  "\<not> n_blks < 2 ==> valid_create_addr base ==> valid_block_size blk_size ==>
   UcosMemAbstract.mem_create_abs mp_abs p_name (Some base) n_blks blk_size =
    (mp_abs (| mp_created := True,
       mp_name_ptr := p_name,
       mp_addr_ptr := Some base,
       mp_free_list_ptr := head_addr (block_addrs_from base n_blks blk_size),
       mp_blk_size := blk_size,
       mp_nbr_max := n_blks,
       mp_nbr_free := n_blks,
       mp_free_blocks := block_addrs_from base n_blks blk_size |),
     UcosMemAbstract.MemErrNone)"
  by (simp add: UcosMemAbstract.mem_create_abs_def)


lemma osMemCreate_success:
  "\<not> n_blks < 2 ==> valid_create_addr base ==> valid_block_size blk_size ==>
   UcosMemModel_H.osMemCreate mp_exec (to_exec_addr_opt p_name) (Some (to_exec_addr base))
      (to_exec_qty n_blks) (to_exec_size blk_size) =
     (UcosMemModel_H.syncMemCB
       (UcosMemModel_H.mkMemCB
         UcosMemModel_H.ObjTypeMem
         (Some (to_exec_addr base))
         (to_exec_addr_opt p_name)
         None
         (to_exec_size blk_size)
         (to_exec_qty n_blks)
         (to_exec_qty n_blks)
         (blockAddrs (to_exec_addr base) (to_exec_qty n_blks) (to_exec_size blk_size))),
      UcosMemModel_H.MemErrNone)"
  unfolding UcosMemModel_H.osMemCreate_def
  by (auto split: option.split dest: valid_create_addr_to_exec[THEN iffD1] valid_block_size_to_exec[THEN iffD1])

lemma mem_create_success_rel:
  assumes "mem_state_rel mp_abs mp_exec"
      and "\<not> n_blks < 2" and "valid_create_addr base" and "valid_block_size blk_size"
  shows "mem_create_res_rel
           (UcosMemAbstract.mem_create_abs mp_abs p_name (Some base) n_blks blk_size)
           (UcosMemModel_H.osMemCreate mp_exec (to_exec_addr_opt p_name)
              (Some (to_exec_addr base)) (to_exec_qty n_blks) (to_exec_size blk_size))"
  unfolding mem_create_res_rel_def mem_err_rel_def 
            UcosMemAbstract.mem_create_abs_def
            UcosMemModel_H.osMemCreate_def
            UcosMemModel_H.syncMemCB_def      
            UcosMemModel_H.mkMemCB_def         
            UcosMemModel_H.withMemFreeList_def  
            mem_state_rel_def
            blockAddrs_to_exec                 
            to_exec_addr_opt_def               
  using assms
  by (auto split: option.split 
        dest: valid_create_addr_to_exec[THEN iffD1] valid_block_size_to_exec[THEN iffD1]
        simp: head_addr_to_exec[unfolded to_exec_addr_opt_def, symmetric]) 


lemma to_exec_addr_opt_Some [simp]: 
  "to_exec_addr_opt (Some a) = Some (to_exec_addr a)"
  by (simp add: to_exec_addr_opt_def)


lemma p_addr_None_is_Nothing [simp]: 
  "(to_exec_addr_opt p_addr = None) = (p_addr = None)"
  by (simp add: to_exec_addr_opt_def)

lemma to_exec_addr_opt_Nothing_is_None [simp]:
  "to_exec_addr_opt Nothing = None"
  unfolding to_exec_addr_opt_def by simp

lemma osMemCreate_nothing:
  "UcosMemModel_H.osMemCreate mp_exec (to_exec_addr_opt p_name) Nothing
      (to_exec_qty n_blks) (to_exec_size blk_size) =
   (mp_exec, UcosMemModel_H.MemErrInvalidPAddr)"
  unfolding UcosMemModel_H.osMemCreate_def by simp

lemma mem_create_refines:
  assumes "UcosMemAbstract.mem_model_inv mp_abs"
      and "mem_state_rel mp_abs mp_exec"
  shows "mem_create_res_rel
               (UcosMemAbstract.mem_create_abs mp_abs p_name p_addr n_blks blk_size)
               (UcosMemModel_H.osMemCreate mp_exec 
                  (to_exec_addr_opt p_name) (to_exec_addr_opt p_addr) 
                  (to_exec_qty n_blks) (to_exec_size blk_size))"
proof (cases p_addr)
  case None
  then show ?thesis
    using assms
    unfolding mem_create_res_rel_def mem_err_rel_def
    by (simp add: mem_create_abs_none osMemCreate_none)
next
  case (Some base)
  note p_eq = this
  have "mem_create_res_rel
          (UcosMemAbstract.mem_create_abs mp_abs p_name (Some base) n_blks blk_size)
          (UcosMemModel_H.osMemCreate mp_exec 
             (to_exec_addr_opt p_name) (to_exec_addr_opt (Some base)) 
             (to_exec_qty n_blks) (to_exec_size blk_size))"
  proof (cases "n_blks < 2")
    case True

    then show ?thesis
      using assms mem_create_small_blks_rel by simp
  next
    case False
    note not_small = this
    show ?thesis
    proof (cases "valid_create_addr base")
      case False

      then show ?thesis
        using assms not_small mem_create_invalid_addr_rel by simp
    next
      case True
      note v_addr = this
      show ?thesis
      proof (cases "valid_block_size blk_size")
        case False
        then show ?thesis
          using assms not_small v_addr mem_create_invalid_size_rel by simp
      next
        case True
        then show ?thesis
          using assms not_small v_addr True mem_create_success_rel by simp
      qed
    qed
  qed
  then show ?thesis
    using p_eq by simp
qed


text "=== mem_get refinement ==="

lemma mem_get_abs_none:
  "UcosMemAbstract.mem_get_abs None = (None, None, UcosMemAbstract.MemErrInvalidPMem)"
  by (simp add: UcosMemAbstract.mem_get_abs_def)

lemma osMemGet_none:
  "UcosMemModel_H.osMemGet None = (Nothing, Nothing, UcosMemModel_H.MemErrInvalidPMem)"
  by (simp add: UcosMemModel_H.osMemGet_def)

lemma mem_get_abs_empty:
  assumes "mp_free_blocks mp = []"
  shows "UcosMemAbstract.mem_get_abs (Some mp) = (None, Some mp, UcosMemAbstract.MemErrNoFreeBlks)"
  by (simp add: UcosMemAbstract.mem_get_abs_def assms)

lemma osMemGet_empty:
  assumes "UcosMemModel_H.memFreeList mem = []"
  shows "UcosMemModel_H.osMemGet (Some mem) = (Nothing, Some mem, UcosMemModel_H.MemErrNoFreeBlks)"
  by (simp add: UcosMemModel_H.osMemGet_def assms)

lemma mem_get_abs_nonempty:
  assumes "mp_free_blocks mp = blk # rest"
  shows "UcosMemAbstract.mem_get_abs (Some mp) =
         (Some blk,
          Some (mp \<lparr> mp_free_blocks := rest,
                       mp_free_list_ptr := head_addr rest,
                       mp_nbr_free := length rest \<rparr>),
          UcosMemAbstract.MemErrNone)"
  by (simp add: UcosMemAbstract.mem_get_abs_def assms)

lemma osMemGet_nonempty:
  assumes "UcosMemModel_H.memFreeList mem = blk # rest"
  shows "UcosMemModel_H.osMemGet (Some mem) =
         (Some blk,
          Some (UcosMemModel_H.withMemFreeList mem rest),
          UcosMemModel_H.MemErrNone)"
  by (simp add: UcosMemModel_H.osMemGet_def assms)

lemma mem_get_refines:
  assumes inv: "(case mp_abs_opt of Nothing => True | Just mp => UcosMemAbstract.mem_model_inv mp)"
      and rel: "mem_state_rel_opt mp_abs_opt mp_exec_opt"
  shows "mem_get_res_rel (UcosMemAbstract.mem_get_abs mp_abs_opt) (UcosMemModel_H.osMemGet mp_exec_opt)"
proof (cases mp_abs_opt)
  case None
  from rel None have "mp_exec_opt = Nothing"
    unfolding mem_state_rel_opt_def by (auto split: option.splits)
  with None show ?thesis
    unfolding mem_get_res_rel_def mem_err_rel_def mem_state_rel_opt_def
    by (simp add: mem_get_abs_none osMemGet_none)
next
  case (Some mp_abs)
  from rel Some have "\<exists>mp_exec. mp_exec_opt = Just mp_exec \<and> mem_state_rel mp_abs mp_exec"
    unfolding mem_state_rel_opt_def by (auto split: option.splits)
  then obtain mp_exec where m_exec: "mp_exec_opt = Just mp_exec" and r: "mem_state_rel mp_abs mp_exec"
    by blast
  show ?thesis
  proof (cases "UcosMemAbstract.mp_free_blocks mp_abs")
    case Nil
    hence mfl: "UcosMemModel_H.memFreeList mp_exec = []" 
      using r unfolding mem_state_rel_def to_exec_addr_list_def by simp
    show ?thesis
      using Nil mfl r m_exec Some
      unfolding mem_get_res_rel_def mem_err_rel_def mem_state_rel_opt_def
      by (auto simp add: mem_get_abs_empty osMemGet_empty r mem_state_rel_def split: prod.splits option.splits)
  next
    case (Cons blk rest)
    hence mfl: "UcosMemModel_H.memFreeList mp_exec = to_exec_addr blk # to_exec_addr_list rest"
      using r unfolding mem_state_rel_def to_exec_addr_list_def by simp
    show ?thesis
      using Cons mfl r m_exec Some
      apply (simp add: mem_get_abs_nonempty osMemGet_nonempty)
      unfolding mem_get_res_rel_def mem_err_rel_def mem_state_rel_opt_def
      apply (simp add: r head_addr_to_exec)
      apply (insert r)
      unfolding mem_state_rel_def
      apply (auto simp add: UcosMemModel_H.withMemFreeList_def UcosMemModel_H.syncMemCB_def
                           UcosMemModel_H.mkMemCB_def head_addr_to_exec to_exec_addr_list_def
                           to_exec_qty_def addrListLen_def
                 split: prod.splits option.splits)
      done
  qed
qed

text "=== mem_put refinement ==="

lemma mem_put_abs_none:
  "UcosMemAbstract.mem_put_abs None p_blk = (None, UcosMemAbstract.MemErrInvalidPMem)"
  by (simp add: UcosMemAbstract.mem_put_abs_def)

lemma osMemPut_none:
  "UcosMemModel_H.osMemPut None (to_exec_addr_opt p_blk) = (Nothing, UcosMemModel_H.MemErrInvalidPMem)"
  by (simp add: UcosMemModel_H.osMemPut_def)

lemma mem_put_abs_invalid_blk:
  "UcosMemAbstract.mem_put_abs (Some mp) None = (Some mp, UcosMemAbstract.MemErrInvalidPBlk)"
  by (simp add: UcosMemAbstract.mem_put_abs_def)

lemma osMemPut_invalid_blk:
  "UcosMemModel_H.osMemPut (Some mem) None = (Some mem, UcosMemModel_H.MemErrInvalidPBlk)"
  by (simp add: UcosMemModel_H.osMemPut_def)

lemma mem_put_abs_full:
  "UcosMemAbstract.mp_nbr_free mp \<ge> UcosMemAbstract.mp_nbr_max mp ==>
   UcosMemAbstract.mem_put_abs (Some mp) (Some blk) = (Some mp, UcosMemAbstract.MemErrFull)"
  by (simp add: UcosMemAbstract.mem_put_abs_def)

lemma osMemPut_full:
  "UcosMemModel_H.memNbrFree mem \<ge> UcosMemModel_H.memNbrMax mem ==>
   UcosMemModel_H.osMemPut (Some mem) (Some (to_exec_addr blk)) =
     (Some mem, UcosMemModel_H.MemErrFull)"
  by (simp add: UcosMemModel_H.osMemPut_def)

lemma mem_put_abs_success:
  assumes "UcosMemAbstract.mp_nbr_free mp < UcosMemAbstract.mp_nbr_max mp"
  assumes "UcosMemAbstract.mem_model_inv mp"
  shows "UcosMemAbstract.mem_put_abs (Some mp) (Some blk) =
         (Some (mp \<lparr> mp_free_blocks := blk # UcosMemAbstract.mp_free_blocks mp,
                      mp_free_list_ptr := head_addr (blk # UcosMemAbstract.mp_free_blocks mp),
                      mp_nbr_free := Suc (UcosMemAbstract.mp_nbr_free mp) \<rparr>),
          UcosMemAbstract.MemErrNone)"
proof -
  
  from assms(2) have len_eq: "UcosMemAbstract.mp_nbr_free mp = length (UcosMemAbstract.mp_free_blocks mp)"
    unfolding UcosMemAbstract.mem_model_inv_def by simp
    
  show ?thesis
    unfolding UcosMemAbstract.mem_put_abs_def Let_def
    using assms(1)

    by (simp add: len_eq)
qed

lemma osMemPut_success:
  "UcosMemModel_H.memNbrFree mem < UcosMemModel_H.memNbrMax mem ==>
   UcosMemModel_H.osMemPut (Some mem) (Some (to_exec_addr blk)) =
     (Some (UcosMemModel_H.withMemFreeList mem (to_exec_addr blk # UcosMemModel_H.memFreeList mem)),
      UcosMemModel_H.MemErrNone)"
  by (simp add: UcosMemModel_H.osMemPut_def)


lemma mem_put_refines:
  assumes inv: "(case mp_abs_opt of None => True | Some mp => UcosMemAbstract.mem_model_inv mp)"
      and rel: "mem_state_rel_opt mp_abs_opt mp_exec_opt"
  shows "mem_put_res_rel (UcosMemAbstract.mem_put_abs mp_abs_opt p_blk)
                         (UcosMemModel_H.osMemPut mp_exec_opt (to_exec_addr_opt p_blk))"
proof (cases mp_abs_opt)
  case None
  hence exec_none: "mp_exec_opt = Nothing"
    using rel unfolding mem_state_rel_opt_def by (auto split: option.splits)
  show ?thesis
    using None exec_none
    unfolding mem_put_res_rel_def mem_err_rel_def mem_state_rel_opt_def
    by (simp add: mem_put_abs_none osMemPut_none)
next
  case (Some mp_abs)
  from rel Some obtain mp_exec where 
    exec: "mp_exec_opt = Some mp_exec" and 
    r: "mem_state_rel mp_abs mp_exec"
    unfolding mem_state_rel_opt_def by (auto split: option.splits)
  
  show ?thesis
  proof (cases p_blk)
    case None
    show ?thesis
      using Some exec r None
      unfolding mem_put_res_rel_def mem_err_rel_def mem_state_rel_opt_def
      by (simp add: mem_put_abs_invalid_blk osMemPut_invalid_blk r)
  next
    case (Some blk)
    show ?thesis
    proof (cases "UcosMemAbstract.mp_nbr_free mp_abs \<ge> UcosMemAbstract.mp_nbr_max mp_abs")
      case True
      then show ?thesis
        using Some exec r True `p_blk = Some blk` `mp_abs_opt = Some mp_abs`
        unfolding mem_put_res_rel_def mem_err_rel_def mem_state_rel_opt_def
        apply (simp add: mem_put_abs_full)
        apply (insert r)
        apply (unfold mem_state_rel_def UcosMemModel_H.osMemPut_def)
        apply (auto simp add: to_exec_qty_def split: prod.splits option.splits)
        done
    next
      case False
      from False have free_less_abs: "UcosMemAbstract.mp_nbr_free mp_abs < UcosMemAbstract.mp_nbr_max mp_abs"
        by simp
      
      have free_less_exec: "memNbrFree mp_exec < memNbrMax mp_exec"
        using r free_less_abs
        unfolding mem_state_rel_def to_exec_qty_def
        by simp

      have inv_mp: "UcosMemAbstract.mem_model_inv mp_abs"
        using inv `mp_abs_opt = Some mp_abs` by simp

      show ?thesis
        using `p_blk = Some blk` `mp_abs_opt = Some mp_abs` exec r inv_mp
        apply (simp add: mem_put_abs_success[OF free_less_abs inv_mp] osMemPut_success[OF free_less_exec])
        unfolding mem_put_res_rel_def mem_err_rel_def mem_state_rel_opt_def
        apply (insert r)
        apply (unfold mem_state_rel_def 
                      UcosMemAbstract.mem_model_inv_def
                      UcosMemModel_H.osMemPut_def 
                      UcosMemModel_H.withMemFreeList_def 
                      UcosMemModel_H.syncMemCB_def
                      UcosMemModel_H.mkMemCB_def)
        apply (auto simp add: to_exec_qty_def 
                             to_exec_addr_list_def 
                             head_addr_to_exec 
                             addrListLen_def 
                             to_exec_size_def
                             headAddr_def
                    split: prod.splits option.splits)
        done
    qed
  qed
qed

end
