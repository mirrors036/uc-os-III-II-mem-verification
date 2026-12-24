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
     UcosMemAbstract.mp_created mp_abs = (UcosMemModel_H.memAddr mp_exec \<noteq> Nothing) \<and>
     UcosMemModel_H.memAddr mp_exec = to_exec_addr_opt (UcosMemAbstract.mp_addr_ptr mp_abs) \<and>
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

text "Bridge: Ucos2MemSupport's blockAddrs is the same as what the haskell-translator-generated
definitions use (they import from Ucos2MemSupport). So we define the refinement relation
using the abstract block_addrs_from function."

lemma head_addr_to_exec [simp]:
  "to_exec_addr_opt (head_addr xs) = UcosMemModel_H.headAddr (to_exec_addr_list xs)"
  by (cases xs; auto simp: to_exec_addr_opt_def to_exec_addr_list_def UcosMemModel_H.headAddr_def)

lemma block_addrs_from_eq:
  "block_addrs_from base n blk_size = map (\<lambda>k. base + k * blk_size) [0..<n]"
proof (induct n arbitrary: base)
  case 0
  show ?case by simp
next
  case (Suc n)
  have "block_addrs_from base (Suc n) blk_size = base # block_addrs_from (base + blk_size) n blk_size"
    by simp
  also have "\<dots> = base # map (\<lambda>k. (base + blk_size) + k * blk_size) [0..<n]"
    by (simp add: Suc.hyps)
  also have "\<dots> = base # map (\<lambda>k. base + k * blk_size) (map Suc [0..<n])"
    by (simp add: map_map comp_def algebra_simps)
  also have "\<dots> = map (\<lambda>k. base + k * blk_size) [0..<Suc n]"
    by (simp del: upt_Suc add: upt_conv_Cons map_Suc_upt)
  finally show ?case .
qed

lemma blockAddrs_to_exec:
  "Ucos2MemSupport.blockAddrs (to_exec_addr base) (to_exec_qty n) (to_exec_size blk_size) =
   to_exec_addr_list (block_addrs_from base n blk_size)"
  by (auto simp: Ucos2MemSupport.blockAddrs_def to_exec_addr_def to_exec_qty_def to_exec_size_def to_exec_addr_list_def block_addrs_from_eq nat_of_integer_of_nat of_nat_add of_nat_mult algebra_simps)

lemma addrListLen_to_exec [simp]:
  "addrListLen (to_exec_addr_list xs) = to_exec_qty (length xs)"
  by (simp add: Ucos2MemSupport.addrListLen_def to_exec_addr_list_def to_exec_qty_def)

lemma empty_mem_refines:
  "mem_state_rel empty_mem_partition_abs UcosMemModel_H.emptyMemCB"
  by (auto simp: mem_state_rel_def empty_mem_partition_abs_def UcosMemModel_H.emptyMemCB_def to_exec_addr_opt_def to_exec_size_def to_exec_qty_def to_exec_addr_list_def)

lemma mem_create_refines:
  assumes size: "valid_block_size blk_size"
  shows "mem_err_rel
           (snd (mem_create_abs mp_abs p_name p_addr n_blks blk_size))
           (snd (UcosMemModel_H.osMemCreate (to_exec_addr_opt p_addr)
                   (to_exec_qty n_blks) (to_exec_size blk_size)))
         \<and> (fst (UcosMemModel_H.osMemCreate (to_exec_addr_opt p_addr)
                    (to_exec_qty n_blks) (to_exec_size blk_size))
                 \<noteq> UcosMemModel_H.emptyMemCB
              \<longrightarrow> mem_state_rel (fst (mem_create_abs mp_abs p_name p_addr n_blks blk_size))
                    (fst (UcosMemModel_H.osMemCreate (to_exec_addr_opt p_addr)
                       (to_exec_qty n_blks) (to_exec_size blk_size))))"
proof -
  have blk: "(4 :: integer) \<le> of_nat blk_size"
    using size unfolding valid_block_size_def mem_ptr_size_def
    by (metis of_nat_le_iff of_nat_numeral)
  hence nb: "\<not> of_nat blk_size < (4 :: integer)"
    by (metis leD)
  note of_nat_4 = of_nat_mod[where 'a = integer and n = 4, symmetric, simplified] of_nat_eq_0_iff
  note exec_defs = UcosMemModel_H.osMemCreate_def to_exec_addr_opt_def to_exec_qty_def
                   to_exec_size_def to_exec_addr_def UcosMemModel_H.emptyMemCB_def
                   mem_ptr_size_def Ucos2MemSupport.pointerSize_def
  show ?thesis
  proof (intro conjI impI)
    show "mem_err_rel
           (snd (mem_create_abs mp_abs p_name p_addr n_blks blk_size))
           (snd (UcosMemModel_H.osMemCreate (to_exec_addr_opt p_addr)
                   (to_exec_qty n_blks) (to_exec_size blk_size)))"
      using size blk
      unfolding mem_err_rel_def mem_create_abs_def exec_defs
                valid_create_addr_def valid_block_size_def
      by (auto split: option.splits simp: to_exec_qty_lt_two of_nat_4)
  next
    assume exec_ok: "fst (UcosMemModel_H.osMemCreate (to_exec_addr_opt p_addr)
                (to_exec_qty n_blks) (to_exec_size blk_size))
            \<noteq> UcosMemModel_H.emptyMemCB"
    then show "mem_state_rel (fst (mem_create_abs mp_abs p_name p_addr n_blks blk_size))
                         (fst (UcosMemModel_H.osMemCreate (to_exec_addr_opt p_addr)
                                (to_exec_qty n_blks) (to_exec_size blk_size)))"
    proof (cases p_addr)
      case None
      thus ?thesis
        using exec_ok unfolding exec_defs
        by simp
    next
      case (Some base)
      have n2: "\<not> n_blks < 2"
      proof (cases "n_blks < 2")
        case True
        with exec_ok Some show ?thesis
          unfolding exec_defs by (auto simp: to_exec_qty_lt_two)
      qed simp
      have addr: "of_nat base mod (4 :: integer) = 0"
      proof (cases "of_nat base mod (4 :: integer) = 0")
        case False
        with exec_ok Some nb n2 show ?thesis
          unfolding exec_defs by (auto simp: to_exec_qty_lt_two)
      qed simp
      have va: "valid_create_addr base"
        using addr unfolding valid_create_addr_def mem_ptr_size_def
        by (metis of_nat_mod of_nat_numeral of_nat_eq_0_iff)
      show ?thesis
        unfolding Some mem_state_rel_def mem_create_abs_def exec_defs
                  to_exec_addr_list_def Ucos2MemSupport.blockAddrs_def
        using n2 addr va size blk nb
        by (simp add: to_exec_qty_lt_two block_addrs_from_eq map_map of_nat_add of_nat_mult o_def)
    qed
  qed
qed

lemma mem_get_refines:
  assumes inv: "(case mp_abs_opt of None \<Rightarrow> True | Some mp \<Rightarrow> mem_model_inv mp)"
      and rel: "mem_state_rel_opt mp_abs_opt mp_exec_opt"
  shows "mem_get_res_rel (mem_get_abs mp_abs_opt) (UcosMemModel_H.osMemGet mp_exec_opt)"
proof (cases mp_abs_opt)
  case None
  with rel have "mp_exec_opt = None"
    by (simp add: mem_state_rel_opt_def split: option.splits)
  with None show ?thesis
    by (simp add: mem_get_res_rel_def mem_get_abs_def UcosMemModel_H.osMemGet_def
                  mem_err_rel_def mem_state_rel_opt_def to_exec_addr_opt_def)
next
  case (Some mp_abs)
  with rel obtain mp_exec
    where exec: "mp_exec_opt = Some mp_exec" and r: "mem_state_rel mp_abs mp_exec"
    by (auto simp add: mem_state_rel_opt_def split: option.splits)
  from Some inv have inv_abs: "mem_model_inv mp_abs"
    by simp
  show ?thesis
  proof (cases "mp_free_blocks mp_abs")
    case Nil
    have fl: "memFreeList mp_exec = []"
      using r by (simp add: mem_state_rel_def to_exec_addr_list_def Nil)
    have exec_empty: "UcosMemModel_H.osMemGet (Some mp_exec) = (Nothing, Just mp_exec, UcosMemModel_H.MemErrNoFreeBlks)"
      by (simp add: UcosMemModel_H.osMemGet_def fl)
    show ?thesis
      by (simp add: mem_get_res_rel_def mem_get_abs_def mem_err_rel_def
                    mem_state_rel_opt_def to_exec_addr_opt_def
                    exec Some Nil r exec_empty)
  next
    case (Cons blk rest)
    have fl: "memFreeList mp_exec = to_exec_addr blk # to_exec_addr_list rest"
      using r by (simp add: mem_state_rel_def to_exec_addr_list_def Cons)
    have suc: "mp_nbr_free mp_abs = Suc (length rest)"
      using inv_abs by (simp add: mem_model_inv_def Cons)
    have rel': "mem_state_rel (mp_abs \<lparr> mp_free_blocks := rest, mp_free_list_ptr := head_addr rest,
                                      mp_nbr_free := length rest \<rparr>)
                           (mp_exec \<lparr> memFreeList := to_exec_addr_list rest,
                                      memNbrFree := memNbrFree mp_exec - 1 \<rparr>)"
      using r unfolding mem_state_rel_def by (simp add: to_exec_addr_list_def to_exec_qty_def suc)
    have exec_get: "UcosMemModel_H.osMemGet (Some mp_exec) =
            (Just (to_exec_addr blk),
             Just (mp_exec \<lparr> memFreeList := to_exec_addr_list rest,
                            memNbrFree := memNbrFree mp_exec - 1 \<rparr>),
             UcosMemModel_H.MemErrNone)"
      by (simp add: UcosMemModel_H.osMemGet_def fl)
    show ?thesis
      by (simp add: mem_get_res_rel_def mem_get_abs_def mem_err_rel_def
                    mem_state_rel_opt_def to_exec_addr_opt_def
                    exec Some Cons rel' exec_get)
  qed
qed

lemma mem_put_refines:
  assumes inv: "(case mp_abs_opt of None \<Rightarrow> True | Some mp \<Rightarrow> mem_model_inv mp)"
      and rel: "mem_state_rel_opt mp_abs_opt mp_exec_opt"
  shows "mem_put_res_rel (mem_put_abs mp_abs_opt p_blk)
                         (UcosMemModel_H.osMemPut mp_exec_opt (to_exec_addr_opt p_blk))"
proof (cases mp_abs_opt)
  case None
  with rel have "mp_exec_opt = None"
    by (simp add: mem_state_rel_opt_def split: option.splits)
  with None show ?thesis
    by (simp add: mem_put_res_rel_def mem_put_abs_def UcosMemModel_H.osMemPut_def
                  mem_err_rel_def mem_state_rel_opt_def to_exec_addr_opt_def)
next
  case (Some mp_abs)
  with rel obtain mp_exec
    where exec: "mp_exec_opt = Some mp_exec" and r: "mem_state_rel mp_abs mp_exec"
    by (auto simp add: mem_state_rel_opt_def split: option.splits)
  from Some inv have inv_abs: "mem_model_inv mp_abs"
    by simp
  have abs: "mp_abs_opt = Some mp_abs"
    by fact
  show ?thesis
  proof (cases p_blk)
    case None
    show ?thesis
      by (simp add: mem_put_res_rel_def mem_put_abs_def UcosMemModel_H.osMemPut_def
                    mem_err_rel_def mem_state_rel_opt_def to_exec_addr_opt_def
                    exec abs Some None r)
  next
    case (Some blk)
    show ?thesis
    proof (cases "mp_nbr_free mp_abs \<ge> mp_nbr_max mp_abs")
      case True
      have full: "memNbrFree mp_exec \<ge> memNbrMax mp_exec"
        using r True unfolding mem_state_rel_def by (metis to_exec_qty_def of_nat_le_iff)
      have exec_full: "UcosMemModel_H.osMemPut (Some mp_exec) (to_exec_addr_opt (Some blk)) =
                        (Just mp_exec, UcosMemModel_H.MemErrFull)"
        by (simp add: UcosMemModel_H.osMemPut_def to_exec_addr_opt_def full)
      show ?thesis
        by (simp add: mem_put_res_rel_def mem_put_abs_def mem_err_rel_def
                      mem_state_rel_opt_def exec abs Some Cons True r exec_full)
    next
      case False
      have lt: "\<not> memNbrMax mp_exec \<le> memNbrFree mp_exec"
        using r False unfolding mem_state_rel_def by (metis to_exec_qty_def of_nat_le_iff not_le)
      have fl: "memFreeList mp_exec = to_exec_addr_list (mp_free_blocks mp_abs)"
        using r by (simp add: mem_state_rel_def)
      have suc: "length (blk # mp_free_blocks mp_abs) = mp_nbr_free mp_abs + 1"
        using inv_abs by (simp add: mem_model_inv_def)
      have rel': "mem_state_rel (mp_abs \<lparr> mp_free_blocks := blk # mp_free_blocks mp_abs,
                                       mp_free_list_ptr := Some blk,
                                       mp_nbr_free := Suc (length (mp_free_blocks mp_abs)) \<rparr>)
                           (mp_exec \<lparr> memFreeList := to_exec_addr blk # memFreeList mp_exec,
                                      memNbrFree := memNbrFree mp_exec + 1 \<rparr>)"
        using r inv_abs unfolding mem_state_rel_def mem_model_inv_def
        by (simp add: to_exec_addr_list_def to_exec_qty_def)
      have exec_put: "UcosMemModel_H.osMemPut (Some mp_exec) (to_exec_addr_opt (Some blk)) =
            (Just (mp_exec \<lparr> memFreeList := to_exec_addr blk # memFreeList mp_exec,
                              memNbrFree := memNbrFree mp_exec + 1 \<rparr>),
             UcosMemModel_H.MemErrNone)"
        by (simp add: UcosMemModel_H.osMemPut_def to_exec_addr_opt_def lt)
      show ?thesis
        by (simp add: mem_put_res_rel_def mem_put_abs_def mem_err_rel_def
                      mem_state_rel_opt_def exec abs Some Cons r rel' exec_put False)
    qed
  qed
qed

lemma valid_create_addr_to_exec [simp]:
  "valid_create_addr a \<longleftrightarrow> Ucos2MemSupport.validCreateAddr (to_exec_addr a)"
  unfolding valid_create_addr_def Ucos2MemSupport.validCreateAddr_def to_exec_addr_def
            mem_ptr_size_def Ucos2MemSupport.pointerSize_def
  by (metis of_nat_mod of_nat_numeral of_nat_eq_0_iff)

lemma valid_block_size_to_exec [simp]:
  "valid_block_size blk_size \<longleftrightarrow> Ucos2MemSupport.validBlockSize (to_exec_size blk_size)"
  unfolding valid_block_size_def Ucos2MemSupport.validBlockSize_def to_exec_size_def
            mem_ptr_size_def Ucos2MemSupport.pointerSize_def
  by (metis of_nat_le_iff of_nat_numeral of_nat_mod of_nat_eq_0_iff)

lemma to_exec_addr_opt_Some [simp]:
  "to_exec_addr_opt (Some a) = Some (to_exec_addr a)"
  by (simp add: to_exec_addr_opt_def)

end
