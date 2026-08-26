theory UcosMemAbstract
imports Main
begin

type_synonym addr = nat
type_synonym mem_qty = nat
type_synonym mem_size = nat

datatype mem_err =
    MemErrNone
  | MemErrInvalidBlks
  | MemErrInvalidPAddr
  | MemErrInvalidSize
  | MemErrInvalidPMem
  | MemErrNoFreeBlks
  | MemErrInvalidPBlk
  | MemErrFull

record mem_partition_abs =
  mp_created       :: bool
  mp_name_ptr      :: "addr option"
  mp_addr_ptr      :: "addr option"
  mp_free_list_ptr :: "addr option"
  mp_blk_size      :: mem_size
  mp_nbr_max       :: mem_qty
  mp_nbr_free      :: mem_qty
  mp_free_blocks   :: "addr list"

definition mem_ptr_size :: nat where
  "mem_ptr_size = 4"

fun head_addr where
  "head_addr [] = None"
| "head_addr (x # _) = Some x"

fun block_addrs_from :: "addr => mem_qty => mem_size => addr list" where
  "block_addrs_from base 0 blk_size = []"
| "block_addrs_from base (Suc n) blk_size = base # block_addrs_from (base + blk_size) n blk_size"

definition valid_create_addr :: "addr => bool" where
  "valid_create_addr a \<longleftrightarrow> a mod mem_ptr_size = 0"

definition valid_block_size :: "mem_size => bool" where
  "valid_block_size blk_size \<longleftrightarrow> blk_size >= mem_ptr_size \<and> blk_size mod mem_ptr_size = 0"

definition partition_block_domain :: "mem_partition_abs => addr set" where
  "partition_block_domain mp =
     (case mp_addr_ptr mp of
        None => {}
      | Some base => set (block_addrs_from base (mp_nbr_max mp) (mp_blk_size mp)))"

definition mem_model_inv :: "mem_partition_abs => bool" where
  "mem_model_inv mp \<longleftrightarrow> (
      mp_nbr_free mp = length (mp_free_blocks mp) \<and>
      mp_free_list_ptr mp = head_addr (mp_free_blocks mp) \<and>
      distinct (mp_free_blocks mp) \<and>
      (if mp_created mp then
         mp_addr_ptr mp \<noteq> None \<and>
         mp_nbr_max mp >= 2 \<and>
         valid_block_size (mp_blk_size mp) \<and>
         (case mp_addr_ptr mp of
            None => False
          | Some base =>
              valid_create_addr base \<and>
              set (mp_free_blocks mp) <= set (block_addrs_from base (mp_nbr_max mp) (mp_blk_size mp)))
       else True))"

definition empty_mem_partition_abs :: mem_partition_abs where
  "empty_mem_partition_abs =
     \<lparr> mp_created = False,
       mp_name_ptr = None,
       mp_addr_ptr = None,
       mp_free_list_ptr = None,
       mp_blk_size = 0,
       mp_nbr_max = 0,
       mp_nbr_free = 0,
       mp_free_blocks = [] \<rparr>"

definition mem_create_abs ::
  "mem_partition_abs => addr option => addr option => mem_qty => mem_size => mem_partition_abs * mem_err"
where
  "mem_create_abs mp p_name p_addr n_blks blk_size =
     (case p_addr of
        None => (mp, MemErrInvalidPAddr)
      | Some base =>
          if n_blks < 2 then
            (mp, MemErrInvalidBlks)
          else if \<not> valid_create_addr base then
            (mp, MemErrInvalidPAddr)
          else if \<not> valid_block_size blk_size then
            (mp, MemErrInvalidSize)
          else
            ( \<lparr> mp_created = True,
                mp_name_ptr = p_name,
                mp_addr_ptr = Some base,
                mp_free_list_ptr = head_addr (block_addrs_from base n_blks blk_size),
                mp_blk_size = blk_size,
                mp_nbr_max = n_blks,
                mp_nbr_free = n_blks,
                mp_free_blocks = block_addrs_from base n_blks blk_size \<rparr>,
              MemErrNone))"

definition mem_get_abs ::
  "mem_partition_abs option => addr option * mem_partition_abs option * mem_err"
where
  "mem_get_abs p_mem =
     (case p_mem of
        None => (None, None, MemErrInvalidPMem)
      | Some mp =>
          (case mp_free_blocks mp of
             [] => (None, Some mp, MemErrNoFreeBlks)
           | blk # rest =>
               (Some blk,
              Some (mp \<lparr> mp_free_blocks := rest,
                           mp_free_list_ptr := head_addr rest,
                     mp_nbr_free := length rest \<rparr>),
                MemErrNone)))"

definition mem_put_abs ::
  "mem_partition_abs option => addr option => mem_partition_abs option * mem_err"
where
  "mem_put_abs p_mem p_blk =
     (case p_mem of
        None => (None, MemErrInvalidPMem)
      | Some mp =>
          (case p_blk of
             None => (Some mp, MemErrInvalidPBlk)
           | Some blk =>
               if mp_nbr_free mp >= mp_nbr_max mp then
                 (Some mp, MemErrFull)
               else
                 (let blocks = blk # mp_free_blocks mp in
                    (Some (mp \<lparr> mp_free_blocks := blocks,
                               mp_free_list_ptr := head_addr blocks,
                           mp_nbr_free := length blocks \<rparr>),
                     MemErrNone))))"

lemma mem_model_inv_empty [simp]:
  "mem_model_inv empty_mem_partition_abs"
  by (simp add: mem_model_inv_def empty_mem_partition_abs_def)

lemma mem_get_abs_progress:
  assumes "mp_free_blocks mp = blk # rest"
  shows "mem_get_abs (Some mp) =
         (Some blk,
          Some (mp \<lparr> mp_free_blocks := rest,
                       mp_free_list_ptr := head_addr rest,
                       mp_nbr_free := length rest \<rparr>),
          MemErrNone)"
  using assms by (simp add: mem_get_abs_def)

lemma mem_get_abs_preserves_inv:
  assumes inv: "mem_model_inv mp"
      and nonempty: "mp_free_blocks mp = blk # rest"
  shows "mem_model_inv (mp \<lparr> mp_free_blocks := rest,
                               mp_free_list_ptr := head_addr rest,
                               mp_nbr_free := length rest \<rparr>)"
proof -
  have inv_exp:
    "mp_nbr_free mp = length (mp_free_blocks mp) \<and>
     mp_free_list_ptr mp = head_addr (mp_free_blocks mp) \<and>
     distinct (mp_free_blocks mp) \<and>
     (if mp_created mp then
        mp_addr_ptr mp \<noteq> None \<and>
        mp_nbr_max mp >= 2 \<and>
        valid_block_size (mp_blk_size mp) \<and>
        (case mp_addr_ptr mp of
           None \<Rightarrow> False
         | Some base \<Rightarrow>
             valid_create_addr base \<and>
             set (mp_free_blocks mp) \<subseteq> set (block_addrs_from base (mp_nbr_max mp) (mp_blk_size mp)))
      else True)"
    using inv unfolding mem_model_inv_def by simp
  show ?thesis
    using inv_exp nonempty
    unfolding mem_model_inv_def
    by auto
qed

lemma mem_put_abs_progress:
  assumes "mp_nbr_free mp < mp_nbr_max mp"
  shows "mem_put_abs (Some mp) (Some blk) =
         (Some (mp \<lparr> mp_free_blocks := blk # mp_free_blocks mp,
                      mp_free_list_ptr := head_addr (blk # mp_free_blocks mp),
                      mp_nbr_free := length (blk # mp_free_blocks mp) \<rparr>),
          MemErrNone)"
  using assms by (simp add: mem_put_abs_def)

text "Abstract-level safety and liveness properties."

lemma mem_create_abs_success_err_none:
  assumes "\<not> n_blks < 2"
      and "valid_create_addr base"
      and "valid_block_size blk_size"
  shows "snd (mem_create_abs mp p_name (Some base) n_blks blk_size) = MemErrNone"
  using assms
  by (simp add: mem_create_abs_def)

lemma mem_create_abs_success_sets_created:
  assumes "\<not> n_blks < 2"
      and "valid_create_addr base"
      and "valid_block_size blk_size"
  shows "mp_created (fst (mem_create_abs mp p_name (Some base) n_blks blk_size))"
  using assms
  by (simp add: mem_create_abs_def)

lemma mem_get_abs_nonempty_err_none:
  assumes "mp_free_blocks mp = blk # rest"
  shows "snd (snd (mem_get_abs (Some mp))) = MemErrNone"
  using assms
  by (simp add: mem_get_abs_def)

lemma mem_get_abs_preserves_inv_opt:
  assumes inv: "mem_model_inv mp"
  shows "(case mem_get_abs (Some mp) of
            (_, Some mp', _) => mem_model_inv mp'
          | _ => True)"
proof (cases "mp_free_blocks mp")
  case Nil
  then show ?thesis
    using inv
    by (simp add: mem_get_abs_def)
next
  case (Cons blk rest)
  then have "mem_model_inv (mp \<lparr> mp_free_blocks := rest,
                                 mp_free_list_ptr := head_addr rest,
                                 mp_nbr_free := length rest \<rparr>)"
    using mem_get_abs_preserves_inv[OF inv] by simp
  then show ?thesis
    using Cons
    by (simp add: mem_get_abs_def)
qed

lemma mem_put_abs_success_head_is_blk:
  assumes "mp_nbr_free mp < mp_nbr_max mp"
  shows "(case mem_put_abs (Some mp) (Some blk) of
            (Some mp', MemErrNone) => mp_free_list_ptr mp' = Some blk
          | _ => False)"
  using assms
  by (simp add: mem_put_abs_def)

lemma mem_put_abs_success_nbr_free_suc:
  assumes inv: "mem_model_inv mp"
      and room: "mp_nbr_free mp < mp_nbr_max mp"
  shows "(case mem_put_abs (Some mp) (Some blk) of
            (Some mp', MemErrNone) => mp_nbr_free mp' = Suc (mp_nbr_free mp)
          | _ => False)"
proof -
  have len_eq: "mp_nbr_free mp = length (mp_free_blocks mp)"
    using inv by (simp add: mem_model_inv_def)
  show ?thesis
    using room
    by (simp add: mem_put_abs_def len_eq)
qed

lemma mem_create_abs_progress_exists:
  assumes "\<not> n_blks < 2"
      and "valid_create_addr base"
      and "valid_block_size blk_size"
  shows "\<exists>mp'. mem_create_abs mp p_name (Some base) n_blks blk_size = (mp', MemErrNone)"
  using assms
  by (auto simp add: mem_create_abs_def)

lemma mem_get_abs_progress_exists:
  assumes "mp_free_blocks mp \<noteq> []"
  shows "\<exists>blk mp'. mem_get_abs (Some mp) = (Some blk, Some mp', MemErrNone)"
proof (cases "mp_free_blocks mp")
  case Nil
  with assms show ?thesis by simp
next
  case (Cons blk rest)
  have "mem_get_abs (Some mp) =
          (Some blk,
           Some (mp \<lparr> mp_free_blocks := rest,
                     mp_free_list_ptr := head_addr rest,
                     mp_nbr_free := length rest \<rparr>),
           MemErrNone)"
    using Cons by (simp add: mem_get_abs_def)
  then show ?thesis by blast
qed

lemma mem_get_abs_success_nbr_free_pred:
  assumes inv: "mem_model_inv mp"
      and nonempty: "mp_free_blocks mp = blk # rest"
  shows "(case mem_get_abs (Some mp) of
            (Some _, Some mp', MemErrNone) => Suc (mp_nbr_free mp') = mp_nbr_free mp
          | _ => False)"
proof -
  have len_eq: "mp_nbr_free mp = length (mp_free_blocks mp)"
    using inv by (simp add: mem_model_inv_def)
  show ?thesis
    using nonempty
    by (simp add: mem_get_abs_def len_eq)
qed

lemma mem_put_abs_progress_exists:
  assumes "mp_nbr_free mp < mp_nbr_max mp"
  shows "\<exists>mp'. mem_put_abs (Some mp) (Some blk) = (Some mp', MemErrNone)"
  using assms
  by (auto simp add: mem_put_abs_def)

lemma mem_put_abs_full_no_change:
  assumes "mp_nbr_free mp \<ge> mp_nbr_max mp"
  shows "mem_put_abs (Some mp) (Some blk) = (Some mp, MemErrFull)"
  using assms
  by (simp add: mem_put_abs_def)

lemma mem_put_abs_preserves_inv_if_fresh:
  assumes inv: "mem_model_inv mp"
      and room: "mp_nbr_free mp < mp_nbr_max mp"
      and fresh: "blk \<notin> set (mp_free_blocks mp)"
      and domain: "\<not> mp_created mp \<or> blk \<in> partition_block_domain mp"
  shows "(case mem_put_abs (Some mp) (Some blk) of
            (Some mp', MemErrNone) => mem_model_inv mp'
          | _ => False)"
proof -
  have len_eq: "mp_nbr_free mp = length (mp_free_blocks mp)"
    using inv by (simp add: mem_model_inv_def)
  have created_domain_new:
    "mp_created mp \<longrightarrow>
      (case mp_addr_ptr mp of
         None \<Rightarrow> False
       | Some base \<Rightarrow>
           valid_create_addr base \<and>
           set (blk # mp_free_blocks mp) \<subseteq> set (block_addrs_from base (mp_nbr_max mp) (mp_blk_size mp)))"
  proof
    assume created: "mp_created mp"
    have old_ok:
      "case mp_addr_ptr mp of
         None \<Rightarrow> False
       | Some base \<Rightarrow>
           valid_create_addr base \<and>
           set (mp_free_blocks mp) \<subseteq> set (block_addrs_from base (mp_nbr_max mp) (mp_blk_size mp))"
      using inv created
      unfolding mem_model_inv_def
      by auto
    have blk_ok:
      "case mp_addr_ptr mp of
         None \<Rightarrow> False
       | Some base \<Rightarrow>
           blk \<in> set (block_addrs_from base (mp_nbr_max mp) (mp_blk_size mp))"
    proof -
      have blk_in_domain: "blk \<in> partition_block_domain mp"
        using domain created by blast
      show ?thesis
        using blk_in_domain
        unfolding partition_block_domain_def
        by (cases "mp_addr_ptr mp") auto
    qed
    show "case mp_addr_ptr mp of
            None \<Rightarrow> False
          | Some base \<Rightarrow>
              valid_create_addr base \<and>
              set (blk # mp_free_blocks mp) \<subseteq> set (block_addrs_from base (mp_nbr_max mp) (mp_blk_size mp))"
      using old_ok blk_ok
      by (cases "mp_addr_ptr mp") auto
  qed
  let ?mp' = "mp \<lparr> mp_free_blocks := blk # mp_free_blocks mp,
                 mp_free_list_ptr := Some blk,
                 mp_nbr_free := Suc (length (mp_free_blocks mp)) \<rparr>"
  have inv_mp': "mem_model_inv ?mp'"
    using inv fresh created_domain_new
    unfolding mem_model_inv_def
    by auto
  show ?thesis
    using room inv_mp'
    by (simp add: mem_put_abs_def len_eq)
qed

end
