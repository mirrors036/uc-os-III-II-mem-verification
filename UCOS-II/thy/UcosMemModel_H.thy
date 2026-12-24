(* THIS FILE WAS AUTOMATICALLY GENERATED. DO NOT EDIT. *)
(* instead, see the skeleton file UcosMemModel_H.thy *)
theory UcosMemModel_H
imports Ucos2MemSupport
begin

(* Generated from haskell/src/Ucos/Mem/Spec.hs via haskell-translator. *)

type_synonym addr = "integer"

type_synonym mem_qty = "integer"

type_synonym mem_size = "integer"

datatype obj_type =
    ObjTypeNone
  | ObjTypeMem

datatype mem_err =
    MemErrNone
  | MemErrInvalidBlks
  | MemErrInvalidPAddr
  | MemErrInvalidSize
  | MemErrInvalidPMem
  | MemErrNoFreeBlks
  | MemErrInvalidPBlk
  | MemErrFull

datatype mem_cb =
    MemCB (memAddr : "addr option") (memFreeList : "addr list") (memBlkSize : mem_size) (memNbrMax : mem_qty) (memNbrFree : mem_qty)

primrec
  memAddr_update :: "((addr option) \<Rightarrow> (addr option)) \<Rightarrow> mem_cb \<Rightarrow> mem_cb"
where
  "memAddr_update f (MemCB v0 v1 v2 v3 v4) = MemCB (f v0) v1 v2 v3 v4"

primrec
  memFreeList_update :: "((addr list) \<Rightarrow> (addr list)) \<Rightarrow> mem_cb \<Rightarrow> mem_cb"
where
  "memFreeList_update f (MemCB v0 v1 v2 v3 v4) = MemCB v0 (f v1) v2 v3 v4"

primrec
  memBlkSize_update :: "(mem_size \<Rightarrow> mem_size) \<Rightarrow> mem_cb \<Rightarrow> mem_cb"
where
  "memBlkSize_update f (MemCB v0 v1 v2 v3 v4) = MemCB v0 v1 (f v2) v3 v4"

primrec
  memNbrMax_update :: "(mem_qty \<Rightarrow> mem_qty) \<Rightarrow> mem_cb \<Rightarrow> mem_cb"
where
  "memNbrMax_update f (MemCB v0 v1 v2 v3 v4) = MemCB v0 v1 v2 (f v3) v4"

primrec
  memNbrFree_update :: "(mem_qty \<Rightarrow> mem_qty) \<Rightarrow> mem_cb \<Rightarrow> mem_cb"
where
  "memNbrFree_update f (MemCB v0 v1 v2 v3 v4) = MemCB v0 v1 v2 v3 (f v4)"

abbreviation (input)
  MemCB_trans :: "(addr option) \<Rightarrow> (addr list) \<Rightarrow> (mem_size) \<Rightarrow> (mem_qty) \<Rightarrow> (mem_qty) \<Rightarrow> mem_cb" ("MemCB'_ \<lparr> memAddr= _, memFreeList= _, memBlkSize= _, memNbrMax= _, memNbrFree= _ \<rparr>")
where
  "MemCB_ \<lparr> memAddr= v0, memFreeList= v1, memBlkSize= v2, memNbrMax= v3, memNbrFree= v4 \<rparr> == MemCB v0 v1 v2 v3 v4"

lemma memAddr_memAddr_update [simp]:
  "memAddr (memAddr_update f v) = f (memAddr v)"
  by (cases v; simp)

lemma memAddr_memFreeList_update [simp]:
  "memAddr (memFreeList_update f v) = memAddr v"
  by (cases v; simp)

lemma memAddr_memBlkSize_update [simp]:
  "memAddr (memBlkSize_update f v) = memAddr v"
  by (cases v; simp)

lemma memAddr_memNbrMax_update [simp]:
  "memAddr (memNbrMax_update f v) = memAddr v"
  by (cases v; simp)

lemma memAddr_memNbrFree_update [simp]:
  "memAddr (memNbrFree_update f v) = memAddr v"
  by (cases v; simp)

lemma memFreeList_memAddr_update [simp]:
  "memFreeList (memAddr_update f v) = memFreeList v"
  by (cases v; simp)

lemma memFreeList_memFreeList_update [simp]:
  "memFreeList (memFreeList_update f v) = f (memFreeList v)"
  by (cases v; simp)

lemma memFreeList_memBlkSize_update [simp]:
  "memFreeList (memBlkSize_update f v) = memFreeList v"
  by (cases v; simp)

lemma memFreeList_memNbrMax_update [simp]:
  "memFreeList (memNbrMax_update f v) = memFreeList v"
  by (cases v; simp)

lemma memFreeList_memNbrFree_update [simp]:
  "memFreeList (memNbrFree_update f v) = memFreeList v"
  by (cases v; simp)

lemma memBlkSize_memAddr_update [simp]:
  "memBlkSize (memAddr_update f v) = memBlkSize v"
  by (cases v; simp)

lemma memBlkSize_memFreeList_update [simp]:
  "memBlkSize (memFreeList_update f v) = memBlkSize v"
  by (cases v; simp)

lemma memBlkSize_memBlkSize_update [simp]:
  "memBlkSize (memBlkSize_update f v) = f (memBlkSize v)"
  by (cases v; simp)

lemma memBlkSize_memNbrMax_update [simp]:
  "memBlkSize (memNbrMax_update f v) = memBlkSize v"
  by (cases v; simp)

lemma memBlkSize_memNbrFree_update [simp]:
  "memBlkSize (memNbrFree_update f v) = memBlkSize v"
  by (cases v; simp)

lemma memNbrMax_memAddr_update [simp]:
  "memNbrMax (memAddr_update f v) = memNbrMax v"
  by (cases v; simp)

lemma memNbrMax_memFreeList_update [simp]:
  "memNbrMax (memFreeList_update f v) = memNbrMax v"
  by (cases v; simp)

lemma memNbrMax_memBlkSize_update [simp]:
  "memNbrMax (memBlkSize_update f v) = memNbrMax v"
  by (cases v; simp)

lemma memNbrMax_memNbrMax_update [simp]:
  "memNbrMax (memNbrMax_update f v) = f (memNbrMax v)"
  by (cases v; simp)

lemma memNbrMax_memNbrFree_update [simp]:
  "memNbrMax (memNbrFree_update f v) = memNbrMax v"
  by (cases v; simp)

lemma memNbrFree_memAddr_update [simp]:
  "memNbrFree (memAddr_update f v) = memNbrFree v"
  by (cases v; simp)

lemma memNbrFree_memFreeList_update [simp]:
  "memNbrFree (memFreeList_update f v) = memNbrFree v"
  by (cases v; simp)

lemma memNbrFree_memBlkSize_update [simp]:
  "memNbrFree (memBlkSize_update f v) = memNbrFree v"
  by (cases v; simp)

lemma memNbrFree_memNbrMax_update [simp]:
  "memNbrFree (memNbrMax_update f v) = memNbrFree v"
  by (cases v; simp)

lemma memNbrFree_memNbrFree_update [simp]:
  "memNbrFree (memNbrFree_update f v) = f (memNbrFree v)"
  by (cases v; simp)

datatype mem_data =
    MemData (mdAddr : "addr option") (mdFreeList : "addr list") (mdBlkSize : mem_size) (mdNbrBlks : mem_qty) (mdNbrFree : mem_qty) (mdNbrUsed : mem_qty)

primrec
  mdAddr_update :: "((addr option) \<Rightarrow> (addr option)) \<Rightarrow> mem_data \<Rightarrow> mem_data"
where
  "mdAddr_update f (MemData v0 v1 v2 v3 v4 v5) = MemData (f v0) v1 v2 v3 v4 v5"

primrec
  mdFreeList_update :: "((addr list) \<Rightarrow> (addr list)) \<Rightarrow> mem_data \<Rightarrow> mem_data"
where
  "mdFreeList_update f (MemData v0 v1 v2 v3 v4 v5) = MemData v0 (f v1) v2 v3 v4 v5"

primrec
  mdBlkSize_update :: "(mem_size \<Rightarrow> mem_size) \<Rightarrow> mem_data \<Rightarrow> mem_data"
where
  "mdBlkSize_update f (MemData v0 v1 v2 v3 v4 v5) = MemData v0 v1 (f v2) v3 v4 v5"

primrec
  mdNbrBlks_update :: "(mem_qty \<Rightarrow> mem_qty) \<Rightarrow> mem_data \<Rightarrow> mem_data"
where
  "mdNbrBlks_update f (MemData v0 v1 v2 v3 v4 v5) = MemData v0 v1 v2 (f v3) v4 v5"

primrec
  mdNbrFree_update :: "(mem_qty \<Rightarrow> mem_qty) \<Rightarrow> mem_data \<Rightarrow> mem_data"
where
  "mdNbrFree_update f (MemData v0 v1 v2 v3 v4 v5) = MemData v0 v1 v2 v3 (f v4) v5"

primrec
  mdNbrUsed_update :: "(mem_qty \<Rightarrow> mem_qty) \<Rightarrow> mem_data \<Rightarrow> mem_data"
where
  "mdNbrUsed_update f (MemData v0 v1 v2 v3 v4 v5) = MemData v0 v1 v2 v3 v4 (f v5)"

abbreviation (input)
  MemData_trans :: "(addr option) \<Rightarrow> (addr list) \<Rightarrow> (mem_size) \<Rightarrow> (mem_qty) \<Rightarrow> (mem_qty) \<Rightarrow> (mem_qty) \<Rightarrow> mem_data" ("MemData'_ \<lparr> mdAddr= _, mdFreeList= _, mdBlkSize= _, mdNbrBlks= _, mdNbrFree= _, mdNbrUsed= _ \<rparr>")
where
  "MemData_ \<lparr> mdAddr= v0, mdFreeList= v1, mdBlkSize= v2, mdNbrBlks= v3, mdNbrFree= v4, mdNbrUsed= v5 \<rparr> == MemData v0 v1 v2 v3 v4 v5"

lemma mdAddr_mdAddr_update [simp]:
  "mdAddr (mdAddr_update f v) = f (mdAddr v)"
  by (cases v; simp)

lemma mdAddr_mdFreeList_update [simp]:
  "mdAddr (mdFreeList_update f v) = mdAddr v"
  by (cases v; simp)

lemma mdAddr_mdBlkSize_update [simp]:
  "mdAddr (mdBlkSize_update f v) = mdAddr v"
  by (cases v; simp)

lemma mdAddr_mdNbrBlks_update [simp]:
  "mdAddr (mdNbrBlks_update f v) = mdAddr v"
  by (cases v; simp)

lemma mdAddr_mdNbrFree_update [simp]:
  "mdAddr (mdNbrFree_update f v) = mdAddr v"
  by (cases v; simp)

lemma mdAddr_mdNbrUsed_update [simp]:
  "mdAddr (mdNbrUsed_update f v) = mdAddr v"
  by (cases v; simp)

lemma mdFreeList_mdAddr_update [simp]:
  "mdFreeList (mdAddr_update f v) = mdFreeList v"
  by (cases v; simp)

lemma mdFreeList_mdFreeList_update [simp]:
  "mdFreeList (mdFreeList_update f v) = f (mdFreeList v)"
  by (cases v; simp)

lemma mdFreeList_mdBlkSize_update [simp]:
  "mdFreeList (mdBlkSize_update f v) = mdFreeList v"
  by (cases v; simp)

lemma mdFreeList_mdNbrBlks_update [simp]:
  "mdFreeList (mdNbrBlks_update f v) = mdFreeList v"
  by (cases v; simp)

lemma mdFreeList_mdNbrFree_update [simp]:
  "mdFreeList (mdNbrFree_update f v) = mdFreeList v"
  by (cases v; simp)

lemma mdFreeList_mdNbrUsed_update [simp]:
  "mdFreeList (mdNbrUsed_update f v) = mdFreeList v"
  by (cases v; simp)

lemma mdBlkSize_mdAddr_update [simp]:
  "mdBlkSize (mdAddr_update f v) = mdBlkSize v"
  by (cases v; simp)

lemma mdBlkSize_mdFreeList_update [simp]:
  "mdBlkSize (mdFreeList_update f v) = mdBlkSize v"
  by (cases v; simp)

lemma mdBlkSize_mdBlkSize_update [simp]:
  "mdBlkSize (mdBlkSize_update f v) = f (mdBlkSize v)"
  by (cases v; simp)

lemma mdBlkSize_mdNbrBlks_update [simp]:
  "mdBlkSize (mdNbrBlks_update f v) = mdBlkSize v"
  by (cases v; simp)

lemma mdBlkSize_mdNbrFree_update [simp]:
  "mdBlkSize (mdNbrFree_update f v) = mdBlkSize v"
  by (cases v; simp)

lemma mdBlkSize_mdNbrUsed_update [simp]:
  "mdBlkSize (mdNbrUsed_update f v) = mdBlkSize v"
  by (cases v; simp)

lemma mdNbrBlks_mdAddr_update [simp]:
  "mdNbrBlks (mdAddr_update f v) = mdNbrBlks v"
  by (cases v; simp)

lemma mdNbrBlks_mdFreeList_update [simp]:
  "mdNbrBlks (mdFreeList_update f v) = mdNbrBlks v"
  by (cases v; simp)

lemma mdNbrBlks_mdBlkSize_update [simp]:
  "mdNbrBlks (mdBlkSize_update f v) = mdNbrBlks v"
  by (cases v; simp)

lemma mdNbrBlks_mdNbrBlks_update [simp]:
  "mdNbrBlks (mdNbrBlks_update f v) = f (mdNbrBlks v)"
  by (cases v; simp)

lemma mdNbrBlks_mdNbrFree_update [simp]:
  "mdNbrBlks (mdNbrFree_update f v) = mdNbrBlks v"
  by (cases v; simp)

lemma mdNbrBlks_mdNbrUsed_update [simp]:
  "mdNbrBlks (mdNbrUsed_update f v) = mdNbrBlks v"
  by (cases v; simp)

lemma mdNbrFree_mdAddr_update [simp]:
  "mdNbrFree (mdAddr_update f v) = mdNbrFree v"
  by (cases v; simp)

lemma mdNbrFree_mdFreeList_update [simp]:
  "mdNbrFree (mdFreeList_update f v) = mdNbrFree v"
  by (cases v; simp)

lemma mdNbrFree_mdBlkSize_update [simp]:
  "mdNbrFree (mdBlkSize_update f v) = mdNbrFree v"
  by (cases v; simp)

lemma mdNbrFree_mdNbrBlks_update [simp]:
  "mdNbrFree (mdNbrBlks_update f v) = mdNbrFree v"
  by (cases v; simp)

lemma mdNbrFree_mdNbrFree_update [simp]:
  "mdNbrFree (mdNbrFree_update f v) = f (mdNbrFree v)"
  by (cases v; simp)

lemma mdNbrFree_mdNbrUsed_update [simp]:
  "mdNbrFree (mdNbrUsed_update f v) = mdNbrFree v"
  by (cases v; simp)

lemma mdNbrUsed_mdAddr_update [simp]:
  "mdNbrUsed (mdAddr_update f v) = mdNbrUsed v"
  by (cases v; simp)

lemma mdNbrUsed_mdFreeList_update [simp]:
  "mdNbrUsed (mdFreeList_update f v) = mdNbrUsed v"
  by (cases v; simp)

lemma mdNbrUsed_mdBlkSize_update [simp]:
  "mdNbrUsed (mdBlkSize_update f v) = mdNbrUsed v"
  by (cases v; simp)

lemma mdNbrUsed_mdNbrBlks_update [simp]:
  "mdNbrUsed (mdNbrBlks_update f v) = mdNbrUsed v"
  by (cases v; simp)

lemma mdNbrUsed_mdNbrFree_update [simp]:
  "mdNbrUsed (mdNbrFree_update f v) = mdNbrUsed v"
  by (cases v; simp)

lemma mdNbrUsed_mdNbrUsed_update [simp]:
  "mdNbrUsed (mdNbrUsed_update f v) = f (mdNbrUsed v)"
  by (cases v; simp)

definition
emptyMemCB :: "mem_cb"
where
"emptyMemCB \<equiv>
  MemCB Nothing [] 0 0 0"

definition
osMemCreate :: "addr option \<Rightarrow> mem_qty \<Rightarrow> mem_size \<Rightarrow> (mem_cb * mem_err)"
where
"osMemCreate pAddr nBlks blkSize \<equiv>
  (case pAddr of
      None \<Rightarrow>   (emptyMemCB, MemErrInvalidPAddr)
    | Some base \<Rightarrow>  
      if nBlks < 2
        then (emptyMemCB, MemErrInvalidBlks)
      else if blkSize < pointerSize
        then (emptyMemCB, MemErrInvalidSize)
      else if base mod pointerSize \<noteq> 0
        then (emptyMemCB, MemErrInvalidPAddr)
      else
        let freeList = blockAddrs base nBlks blkSize
        in (MemCB (Just base) freeList blkSize nBlks nBlks, MemErrNone)
    )"

definition
osMemGet :: "mem_cb option \<Rightarrow> (addr option * mem_cb option * mem_err)"
where
"osMemGet pMem \<equiv>
  (case pMem of
      None \<Rightarrow>   (Nothing, Nothing, MemErrInvalidPMem)
    | Some mem \<Rightarrow>  
      (case memFreeList mem of
          [] \<Rightarrow>   (Nothing, Just mem, MemErrNoFreeBlks)
        | blk # rest \<Rightarrow>  
          let mem' = mem \<lparr> memFreeList := rest, memNbrFree := memNbrFree mem - 1 \<rparr>
          in (Just blk, Just mem', MemErrNone)
        )
    )"

definition
osMemPut :: "mem_cb option \<Rightarrow> addr option \<Rightarrow> (mem_cb option * mem_err)"
where
"osMemPut pMem pBlk \<equiv>
  (case pMem of
      None \<Rightarrow>   (Nothing, MemErrInvalidPMem)
    | Some mem \<Rightarrow>  
      (case pBlk of
          None \<Rightarrow>   (Just mem, MemErrInvalidPBlk)
        | Some blk \<Rightarrow>  
          if memNbrFree mem \<ge> memNbrMax mem
            then (Just mem, MemErrFull)
          else
            let newFree = blk # memFreeList mem
            in (Just (mem \<lparr> memFreeList := newFree, memNbrFree := memNbrFree mem + 1 \<rparr>), MemErrNone)
        )
    )"

definition
osMemQuery :: "mem_cb \<Rightarrow> mem_data"
where
"osMemQuery mem \<equiv>
  MemData (memAddr mem) (memFreeList mem) (memBlkSize mem)
          (memNbrMax mem) (memNbrFree mem)
          (memNbrMax mem - memNbrFree mem)"

definition
headAddr :: "addr list \<Rightarrow> addr option"
where
"headAddr x0\<equiv> (case x0 of
    [] \<Rightarrow>    Nothing
  | (x#_) \<Rightarrow>    Just x
  )"

definition
osMemNameGet :: "mem_cb \<Rightarrow> unit list"
where
"osMemNameGet mem \<equiv> []"

definition
osMemNameSet :: "mem_cb \<Rightarrow> unit list \<Rightarrow> mem_cb"
where
"osMemNameSet mem name \<equiv> mem"

definition
osMemInit :: "mem_cb list \<Rightarrow> (mem_cb list * mem_cb)"
where
"osMemInit tbl \<equiv>
  let freeList = head tbl
  in (tbl, freeList)"


end
