(* THIS FILE WAS AUTOMATICALLY GENERATED. DO NOT EDIT. *)
(* instead, see the skeleton file UcosMemModel_H.thy *)
theory UcosMemModel_H
imports UcosMemSupport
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
    MemCB (memType : obj_type) (memAddrPtr : "addr option") (memNamePtr : "addr option") (memFreeListPtr : "addr option") (memBlkSize : mem_size) (memNbrMax : mem_qty) (memNbrFree : mem_qty) (memFreeList : "addr list")

primrec
  memType_update :: "(obj_type \<Rightarrow> obj_type) \<Rightarrow> mem_cb \<Rightarrow> mem_cb"
where
  "memType_update f (MemCB v0 v1 v2 v3 v4 v5 v6 v7) = MemCB (f v0) v1 v2 v3 v4 v5 v6 v7"

primrec
  memAddrPtr_update :: "((addr option) \<Rightarrow> (addr option)) \<Rightarrow> mem_cb \<Rightarrow> mem_cb"
where
  "memAddrPtr_update f (MemCB v0 v1 v2 v3 v4 v5 v6 v7) = MemCB v0 (f v1) v2 v3 v4 v5 v6 v7"

primrec
  memNamePtr_update :: "((addr option) \<Rightarrow> (addr option)) \<Rightarrow> mem_cb \<Rightarrow> mem_cb"
where
  "memNamePtr_update f (MemCB v0 v1 v2 v3 v4 v5 v6 v7) = MemCB v0 v1 (f v2) v3 v4 v5 v6 v7"

primrec
  memFreeListPtr_update :: "((addr option) \<Rightarrow> (addr option)) \<Rightarrow> mem_cb \<Rightarrow> mem_cb"
where
  "memFreeListPtr_update f (MemCB v0 v1 v2 v3 v4 v5 v6 v7) = MemCB v0 v1 v2 (f v3) v4 v5 v6 v7"

primrec
  memBlkSize_update :: "(mem_size \<Rightarrow> mem_size) \<Rightarrow> mem_cb \<Rightarrow> mem_cb"
where
  "memBlkSize_update f (MemCB v0 v1 v2 v3 v4 v5 v6 v7) = MemCB v0 v1 v2 v3 (f v4) v5 v6 v7"

primrec
  memNbrMax_update :: "(mem_qty \<Rightarrow> mem_qty) \<Rightarrow> mem_cb \<Rightarrow> mem_cb"
where
  "memNbrMax_update f (MemCB v0 v1 v2 v3 v4 v5 v6 v7) = MemCB v0 v1 v2 v3 v4 (f v5) v6 v7"

primrec
  memNbrFree_update :: "(mem_qty \<Rightarrow> mem_qty) \<Rightarrow> mem_cb \<Rightarrow> mem_cb"
where
  "memNbrFree_update f (MemCB v0 v1 v2 v3 v4 v5 v6 v7) = MemCB v0 v1 v2 v3 v4 v5 (f v6) v7"

primrec
  memFreeList_update :: "((addr list) \<Rightarrow> (addr list)) \<Rightarrow> mem_cb \<Rightarrow> mem_cb"
where
  "memFreeList_update f (MemCB v0 v1 v2 v3 v4 v5 v6 v7) = MemCB v0 v1 v2 v3 v4 v5 v6 (f v7)"

abbreviation (input)
  MemCB_trans :: "(obj_type) \<Rightarrow> (addr option) \<Rightarrow> (addr option) \<Rightarrow> (addr option) \<Rightarrow> (mem_size) \<Rightarrow> (mem_qty) \<Rightarrow> (mem_qty) \<Rightarrow> (addr list) \<Rightarrow> mem_cb" ("MemCB'_ \<lparr> memType= _, memAddrPtr= _, memNamePtr= _, memFreeListPtr= _, memBlkSize= _, memNbrMax= _, memNbrFree= _, memFreeList= _ \<rparr>")
where
  "MemCB_ \<lparr> memType= v0, memAddrPtr= v1, memNamePtr= v2, memFreeListPtr= v3, memBlkSize= v4, memNbrMax= v5, memNbrFree= v6, memFreeList= v7 \<rparr> == MemCB v0 v1 v2 v3 v4 v5 v6 v7"

lemma memType_memType_update [simp]:
  "memType (memType_update f v) = f (memType v)"
  by (cases v) simp

lemma memType_memAddrPtr_update [simp]:
  "memType (memAddrPtr_update f v) = memType v"
  by (cases v) simp

lemma memType_memNamePtr_update [simp]:
  "memType (memNamePtr_update f v) = memType v"
  by (cases v) simp

lemma memType_memFreeListPtr_update [simp]:
  "memType (memFreeListPtr_update f v) = memType v"
  by (cases v) simp

lemma memType_memBlkSize_update [simp]:
  "memType (memBlkSize_update f v) = memType v"
  by (cases v) simp

lemma memType_memNbrMax_update [simp]:
  "memType (memNbrMax_update f v) = memType v"
  by (cases v) simp

lemma memType_memNbrFree_update [simp]:
  "memType (memNbrFree_update f v) = memType v"
  by (cases v) simp

lemma memType_memFreeList_update [simp]:
  "memType (memFreeList_update f v) = memType v"
  by (cases v) simp

lemma memAddrPtr_memType_update [simp]:
  "memAddrPtr (memType_update f v) = memAddrPtr v"
  by (cases v) simp

lemma memAddrPtr_memAddrPtr_update [simp]:
  "memAddrPtr (memAddrPtr_update f v) = f (memAddrPtr v)"
  by (cases v) simp

lemma memAddrPtr_memNamePtr_update [simp]:
  "memAddrPtr (memNamePtr_update f v) = memAddrPtr v"
  by (cases v) simp

lemma memAddrPtr_memFreeListPtr_update [simp]:
  "memAddrPtr (memFreeListPtr_update f v) = memAddrPtr v"
  by (cases v) simp

lemma memAddrPtr_memBlkSize_update [simp]:
  "memAddrPtr (memBlkSize_update f v) = memAddrPtr v"
  by (cases v) simp

lemma memAddrPtr_memNbrMax_update [simp]:
  "memAddrPtr (memNbrMax_update f v) = memAddrPtr v"
  by (cases v) simp

lemma memAddrPtr_memNbrFree_update [simp]:
  "memAddrPtr (memNbrFree_update f v) = memAddrPtr v"
  by (cases v) simp

lemma memAddrPtr_memFreeList_update [simp]:
  "memAddrPtr (memFreeList_update f v) = memAddrPtr v"
  by (cases v) simp

lemma memNamePtr_memType_update [simp]:
  "memNamePtr (memType_update f v) = memNamePtr v"
  by (cases v) simp

lemma memNamePtr_memAddrPtr_update [simp]:
  "memNamePtr (memAddrPtr_update f v) = memNamePtr v"
  by (cases v) simp

lemma memNamePtr_memNamePtr_update [simp]:
  "memNamePtr (memNamePtr_update f v) = f (memNamePtr v)"
  by (cases v) simp

lemma memNamePtr_memFreeListPtr_update [simp]:
  "memNamePtr (memFreeListPtr_update f v) = memNamePtr v"
  by (cases v) simp

lemma memNamePtr_memBlkSize_update [simp]:
  "memNamePtr (memBlkSize_update f v) = memNamePtr v"
  by (cases v) simp

lemma memNamePtr_memNbrMax_update [simp]:
  "memNamePtr (memNbrMax_update f v) = memNamePtr v"
  by (cases v) simp

lemma memNamePtr_memNbrFree_update [simp]:
  "memNamePtr (memNbrFree_update f v) = memNamePtr v"
  by (cases v) simp

lemma memNamePtr_memFreeList_update [simp]:
  "memNamePtr (memFreeList_update f v) = memNamePtr v"
  by (cases v) simp

lemma memFreeListPtr_memType_update [simp]:
  "memFreeListPtr (memType_update f v) = memFreeListPtr v"
  by (cases v) simp

lemma memFreeListPtr_memAddrPtr_update [simp]:
  "memFreeListPtr (memAddrPtr_update f v) = memFreeListPtr v"
  by (cases v) simp

lemma memFreeListPtr_memNamePtr_update [simp]:
  "memFreeListPtr (memNamePtr_update f v) = memFreeListPtr v"
  by (cases v) simp

lemma memFreeListPtr_memFreeListPtr_update [simp]:
  "memFreeListPtr (memFreeListPtr_update f v) = f (memFreeListPtr v)"
  by (cases v) simp

lemma memFreeListPtr_memBlkSize_update [simp]:
  "memFreeListPtr (memBlkSize_update f v) = memFreeListPtr v"
  by (cases v) simp

lemma memFreeListPtr_memNbrMax_update [simp]:
  "memFreeListPtr (memNbrMax_update f v) = memFreeListPtr v"
  by (cases v) simp

lemma memFreeListPtr_memNbrFree_update [simp]:
  "memFreeListPtr (memNbrFree_update f v) = memFreeListPtr v"
  by (cases v) simp

lemma memFreeListPtr_memFreeList_update [simp]:
  "memFreeListPtr (memFreeList_update f v) = memFreeListPtr v"
  by (cases v) simp

lemma memBlkSize_memType_update [simp]:
  "memBlkSize (memType_update f v) = memBlkSize v"
  by (cases v) simp

lemma memBlkSize_memAddrPtr_update [simp]:
  "memBlkSize (memAddrPtr_update f v) = memBlkSize v"
  by (cases v) simp

lemma memBlkSize_memNamePtr_update [simp]:
  "memBlkSize (memNamePtr_update f v) = memBlkSize v"
  by (cases v) simp

lemma memBlkSize_memFreeListPtr_update [simp]:
  "memBlkSize (memFreeListPtr_update f v) = memBlkSize v"
  by (cases v) simp

lemma memBlkSize_memBlkSize_update [simp]:
  "memBlkSize (memBlkSize_update f v) = f (memBlkSize v)"
  by (cases v) simp

lemma memBlkSize_memNbrMax_update [simp]:
  "memBlkSize (memNbrMax_update f v) = memBlkSize v"
  by (cases v) simp

lemma memBlkSize_memNbrFree_update [simp]:
  "memBlkSize (memNbrFree_update f v) = memBlkSize v"
  by (cases v) simp

lemma memBlkSize_memFreeList_update [simp]:
  "memBlkSize (memFreeList_update f v) = memBlkSize v"
  by (cases v) simp

lemma memNbrMax_memType_update [simp]:
  "memNbrMax (memType_update f v) = memNbrMax v"
  by (cases v) simp

lemma memNbrMax_memAddrPtr_update [simp]:
  "memNbrMax (memAddrPtr_update f v) = memNbrMax v"
  by (cases v) simp

lemma memNbrMax_memNamePtr_update [simp]:
  "memNbrMax (memNamePtr_update f v) = memNbrMax v"
  by (cases v) simp

lemma memNbrMax_memFreeListPtr_update [simp]:
  "memNbrMax (memFreeListPtr_update f v) = memNbrMax v"
  by (cases v) simp

lemma memNbrMax_memBlkSize_update [simp]:
  "memNbrMax (memBlkSize_update f v) = memNbrMax v"
  by (cases v) simp

lemma memNbrMax_memNbrMax_update [simp]:
  "memNbrMax (memNbrMax_update f v) = f (memNbrMax v)"
  by (cases v) simp

lemma memNbrMax_memNbrFree_update [simp]:
  "memNbrMax (memNbrFree_update f v) = memNbrMax v"
  by (cases v) simp

lemma memNbrMax_memFreeList_update [simp]:
  "memNbrMax (memFreeList_update f v) = memNbrMax v"
  by (cases v) simp

lemma memNbrFree_memType_update [simp]:
  "memNbrFree (memType_update f v) = memNbrFree v"
  by (cases v) simp

lemma memNbrFree_memAddrPtr_update [simp]:
  "memNbrFree (memAddrPtr_update f v) = memNbrFree v"
  by (cases v) simp

lemma memNbrFree_memNamePtr_update [simp]:
  "memNbrFree (memNamePtr_update f v) = memNbrFree v"
  by (cases v) simp

lemma memNbrFree_memFreeListPtr_update [simp]:
  "memNbrFree (memFreeListPtr_update f v) = memNbrFree v"
  by (cases v) simp

lemma memNbrFree_memBlkSize_update [simp]:
  "memNbrFree (memBlkSize_update f v) = memNbrFree v"
  by (cases v) simp

lemma memNbrFree_memNbrMax_update [simp]:
  "memNbrFree (memNbrMax_update f v) = memNbrFree v"
  by (cases v) simp

lemma memNbrFree_memNbrFree_update [simp]:
  "memNbrFree (memNbrFree_update f v) = f (memNbrFree v)"
  by (cases v) simp

lemma memNbrFree_memFreeList_update [simp]:
  "memNbrFree (memFreeList_update f v) = memNbrFree v"
  by (cases v) simp

lemma memFreeList_memType_update [simp]:
  "memFreeList (memType_update f v) = memFreeList v"
  by (cases v) simp

lemma memFreeList_memAddrPtr_update [simp]:
  "memFreeList (memAddrPtr_update f v) = memFreeList v"
  by (cases v) simp

lemma memFreeList_memNamePtr_update [simp]:
  "memFreeList (memNamePtr_update f v) = memFreeList v"
  by (cases v) simp

lemma memFreeList_memFreeListPtr_update [simp]:
  "memFreeList (memFreeListPtr_update f v) = memFreeList v"
  by (cases v) simp

lemma memFreeList_memBlkSize_update [simp]:
  "memFreeList (memBlkSize_update f v) = memFreeList v"
  by (cases v) simp

lemma memFreeList_memNbrMax_update [simp]:
  "memFreeList (memNbrMax_update f v) = memFreeList v"
  by (cases v) simp

lemma memFreeList_memNbrFree_update [simp]:
  "memFreeList (memNbrFree_update f v) = memFreeList v"
  by (cases v) simp

lemma memFreeList_memFreeList_update [simp]:
  "memFreeList (memFreeList_update f v) = f (memFreeList v)"
  by (cases v) simp

definition
mkMemCB :: "obj_type \<Rightarrow> addr option \<Rightarrow> addr option \<Rightarrow> addr option \<Rightarrow> mem_size \<Rightarrow> mem_qty \<Rightarrow> mem_qty \<Rightarrow> addr list \<Rightarrow> mem_cb"
where
"mkMemCB ty addrPtr namePtr freeListPtr blkSize nbrMax nbrFree freeList \<equiv>
  MemCB ty addrPtr namePtr freeListPtr blkSize nbrMax nbrFree freeList"

definition
emptyMemCB :: "mem_cb"
where
"emptyMemCB \<equiv>
  mkMemCB ObjTypeNone Nothing Nothing Nothing 0 0 0 []"

definition
headAddr :: "addr list \<Rightarrow> addr option"
where
"headAddr xs \<equiv>
  (case xs of
      [] \<Rightarrow>   Nothing
    | y # _ \<Rightarrow>   Just y
    )"

definition
withMemFreeList :: "mem_cb \<Rightarrow> addr list \<Rightarrow> mem_cb"
where
"withMemFreeList mem freeList \<equiv>
  mkMemCB
    (memType mem)
    (memAddrPtr mem)
    (memNamePtr mem)
    (headAddr freeList)
    (memBlkSize mem)
    (memNbrMax mem)
    (addrListLen freeList)
    freeList"

definition
syncMemCB :: "mem_cb \<Rightarrow> mem_cb"
where
"syncMemCB mem \<equiv>
  withMemFreeList mem (memFreeList mem)"

definition
osMemCreate :: "mem_cb \<Rightarrow> addr option \<Rightarrow> addr option \<Rightarrow> mem_qty \<Rightarrow> mem_size \<Rightarrow> (mem_cb * mem_err)"
where
"osMemCreate mem pName pAddr nBlks blkSize \<equiv>
  (case pAddr of
      None \<Rightarrow>   (mem, MemErrInvalidPAddr)
    | Some base \<Rightarrow>  
      if nBlks < 2
        then (mem, MemErrInvalidBlks)
        else
          if Not (validCreateAddr base)
            then (mem, MemErrInvalidPAddr)
            else
              if Not (validBlockSize blkSize)
                then (mem, MemErrInvalidSize)
                else
                  ( syncMemCB
                      (mkMemCB
                        ObjTypeMem
                        (Just base)
                        pName
                        Nothing
                        blkSize
                        nBlks
                        nBlks
                        (blockAddrs base nBlks blkSize))
                  , MemErrNone
                  )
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
          ( Just blk
          , Just (withMemFreeList mem rest)
          , MemErrNone
          )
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
              ( Just (withMemFreeList mem (blk # memFreeList mem))
              , MemErrNone
              )
        )
    )"


end
