/* Generated C for uC/OS-II memory management - from Haskell spec.
   c-parser compatible strict C99 subset:
   - No #include (use local typedefs)
   - No ++/-- operators
   - No #ifdef / preprocessor conditionals
   - No OS_ENTER_CRITICAL / OS_EXIT_CRITICAL
   - No local variable address-of (&)
   - No goto / switch fall-through
   - No floating point
   - No recursion
   - No function pointers
   - No union types
   - No malloc/free (simple static allocation)
*/

typedef long long integer;
typedef integer Addr;
typedef integer MemQty;
typedef integer MemSize;

typedef enum {
    MEM_ERR_NONE = 0,
    MEM_ERR_INVALID_BLKS,
    MEM_ERR_INVALID_P_ADDR,
    MEM_ERR_INVALID_SIZE,
    MEM_ERR_INVALID_P_MEM,
    MEM_ERR_NO_FREE_BLKS,
    MEM_ERR_INVALID_P_BLK,
    MEM_ERR_FULL
} MemErr;

#define MAX_FREE_BLOCKS 256

typedef struct {
    Addr memAddr;
    Addr freeArray[MAX_FREE_BLOCKS];
    MemQty freeLen;
    MemSize memBlkSize;
    MemQty memNbrMax;
    MemQty memNbrFree;
} MemCB;

static const MemSize pointerSize = 4;

/* OSMemCreate: create a fixed-sized memory partition
   Returns: 0 if error, non-zero if success (stored in err) */
integer OSMemCreate(MemCB *pMem, Addr pAddr, MemQty nBlks, MemSize blkSize, MemErr *err) {
    MemQty i;
    Addr baseAddr;

    if (pAddr == 0) {
        *err = MEM_ERR_INVALID_P_ADDR;
        return 0;
    }
    if (nBlks < 2) {
        *err = MEM_ERR_INVALID_BLKS;
        return 0;
    }
    if (blkSize < pointerSize) {
        *err = MEM_ERR_INVALID_SIZE;
        return 0;
    }
    if ((pAddr % pointerSize) != 0) {
        *err = MEM_ERR_INVALID_P_ADDR;
        return 0;
    }

    pMem->memAddr = pAddr;
    pMem->memBlkSize = blkSize;
    pMem->memNbrMax = nBlks;
    pMem->memNbrFree = nBlks;

    if (nBlks > MAX_FREE_BLOCKS) {
        pMem->freeLen = MAX_FREE_BLOCKS;
    } else {
        pMem->freeLen = nBlks;
    }
    baseAddr = pAddr;
    i = 0;
    while (i < pMem->freeLen) {
        pMem->freeArray[i] = baseAddr + (i * blkSize);
        i = i + 1;
    }
    *err = MEM_ERR_NONE;
    return 1;
}

/* OSMemGet: get a memory block from a partition
   Returns: address of the block, or 0 if error */
Addr OSMemGet(MemCB *pMem, MemErr *err) {
    Addr blk;
    MemQty i;

    if (pMem == 0) {
        *err = MEM_ERR_INVALID_P_MEM;
        return 0;
    }
    if (pMem->freeLen <= 0) {
        *err = MEM_ERR_NO_FREE_BLKS;
        return 0;
    }

    blk = pMem->freeArray[0];
    i = 1;
    while (i < pMem->freeLen) {
        pMem->freeArray[i - 1] = pMem->freeArray[i];
        i = i + 1;
    }
    pMem->freeLen = pMem->freeLen - 1;
    pMem->memNbrFree = pMem->freeLen;
    *err = MEM_ERR_NONE;
    return blk;
}

/* OSMemPut: return a memory block to a partition
   Returns: error code */
MemErr OSMemPut(MemCB *pMem, Addr pBlk) {
    MemQty i;

    if (pMem == 0) {
        return MEM_ERR_INVALID_P_MEM;
    }
    if (pBlk == 0) {
        return MEM_ERR_INVALID_P_BLK;
    }
    if (pMem->memNbrFree >= pMem->memNbrMax) {
        return MEM_ERR_FULL;
    }

    i = pMem->freeLen;
    while (i > 0) {
        pMem->freeArray[i] = pMem->freeArray[i - 1];
        i = i - 1;
    }
    pMem->freeArray[0] = pBlk;
    pMem->freeLen = pMem->freeLen + 1;
    pMem->memNbrFree = pMem->freeLen;
    return MEM_ERR_NONE;
}
