typedef long long integer;
typedef integer Addr;
typedef integer MemQty;
typedef integer MemSize;
typedef unsigned long addr_word;

typedef enum {
    OBJ_TYPE_NONE = 0,
    OBJ_TYPE_MEM = 1
} ObjType;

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

typedef struct {
    ObjType memType;
    Addr* memAddrPtr;
    Addr* memNamePtr;
    Addr* memFreeListPtr;
    MemSize memBlkSize;
    MemQty memNbrMax;
    MemQty memNbrFree;
    Addr freeArray[256];
    MemQty freeLen;
} MemCB;

static const MemSize pointerSize = 4;

static int validCreateAddr(Addr a) {
    return (a % pointerSize) == 0;
}

static int validBlockSize(MemSize blkSize) {
    return (blkSize >= pointerSize) && ((blkSize % pointerSize) == 0);
}

static Addr* headAddr(MemCB* m) {
    if (m->freeLen <= 0) {
        return (Addr*)0;
    }
    return (Addr*)(addr_word)m->freeArray[0];
}

void OSMemCreate_HS(
    MemCB* mem,
    Addr* pName,
    Addr* pAddr,
    MemQty nBlks,
    MemSize blkSize,
    MemErr* outErr
) {
    MemQty i;

    if (pAddr == (Addr*)0) {
        *outErr = MEM_ERR_INVALID_P_ADDR;
        return;
    }
    if (nBlks < 2) {
        *outErr = MEM_ERR_INVALID_BLKS;
        return;
    }
    if (!validCreateAddr(*pAddr)) {
        *outErr = MEM_ERR_INVALID_P_ADDR;
        return;
    }
    if (!validBlockSize(blkSize)) {
        *outErr = MEM_ERR_INVALID_SIZE;
        return;
    }

    mem->memType = OBJ_TYPE_MEM;
    mem->memAddrPtr = pAddr;
    mem->memNamePtr = pName;
    mem->memBlkSize = blkSize;
    mem->memNbrMax = nBlks;
    mem->memNbrFree = nBlks;

    if (nBlks > 256) {
        nBlks = 256;
    }
    mem->freeLen = nBlks;
    i = 0;
    while (i < nBlks) {
        mem->freeArray[i] = (*pAddr) + (i * blkSize);
        i = i + 1;
    }
    mem->memFreeListPtr = headAddr(mem);
    *outErr = MEM_ERR_NONE;
}

Addr* OSMemGet_HS(MemCB* pMem, MemErr* outErr) {
    MemQty i;
    if (pMem == (MemCB*)0) {
        *outErr = MEM_ERR_INVALID_P_MEM;
        return (Addr*)0;
    }
    if (pMem->freeLen <= 0) {
        *outErr = MEM_ERR_NO_FREE_BLKS;
        return (Addr*)0;
    }

    Addr blk = pMem->freeArray[0];
    i = 1;
    while (i < pMem->freeLen) {
        pMem->freeArray[i - 1] = pMem->freeArray[i];
        i = i + 1;
    }
    pMem->freeLen = pMem->freeLen - 1;
    pMem->memNbrFree = pMem->freeLen;
    pMem->memFreeListPtr = headAddr(pMem);
    *outErr = MEM_ERR_NONE;
    return (Addr*)(addr_word)blk;
}

void OSMemPut_HS(MemCB* pMem, Addr* pBlk, MemErr* outErr) {
    MemQty i;
    if (pMem == (MemCB*)0) {
        *outErr = MEM_ERR_INVALID_P_MEM;
        return;
    }
    if (pBlk == (Addr*)0) {
        *outErr = MEM_ERR_INVALID_P_BLK;
        return;
    }
    if (pMem->memNbrFree >= pMem->memNbrMax) {
        *outErr = MEM_ERR_FULL;
        return;
    }

    i = pMem->freeLen;
    while (i > 0) {
        pMem->freeArray[i] = pMem->freeArray[i - 1];
        i = i - 1;
    }
    pMem->freeArray[0] = (Addr)(addr_word)pBlk;
    pMem->freeLen = pMem->freeLen + 1;
    pMem->memNbrFree = pMem->freeLen;
    pMem->memFreeListPtr = headAddr(pMem);
    *outErr = MEM_ERR_NONE;
}
