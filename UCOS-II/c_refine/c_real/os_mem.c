/* uC/OS-II Memory Management - Real Source Slice
   Extracted from os_mem.c V2.93.01 and adapted for c-parser.
   c-parser compatible strict C99 subset:
   - No #include (use local typedefs)
   - No ++/-- operators
   - No #ifdef / #if / #ifndef / #endif (no preprocessor conditionals)
   - No OS_ENTER_CRITICAL / OS_EXIT_CRITICAL
   - No OS_SAFETY_CRITICAL_EXCEPTION / OS_TRACE_* calls
   - No local variable address-of (&) except for globals
   - No function pointers
   - No union types
   - No recursion
   - No goto / switch fall-through
   - No floating point
   - No static local variables
   - No for-loops with variable declarations (C99 OK for c-parser)
   - sizeof used only on local types (not on system headers)
*/

typedef unsigned char INT8U;
typedef unsigned int INT16U;
typedef unsigned long INT32U;

typedef void ADDR;

/* OS_MEM control block - all fields always present */
typedef struct OS_MEM {
    ADDR    *OSMemAddr;      /* Pointer to beginning of memory partition      */
    ADDR    *OSMemFreeList;  /* Pointer to list of free memory blocks         */
    INT32U   OSMemBlkSize;   /* Size (in bytes) of each block                 */
    INT32U   OSMemNBlks;     /* Total number of blocks in the partition       */
    INT32U   OSMemNFree;     /* Number of free blocks remaining               */
    INT8U   *OSMemName;      /* Name of memory partition                      */
} OS_MEM;

/* OS_MEM_DATA - query result structure */
typedef struct OS_MEM_DATA {
    ADDR    *OSAddr;         /* Pointer to beginning of memory partition      */
    ADDR    *OSFreeList;     /* Pointer to list of free memory blocks         */
    INT32U   OSBlkSize;      /* Size (in bytes) of each block                 */
    INT32U   OSNBlks;        /* Total number of blocks                        */
    INT32U   OSNFree;        /* Number of free blocks                         */
    INT32U   OSNUsed;        /* Number of used blocks                         */
} OS_MEM_DATA;

/* Global variables */
static OS_MEM *OSMemFreeList;
static OS_MEM OSMemTbl[10];

/* OSMemClr - clear memory block */
static void OSMemClr(INT8U *pdest, INT32U size) {
    INT32U i;
    i = 0u;
    while (i < size) {
        pdest[i] = 0u;
        i = i + 1u;
    }
}

/* OSMemCreate: create a fixed-sized memory partition.
   uC/OS-II: OS_MEM *OSMemCreate(void *addr, INT32U nblks, INT32U blksize, INT8U *perr) */
OS_MEM *OSMemCreate(ADDR *addr, INT32U nblks, INT32U blksize, INT8U *perr) {
    OS_MEM *pmem;
    INT8U *pblk;
    ADDR **plink;
    INT32U loops;
    INT32U i;

    if (addr == (ADDR *)0) {
        *perr = 10u;
        return (OS_MEM *)0;
    }
    if (((INT32U)addr & 3u) != 0u) {
        *perr = 10u;
        return (OS_MEM *)0;
    }
    if (nblks < 2u) {
        *perr = 12u;
        return (OS_MEM *)0;
    }
    if (blksize < 4u) {
        *perr = 13u;
        return (OS_MEM *)0;
    }

    pmem = OSMemFreeList;
    if (pmem != (OS_MEM *)0) {
        OSMemFreeList = (OS_MEM *)pmem->OSMemFreeList;
    }
    if (pmem == (OS_MEM *)0) {
        *perr = 14u;
        return (OS_MEM *)0;
    }

    plink = (ADDR **)addr;
    pblk = (INT8U *)addr;
    loops = nblks - 1u;
    i = 0u;
    while (i < loops) {
        pblk = pblk + blksize;
        *plink = (ADDR *)pblk;
        plink = (ADDR **)pblk;
        i = i + 1u;
    }
    *plink = (ADDR *)0;

    pmem->OSMemAddr = addr;
    pmem->OSMemFreeList = addr;
    pmem->OSMemNFree = nblks;
    pmem->OSMemNBlks = nblks;
    pmem->OSMemBlkSize = blksize;

    *perr = 0u;
    return pmem;
}

/* OSMemGet: get a memory block from a partition.
   uC/OS-II: void *OSMemGet(OS_MEM *pmem, INT8U *perr) */
ADDR *OSMemGet(OS_MEM *pmem, INT8U *perr) {
    ADDR *pblk;

    if (pmem == (OS_MEM *)0) {
        *perr = 20u;
        return (ADDR *)0;
    }
    if (pmem->OSMemNFree > 0u) {
        pblk = pmem->OSMemFreeList;
        pmem->OSMemFreeList = *(ADDR **)pblk;
        pmem->OSMemNFree = pmem->OSMemNFree - 1u;
        *perr = 0u;
        return pblk;
    }
    *perr = 30u;
    return (ADDR *)0;
}

/* OSMemNameGet: get the name of a memory partition.
   uC/OS-II: INT8U OSMemNameGet(OS_MEM *pmem, INT8U **pname, INT8U *perr) */
INT8U OSMemNameGet(OS_MEM *pmem, INT8U **pname, INT8U *perr) {
    if (pmem == (OS_MEM *)0) {
        *perr = 20u;
        return 0u;
    }
    if (pname == (INT8U **)0) {
        *perr = 60u;
        return 0u;
    }
    *pname = pmem->OSMemName;
    *perr = 0u;
    return 0u;
}

/* OSMemNameSet: assign a name to a memory partition.
   uC/OS-II: void OSMemNameSet(OS_MEM *pmem, INT8U *pname, INT8U *perr) */
void OSMemNameSet(OS_MEM *pmem, INT8U *pname, INT8U *perr) {
    if (pmem == (OS_MEM *)0) {
        *perr = 20u;
        return;
    }
    if (pname == (INT8U *)0) {
        *perr = 60u;
        return;
    }
    pmem->OSMemName = pname;
    *perr = 0u;
}

/* OSMemPut: return a memory block to a partition.
   uC/OS-II: INT8U OSMemPut(OS_MEM *pmem, void *pblk) */
INT8U OSMemPut(OS_MEM *pmem, ADDR *pblk) {
    if (pmem == (OS_MEM *)0) {
        return 40u;
    }
    if (pblk == (ADDR *)0) {
        return 50u;
    }
    if (pmem->OSMemNFree >= pmem->OSMemNBlks) {
        return 70u;
    }
    *(ADDR **)pblk = pmem->OSMemFreeList;
    pmem->OSMemFreeList = pblk;
    pmem->OSMemNFree = pmem->OSMemNFree + 1u;
    return 0u;
}

/* OSMemQuery: query memory partition information.
   uC/OS-II: INT8U OSMemQuery(OS_MEM *pmem, OS_MEM_DATA *p_mem_data) */
INT8U OSMemQuery(OS_MEM *pmem, OS_MEM_DATA *p_mem_data) {
    if (pmem == (OS_MEM *)0) {
        return 20u;
    }
    if (p_mem_data == (OS_MEM_DATA *)0) {
        return 80u;
    }
    p_mem_data->OSAddr = pmem->OSMemAddr;
    p_mem_data->OSFreeList = pmem->OSMemFreeList;
    p_mem_data->OSBlkSize = pmem->OSMemBlkSize;
    p_mem_data->OSNBlks = pmem->OSMemNBlks;
    p_mem_data->OSNFree = pmem->OSMemNFree;
    p_mem_data->OSNUsed = p_mem_data->OSNBlks - p_mem_data->OSNFree;
    return 0u;
}

/* OS_MemInit: initialize the memory partition manager.
   uC/OS-II: void OS_MemInit(void) */
void OS_MemInit(void) {
    OS_MEM *pmem;
    INT16U i;

    OSMemClr((INT8U *)&OSMemTbl[0], sizeof(OSMemTbl));

    i = 0u;
    while (i < 9u) {
        pmem = &OSMemTbl[i];
        pmem->OSMemFreeList = (ADDR *)&OSMemTbl[i + 1u];
        pmem->OSMemName = (INT8U *)0;
        i = i + 1u;
    }
    pmem = &OSMemTbl[9u];
    pmem->OSMemFreeList = (ADDR *)0;
    pmem->OSMemName = (INT8U *)0;

    OSMemFreeList = &OSMemTbl[0];
}
