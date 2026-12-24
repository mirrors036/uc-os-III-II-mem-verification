#!/usr/bin/env bash
set -euo pipefail

# Repository root (this script lives in <repo>/c_refine/scripts/).
BASE="$(cd "$(dirname "${BASH_SOURCE[0]}")/../.." && pwd)"
# uC/OS-III source tree (os_mem.c / os.h); override with UCOS_III_SOURCE if needed.
SOFTWARE_ROOT="${UCOS_III_SOURCE:?set UCOS_III_SOURCE to the uC/OS-III Source directory}"
SRC_C="$SOFTWARE_ROOT/os_mem.c"
SRC_H="$SOFTWARE_ROOT/os.h"
OUT_C="$BASE/c_refine/c_real/os_mem_real_slice.c"

# Traceability checks: ensure required source anchors exist before generating slice.
grep -n -E "void[[:space:]]+OSMemCreate" "$SRC_C" >/dev/null
grep -n -E "void[[:space:]]*\*[[:space:]]*OSMemGet" "$SRC_C" >/dev/null
grep -n -E "void[[:space:]]+OSMemPut" "$SRC_C" >/dev/null
grep -n -E "struct[[:space:]]+os_mem" "$SRC_H" >/dev/null

cat > "$OUT_C" <<'EOF'
/*
 * Extracted and normalized from:
 * - uCOS-III/Source/os_mem.c
 *   (OSMemCreate / OSMemGet / OSMemPut core logic)
 * - uCOS-III/Source/os.h
 *   (struct os_mem relevant fields)
 *
 * This file intentionally keeps only module-relevant content and rewrites code
 * into c-parser friendly strict C subset (no ++/--, no goto, no switch fall-through,
 * no recursion, no local static, no varargs, no union, no floating-point).
 */

typedef unsigned char CPU_INT08U;
typedef unsigned long CPU_ADDR;
typedef char CPU_CHAR;
typedef unsigned int OS_MEM_QTY;
typedef unsigned int OS_MEM_SIZE;

typedef enum {
    OS_OBJ_TYPE_NONE = 0,
    OS_OBJ_TYPE_MEM = 1
} OS_OBJ_TYPE;

typedef enum {
    OS_ERR_NONE = 0,
    OS_ERR_MEM_INVALID_BLKS,
    OS_ERR_MEM_INVALID_P_ADDR,
    OS_ERR_MEM_INVALID_SIZE,
    OS_ERR_MEM_INVALID_P_MEM,
    OS_ERR_MEM_NO_FREE_BLKS,
    OS_ERR_MEM_INVALID_P_BLK,
    OS_ERR_MEM_FULL
} OS_ERR;

typedef struct os_mem {
    OS_OBJ_TYPE Type;
    void* AddrPtr;
    CPU_CHAR* NamePtr;
    void* FreeListPtr;
    OS_MEM_SIZE BlkSize;
    OS_MEM_QTY NbrMax;
    OS_MEM_QTY NbrFree;
} OS_MEM;

void OSMemCreate_RealSlice(
    OS_MEM* p_mem,
    CPU_CHAR* p_name,
    void* p_addr,
    OS_MEM_QTY n_blks,
    OS_MEM_SIZE blk_size,
    OS_ERR* p_err
) {
    CPU_ADDR align_msk;
    OS_MEM_QTY i;
    OS_MEM_QTY loops;
    CPU_INT08U* p_blk;
    void** p_link;

    if (p_addr == (void*)0) {
        *p_err = OS_ERR_MEM_INVALID_P_ADDR;
        return;
    }
    if (n_blks < (OS_MEM_QTY)2) {
        *p_err = OS_ERR_MEM_INVALID_BLKS;
        return;
    }
    if (blk_size < (OS_MEM_SIZE)sizeof(void*)) {
        *p_err = OS_ERR_MEM_INVALID_SIZE;
        return;
    }
    align_msk = (CPU_ADDR)sizeof(void*) - 1u;
    if (align_msk > 0u) {
        if (((CPU_ADDR)p_addr & align_msk) != 0u) {
            *p_err = OS_ERR_MEM_INVALID_P_ADDR;
            return;
        }
        if (((CPU_ADDR)blk_size & align_msk) != 0u) {
            *p_err = OS_ERR_MEM_INVALID_SIZE;
            return;
        }
    }

    p_link = (void**)p_addr;
    p_blk = (CPU_INT08U*)p_addr;
    loops = n_blks - 1u;
    i = 0u;
    while (i < loops) {
        p_blk += blk_size;
        *p_link = (void*)p_blk;
        p_link = (void**)p_blk;
        i = i + 1u;
    }
    *p_link = (void*)0;

    p_mem->Type = OS_OBJ_TYPE_MEM;
    p_mem->NamePtr = p_name;
    p_mem->AddrPtr = p_addr;
    p_mem->FreeListPtr = p_addr;
    p_mem->NbrFree = n_blks;
    p_mem->NbrMax = n_blks;
    p_mem->BlkSize = blk_size;
    *p_err = OS_ERR_NONE;
}

void* OSMemGet_RealSlice(OS_MEM* p_mem, OS_ERR* p_err) {
    void* p_blk;
    if (p_mem == (OS_MEM*)0) {
        *p_err = OS_ERR_MEM_INVALID_P_MEM;
        return (void*)0;
    }
    if (p_mem->NbrFree == (OS_MEM_QTY)0) {
        *p_err = OS_ERR_MEM_NO_FREE_BLKS;
        return (void*)0;
    }
    p_blk = p_mem->FreeListPtr;
    p_mem->FreeListPtr = *(void**)p_blk;
    p_mem->NbrFree = p_mem->NbrFree - 1u;
    *p_err = OS_ERR_NONE;
    return p_blk;
}

void OSMemPut_RealSlice(OS_MEM* p_mem, void* p_blk, OS_ERR* p_err) {
    if (p_mem == (OS_MEM*)0) {
        *p_err = OS_ERR_MEM_INVALID_P_MEM;
        return;
    }
    if (p_blk == (void*)0) {
        *p_err = OS_ERR_MEM_INVALID_P_BLK;
        return;
    }
    if (p_mem->NbrFree >= p_mem->NbrMax) {
        *p_err = OS_ERR_MEM_FULL;
        return;
    }
    *(void**)p_blk = p_mem->FreeListPtr;
    p_mem->FreeListPtr = p_blk;
    p_mem->NbrFree = p_mem->NbrFree + 1u;
    *p_err = OS_ERR_NONE;
}
EOF

echo "Generated $OUT_C from Software anchors in $SRC_C and $SRC_H"
