// +build amd64,!noasm

#include "textflag.h"

// func subtractUint64AVX2(a, b, result *uint64, n int)
TEXT ·subtractUint64AVX2(SB), NOSPLIT, $0
    MOVQ a+0(FP), SI    // a pointer
    MOVQ b+8(FP), DI    // b pointer
    MOVQ result+16(FP), DX // result pointer
    MOVQ n+24(FP), CX   // length of slice

    CMPQ CX, $4
    JL end              // If length < 4, exit

loop:
    VMOVDQU (SI), Y0    // Load 4 uint64s from a
    VMOVDQU (DI), Y1    // Load 4 uint64s from b
    VPSUBQ Y1, Y0, Y0   // Subtract b from a
    VMOVDQU Y0, (DX)    // Store result

    ADDQ $32, SI        // Move to next 4 elements
    ADDQ $32, DI
    ADDQ $32, DX
    SUBQ $4, CX         // Decrement counter
    JGE loop

end:
    VZEROUPPER          // Clear AVX state
    RET

