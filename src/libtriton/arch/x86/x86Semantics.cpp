//! \file
/*
**  Copyright (C) - Triton
**
**  This program is under the terms of the Apache License 2.0.
*/

#include <triton/cpuSize.hpp>
#include <triton/exceptions.hpp>
#include <triton/x86Semantics.hpp>
#include <triton/x86Specifications.hpp>
#include <triton/astContext.hpp>



/*! \page SMT_Semantics_Supported_page SMT Semantics Supported
    \brief [**internal**] All information about the supported semantics.

- \ref SMT_aarch64_Semantics_Supported_page
- \ref SMT_arm32_Semantics_Supported_page
- \ref SMT_riscv_Semantics_Supported_page
- \ref SMT_x86_Semantics_Supported_page

*/


/*! \page SMT_x86_Semantics_Supported_page x86 and x86-64 SMT semantics supported
    \brief [**internal**] List of the supported semantics for the x86 and x86-64 architectures.


Mnemonic                     | Extensions | Description
-----------------------------|------------|------------
AAA                          |            | ASCII Adjust After Addition
AAD                          |            | ASCII Adjust AX Before Division
AAM                          |            | ASCII Adjust AX After Multiply
AAS                          |            | ASCII Adjust AL After Subtraction
ADC                          |            | Add with Carry
ADCX                         | adx        | Unsigned Integer Addition of Two Operands with Carry Flag
ADD                          |            | Add
ADOX                         | adx        | Unsigned Integer Addition of Two Operands with Overflow Flag
AND                          |            | Logical AND
ANDN                         | bmi1       | Logical AND NOT
ANDNPD                       | sse2       | Bitwise Logical AND NOT of Packed Double-Precision Floating-Point Values
ANDNPS                       | sse1       | Bitwise Logical AND NOT of Packed Single-Precision Floating-Point Values
ANDPD                        | sse2       | Bitwise Logical AND of Packed Double-Precision Floating-Point Values
ANDPS                        | sse1       | Bitwise Logical AND of Packed Single-Precision Floating-Point Values
BEXTR                        | bmi1/tbm   | Bit Field Extract
BLSI                         | bmi1       | Extract Lowest Set Isolated Bit
BLSMSK                       | bmi1       | Get Mask Up to Lowest Set Bit
BLSR                         | bmi1       | Reset Lowest Set Bit
BSF                          |            | Bit Scan Forward
BSR                          |            | Bit Scan Reverse
BSWAP                        |            | Byte Swap
BT                           |            | Bit Test
BTC                          |            | Bit Test and Complement
BTR                          |            | Bit Test and Reset
BTS                          |            | Bit Test and Set
BZHI                         | bmi2       | Zero High Bits Starting with Specified Bit Position
CALL                         |            | Call Procedure
CBW                          |            | Convert byte (al) to word (ax)
CDQ                          |            | Convert dword (eax) to qword (edx:eax)
CDQE                         |            | Convert dword (eax) to qword (rax)
CLC                          |            | Clear Carry Flag
CLD                          |            | Clear Direction Flag
CLFLUSH                      | sse2       | Flush Cache Line
CLI                          |            | Clear Interrupt Flag
CLTS                         |            | Clear Task-Switched Flag in CR0
CMC                          |            | Complement Carry Flag
CMOVA                        |            | Move if not below
CMOVAE                       |            | Move if not below or equal
CMOVB                        |            | Move if below
CMOVBE                       |            | Move if below or equal
CMOVE                        |            | Move if zero
CMOVG                        |            | Move if not less
CMOVGE                       |            | Move if not less or equal
CMOVL                        |            | Move if less
CMOVLE                       |            | Move if less or equal
CMOVNE                       |            | Move if not zero
CMOVNO                       |            | Move if not overflow
CMOVNP                       |            | Move if not parity
CMOVNS                       |            | Move if not sign
CMOVO                        |            | Move if overflow
CMOVP                        |            | Move if parity
CMOVS                        |            | Move if sign
CMP                          |            | Compare Two Operands
CMPSB                        |            | Compare byte at address
CMPSD                        |            | Compare doubleword at address
CMPSQ                        |            | Compare quadword at address
CMPSW                        |            | Compare word at address
CMPXCHG                      |            | Compare and Exchange
CMPXCHG16B                   |            | Compare and Exchange 16 Bytes
CMPXCHG8B                    |            | Compare and Exchange 8 Bytes
CPUID                        |            | CPU Identification
CQO                          |            | Convert qword (rax) to oword (rdx:rax)
CVTDQ2PD                     | sse2       | Convert Packed Doubleword Integers to Packed Double-Precision Floating-Point Values
CVTPI2PD                     | sse2       | Convert Packed Dword Integers (MMX) to Packed Double-Precision Floating-Point Values
CVTPS2PD                     | sse2       | Convert Packed Single-Precision Floating-Point Values to Packed Double-Precision Floating-Point Values
CVTSS2SD                     | sse2       | Convert Scalar Single-Precision Floating-Point Value to Scalar Double-Precision Floating-Point Value
CWD                          |            | Convert word (ax) to dword (dx:ax)
CWDE                         |            | Convert word (ax) to dword (eax)
DEC                          |            | Decrement by 1
DIV                          |            | Unsigned Divide
ENDBR32                      |            | No Operation
ENDBR64                      |            | No Operation
EXTRACTPS                    | sse4.1     | Extract Packed Single Precision Floating-Point Value
IDIV                         |            | Signed Divide
IMUL                         |            | Signed Multiply
INC                          |            | Increment by 1
INVD                         |            | Invalidate Internal Caches
INVLPG                       |            | Invalidate TLB Entry
JA                           |            | Jump if not below (Jump if above)
JAE                          |            | Jump if not below or equal (Jump if above or equal)
JB                           |            | Jump if below
JBE                          |            | Jump if below or equal
JCXZ                         |            | Jump if cx is zero
JE                           |            | Jump if zero (Jump if equal)
JECXZ                        |            | Jump if ecx is zero
JG                           |            | Jump if not less or equal (Jump if greater)
JGE                          |            | Jump if not less (Jump if not less)
JL                           |            | Jump if less
JLE                          |            | Jump if less or equal
JMP                          |            | Jump
JNE                          |            | Jump if not equal
JNO                          |            | Jump if not overflow
JNP                          |            | Jump if not parity
JNS                          |            | Jump if not sign
JO                           |            | Jump if overflow
JP                           |            | Jump if parity
JRCXZ                        |            | Jump if rcx is zero
JS                           |            | Jump if sign
LAHF                         |            | Load Status Flags into AH Register
LDDQU                        | sse3       | Load Unaligned Integer 128 Bits
LDMXCSR                      | sse1       | Load MXCSR Register
LEA                          |            | Load Effective Address
LEAVE                        |            | High Level Procedure Exit
LFENCE                       | sse2       | Load Fence
LODSB                        |            | Load byte at address
LODSD                        |            | Load doubleword at address
LODSQ                        |            | Load quadword at address
LODSW                        |            | Load word at address
LOOP                         |            | Loop According to ECX Counter
LOOPE                        |            | Loop According to ECX Counter while ZF is set
LOOPNE                       |            | Loop According to ECX Counter while ZF is clear
LZCNT                        |            | Count the Number of Leading Zero Bits
FXRSTOR                      | sse1       | Restore the x87 FPU, MMX, XMM, and MXCSR register state from m512byte
FXRSTOR64                    | sse1       | Restore the x87 FPU, MMX, XMM, and MXCSR register state from m512byte (REX.W = 1)
FXSAVE                       | sse1       | Save the x87 FPU, MMX, XMM, and MXCSR register state to m512byte
FXSAVE64                     | sse1       | Save the x87 FPU, MMX, XMM, and MXCSR register state to m512byte (REX.W = 1)
INT3                         |            | Generate breakpoint trap.
MFENCE                       | sse2       | Memory Fence
MOV                          |            | Move
MOVABS                       |            | Move
MOVAPD                       | sse2       | Move Aligned Packed Double-Precision Floating-Point Values
MOVAPS                       | sse1       | Move Aligned Packed Single-Precision Floating-Point Values
MOVBE                        | mmx/sse2   | Move Data After Swapping Bytes
MOVD                         | mmx/sse2   | Move Doubleword
MOVDDUP                      | sse3       | Move One Double-FP and Duplicate
MOVDQ2Q                      | sse2       | Move Quadword from XMM to MMX Technology Register
MOVDQA                       | sse2       | Move Aligned Double Quadword
MOVDQU                       | sse2       | Move Unaligned Double Quadword
MOVHLPS                      | sse1       | Move Packed Single-Precision Floating-Point Values High to Low
MOVHPD                       | sse2       | Move High Packed Double-Precision Floating-Point Values
MOVHPS                       | sse1       | Move High Packed Single-Precision Floating-Point Values
MOVLHPS                      | sse1       | Move Packed Single-Precision Floating-Point Values Low to High
MOVLPD                       | sse2       | Move Low Packed Double-Precision Floating-Point Values
MOVLPS                       | sse1       | Move Low Packed Single-Precision Floating-Point Values
MOVMSKPD                     | sse2       | Extract Packed Double-Precision Floating-Point Sign Mask
MOVMSKPS                     | sse1       | Extract Packed Single-Precision Floating-Point Sign Mask
MOVNTDQ                      | sse2       | Store Double Quadword Using Non-Temporal Hint
MOVNTI                       | sse2       | Store Doubleword Using Non-Temporal Hint
MOVNTPD                      | sse2       | Store Packed Double-Precision Floating-Point Values Using Non-Temporal Hint
MOVNTPS                      | sse1       | Store Packed Single-Precision Floating-Point Values Using Non-Temporal Hint
MOVNTQ                       | sse1       | Store of Quadword Using Non-Temporal Hint
MOVQ                         | mmx/sse2   | Move Quadword
MOVQ2DQ                      | sse2       | Move Quadword from MMX Technology to XMM Register
MOVSB                        |            | Move byte at address
MOVSD                        |            | Move doubleword at address
MOVSHDUP                     | sse3       | Move Packed Single-FP High and Duplicate
MOVSLDUP                     | sse3       | Move Packed Single-FP Low and Duplicate
MOVSQ                        |            | Move quadword at address
MOVSW                        |            | Move word at address
MOVSX                        |            | Move with Sign-Extension
MOVSXD                       |            | Move with Sign-Extension
MOVUPD                       | see2       | Move Unaligned Packed Double-Precision Floating- Point Values
MOVUPS                       | see1       | Move Unaligned Packed Single-Precision Floating- Point Values
MOVSS                        | sse1       | Move Scalar Single-Precision Floating- Point Values
MOVZX                        |            | Move with Zero-Extend
MUL                          |            | Unsigned Multiply
MULX                         | bmi2       | Unsigned Multiply Without Affecting Flags
NEG                          |            | Two's Complement Negation
NOP                          |            | No Operation
NOT                          |            | One's Complement Negation
OR                           |            | Logical Inclusive OR
ORPD                         | sse2       | Bitwise Logical OR of Double-Precision Floating-Point Values
ORPS                         | sse1       | Bitwise Logical OR of Single-Precision Floating-Point Values
PACKUSWB                     | mmx/sse2   | Pack with Unsigned Saturation
PACKSSDW                     | mmx/sse2   | Pack with Signed Saturation
PACKSSWB                     | mmx/sse2   | Pack with Signed Saturation
PADDB                        | mmx/sse2   | Add packed byte integers
PADDD                        | mmx/sse2   | Add packed doubleword integers
PADDQ                        | mmx/sse2   | Add packed quadword integers
PADDW                        | mmx/sse2   | Add packed word integers
PALIGNR                      | sse3       | Packed Align Right
PAND                         | mmx/sse2   | Logical AND
PANDN                        | mmx/sse2   | Logical AND NOT
PAUSE                        | sse2       | Spin Loop Hint
PAVGB                        | sse1       | Average Packed Unsigned Byte Integers
PAVGW                        | sse1       | Average Packed Unsigned Word Integers
PCMPEQB                      | mmx/sse2   | Compare Packed Data for Equal (bytes)
PCMPEQD                      | mmx/sse2   | Compare Packed Data for Equal (dwords)
PCMPEQW                      | mmx/sse2   | Compare Packed Data for Equal (words)
PCMPGTB                      | mmx/sse2   | Compare Packed Data for Greater Than (bytes)
PCMPGTD                      | mmx/sse2   | Compare Packed Data for Greater Than (dwords)
PCMPGTW                      | mmx/sse2   | Compare Packed Data for Greater Than (words)
PDEP                         | bmi2       | Parallel Bits Deposit
PEXT                         | bmi2       | Parallel Bits Extract
PEXTRB                       | sse4.1     | Extract Byte
PEXTRD                       | sse4.1     | Extract Dword
PEXTRQ                       | sse4.1     | Extract Qword
PEXTRW                       | sse4.1     | Extract Word
PINSRB                       | sse4.1     | Insert Byte
PINSRD                       | sse4.1     | Insert Dword
PINSRQ                       | sse4.1     | Insert Qword
PINSRW                       | sse2       | Insert Word
PMADDWD                      | mmx/sse2   | Multiply and Add Packed Integers
PMAXSB                       | sse4.1     | Maximum of Packed Signed Byte Integers
PMAXSD                       | sse4.1     | Maximum of Packed Signed Doubleword Integers
PMAXSW                       | sse1       | Maximum of Packed Signed Word Integers
PMAXUB                       | sse1       | Maximum of Packed Unsigned Byte Integers
PMAXUD                       | sse4.1     | Maximum of Packed Unsigned Doubleword Integers
PMAXUW                       | sse4.1     | Maximum of Packed Unsigned Word Integers
PMINSB                       | sse4.1     | Minimum of Packed Signed Byte Integers
PMINSD                       | sse4.1     | Minimum of Packed Signed Doubleword Integers
PMINSW                       | sse1       | Minimum of Packed Signed Word Integers
PMINUB                       | sse1       | Minimum of Packed Unsigned Byte Integers
PMINUD                       | sse4.1     | Minimum of Packed Unsigned Doubleword Integers
PMINUW                       | sse4.1     | Minimum of Packed Unsigned Word Integers
PMOVMSKB                     | sse1       | Move Byte Mask
PMOVSXBD                     | sse4.1     | Sign Extend 4 Packed Signed 8-bit Integers
PMOVSXBQ                     | sse4.1     | Sign Extend 2 Packed Signed 8-bit Integers
PMOVSXBW                     | sse4.1     | Sign Extend 8 Packed Signed 8-bit Integers
PMOVSXDQ                     | sse4.1     | Sign Extend 2 Packed Signed 32-bit Integers
PMOVSXWD                     | sse4.1     | Sign Extend 4 Packed Signed 16-bit Integers
PMOVSXWQ                     | sse4.1     | Sign Extend 2 Packed Signed 16-bit Integers
PMOVZXBD                     | sse4.1     | Zero Extend 4 Packed Signed 8-bit Integers
PMOVZXBQ                     | sse4.1     | Zero Extend 2 Packed Signed 8-bit Integers
PMOVZXBW                     | sse4.1     | Zero Extend 8 Packed Signed 8-bit Integers
PMOVZXDQ                     | sse4.1     | Zero Extend 2 Packed Signed 32-bit Integers
PMOVZXWD                     | sse4.1     | Zero Extend 4 Packed Signed 16-bit Integers
PMOVZXWQ                     | sse4.1     | Zero Extend 2 Packed Signed 16-bit Integers
PMULHW                       | sse4.1     | Multiply Packed Signed Integers and Store High Result
PMULLD                       | sse4.1     | Multiply Packed Integers and Store Low Result
PMULLW                       | sse4.1     | Multiply Packed Signed Integers and Store Low Result
PMULUDQ                      | sse2       | Multiply Unsigned Doubleword Integer
POP                          |            | Pop a Value from the Stack
POPCNT                       |            | Count Number of Bits Set to 1
POPAL/POPAD                  |            | Pop All General-Purpose Registers
POPF                         |            | Pop Stack into lower 16-bit of EFLAGS Register
POPFD                        |            | Pop Stack into EFLAGS Register
POPFQ                        |            | Pop Stack into RFLAGS Register
POR                          | mmx/sse2   | Bitwise Logical OR
PREFETCH                     | 3DNow      | Move data from m8 closer to the processor without expecting to write back
PREFETCHNTA                  | mmx/sse1   | Move data from m8 closer to the processor using NTA hint
PREFETCHT0                   | mmx/sse1   | Move data from m8 closer to the processor using T0 hint
PREFETCHT1                   | mmx/sse1   | Move data from m8 closer to the processor using T1 hint
PREFETCHT2                   | mmx/sse1   | Move data from m8 closer to the processor using T2 hint
PREFETCHW                    | 3DNow      | Move data from m8 closer to the processor in anticipation of a write
PSHUFB                       | sse3       | Shuffle bytes according to contents
PSHUFD                       | sse2       | Shuffle Packed Doublewords
PSHUFHW                      | sse2       | Shuffle Packed High Words
PSHUFLW                      | sse2       | Shuffle Packed Low Words
PSHUFW                       | sse1       | Shuffle Packed Words
PSLLD                        | mmx/ssed2  | Shift Doubleword Left Logical
PSLLDQ                       | sse2       | Shift Double Quadword Left Logical
PSLLQ                        | mmx/ssed2  | Shift Quadword Left Logical
PSLLW                        | mmx/ssed2  | Shift Word Left Logical
PSRAD                        | mmx/ssed2  | Shift Packed Doubleword Right Arithmetic
PSRAW                        | mmx/ssed2  | Shift Packed Word Right Arithmetic
PSRLD                        | sse2       | Shift Packed Doubleword Right Logical
PSRLDQ                       | sse2       | Shift Double Quadword Right Logical
PSRLQ                        | sse2       | Shift Quadword Right Logical
PSRLW                        | sse2       | Shift Word Right Logical
PSUBB                        | mmx/sse2   | Subtract packed byte integers
PSUBD                        | mmx/sse2   | Subtract packed doubleword integers
PSUBQ                        | mmx/sse2   | Subtract packed quadword integers
PSUBW                        | mmx/sse2   | Subtract packed word integers
PTEST                        | sse4.1     | Logical Compare
PUNPCKHBW                    | mmx,sse2   | Unpack High Data (Unpack and interleave high-order bytes)
PUNPCKHDQ                    | mmx,sse2   | Unpack High Data (Unpack and interleave high-order doublewords)
PUNPCKHQDQ                   | sse2       | Unpack High Data (Unpack and interleave high-order quadwords)
PUNPCKHWD                    | mmx,sse2   | Unpack High Data (Unpack and interleave high-order words)
PUNPCKLBW                    | mmx,sse2   | Unpack Low Data (Unpack and interleave low-order bytes)
PUNPCKLDQ                    | mmx,sse2   | Unpack Low Data (Unpack and interleave low-order doublewords)
PUNPCKLQDQ                   | sse2       | Unpack Low Data (Unpack and interleave low-order quadwords)
PUNPCKLWD                    | mmx,sse2   | Unpack Low Data (Unpack and interleave low-order words)
PUSH                         |            | Push a Value onto the Stack
PUSHAL/PUSHAD                |            | Push All General-Purpose Registers
PUSHFD                       |            | Push EFLAGS Register onto the Stack
PUSHFQ                       |            | Push RFLAGS Register onto the Stack
PXOR                         | mmx/sse2   | Logical Exclusive OR
RCL                          |            | Rotate Left with Carry
RCR                          |            | Rotate Right with Carry
RDTSC                        |            | Read Time-Stamp Counter
RET                          |            | Return from Procedure
ROL                          |            | Rotate Left
ROR                          |            | Rotate Right
RORX                         | bmi2       | Rotate Right Logical Without Affecting Flags
SAHF                         |            | Store AH into Flags
SAL                          |            | Shift Left
SAR                          |            | Shift Right Signed
SARX                         | bmi2       | Shift arithmetic right without affecting flags
SBB                          |            | Integer Subtraction with Borrow
SCASB                        |            | Scan byte at address
SCASD                        |            | Scan doubleword at address
SCASQ                        |            | Scan quadword at address
SCASW                        |            | Scan word at address
SETA                         |            | Set byte if above
SETAE                        |            | Set byte if above or equal
SETB                         |            | Set byte if below
SETBE                        |            | Set byte if below or equal
SETE                         |            | Set byte if zero
SETG                         |            | Set byte if greater
SETGE                        |            | Set byte if greater or equal
SETL                         |            | Set byte if less
SETLE                        |            | Set byte if less or equal
SETNE                        |            | Set byte if not zero
SETNO                        |            | Set byte if not overflow
SETNP                        |            | Set byte if not parity
SETNS                        |            | Set byte if not sign
SETO                         |            | Set byte if overflow
SETP                         |            | Set byte if parity
SETS                         |            | Set byte if sign
SFENCE                       | sse1       | Store Fence
SHL                          |            | Shift Left
SHLD                         |            | Double-precision Shift Left
SHLX                         | bmi2       | Shift Logical Left Without Affecting Flags
SHR                          |            | Shift Right Unsigned
SHRD                         |            | Double Precision Shift Right
SHRX                         | bmi2       | Shift Logical Right Without Affecting Flags
STC                          |            | Set Carry Flag
STD                          |            | Set Direction Flag
STI                          |            | Set Interrupt Flag
STMXCSR                      | sse1       | Store MXCSR Register State
STOSB                        |            | Store byte at address
STOSD                        |            | Store doubleword at address
STOSQ                        |            | Store quadword at address
STOSW                        |            | Store word at address
SUB                          |            | Subtract
SYSCALL                      |            | Fast System Call
SYSENTER                     |            | Fast System Call
TEST                         |            | Logical Compare
TZCNT                        | bmi1       | Count the Number of Trailing Zero Bits
UNPCKHPD                     | sse2       | Unpack and Interleave High Packed Double- Precision Floating-Point Values
UNPCKHPS                     | sse1       | Unpack and Interleave High Packed Single-Precision Floating-Point Values
UNPCKLPD                     | sse2       | Unpack and Interleave Low Packed Double-Precision Floating-Point Values
UNPCKLPS                     | sse1       | Unpack and Interleave Low Packed Single-Precision Floating-Point Values
VCVTDQ2PD                    | avx        | VEX Convert Packed Doubleword Integers to Packed Double-Precision Floating-Point Values
VCVTPS2PD                    | avx        | VEX Convert Packed Single-Precision Floating-Point Values to Packed Double-Precision Floating-Point Values
VCVTSS2SD                    | avx        | VEX Convert Scalar Single-Precision Floating-Point Value to Scalar Double-Precision Floating-Point Value
VERR                         |            | Set ZF=1 if segment specified with r/m16 can be read
VERW                         |            | Set ZF=1 if segment specified with r/m16 can be written
VEXTRACTI128                 | avx2       | VEX Extract Packed Integer Values
VINSERTF128                  | avx        | VEX Insert Packed Floating-Point Values
VINSERTI128                  | avx2       | VEX Insert Packed Integer Values
VMOVD                        | avx        | VEX Move Doubleword
VMOVDQA                      | avx        | VEX Move aligned packed integer values
VMOVDQU                      | avx        | VEX Move unaligned packed integer values
VMOVNTDQ                     | avx        | VEX Store Double Quadword Using Non-Temporal Hint
VMOVQ                        | avx        | VEX Move Quadword
VMOVSD                       | avx        | VEX Move or Merge Scalar Double-Precision Floating-Point Value
VMOVAPS                      | avx        | VEX Move Aligned Packed Single-Precision Floating-Point Values
VMOVUPS                      | avx        | VEX Move Unaligned Packed Single-Precision Floating-Point Values
VPACKUSWB                    | avx/avx2   | VEX Pack with Unsigned Saturation
VPACKSSDW                    | avx/avx2   | VEX Pack with Signed Saturation
VPACKSSWB                    | avx/avx2   | VEX Pack with Signed Saturation
VPADDB                       | avx/avx2   | VEX Add Packed Byte Integers
VPADDD                       | avx/avx2   | VEX Add Packed Doubleword Integers
VPADDW                       | avx/avx2   | VEX Add Packed Word Integers
VPAND                        | avx/avx2   | VEX Logical AND
VPANDN                       | avx/avx2   | VEX Logical AND NOT
VPERM2I128                   | avx2       | VEX Permute Integer Values
VPERMQ                       | avx2       | VEX Qwords Element Permutation
VPEXTRB                      | avx/avx2   | VEX Extract Byte
VPEXTRD                      | avx/avx2   | VEX Extract Dword
VPEXTRQ                      | avx/avx2   | VEX Extract Qword
VPEXTRW                      | avx/avx2   | VEX Extract Word
VPBROADCASTB                 | avx2       | VEX Load Byte Integer and broadcast
VPCMPEQB                     | avx/avx2   | VEX Compare packed Bytes for equality
VPCMPEQD                     | avx/avx2   | VEX Compare packed Doublewords for equality
VPCMPEQQ                     | avx/avx2   | VEX Compare packed Quadwords for equality
VPCMPEQW                     | avx/avx2   | VEX Compare packed Words for equality
VPCMPGTB                     | avx/avx2   | VEX Compare Packed Bytes for Greater Than
VPCMPGTD                     | avx/avx2   | VEX Compare Packed Doublewords for Greater Than
VPCMPGTW                     | avx/avx2   | VEX Compare Packed Words for Greater Than
VPMADDWD                     | avx/avx    | VEX Multiply and Add Packed Integers
VPMOVMSKB                    | avx/avx2   | VEX Move Byte Mask
VPMINUB                      | avx/avx2   | VEX Minimum of Packed Unsigned Byte Integers
VPMULHW                      | avx/avx2   | VEX Multiply Packed Signed Integers and Store High Result
VPMULLW                      | avx/avx2   | VEX Multiply Packed Signed Integers and Store Low Result
VPOR                         | avx/avx2   | VEX Logical OR
VPSHUFD                      | avx/avx2   | VEX Shuffle Packed Doublewords
VPSIGNW                      | avx/avx2   | VEX Packed SIGN
VPSLLDQ                      | avx/avx2   | VEX Shift Packed Double Quadword Left Logical
VPSLLW                       | avx/avx2   | VEX Shift Packed Word Left Logical
VPSRAD                       | avx/avx2   | VEX Shift Packed Doubleword Right Arithmetic
VPSRAW                       | avx/avx2   | VEX Shift Packed Word Right Arithmetic
VPSRLDQ                      | avx/avx2   | VEX Shift Packed Double Quadword Right Logical
VPSRLW                       | avx/avx2   | VEX Shift Packed Word Right Logical
VPSUBB                       | avx/avx2   | VEX Subtract packed Byte integers
VPSUBD                       | avx/avx2   | VEX Subtract packed Doubleword integers
VPSUBQ                       | avx/avx2   | VEX Subtract packed Quadword integers
VPSUBW                       | avx/avx2   | VEX Subtract packed Word integers
VPTEST                       | avx        | VEX Logical Compare
VPUNPCKHBW                   | avx/avx2   | VEX Unpack High Data (Unpack and interleave high-order bytes)
VPUNPCKHDQ                   | avx/avx2   | VEX Unpack High Data (Unpack and interleave high-order doublewords)
VPUNPCKHQDQ                  | avx/avx2   | VEX Unpack High Data (Unpack and interleave high-order quadwords)
VPUNPCKHWD                   | avx/avx2   | VEX Unpack High Data (Unpack and interleave high-order words)
VPUNPCKLBW                   | avx/avx2   | VEX Unpack Low Data (Unpack and interleave low-order bytes)
VPUNPCKLDQ                   | avx/avx2   | VEX Unpack Low Data (Unpack and interleave low-order doublewords)
VPUNPCKLQDQ                  | avx/avx2   | VEX Unpack Low Data (Unpack and interleave low-order quadwords)
VPUNPCKLWD                   | avx/avx2   | VEX Unpack Low Data (Unpack and interleave low-order words)
VPXOR                        | avx/avx2   | VEX Logical XOR
VXORPS                       | avx        | VEX Bitwise Logical XOR for Single-Precision Floating-Point Values
VZEROALL                     | avx        | VEX Zero All YMM Registers
VZEROUPPER                   | avx        | VEX Zero Upper Bits of YMM Registers
WAIT                         |            | Wait
WBINVD                       |            | Write Back and Invalidate Cache
XADD                         |            | Exchange and Add
XCHG                         |            | Exchange Register/Memory with Register
XOR                          |            | Logical Exclusive OR
XORPD                        | sse2       | Bitwise Logical XOR for Double-Precision Floating-Point Values
XORPS                        | sse1       | Bitwise Logical XOR for Single-Precision Floating-Point Values

*/



namespace triton {
  namespace arch {
    namespace x86 {

      x86Semantics::x86Semantics(triton::arch::Architecture* architecture,
                                 triton::engines::symbolic::SymbolicEngine* symbolicEngine,
                                 triton::engines::taint::TaintEngine* taintEngine,
                                 const triton::modes::SharedModes& modes,
                                 const triton::ast::SharedAstContext& astCtxt) : modes(modes), astCtxt(astCtxt) {

        this->architecture    = architecture;
        this->exception       = triton::arch::NO_FAULT;
        this->symbolicEngine  = symbolicEngine;
        this->taintEngine     = taintEngine;

        if (architecture == nullptr)
          throw triton::exceptions::Semantics("x86Semantics::x86Semantics(): The architecture API must be defined.");

        if (this->symbolicEngine == nullptr)
          throw triton::exceptions::Semantics("x86Semantics::x86Semantics(): The symbolic engine API must be defined.");

        if (this->taintEngine == nullptr)
          throw triton::exceptions::Semantics("x86Semantics::x86Semantics(): The taint engines API must be defined.");
      }


      triton::arch::exception_e x86Semantics::buildSemantics(triton::arch::Instruction& inst) {
        this->exception = triton::arch::NO_FAULT;
        switch (inst.getType()) {
          case ID_INS_AAA:            this->aaa_s(inst);          break;
          case ID_INS_AAD:            this->aad_s(inst);          break;
          case ID_INS_AAM:            this->aam_s(inst);          break;
          case ID_INS_AAS:            this->aas_s(inst);          break;
          case ID_INS_ADC:            this->adc_s(inst);          break;
          case ID_INS_ADCX:           this->adcx_s(inst);         break;
          case ID_INS_ADD:            this->add_s(inst);          break;
          case ID_INS_ADOX:           this->adox_s(inst);         break;
          case ID_INS_AND:            this->and_s(inst);          break;
          case ID_INS_ANDN:           this->andn_s(inst);         break;
          case ID_INS_ANDNPD:         this->andnpd_s(inst);       break;
          case ID_INS_ANDNPS:         this->andnps_s(inst);       break;
          case ID_INS_ANDPD:          this->andpd_s(inst);        break;
          case ID_INS_ANDPS:          this->andps_s(inst);        break;
          case ID_INS_BEXTR:          this->bextr_s(inst);        break;
          case ID_INS_BLSI:           this->blsi_s(inst);         break;
          case ID_INS_BLSMSK:         this->blsmsk_s(inst);       break;
          case ID_INS_BLSR:           this->blsr_s(inst);         break;
          case ID_INS_BSF:            this->bsf_s(inst);          break;
          case ID_INS_BSR:            this->bsr_s(inst);          break;
          case ID_INS_BSWAP:          this->bswap_s(inst);        break;
          case ID_INS_BT:             this->bt_s(inst);           break;
          case ID_INS_BTC:            this->btc_s(inst);          break;
          case ID_INS_BTR:            this->btr_s(inst);          break;
          case ID_INS_BTS:            this->bts_s(inst);          break;
          case ID_INS_BZHI:           this->bzhi_s(inst);         break;
          case ID_INS_CALL:           this->call_s(inst);         break;
          case ID_INS_CBW:            this->cbw_s(inst);          break;
          case ID_INS_CDQ:            this->cdq_s(inst);          break;
          case ID_INS_CDQE:           this->cdqe_s(inst);         break;
          case ID_INS_CLC:            this->clc_s(inst);          break;
          case ID_INS_CLD:            this->cld_s(inst);          break;
          case ID_INS_CLFLUSH:        this->clflush_s(inst);      break;
          case ID_INS_CLTS:           this->clts_s(inst);         break;
          case ID_INS_CLI:            this->cli_s(inst);          break;
          case ID_INS_CMC:            this->cmc_s(inst);          break;
          case ID_INS_CMOVA:          this->cmova_s(inst);        break;
          case ID_INS_CMOVAE:         this->cmovae_s(inst);       break;
          case ID_INS_CMOVB:          this->cmovb_s(inst);        break;
          case ID_INS_CMOVBE:         this->cmovbe_s(inst);       break;
          case ID_INS_CMOVE:          this->cmove_s(inst);        break;
          case ID_INS_CMOVG:          this->cmovg_s(inst);        break;
          case ID_INS_CMOVGE:         this->cmovge_s(inst);       break;
          case ID_INS_CMOVL:          this->cmovl_s(inst);        break;
          case ID_INS_CMOVLE:         this->cmovle_s(inst);       break;
          case ID_INS_CMOVNE:         this->cmovne_s(inst);       break;
          case ID_INS_CMOVNO:         this->cmovno_s(inst);       break;
          case ID_INS_CMOVNP:         this->cmovnp_s(inst);       break;
          case ID_INS_CMOVNS:         this->cmovns_s(inst);       break;
          case ID_INS_CMOVO:          this->cmovo_s(inst);        break;
          case ID_INS_CMOVP:          this->cmovp_s(inst);        break;
          case ID_INS_CMOVS:          this->cmovs_s(inst);        break;
          case ID_INS_CMP:            this->cmp_s(inst);          break;
          case ID_INS_CMPSB:          this->cmpsb_s(inst);        break;
          case ID_INS_CMPSD:          this->cmpsd_s(inst);        break;
          case ID_INS_CMPSQ:          this->cmpsq_s(inst);        break;
          case ID_INS_CMPSW:          this->cmpsw_s(inst);        break;
          case ID_INS_CMPXCHG:        this->cmpxchg_s(inst);      break;
          case ID_INS_CMPXCHG16B:     this->cmpxchg16b_s(inst);   break;
          case ID_INS_CMPXCHG8B:      this->cmpxchg8b_s(inst);    break;
          case ID_INS_CPUID:          this->cpuid_s(inst);        break;
          case ID_INS_CQO:            this->cqo_s(inst);          break;
          case ID_INS_CVTDQ2PD:       this->sseConvert_s(inst);   break;
          case ID_INS_CVTPI2PD:       this->sseConvert_s(inst);   break;
          case ID_INS_CVTPS2PD:       this->sseConvert_s(inst);   break;
          case ID_INS_CVTSS2SD:       this->sseConvert_s(inst);   break;
          case ID_INS_CWD:            this->cwd_s(inst);          break;
          case ID_INS_CWDE:           this->cwde_s(inst);         break;
          case ID_INS_DEC:            this->dec_s(inst);          break;
          case ID_INS_DIV:            this->div_s(inst);          break;
          case ID_INS_ENDBR32:        this->endbr32_s(inst);      break;
          case ID_INS_ENDBR64:        this->endbr64_s(inst);      break;
          case ID_INS_EXTRACTPS:      this->extractps_s(inst);    break;
          case ID_INS_FXRSTOR64:      this->fxrstor64_s(inst);    break;
          case ID_INS_FXRSTOR:        this->fxrstor_s(inst);      break;
          case ID_INS_FXSAVE64:       this->fxsave64_s(inst);     break;
          case ID_INS_FXSAVE:         this->fxsave_s(inst);       break;
          case ID_INS_IDIV:           this->idiv_s(inst);         break;
          case ID_INS_IMUL:           this->imul_s(inst);         break;
          case ID_INS_INC:            this->inc_s(inst);          break;
          case ID_INS_INVD:           this->invd_s(inst);         break;
          case ID_INS_INVLPG:         this->invlpg_s(inst);       break;
          case ID_INS_JA:             this->ja_s(inst);           break;
          case ID_INS_JAE:            this->jae_s(inst);          break;
          case ID_INS_JB:             this->jb_s(inst);           break;
          case ID_INS_JBE:            this->jbe_s(inst);          break;
          case ID_INS_JCXZ:           this->jcxz_s(inst);         break;
          case ID_INS_JE:             this->je_s(inst);           break;
          case ID_INS_JECXZ:          this->jecxz_s(inst);        break;
          case ID_INS_JG:             this->jg_s(inst);           break;
          case ID_INS_JGE:            this->jge_s(inst);          break;
          case ID_INS_JL:             this->jl_s(inst);           break;
          case ID_INS_JLE:            this->jle_s(inst);          break;
          case ID_INS_JMP:            this->jmp_s(inst);          break;
          case ID_INS_JNE:            this->jne_s(inst);          break;
          case ID_INS_JNO:            this->jno_s(inst);          break;
          case ID_INS_JNP:            this->jnp_s(inst);          break;
          case ID_INS_JNS:            this->jns_s(inst);          break;
          case ID_INS_JO:             this->jo_s(inst);           break;
          case ID_INS_JP:             this->jp_s(inst);           break;
          case ID_INS_JRCXZ:          this->jrcxz_s(inst);        break;
          case ID_INS_JS:             this->js_s(inst);           break;
          case ID_INS_LAHF:           this->lahf_s(inst);         break;
          case ID_INS_LDDQU:          this->lddqu_s(inst);        break;
          case ID_INS_LDMXCSR:        this->ldmxcsr_s(inst);      break;
          case ID_INS_LEA:            this->lea_s(inst);          break;
          case ID_INS_LEAVE:          this->leave_s(inst);        break;
          case ID_INS_LFENCE:         this->lfence_s(inst);       break;
          case ID_INS_LODSB:          this->lodsb_s(inst);        break;
          case ID_INS_LODSD:          this->lodsd_s(inst);        break;
          case ID_INS_LODSQ:          this->lodsq_s(inst);        break;
          case ID_INS_LODSW:          this->lodsw_s(inst);        break;
          case ID_INS_LOOP:           this->loop_s(inst);         break;
          case ID_INS_LOOPE:          this->loope_s(inst);        break;
          case ID_INS_LOOPNE:         this->loopne_s(inst);       break;
          case ID_INS_LZCNT:          this->lzcnt_s(inst);        break;
          case ID_INS_INT3:           this->int3_s(inst);         break;
          case ID_INS_MFENCE:         this->mfence_s(inst);       break;
          case ID_INS_MOV:            this->mov_s(inst);          break;
          case ID_INS_MOVABS:         this->movabs_s(inst);       break;
          case ID_INS_MOVAPD:         this->movapd_s(inst);       break;
          case ID_INS_MOVAPS:         this->movaps_s(inst);       break;
          case ID_INS_MOVBE:          this->movbe_s(inst);        break;
          case ID_INS_MOVD:           this->movd_s(inst);         break;
          case ID_INS_MOVDDUP:        this->movddup_s(inst);      break;
          case ID_INS_MOVDQ2Q:        this->movdq2q_s(inst);      break;
          case ID_INS_MOVDQA:         this->movdqa_s(inst);       break;
          case ID_INS_MOVDQU:         this->movdqu_s(inst);       break;
          case ID_INS_MOVHLPS:        this->movhlps_s(inst);      break;
          case ID_INS_MOVHPD:         this->movhpd_s(inst);       break;
          case ID_INS_MOVHPS:         this->movhps_s(inst);       break;
          case ID_INS_MOVLHPS:        this->movlhps_s(inst);      break;
          case ID_INS_MOVLPD:         this->movlpd_s(inst);       break;
          case ID_INS_MOVLPS:         this->movlps_s(inst);       break;
          case ID_INS_MOVMSKPD:       this->movmskpd_s(inst);     break;
          case ID_INS_MOVMSKPS:       this->movmskps_s(inst);     break;
          case ID_INS_MOVNTDQ:        this->movntdq_s(inst);      break;
          case ID_INS_MOVNTI:         this->movnti_s(inst);       break;
          case ID_INS_MOVNTPD:        this->movntpd_s(inst);      break;
          case ID_INS_MOVNTPS:        this->movntps_s(inst);      break;
          case ID_INS_MOVNTQ:         this->movntq_s(inst);       break;
          case ID_INS_MOVQ2DQ:        this->movq2dq_s(inst);      break;
          case ID_INS_MOVQ:           this->movq_s(inst);         break;
          case ID_INS_MOVSB:          this->movsb_s(inst);        break;
          case ID_INS_MOVSD:          this->movsd_s(inst);        break;
          case ID_INS_MOVSHDUP:       this->movshdup_s(inst);     break;
          case ID_INS_MOVSLDUP:       this->movsldup_s(inst);     break;
          case ID_INS_MOVUPD:         this->movupd_s(inst);       break;
          case ID_INS_MOVUPS:         this->movups_s(inst);       break;
          case ID_INS_MOVSS:          this->movss_s(inst);        break;
          case ID_INS_MOVSQ:          this->movsq_s(inst);        break;
          case ID_INS_MOVSW:          this->movsw_s(inst);        break;
          case ID_INS_MOVSX:          this->movsx_s(inst);        break;
          case ID_INS_MOVSXD:         this->movsxd_s(inst);       break;
          case ID_INS_MOVZX:          this->movzx_s(inst);        break;
          case ID_INS_MUL:            this->mul_s(inst);          break;
          case ID_INS_MULX:           this->mulx_s(inst);         break;
          case ID_INS_NEG:            this->neg_s(inst);          break;
          case ID_INS_NOP:            this->nop_s(inst);          break;
          case ID_INS_NOT:            this->not_s(inst);          break;
          case ID_INS_OR:             this->or_s(inst);           break;
          case ID_INS_ORPD:           this->orpd_s(inst);         break;
          case ID_INS_ORPS:           this->orps_s(inst);         break;
          case ID_INS_PACKUSWB:       this->packuswb_s(inst);     break;
          case ID_INS_PACKSSDW:       this->packssdw_s(inst);     break;
          case ID_INS_PACKSSWB:       this->packsswb_s(inst);     break;
          case ID_INS_PADDB:          this->paddb_s(inst);        break;
          case ID_INS_PADDD:          this->paddd_s(inst);        break;
          case ID_INS_PADDQ:          this->paddq_s(inst);        break;
          case ID_INS_PADDW:          this->paddw_s(inst);        break;
          case ID_INS_PALIGNR:        this->palignr_s(inst);      break;
          case ID_INS_PAND:           this->pand_s(inst);         break;
          case ID_INS_PANDN:          this->pandn_s(inst);        break;
          case ID_INS_PAUSE:          this->pause_s(inst);        break;
          case ID_INS_PAVGB:          this->pavgb_s(inst);        break;
          case ID_INS_PAVGW:          this->pavgw_s(inst);        break;
          case ID_INS_PCMPEQB:        this->pcmpeqb_s(inst);      break;
          case ID_INS_PCMPEQD:        this->pcmpeqd_s(inst);      break;
          case ID_INS_PCMPEQW:        this->pcmpeqw_s(inst);      break;
          case ID_INS_PCMPGTB:        this->pcmpgtb_s(inst);      break;
          case ID_INS_PCMPGTD:        this->pcmpgtd_s(inst);      break;
          case ID_INS_PCMPGTW:        this->pcmpgtw_s(inst);      break;
          case ID_INS_PDEP:           this->pdep_s(inst);         break;
          case ID_INS_PEXT:           this->pext_s(inst);         break;
          case ID_INS_PEXTRB:         this->pextrb_s(inst);       break;
          case ID_INS_PEXTRD:         this->pextrd_s(inst);       break;
          case ID_INS_PEXTRQ:         this->pextrq_s(inst);       break;
          case ID_INS_PEXTRW:         this->pextrw_s(inst);       break;
          case ID_INS_PINSRB:         this->pinsrb_s(inst);       break;
          case ID_INS_PINSRD:         this->pinsrd_s(inst);       break;
          case ID_INS_PINSRQ:         this->pinsrq_s(inst);       break;
          case ID_INS_PINSRW:         this->pinsrw_s(inst);       break;
          case ID_INS_PMADDWD:        this->pmaddwd_s(inst);      break;
          case ID_INS_PMAXSB:         this->pmaxsb_s(inst);       break;
          case ID_INS_PMAXSD:         this->pmaxsd_s(inst);       break;
          case ID_INS_PMAXSW:         this->pmaxsw_s(inst);       break;
          case ID_INS_PMAXUB:         this->pmaxub_s(inst);       break;
          case ID_INS_PMAXUD:         this->pmaxud_s(inst);       break;
          case ID_INS_PMAXUW:         this->pmaxuw_s(inst);       break;
          case ID_INS_PMINSB:         this->pminsb_s(inst);       break;
          case ID_INS_PMINSD:         this->pminsd_s(inst);       break;
          case ID_INS_PMINSW:         this->pminsw_s(inst);       break;
          case ID_INS_PMINUB:         this->pminub_s(inst);       break;
          case ID_INS_PMINUD:         this->pminud_s(inst);       break;
          case ID_INS_PMINUW:         this->pminuw_s(inst);       break;
          case ID_INS_PMOVMSKB:       this->pmovmskb_s(inst);     break;
          case ID_INS_PMOVSXBD:       this->pmovsxbd_s(inst);     break;
          case ID_INS_PMOVSXBQ:       this->pmovsxbq_s(inst);     break;
          case ID_INS_PMOVSXBW:       this->pmovsxbw_s(inst);     break;
          case ID_INS_PMOVSXDQ:       this->pmovsxdq_s(inst);     break;
          case ID_INS_PMOVSXWD:       this->pmovsxwd_s(inst);     break;
          case ID_INS_PMOVSXWQ:       this->pmovsxwq_s(inst);     break;
          case ID_INS_PMOVZXBD:       this->pmovzxbd_s(inst);     break;
          case ID_INS_PMOVZXBQ:       this->pmovzxbq_s(inst);     break;
          case ID_INS_PMOVZXBW:       this->pmovzxbw_s(inst);     break;
          case ID_INS_PMOVZXDQ:       this->pmovzxdq_s(inst);     break;
          case ID_INS_PMOVZXWD:       this->pmovzxwd_s(inst);     break;
          case ID_INS_PMOVZXWQ:       this->pmovzxwq_s(inst);     break;
          case ID_INS_PMULHW:         this->pmulhw_s(inst);       break;
          case ID_INS_PMULLD:         this->pmulld_s(inst);       break;
          case ID_INS_PMULLW:         this->pmullw_s(inst);       break;
          case ID_INS_PMULUDQ:        this->pmuludq_s(inst);      break;
          case ID_INS_POPCNT:         this->popcnt_s(inst);       break;
          case ID_INS_POP:            this->pop_s(inst);          break;
          case ID_INS_POPAL:          this->popal_s(inst);        break;
          case ID_INS_POPF:           this->popf_s(inst);         break;
          case ID_INS_POPFD:          this->popfd_s(inst);        break;
          case ID_INS_POPFQ:          this->popfq_s(inst);        break;
          case ID_INS_POR:            this->por_s(inst);          break;
          case ID_INS_PREFETCH:       this->prefetchx_s(inst);    break;
          case ID_INS_PREFETCHNTA:    this->prefetchx_s(inst);    break;
          case ID_INS_PREFETCHT0:     this->prefetchx_s(inst);    break;
          case ID_INS_PREFETCHT1:     this->prefetchx_s(inst);    break;
          case ID_INS_PREFETCHT2:     this->prefetchx_s(inst);    break;
          case ID_INS_PREFETCHW:      this->prefetchx_s(inst);    break;
          case ID_INS_PSHUFB:         this->pshufb_s(inst);       break;
          case ID_INS_PSHUFD:         this->pshufd_s(inst);       break;
          case ID_INS_PSHUFHW:        this->pshufhw_s(inst);      break;
          case ID_INS_PSHUFLW:        this->pshuflw_s(inst);      break;
          case ID_INS_PSHUFW:         this->pshufw_s(inst);       break;
          case ID_INS_PSLLD:          this->pslld_s(inst);        break;
          case ID_INS_PSLLDQ:         this->pslldq_s(inst);       break;
          case ID_INS_PSLLQ:          this->psllq_s(inst);        break;
          case ID_INS_PSLLW:          this->psllw_s(inst);        break;
          case ID_INS_PSRAD:          this->psrad_s(inst);        break;
          case ID_INS_PSRAW:          this->psraw_s(inst);        break;
          case ID_INS_PSRLD:          this->psrld_s(inst);        break;
          case ID_INS_PSRLDQ:         this->psrldq_s(inst);       break;
          case ID_INS_PSRLQ:          this->psrlq_s(inst);        break;
          case ID_INS_PSRLW:          this->psrlw_s(inst);        break;
          case ID_INS_PSUBB:          this->psubb_s(inst);        break;
          case ID_INS_PSUBD:          this->psubd_s(inst);        break;
          case ID_INS_PSUBQ:          this->psubq_s(inst);        break;
          case ID_INS_PSUBW:          this->psubw_s(inst);        break;
          case ID_INS_PTEST:          this->ptest_s(inst);        break;
          case ID_INS_PUNPCKHBW:      this->punpckhbw_s(inst);    break;
          case ID_INS_PUNPCKHDQ:      this->punpckhdq_s(inst);    break;
          case ID_INS_PUNPCKHQDQ:     this->punpckhqdq_s(inst);   break;
          case ID_INS_PUNPCKHWD:      this->punpckhwd_s(inst);    break;
          case ID_INS_PUNPCKLBW:      this->punpcklbw_s(inst);    break;
          case ID_INS_PUNPCKLDQ:      this->punpckldq_s(inst);    break;
          case ID_INS_PUNPCKLQDQ:     this->punpcklqdq_s(inst);   break;
          case ID_INS_PUNPCKLWD:      this->punpcklwd_s(inst);    break;
          case ID_INS_PUSH:           this->push_s(inst);         break;
          case ID_INS_PUSHAL:         this->pushal_s(inst);       break;
          case ID_INS_PUSHFD:         this->pushfd_s(inst);       break;
          case ID_INS_PUSHFQ:         this->pushfq_s(inst);       break;
          case ID_INS_PXOR:           this->pxor_s(inst);         break;
          case ID_INS_RCL:            this->rcl_s(inst);          break;
          case ID_INS_RCR:            this->rcr_s(inst);          break;
          case ID_INS_RDTSC:          this->rdtsc_s(inst);        break;
          case ID_INS_RET:            this->ret_s(inst);          break;
          case ID_INS_ROL:            this->rol_s(inst);          break;
          case ID_INS_ROR:            this->ror_s(inst);          break;
          case ID_INS_RORX:           this->rorx_s(inst);         break;
          case ID_INS_SAHF:           this->sahf_s(inst);         break;
          case ID_INS_SAL:            this->shl_s(inst);          break;
          case ID_INS_SAR:            this->sar_s(inst);          break;
          case ID_INS_SARX:           this->sarx_s(inst);         break;
          case ID_INS_SBB:            this->sbb_s(inst);          break;
          case ID_INS_SCASB:          this->scasb_s(inst);        break;
          case ID_INS_SCASD:          this->scasd_s(inst);        break;
          case ID_INS_SCASQ:          this->scasq_s(inst);        break;
          case ID_INS_SCASW:          this->scasw_s(inst);        break;
          case ID_INS_SETA:           this->seta_s(inst);         break;
          case ID_INS_SETAE:          this->setae_s(inst);        break;
          case ID_INS_SETB:           this->setb_s(inst);         break;
          case ID_INS_SETBE:          this->setbe_s(inst);        break;
          case ID_INS_SETE:           this->sete_s(inst);         break;
          case ID_INS_SETG:           this->setg_s(inst);         break;
          case ID_INS_SETGE:          this->setge_s(inst);        break;
          case ID_INS_SETL:           this->setl_s(inst);         break;
          case ID_INS_SETLE:          this->setle_s(inst);        break;
          case ID_INS_SETNE:          this->setne_s(inst);        break;
          case ID_INS_SETNO:          this->setno_s(inst);        break;
          case ID_INS_SETNP:          this->setnp_s(inst);        break;
          case ID_INS_SETNS:          this->setns_s(inst);        break;
          case ID_INS_SETO:           this->seto_s(inst);         break;
          case ID_INS_SETP:           this->setp_s(inst);         break;
          case ID_INS_SETS:           this->sets_s(inst);         break;
          case ID_INS_SFENCE:         this->sfence_s(inst);       break;
          case ID_INS_SHL:            this->shl_s(inst);          break;
          case ID_INS_SHLD:           this->shld_s(inst);         break;
          case ID_INS_SHLX:           this->shlx_s(inst);         break;
          case ID_INS_SHR:            this->shr_s(inst);          break;
          case ID_INS_SHRD:           this->shrd_s(inst);         break;
          case ID_INS_SHRX:           this->shrx_s(inst);         break;
          case ID_INS_STC:            this->stc_s(inst);          break;
          case ID_INS_STD:            this->std_s(inst);          break;
          case ID_INS_STI:            this->sti_s(inst);          break;
          case ID_INS_STMXCSR:        this->stmxcsr_s(inst);      break;
          case ID_INS_STOSB:          this->stosb_s(inst);        break;
          case ID_INS_STOSD:          this->stosd_s(inst);        break;
          case ID_INS_STOSQ:          this->stosq_s(inst);        break;
          case ID_INS_STOSW:          this->stosw_s(inst);        break;
          case ID_INS_SUB:            this->sub_s(inst);          break;
          case ID_INS_SYSCALL:        this->syscall_s(inst);      break;
          case ID_INS_SYSENTER:       this->sysenter_s(inst);     break;
          case ID_INS_TEST:           this->test_s(inst);         break;
          case ID_INS_TZCNT:          this->tzcnt_s(inst);        break;
          case ID_INS_UNPCKHPD:       this->unpckhpd_s(inst);     break;
          case ID_INS_UNPCKHPS:       this->unpckhps_s(inst);     break;
          case ID_INS_UNPCKLPD:       this->unpcklpd_s(inst);     break;
          case ID_INS_UNPCKLPS:       this->unpcklps_s(inst);     break;
          case ID_INS_VCVTDQ2PD:      this->sseConvert_s(inst);   break;
          case ID_INS_VCVTPS2PD:      this->sseConvert_s(inst);   break;
          case ID_INS_VCVTSS2SD:      this->sseConvert_s(inst);   break;
          case ID_INS_VERR:           this->verr_s(inst);         break;
          case ID_INS_VERW:           this->verw_s(inst);         break;
          case ID_INS_VEXTRACTI128:   this->vextracti128_s(inst); break;
          case ID_INS_VINSERTF128:    this->vinsertf128_s(inst);  break;
          case ID_INS_VINSERTI128:    this->vinsertf128_s(inst);  break;
          case ID_INS_VMOVD:          this->vmovd_s(inst);        break;
          case ID_INS_VMOVDQA:        this->vmovdqa_s(inst);      break;
          case ID_INS_VMOVDQU:        this->vmovdqu_s(inst);      break;
          case ID_INS_VMOVNTDQ:       this->vmovntdq_s(inst);     break;
          case ID_INS_VMOVQ:          this->vmovq_s(inst);        break;
          case ID_INS_VMOVSD:         this->vmovsd_s(inst);       break;
          case ID_INS_VMOVAPS:        this->vmovaps_s(inst);      break;
          case ID_INS_VMOVUPS:        this->vmovups_s(inst);      break;
          case ID_INS_VPACKUSWB:      this->vpackuswb_s(inst);    break;
          case ID_INS_VPACKSSDW:      this->vpackssdw_s(inst);    break;
          case ID_INS_VPACKSSWB:      this->vpacksswb_s(inst);    break;
          case ID_INS_VPADDB:         this->vpaddb_s(inst);       break;
          case ID_INS_VPADDD:         this->vpaddd_s(inst);       break;
          case ID_INS_VPADDW:         this->vpaddw_s(inst);       break;
          case ID_INS_VPAND:          this->vpand_s(inst);        break;
          case ID_INS_VPANDN:         this->vpandn_s(inst);       break;
          case ID_INS_VPERM2I128:     this->vperm2i128_s(inst);   break;
          case ID_INS_VPERMQ:         this->vpermq_s(inst);       break;
          case ID_INS_VPEXTRB:        this->vpextrb_s(inst);      break;
          case ID_INS_VPEXTRD:        this->vpextrd_s(inst);      break;
          case ID_INS_VPEXTRQ:        this->vpextrq_s(inst);      break;
          case ID_INS_VPEXTRW:        this->vpextrw_s(inst);      break;
          case ID_INS_VPBROADCASTB:   this->vpbroadcastb_s(inst); break;
          case ID_INS_VPCMPEQB:       this->vpcmpeqb_s(inst);     break;
          case ID_INS_VPCMPEQD:       this->vpcmpeqd_s(inst);     break;
          case ID_INS_VPCMPEQQ:       this->vpcmpeqq_s(inst);     break;
          case ID_INS_VPCMPEQW:       this->vpcmpeqw_s(inst);     break;
          case ID_INS_VPCMPGTB:       this->vpcmpgtb_s(inst);     break;
          case ID_INS_VPCMPGTD:       this->vpcmpgtd_s(inst);     break;
          case ID_INS_VPCMPGTW:       this->vpcmpgtw_s(inst);     break;
          case ID_INS_VPMADDWD:       this->vpmaddwd_s(inst);     break;
          case ID_INS_VPMOVMSKB:      this->vpmovmskb_s(inst);    break;
          case ID_INS_VPMINUB:        this->vpminub_s(inst);      break;
          case ID_INS_VPMULHW:        this->vpmulhw_s(inst);      break;
          case ID_INS_VPMULLW:        this->vpmullw_s(inst);      break;
          case ID_INS_VPOR:           this->vpor_s(inst);         break;
          case ID_INS_VPSHUFD:        this->vpshufd_s(inst);      break;
          case ID_INS_VPSIGNW:        this->vpsignw_s(inst);      break;
          case ID_INS_VPSLLDQ:        this->vpslldq_s(inst);      break;
          case ID_INS_VPSLLW:         this->vpsllw_s(inst);       break;
          case ID_INS_VPSRAD:         this->vpsrad_s(inst);       break;
          case ID_INS_VPSRAW:         this->vpsraw_s(inst);       break;
          case ID_INS_VPSRLDQ:        this->vpsrldq_s(inst);      break;
          case ID_INS_VPSRLW:         this->vpsrlw_s(inst);       break;
          case ID_INS_VPSUBB:         this->vpsubb_s(inst);       break;
          case ID_INS_VPSUBD:         this->vpsubd_s(inst);       break;
          case ID_INS_VPSUBQ:         this->vpsubq_s(inst);       break;
          case ID_INS_VPSUBW:         this->vpsubw_s(inst);       break;
          case ID_INS_VPTEST:         this->vptest_s(inst);       break;
          case ID_INS_VPUNPCKHBW:     this->vpunpckhbw_s(inst);   break;
          case ID_INS_VPUNPCKHDQ:     this->vpunpckhdq_s(inst);   break;
          case ID_INS_VPUNPCKHQDQ:    this->vpunpckhqdq_s(inst);  break;
          case ID_INS_VPUNPCKHWD:     this->vpunpckhwd_s(inst);   break;
          case ID_INS_VPUNPCKLBW:     this->vpunpcklbw_s(inst);   break;
          case ID_INS_VPUNPCKLDQ:     this->vpunpckldq_s(inst);   break;
          case ID_INS_VPUNPCKLQDQ:    this->vpunpcklqdq_s(inst);  break;
          case ID_INS_VPUNPCKLWD:     this->vpunpcklwd_s(inst);   break;
          case ID_INS_VPXOR:          this->vpxor_s(inst);        break;
          case ID_INS_VXORPS:         this->vxorps_s(inst);       break;
          case ID_INS_VZEROALL:       this->vzeroall_s(inst);     break;
          case ID_INS_VZEROUPPER:     this->vzeroupper_s(inst);   break;
          case ID_INS_WAIT:           this->wait_s(inst);         break;
          case ID_INS_WBINVD:         this->wbinvd_s(inst);       break;
          case ID_INS_XADD:           this->xadd_s(inst);         break;
          case ID_INS_XCHG:           this->xchg_s(inst);         break;
          case ID_INS_XOR:            this->xor_s(inst);          break;
          case ID_INS_XORPD:          this->xorpd_s(inst);        break;
          case ID_INS_XORPS:          this->xorps_s(inst);        break;
          default:
            this->exception = triton::arch::FAULT_UD;
            break;
        }
        return this->exception;
      }


      triton::uint64 x86Semantics::alignAddStack_s(triton::arch::Instruction& inst, triton::uint32 delta) {
        auto dst = triton::arch::OperandWrapper(this->architecture->getStackPointer());

        /* Create symbolic operands */
        auto op1 = this->symbolicEngine->getOperandAst(inst, dst);
        auto op2 = this->astCtxt->bv(delta, dst.getBitSize());

        /* Create the semantics */
        auto node = this->astCtxt->bvadd(op1, op2);

        /* Create symbolic expression */
        auto expr = this->symbolicEngine->createSymbolicExpression(inst, node, dst, "Stack alignment");

        /* Spread taint */
        expr->isTainted = this->taintEngine->taintUnion(dst, dst);

        /* Return the new stack value */
        return static_cast<triton::uint64>(node->evaluate());
      }


      triton::uint64 x86Semantics::alignSubStack_s(triton::arch::Instruction& inst, triton::uint32 delta) {
        auto dst = triton::arch::OperandWrapper(this->architecture->getStackPointer());

        /* Create symbolic operands */
        auto op1 = this->symbolicEngine->getOperandAst(inst, dst);
        auto op2 = this->astCtxt->bv(delta, dst.getBitSize());

        /* Create the semantics */
        auto node = this->astCtxt->bvsub(op1, op2);

        /* Create symbolic expression */
        auto expr = this->symbolicEngine->createSymbolicExpression(inst, node, dst, "Stack alignment");

        /* Spread taint */
        expr->isTainted = this->taintEngine->taintUnion(dst, dst);

        /* Return the new stack value */
        return static_cast<triton::uint64>(node->evaluate());
      }


      void x86Semantics::clearFlag_s(triton::arch::Instruction& inst, const triton::arch::Register& flag, std::string comment) {
        /* Create the semantics */
        auto node = this->astCtxt->bv(0, 1);

        /* Create symbolic expression */
        auto expr = this->symbolicEngine->createSymbolicExpression(inst, node, flag, comment);

        /* Spread taint */
        expr->isTainted = this->taintEngine->setTaintRegister(flag, triton::engines::taint::UNTAINTED);
      }


      void x86Semantics::setFlag_s(triton::arch::Instruction& inst, const triton::arch::Register& flag, std::string comment) {
        /* Create the semantics */
        auto node = this->astCtxt->bv(1, 1);

        /* Create symbolic expression */
        auto expr = this->symbolicEngine->createSymbolicExpression(inst, node, flag, comment);

        /* Spread taint */
        expr->isTainted = this->taintEngine->setTaintRegister(flag, triton::engines::taint::UNTAINTED);
      }


      void x86Semantics::undefined_s(triton::arch::Instruction& inst, const triton::arch::Register& reg) {
        if (this->modes->isModeEnabled(triton::modes::CONCRETIZE_UNDEFINED_REGISTERS)) {
          this->symbolicEngine->concretizeRegister(reg);
        }
        /* Tell that the instruction defines a register as undefined and untaint */
        inst.setUndefinedRegister(reg);
        this->taintEngine->setTaintRegister(reg, triton::engines::taint::UNTAINTED);
      }


      void x86Semantics::controlFlow_s(triton::arch::Instruction& inst) {
        auto pc      = triton::arch::OperandWrapper(this->architecture->getProgramCounter());
        auto counter = triton::arch::OperandWrapper(this->architecture->getParentRegister(ID_REG_X86_CX));
        auto zf      = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_ZF));

        switch (inst.getPrefix()) {

          case triton::arch::x86::ID_PREFIX_REP: {
            /* Create symbolic operands */
            auto op1 = this->symbolicEngine->getOperandAst(inst, counter);

            /* Create the semantics for Counter */
            auto node1 = this->astCtxt->ite(
                           this->astCtxt->equal(op1, this->astCtxt->bv(0, counter.getBitSize())),
                           op1,
                           this->astCtxt->bvsub(op1, this->astCtxt->bv(1, counter.getBitSize()))
                         );

            /* Create the semantics for PC */
            auto node2 = this->astCtxt->ite(
                           this->astCtxt->equal(node1, this->astCtxt->bv(0, counter.getBitSize())),
                           this->astCtxt->bv(inst.getNextAddress(), pc.getBitSize()),
                           this->astCtxt->bv(inst.getAddress(), pc.getBitSize())
                         );

            /* Create symbolic expression */
            auto expr1 = this->symbolicEngine->createSymbolicExpression(inst, node1, counter, "Counter operation");
            auto expr2 = this->symbolicEngine->createSymbolicExpression(inst, node2, pc, "Program Counter");

            /* Spread taint for PC */
            expr1->isTainted = this->taintEngine->taintUnion(counter, counter);
            expr2->isTainted = this->taintEngine->taintAssignment(pc, counter);
            break;
          }

          case triton::arch::x86::ID_PREFIX_REPE: {
            /* Create symbolic operands */
            auto op1 = this->symbolicEngine->getOperandAst(inst, counter);
            auto op2 = this->symbolicEngine->getOperandAst(inst, zf);

            /* Create the semantics for Counter */
            auto node1 = this->astCtxt->ite(
                           this->astCtxt->equal(op1, this->astCtxt->bv(0, counter.getBitSize())),
                           op1,
                           this->astCtxt->bvsub(op1, this->astCtxt->bv(1, counter.getBitSize()))
                         );

            /* Create the semantics for PC */
            auto node2 = this->astCtxt->ite(
                           this->astCtxt->lor(
                             this->astCtxt->equal(node1, this->astCtxt->bv(0, counter.getBitSize())),
                             this->astCtxt->equal(op2, this->astCtxt->bvfalse())
                           ),
                           this->astCtxt->bv(inst.getNextAddress(), pc.getBitSize()),
                           this->astCtxt->bv(inst.getAddress(), pc.getBitSize())
                         );

            /* Create symbolic expression */
            auto expr1 = this->symbolicEngine->createSymbolicExpression(inst, node1, counter, "Counter operation");
            auto expr2 = this->symbolicEngine->createSymbolicExpression(inst, node2, pc, "Program Counter");

            /* Spread taint */
            expr1->isTainted = this->taintEngine->taintUnion(counter, counter);
            expr2->isTainted = this->taintEngine->taintAssignment(pc, counter);
            break;
          }

          case triton::arch::x86::ID_PREFIX_REPNE: {
            /* Create symbolic operands */
            auto op1 = this->symbolicEngine->getOperandAst(inst, counter);
            auto op2 = this->symbolicEngine->getOperandAst(inst, zf);

            /* Create the semantics for Counter */
            auto node1 = this->astCtxt->ite(
                           this->astCtxt->equal(op1, this->astCtxt->bv(0, counter.getBitSize())),
                           op1,
                           this->astCtxt->bvsub(op1, this->astCtxt->bv(1, counter.getBitSize()))
                         );

            /* Create the semantics for PC */
            auto node2 = this->astCtxt->ite(
                           this->astCtxt->lor(
                             this->astCtxt->equal(node1, this->astCtxt->bv(0, counter.getBitSize())),
                             this->astCtxt->equal(op2, this->astCtxt->bvtrue())
                           ),
                           this->astCtxt->bv(inst.getNextAddress(), pc.getBitSize()),
                           this->astCtxt->bv(inst.getAddress(), pc.getBitSize())
                         );

            /* Create symbolic expression */
            auto expr1 = this->symbolicEngine->createSymbolicExpression(inst, node1, counter, "Counter operation");
            auto expr2 = this->symbolicEngine->createSymbolicExpression(inst, node2, pc, "Program Counter");

            /* Spread taint */
            expr1->isTainted = this->taintEngine->taintUnion(counter, counter);
            expr2->isTainted = this->taintEngine->taintAssignment(pc, counter);
            break;
          }

          default: {
            /* Create the semantics */
            auto node = this->astCtxt->bv(inst.getNextAddress(), pc.getBitSize());

            /* Create symbolic expression */
            auto expr = this->symbolicEngine->createSymbolicRegisterExpression(inst, node, this->architecture->getProgramCounter(), "Program Counter");

            /* Spread taint */
            expr->isTainted = this->taintEngine->setTaintRegister(this->architecture->getProgramCounter(), triton::engines::taint::UNTAINTED);
            break;
          }
        }
      }


      triton::ast::SharedAbstractNode x86Semantics::packedShiftCount_s(triton::arch::Instruction& inst, triton::arch::OperandWrapper& src, triton::uint32 laneSize) {
        auto count = this->symbolicEngine->getOperandAst(inst, src);

        /* An immediate count always fits in a lane */
        if (src.getType() == triton::arch::OP_IMM) {
          return this->astCtxt->zx(laneSize - count->getBitvectorSize(), count);
        }

        /* The count is the low quadword of a register or memory operand, the bits above are ignored */
        if (count->getBitvectorSize() > triton::bitsize::qword) {
          count = this->astCtxt->extract(triton::bitsize::qword - 1, 0, count);
        }

        /* Saturate the count before truncating it to the size of a lane */
        auto limit = this->astCtxt->bv(laneSize, triton::bitsize::qword);
        return this->astCtxt->extract(laneSize - 1, 0, this->astCtxt->ite(this->astCtxt->bvuge(count, limit), limit, count));
      }


      //! Update the FPU x87 Tag Word (whenever an STX register changes)
      void x86Semantics::updateFTW(triton::arch::Instruction& inst, const triton::engines::symbolic::SharedSymbolicExpression& parent) {
        /* Fetch the STX registers */
        auto st0 = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_ST0));
        auto st1 = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_ST1));
        auto st2 = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_ST2));
        auto st3 = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_ST3));
        auto st4 = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_ST4));
        auto st5 = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_ST5));
        auto st6 = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_ST6));
        auto st7 = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_ST7));

        /* Fetch the STX ASTs */
        auto st0_ast = this->symbolicEngine->getOperandAst(inst, st0);
        auto st1_ast = this->symbolicEngine->getOperandAst(inst, st1);
        auto st2_ast = this->symbolicEngine->getOperandAst(inst, st2);
        auto st3_ast = this->symbolicEngine->getOperandAst(inst, st3);
        auto st4_ast = this->symbolicEngine->getOperandAst(inst, st4);
        auto st5_ast = this->symbolicEngine->getOperandAst(inst, st5);
        auto st6_ast = this->symbolicEngine->getOperandAst(inst, st6);
        auto st7_ast = this->symbolicEngine->getOperandAst(inst, st7);

        /* Extract the fraction from the STX registers */
        auto fraction_st0 = this->astCtxt->extract(62, 0, st0_ast);
        auto fraction_st1 = this->astCtxt->extract(62, 0, st1_ast);
        auto fraction_st2 = this->astCtxt->extract(62, 0, st2_ast);
        auto fraction_st3 = this->astCtxt->extract(62, 0, st3_ast);
        auto fraction_st4 = this->astCtxt->extract(62, 0, st4_ast);
        auto fraction_st5 = this->astCtxt->extract(62, 0, st5_ast);
        auto fraction_st6 = this->astCtxt->extract(62, 0, st6_ast);
        auto fraction_st7 = this->astCtxt->extract(62, 0, st7_ast);

        /* Extract the integer bit from the STX registers */
        auto integer_st0 = this->astCtxt->extract(63, 63, st0_ast);
        auto integer_st1 = this->astCtxt->extract(63, 63, st1_ast);
        auto integer_st2 = this->astCtxt->extract(63, 63, st2_ast);
        auto integer_st3 = this->astCtxt->extract(63, 63, st3_ast);
        auto integer_st4 = this->astCtxt->extract(63, 63, st4_ast);
        auto integer_st5 = this->astCtxt->extract(63, 63, st5_ast);
        auto integer_st6 = this->astCtxt->extract(63, 63, st6_ast);
        auto integer_st7 = this->astCtxt->extract(63, 63, st7_ast);

        /* Extract the exponent from the STX registers */
        auto exponent_st0 = this->astCtxt->extract(79, 64, st0_ast);
        auto exponent_st1 = this->astCtxt->extract(79, 64, st1_ast);
        auto exponent_st2 = this->astCtxt->extract(79, 64, st2_ast);
        auto exponent_st3 = this->astCtxt->extract(79, 64, st3_ast);
        auto exponent_st4 = this->astCtxt->extract(79, 64, st4_ast);
        auto exponent_st5 = this->astCtxt->extract(79, 64, st5_ast);
        auto exponent_st6 = this->astCtxt->extract(79, 64, st6_ast);
        auto exponent_st7 = this->astCtxt->extract(79, 64, st7_ast);

        /* Exponent All Zeros */
        auto ea0_st0 = this->astCtxt->equal(exponent_st0, this->astCtxt->bv(0x0000, 16));
        auto ea0_st1 = this->astCtxt->equal(exponent_st1, this->astCtxt->bv(0x0000, 16));
        auto ea0_st2 = this->astCtxt->equal(exponent_st2, this->astCtxt->bv(0x0000, 16));
        auto ea0_st3 = this->astCtxt->equal(exponent_st3, this->astCtxt->bv(0x0000, 16));
        auto ea0_st4 = this->astCtxt->equal(exponent_st4, this->astCtxt->bv(0x0000, 16));
        auto ea0_st5 = this->astCtxt->equal(exponent_st5, this->astCtxt->bv(0x0000, 16));
        auto ea0_st6 = this->astCtxt->equal(exponent_st6, this->astCtxt->bv(0x0000, 16));
        auto ea0_st7 = this->astCtxt->equal(exponent_st7, this->astCtxt->bv(0x0000, 16));

        /* Exponent All Ones */
        auto ea1_st0 = this->astCtxt->equal(exponent_st0, this->astCtxt->bv(0xFFFF, 16));
        auto ea1_st1 = this->astCtxt->equal(exponent_st1, this->astCtxt->bv(0xFFFF, 16));
        auto ea1_st2 = this->astCtxt->equal(exponent_st2, this->astCtxt->bv(0xFFFF, 16));
        auto ea1_st3 = this->astCtxt->equal(exponent_st3, this->astCtxt->bv(0xFFFF, 16));
        auto ea1_st4 = this->astCtxt->equal(exponent_st4, this->astCtxt->bv(0xFFFF, 16));
        auto ea1_st5 = this->astCtxt->equal(exponent_st5, this->astCtxt->bv(0xFFFF, 16));
        auto ea1_st6 = this->astCtxt->equal(exponent_st6, this->astCtxt->bv(0xFFFF, 16));
        auto ea1_st7 = this->astCtxt->equal(exponent_st7, this->astCtxt->bv(0xFFFF, 16));

        /* Exponent Neither All Zeroes Or Ones */
        auto ena01_st0 = this->astCtxt->equal(this->astCtxt->lor(ea0_st0, ea1_st0), this->astCtxt->bvfalse());
        auto ena01_st1 = this->astCtxt->equal(this->astCtxt->lor(ea0_st1, ea1_st1), this->astCtxt->bvfalse());
        auto ena01_st2 = this->astCtxt->equal(this->astCtxt->lor(ea0_st2, ea1_st2), this->astCtxt->bvfalse());
        auto ena01_st3 = this->astCtxt->equal(this->astCtxt->lor(ea0_st3, ea1_st3), this->astCtxt->bvfalse());
        auto ena01_st4 = this->astCtxt->equal(this->astCtxt->lor(ea0_st4, ea1_st4), this->astCtxt->bvfalse());
        auto ena01_st5 = this->astCtxt->equal(this->astCtxt->lor(ea0_st5, ea1_st5), this->astCtxt->bvfalse());
        auto ena01_st6 = this->astCtxt->equal(this->astCtxt->lor(ea0_st6, ea1_st6), this->astCtxt->bvfalse());
        auto ena01_st7 = this->astCtxt->equal(this->astCtxt->lor(ea0_st7, ea1_st7), this->astCtxt->bvfalse());

        /* Integer Bit 0 */
        auto ib0_st0 = this->astCtxt->equal(integer_st0, this->astCtxt->bv(0, 1));
        auto ib0_st1 = this->astCtxt->equal(integer_st1, this->astCtxt->bv(0, 1));
        auto ib0_st2 = this->astCtxt->equal(integer_st2, this->astCtxt->bv(0, 1));
        auto ib0_st3 = this->astCtxt->equal(integer_st3, this->astCtxt->bv(0, 1));
        auto ib0_st4 = this->astCtxt->equal(integer_st4, this->astCtxt->bv(0, 1));
        auto ib0_st5 = this->astCtxt->equal(integer_st5, this->astCtxt->bv(0, 1));
        auto ib0_st6 = this->astCtxt->equal(integer_st6, this->astCtxt->bv(0, 1));
        auto ib0_st7 = this->astCtxt->equal(integer_st7, this->astCtxt->bv(0, 1));

        /* Fraction All Zeroes */
        auto fa0_st0 = this->astCtxt->equal(fraction_st0, this->astCtxt->bv(0, 63));
        auto fa0_st1 = this->astCtxt->equal(fraction_st1, this->astCtxt->bv(0, 63));
        auto fa0_st2 = this->astCtxt->equal(fraction_st2, this->astCtxt->bv(0, 63));
        auto fa0_st3 = this->astCtxt->equal(fraction_st3, this->astCtxt->bv(0, 63));
        auto fa0_st4 = this->astCtxt->equal(fraction_st4, this->astCtxt->bv(0, 63));
        auto fa0_st5 = this->astCtxt->equal(fraction_st5, this->astCtxt->bv(0, 63));
        auto fa0_st6 = this->astCtxt->equal(fraction_st6, this->astCtxt->bv(0, 63));
        auto fa0_st7 = this->astCtxt->equal(fraction_st7, this->astCtxt->bv(0, 63));

        /* Determine the x87 FPU Tag Word (Diagram at page 379 of the AMD Architecture Programmer's Manual, Volume 2: System Programming) */
        auto db_1_0 = this->astCtxt->ite(ea0_st0,
            this->astCtxt->ite(ib0_st0,
              this->astCtxt->ite(fa0_st0,
                this->astCtxt->bv(1, 2),    // 'Exponent All 0' + 'Integer Bit 0' + 'Fraction All 0'
                this->astCtxt->bv(2, 2)),   // 'Exponent All 0' + 'Integer Bit 0' + 'Fraction Not All 0'
              this->astCtxt->bv(2, 2)),     // 'Exponent All 0' + 'Integer Bit 1'
            this->astCtxt->ite(ena01_st0,
              this->astCtxt->ite(ib0_st0,
                this->astCtxt->bv(2, 2),    // 'Exponent Not All 0/1' + 'Integer Bit 0'
                this->astCtxt->bv(0, 2)),   // 'Exponent Not All 0/1' + 'Integer Bit 1'
              this->astCtxt->bv(2, 2)));    // 'Exponent All 1'

        auto db_3_2 = this->astCtxt->ite(ea0_st1,
            this->astCtxt->ite(ib0_st1,
              this->astCtxt->ite(fa0_st1,
                this->astCtxt->bv(1, 2),    // 'Exponent All 0' + 'Integer Bit 0' + 'Fraction All 0'
                this->astCtxt->bv(2, 2)),   // 'Exponent All 0' + 'Integer Bit 0' + 'Fraction Not All 0'
              this->astCtxt->bv(2, 2)),     // 'Exponent All 0' + 'Integer Bit 1'
            this->astCtxt->ite(ena01_st1,
              this->astCtxt->ite(ib0_st1,
                this->astCtxt->bv(2, 2),    // 'Exponent Not All 0/1' + 'Integer Bit 0'
                this->astCtxt->bv(0, 2)),   // 'Exponent Not All 0/1' + 'Integer Bit 1'
              this->astCtxt->bv(2, 2)));    // 'Exponent All 1'

        auto db_5_4 = this->astCtxt->ite(ea0_st2,
            this->astCtxt->ite(ib0_st2,
              this->astCtxt->ite(fa0_st2,
                this->astCtxt->bv(1, 2),    // 'Exponent All 0' + 'Integer Bit 0' + 'Fraction All 0'
                this->astCtxt->bv(2, 2)),   // 'Exponent All 0' + 'Integer Bit 0' + 'Fraction Not All 0'
              this->astCtxt->bv(2, 2)),     // 'Exponent All 0' + 'Integer Bit 1'
            this->astCtxt->ite(ena01_st2,
              this->astCtxt->ite(ib0_st2,
                this->astCtxt->bv(2, 2),    // 'Exponent Not All 0/1' + 'Integer Bit 0'
                this->astCtxt->bv(0, 2)),   // 'Exponent Not All 0/1' + 'Integer Bit 1'
              this->astCtxt->bv(2, 2)));    // 'Exponent All 1'

        auto db_7_6 = this->astCtxt->ite(ea0_st3,
            this->astCtxt->ite(ib0_st3,
              this->astCtxt->ite(fa0_st3,
                this->astCtxt->bv(1, 2),    // 'Exponent All 0' + 'Integer Bit 0' + 'Fraction All 0'
                this->astCtxt->bv(2, 2)),   // 'Exponent All 0' + 'Integer Bit 0' + 'Fraction Not All 0'
              this->astCtxt->bv(2, 2)),     // 'Exponent All 0' + 'Integer Bit 1'
            this->astCtxt->ite(ena01_st3,
              this->astCtxt->ite(ib0_st3,
                this->astCtxt->bv(2, 2),    // 'Exponent Not All 0/1' + 'Integer Bit 0'
                this->astCtxt->bv(0, 2)),   // 'Exponent Not All 0/1' + 'Integer Bit 1'
              this->astCtxt->bv(2, 2)));    // 'Exponent All 1'

        auto db_9_8 = this->astCtxt->ite(ea0_st4,
            this->astCtxt->ite(ib0_st4,
              this->astCtxt->ite(fa0_st4,
                this->astCtxt->bv(1, 2),    // 'Exponent All 0' + 'Integer Bit 0' + 'Fraction All 0'
                this->astCtxt->bv(2, 2)),   // 'Exponent All 0' + 'Integer Bit 0' + 'Fraction Not All 0'
              this->astCtxt->bv(2, 2)),     // 'Exponent All 0' + 'Integer Bit 1'
            this->astCtxt->ite(ena01_st4,
              this->astCtxt->ite(ib0_st4,
                this->astCtxt->bv(2, 2),    // 'Exponent Not All 0/1' + 'Integer Bit 0'
                this->astCtxt->bv(0, 2)),   // 'Exponent Not All 0/1' + 'Integer Bit 1'
              this->astCtxt->bv(2, 2)));    // 'Exponent All 1'

        auto db_11_10 = this->astCtxt->ite(ea0_st5,
            this->astCtxt->ite(ib0_st5,
              this->astCtxt->ite(fa0_st5,
                this->astCtxt->bv(1, 2),    // 'Exponent All 0' + 'Integer Bit 0' + 'Fraction All 0'
                this->astCtxt->bv(2, 2)),   // 'Exponent All 0' + 'Integer Bit 0' + 'Fraction Not All 0'
              this->astCtxt->bv(2, 2)),     // 'Exponent All 0' + 'Integer Bit 1'
            this->astCtxt->ite(ena01_st5,
              this->astCtxt->ite(ib0_st5,
                this->astCtxt->bv(2, 2),    // 'Exponent Not All 0/1' + 'Integer Bit 0'
                this->astCtxt->bv(0, 2)),   // 'Exponent Not All 0/1' + 'Integer Bit 1'
              this->astCtxt->bv(2, 2)));    // 'Exponent All 1'

        auto db_13_12 = this->astCtxt->ite(ea0_st6,
            this->astCtxt->ite(ib0_st6,
              this->astCtxt->ite(fa0_st6,
                this->astCtxt->bv(1, 2),    // 'Exponent All 0' + 'Integer Bit 0' + 'Fraction All 0'
                this->astCtxt->bv(2, 2)),   // 'Exponent All 0' + 'Integer Bit 0' + 'Fraction Not All 0'
              this->astCtxt->bv(2, 2)),     // 'Exponent All 0' + 'Integer Bit 1'
            this->astCtxt->ite(ena01_st6,
              this->astCtxt->ite(ib0_st6,
                this->astCtxt->bv(2, 2),    // 'Exponent Not All 0/1' + 'Integer Bit 0'
                this->astCtxt->bv(0, 2)),   // 'Exponent Not All 0/1' + 'Integer Bit 1'
              this->astCtxt->bv(2, 2)));    // 'Exponent All 1'

        auto db_15_14 = this->astCtxt->ite(ea0_st7,
            this->astCtxt->ite(ib0_st7,
              this->astCtxt->ite(fa0_st7,
                this->astCtxt->bv(1, 2),    // 'Exponent All 0' + 'Integer Bit 0' + 'Fraction All 0'
                this->astCtxt->bv(2, 2)),   // 'Exponent All 0' + 'Integer Bit 0' + 'Fraction Not All 0'
              this->astCtxt->bv(2, 2)),     // 'Exponent All 0' + 'Integer Bit 1'
            this->astCtxt->ite(ena01_st7,
              this->astCtxt->ite(ib0_st7,
                this->astCtxt->bv(2, 2),    // 'Exponent Not All 0/1' + 'Integer Bit 0'
                this->astCtxt->bv(0, 2)),   // 'Exponent Not All 0/1' + 'Integer Bit 1'
              this->astCtxt->bv(2, 2)));    // 'Exponent All 1'

        /* Restore the x87 FPU Tag Word */
        auto node = this->astCtxt->concat(db_15_14,
          this->astCtxt->concat(db_13_12,
          this->astCtxt->concat(db_11_10,
          this->astCtxt->concat(db_9_8,
          this->astCtxt->concat(db_7_6,
          this->astCtxt->concat(db_5_4,
          this->astCtxt->concat(db_3_2, db_1_0)))))));

        /* Create the symbolic expression */
        auto expr = this->symbolicEngine->createSymbolicExpression(inst, node, this->architecture->getRegister(ID_REG_X86_FTW), "x87 FPU Tag Word");

        /* Spread the taint from the parent to the child */
        auto st0_taint = this->taintEngine->isRegisterTainted(this->architecture->getRegister(ID_REG_X86_ST0));
        auto st1_taint = this->taintEngine->isRegisterTainted(this->architecture->getRegister(ID_REG_X86_ST1));
        auto st2_taint = this->taintEngine->isRegisterTainted(this->architecture->getRegister(ID_REG_X86_ST2));
        auto st3_taint = this->taintEngine->isRegisterTainted(this->architecture->getRegister(ID_REG_X86_ST3));
        auto st4_taint = this->taintEngine->isRegisterTainted(this->architecture->getRegister(ID_REG_X86_ST4));
        auto st5_taint = this->taintEngine->isRegisterTainted(this->architecture->getRegister(ID_REG_X86_ST5));
        auto st6_taint = this->taintEngine->isRegisterTainted(this->architecture->getRegister(ID_REG_X86_ST6));
        auto st7_taint = this->taintEngine->isRegisterTainted(this->architecture->getRegister(ID_REG_X86_ST7));

        auto is_ftw_tainted = st0_taint | st1_taint | st2_taint | st3_taint |
                              st4_taint | st5_taint | st6_taint | st7_taint;

        expr->isTainted = this->taintEngine->setTaintRegister(this->architecture->getRegister(ID_REG_X86_FTW), is_ftw_tainted);
      }


      namespace {
        using triton::ast::SharedAbstractNode;

        /* Builds the conversion semantics as AST nodes */
        struct SseAst {
          using Node = SharedAbstractNode;
          triton::ast::SharedAstContext ast;
          triton::engines::symbolic::SymbolicEngine* engine;
          triton::arch::Instruction* inst;

          /* A value used several times: its trees stay small behind a reference to a volatile expression */
          Node share(const Node& a) { return this->ast->reference(this->engine->createSymbolicVolatileExpression(*this->inst, a, "SSE conversion step")); }

          triton::uint32 size(const Node& a) { return a->getBitvectorSize(); }
          Node bv(const triton::uint512& v, triton::uint32 s) { return this->ast->bv(v, s); }
          Node extract(triton::uint32 h, triton::uint32 l, const Node& a) { return this->ast->extract(h, l, a); }
          Node concat(const std::vector<Node>& v) { return this->ast->concat(v); }
          Node zx(triton::uint32 n, const Node& a) { return this->ast->zx(n, a); }
          Node ite(const Node& c, const Node& a, const Node& b) { return this->ast->ite(c, a, b); }
          Node equal(const Node& a, const Node& b) { return this->ast->equal(a, b); }
          Node distinct(const Node& a, const Node& b) { return this->ast->distinct(a, b); }
          Node land(const std::vector<Node>& v) { return this->ast->land(v); }
          Node lor(const std::vector<Node>& v) { return this->ast->lor(v); }
          Node lnot(const Node& a) { return this->ast->lnot(a); }
          Node bvadd(const Node& a, const Node& b) { return this->ast->bvadd(a, b); }
          Node bvsub(const Node& a, const Node& b) { return this->ast->bvsub(a, b); }
          Node bvneg(const Node& a) { return this->ast->bvneg(a); }
          Node bvnot(const Node& a) { return this->ast->bvnot(a); }
          Node bvand(const Node& a, const Node& b) { return this->ast->bvand(a, b); }
          Node bvor(const Node& a, const Node& b) { return this->ast->bvor(a, b); }
          Node bvshl(const Node& a, const Node& b) { return this->ast->bvshl(a, b); }
          Node bvlshr(const Node& a, const Node& b) { return this->ast->bvlshr(a, b); }
          Node bvslt(const Node& a, const Node& b) { return this->ast->bvslt(a, b); }
          Node bvsge(const Node& a, const Node& b) { return this->ast->bvsge(a, b); }
          Node bvult(const Node& a, const Node& b) { return this->ast->bvult(a, b); }
          Node bvule(const Node& a, const Node& b) { return this->ast->bvule(a, b); }
          Node bvuge(const Node& a, const Node& b) { return this->ast->bvuge(a, b); }
        };

        /* Computes the same semantics on concrete values (a logical value is one bit) */
        struct SseConcrete {
          struct Node {
            triton::uint512 v;
            triton::uint32 s;
          };

          static triton::uint512 mask(triton::uint32 s) { return (triton::uint512(1) << s) - 1; }
          static bool negative(const Node& a) { return ((a.v >> (a.s - 1)) & 1) != 0; }
          static Node make(const triton::uint512& v, triton::uint32 s) { return Node{v & mask(s), s}; }
          static Node truth(bool b) { return Node{triton::uint512(b ? 1 : 0), 1}; }

          Node share(const Node& a) { return a; }

          triton::uint32 size(const Node& a) { return a.s; }
          Node bv(const triton::uint512& v, triton::uint32 s) { return make(v, s); }
          Node extract(triton::uint32 h, triton::uint32 l, const Node& a) { return make(a.v >> l, h - l + 1); }
          Node concat(const std::vector<Node>& v) {
            Node r{0, 0};
            for (const auto& n : v) { r.v = (r.v << n.s) | n.v; r.s += n.s; }
            return r;
          }
          Node zx(triton::uint32 n, const Node& a) { return Node{a.v, a.s + n}; }
          Node ite(const Node& c, const Node& a, const Node& b) { return c.v != 0 ? a : b; }
          Node equal(const Node& a, const Node& b) { return truth(a.v == b.v); }
          Node distinct(const Node& a, const Node& b) { return truth(a.v != b.v); }
          Node land(const std::vector<Node>& v) { for (const auto& n : v) if (n.v == 0) return truth(false); return truth(true); }
          Node lor(const std::vector<Node>& v) { for (const auto& n : v) if (n.v != 0) return truth(true); return truth(false); }
          Node lnot(const Node& a) { return truth(a.v == 0); }
          Node bvadd(const Node& a, const Node& b) { return make(a.v + b.v, a.s); }
          Node bvsub(const Node& a, const Node& b) { return make(a.v - b.v, a.s); }
          Node bvneg(const Node& a) { return make(triton::uint512(0) - a.v, a.s); }
          Node bvnot(const Node& a) { return Node{a.v ^ mask(a.s), a.s}; }
          Node bvand(const Node& a, const Node& b) { return Node{a.v & b.v, a.s}; }
          Node bvor(const Node& a, const Node& b) { return Node{a.v | b.v, a.s}; }
          Node bvshl(const Node& a, const Node& b) { return b.v >= a.s ? Node{0, a.s} : make(a.v << static_cast<triton::uint32>(b.v), a.s); }
          Node bvlshr(const Node& a, const Node& b) { return b.v >= a.s ? Node{0, a.s} : Node{a.v >> static_cast<triton::uint32>(b.v), a.s}; }
          Node bvslt(const Node& a, const Node& b) { return truth(negative(a) != negative(b) ? negative(a) : a.v < b.v); }
          Node bvsge(const Node& a, const Node& b) { return lnot(bvslt(a, b)); }
          Node bvult(const Node& a, const Node& b) { return truth(a.v < b.v); }
          Node bvule(const Node& a, const Node& b) { return truth(a.v <= b.v); }
          Node bvuge(const Node& a, const Node& b) { return truth(a.v >= b.v); }
        };

        /* The MXCSR fields a conversion reads */
        template <typename B> struct SseControl {
          typename B::Node rc;  /* 2 bits: 0 to nearest even, 1 down, 2 up, 3 toward zero */
          typename B::Node daz; /* logical */
          typename B::Node ftz; /* logical */
        };

        template <typename B> SseControl<B> sseControl(B& b, const typename B::Node& mxcsr) {
          SseControl<B> ctrl;
          ctrl.rc  = b.extract(14, 13, mxcsr);
          ctrl.daz = b.equal(b.extract(6, 6, mxcsr), b.bv(1, 1));
          ctrl.ftz = b.equal(b.extract(15, 15, mxcsr), b.bv(1, 1));
          return ctrl;
        }

        /* A signed 16-bit constant (exponents) */
        template <typename B> typename B::Node sseExp(B& b, triton::sint32 value) {
          return b.bv(static_cast<triton::uint32>(value) & 0xffff, 16);
        }

        /* Whether the bit `index` of `node` is set */
        template <typename B> typename B::Node sseIsSet(B& b, const typename B::Node& node, triton::uint32 index) {
          return b.equal(b.extract(index, index, node), b.bv(1, 1));
        }

        /* Whether the bits `high` to 0 of `node` are not all zero */
        template <typename B> typename B::Node sseAnySet(B& b, const typename B::Node& node, triton::uint32 high) {
          return b.distinct(b.extract(high, 0, node), b.bv(0, high + 1));
        }

        /* The MXCSR exception flags IE, DE, ZE, OE, UE and PE (bits 0 to 5) from logical nodes (nullptr: clear) */
        template <typename B> typename B::Node sseFlags(B& b, const typename B::Node* ie, const typename B::Node* de,
                                                        const typename B::Node* oe, const typename B::Node* ue, const typename B::Node* pe) {
          auto bit = [&](const typename B::Node* cond) { return cond ? b.ite(*cond, b.bv(1, 1), b.bv(0, 1)) : b.bv(0, 1); };
          return b.concat({bit(pe), bit(ue), bit(oe), b.bv(0, 1), bit(de), bit(ie)});
        }

        /* Shifts the leading one of a non-zero value up to its top bit. Returns the value and the shift (16 bits). */
        template <typename B> std::pair<typename B::Node, typename B::Node> sseNormalize(B& b, typename B::Node value) {
          auto size  = b.size(value);
          auto count = b.bv(0, 16);
          triton::uint32 step = 1;

          while (step * 2 < size)
            step *= 2;

          for (; step; step >>= 1) {
            auto zero = b.equal(b.extract(size - 1, size - step, value), b.bv(0, step));
            value = b.share(b.ite(zero, b.bvshl(value, b.bv(step, size)), value));
            count = b.share(b.ite(zero, b.bvadd(count, b.bv(step, 16)), count));
          }

          return {value, count};
        }

        /* Whether rounding adds one unit in the last place */
        template <typename B> typename B::Node sseRoundUp(B& b, const typename B::Node& rc, const typename B::Node& negative,
                                                          const typename B::Node& lsb, const typename B::Node& round, const typename B::Node& sticky) {
          auto inexact = b.lor({round, sticky});
          return b.lor({
            b.land({b.equal(rc, b.bv(0, 2)), round, b.lor({sticky, lsb})}),
            b.land({b.equal(rc, b.bv(1, 2)), negative, inexact}),
            b.land({b.equal(rc, b.bv(2, 2)), b.lnot(negative), inexact})
          });
        }

        /* An IEEE binary value split in its parts. The significand has its leading one at its top bit (a subnormal is
           normalized) and the exponent (signed, 16 bits) is the one of that bit; both are undefined for a zero. */
        template <typename B> struct SseFloat {
          typename B::Node sign;        /* 1 bit */
          typename B::Node nan;
          typename B::Node snan;
          typename B::Node inf;
          typename B::Node zero;        /* a zero, or a subnormal when DAZ is set */
          typename B::Node denormal;    /* a subnormal when DAZ is clear */
          typename B::Node exponent;
          typename B::Node significand; /* fraction size + 1 bits */
        };

        template <typename B> SseFloat<B> sseUnpack(B& b, const typename B::Node& value, triton::uint32 expSize, triton::uint32 fracSize, const typename B::Node& daz) {
          triton::sint32 bias = (1 << (expSize - 1)) - 1;
          auto exp       = b.extract(expSize + fracSize - 1, fracSize, value);
          auto frac      = b.extract(fracSize - 1, 0, value);
          auto expZero   = b.equal(exp, b.bv(0, expSize));
          auto expOnes   = b.equal(exp, b.bv((1 << expSize) - 1, expSize));
          auto fracZero  = b.equal(frac, b.bv(0, fracSize));
          auto subnormal = b.land({expZero, b.lnot(fracZero)});
          auto norm      = sseNormalize(b, b.zx(1, frac));

          SseFloat<B> f;
          f.sign        = b.extract(expSize + fracSize, expSize + fracSize, value);
          f.nan         = b.land({expOnes, b.lnot(fracZero)});
          f.snan        = b.land({f.nan, b.lnot(sseIsSet(b, frac, fracSize - 1))});
          f.inf         = b.land({expOnes, fracZero});
          f.zero        = b.lor({b.land({expZero, fracZero}), b.land({subnormal, daz})});
          f.denormal    = b.land({subnormal, b.lnot(daz)});
          f.significand = b.share(b.ite(expZero, norm.first, b.concat({b.bv(1, 1), frac})));
          f.exponent    = b.share(b.ite(expZero, b.bvsub(sseExp(b, 1 - bias), norm.second), b.bvsub(b.zx(16 - expSize, exp), sseExp(b, bias))));
          return f;
        }

        /* Rounds sign * significand * 2^exponent (as in SseFloat) to a binary format the way SSE does with masked
           exceptions: tininess is detected after rounding, FTZ flushes a tiny result to zero (UE and PE), an overflow
           gives an infinity or the largest finite value depending on the rounding. Returns the value and its flags. */
        template <typename B> std::pair<typename B::Node, typename B::Node> sseRoundPack(B& b, const typename B::Node& sign,
                                                                                       const typename B::Node& exponent, typename B::Node sig,
                                                                                       const typename B::Node& zero, triton::uint32 expSize,
                                                                                       triton::uint32 fracSize, const SseControl<B>& ctrl) {
          triton::sint32 bias = (1 << (expSize - 1)) - 1;
          triton::sint32 emin = 1 - bias;
          auto negative = b.equal(sign, b.bv(1, 1));

          /* Room for the kept bits, the round bit and one sticky bit */
          auto width = std::max(b.size(sig), fracSize + 3);
          if (b.size(sig) < width)
            sig = b.concat({sig, b.bv(0, width - b.size(sig))});

          /* Below the normal range the significand moves right; the bits shifted out are sticky */
          auto subnormal = b.bvslt(exponent, sseExp(b, emin));
          auto shift     = b.share(b.zx(width - 16, b.ite(subnormal, b.bvsub(sseExp(b, emin), exponent), sseExp(b, 0))));
          auto shifted   = b.share(b.bvlshr(sig, shift));
          auto lost      = b.distinct(b.bvand(sig, b.bvnot(b.bvshl(b.bvnot(b.bv(0, width)), shift))), b.bv(0, width));
          auto kept      = b.extract(width - 1, width - 1 - fracSize, shifted);
          auto round     = sseIsSet(b, shifted, width - 2 - fracSize);
          auto sticky    = b.lor({sseAnySet(b, shifted, width - 3 - fracSize), lost});
          auto up        = sseRoundUp(b, ctrl.rc, negative, sseIsSet(b, kept, 0), round, sticky);
          auto inexact   = b.lor({round, sticky});

          /* Exponent field plus significand: a carry out of the significand increments the exponent, and a subnormal
             that rounds up to the smallest normal gets its exponent field */
          auto size   = fracSize + 18;
          auto biased = b.ite(subnormal, sseExp(b, 0), b.bvadd(exponent, sseExp(b, bias - 1)));
          auto mag    = b.share(b.bvadd(b.bvshl(b.zx(size - 16, biased), b.bv(fracSize, size)),
                                        b.bvadd(b.zx(size - fracSize - 1, kept), b.ite(up, b.bv(1, size), b.bv(0, size)))));

          /* Overflow */
          auto infinity   = b.bv(((static_cast<triton::uint64>(1) << expSize) - 1) << fracSize, size);
          auto overflow   = b.bvuge(mag, infinity);
          auto toInfinity = b.lor({
            b.equal(ctrl.rc, b.bv(0, 2)),
            b.land({b.equal(ctrl.rc, b.bv(1, 2)), negative}),
            b.land({b.equal(ctrl.rc, b.bv(2, 2)), b.lnot(negative)})
          });

          /* Tininess after rounding: below 2^emin once rounded with an unbounded exponent */
          auto keptN = b.extract(width - 1, width - 1 - fracSize, sig);
          auto carry = b.land({
            b.equal(keptN, b.bvnot(b.bv(0, fracSize + 1))),
            sseRoundUp(b, ctrl.rc, negative, sseIsSet(b, keptN, 0), sseIsSet(b, sig, width - 2 - fracSize), sseAnySet(b, sig, width - 3 - fracSize))
          });
          auto tiny = b.land({b.lnot(zero), b.lor({
            b.bvslt(exponent, sseExp(b, emin - 1)),
            b.land({b.equal(exponent, sseExp(b, emin - 1)), b.lnot(carry)})
          })});
          auto flush = b.land({ctrl.ftz, tiny});

          auto result = b.ite(flush, b.bv(0, size), b.ite(overflow, b.ite(toInfinity, infinity, b.bvsub(infinity, b.bv(1, size))), mag));
          auto value  = b.concat({sign, b.ite(zero, b.bv(0, expSize + fracSize), b.extract(expSize + fracSize - 1, 0, result))});
          auto number = b.lnot(zero);
          auto oe     = b.land({number, overflow});
          auto ue     = b.lor({flush, b.land({tiny, inexact})});
          auto pe     = b.land({number, b.lor({inexact, overflow, flush})});
          return {b.share(value), b.share(sseFlags(b, nullptr, nullptr, &oe, &ue, &pe))};
        }

        /* Converts an IEEE binary value to another binary format */
        template <typename B> std::pair<typename B::Node, typename B::Node> sseFloatToFloat(B& b, const typename B::Node& src, triton::uint32 srcExp, triton::uint32 srcFrac,
                                                                                          triton::uint32 dstExp, triton::uint32 dstFrac, const SseControl<B>& ctrl) {
          auto f      = sseUnpack(b, src, srcExp, srcFrac, ctrl.daz);
          auto number = sseRoundPack(b, f.sign, f.exponent, f.significand, f.zero, dstExp, dstFrac, ctrl);
          auto ones   = b.bv((1 << dstExp) - 1, dstExp);

          /* A NaN keeps its sign and the top of its payload, and becomes quiet */
          auto quiet = dstFrac > srcFrac
            ? b.concat({f.sign, ones, b.bv(1, 1), b.extract(srcFrac - 2, 0, src), b.bv(0, dstFrac - srcFrac)})
            : b.concat({f.sign, ones, b.bv(1, 1), b.extract(srcFrac - 2, srcFrac - dstFrac, src)});
          auto infinity = b.concat({f.sign, ones, b.bv(0, dstFrac)});

          auto value = b.ite(f.nan, quiet, b.ite(f.inf, infinity, number.first));
          auto flags = b.ite(f.nan, sseFlags(b, &f.snan, nullptr, nullptr, nullptr, nullptr),
                       b.ite(f.inf, b.bv(0, 6), b.bvor(number.second, sseFlags(b, nullptr, &f.denormal, nullptr, nullptr, nullptr))));
          return {value, flags};
        }

        /* Converts a signed integer to an IEEE binary format */
        template <typename B> std::pair<typename B::Node, typename B::Node> sseIntToFloat(B& b, const typename B::Node& src, triton::uint32 dstExp, triton::uint32 dstFrac,
                                                                                        const SseControl<B>& ctrl) {
          auto size     = b.size(src);
          auto sign     = b.extract(size - 1, size - 1, src);
          auto negative = b.equal(sign, b.bv(1, 1));
          auto norm     = sseNormalize(b, b.share(b.ite(negative, b.bvneg(src), src)));
          auto exponent = b.bvsub(sseExp(b, size - 1), norm.second);
          return sseRoundPack(b, sign, exponent, norm.first, b.equal(src, b.bv(0, size)), dstExp, dstFrac, ctrl);
        }

        /* Converts one lane */
        template <typename B> std::pair<typename B::Node, typename B::Node> sseConvertLane(B& b, const SseConversion& conv,
                                                                                         const typename B::Node& lane, const SseControl<B>& ctrl) {
          switch (conv.kind) {
            case SseConversion::INT_TO_FLOAT:
              return sseIntToFloat(b, lane, conv.dstExp, conv.dstFrac, ctrl);
            default:
              return sseFloatToFloat(b, lane, conv.srcExp, conv.srcFrac, conv.dstExp, conv.dstFrac, ctrl);
          }
        }
      }


      std::pair<triton::ast::SharedAbstractNode, triton::ast::SharedAbstractNode> x86Semantics::sseConvertLanes(triton::arch::Instruction& inst, const SseConversion& conv,
                                                                                                                const triton::ast::SharedAbstractNode& src,
                                                                                                                triton::uint32 srcLaneSize, triton::uint32 lanes) {
        auto mxcsr = this->symbolicEngine->getOperandAst(inst, triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_MXCSR)));
        auto dstLaneSize = conv.dstExp + conv.dstFrac + 1;

        /* Concrete operands under a mode that keeps constants: compute the lanes instead of building their ASTs */
        if ((this->modes->isModeEnabled(triton::modes::CONSTANT_FOLDING) || this->modes->isModeEnabled(triton::modes::ONLY_ON_SYMBOLIZED)) &&
            !src->isSymbolized() && !mxcsr->isSymbolized()) {
          SseConcrete b;
          auto ctrl  = sseControl(b, b.bv(mxcsr->evaluate(), mxcsr->getBitvectorSize()));
          auto value = src->evaluate();
          triton::uint512 result = 0;
          triton::uint512 flags  = 0;
          for (triton::uint32 i = 0; i < lanes; i++) {
            auto lane = sseConvertLane(b, conv, b.bv(value >> (i * srcLaneSize), srcLaneSize), ctrl);
            result |= lane.first.v << (i * dstLaneSize);
            flags  |= lane.second.v;
          }
          return {this->astCtxt->bv(result, lanes * dstLaneSize), this->astCtxt->bv(flags, 6)};
        }

        /* Lane 0 is the lowest */
        SseAst b{this->astCtxt, this->symbolicEngine, &inst};
        auto ctrl = sseControl(b, mxcsr);
        std::vector<triton::ast::SharedAbstractNode> chunks;
        auto flags = this->astCtxt->bv(0, 6);
        for (triton::uint32 i = lanes; i-- > 0;) {
          auto lane = sseConvertLane(b, conv, this->astCtxt->extract((i + 1) * srcLaneSize - 1, i * srcLaneSize, src), ctrl);
          chunks.push_back(lane.first);
          flags = this->astCtxt->bvor(flags, lane.second);
        }
        return {this->astCtxt->concat(chunks), flags};
      }


      void x86Semantics::sseWrite_s(triton::arch::Instruction& inst, triton::arch::OperandWrapper& dst, const triton::ast::SharedAbstractNode& node, bool vex,
                                    const triton::ast::SharedAbstractNode& flags, triton::arch::OperandWrapper& src, triton::arch::OperandWrapper* other,
                                    const std::string& comment) {
        auto mxcsr    = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_MXCSR));
        auto mxcsrAst = this->symbolicEngine->getOperandAst(inst, mxcsr);

        /* An unmasked SIMD exception (#XM) is not modeled */
        auto masks = static_cast<triton::uint32>((mxcsrAst->evaluate() >> 7) & 0x3f);
        if (masks != 0x3f && (static_cast<triton::uint32>(flags->evaluate()) & ~masks) != 0) {
          this->exception = triton::arch::FAULT_UD;
          return;
        }

        /* Above a vector destination, VEX zeroes the register and legacy SSE keeps it: write the whole register */
        auto target = dst;
        auto value  = node;
        if (dst.getType() == triton::arch::OP_REG && dst.getBitSize() >= triton::bitsize::dqword) {
          auto parent = this->architecture->getParentRegister(dst.getRegister());
          if (parent.getBitSize() > node->getBitvectorSize()) {
            if (vex)
              value = this->astCtxt->zx(parent.getBitSize() - node->getBitvectorSize(), node);
            else
              value = this->astCtxt->concat(this->astCtxt->extract(parent.getBitSize() - 1, node->getBitvectorSize(), this->symbolicEngine->getOperandAst(inst, triton::arch::OperandWrapper(parent))), node);
            target = triton::arch::OperandWrapper(parent);
          }
        }

        /* Create symbolic expressions */
        auto expr      = this->symbolicEngine->createSymbolicExpression(inst, value, target, comment);
        auto mxcsrNode = this->astCtxt->bvor(mxcsrAst, this->astCtxt->zx(mxcsr.getBitSize() - 6, flags));
        auto mxcsrExpr = this->symbolicEngine->createSymbolicExpression(inst, mxcsrNode, mxcsr, comment + " (MXCSR flags)");

        /* Spread taint: the rounding comes from MXCSR */
        expr->isTainted  = this->taintEngine->taintAssignment(target, src);
        expr->isTainted |= this->taintEngine->taintUnion(target, mxcsr);
        if (other != nullptr)
          expr->isTainted |= this->taintEngine->taintUnion(target, *other);
        mxcsrExpr->isTainted = this->taintEngine->taintUnion(mxcsr, src);

        /* Update the x87 FPU Tag Word */
        if (target.getType() == triton::arch::OP_REG && target.getRegister().getId() >= ID_REG_X86_MM0 && target.getRegister().getId() <= ID_REG_X86_MM7)
          this->updateFTW(inst, expr);

        /* Update the symbolic control flow */
        this->controlFlow_s(inst);
      }


      void x86Semantics::ssePackedConvert_s(triton::arch::Instruction& inst, const SseConversion& conv, triton::uint32 srcLaneSize, triton::uint32 lanes,
                                            bool merge, bool vex, const std::string& comment) {
        auto& dst  = inst.operands[0];
        auto& src  = inst.operands[1];
        auto  conv_ = this->sseConvertLanes(inst, conv, this->symbolicEngine->getOperandAst(inst, src), srcLaneSize, lanes);
        auto  node = conv_.first;
        auto  size = node->getBitvectorSize();

        if (size < dst.getBitSize()) {
          if (merge)
            node = this->astCtxt->concat(this->astCtxt->extract(dst.getBitSize() - 1, size, this->symbolicEngine->getOperandAst(inst, dst)), node);
          else
            node = this->astCtxt->zx(dst.getBitSize() - size, node);
        }

        this->sseWrite_s(inst, dst, node, vex, conv_.second, src, merge ? &dst : nullptr, comment);
      }


      void x86Semantics::sseScalarConvert_s(triton::arch::Instruction& inst, const SseConversion& conv, triton::uint32 srcLaneSize, bool vex, const std::string& comment) {
        auto& dst   = inst.operands[0];
        auto& rest  = inst.operands[vex ? 1 : 0];
        auto& src   = inst.operands[vex ? 2 : 1];
        auto  lane  = this->sseConvertLanes(inst, conv, this->symbolicEngine->getOperandAst(inst, src), srcLaneSize, 1);
        auto  size  = lane.first->getBitvectorSize();
        auto  node  = this->astCtxt->concat(this->astCtxt->extract(127, size, this->symbolicEngine->getOperandAst(inst, rest)), lane.first);

        this->sseWrite_s(inst, dst, node, vex, lane.second, src, &rest, comment);
      }


      void x86Semantics::af_s(triton::arch::Instruction& inst,
                              const triton::engines::symbolic::SharedSymbolicExpression& parent,
                              triton::arch::OperandWrapper& dst,
                              const triton::ast::SharedAbstractNode& op1,
                              const triton::ast::SharedAbstractNode& op2,
                              bool vol) {

        auto bvSize = dst.getBitSize();
        auto low    = vol ? 0 : dst.getLow();
        auto high   = vol ? bvSize-1 : dst.getHigh();

        /*
         * Create the semantic.
         * af = 0x10 == (0x10 & (regDst ^ op1 ^ op2))
         */
        auto node = this->astCtxt->ite(
                      this->astCtxt->equal(
                        this->astCtxt->bv(0x10, bvSize),
                        this->astCtxt->bvand(
                          this->astCtxt->bv(0x10, bvSize),
                          this->astCtxt->bvxor(
                            this->astCtxt->extract(high, low, this->astCtxt->reference(parent)),
                            this->astCtxt->bvxor(op1, op2)
                          )
                        )
                      ),
                      this->astCtxt->bv(1, 1),
                      this->astCtxt->bv(0, 1)
                    );

        /* Create the symbolic expression */
        auto expr = this->symbolicEngine->createSymbolicExpression(inst, node, this->architecture->getRegister(ID_REG_X86_AF), "Adjust flag");

        /* Spread the taint from the parent to the child */
        expr->isTainted = this->taintEngine->setTaintRegister(this->architecture->getRegister(ID_REG_X86_AF), parent->isTainted);
      }


      void x86Semantics::afAaa_s(triton::arch::Instruction& inst,
                                 const triton::engines::symbolic::SharedSymbolicExpression& parent,
                                 triton::arch::OperandWrapper& dst,
                                 const triton::ast::SharedAbstractNode& op1,
                                 const triton::ast::SharedAbstractNode& op3,
                                 bool vol) {

        auto bvSize = dst.getBitSize();

        /*
         * Create the semantic.
         * af = 1 if ((AL AND 0FH) > 9) or (AF = 1) then 0
         */
        auto node = this->astCtxt->ite(
                      this->astCtxt->lor(
                        this->astCtxt->bvugt(
                          this->astCtxt->bvand(op1, this->astCtxt->bv(0xf, bvSize)),
                          this->astCtxt->bv(9, bvSize)
                        ),
                        this->astCtxt->equal(op3, this->astCtxt->bvtrue())
                      ),
                      this->astCtxt->bv(1, 1),
                      this->astCtxt->bv(0, 1)
                    );

        /* Create the symbolic expression */
        auto expr = this->symbolicEngine->createSymbolicExpression(inst, node, this->architecture->getRegister(ID_REG_X86_AF), "Adjust flag");

        /* Spread the taint from the parent to the child */
        expr->isTainted = this->taintEngine->setTaintRegister(this->architecture->getRegister(ID_REG_X86_AF), parent->isTainted);
      }


      void x86Semantics::afNeg_s(triton::arch::Instruction& inst,
                                 const triton::engines::symbolic::SharedSymbolicExpression& parent,
                                 triton::arch::OperandWrapper& dst,
                                 const triton::ast::SharedAbstractNode& op1,
                                 bool vol) {

        auto bvSize = dst.getBitSize();
        auto low    = vol ? 0 : dst.getLow();
        auto high   = vol ? bvSize-1 : dst.getHigh();

        /*
         * Create the semantic.
         * af = 0x10 == (0x10 & (op1 ^ regDst))
         */
        auto node = this->astCtxt->ite(
                      this->astCtxt->equal(
                        this->astCtxt->bv(0x10, bvSize),
                        this->astCtxt->bvand(
                          this->astCtxt->bv(0x10, bvSize),
                          this->astCtxt->bvxor(
                            op1,
                            this->astCtxt->extract(high, low, this->astCtxt->reference(parent))
                          )
                        )
                      ),
                      this->astCtxt->bv(1, 1),
                      this->astCtxt->bv(0, 1)
                    );

        /* Create the symbolic expression */
        auto expr = this->symbolicEngine->createSymbolicExpression(inst, node, this->architecture->getRegister(ID_REG_X86_AF), "Adjust flag");

        /* Spread the taint from the parent to the child */
        expr->isTainted = this->taintEngine->setTaintRegister(this->architecture->getRegister(ID_REG_X86_AF), parent->isTainted);
      }


      void x86Semantics::cfAaa_s(triton::arch::Instruction& inst,
                                 const triton::engines::symbolic::SharedSymbolicExpression& parent,
                                 triton::arch::OperandWrapper& dst,
                                 const triton::ast::SharedAbstractNode& op1,
                                 const triton::ast::SharedAbstractNode& op3,
                                 bool vol) {

        auto bvSize = dst.getBitSize();

        /*
         * Create the semantic.
         * cf = 1 if ((AL AND 0FH) > 9) or (AF = 1) then 0
         */
        auto node = this->astCtxt->ite(
                      this->astCtxt->lor(
                        this->astCtxt->bvugt(
                          this->astCtxt->bvand(op1, this->astCtxt->bv(0xf, bvSize)),
                          this->astCtxt->bv(9, bvSize)
                        ),
                        this->astCtxt->equal(op3, this->astCtxt->bvtrue())
                      ),
                      this->astCtxt->bv(1, 1),
                      this->astCtxt->bv(0, 1)
                    );

        /* Create the symbolic expression */
        auto expr = this->symbolicEngine->createSymbolicExpression(inst, node, this->architecture->getRegister(ID_REG_X86_CF), "Carry flag");

        /* Spread the taint from the parent to the child */
        expr->isTainted = this->taintEngine->setTaintRegister(this->architecture->getRegister(ID_REG_X86_CF), parent->isTainted);
      }


      void x86Semantics::cfAdd_s(triton::arch::Instruction& inst,
                                 const triton::engines::symbolic::SharedSymbolicExpression& parent,
                                 triton::arch::OperandWrapper& dst,
                                 const triton::ast::SharedAbstractNode& op1,
                                 const triton::ast::SharedAbstractNode& op2,
                                 bool vol) {

        auto bvSize = dst.getBitSize();
        auto low    = vol ? 0 : dst.getLow();
        auto high   = vol ? bvSize-1 : dst.getHigh();

        /*
         * Create the semantic.
         * cf = MSB((op1 & op2) ^ ((op1 ^ op2 ^ parent) & (op1 ^ op2)));
         */
        auto node = this->astCtxt->extract(bvSize-1, bvSize-1,
                      this->astCtxt->bvxor(
                        this->astCtxt->bvand(op1, op2),
                        this->astCtxt->bvand(
                          this->astCtxt->bvxor(
                            this->astCtxt->bvxor(op1, op2),
                            this->astCtxt->extract(high, low, this->astCtxt->reference(parent))
                          ),
                        this->astCtxt->bvxor(op1, op2))
                      )
                    );

        /* Create the symbolic expression */
        auto expr = this->symbolicEngine->createSymbolicExpression(inst, node, this->architecture->getRegister(ID_REG_X86_CF), "Carry flag");

        /* Spread the taint from the parent to the child */
        expr->isTainted = this->taintEngine->setTaintRegister(this->architecture->getRegister(ID_REG_X86_CF), parent->isTainted);
      }


      void x86Semantics::cfBlsi_s(triton::arch::Instruction& inst,
                                  const triton::engines::symbolic::SharedSymbolicExpression& parent,
                                  triton::arch::OperandWrapper& dst,
                                  const triton::ast::SharedAbstractNode& op1,
                                  bool vol) {

        /*
         * Create the semantic.
         * cf = 0 if op1 == 0 else 1
         */
        auto node = this->astCtxt->ite(
                      this->astCtxt->equal(
                        op1,
                        this->astCtxt->bv(0, dst.getBitSize())
                      ),
                      this->astCtxt->bv(0, 1),
                      this->astCtxt->bv(1, 1)
                    );

        /* Create the symbolic expression */
        auto expr = this->symbolicEngine->createSymbolicExpression(inst, node, this->architecture->getRegister(ID_REG_X86_CF), "Carry flag");

        /* Spread the taint from the parent to the child */
        expr->isTainted = this->taintEngine->setTaintRegister(this->architecture->getRegister(ID_REG_X86_CF), parent->isTainted);
      }


      void x86Semantics::cfBlsmsk_s(triton::arch::Instruction& inst,
                                    const triton::engines::symbolic::SharedSymbolicExpression& parent,
                                    triton::arch::OperandWrapper& dst,
                                    const triton::ast::SharedAbstractNode& op1,
                                    bool vol) {

        /*
         * Create the semantic.
         * cf = 1 if op1 == 0 else 0
         */
        auto node = this->astCtxt->ite(
                      this->astCtxt->equal(
                        op1,
                        this->astCtxt->bv(0, dst.getBitSize())
                      ),
                      this->astCtxt->bv(1, 1),
                      this->astCtxt->bv(0, 1)
                    );

        /* Create the symbolic expression */
        auto expr = this->symbolicEngine->createSymbolicExpression(inst, node, this->architecture->getRegister(ID_REG_X86_CF), "Carry flag");

        /* Spread the taint from the parent to the child */
        expr->isTainted = this->taintEngine->setTaintRegister(this->architecture->getRegister(ID_REG_X86_CF), parent->isTainted);
      }


      void x86Semantics::cfBlsr_s(triton::arch::Instruction& inst,
                                  const triton::engines::symbolic::SharedSymbolicExpression& parent,
                                  triton::arch::OperandWrapper& dst,
                                  const triton::ast::SharedAbstractNode& op1,
                                  bool vol) {

        /*
         * Create the semantic.
         * cf = 1 if op1 == 0 else 0
         */
        auto node = this->astCtxt->ite(
                      this->astCtxt->equal(
                        op1,
                        this->astCtxt->bv(0, dst.getBitSize())
                      ),
                      this->astCtxt->bv(1, 1),
                      this->astCtxt->bv(0, 1)
                    );

        /* Create the symbolic expression */
        auto expr = this->symbolicEngine->createSymbolicExpression(inst, node, this->architecture->getRegister(ID_REG_X86_CF), "Carry flag");

        /* Spread the taint from the parent to the child */
        expr->isTainted = this->taintEngine->setTaintRegister(this->architecture->getRegister(ID_REG_X86_CF), parent->isTainted);
      }


      void x86Semantics::cfImul_s(triton::arch::Instruction& inst,
                                  const triton::engines::symbolic::SharedSymbolicExpression& parent,
                                  triton::arch::OperandWrapper& dst,
                                  const triton::ast::SharedAbstractNode& op1,
                                  const triton::ast::SharedAbstractNode& res,
                                  bool vol) {

        /*
         * Create the semantic.
         * cf = 0 if sx(dst) == node else 1
         */
        auto node = this->astCtxt->ite(
                      this->astCtxt->equal(
                        this->astCtxt->sx(dst.getBitSize(), op1),
                        res
                      ),
                      this->astCtxt->bv(0, 1),
                      this->astCtxt->bv(1, 1)
                    );

        /* Create the symbolic expression */
        auto expr = this->symbolicEngine->createSymbolicExpression(inst, node, this->architecture->getRegister(ID_REG_X86_CF), "Carry flag");

        /* Spread the taint from the parent to the child */
        expr->isTainted = this->taintEngine->setTaintRegister(this->architecture->getRegister(ID_REG_X86_CF), parent->isTainted);
      }


      void x86Semantics::cfLzcnt_s(triton::arch::Instruction& inst,
                                   const triton::engines::symbolic::SharedSymbolicExpression& parent,
                                   triton::arch::OperandWrapper& src,
                                   const triton::ast::SharedAbstractNode& op1,
                                   bool vol) {

        auto bvSize = src.getBitSize();
        auto low    = vol ? 0 : src.getLow();
        auto high   = vol ? bvSize-1 : src.getHigh();

        /*
         * Create the semantic.
         * cf = 0 == parent
         */
        auto node = this->astCtxt->ite(
                      this->astCtxt->equal(
                        this->astCtxt->extract(high, low, op1),
                        this->astCtxt->bv(0, bvSize)
                      ),
                      this->astCtxt->bv(1, 1),
                      this->astCtxt->bv(0, 1)
                    );

        /* Create the symbolic expression */
        auto expr = this->symbolicEngine->createSymbolicExpression(inst, node, this->architecture->getRegister(ID_REG_X86_CF), "Carry flag");

        /* Spread the taint from the parent to the child */
        expr->isTainted = this->taintEngine->setTaintRegister(this->architecture->getRegister(ID_REG_X86_CF), parent->isTainted);
      }


      void x86Semantics::cfMul_s(triton::arch::Instruction& inst,
                                 const triton::engines::symbolic::SharedSymbolicExpression& parent,
                                 triton::arch::OperandWrapper& dst,
                                 const triton::ast::SharedAbstractNode& op1,
                                 bool vol) {

        /*
         * Create the semantic.
         * cf = 0 if op1 == 0 else 1
         */
        auto node = this->astCtxt->ite(
                      this->astCtxt->equal(
                        op1,
                        this->astCtxt->bv(0, dst.getBitSize())
                      ),
                      this->astCtxt->bv(0, 1),
                      this->astCtxt->bv(1, 1)
                    );

        /* Create the symbolic expression */
        auto expr = this->symbolicEngine->createSymbolicExpression(inst, node, this->architecture->getRegister(ID_REG_X86_CF), "Carry flag");

        /* Spread the taint from the parent to the child */
        expr->isTainted = this->taintEngine->setTaintRegister(this->architecture->getRegister(ID_REG_X86_CF), parent->isTainted);
      }


      void x86Semantics::cfNeg_s(triton::arch::Instruction& inst,
                                 const triton::engines::symbolic::SharedSymbolicExpression& parent,
                                 triton::arch::OperandWrapper& dst,
                                 const triton::ast::SharedAbstractNode& op1,
                                 bool vol) {

        /*
         * Create the semantic.
         * cf = 0 if op1 == 0 else 1
         */
        auto node = this->astCtxt->ite(
                      this->astCtxt->equal(
                        op1,
                        this->astCtxt->bv(0, dst.getBitSize())
                      ),
                      this->astCtxt->bv(0, 1),
                      this->astCtxt->bv(1, 1)
                    );

        /* Create the symbolic expression */
        auto expr = this->symbolicEngine->createSymbolicExpression(inst, node, this->architecture->getRegister(ID_REG_X86_CF), "Carry flag");

        /* Spread the taint from the parent to the child */
        expr->isTainted = this->taintEngine->setTaintRegister(this->architecture->getRegister(ID_REG_X86_CF), parent->isTainted);
      }


      void x86Semantics::cfPtest_s(triton::arch::Instruction& inst,
                                   const triton::engines::symbolic::SharedSymbolicExpression& parent,
                                   triton::arch::OperandWrapper& dst,
                                   bool vol) {

        auto bvSize = dst.getBitSize();
        auto low    = vol ? 0 : dst.getLow();
        auto high   = vol ? bvSize-1 : dst.getHigh();

        /*
         * Create the semantic.
         * cf = 0 == regDst
         */
        auto node = this->astCtxt->ite(
                      this->astCtxt->equal(
                        this->astCtxt->extract(high, low, this->astCtxt->reference(parent)),
                        this->astCtxt->bv(0, bvSize)
                      ),
                      this->astCtxt->bv(1, 1),
                      this->astCtxt->bv(0, 1)
                    );

        /* Create the symbolic expression */
        auto expr = this->symbolicEngine->createSymbolicExpression(inst, node, this->architecture->getRegister(ID_REG_X86_CF), "Carry flag");

        /* Spread the taint from the parent to the child */
        expr->isTainted = this->taintEngine->setTaintRegister(this->architecture->getRegister(ID_REG_X86_CF), parent->isTainted);
      }


      void x86Semantics::cfRcl_s(triton::arch::Instruction& inst,
                                 const triton::engines::symbolic::SharedSymbolicExpression& parent,
                                 const triton::ast::SharedAbstractNode& result,
                                 const triton::ast::SharedAbstractNode& op2,
                                 bool vol) {

        auto bvSize = op2->getBitvectorSize();
        auto high   = result->getBitvectorSize() - 1;
        auto cf     = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_CF));

        auto node = this->astCtxt->ite(
                      this->astCtxt->equal(op2, this->astCtxt->bv(0, bvSize)),
                      this->symbolicEngine->getOperandAst(cf),
                      this->astCtxt->extract(high, high, result)
                    );

        /* Create the symbolic expression */
        auto expr = this->symbolicEngine->createSymbolicExpression(inst, node, cf.getConstRegister(), "Carry flag");

        if (op2->evaluate()) {
          /* Spread the taint from the parent to the child */
          expr->isTainted = this->taintEngine->setTaintRegister(cf.getConstRegister(), parent->isTainted);
        }
        else {
          inst.removeWrittenRegister(cf.getConstRegister());
        }
      }


      void x86Semantics::cfRcr_s(triton::arch::Instruction& inst,
                                 const triton::engines::symbolic::SharedSymbolicExpression& parent,
                                 triton::arch::OperandWrapper& dst,
                                 const triton::ast::SharedAbstractNode& result,
                                 const triton::ast::SharedAbstractNode& op2,
                                 bool vol) {

        auto bvSize = op2->getBitvectorSize();
        auto high   = result->getBitvectorSize() - 1;
        auto cf     = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_CF));

        auto node = this->astCtxt->ite(
                      this->astCtxt->equal(op2, this->astCtxt->bv(0, bvSize)),
                      this->symbolicEngine->getOperandAst(cf),
                      this->astCtxt->extract(high, high, result) /* yes it's should be LSB, but here it's a trick :-) */
                    );

        /* Create the symbolic expression */
        auto expr = this->symbolicEngine->createSymbolicExpression(inst, node, cf.getConstRegister(), "Carry flag");

        if (op2->evaluate()) {
          /* Spread the taint from the parent to the child */
          expr->isTainted = this->taintEngine->setTaintRegister(cf.getConstRegister(), parent->isTainted);
        }
        else {
          inst.removeWrittenRegister(cf.getConstRegister());
        }
      }


      void x86Semantics::cfRol_s(triton::arch::Instruction& inst,
                                 const triton::engines::symbolic::SharedSymbolicExpression& parent,
                                 triton::arch::OperandWrapper& dst,
                                 const triton::ast::SharedAbstractNode& op2,
                                 bool vol) {

        auto bvSize = op2->getBitvectorSize();
        auto low    = vol ? 0 : dst.getLow();
        auto cf     = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_CF));

        auto node = this->astCtxt->ite(
                      this->astCtxt->equal(op2, this->astCtxt->bv(0, bvSize)),
                      this->symbolicEngine->getOperandAst(cf),
                      this->astCtxt->extract(low, low, this->astCtxt->reference(parent))
                    );

        /* Create the symbolic expression */
        auto expr = this->symbolicEngine->createSymbolicExpression(inst, node, cf.getConstRegister(), "Carry flag");

        if (op2->evaluate()) {
          /* Spread the taint from the parent to the child */
          expr->isTainted = this->taintEngine->setTaintRegister(cf.getConstRegister(), parent->isTainted);
        }
        else {
          inst.removeWrittenRegister(cf.getConstRegister());
        }
      }


      void x86Semantics::cfRor_s(triton::arch::Instruction& inst,
                                 const triton::engines::symbolic::SharedSymbolicExpression& parent,
                                 triton::arch::OperandWrapper& dst,
                                 const triton::ast::SharedAbstractNode& op2,
                                 bool vol) {

        auto bvSize = op2->getBitvectorSize();
        auto high   = vol ? bvSize-1 : dst.getHigh();
        auto cf     = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_CF));

        auto node = this->astCtxt->ite(
                      this->astCtxt->equal(op2, this->astCtxt->bv(0, bvSize)),
                      this->symbolicEngine->getOperandAst(cf),
                      this->astCtxt->extract(high, high, this->astCtxt->reference(parent))
                    );

        /* Create the symbolic expression */
        auto expr = this->symbolicEngine->createSymbolicExpression(inst, node, cf.getConstRegister(), "Carry flag");

        if (op2->evaluate()) {
          /* Spread the taint from the parent to the child */
          expr->isTainted = this->taintEngine->setTaintRegister(cf.getConstRegister(), parent->isTainted);
        }
        else {
          inst.removeWrittenRegister(cf.getConstRegister());
        }
      }


      void x86Semantics::cfSar_s(triton::arch::Instruction& inst,
                                 const triton::engines::symbolic::SharedSymbolicExpression& parent,
                                 triton::arch::OperandWrapper& dst,
                                 const triton::ast::SharedAbstractNode& op1,
                                 const triton::ast::SharedAbstractNode& op2,
                                 bool vol) {

        auto bvSize = dst.getBitSize();
        auto cf     = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_CF));

        /*
         * Create the semantic.
         * if op2 != 0:
         *   if op2 > bvSize:
         *     cf.id = ((op1 >> (bvSize - 1)) & 1)
         *   else:
         *     cf.id = ((op1 >> (op2 - 1)) & 1)
         */
        auto node = this->astCtxt->ite(
                      this->astCtxt->equal(op2, this->astCtxt->bv(0, bvSize)),
                      this->symbolicEngine->getOperandAst(cf),
                      this->astCtxt->ite(
                        this->astCtxt->bvugt(op2, this->astCtxt->bv(bvSize, bvSize)),
                        this->astCtxt->extract(0, 0, this->astCtxt->bvlshr(op1, this->astCtxt->bvsub(this->astCtxt->bv(bvSize, bvSize), this->astCtxt->bv(1, bvSize)))),
                        this->astCtxt->extract(0, 0, this->astCtxt->bvlshr(op1, this->astCtxt->bvsub(op2, this->astCtxt->bv(1, bvSize))))
                      )
                    );

        /* Create the symbolic expression */
        auto expr = this->symbolicEngine->createSymbolicExpression(inst, node, cf.getConstRegister(), "Carry flag");

        if (op2->evaluate()) {
          /* Spread the taint from the parent to the child */
          expr->isTainted = this->taintEngine->setTaintRegister(cf.getConstRegister(), parent->isTainted);
        }
        else {
          inst.removeWrittenRegister(cf.getConstRegister());
        }
      }


      void x86Semantics::cfShl_s(triton::arch::Instruction& inst,
                                 const triton::engines::symbolic::SharedSymbolicExpression& parent,
                                 triton::arch::OperandWrapper& dst,
                                 const triton::ast::SharedAbstractNode& op1,
                                 const triton::ast::SharedAbstractNode& op2,
                                 bool vol) {

        auto bvSize = dst.getBitSize();
        auto cf     = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_CF));

        /*
         * Create the semantic.
         * cf = (op1 >> ((bvSize - op2) & 1) if op2 != 0
         */
        auto node = this->astCtxt->ite(
                      this->astCtxt->equal(op2, this->astCtxt->bv(0, bvSize)),
                      this->symbolicEngine->getOperandAst(cf),
                      this->astCtxt->extract(0, 0,
                        this->astCtxt->bvlshr(
                          op1,
                          this->astCtxt->bvsub(
                            this->astCtxt->bv(bvSize, bvSize),
                            op2
                          )
                        )
                      )
                    );

        /* Create the symbolic expression */
        auto expr = this->symbolicEngine->createSymbolicExpression(inst, node, cf.getConstRegister(), "Carry flag");

        if (op2->evaluate()) {
          /* Spread the taint from the parent to the child */
          expr->isTainted = this->taintEngine->setTaintRegister(cf.getConstRegister(), parent->isTainted);
        }
        else {
          inst.removeWrittenRegister(cf.getConstRegister());
        }
      }


      void x86Semantics::cfShld_s(triton::arch::Instruction& inst,
                                  const triton::engines::symbolic::SharedSymbolicExpression& parent,
                                  triton::arch::OperandWrapper& dst,
                                  const triton::ast::SharedAbstractNode& op1,
                                  const triton::ast::SharedAbstractNode& op2,
                                  const triton::ast::SharedAbstractNode& op3,
                                  bool vol) {

        auto bv1Size = op1->getBitvectorSize();
        auto bv2Size = op2->getBitvectorSize();
        auto bv3Size = op3->getBitvectorSize();
        auto cf      = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_CF));

        /*
         * Create the semantic.
         * cf = MSB(rol(op3, concat(op2,op1))) if op3 != 0
         */
        auto node = this->astCtxt->ite(
                      this->astCtxt->equal(op3, this->astCtxt->bv(0, bv3Size)),
                      this->symbolicEngine->getOperandAst(cf),
                      this->astCtxt->extract(
                        dst.getBitSize(), dst.getBitSize(),
                        this->astCtxt->bvrol(
                          this->astCtxt->concat(op2, op1),
                          this->astCtxt->zx(((bv1Size + bv2Size) - bv3Size), op3)
                        )
                      )
                    );

        /* Create the symbolic expression */
        auto expr = this->symbolicEngine->createSymbolicExpression(inst, node, cf.getConstRegister(), "Carry flag");

        if (op3->evaluate()) {
          /* Spread the taint from the parent to the child */
          expr->isTainted = this->taintEngine->setTaintRegister(cf.getConstRegister(), parent->isTainted);
        }
        else {
          inst.removeWrittenRegister(cf.getConstRegister());
        }
      }


      void x86Semantics::cfShr_s(triton::arch::Instruction& inst,
                                 const triton::engines::symbolic::SharedSymbolicExpression& parent,
                                 triton::arch::OperandWrapper& dst,
                                 const triton::ast::SharedAbstractNode& op1,
                                 const triton::ast::SharedAbstractNode& op2,
                                 bool vol) {

        auto bvSize = dst.getBitSize();
        auto cf     = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_CF));

        /*
         * Create the semantic.
         * cf = ((op1 >> (op2 - 1)) & 1) if op2 != 0
         */
        auto node = this->astCtxt->ite(
                      this->astCtxt->equal(op2, this->astCtxt->bv(0, bvSize)),
                      this->symbolicEngine->getOperandAst(cf),
                      this->astCtxt->extract(0, 0,
                        this->astCtxt->bvlshr(
                          op1,
                          this->astCtxt->bvsub(
                            op2,
                            this->astCtxt->bv(1, bvSize))
                        )
                      )
                    );

        /* Create the symbolic expression */
        auto expr = this->symbolicEngine->createSymbolicExpression(inst, node, cf.getConstRegister(), "Carry flag");

        if (op2->evaluate()) {
          /* Spread the taint from the parent to the child */
          expr->isTainted = this->taintEngine->setTaintRegister(cf.getConstRegister(), parent->isTainted);
        }
        else {
          inst.removeWrittenRegister(cf.getConstRegister());
        }
      }


      void x86Semantics::cfShrd_s(triton::arch::Instruction& inst,
                                  const triton::engines::symbolic::SharedSymbolicExpression& parent,
                                  triton::arch::OperandWrapper& dst,
                                  const triton::ast::SharedAbstractNode& op1,
                                  const triton::ast::SharedAbstractNode& op2,
                                  const triton::ast::SharedAbstractNode& op3,
                                  bool vol) {

        auto bvSize  = dst.getBitSize();
        auto bv1Size = op1->getBitvectorSize();
        auto bv2Size = op2->getBitvectorSize();
        auto bv3Size = op3->getBitvectorSize();
        auto cf      = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_CF));

        /*
         * Create the semantic.
         * cf = MSB(ror(op3, concat(op2,op1))) if op3 != 0
         */
        auto node = this->astCtxt->ite(
                      this->astCtxt->equal(op3, this->astCtxt->bv(0, bv3Size)),
                      this->symbolicEngine->getOperandAst(cf),
                      this->astCtxt->extract(
                        (bvSize * 2) - 1, (bvSize * 2) - 1,
                        this->astCtxt->bvror(
                          this->astCtxt->concat(op2, op1),
                          this->astCtxt->zx(((bv1Size + bv2Size) - bv3Size), op3)
                        )
                      )
                    );

        /* Create the symbolic expression */
        auto expr = this->symbolicEngine->createSymbolicExpression(inst, node, cf.getConstRegister(), "Carry flag");

        if (op3->evaluate()) {
          /* Spread the taint from the parent to the child */
          expr->isTainted = this->taintEngine->setTaintRegister(cf.getConstRegister(), parent->isTainted);
        }
        else {
          inst.removeWrittenRegister(cf.getConstRegister());
        }
      }


      void x86Semantics::cfSub_s(triton::arch::Instruction& inst,
                                 const triton::engines::symbolic::SharedSymbolicExpression& parent,
                                 triton::arch::OperandWrapper& dst,
                                 const triton::ast::SharedAbstractNode& op1,
                                 const triton::ast::SharedAbstractNode& op2,
                                 bool vol) {

        auto bvSize = dst.getBitSize();
        auto low    = vol ? 0 : dst.getLow();
        auto high   = vol ? bvSize-1 : dst.getHigh();

        /*
         * Create the semantic.
         * cf = extract(bvSize, bvSize (((op1 ^ op2 ^ res) ^ ((op1 ^ res) & (op1 ^ op2)))))
         */
        auto node = this->astCtxt->extract(bvSize-1, bvSize-1,
                      this->astCtxt->bvxor(
                        this->astCtxt->bvxor(op1, this->astCtxt->bvxor(op2, this->astCtxt->extract(high, low, this->astCtxt->reference(parent)))),
                        this->astCtxt->bvand(
                          this->astCtxt->bvxor(op1, this->astCtxt->extract(high, low, this->astCtxt->reference(parent))),
                          this->astCtxt->bvxor(op1, op2)
                        )
                      )
                    );

        /* Create the symbolic expression */
        auto expr = this->symbolicEngine->createSymbolicExpression(inst, node, this->architecture->getRegister(ID_REG_X86_CF), "Carry flag");

        /* Spread the taint from the parent to the child */
        expr->isTainted = this->taintEngine->setTaintRegister(this->architecture->getRegister(ID_REG_X86_CF), parent->isTainted);
      }


      void x86Semantics::cfTzcnt_s(triton::arch::Instruction& inst,
                                   const triton::engines::symbolic::SharedSymbolicExpression& parent,
                                   triton::arch::OperandWrapper& src,
                                   const triton::ast::SharedAbstractNode& op1,
                                   bool vol) {

        auto bvSize = src.getBitSize();
        auto low    = vol ? 0 : src.getLow();
        auto high   = vol ? bvSize-1 : src.getHigh();

        /*
         * Create the semantic.
         * cf = 0 == parent
         */
        auto node = this->astCtxt->ite(
                      this->astCtxt->equal(
                        this->astCtxt->extract(high, low, op1),
                        this->astCtxt->bv(0, bvSize)
                      ),
                      this->astCtxt->bv(1, 1),
                      this->astCtxt->bv(0, 1)
                    );

        /* Create the symbolic expression */
        auto expr = this->symbolicEngine->createSymbolicExpression(inst, node, this->architecture->getRegister(ID_REG_X86_CF), "Carry flag");

        /* Spread the taint from the parent to the child */
        expr->isTainted = this->taintEngine->setTaintRegister(this->architecture->getRegister(ID_REG_X86_CF), parent->isTainted);
      }


      void x86Semantics::ofAdd_s(triton::arch::Instruction& inst,
                                 const triton::engines::symbolic::SharedSymbolicExpression& parent,
                                 triton::arch::OperandWrapper& dst,
                                 const triton::ast::SharedAbstractNode& op1,
                                 const triton::ast::SharedAbstractNode& op2,
                                 bool vol) {

        auto bvSize = dst.getBitSize();
        auto low    = vol ? 0 : dst.getLow();
        auto high   = vol ? bvSize-1 : dst.getHigh();

        /*
         * Create the semantic.
         * of = MSB((op1 ^ ~op2) & (op1 ^ regDst))
         */
        auto node = this->astCtxt->extract(bvSize-1, bvSize-1,
                      this->astCtxt->bvand(
                        this->astCtxt->bvxor(op1, this->astCtxt->bvnot(op2)),
                        this->astCtxt->bvxor(op1, this->astCtxt->extract(high, low, this->astCtxt->reference(parent)))
                      )
                    );

        /* Create the symbolic expression */
        auto expr = this->symbolicEngine->createSymbolicExpression(inst, node, this->architecture->getRegister(ID_REG_X86_OF), "Overflow flag");

        /* Spread the taint from the parent to the child */
        expr->isTainted = this->taintEngine->setTaintRegister(this->architecture->getRegister(ID_REG_X86_OF), parent->isTainted);
      }


      void x86Semantics::ofImul_s(triton::arch::Instruction& inst,
                                  const triton::engines::symbolic::SharedSymbolicExpression& parent,
                                  triton::arch::OperandWrapper& dst,
                                  const triton::ast::SharedAbstractNode& op1,
                                  const triton::ast::SharedAbstractNode& res,
                                  bool vol) {
        /*
         * Create the semantic.
         * of = 0 if sx(dst) == node else 1
         */
        auto node = this->astCtxt->ite(
                      this->astCtxt->equal(
                        this->astCtxt->sx(dst.getBitSize(), op1),
                        res
                      ),
                      this->astCtxt->bv(0, 1),
                      this->astCtxt->bv(1, 1)
                    );

        /* Create the symbolic expression */
        auto expr = this->symbolicEngine->createSymbolicExpression(inst, node, this->architecture->getRegister(ID_REG_X86_OF), "Overflow flag");

        /* Spread the taint from the parent to the child */
        expr->isTainted = this->taintEngine->setTaintRegister(this->architecture->getRegister(ID_REG_X86_OF), parent->isTainted);
      }


      void x86Semantics::ofMul_s(triton::arch::Instruction& inst,
                                 const triton::engines::symbolic::SharedSymbolicExpression& parent,
                                 triton::arch::OperandWrapper& dst,
                                 const triton::ast::SharedAbstractNode& op1,
                                 bool vol) {

        /*
         * Create the semantic.
         * of = 0 if up == 0 else 1
         */
        auto node = this->astCtxt->ite(
                      this->astCtxt->equal(
                        op1,
                        this->astCtxt->bv(0, dst.getBitSize())
                      ),
                      this->astCtxt->bv(0, 1),
                      this->astCtxt->bv(1, 1)
                    );

        /* Create the symbolic expression */
        auto expr = this->symbolicEngine->createSymbolicExpression(inst, node, this->architecture->getRegister(ID_REG_X86_OF), "Overflow flag");

        /* Spread the taint from the parent to the child */
        expr->isTainted = this->taintEngine->setTaintRegister(this->architecture->getRegister(ID_REG_X86_OF), parent->isTainted);
      }


      void x86Semantics::ofNeg_s(triton::arch::Instruction& inst,
                                 const triton::engines::symbolic::SharedSymbolicExpression& parent,
                                 triton::arch::OperandWrapper& dst,
                                 const triton::ast::SharedAbstractNode& op1,
                                 bool vol) {

        auto bvSize = dst.getBitSize();
        auto low    = vol ? 0 : dst.getLow();
        auto high   = vol ? bvSize-1 : dst.getHigh();

        /*
         * Create the semantic.
         * of = (res & op1) >> (bvSize - 1) & 1
         */
        auto node = this->astCtxt->extract(0, 0,
                      this->astCtxt->bvlshr(
                        this->astCtxt->bvand(this->astCtxt->extract(high, low, this->astCtxt->reference(parent)), op1),
                        this->astCtxt->bvsub(this->astCtxt->bv(bvSize, bvSize), this->astCtxt->bv(1, bvSize))
                      )
                    );

        /* Create the symbolic expression */
        auto expr = this->symbolicEngine->createSymbolicExpression(inst, node, this->architecture->getRegister(ID_REG_X86_OF), "Overflow flag");

        /* Spread the taint from the parent to the child */
        expr->isTainted = this->taintEngine->setTaintRegister(this->architecture->getRegister(ID_REG_X86_OF), parent->isTainted);
      }


      void x86Semantics::ofRol_s(triton::arch::Instruction& inst,
                                 const triton::engines::symbolic::SharedSymbolicExpression& parent,
                                 triton::arch::OperandWrapper& dst,
                                 const triton::ast::SharedAbstractNode& op2,
                                 bool vol) {

        auto bvSize = dst.getBitSize();
        auto high   = vol ? bvSize-1 : dst.getHigh();
        auto cf     = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_CF));
        auto of     = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_OF));

        auto node = this->astCtxt->ite(
                      this->astCtxt->equal(this->astCtxt->zx(bvSize - op2->getBitvectorSize(), op2), this->astCtxt->bv(1, bvSize)),
                      this->astCtxt->bvxor(
                        this->astCtxt->extract(high, high, this->astCtxt->reference(parent)),
                        this->symbolicEngine->getOperandAst(inst, cf)
                      ),
                      this->symbolicEngine->getOperandAst(of)
                    );

        /* Create the symbolic expression */
        auto expr = this->symbolicEngine->createSymbolicExpression(inst, node, of.getConstRegister(), "Overflow flag");

        if (op2->evaluate()) {
          /* Spread the taint from the parent to the child */
          expr->isTainted = this->taintEngine->setTaintRegister(of.getConstRegister(), parent->isTainted);
        }
        else {
          inst.removeReadRegister(cf.getConstRegister());
          inst.removeWrittenRegister(of.getConstRegister());
        }
      }


      void x86Semantics::ofRor_s(triton::arch::Instruction& inst,
                                 const triton::engines::symbolic::SharedSymbolicExpression& parent,
                                 triton::arch::OperandWrapper& dst,
                                 const triton::ast::SharedAbstractNode& op2,
                                 bool vol) {

        auto bvSize = op2->getBitvectorSize();
        auto high   = vol ? bvSize-1 : dst.getHigh();
        auto of     = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_OF));

        auto node = this->astCtxt->ite(
                      this->astCtxt->equal(op2, this->astCtxt->bv(1, bvSize)),
                      this->astCtxt->bvxor(
                        this->astCtxt->extract(high, high, this->astCtxt->reference(parent)),
                        this->astCtxt->extract(high-1, high-1, this->astCtxt->reference(parent))
                      ),
                      this->symbolicEngine->getOperandAst(of)
                    );

        /* Create the symbolic expression */
        auto expr = this->symbolicEngine->createSymbolicExpression(inst, node, of.getConstRegister(), "Overflow flag");

        if (op2->evaluate()) {
          /* Spread the taint from the parent to the child */
          expr->isTainted = this->taintEngine->setTaintRegister(of.getConstRegister(), parent->isTainted);
        }
        else {
          inst.removeWrittenRegister(of.getConstRegister());
        }
      }


      void x86Semantics::ofRcr_s(triton::arch::Instruction& inst,
                                 const triton::engines::symbolic::SharedSymbolicExpression& parent,
                                 triton::arch::OperandWrapper& dst,
                                 const triton::ast::SharedAbstractNode& op1,
                                 const triton::ast::SharedAbstractNode& op2,
                                 bool vol) {

        auto bvSize = op2->getBitvectorSize();
        auto high   = dst.getBitSize()-1;
        auto cf     = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_CF));
        auto of     = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_OF));

        auto node = this->astCtxt->ite(
                      this->astCtxt->equal(op2, this->astCtxt->bv(1, bvSize)),
                      this->astCtxt->bvxor(
                        this->astCtxt->extract(high, high, op1),
                        this->symbolicEngine->getOperandAst(inst, cf)
                      ),
                      this->symbolicEngine->getOperandAst(of)
                    );

        /* Create the symbolic expression */
        auto expr = this->symbolicEngine->createSymbolicExpression(inst, node, of.getConstRegister(), "Overflow flag");

        if (op2->evaluate()) {
          /* Spread the taint from the parent to the child */
          expr->isTainted = this->taintEngine->setTaintRegister(of.getConstRegister(), parent->isTainted);
        }
        else {
          inst.removeReadRegister(cf.getConstRegister());
          inst.removeWrittenRegister(of.getConstRegister());
        }
      }


      void x86Semantics::ofSar_s(triton::arch::Instruction& inst,
                                 const triton::engines::symbolic::SharedSymbolicExpression& parent,
                                 triton::arch::OperandWrapper& dst,
                                 const triton::ast::SharedAbstractNode& op2,
                                 bool vol) {

        auto bvSize = dst.getBitSize();
        auto of     = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_OF));

        /*
         * Create the semantic.
         * of = 0 if op2 == 1
         */
        auto node = this->astCtxt->ite(
                      this->astCtxt->land(
                        this->astCtxt->equal(
                          /* #672 */
                          this->astCtxt->reference(parent),
                          this->astCtxt->reference(parent)
                          /* ---- */
                        ),
                        this->astCtxt->equal(
                          op2,
                          this->astCtxt->bv(1, bvSize)
                        )
                      ),
                      this->astCtxt->bv(0, 1),
                      this->symbolicEngine->getOperandAst(of)
                    );

        /* Create the symbolic expression */
        auto expr = this->symbolicEngine->createSymbolicExpression(inst, node, of.getConstRegister(), "Overflow flag");

        if (op2->evaluate()) {
          /* Spread the taint from the parent to the child */
          expr->isTainted = this->taintEngine->setTaintRegister(of.getConstRegister(), parent->isTainted);
        }
        else {
          inst.removeWrittenRegister(of.getConstRegister());
        }
      }


      void x86Semantics::ofShl_s(triton::arch::Instruction& inst,
                                 const triton::engines::symbolic::SharedSymbolicExpression& parent,
                                 triton::arch::OperandWrapper& dst,
                                 const triton::ast::SharedAbstractNode& op1,
                                 const triton::ast::SharedAbstractNode& op2,
                                 bool vol) {

        auto bvSize = dst.getBitSize();
        auto of     = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_OF));

        /*
         * Create the semantic.
         * of = ((op1 >> (bvSize - 1)) ^ (op1 >> (bvSize - 2))) & 1; if op2 == 1
         */
        auto node = this->astCtxt->ite(
                      this->astCtxt->equal(
                        op2,
                        this->astCtxt->bv(1, bvSize)),
                      this->astCtxt->extract(0, 0,
                        this->astCtxt->bvxor(
                          this->astCtxt->bvlshr(op1, this->astCtxt->bvsub(this->astCtxt->bv(bvSize, bvSize), this->astCtxt->bv(1, bvSize))),
                          this->astCtxt->bvlshr(op1, this->astCtxt->bvsub(this->astCtxt->bv(bvSize, bvSize), this->astCtxt->bv(2, bvSize)))
                        )
                      ),
                      this->symbolicEngine->getOperandAst(of)
                    );

        /* Create the symbolic expression */
        auto expr = this->symbolicEngine->createSymbolicExpression(inst, node, of.getConstRegister(), "Overflow flag");

        if (op2->evaluate()) {
          /* Spread the taint from the parent to the child */
          expr->isTainted = this->taintEngine->setTaintRegister(of.getConstRegister(), parent->isTainted);
        }
        else {
          inst.removeWrittenRegister(of.getConstRegister());
        }
      }


      void x86Semantics::ofShld_s(triton::arch::Instruction& inst,
                                  const triton::engines::symbolic::SharedSymbolicExpression& parent,
                                  triton::arch::OperandWrapper& dst,
                                  const triton::ast::SharedAbstractNode& op1,
                                  const triton::ast::SharedAbstractNode& op2,
                                  const triton::ast::SharedAbstractNode& op3,
                                  bool vol) {

        auto bvSize  = dst.getBitSize();
        auto bv1Size = op1->getBitvectorSize();
        auto bv2Size = op2->getBitvectorSize();
        auto bv3Size = op3->getBitvectorSize();
        auto of      = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_OF));

        /*
         * Create the semantic.
         * of = MSB(rol(op3, concat(op2,op1))) ^ MSB(op1); if op3 == 1
         */
        auto node = this->astCtxt->ite(
                      this->astCtxt->equal(
                        this->astCtxt->zx(bvSize - bv3Size, op3),
                        this->astCtxt->bv(1, bvSize)),
                      this->astCtxt->bvxor(
                        this->astCtxt->extract(
                          bvSize-1, bvSize-1,
                          this->astCtxt->bvrol(
                            this->astCtxt->concat(op2, op1),
                            this->astCtxt->zx(((bv1Size + bv2Size) - bv3Size), op3)
                          )
                        ),
                        this->astCtxt->extract(bvSize-1, bvSize-1, op1)
                      ),
                      this->symbolicEngine->getOperandAst(of)
                    );

        /* Create the symbolic expression */
        auto expr = this->symbolicEngine->createSymbolicExpression(inst, node, of.getConstRegister(), "Overflow flag");

        if (op3->evaluate()) {
          /* Spread the taint from the parent to the child */
          expr->isTainted = this->taintEngine->setTaintRegister(of.getConstRegister(), parent->isTainted);
        }
        else {
          inst.removeWrittenRegister(of.getConstRegister());
        }
      }


      void x86Semantics::ofShr_s(triton::arch::Instruction& inst,
                                 const triton::engines::symbolic::SharedSymbolicExpression& parent,
                                 triton::arch::OperandWrapper& dst,
                                 const triton::ast::SharedAbstractNode& op1,
                                 const triton::ast::SharedAbstractNode& op2,
                                 bool vol) {

        auto bvSize = dst.getBitSize();
        auto of     = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_OF));

        /*
         * Create the semantic.
         * of = ((op1 >> (bvSize - 1)) & 1) if op2 == 1
         */
        auto node = this->astCtxt->ite(
                      this->astCtxt->equal(
                        op2,
                        this->astCtxt->bv(1, bvSize)),
                      this->astCtxt->extract(0, 0, this->astCtxt->bvlshr(op1, this->astCtxt->bvsub(this->astCtxt->bv(bvSize, bvSize), this->astCtxt->bv(1, bvSize)))),
                      this->symbolicEngine->getOperandAst(of)
                    );

        /* Create the symbolic expression */
        auto expr = this->symbolicEngine->createSymbolicExpression(inst, node, of.getConstRegister(), "Overflow flag");

        if (op2->evaluate()) {
          /* Spread the taint from the parent to the child */
          expr->isTainted = this->taintEngine->setTaintRegister(of.getConstRegister(), parent->isTainted);
        }
        else {
          inst.removeWrittenRegister(of.getConstRegister());
        }
      }


      void x86Semantics::ofShrd_s(triton::arch::Instruction& inst,
                                  const triton::engines::symbolic::SharedSymbolicExpression& parent,
                                  triton::arch::OperandWrapper& dst,
                                  const triton::ast::SharedAbstractNode& op1,
                                  const triton::ast::SharedAbstractNode& op2,
                                  const triton::ast::SharedAbstractNode& op3,
                                  bool vol) {

        auto bvSize  = dst.getBitSize();
        auto bv1Size = op1->getBitvectorSize();
        auto bv2Size = op2->getBitvectorSize();
        auto bv3Size = op3->getBitvectorSize();
        auto of      = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_OF));

        /*
         * Create the semantic.
         * of = MSB(ror(op3, concat(op2,op1))) ^ MSB(op1); if op3 == 1
         */
        auto node = this->astCtxt->ite(
                      this->astCtxt->equal(
                        this->astCtxt->zx(bvSize - op3->getBitvectorSize(), op3),
                        this->astCtxt->bv(1, bvSize)),
                      this->astCtxt->bvxor(
                        this->astCtxt->extract(
                          bvSize - 1, bvSize - 1,
                          this->astCtxt->bvror(
                            this->astCtxt->concat(op2, op1),
                            this->astCtxt->zx(((bv1Size + bv2Size) - bv3Size), op3)
                          )
                        ),
                        this->astCtxt->extract(dst.getBitSize()-1, dst.getBitSize()-1, op1)
                      ),
                      this->symbolicEngine->getOperandAst(of)
                    );

        /* Create the symbolic expression */
        auto expr = this->symbolicEngine->createSymbolicExpression(inst, node, of.getConstRegister(), "Overflow flag");

        if (op3->evaluate()) {
          /* Spread the taint from the parent to the child */
          expr->isTainted = this->taintEngine->setTaintRegister(of.getConstRegister(), parent->isTainted);
        }
        else {
          inst.removeWrittenRegister(of.getConstRegister());
        }
      }


      void x86Semantics::ofSub_s(triton::arch::Instruction& inst,
                                 const triton::engines::symbolic::SharedSymbolicExpression& parent,
                                 triton::arch::OperandWrapper& dst,
                                 const triton::ast::SharedAbstractNode& op1,
                                 const triton::ast::SharedAbstractNode& op2,
                                 bool vol) {

        auto bvSize = dst.getBitSize();
        auto low    = vol ? 0 : dst.getLow();
        auto high   = vol ? bvSize-1 : dst.getHigh();

        /*
         * Create the semantic.
         * of = high:bool((op1 ^ op2) & (op1 ^ regDst))
         */
        auto node = this->astCtxt->extract(bvSize-1, bvSize-1,
                      this->astCtxt->bvand(
                        this->astCtxt->bvxor(op1, op2),
                        this->astCtxt->bvxor(op1, this->astCtxt->extract(high, low, this->astCtxt->reference(parent)))
                      )
                    );

        /* Create the symbolic expression */
        auto expr = this->symbolicEngine->createSymbolicExpression(inst, node, this->architecture->getRegister(ID_REG_X86_OF), "Overflow flag");

        /* Spread the taint from the parent to the child */
        expr->isTainted = this->taintEngine->setTaintRegister(this->architecture->getRegister(ID_REG_X86_OF), parent->isTainted);
      }


      void x86Semantics::pf_s(triton::arch::Instruction& inst,
                              const triton::engines::symbolic::SharedSymbolicExpression& parent,
                              triton::arch::OperandWrapper& dst,
                              bool vol) {

        auto low    = vol ? 0 : dst.getLow();
        auto high   = vol ? triton::bitsize::byte-1 : !low ? triton::bitsize::byte-1 : triton::bitsize::word-1;

        /*
         * Create the semantics.
         *
         * pf is set to one if there is an even number of bit set to 1 in the least
         * significant byte of the result.
         */
        auto ref  = this->astCtxt->reference(parent);
        auto node = this->astCtxt->bv(1, 1);
        for (triton::uint32 counter = low; counter <= high; counter++) {
          node = this->astCtxt->bvxor(node, this->astCtxt->extract(counter, counter, ref));
        }

        /* Create the symbolic expression */
        auto expr = this->symbolicEngine->createSymbolicExpression(inst, node, this->architecture->getRegister(ID_REG_X86_PF), "Parity flag");

        /* Spread the taint from the parent to the child */
        expr->isTainted = this->taintEngine->setTaintRegister(this->architecture->getRegister(ID_REG_X86_PF), parent->isTainted);
      }


      void x86Semantics::pfShl_s(triton::arch::Instruction& inst,
                                 const triton::engines::symbolic::SharedSymbolicExpression& parent,
                                 triton::arch::OperandWrapper& dst,
                                 const triton::ast::SharedAbstractNode& op2,
                                 bool vol) {

        auto bvSize = dst.getBitSize();
        auto low    = vol ? 0 : dst.getLow();
        auto high   = vol ? triton::bitsize::byte-1 : !low ? triton::bitsize::byte-1 : triton::bitsize::word-1;
        auto pf     = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_PF));

        /*
         * Create the semantics.
         * pf if op2 != 0
         */
        auto ref   = this->astCtxt->reference(parent);
        auto node1 = this->astCtxt->bv(1, 1);
        for (triton::uint32 counter = low; counter <= high; counter++) {
          node1 = this->astCtxt->bvxor(node1, this->astCtxt->extract(counter, counter, ref));
        }

        auto node2 = this->astCtxt->ite(
                       this->astCtxt->equal(this->astCtxt->zx(bvSize - op2->getBitvectorSize(), op2), this->astCtxt->bv(0, bvSize)),
                       this->symbolicEngine->getOperandAst(pf),
                       node1
                     );

        /* Create the symbolic expression */
        auto expr = this->symbolicEngine->createSymbolicExpression(inst, node2, pf.getConstRegister(), "Parity flag");

        if (op2->evaluate()) {
          /* Spread the taint from the parent to the child */
          expr->isTainted = this->taintEngine->setTaintRegister(pf.getConstRegister(), parent->isTainted);
        }
        else {
          inst.removeWrittenRegister(pf.getConstRegister());
        }
      }


      void x86Semantics::sf_s(triton::arch::Instruction& inst,
                              const triton::engines::symbolic::SharedSymbolicExpression& parent,
                              triton::arch::OperandWrapper& dst,
                              bool vol) {

        auto bvSize = dst.getBitSize();
        auto high   = vol ? bvSize-1 : dst.getHigh();

        /*
         * Create the semantic.
         * sf = high:bool(regDst)
         */
        auto node = this->astCtxt->extract(high, high, this->astCtxt->reference(parent));

        /* Create the symbolic expression */
        auto expr = this->symbolicEngine->createSymbolicExpression(inst, node, this->architecture->getRegister(ID_REG_X86_SF), "Sign flag");

        /* Spread the taint from the parent to the child */
        expr->isTainted = this->taintEngine->setTaintRegister(this->architecture->getRegister(ID_REG_X86_SF), parent->isTainted);
      }


      void x86Semantics::sfShl_s(triton::arch::Instruction& inst,
                                 const triton::engines::symbolic::SharedSymbolicExpression& parent,
                                 triton::arch::OperandWrapper& dst,
                                 const triton::ast::SharedAbstractNode& op2,
                                 bool vol) {

        auto bvSize = dst.getBitSize();
        auto high   = vol ? bvSize-1 : dst.getHigh();
        auto sf     = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_SF));

        /*
         * Create the semantic.
         * sf if op2 != 0
         */
        auto node = this->astCtxt->ite(
                      this->astCtxt->equal(op2, this->astCtxt->bv(0, bvSize)),
                      this->symbolicEngine->getOperandAst(sf),
                      this->astCtxt->extract(high, high, this->astCtxt->reference(parent))
                    );

        /* Create the symbolic expression */
        auto expr = this->symbolicEngine->createSymbolicExpression(inst, node, sf.getConstRegister(), "Sign flag");

        if (op2->evaluate()) {
          /* Spread the taint from the parent to the child */
          expr->isTainted = this->taintEngine->setTaintRegister(sf.getConstRegister(), parent->isTainted);
        }
        else {
          inst.removeWrittenRegister(sf.getConstRegister());
        }
      }


      void x86Semantics::sfShld_s(triton::arch::Instruction& inst,
                                  const triton::engines::symbolic::SharedSymbolicExpression& parent,
                                  triton::arch::OperandWrapper& dst,
                                  const triton::ast::SharedAbstractNode& op1,
                                  const triton::ast::SharedAbstractNode& op2,
                                  const triton::ast::SharedAbstractNode& op3,
                                  bool vol) {

        auto bvSize  = dst.getBitSize();
        auto bv1Size = op1->getBitvectorSize();
        auto bv2Size = op2->getBitvectorSize();
        auto bv3Size = op3->getBitvectorSize();
        auto sf      = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_SF));

        /*
         * Create the semantic.
         * MSB(rol(op3, concat(op2,op1))) if op3 != 0
         */
        auto node = this->astCtxt->ite(
                      this->astCtxt->equal(op3, this->astCtxt->bv(0, bv3Size)),
                      this->symbolicEngine->getOperandAst(sf),
                      this->astCtxt->extract(
                        bvSize-1, bvSize-1,
                        this->astCtxt->bvrol(
                          this->astCtxt->concat(op2, op1),
                          this->astCtxt->zx(((bv1Size + bv2Size) - bv3Size), op3)
                        )
                      )
                    );

        /* Create the symbolic expression */
        auto expr = this->symbolicEngine->createSymbolicExpression(inst, node, sf.getConstRegister(), "Sign flag");

        if (op3->evaluate()) {
          /* Spread the taint from the parent to the child */
          expr->isTainted = this->taintEngine->setTaintRegister(sf.getConstRegister(), parent->isTainted);
        }
        else {
          inst.removeWrittenRegister(sf.getConstRegister());
        }
      }


      void x86Semantics::sfShrd_s(triton::arch::Instruction& inst,
                                  const triton::engines::symbolic::SharedSymbolicExpression& parent,
                                  triton::arch::OperandWrapper& dst,
                                  const triton::ast::SharedAbstractNode& op1,
                                  const triton::ast::SharedAbstractNode& op2,
                                  const triton::ast::SharedAbstractNode& op3,
                                  bool vol) {

        auto bvSize  = dst.getBitSize();
        auto bv1Size = op1->getBitvectorSize();
        auto bv2Size = op2->getBitvectorSize();
        auto bv3Size = op3->getBitvectorSize();
        auto sf      = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_SF));

        /*
         * Create the semantic.
         * MSB(ror(op3, concat(op2,op1))) if op3 != 0
         */
        auto node = this->astCtxt->ite(
                      this->astCtxt->equal(op3, this->astCtxt->bv(0, bv3Size)),
                      this->symbolicEngine->getOperandAst(sf),
                      this->astCtxt->extract(
                        bvSize - 1, bvSize - 1,
                        this->astCtxt->bvror(
                          this->astCtxt->concat(op2, op1),
                          this->astCtxt->zx(((bv1Size + bv2Size) - bv3Size), op3)
                        )
                      )
                    );

        /* Create the symbolic expression */
        auto expr = this->symbolicEngine->createSymbolicExpression(inst, node, sf.getConstRegister(), "Sign flag");

        if (op3->evaluate()) {
          /* Spread the taint from the parent to the child */
          expr->isTainted = this->taintEngine->setTaintRegister(sf.getConstRegister(), parent->isTainted);
        }
        else {
          inst.removeWrittenRegister(sf.getConstRegister());
        }
      }


      void x86Semantics::zf_s(triton::arch::Instruction& inst,
                              const triton::engines::symbolic::SharedSymbolicExpression& parent,
                              triton::arch::OperandWrapper& dst,
                              bool vol) {

        auto bvSize = dst.getBitSize();
        auto low    = vol ? 0 : dst.getLow();
        auto high   = vol ? bvSize-1 : dst.getHigh();

        /*
         * Create the semantic.
         * zf = 0 == regDst
         */
        auto node = this->astCtxt->ite(
                      this->astCtxt->equal(
                        this->astCtxt->extract(high, low, this->astCtxt->reference(parent)),
                        this->astCtxt->bv(0, bvSize)
                      ),
                      this->astCtxt->bv(1, 1),
                      this->astCtxt->bv(0, 1)
                    );

        /* Create the symbolic expression */
        auto expr = this->symbolicEngine->createSymbolicExpression(inst, node, this->architecture->getRegister(ID_REG_X86_ZF), "Zero flag");

        /* Spread the taint from the parent to the child */
        expr->isTainted = this->taintEngine->setTaintRegister(this->architecture->getRegister(ID_REG_X86_ZF), parent->isTainted);
      }


      void x86Semantics::zfBsf_s(triton::arch::Instruction& inst,
                                 const triton::engines::symbolic::SharedSymbolicExpression& parent,
                                 triton::arch::OperandWrapper& src,
                                 const triton::ast::SharedAbstractNode& op2,
                                 bool vol) {

        /*
         * Create the semantic.
         * zf = 1 if op2 == 0 else 0
         */
        auto node = this->astCtxt->ite(
                      this->astCtxt->equal(op2, this->astCtxt->bv(0, src.getBitSize())),
                      this->astCtxt->bvtrue(),
                      this->astCtxt->bvfalse()
                    );

        /* Create the symbolic expression */
        auto expr = this->symbolicEngine->createSymbolicExpression(inst, node, this->architecture->getRegister(ID_REG_X86_ZF), "Zero flag");

        /* Spread the taint from the parent to the child */
        expr->isTainted = this->taintEngine->setTaintRegister(this->architecture->getRegister(ID_REG_X86_ZF), parent->isTainted);
      }


      void x86Semantics::zfShl_s(triton::arch::Instruction& inst,
                                 const triton::engines::symbolic::SharedSymbolicExpression& parent,
                                 triton::arch::OperandWrapper& dst,
                                 const triton::ast::SharedAbstractNode& op2,
                                 bool vol) {

        auto bvSize = dst.getBitSize();
        auto low    = vol ? 0 : dst.getLow();
        auto high   = vol ? bvSize-1 : dst.getHigh();
        auto zf     = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_ZF));

        /*
         * Create the semantic.
         * zf if op2 != 0
         */
        auto node = this->astCtxt->ite(
                      this->astCtxt->equal(this->astCtxt->zx(bvSize - op2->getBitvectorSize(), op2), this->astCtxt->bv(0, bvSize)),
                      this->symbolicEngine->getOperandAst(zf),
                      this->astCtxt->ite(
                        this->astCtxt->equal(
                          this->astCtxt->extract(high, low, this->astCtxt->reference(parent)),
                          this->astCtxt->bv(0, bvSize)
                        ),
                        this->astCtxt->bv(1, 1),
                        this->astCtxt->bv(0, 1)
                      )
                    );

        /* Create the symbolic expression */
        auto expr = this->symbolicEngine->createSymbolicExpression(inst, node, zf.getConstRegister(), "Zero flag");

        if (op2->evaluate()) {
          /* Spread the taint from the parent to the child */
          expr->isTainted = this->taintEngine->setTaintRegister(zf.getConstRegister(), parent->isTainted);
        }
        else {
          inst.removeWrittenRegister(zf.getConstRegister());
        }
      }


      void x86Semantics::aaa_s(triton::arch::Instruction& inst) {
        auto  src1   = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_AL));
        auto  src2   = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_AH));
        auto  src3   = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_AF));
        auto  dst    = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_AX));
        auto  dsttmp = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_AL));

        /* Create symbolic operands */
        auto op1 = this->symbolicEngine->getOperandAst(inst, src1);
        auto op2 = this->symbolicEngine->getOperandAst(inst, src2);
        auto op3 = this->symbolicEngine->getOperandAst(inst, src3);

        /* Create the semantics */
        auto node = this->astCtxt->ite(
                      // if
                      this->astCtxt->lor(
                        this->astCtxt->bvugt(
                          this->astCtxt->bvand(op1, this->astCtxt->bv(0xf, src1.getBitSize())),
                          this->astCtxt->bv(9, src1.getBitSize())
                        ),
                        this->astCtxt->equal(op3, this->astCtxt->bvtrue())
                      ),
                      // then
                      this->astCtxt->concat(
                        this->astCtxt->bvadd(op2, this->astCtxt->bv(1, src2.getBitSize())),
                        this->astCtxt->bvand(
                          this->astCtxt->bvadd(op1, this->astCtxt->bv(6, src1.getBitSize())),
                          this->astCtxt->bv(0xf, src1.getBitSize())
                        )
                      ),
                      // else
                      this->astCtxt->concat(
                        op2,
                        this->astCtxt->bvand(op1, this->astCtxt->bv(0xf, src1.getBitSize()))
                      )
                    );

        /* Create symbolic expression */
        auto expr = this->symbolicEngine->createSymbolicExpression(inst, node, dst, "AAA operation");

        /* Spread taint */
        expr->isTainted = this->taintEngine->taintUnion(dst, dst);

        /* Update symbolic flags */
        this->afAaa_s(inst, expr, dsttmp, op1, op3);
        this->cfAaa_s(inst, expr, dsttmp, op1, op3);

        /* Tag undefined flags */
        this->undefined_s(inst, this->architecture->getRegister(ID_REG_X86_OF));
        this->undefined_s(inst, this->architecture->getRegister(ID_REG_X86_PF));
        this->undefined_s(inst, this->architecture->getRegister(ID_REG_X86_SF));
        this->undefined_s(inst, this->architecture->getRegister(ID_REG_X86_ZF));

        /* Update the symbolic control flow */
        this->controlFlow_s(inst);
      }


      void x86Semantics::aad_s(triton::arch::Instruction& inst) {
        auto  src1   = triton::arch::OperandWrapper(triton::arch::Immediate(0x0a, triton::size::byte)); /* D5 0A */
        auto  src2   = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_AL));
        auto  src3   = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_AH));
        auto  dst    = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_AX));
        auto  dsttmp = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_AL));

        /* D5 ib */
        if (inst.operands.size() == 1)
          src1 = inst.operands[0];

        /* Create symbolic operands */
        auto op1 = this->symbolicEngine->getOperandAst(inst, src1);
        auto op2 = this->symbolicEngine->getOperandAst(inst, src2);
        auto op3 = this->symbolicEngine->getOperandAst(inst, src3);

        /* Create the semantics */
        auto node = this->astCtxt->zx(
                      triton::bitsize::byte,
                      this->astCtxt->bvadd(
                        op2,
                        this->astCtxt->bvmul(op3, op1)
                      )
                    );

        /* Create symbolic expression */
        auto expr = this->symbolicEngine->createSymbolicExpression(inst, node, dst, "AAD operation");

        /* Spread taint */
        expr->isTainted = this->taintEngine->taintUnion(dst, dst);

        /* Update symbolic flags */
        this->pf_s(inst, expr, dsttmp);
        this->sf_s(inst, expr, dsttmp);
        this->zf_s(inst, expr, dsttmp);

        /* Tag undefined flags */
        this->undefined_s(inst, this->architecture->getRegister(ID_REG_X86_AF));
        this->undefined_s(inst, this->architecture->getRegister(ID_REG_X86_CF));
        this->undefined_s(inst, this->architecture->getRegister(ID_REG_X86_OF));

        /* Update the symbolic control flow */
        this->controlFlow_s(inst);
      }


      void x86Semantics::aam_s(triton::arch::Instruction& inst) {
        auto  src1   = triton::arch::OperandWrapper(triton::arch::Immediate(0x0a, triton::size::byte)); /* D4 0A */
        auto  src2   = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_AL));
        auto  dst    = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_AX));
        auto  dsttmp = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_AL));

        /* D4 ib */
        if (inst.operands.size() == 1)
          src1 = inst.operands[0];

        /* Create symbolic operands */
        auto op1 = this->symbolicEngine->getOperandAst(inst, src1);
        auto op2 = this->symbolicEngine->getOperandAst(inst, src2);

        /* Create the semantics */
        auto node = this->astCtxt->concat(
                      this->astCtxt->bvudiv(op2, op1),
                      this->astCtxt->bvurem(op2, op1)
                    );

        /* Create symbolic expression */
        auto expr = this->symbolicEngine->createSymbolicExpression(inst, node, dst, "AAM operation");

        /* Spread taint */
        expr->isTainted = this->taintEngine->taintUnion(dst, dst);

        /* Update symbolic flags */
        this->pf_s(inst, expr, dsttmp);
        this->sf_s(inst, expr, dsttmp);
        this->zf_s(inst, expr, dsttmp);

        /* Tag undefined flags */
        this->undefined_s(inst, this->architecture->getRegister(ID_REG_X86_AF));
        this->undefined_s(inst, this->architecture->getRegister(ID_REG_X86_CF));
        this->undefined_s(inst, this->architecture->getRegister(ID_REG_X86_OF));

        /* Update the symbolic control flow */
        this->controlFlow_s(inst);
      }


      void x86Semantics::aas_s(triton::arch::Instruction& inst) {
        auto  src1   = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_AL));
        auto  src2   = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_AH));
        auto  src3   = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_AF));
        auto  dst    = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_AX));
        auto  dsttmp = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_AL));

        /* Create symbolic operands */
        auto op1 = this->symbolicEngine->getOperandAst(inst, src1);
        auto op2 = this->symbolicEngine->getOperandAst(inst, src2);
        auto op3 = this->symbolicEngine->getOperandAst(inst, src3);

        /* Create the semantics */
        auto node = this->astCtxt->ite(
                      // if
                      this->astCtxt->lor(
                        this->astCtxt->bvugt(
                          this->astCtxt->bvand(op1, this->astCtxt->bv(0xf, src1.getBitSize())),
                          this->astCtxt->bv(9, src1.getBitSize())
                        ),
                        this->astCtxt->equal(op3, this->astCtxt->bvtrue())
                      ),
                      // then
                      this->astCtxt->concat(
                        this->astCtxt->bvsub(op2, this->astCtxt->bv(1, src2.getBitSize())),
                        this->astCtxt->bvand(
                          this->astCtxt->bvsub(op1, this->astCtxt->bv(6, src1.getBitSize())),
                          this->astCtxt->bv(0xf, src1.getBitSize())
                        )
                      ),
                      // else
                      this->astCtxt->concat(
                        op2,
                        this->astCtxt->bvand(op1, this->astCtxt->bv(0xf, src1.getBitSize()))
                      )
                    );

        /* Create symbolic expression */
        auto expr = this->symbolicEngine->createSymbolicExpression(inst, node, dst, "AAS operation");

        /* Spread taint */
        expr->isTainted = this->taintEngine->taintUnion(dst, dst);

        /* Update symbolic flags */
        this->afAaa_s(inst, expr, dsttmp, op1, op3);
        this->cfAaa_s(inst, expr, dsttmp, op1, op3);

        /* Tag undefined flags */
        this->undefined_s(inst, this->architecture->getRegister(ID_REG_X86_OF));
        this->undefined_s(inst, this->architecture->getRegister(ID_REG_X86_PF));
        this->undefined_s(inst, this->architecture->getRegister(ID_REG_X86_SF));
        this->undefined_s(inst, this->architecture->getRegister(ID_REG_X86_ZF));

        /* Update the symbolic control flow */
        this->controlFlow_s(inst);
      }


      void x86Semantics::adc_s(triton::arch::Instruction& inst) {
        auto& dst = inst.operands[0];
        auto& src = inst.operands[1];
        auto  cf  = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_CF));

        /* Create symbolic operands */
        auto op1 = this->symbolicEngine->getOperandAst(inst, dst);
        auto op2 = this->symbolicEngine->getOperandAst(inst, src);
        auto op3 = this->symbolicEngine->getOperandAst(inst, cf);

        /* Create the semantics */
        auto node = this->astCtxt->bvadd(this->astCtxt->bvadd(op1, op2), this->astCtxt->zx(dst.getBitSize()-1, op3));

        /* Create symbolic expression */
        auto expr = this->symbolicEngine->createSymbolicExpression(inst, node, dst, "ADC operation");

        /* Spread taint */
        expr->isTainted = this->taintEngine->taintUnion(dst, src);
        expr->isTainted = this->taintEngine->taintUnion(dst, cf);

        /* Update symbolic flags */
        this->af_s(inst, expr, dst, op1, op2);
        this->cfAdd_s(inst, expr, dst, op1, op2);
        this->ofAdd_s(inst, expr, dst, op1, op2);
        this->pf_s(inst, expr, dst);
        this->sf_s(inst, expr, dst);
        this->zf_s(inst, expr, dst);

        /* Update the symbolic control flow */
        this->controlFlow_s(inst);
      }


      void x86Semantics::adcx_s(triton::arch::Instruction& inst) {
        auto& dst = inst.operands[0];
        auto& src = inst.operands[1];
        auto  cf  = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_CF));

        /* Create symbolic operands */
        auto op1 = this->symbolicEngine->getOperandAst(inst, dst);
        auto op2 = this->symbolicEngine->getOperandAst(inst, src);
        auto op3 = this->symbolicEngine->getOperandAst(inst, cf);

        /* Create the semantics */
        auto node = this->astCtxt->bvadd(this->astCtxt->bvadd(op1, op2), this->astCtxt->zx(dst.getBitSize()-1, op3));

        /* Create symbolic expression */
        auto expr = this->symbolicEngine->createSymbolicExpression(inst, node, dst, "ADCX operation");

        /* Spread taint */
        expr->isTainted = this->taintEngine->taintUnion(dst, src);
        expr->isTainted = this->taintEngine->taintUnion(dst, cf);

        /* Update symbolic flags */
        this->cfAdd_s(inst, expr, dst, op1, op2);

        /* Update the symbolic control flow */
        this->controlFlow_s(inst);
      }


      void x86Semantics::add_s(triton::arch::Instruction& inst) {
        auto& dst = inst.operands[0];
        auto& src = inst.operands[1];

        /* Create symbolic operands */
        auto op1 = this->symbolicEngine->getOperandAst(inst, dst);
        auto op2 = this->symbolicEngine->getOperandAst(inst, src);

        /* Create the semantics */
        auto node = this->astCtxt->bvadd(op1, op2);

        /* Create symbolic expression */
        auto expr = this->symbolicEngine->createSymbolicExpression(inst, node, dst, "ADD operation");

        /* Spread taint */
        expr->isTainted = this->taintEngine->taintUnion(dst, src);

        /* Update symbolic flags */
        this->af_s(inst, expr, dst, op1, op2);
        this->cfAdd_s(inst, expr, dst, op1, op2);
        this->ofAdd_s(inst, expr, dst, op1, op2);
        this->pf_s(inst, expr, dst);
        this->sf_s(inst, expr, dst);
        this->zf_s(inst, expr, dst);

        /* Update the symbolic control flow */
        this->controlFlow_s(inst);
      }


      void x86Semantics::adox_s(triton::arch::Instruction& inst) {
        auto& dst    = inst.operands[0];
        auto& src    = inst.operands[1];
        auto  of     = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_OF));
        auto  bvSize = dst.getBitSize();

        /* Create symbolic operands */
        auto op1 = this->symbolicEngine->getOperandAst(inst, dst);
        auto op2 = this->symbolicEngine->getOperandAst(inst, src);
        auto op3 = this->symbolicEngine->getOperandAst(inst, of);

        /* Create the semantics */
        auto node = this->astCtxt->bvadd(this->astCtxt->bvadd(op1, op2), this->astCtxt->zx(bvSize-1, op3));

        /* Create symbolic expression */
        auto expr = this->symbolicEngine->createSymbolicExpression(inst, node, dst, "ADOX operation");

        /* Spread taint */
        expr->isTainted = this->taintEngine->taintUnion(dst, src);
        expr->isTainted = this->taintEngine->taintUnion(dst, of);

        /*
         * Update symbolic flags: OF receives the unsigned carry out, as CF does for ADCX.
         * of = MSB((op1 & op2) ^ ((op1 ^ op2 ^ result) & (op1 ^ op2)))
         */
        auto ofNode = this->astCtxt->extract(bvSize-1, bvSize-1,
                        this->astCtxt->bvxor(
                          this->astCtxt->bvand(op1, op2),
                          this->astCtxt->bvand(
                            this->astCtxt->bvxor(
                              this->astCtxt->bvxor(op1, op2),
                              this->astCtxt->extract(dst.getHigh(), dst.getLow(), this->astCtxt->reference(expr))
                            ),
                            this->astCtxt->bvxor(op1, op2)
                          )
                        )
                      );
        auto ofExpr = this->symbolicEngine->createSymbolicExpression(inst, ofNode, this->architecture->getRegister(ID_REG_X86_OF), "Overflow flag");
        ofExpr->isTainted = this->taintEngine->setTaintRegister(this->architecture->getRegister(ID_REG_X86_OF), expr->isTainted);

        /* Update the symbolic control flow */
        this->controlFlow_s(inst);
      }


      void x86Semantics::and_s(triton::arch::Instruction& inst) {
        auto& dst = inst.operands[0];
        auto& src = inst.operands[1];

        /* Create symbolic operands */
        auto op1 = this->symbolicEngine->getOperandAst(inst, dst);
        auto op2 = this->symbolicEngine->getOperandAst(inst, src);

        /* Create the semantics */
        auto node = this->astCtxt->bvand(op1, op2);

        /* Create symbolic expression */
        auto expr = this->symbolicEngine->createSymbolicExpression(inst, node, dst, "AND operation");

        /* Spread taint */
        expr->isTainted = this->taintEngine->taintUnion(dst, src);

        /* Update symbolic flags */
        this->clearFlag_s(inst, this->architecture->getRegister(ID_REG_X86_CF), "Clears carry flag");
        this->clearFlag_s(inst, this->architecture->getRegister(ID_REG_X86_OF), "Clears overflow flag");
        this->pf_s(inst, expr, dst);
        this->sf_s(inst, expr, dst);
        this->zf_s(inst, expr, dst);

        /* Tag undefined flags */
        this->undefined_s(inst, this->architecture->getRegister(ID_REG_X86_AF));

        /* Update the symbolic control flow */
        this->controlFlow_s(inst);
      }


      void x86Semantics::andn_s(triton::arch::Instruction& inst) {
        auto& dst  = inst.operands[0];
        auto& src1 = inst.operands[1];
        auto& src2 = inst.operands[2];

        /* Create symbolic operands */
        auto op2 = this->symbolicEngine->getOperandAst(inst, src1);
        auto op3 = this->symbolicEngine->getOperandAst(inst, src2);

        /* Create the semantics */
        auto node = this->astCtxt->bvand(this->astCtxt->bvnot(op2), op3);

        /* Create symbolic expression */
        auto expr = this->symbolicEngine->createSymbolicExpression(inst, node, dst, "ANDN operation");

        /* Spread taint */
        expr->isTainted  = this->taintEngine->taintAssignment(dst, src1);
        expr->isTainted |= this->taintEngine->taintUnion(dst, src2);

        this->clearFlag_s(inst, this->architecture->getRegister(ID_REG_X86_CF), "Clears carry flag");
        this->clearFlag_s(inst, this->architecture->getRegister(ID_REG_X86_OF), "Clears overflow flag");
        this->sf_s(inst, expr, dst);
        this->zf_s(inst, expr, dst);

        /* Update the symbolic control flow */
        this->controlFlow_s(inst);
      }


      void x86Semantics::andnpd_s(triton::arch::Instruction& inst) {
        auto& dst = inst.operands[0];
        auto& src = inst.operands[1];

        /* Create symbolic operands */
        auto op1 = this->symbolicEngine->getOperandAst(inst, dst);
        auto op2 = this->symbolicEngine->getOperandAst(inst, src);

        /* Create the semantics */
        auto node = this->astCtxt->bvand(this->astCtxt->bvnot(op1), op2);

        /* Create symbolic expression */
        auto expr = this->symbolicEngine->createSymbolicExpression(inst, node, dst, "ANDNPD operation");

        /* Spread taint */
        expr->isTainted = this->taintEngine->taintUnion(dst, src);

        /* Update the symbolic control flow */
        this->controlFlow_s(inst);
      }


      void x86Semantics::andnps_s(triton::arch::Instruction& inst) {
        auto& dst = inst.operands[0];
        auto& src = inst.operands[1];

        /* Create symbolic operands */
        auto op1 = this->symbolicEngine->getOperandAst(inst, dst);
        auto op2 = this->symbolicEngine->getOperandAst(inst, src);

        /* Create the semantics */
        auto node = this->astCtxt->bvand(this->astCtxt->bvnot(op1), op2);

        /* Create symbolic expression */
        auto expr = this->symbolicEngine->createSymbolicExpression(inst, node, dst, "ANDNPS operation");

        /* Spread taint */
        expr->isTainted = this->taintEngine->taintUnion(dst, src);

        /* Update the symbolic control flow */
        this->controlFlow_s(inst);
      }


      void x86Semantics::andpd_s(triton::arch::Instruction& inst) {
        auto& dst = inst.operands[0];
        auto& src = inst.operands[1];

        /* Create symbolic operands */
        auto op1 = this->symbolicEngine->getOperandAst(inst, dst);
        auto op2 = this->symbolicEngine->getOperandAst(inst, src);

        /* Create the semantics */
        auto node = this->astCtxt->bvand(op1, op2);

        /* Create symbolic expression */
        auto expr = this->symbolicEngine->createSymbolicExpression(inst, node, dst, "ANDPD operation");

        /* Spread taint */
        expr->isTainted = this->taintEngine->taintUnion(dst, src);

        /* Update the symbolic control flow */
        this->controlFlow_s(inst);
      }


      void x86Semantics::andps_s(triton::arch::Instruction& inst) {
        auto& dst = inst.operands[0];
        auto& src = inst.operands[1];

        /* Create symbolic operands */
        auto op1 = this->symbolicEngine->getOperandAst(inst, dst);
        auto op2 = this->symbolicEngine->getOperandAst(inst, src);

        /* Create the semantics */
        auto node = this->astCtxt->bvand(op1, op2);

        /* Create symbolic expression */
        auto expr = this->symbolicEngine->createSymbolicExpression(inst, node, dst, "ANDPS operation");

        /* Spread taint */
        expr->isTainted = this->taintEngine->taintUnion(dst, src);

        /* Update the symbolic control flow */
        this->controlFlow_s(inst);
      }


      void x86Semantics::bextr_s(triton::arch::Instruction& inst) {
        auto& dst  = inst.operands[0];
        auto& src1 = inst.operands[1];
        auto& src2 = inst.operands[2];

        /* Create symbolic operands */
        auto op1 = this->symbolicEngine->getOperandAst(inst, src1);
        auto op2 = this->symbolicEngine->getOperandAst(inst, src2);

        /* Create the semantics */
        auto node = this->astCtxt->bvand(
                      this->astCtxt->bvlshr(
                        op1,
                        this->astCtxt->zx(src1.getBitSize() - triton::bitsize::byte, this->astCtxt->extract(7, 0, op2))
                      ),
                      this->astCtxt->bvsub(
                        this->astCtxt->bvshl(
                          this->astCtxt->bv(1, src1.getBitSize()),
                          this->astCtxt->zx(src1.getBitSize() - triton::bitsize::byte, this->astCtxt->extract(15, 8, op2))
                        ),
                        this->astCtxt->bv(1, src1.getBitSize())
                      )
                    );

        /* Create symbolic expression */
        auto expr = this->symbolicEngine->createSymbolicExpression(inst, node, dst, "BEXTR operation");

        /* Spread taint */
        expr->isTainted  = this->taintEngine->taintAssignment(dst, src1);
        expr->isTainted |= this->taintEngine->taintUnion(dst, src2);

        /* Update symbolic flags */
        this->clearFlag_s(inst, this->architecture->getRegister(ID_REG_X86_CF), "Clears carry flag");
        this->clearFlag_s(inst, this->architecture->getRegister(ID_REG_X86_OF), "Clears overflow flag");
        this->zf_s(inst, expr, dst);

        /* Update the symbolic control flow */
        this->controlFlow_s(inst);
      }


      void x86Semantics::blsi_s(triton::arch::Instruction& inst) {
        auto& dst = inst.operands[0];
        auto& src = inst.operands[1];

        /* Create symbolic operands */
        auto op1 = this->symbolicEngine->getOperandAst(inst, src);

        /* Create the semantics */
        auto node = this->astCtxt->bvand(this->astCtxt->bvneg(op1), op1);

        /* Create symbolic expression */
        auto expr = this->symbolicEngine->createSymbolicExpression(inst, node, dst, "BLSI operation");

        /* Spread taint */
        expr->isTainted = this->taintEngine->taintAssignment(dst, src);

        /* Update symbolic flags */
        this->cfBlsi_s(inst, expr, src, op1);
        this->clearFlag_s(inst, this->architecture->getRegister(ID_REG_X86_OF), "Clears overflow flag");
        this->sf_s(inst, expr, dst);
        this->zf_s(inst, expr, dst);

        /* Update the symbolic control flow */
        this->controlFlow_s(inst);
      }


      void x86Semantics::blsmsk_s(triton::arch::Instruction& inst) {
        auto& dst = inst.operands[0];
        auto& src = inst.operands[1];

        /* Create symbolic operands */
        auto op1 = this->symbolicEngine->getOperandAst(inst, src);

        /* Create the semantics */
        auto node = this->astCtxt->bvxor(
                      this->astCtxt->bvsub(op1, this->astCtxt->bv(1, src.getBitSize())),
                      op1
                    );

        /* Create symbolic expression */
        auto expr = this->symbolicEngine->createSymbolicExpression(inst, node, dst, "BLSMSK operation");

        /* Spread taint */
        expr->isTainted = this->taintEngine->taintAssignment(dst, src);

        /* Update symbolic flags */
        this->cfBlsmsk_s(inst, expr, src, op1);
        this->clearFlag_s(inst, this->architecture->getRegister(ID_REG_X86_OF), "Clears overflow flag");
        this->sf_s(inst, expr, dst);
        this->clearFlag_s(inst, this->architecture->getRegister(ID_REG_X86_ZF), "Clears zero flag");

        /* Update the symbolic control flow */
        this->controlFlow_s(inst);
      }


      void x86Semantics::blsr_s(triton::arch::Instruction& inst) {
        auto& dst = inst.operands[0];
        auto& src = inst.operands[1];

        /* Create symbolic operands */
        auto op1 = this->symbolicEngine->getOperandAst(inst, src);

        /* Create the semantics */
        auto node = this->astCtxt->bvand(
                      this->astCtxt->bvsub(op1, this->astCtxt->bv(1, src.getBitSize())),
                      op1
                    );

        /* Create symbolic expression */
        auto expr = this->symbolicEngine->createSymbolicExpression(inst, node, dst, "BLSR operation");

        /* Spread taint */
        expr->isTainted = this->taintEngine->taintAssignment(dst, src);

        /* Update symbolic flags */
        this->cfBlsr_s(inst, expr, src, op1);
        this->clearFlag_s(inst, this->architecture->getRegister(ID_REG_X86_OF), "Clears overflow flag");
        this->sf_s(inst, expr, dst);
        this->zf_s(inst, expr, dst);

        /* Update the symbolic control flow */
        this->controlFlow_s(inst);
      }


      void x86Semantics::bsf_s(triton::arch::Instruction& inst) {
        auto& dst     = inst.operands[0];
        auto& src     = inst.operands[1];
        auto  bvSize1 = dst.getBitSize();
        auto  bvSize2 = src.getBitSize();

        /* Create symbolic operands */
        auto op1 = this->symbolicEngine->getOperandAst(inst, dst);
        auto op2 = this->symbolicEngine->getOperandAst(inst, src);

        /* Create the semantics */
        triton::ast::SharedAbstractNode node = nullptr;
        switch (src.getSize()) {
          case triton::size::byte:
            node = this->astCtxt->ite(
                     this->astCtxt->equal(op2, this->astCtxt->bv(0, bvSize2)), /* Apply BSF only if op2 != 0 */
                     op1,
                     this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(0, 0, op2), this->astCtxt->bvtrue()), this->astCtxt->bv(0, bvSize1),
                     this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(1, 1, op2), this->astCtxt->bvtrue()), this->astCtxt->bv(1, bvSize1),
                     this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(2, 2, op2), this->astCtxt->bvtrue()), this->astCtxt->bv(2, bvSize1),
                     this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(3, 3, op2), this->astCtxt->bvtrue()), this->astCtxt->bv(3, bvSize1),
                     this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(4, 4, op2), this->astCtxt->bvtrue()), this->astCtxt->bv(4, bvSize1),
                     this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(5, 5, op2), this->astCtxt->bvtrue()), this->astCtxt->bv(5, bvSize1),
                     this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(6, 6, op2), this->astCtxt->bvtrue()), this->astCtxt->bv(6, bvSize1),
                     this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(7, 7, op2), this->astCtxt->bvtrue()), this->astCtxt->bv(7, bvSize1),
                     this->astCtxt->bv(0, bvSize1)
                     ))))))))
                   );
            break;
          case triton::size::word:
            node = this->astCtxt->ite(
                     this->astCtxt->equal(op2, this->astCtxt->bv(0, bvSize2)), /* Apply BSF only if op2 != 0 */
                     op1,
                     this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(0, 0, op2), this->astCtxt->bvtrue()), this->astCtxt->bv(0, bvSize1),
                     this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(1, 1, op2), this->astCtxt->bvtrue()), this->astCtxt->bv(1, bvSize1),
                     this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(2, 2, op2), this->astCtxt->bvtrue()), this->astCtxt->bv(2, bvSize1),
                     this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(3, 3, op2), this->astCtxt->bvtrue()), this->astCtxt->bv(3, bvSize1),
                     this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(4, 4, op2), this->astCtxt->bvtrue()), this->astCtxt->bv(4, bvSize1),
                     this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(5, 5, op2), this->astCtxt->bvtrue()), this->astCtxt->bv(5, bvSize1),
                     this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(6, 6, op2), this->astCtxt->bvtrue()), this->astCtxt->bv(6, bvSize1),
                     this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(7, 7, op2), this->astCtxt->bvtrue()), this->astCtxt->bv(7, bvSize1),
                     this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(8, 8, op2), this->astCtxt->bvtrue()), this->astCtxt->bv(8, bvSize1),
                     this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(9, 9, op2), this->astCtxt->bvtrue()), this->astCtxt->bv(9, bvSize1),
                     this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(10, 10, op2), this->astCtxt->bvtrue()), this->astCtxt->bv(10, bvSize1),
                     this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(11, 11, op2), this->astCtxt->bvtrue()), this->astCtxt->bv(11, bvSize1),
                     this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(12, 12, op2), this->astCtxt->bvtrue()), this->astCtxt->bv(12, bvSize1),
                     this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(13, 13, op2), this->astCtxt->bvtrue()), this->astCtxt->bv(13, bvSize1),
                     this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(14, 14, op2), this->astCtxt->bvtrue()), this->astCtxt->bv(14, bvSize1),
                     this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(15, 15, op2), this->astCtxt->bvtrue()), this->astCtxt->bv(15, bvSize1),
                     this->astCtxt->bv(0, bvSize1)
                     ))))))))))))))))
                   );
            break;
          case triton::size::dword:
            node = this->astCtxt->ite(
                     this->astCtxt->equal(op2, this->astCtxt->bv(0, bvSize2)), /* Apply BSF only if op2 != 0 */
                     op1,
                     this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(0, 0, op2), this->astCtxt->bvtrue()), this->astCtxt->bv(0, bvSize1),
                     this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(1, 1, op2), this->astCtxt->bvtrue()), this->astCtxt->bv(1, bvSize1),
                     this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(2, 2, op2), this->astCtxt->bvtrue()), this->astCtxt->bv(2, bvSize1),
                     this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(3, 3, op2), this->astCtxt->bvtrue()), this->astCtxt->bv(3, bvSize1),
                     this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(4, 4, op2), this->astCtxt->bvtrue()), this->astCtxt->bv(4, bvSize1),
                     this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(5, 5, op2), this->astCtxt->bvtrue()), this->astCtxt->bv(5, bvSize1),
                     this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(6, 6, op2), this->astCtxt->bvtrue()), this->astCtxt->bv(6, bvSize1),
                     this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(7, 7, op2), this->astCtxt->bvtrue()), this->astCtxt->bv(7, bvSize1),
                     this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(8, 8, op2), this->astCtxt->bvtrue()), this->astCtxt->bv(8, bvSize1),
                     this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(9, 9, op2), this->astCtxt->bvtrue()), this->astCtxt->bv(9, bvSize1),
                     this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(10, 10, op2), this->astCtxt->bvtrue()), this->astCtxt->bv(10, bvSize1),
                     this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(11, 11, op2), this->astCtxt->bvtrue()), this->astCtxt->bv(11, bvSize1),
                     this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(12, 12, op2), this->astCtxt->bvtrue()), this->astCtxt->bv(12, bvSize1),
                     this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(13, 13, op2), this->astCtxt->bvtrue()), this->astCtxt->bv(13, bvSize1),
                     this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(14, 14, op2), this->astCtxt->bvtrue()), this->astCtxt->bv(14, bvSize1),
                     this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(15, 15, op2), this->astCtxt->bvtrue()), this->astCtxt->bv(15, bvSize1),
                     this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(16, 16, op2), this->astCtxt->bvtrue()), this->astCtxt->bv(16, bvSize1),
                     this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(17, 17, op2), this->astCtxt->bvtrue()), this->astCtxt->bv(17, bvSize1),
                     this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(18, 18, op2), this->astCtxt->bvtrue()), this->astCtxt->bv(18, bvSize1),
                     this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(19, 19, op2), this->astCtxt->bvtrue()), this->astCtxt->bv(19, bvSize1),
                     this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(20, 20, op2), this->astCtxt->bvtrue()), this->astCtxt->bv(20, bvSize1),
                     this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(21, 21, op2), this->astCtxt->bvtrue()), this->astCtxt->bv(21, bvSize1),
                     this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(22, 22, op2), this->astCtxt->bvtrue()), this->astCtxt->bv(22, bvSize1),
                     this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(23, 23, op2), this->astCtxt->bvtrue()), this->astCtxt->bv(23, bvSize1),
                     this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(24, 24, op2), this->astCtxt->bvtrue()), this->astCtxt->bv(24, bvSize1),
                     this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(25, 25, op2), this->astCtxt->bvtrue()), this->astCtxt->bv(25, bvSize1),
                     this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(26, 26, op2), this->astCtxt->bvtrue()), this->astCtxt->bv(26, bvSize1),
                     this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(27, 27, op2), this->astCtxt->bvtrue()), this->astCtxt->bv(27, bvSize1),
                     this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(28, 28, op2), this->astCtxt->bvtrue()), this->astCtxt->bv(28, bvSize1),
                     this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(29, 29, op2), this->astCtxt->bvtrue()), this->astCtxt->bv(29, bvSize1),
                     this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(30, 30, op2), this->astCtxt->bvtrue()), this->astCtxt->bv(30, bvSize1),
                     this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(31, 31, op2), this->astCtxt->bvtrue()), this->astCtxt->bv(31, bvSize1),
                     this->astCtxt->bv(0, bvSize1)
                     ))))))))))))))))))))))))))))))))
                   );
            break;
          case triton::size::qword:
            node = this->astCtxt->ite(
                     this->astCtxt->equal(op2, this->astCtxt->bv(0, bvSize2)), /* Apply BSF only if op2 != 0 */
                     op1,
                     this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(0, 0, op2), this->astCtxt->bvtrue()), this->astCtxt->bv(0, bvSize1),
                     this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(1, 1, op2), this->astCtxt->bvtrue()), this->astCtxt->bv(1, bvSize1),
                     this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(2, 2, op2), this->astCtxt->bvtrue()), this->astCtxt->bv(2, bvSize1),
                     this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(3, 3, op2), this->astCtxt->bvtrue()), this->astCtxt->bv(3, bvSize1),
                     this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(4, 4, op2), this->astCtxt->bvtrue()), this->astCtxt->bv(4, bvSize1),
                     this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(5, 5, op2), this->astCtxt->bvtrue()), this->astCtxt->bv(5, bvSize1),
                     this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(6, 6, op2), this->astCtxt->bvtrue()), this->astCtxt->bv(6, bvSize1),
                     this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(7, 7, op2), this->astCtxt->bvtrue()), this->astCtxt->bv(7, bvSize1),
                     this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(8, 8, op2), this->astCtxt->bvtrue()), this->astCtxt->bv(8, bvSize1),
                     this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(9, 9, op2), this->astCtxt->bvtrue()), this->astCtxt->bv(9, bvSize1),
                     this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(10, 10, op2), this->astCtxt->bvtrue()), this->astCtxt->bv(10, bvSize1),
                     this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(11, 11, op2), this->astCtxt->bvtrue()), this->astCtxt->bv(11, bvSize1),
                     this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(12, 12, op2), this->astCtxt->bvtrue()), this->astCtxt->bv(12, bvSize1),
                     this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(13, 13, op2), this->astCtxt->bvtrue()), this->astCtxt->bv(13, bvSize1),
                     this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(14, 14, op2), this->astCtxt->bvtrue()), this->astCtxt->bv(14, bvSize1),
                     this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(15, 15, op2), this->astCtxt->bvtrue()), this->astCtxt->bv(15, bvSize1),
                     this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(16, 16, op2), this->astCtxt->bvtrue()), this->astCtxt->bv(16, bvSize1),
                     this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(17, 17, op2), this->astCtxt->bvtrue()), this->astCtxt->bv(17, bvSize1),
                     this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(18, 18, op2), this->astCtxt->bvtrue()), this->astCtxt->bv(18, bvSize1),
                     this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(19, 19, op2), this->astCtxt->bvtrue()), this->astCtxt->bv(19, bvSize1),
                     this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(20, 20, op2), this->astCtxt->bvtrue()), this->astCtxt->bv(20, bvSize1),
                     this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(21, 21, op2), this->astCtxt->bvtrue()), this->astCtxt->bv(21, bvSize1),
                     this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(22, 22, op2), this->astCtxt->bvtrue()), this->astCtxt->bv(22, bvSize1),
                     this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(23, 23, op2), this->astCtxt->bvtrue()), this->astCtxt->bv(23, bvSize1),
                     this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(24, 24, op2), this->astCtxt->bvtrue()), this->astCtxt->bv(24, bvSize1),
                     this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(25, 25, op2), this->astCtxt->bvtrue()), this->astCtxt->bv(25, bvSize1),
                     this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(26, 26, op2), this->astCtxt->bvtrue()), this->astCtxt->bv(26, bvSize1),
                     this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(27, 27, op2), this->astCtxt->bvtrue()), this->astCtxt->bv(27, bvSize1),
                     this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(28, 28, op2), this->astCtxt->bvtrue()), this->astCtxt->bv(28, bvSize1),
                     this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(29, 29, op2), this->astCtxt->bvtrue()), this->astCtxt->bv(29, bvSize1),
                     this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(30, 30, op2), this->astCtxt->bvtrue()), this->astCtxt->bv(30, bvSize1),
                     this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(31, 31, op2), this->astCtxt->bvtrue()), this->astCtxt->bv(31, bvSize1),
                     this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(32, 32, op2), this->astCtxt->bvtrue()), this->astCtxt->bv(32, bvSize1),
                     this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(33, 33, op2), this->astCtxt->bvtrue()), this->astCtxt->bv(33, bvSize1),
                     this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(34, 34, op2), this->astCtxt->bvtrue()), this->astCtxt->bv(34, bvSize1),
                     this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(35, 35, op2), this->astCtxt->bvtrue()), this->astCtxt->bv(35, bvSize1),
                     this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(36, 36, op2), this->astCtxt->bvtrue()), this->astCtxt->bv(36, bvSize1),
                     this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(37, 37, op2), this->astCtxt->bvtrue()), this->astCtxt->bv(37, bvSize1),
                     this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(38, 38, op2), this->astCtxt->bvtrue()), this->astCtxt->bv(38, bvSize1),
                     this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(39, 39, op2), this->astCtxt->bvtrue()), this->astCtxt->bv(39, bvSize1),
                     this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(40, 40, op2), this->astCtxt->bvtrue()), this->astCtxt->bv(40, bvSize1),
                     this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(41, 41, op2), this->astCtxt->bvtrue()), this->astCtxt->bv(41, bvSize1),
                     this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(42, 42, op2), this->astCtxt->bvtrue()), this->astCtxt->bv(42, bvSize1),
                     this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(43, 43, op2), this->astCtxt->bvtrue()), this->astCtxt->bv(43, bvSize1),
                     this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(44, 44, op2), this->astCtxt->bvtrue()), this->astCtxt->bv(44, bvSize1),
                     this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(45, 45, op2), this->astCtxt->bvtrue()), this->astCtxt->bv(45, bvSize1),
                     this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(46, 46, op2), this->astCtxt->bvtrue()), this->astCtxt->bv(46, bvSize1),
                     this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(47, 47, op2), this->astCtxt->bvtrue()), this->astCtxt->bv(47, bvSize1),
                     this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(48, 48, op2), this->astCtxt->bvtrue()), this->astCtxt->bv(48, bvSize1),
                     this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(49, 49, op2), this->astCtxt->bvtrue()), this->astCtxt->bv(49, bvSize1),
                     this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(50, 50, op2), this->astCtxt->bvtrue()), this->astCtxt->bv(50, bvSize1),
                     this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(51, 51, op2), this->astCtxt->bvtrue()), this->astCtxt->bv(51, bvSize1),
                     this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(52, 52, op2), this->astCtxt->bvtrue()), this->astCtxt->bv(52, bvSize1),
                     this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(53, 53, op2), this->astCtxt->bvtrue()), this->astCtxt->bv(53, bvSize1),
                     this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(54, 54, op2), this->astCtxt->bvtrue()), this->astCtxt->bv(54, bvSize1),
                     this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(55, 55, op2), this->astCtxt->bvtrue()), this->astCtxt->bv(55, bvSize1),
                     this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(56, 56, op2), this->astCtxt->bvtrue()), this->astCtxt->bv(56, bvSize1),
                     this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(57, 57, op2), this->astCtxt->bvtrue()), this->astCtxt->bv(57, bvSize1),
                     this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(58, 58, op2), this->astCtxt->bvtrue()), this->astCtxt->bv(58, bvSize1),
                     this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(59, 59, op2), this->astCtxt->bvtrue()), this->astCtxt->bv(59, bvSize1),
                     this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(60, 60, op2), this->astCtxt->bvtrue()), this->astCtxt->bv(60, bvSize1),
                     this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(61, 61, op2), this->astCtxt->bvtrue()), this->astCtxt->bv(61, bvSize1),
                     this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(62, 62, op2), this->astCtxt->bvtrue()), this->astCtxt->bv(62, bvSize1),
                     this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(63, 63, op2), this->astCtxt->bvtrue()), this->astCtxt->bv(63, bvSize1),
                     this->astCtxt->bv(0, bvSize1)
                     ))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
                   );
            break;
          default:
            throw triton::exceptions::Semantics("x86Semantics::bsf_s(): Invalid operand size.");
        }

        /* Create symbolic expression */
        auto expr = this->symbolicEngine->createSymbolicExpression(inst, node, dst, "BSF operation");

        /* Spread taint */
        expr->isTainted = this->taintEngine->taintAssignment(dst, src);

        /* Update symbolic flags */
        this->zfBsf_s(inst, expr, src, op2);

        /* Tag undefined flags */
        this->undefined_s(inst, this->architecture->getRegister(ID_REG_X86_AF));
        this->undefined_s(inst, this->architecture->getRegister(ID_REG_X86_CF));
        this->undefined_s(inst, this->architecture->getRegister(ID_REG_X86_OF));
        this->undefined_s(inst, this->architecture->getRegister(ID_REG_X86_PF));
        this->undefined_s(inst, this->architecture->getRegister(ID_REG_X86_SF));

        /* Update the symbolic control flow */
        this->controlFlow_s(inst);
      }


      void x86Semantics::bsr_s(triton::arch::Instruction& inst) {
        auto& dst     = inst.operands[0];
        auto& src     = inst.operands[1];
        auto  bvSize1 = dst.getBitSize();
        auto  bvSize2 = src.getBitSize();

        /* Create symbolic operands */
        auto op1 = this->symbolicEngine->getOperandAst(inst, dst);
        auto op2 = this->symbolicEngine->getOperandAst(inst, src);

        /* Create the semantics */
        triton::ast::SharedAbstractNode node = nullptr;
        switch (src.getSize()) {
          case triton::size::byte:
            node = this->astCtxt->ite(
                     this->astCtxt->equal(op2, this->astCtxt->bv(0, bvSize2)), /* Apply BSR only if op2 != 0 */
                     op1,
                     this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(7, 7, op2), this->astCtxt->bvtrue()), this->astCtxt->bv(7, bvSize1),
                     this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(6, 6, op2), this->astCtxt->bvtrue()), this->astCtxt->bv(6, bvSize1),
                     this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(5, 5, op2), this->astCtxt->bvtrue()), this->astCtxt->bv(5, bvSize1),
                     this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(4, 4, op2), this->astCtxt->bvtrue()), this->astCtxt->bv(4, bvSize1),
                     this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(3, 3, op2), this->astCtxt->bvtrue()), this->astCtxt->bv(3, bvSize1),
                     this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(2, 2, op2), this->astCtxt->bvtrue()), this->astCtxt->bv(2, bvSize1),
                     this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(1, 1, op2), this->astCtxt->bvtrue()), this->astCtxt->bv(1, bvSize1),
                     this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(0, 0, op2), this->astCtxt->bvtrue()), this->astCtxt->bv(0, bvSize1),
                     this->astCtxt->bv(0, bvSize1)
                     ))))))))
                   );
            break;
          case triton::size::word:
            node = this->astCtxt->ite(
                     this->astCtxt->equal(op2, this->astCtxt->bv(0, bvSize2)), /* Apply BSR only if op2 != 0 */
                     op1,
                     this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(15, 15, op2), this->astCtxt->bvtrue()), this->astCtxt->bv(15, bvSize1),
                     this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(14, 14, op2), this->astCtxt->bvtrue()), this->astCtxt->bv(14, bvSize1),
                     this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(13, 13, op2), this->astCtxt->bvtrue()), this->astCtxt->bv(13, bvSize1),
                     this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(12, 12, op2), this->astCtxt->bvtrue()), this->astCtxt->bv(12, bvSize1),
                     this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(11, 11, op2), this->astCtxt->bvtrue()), this->astCtxt->bv(11, bvSize1),
                     this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(10, 10, op2), this->astCtxt->bvtrue()), this->astCtxt->bv(10, bvSize1),
                     this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(9, 9, op2), this->astCtxt->bvtrue()), this->astCtxt->bv(9, bvSize1),
                     this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(8, 8, op2), this->astCtxt->bvtrue()), this->astCtxt->bv(8, bvSize1),
                     this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(7, 7, op2), this->astCtxt->bvtrue()), this->astCtxt->bv(7, bvSize1),
                     this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(6, 6, op2), this->astCtxt->bvtrue()), this->astCtxt->bv(6, bvSize1),
                     this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(5, 5, op2), this->astCtxt->bvtrue()), this->astCtxt->bv(5, bvSize1),
                     this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(4, 4, op2), this->astCtxt->bvtrue()), this->astCtxt->bv(4, bvSize1),
                     this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(3, 3, op2), this->astCtxt->bvtrue()), this->astCtxt->bv(3, bvSize1),
                     this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(2, 2, op2), this->astCtxt->bvtrue()), this->astCtxt->bv(2, bvSize1),
                     this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(1, 1, op2), this->astCtxt->bvtrue()), this->astCtxt->bv(1, bvSize1),
                     this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(0, 0, op2), this->astCtxt->bvtrue()), this->astCtxt->bv(0, bvSize1),
                     this->astCtxt->bv(0, bvSize1)
                     ))))))))))))))))
                   );
            break;
          case triton::size::dword:
            node = this->astCtxt->ite(
                     this->astCtxt->equal(op2, this->astCtxt->bv(0, bvSize2)), /* Apply BSR only if op2 != 0 */
                     op1,
                     this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(31, 31, op2), this->astCtxt->bvtrue()), this->astCtxt->bv(31, bvSize1),
                     this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(30, 30, op2), this->astCtxt->bvtrue()), this->astCtxt->bv(30, bvSize1),
                     this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(29, 29, op2), this->astCtxt->bvtrue()), this->astCtxt->bv(29, bvSize1),
                     this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(28, 28, op2), this->astCtxt->bvtrue()), this->astCtxt->bv(28, bvSize1),
                     this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(27, 27, op2), this->astCtxt->bvtrue()), this->astCtxt->bv(27, bvSize1),
                     this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(26, 26, op2), this->astCtxt->bvtrue()), this->astCtxt->bv(26, bvSize1),
                     this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(25, 25, op2), this->astCtxt->bvtrue()), this->astCtxt->bv(25, bvSize1),
                     this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(24, 24, op2), this->astCtxt->bvtrue()), this->astCtxt->bv(24, bvSize1),
                     this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(23, 23, op2), this->astCtxt->bvtrue()), this->astCtxt->bv(23, bvSize1),
                     this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(22, 22, op2), this->astCtxt->bvtrue()), this->astCtxt->bv(22, bvSize1),
                     this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(21, 21, op2), this->astCtxt->bvtrue()), this->astCtxt->bv(21, bvSize1),
                     this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(20, 20, op2), this->astCtxt->bvtrue()), this->astCtxt->bv(20, bvSize1),
                     this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(19, 19, op2), this->astCtxt->bvtrue()), this->astCtxt->bv(19, bvSize1),
                     this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(18, 18, op2), this->astCtxt->bvtrue()), this->astCtxt->bv(18, bvSize1),
                     this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(17, 17, op2), this->astCtxt->bvtrue()), this->astCtxt->bv(17, bvSize1),
                     this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(16, 16, op2), this->astCtxt->bvtrue()), this->astCtxt->bv(16, bvSize1),
                     this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(15, 15, op2), this->astCtxt->bvtrue()), this->astCtxt->bv(15, bvSize1),
                     this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(14, 14, op2), this->astCtxt->bvtrue()), this->astCtxt->bv(14, bvSize1),
                     this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(13, 13, op2), this->astCtxt->bvtrue()), this->astCtxt->bv(13, bvSize1),
                     this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(12, 12, op2), this->astCtxt->bvtrue()), this->astCtxt->bv(12, bvSize1),
                     this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(11, 11, op2), this->astCtxt->bvtrue()), this->astCtxt->bv(11, bvSize1),
                     this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(10, 10, op2), this->astCtxt->bvtrue()), this->astCtxt->bv(10, bvSize1),
                     this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(9, 9, op2), this->astCtxt->bvtrue()), this->astCtxt->bv(9, bvSize1),
                     this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(8, 8, op2), this->astCtxt->bvtrue()), this->astCtxt->bv(8, bvSize1),
                     this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(7, 7, op2), this->astCtxt->bvtrue()), this->astCtxt->bv(7, bvSize1),
                     this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(6, 6, op2), this->astCtxt->bvtrue()), this->astCtxt->bv(6, bvSize1),
                     this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(5, 5, op2), this->astCtxt->bvtrue()), this->astCtxt->bv(5, bvSize1),
                     this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(4, 4, op2), this->astCtxt->bvtrue()), this->astCtxt->bv(4, bvSize1),
                     this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(3, 3, op2), this->astCtxt->bvtrue()), this->astCtxt->bv(3, bvSize1),
                     this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(2, 2, op2), this->astCtxt->bvtrue()), this->astCtxt->bv(2, bvSize1),
                     this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(1, 1, op2), this->astCtxt->bvtrue()), this->astCtxt->bv(1, bvSize1),
                     this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(0, 0, op2), this->astCtxt->bvtrue()), this->astCtxt->bv(0, bvSize1),
                     this->astCtxt->bv(0, bvSize1)
                     ))))))))))))))))))))))))))))))))
                   );
            break;
          case triton::size::qword:
            node = this->astCtxt->ite(
                     this->astCtxt->equal(op2, this->astCtxt->bv(0, bvSize2)), /* Apply BSR only if op2 != 0 */
                     op1,
                     this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(63, 63, op2), this->astCtxt->bvtrue()), this->astCtxt->bv(63, bvSize1),
                     this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(62, 62, op2), this->astCtxt->bvtrue()), this->astCtxt->bv(62, bvSize1),
                     this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(61, 61, op2), this->astCtxt->bvtrue()), this->astCtxt->bv(61, bvSize1),
                     this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(60, 60, op2), this->astCtxt->bvtrue()), this->astCtxt->bv(60, bvSize1),
                     this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(59, 59, op2), this->astCtxt->bvtrue()), this->astCtxt->bv(59, bvSize1),
                     this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(58, 58, op2), this->astCtxt->bvtrue()), this->astCtxt->bv(58, bvSize1),
                     this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(57, 57, op2), this->astCtxt->bvtrue()), this->astCtxt->bv(57, bvSize1),
                     this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(56, 56, op2), this->astCtxt->bvtrue()), this->astCtxt->bv(56, bvSize1),
                     this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(55, 55, op2), this->astCtxt->bvtrue()), this->astCtxt->bv(55, bvSize1),
                     this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(54, 54, op2), this->astCtxt->bvtrue()), this->astCtxt->bv(54, bvSize1),
                     this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(53, 53, op2), this->astCtxt->bvtrue()), this->astCtxt->bv(53, bvSize1),
                     this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(52, 52, op2), this->astCtxt->bvtrue()), this->astCtxt->bv(52, bvSize1),
                     this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(51, 51, op2), this->astCtxt->bvtrue()), this->astCtxt->bv(51, bvSize1),
                     this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(50, 50, op2), this->astCtxt->bvtrue()), this->astCtxt->bv(50, bvSize1),
                     this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(49, 49, op2), this->astCtxt->bvtrue()), this->astCtxt->bv(49, bvSize1),
                     this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(48, 48, op2), this->astCtxt->bvtrue()), this->astCtxt->bv(48, bvSize1),
                     this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(47, 47, op2), this->astCtxt->bvtrue()), this->astCtxt->bv(47, bvSize1),
                     this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(46, 46, op2), this->astCtxt->bvtrue()), this->astCtxt->bv(46, bvSize1),
                     this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(45, 45, op2), this->astCtxt->bvtrue()), this->astCtxt->bv(45, bvSize1),
                     this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(44, 44, op2), this->astCtxt->bvtrue()), this->astCtxt->bv(44, bvSize1),
                     this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(43, 43, op2), this->astCtxt->bvtrue()), this->astCtxt->bv(43, bvSize1),
                     this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(42, 42, op2), this->astCtxt->bvtrue()), this->astCtxt->bv(42, bvSize1),
                     this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(41, 41, op2), this->astCtxt->bvtrue()), this->astCtxt->bv(41, bvSize1),
                     this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(40, 40, op2), this->astCtxt->bvtrue()), this->astCtxt->bv(40, bvSize1),
                     this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(39, 39, op2), this->astCtxt->bvtrue()), this->astCtxt->bv(39, bvSize1),
                     this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(38, 38, op2), this->astCtxt->bvtrue()), this->astCtxt->bv(38, bvSize1),
                     this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(37, 37, op2), this->astCtxt->bvtrue()), this->astCtxt->bv(37, bvSize1),
                     this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(36, 36, op2), this->astCtxt->bvtrue()), this->astCtxt->bv(36, bvSize1),
                     this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(35, 35, op2), this->astCtxt->bvtrue()), this->astCtxt->bv(35, bvSize1),
                     this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(34, 34, op2), this->astCtxt->bvtrue()), this->astCtxt->bv(34, bvSize1),
                     this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(33, 33, op2), this->astCtxt->bvtrue()), this->astCtxt->bv(33, bvSize1),
                     this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(32, 32, op2), this->astCtxt->bvtrue()), this->astCtxt->bv(32, bvSize1),
                     this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(31, 31, op2), this->astCtxt->bvtrue()), this->astCtxt->bv(31, bvSize1),
                     this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(30, 30, op2), this->astCtxt->bvtrue()), this->astCtxt->bv(30, bvSize1),
                     this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(29, 29, op2), this->astCtxt->bvtrue()), this->astCtxt->bv(29, bvSize1),
                     this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(28, 28, op2), this->astCtxt->bvtrue()), this->astCtxt->bv(28, bvSize1),
                     this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(27, 27, op2), this->astCtxt->bvtrue()), this->astCtxt->bv(27, bvSize1),
                     this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(26, 26, op2), this->astCtxt->bvtrue()), this->astCtxt->bv(26, bvSize1),
                     this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(25, 25, op2), this->astCtxt->bvtrue()), this->astCtxt->bv(25, bvSize1),
                     this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(24, 24, op2), this->astCtxt->bvtrue()), this->astCtxt->bv(24, bvSize1),
                     this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(23, 23, op2), this->astCtxt->bvtrue()), this->astCtxt->bv(23, bvSize1),
                     this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(22, 22, op2), this->astCtxt->bvtrue()), this->astCtxt->bv(22, bvSize1),
                     this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(21, 21, op2), this->astCtxt->bvtrue()), this->astCtxt->bv(21, bvSize1),
                     this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(20, 20, op2), this->astCtxt->bvtrue()), this->astCtxt->bv(20, bvSize1),
                     this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(19, 19, op2), this->astCtxt->bvtrue()), this->astCtxt->bv(19, bvSize1),
                     this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(18, 18, op2), this->astCtxt->bvtrue()), this->astCtxt->bv(18, bvSize1),
                     this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(17, 17, op2), this->astCtxt->bvtrue()), this->astCtxt->bv(17, bvSize1),
                     this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(16, 16, op2), this->astCtxt->bvtrue()), this->astCtxt->bv(16, bvSize1),
                     this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(15, 15, op2), this->astCtxt->bvtrue()), this->astCtxt->bv(15, bvSize1),
                     this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(14, 14, op2), this->astCtxt->bvtrue()), this->astCtxt->bv(14, bvSize1),
                     this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(13, 13, op2), this->astCtxt->bvtrue()), this->astCtxt->bv(13, bvSize1),
                     this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(12, 12, op2), this->astCtxt->bvtrue()), this->astCtxt->bv(12, bvSize1),
                     this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(11, 11, op2), this->astCtxt->bvtrue()), this->astCtxt->bv(11, bvSize1),
                     this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(10, 10, op2), this->astCtxt->bvtrue()), this->astCtxt->bv(10, bvSize1),
                     this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(9, 9, op2), this->astCtxt->bvtrue()), this->astCtxt->bv(9, bvSize1),
                     this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(8, 8, op2), this->astCtxt->bvtrue()), this->astCtxt->bv(8, bvSize1),
                     this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(7, 7, op2), this->astCtxt->bvtrue()), this->astCtxt->bv(7, bvSize1),
                     this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(6, 6, op2), this->astCtxt->bvtrue()), this->astCtxt->bv(6, bvSize1),
                     this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(5, 5, op2), this->astCtxt->bvtrue()), this->astCtxt->bv(5, bvSize1),
                     this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(4, 4, op2), this->astCtxt->bvtrue()), this->astCtxt->bv(4, bvSize1),
                     this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(3, 3, op2), this->astCtxt->bvtrue()), this->astCtxt->bv(3, bvSize1),
                     this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(2, 2, op2), this->astCtxt->bvtrue()), this->astCtxt->bv(2, bvSize1),
                     this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(1, 1, op2), this->astCtxt->bvtrue()), this->astCtxt->bv(1, bvSize1),
                     this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(0, 0, op2), this->astCtxt->bvtrue()), this->astCtxt->bv(0, bvSize1),
                     this->astCtxt->bv(0, bvSize1)
                     ))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
                   );
            break;
          default:
            throw triton::exceptions::Semantics("x86Semantics::bsr_s(): Invalid operand size.");
        }

        /* Create symbolic expression */
        auto expr = this->symbolicEngine->createSymbolicExpression(inst, node, dst, "BSR operation");

        /* Spread taint */
        expr->isTainted = this->taintEngine->taintAssignment(dst, src);

        /* Update symbolic flags */
        this->zfBsf_s(inst, expr, src, op2); /* same as bsf */

        /* Tag undefined flags */
        this->undefined_s(inst, this->architecture->getRegister(ID_REG_X86_AF));
        this->undefined_s(inst, this->architecture->getRegister(ID_REG_X86_CF));
        this->undefined_s(inst, this->architecture->getRegister(ID_REG_X86_OF));
        this->undefined_s(inst, this->architecture->getRegister(ID_REG_X86_PF));
        this->undefined_s(inst, this->architecture->getRegister(ID_REG_X86_SF));

        /* Update the symbolic control flow */
        this->controlFlow_s(inst);
      }


      void x86Semantics::bswap_s(triton::arch::Instruction& inst) {
        auto& src = inst.operands[0];

        /* Create symbolic operands */
        auto op1 = this->symbolicEngine->getOperandAst(inst, src);

        /* Create the semantics */
        std::list<triton::ast::SharedAbstractNode> bytes;
        switch (src.getSize()) {
          case triton::size::qword:
            bytes.push_front(this->astCtxt->extract(63, 56, op1));
            bytes.push_front(this->astCtxt->extract(55, 48, op1));
            bytes.push_front(this->astCtxt->extract(47, 40, op1));
            bytes.push_front(this->astCtxt->extract(39, 32, op1));
          case triton::size::dword:
            bytes.push_front(this->astCtxt->extract(31, 24, op1));
            bytes.push_front(this->astCtxt->extract(23, 16, op1));
            bytes.push_front(this->astCtxt->extract(15, 8, op1));
            bytes.push_front(this->astCtxt->extract(7,  0, op1));
            break;
          case triton::size::word:
            // See #1131
            bytes.push_front(this->astCtxt->bv(0, 8));
            bytes.push_front(this->astCtxt->bv(0, 8));
            break;
          default:
            throw triton::exceptions::Semantics("x86Semantics::bswap_s(): Invalid operand size.");
        }

        auto node = this->astCtxt->concat(bytes);

        /* Create symbolic expression */
        auto expr = this->symbolicEngine->createSymbolicExpression(inst, node, src, "BSWAP operation");

        /* Spread taint */
        expr->isTainted = this->taintEngine->taintAssignment(src, src);

        /* Tag undefined registers */
        if (src.getSize() == triton::size::word) {
          // When the BSWAP instruction references a 16-bit register, the result is undefined.
          this->undefined_s(inst, src.getRegister());
        }

        /* Update the symbolic control flow */
        this->controlFlow_s(inst);
      }


      void x86Semantics::bt_s(triton::arch::Instruction& inst) {
        auto  dst  = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_CF));
        auto& src1 = inst.operands[0];
        auto& src2 = inst.operands[1];

        /* Create symbolic operands */
        auto op1 = this->symbolicEngine->getOperandAst(inst, src1);
        auto op2 = this->astCtxt->zx(src1.getBitSize() - src2.getBitSize(), this->symbolicEngine->getOperandAst(inst, src2));

        /* Create the semantics */
        auto node = this->astCtxt->extract(0, 0,
                      this->astCtxt->bvlshr(
                        op1,
                        this->astCtxt->bvsmod(
                          op2,
                          this->astCtxt->bv(src1.getBitSize(), src1.getBitSize())
                        )
                      )
                    );

        /* Create symbolic expression */
        auto expr = this->symbolicEngine->createSymbolicExpression(inst, node, this->architecture->getRegister(ID_REG_X86_CF), "BT operation");

        /* Spread taint */
        expr->isTainted = this->taintEngine->taintUnion(dst, src1);
        expr->isTainted = this->taintEngine->taintUnion(dst, src2);

        /* Tag undefined flags */
        this->undefined_s(inst, this->architecture->getRegister(ID_REG_X86_AF));
        this->undefined_s(inst, this->architecture->getRegister(ID_REG_X86_OF));
        this->undefined_s(inst, this->architecture->getRegister(ID_REG_X86_PF));
        this->undefined_s(inst, this->architecture->getRegister(ID_REG_X86_SF));

        /* Update the symbolic control flow */
        this->controlFlow_s(inst);
      }


      void x86Semantics::btc_s(triton::arch::Instruction& inst) {
        auto  dst1 = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_CF));
        auto& dst2 = inst.operands[0];
        auto& src1 = inst.operands[1];

        /* Create symbolic operands */
        auto op1 = this->symbolicEngine->getOperandAst(inst, dst2);
        auto op2 = this->astCtxt->zx(dst2.getBitSize() - src1.getBitSize(), this->symbolicEngine->getOperandAst(inst, src1));

        /* Create the semantics */
        auto node1 = this->astCtxt->extract(0, 0,
                       this->astCtxt->bvlshr(
                         op1,
                         this->astCtxt->bvsmod(
                           op2,
                           this->astCtxt->bv(dst2.getBitSize(), dst2.getBitSize())
                         )
                       )
                     );
        auto node2 = this->astCtxt->ite(
                       this->astCtxt->equal(node1, this->astCtxt->bvfalse()),
                       /* BTS */
                       this->astCtxt->bvor(
                         op1,
                         this->astCtxt->bvshl(
                           this->astCtxt->bv(1, dst2.getBitSize()),
                           this->astCtxt->bvsmod(
                             op2,
                             this->astCtxt->bv(dst2.getBitSize(), dst2.getBitSize())
                           )
                         )
                       ),
                       /* BTR */
                       this->astCtxt->bvand(
                         op1,
                         this->astCtxt->bvsub(
                           op1,
                           this->astCtxt->bvshl(
                             this->astCtxt->bv(1, dst2.getBitSize()),
                             this->astCtxt->bvsmod(
                               op2,
                               this->astCtxt->bv(dst2.getBitSize(), dst2.getBitSize())
                             )
                           )
                         )
                       )
                     );

        /* Create symbolic expression */
        auto expr1 = this->symbolicEngine->createSymbolicExpression(inst, node1, this->architecture->getRegister(ID_REG_X86_CF), "BTC carry operation");
        auto expr2 = this->symbolicEngine->createSymbolicExpression(inst, node2, dst2, "BTC complement operation");

        /* Spread taint */
        expr1->isTainted = this->taintEngine->taintUnion(dst1, dst2);
        expr1->isTainted = this->taintEngine->taintUnion(dst1, src1);
        expr2->isTainted = this->taintEngine->taintUnion(dst2, src1);

        /* Tag undefined flags */
        this->undefined_s(inst, this->architecture->getRegister(ID_REG_X86_AF));
        this->undefined_s(inst, this->architecture->getRegister(ID_REG_X86_OF));
        this->undefined_s(inst, this->architecture->getRegister(ID_REG_X86_PF));
        this->undefined_s(inst, this->architecture->getRegister(ID_REG_X86_SF));

        /* Update the symbolic control flow */
        this->controlFlow_s(inst);
      }


      void x86Semantics::btr_s(triton::arch::Instruction& inst) {
        auto  dst1 = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_CF));
        auto& dst2 = inst.operands[0];
        auto& src1 = inst.operands[1];

        /* Create symbolic operands */
        auto op1 = this->symbolicEngine->getOperandAst(inst, dst2);
        auto op2 = this->astCtxt->zx(dst2.getBitSize() - src1.getBitSize(), this->symbolicEngine->getOperandAst(inst, src1));

        /* Create the semantics */
        auto node1 = this->astCtxt->extract(0, 0,
                       this->astCtxt->bvlshr(
                         op1,
                         this->astCtxt->bvsmod(
                           op2,
                           this->astCtxt->bv(dst2.getBitSize(), dst2.getBitSize())
                         )
                       )
                     );
        auto node2 = this->astCtxt->ite(
                       this->astCtxt->equal(node1, this->astCtxt->bvfalse()),
                       op1,
                       this->astCtxt->bvand(
                         op1,
                         this->astCtxt->bvsub(
                           op1,
                           this->astCtxt->bvshl(
                             this->astCtxt->bv(1, dst2.getBitSize()),
                             this->astCtxt->bvsmod(
                               op2,
                               this->astCtxt->bv(dst2.getBitSize(), dst2.getBitSize())
                             )
                           )
                         )
                       )
                     );

        /* Create symbolic expression */
        auto expr1 = this->symbolicEngine->createSymbolicExpression(inst, node1, this->architecture->getRegister(ID_REG_X86_CF), "BTR carry operation");
        auto expr2 = this->symbolicEngine->createSymbolicExpression(inst, node2, dst2, "BTR reset operation");

        /* Spread taint */
        expr1->isTainted = this->taintEngine->taintUnion(dst1, dst2);
        expr1->isTainted = this->taintEngine->taintUnion(dst1, src1);
        expr2->isTainted = this->taintEngine->taintUnion(dst2, src1);

        /* Tag undefined flags */
        this->undefined_s(inst, this->architecture->getRegister(ID_REG_X86_AF));
        this->undefined_s(inst, this->architecture->getRegister(ID_REG_X86_OF));
        this->undefined_s(inst, this->architecture->getRegister(ID_REG_X86_PF));
        this->undefined_s(inst, this->architecture->getRegister(ID_REG_X86_SF));

        /* Update the symbolic control flow */
        this->controlFlow_s(inst);
      }


      void x86Semantics::bts_s(triton::arch::Instruction& inst) {
        auto  dst1 = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_CF));
        auto& dst2 = inst.operands[0];
        auto& src1 = inst.operands[1];

        /* Create symbolic operands */
        auto op1 = this->symbolicEngine->getOperandAst(inst, dst2);
        auto op2 = this->astCtxt->zx(dst2.getBitSize() - src1.getBitSize(), this->symbolicEngine->getOperandAst(inst, src1));

        /* Create the semantics */
        auto node1 = this->astCtxt->extract(0, 0,
                       this->astCtxt->bvlshr(
                         op1,
                         this->astCtxt->bvsmod(
                           op2,
                           this->astCtxt->bv(dst2.getBitSize(), dst2.getBitSize())
                         )
                       )
                     );
        auto node2 = this->astCtxt->bvor(
                       op1,
                       this->astCtxt->bvshl(
                         this->astCtxt->bv(1, dst2.getBitSize()),
                         this->astCtxt->bvsmod(
                           op2,
                           this->astCtxt->bv(dst2.getBitSize(), dst2.getBitSize())
                         )
                       )
                     );

        /* Create symbolic expression */
        auto expr1 = this->symbolicEngine->createSymbolicExpression(inst, node1, this->architecture->getRegister(ID_REG_X86_CF), "BTS carry operation");
        auto expr2 = this->symbolicEngine->createSymbolicExpression(inst, node2, dst2, "BTS set operation");

        /* Spread taint */
        expr1->isTainted = this->taintEngine->taintUnion(dst1, dst2);
        expr1->isTainted = this->taintEngine->taintUnion(dst1, src1);
        expr2->isTainted = this->taintEngine->taintUnion(dst2, src1);

        /* Tag undefined flags */
        this->undefined_s(inst, this->architecture->getRegister(ID_REG_X86_AF));
        this->undefined_s(inst, this->architecture->getRegister(ID_REG_X86_OF));
        this->undefined_s(inst, this->architecture->getRegister(ID_REG_X86_PF));
        this->undefined_s(inst, this->architecture->getRegister(ID_REG_X86_SF));

        /* Update the symbolic control flow */
        this->controlFlow_s(inst);
      }


      void x86Semantics::bzhi_s(triton::arch::Instruction& inst) {
        auto& dst    = inst.operands[0];
        auto& src1   = inst.operands[1];
        auto& src2   = inst.operands[2];
        auto  bvSize = src1.getBitSize();
        auto  cf     = this->architecture->getRegister(ID_REG_X86_CF);

        /* Create symbolic operands */
        auto op1 = this->symbolicEngine->getOperandAst(inst, src1);
        auto op2 = this->symbolicEngine->getOperandAst(inst, src2);

        /* Create the semantics: clear the bits of op1 from the index in op2[7:0] upward */
        auto index = this->astCtxt->zx(bvSize - triton::bitsize::byte, this->astCtxt->extract(7, 0, op2));
        auto node  = this->astCtxt->ite(
                       this->astCtxt->bvult(index, this->astCtxt->bv(bvSize, bvSize)),
                       this->astCtxt->bvand(
                         op1,
                         this->astCtxt->bvsub(
                           this->astCtxt->bvshl(this->astCtxt->bv(1, bvSize), index),
                           this->astCtxt->bv(1, bvSize)
                         )
                       ),
                       op1
                     );

        /* Create symbolic expression */
        auto expr = this->symbolicEngine->createSymbolicExpression(inst, node, dst, "BZHI operation");

        /* Spread taint */
        expr->isTainted  = this->taintEngine->taintAssignment(dst, src1);
        expr->isTainted |= this->taintEngine->taintUnion(dst, src2);

        /* Update symbolic flags: CF is set when the index is beyond the operand size */
        auto cfNode = this->astCtxt->ite(
                        this->astCtxt->bvugt(index, this->astCtxt->bv(bvSize - 1, bvSize)),
                        this->astCtxt->bvtrue(),
                        this->astCtxt->bvfalse()
                      );
        auto cfExpr = this->symbolicEngine->createSymbolicExpression(inst, cfNode, cf, "Carry flag");
        cfExpr->isTainted = this->taintEngine->setTaintRegister(cf, this->taintEngine->isTainted(src2));
        this->clearFlag_s(inst, this->architecture->getRegister(ID_REG_X86_OF), "Clears overflow flag");
        this->sf_s(inst, expr, dst);
        this->zf_s(inst, expr, dst);

        /* Update the symbolic control flow */
        this->controlFlow_s(inst);
      }


      void x86Semantics::call_s(triton::arch::Instruction& inst) {
        auto& src        = inst.operands[0];

        /* Create symbolic operands */
        auto op1 = this->symbolicEngine->getOperandAst(inst, src);

        /* Create the semantics - side effect */
        auto stack      = this->architecture->getStackPointer();
        auto stackValue = alignSubStack_s(inst, stack.getSize());
        auto pc         = triton::arch::OperandWrapper(this->architecture->getProgramCounter());
        auto sp         = triton::arch::OperandWrapper(triton::arch::MemoryAccess(stackValue, stack.getSize()));

        auto node1 = this->astCtxt->bv(inst.getNextAddress(), pc.getBitSize());

        /* Create the semantics */
        auto node2 = op1;

        /* Create the symbolic expression */
        auto expr1 = this->symbolicEngine->createSymbolicExpression(inst, node1, sp, "Saved Program Counter");

        /* Create symbolic expression */
        auto expr2 = this->symbolicEngine->createSymbolicExpression(inst, node2, pc, "Program Counter");

        /* Spread taint */
        expr1->isTainted = this->taintEngine->untaintMemory(sp.getMemory());
        expr2->isTainted = this->taintEngine->taintAssignment(pc, src);

        /* Create the path constraint */
        this->symbolicEngine->pushPathConstraint(inst, expr2);
      }


      void x86Semantics::cbw_s(triton::arch::Instruction& inst) {
        auto dst = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_AX));

        /* Create symbolic operands */
        auto op1 = this->symbolicEngine->getOperandAst(inst, dst);

        /* Create the semantics */
        auto node = this->astCtxt->sx(triton::bitsize::byte, this->astCtxt->extract(triton::bitsize::byte-1, 0, op1));

        /* Create symbolic expression */
        auto expr = this->symbolicEngine->createSymbolicExpression(inst, node, dst, "CBW operation");

        /* Spread taint */
        expr->isTainted = this->taintEngine->taintAssignment(dst, dst);

        /* Update the symbolic control flow */
        this->controlFlow_s(inst);
      }


      void x86Semantics::cdq_s(triton::arch::Instruction& inst) {
        auto dst = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_EDX));
        auto src = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_EAX));

        /* Create symbolic operands */
        auto op1 = this->symbolicEngine->getOperandAst(inst, src);

        /* Create the semantics - TMP = 64 bitvec (EDX:EAX) */
        auto node1 = this->astCtxt->sx(triton::bitsize::dword, op1);

        /* Create symbolic expression */
        auto expr1 = this->symbolicEngine->createSymbolicVolatileExpression(inst, node1, "Temporary variable");

        /* Spread taint */
        expr1->isTainted = this->taintEngine->isRegisterTainted(this->architecture->getRegister(ID_REG_X86_EAX));

        /* Create the semantics - EDX = TMP[63...32] */
        auto node2 = this->astCtxt->extract(triton::bitsize::qword-1, triton::bitsize::dword, this->astCtxt->reference(expr1));

        /* Create symbolic expression */
        auto expr2 = this->symbolicEngine->createSymbolicExpression(inst, node2, dst, "CDQ operation");

        /* Spread taint */
        expr2->isTainted = this->taintEngine->taintAssignment(dst, src);

        /* Update the symbolic control flow */
        this->controlFlow_s(inst);
      }


      void x86Semantics::cdqe_s(triton::arch::Instruction& inst) {
        auto dst = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_RAX));

        /* Create symbolic operands */
        auto op1 = this->symbolicEngine->getOperandAst(inst, dst);

        /* Create the semantics */
        auto node = this->astCtxt->sx(triton::bitsize::dword, this->astCtxt->extract(triton::bitsize::dword-1, 0, op1));

        /* Create symbolic expression */
        auto expr = this->symbolicEngine->createSymbolicExpression(inst, node, dst, "CDQE operation");

        /* Spread taint */
        expr->isTainted = this->taintEngine->taintAssignment(dst, dst);

        /* Update the symbolic control flow */
        this->controlFlow_s(inst);
      }


      void x86Semantics::clc_s(triton::arch::Instruction& inst) {
        this->clearFlag_s(inst, this->architecture->getRegister(ID_REG_X86_CF), "Clears carry flag");
        /* Update the symbolic control flow */
        this->controlFlow_s(inst);
      }


      void x86Semantics::cld_s(triton::arch::Instruction& inst) {
        this->clearFlag_s(inst, this->architecture->getRegister(ID_REG_X86_DF), "Clears direction flag");
        /* Update the symbolic control flow */
        this->controlFlow_s(inst);
      }


      void x86Semantics::clflush_s(triton::arch::Instruction& inst) {
        /* Update the symbolic control flow */
        this->controlFlow_s(inst);
      }


      void x86Semantics::clts_s(triton::arch::Instruction& inst) {
        auto dst = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_CR0));

        /* Create symbolic operands */
        auto op1 = this->symbolicEngine->getOperandAst(inst, dst);

        /* Create the semantics */
        triton::ast::SharedAbstractNode node = nullptr;

        switch (dst.getBitSize()) {
          case triton::bitsize::qword:
            node = this->astCtxt->bvand(op1, this->astCtxt->bv(0xfffffffffffffff7, triton::bitsize::qword));
            break;
          case triton::bitsize::dword:
            node = this->astCtxt->bvand(op1, this->astCtxt->bv(0xfffffff7, triton::bitsize::dword));
            break;
          default:
            throw triton::exceptions::Semantics("x86Semantics::clts_s(): Invalid operand size.");
        }

        /* Create symbolic expression */
        auto expr = this->symbolicEngine->createSymbolicExpression(inst, node, dst, "CLTS operation");

        /* Spread taint */
        expr->isTainted = this->taintEngine->taintUnion(dst, dst);

        /* Update the symbolic control flow */
        this->controlFlow_s(inst);
      }


      void x86Semantics::cli_s(triton::arch::Instruction& inst) {
        this->clearFlag_s(inst, this->architecture->getRegister(ID_REG_X86_IF), "Clears interrupt flag");
        /* Update the symbolic control flow */
        this->controlFlow_s(inst);
      }


      void x86Semantics::cmc_s(triton::arch::Instruction& inst) {
        auto dst = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_CF));

        /* Create symbolic operands */
        auto op1 = this->symbolicEngine->getOperandAst(inst, dst);

        /* Create the semantics */
        auto node = this->astCtxt->bvnot(op1);

        /* Create symbolic expression */
        auto expr = this->symbolicEngine->createSymbolicExpression(inst, node, dst.getRegister(), "CMC operation");

        /* Spread taint */
        expr->isTainted = this->taintEngine->taintAssignment(dst, dst);

        /* Update the symbolic control flow */
        this->controlFlow_s(inst);
      }


      void x86Semantics::cmova_s(triton::arch::Instruction& inst) {
        auto& dst = inst.operands[0];
        auto& src = inst.operands[1];
        auto  cf  = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_CF));
        auto  zf  = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_ZF));

        /* Create symbolic operands */
        auto op1 = this->symbolicEngine->getOperandAst(inst, dst);
        auto op2 = this->symbolicEngine->getOperandAst(inst, src);
        auto op3 = this->symbolicEngine->getOperandAst(inst, cf);
        auto op4 = this->symbolicEngine->getOperandAst(inst, zf);

        /* Create the semantics */
        auto node = this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->bvand(this->astCtxt->bvnot(op3), this->astCtxt->bvnot(op4)), this->astCtxt->bvtrue()), op2, op1);

        /* Create symbolic expression */
        auto expr = this->symbolicEngine->createSymbolicExpression(inst, node, dst, "CMOVA operation");

        /* Spread taint and condition flag */
        if (op3->evaluate().is_zero() && op4->evaluate().is_zero()) {
          expr->isTainted = this->taintEngine->taintAssignment(dst, src);
          inst.setConditionTaken(true);
        }
        else {
          expr->isTainted = this->taintEngine->taintUnion(dst, dst);
        }

        expr->isTainted |= this->taintEngine->isTainted(cf) || this->taintEngine->isTainted(zf);

        /* Update the symbolic control flow */
        this->controlFlow_s(inst);
      }


      void x86Semantics::cmovae_s(triton::arch::Instruction& inst) {
        auto& dst = inst.operands[0];
        auto& src = inst.operands[1];
        auto  cf  = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_CF));

        /* Create symbolic operands */
        auto op1 = this->symbolicEngine->getOperandAst(inst, dst);
        auto op2 = this->symbolicEngine->getOperandAst(inst, src);
        auto op3 = this->symbolicEngine->getOperandAst(inst, cf);

        /* Create the semantics */
        auto node = this->astCtxt->ite(this->astCtxt->equal(op3, this->astCtxt->bvfalse()), op2, op1);

        /* Create symbolic expression */
        auto expr = this->symbolicEngine->createSymbolicExpression(inst, node, dst, "CMOVAE operation");

        /* Spread taint and condition flag */
        if (op3->evaluate().is_zero()) {
          expr->isTainted = this->taintEngine->taintAssignment(dst, src);
          inst.setConditionTaken(true);
        }
        else {
          expr->isTainted = this->taintEngine->taintUnion(dst, dst);
        }

        expr->isTainted |= this->taintEngine->isTainted(cf);

        /* Update the symbolic control flow */
        this->controlFlow_s(inst);
      }


      void x86Semantics::cmovb_s(triton::arch::Instruction& inst) {
        auto& dst = inst.operands[0];
        auto& src = inst.operands[1];
        auto  cf  = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_CF));

        /* Create symbolic operands */
        auto op1 = this->symbolicEngine->getOperandAst(inst, dst);
        auto op2 = this->symbolicEngine->getOperandAst(inst, src);
        auto op3 = this->symbolicEngine->getOperandAst(inst, cf);

        /* Create the semantics */
        auto node = this->astCtxt->ite(this->astCtxt->equal(op3, this->astCtxt->bvtrue()), op2, op1);

        /* Create symbolic expression */
        auto expr = this->symbolicEngine->createSymbolicExpression(inst, node, dst, "CMOVB operation");

        /* Spread taint and condition flag */
        if (!op3->evaluate().is_zero()) {
          expr->isTainted = this->taintEngine->taintAssignment(dst, src);
          inst.setConditionTaken(true);
        }
        else {
          expr->isTainted = this->taintEngine->taintUnion(dst, dst);
        }

        expr->isTainted |= this->taintEngine->isTainted(cf);

        /* Update the symbolic control flow */
        this->controlFlow_s(inst);
      }


      void x86Semantics::cmovbe_s(triton::arch::Instruction& inst) {
        auto& dst = inst.operands[0];
        auto& src = inst.operands[1];
        auto  cf  = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_CF));
        auto  zf  = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_ZF));

        /* Create symbolic operands */
        auto op1 = this->symbolicEngine->getOperandAst(inst, dst);
        auto op2 = this->symbolicEngine->getOperandAst(inst, src);
        auto op3 = this->symbolicEngine->getOperandAst(inst, cf);
        auto op4 = this->symbolicEngine->getOperandAst(inst, zf);

        /* Create the semantics */
        auto node = this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->bvor(op3, op4), this->astCtxt->bvtrue()), op2, op1);

        /* Create symbolic expression */
        auto expr = this->symbolicEngine->createSymbolicExpression(inst, node, dst, "CMOVBE operation");

        /* Spread taint and condition flag */
        if (!op3->evaluate().is_zero() || !op4->evaluate().is_zero()) {
          expr->isTainted = this->taintEngine->taintAssignment(dst, src);
          inst.setConditionTaken(true);
        }
        else {
          expr->isTainted = this->taintEngine->taintUnion(dst, dst);
        }

        expr->isTainted |= this->taintEngine->isTainted(cf) || this->taintEngine->isTainted(zf);

        /* Update the symbolic control flow */
        this->controlFlow_s(inst);
      }


      void x86Semantics::cmove_s(triton::arch::Instruction& inst) {
        auto& dst = inst.operands[0];
        auto& src = inst.operands[1];
        auto  zf  = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_ZF));

        /* Create symbolic operands */
        auto op1 = this->symbolicEngine->getOperandAst(inst, dst);
        auto op2 = this->symbolicEngine->getOperandAst(inst, src);
        auto op3 = this->symbolicEngine->getOperandAst(inst, zf);

        /* Create the semantics */
        auto node = this->astCtxt->ite(this->astCtxt->equal(op3, this->astCtxt->bvtrue()), op2, op1);

        /* Create symbolic expression */
        auto expr = this->symbolicEngine->createSymbolicExpression(inst, node, dst, "CMOVE operation");

        /* Spread taint and condition flag */
        if (!op3->evaluate().is_zero()) {
          expr->isTainted = this->taintEngine->taintAssignment(dst, src);
          inst.setConditionTaken(true);
        }
        else {
          expr->isTainted = this->taintEngine->taintUnion(dst, dst);
        }

        expr->isTainted |= this->taintEngine->isTainted(zf);

        /* Update the symbolic control flow */
        this->controlFlow_s(inst);
      }


      void x86Semantics::cmovg_s(triton::arch::Instruction& inst) {
        auto& dst = inst.operands[0];
        auto& src = inst.operands[1];
        auto  sf  = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_SF));
        auto  of  = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_OF));
        auto  zf  = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_ZF));

        /* Create symbolic operands */
        auto op1 = this->symbolicEngine->getOperandAst(inst, dst);
        auto op2 = this->symbolicEngine->getOperandAst(inst, src);
        auto op3 = this->symbolicEngine->getOperandAst(inst, sf);
        auto op4 = this->symbolicEngine->getOperandAst(inst, of);
        auto op5 = this->symbolicEngine->getOperandAst(inst, zf);

        /* Create the semantics */
        auto node = this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->bvor(this->astCtxt->bvxor(op3, op4), op5), this->astCtxt->bvfalse()), op2, op1);

        /* Create symbolic expression */
        auto expr = this->symbolicEngine->createSymbolicExpression(inst, node, dst, "CMOVG operation");

        /* Spread taint and condition flag */
        if ((op3->evaluate().is_zero() == op4->evaluate().is_zero()) && op5->evaluate().is_zero()) {
          expr->isTainted = this->taintEngine->taintAssignment(dst, src);
          inst.setConditionTaken(true);
        }
        else {
          expr->isTainted = this->taintEngine->taintUnion(dst, dst);
        }

        expr->isTainted |= this->taintEngine->isTainted(sf) || this->taintEngine->isTainted(of) || this->taintEngine->isTainted(zf);

        /* Update the symbolic control flow */
        this->controlFlow_s(inst);
      }


      void x86Semantics::cmovge_s(triton::arch::Instruction& inst) {
        auto& dst = inst.operands[0];
        auto& src = inst.operands[1];
        auto  sf  = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_SF));
        auto  of  = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_OF));

        /* Create symbolic operands */
        auto op1 = this->symbolicEngine->getOperandAst(inst, dst);
        auto op2 = this->symbolicEngine->getOperandAst(inst, src);
        auto op3 = this->symbolicEngine->getOperandAst(inst, sf);
        auto op4 = this->symbolicEngine->getOperandAst(inst, of);

        /* Create the semantics */
        auto node = this->astCtxt->ite(this->astCtxt->equal(op3, op4), op2, op1);

        /* Create symbolic expression */
        auto expr = this->symbolicEngine->createSymbolicExpression(inst, node, dst, "CMOVGE operation");

        /* Spread taint and condition flag */
        if (op3->evaluate().is_zero() == op4->evaluate().is_zero()) {
          expr->isTainted = this->taintEngine->taintAssignment(dst, src);
          inst.setConditionTaken(true);
        }
        else {
          expr->isTainted = this->taintEngine->taintUnion(dst, dst);
        }

        expr->isTainted |= this->taintEngine->isTainted(sf) || this->taintEngine->isTainted(of);

        /* Update the symbolic control flow */
        this->controlFlow_s(inst);
      }


      void x86Semantics::cmovl_s(triton::arch::Instruction& inst) {
        auto& dst = inst.operands[0];
        auto& src = inst.operands[1];
        auto  sf  = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_SF));
        auto  of  = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_OF));

        /* Create symbolic operands */
        auto op1 = this->symbolicEngine->getOperandAst(inst, dst);
        auto op2 = this->symbolicEngine->getOperandAst(inst, src);
        auto op3 = this->symbolicEngine->getOperandAst(inst, sf);
        auto op4 = this->symbolicEngine->getOperandAst(inst, of);

        /* Create the semantics */
        auto node = this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->bvxor(op3, op4), this->astCtxt->bvtrue()), op2, op1);

        /* Create symbolic expression */
        auto expr = this->symbolicEngine->createSymbolicExpression(inst, node, dst, "CMOVL operation");

        /* Spread taint and condition flag */
        if (op3->evaluate().is_zero() != op4->evaluate().is_zero()) {
          expr->isTainted = this->taintEngine->taintAssignment(dst, src);
          inst.setConditionTaken(true);
        }
        else {
          expr->isTainted = this->taintEngine->taintUnion(dst, dst);
        }

        expr->isTainted |= this->taintEngine->isTainted(sf) || this->taintEngine->isTainted(of);


        /* Update the symbolic control flow */
        this->controlFlow_s(inst);
      }


      void x86Semantics::cmovle_s(triton::arch::Instruction& inst) {
        auto& dst = inst.operands[0];
        auto& src = inst.operands[1];
        auto  sf  = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_SF));
        auto  of  = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_OF));
        auto  zf  = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_ZF));

        /* Create symbolic operands */
        auto op1 = this->symbolicEngine->getOperandAst(inst, dst);
        auto op2 = this->symbolicEngine->getOperandAst(inst, src);
        auto op3 = this->symbolicEngine->getOperandAst(inst, sf);
        auto op4 = this->symbolicEngine->getOperandAst(inst, of);
        auto op5 = this->symbolicEngine->getOperandAst(inst, zf);

        /* Create the semantics */
        auto node = this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->bvor(this->astCtxt->bvxor(op3, op4), op5), this->astCtxt->bvtrue()), op2, op1);

        /* Create symbolic expression */
        auto expr = this->symbolicEngine->createSymbolicExpression(inst, node, dst, "CMOVBE operation");

        /* Spread taint and condition flag */
        if ((op3->evaluate().is_zero() != op4->evaluate().is_zero()) || !op5->evaluate().is_zero()) {
          expr->isTainted = this->taintEngine->taintAssignment(dst, src);
          inst.setConditionTaken(true);
        }
        else {
          expr->isTainted = this->taintEngine->taintUnion(dst, dst);
        }

        expr->isTainted |= this->taintEngine->isTainted(sf) || this->taintEngine->isTainted(of) || this->taintEngine->isTainted(zf);

        /* Update the symbolic control flow */
        this->controlFlow_s(inst);
      }


      void x86Semantics::cmovne_s(triton::arch::Instruction& inst) {
        auto& dst = inst.operands[0];
        auto& src = inst.operands[1];
        auto  zf  = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_ZF));

        /* Create symbolic operands */
        auto op1 = this->symbolicEngine->getOperandAst(inst, dst);
        auto op2 = this->symbolicEngine->getOperandAst(inst, src);
        auto op3 = this->symbolicEngine->getOperandAst(inst, zf);

        /* Create the semantics */
        auto node = this->astCtxt->ite(this->astCtxt->equal(op3, this->astCtxt->bvfalse()), op2, op1);

        /* Create symbolic expression */
        auto expr = this->symbolicEngine->createSymbolicExpression(inst, node, dst, "CMOVNE operation");

        /* Spread taint and condition flag */
        if (op3->evaluate().is_zero()) {
          expr->isTainted = this->taintEngine->taintAssignment(dst, src);
          inst.setConditionTaken(true);
        }
        else {
          expr->isTainted = this->taintEngine->taintUnion(dst, dst);
        }

        expr->isTainted |= this->taintEngine->isTainted(zf);

        /* Update the symbolic control flow */
        this->controlFlow_s(inst);
      }


      void x86Semantics::cmovno_s(triton::arch::Instruction& inst) {
        auto& dst = inst.operands[0];
        auto& src = inst.operands[1];
        auto  of  = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_OF));

        /* Create symbolic operands */
        auto op1 = this->symbolicEngine->getOperandAst(inst, dst);
        auto op2 = this->symbolicEngine->getOperandAst(inst, src);
        auto op3 = this->symbolicEngine->getOperandAst(inst, of);

        /* Create the semantics */
        auto node = this->astCtxt->ite(this->astCtxt->equal(op3, this->astCtxt->bvfalse()), op2, op1);

        /* Create symbolic expression */
        auto expr = this->symbolicEngine->createSymbolicExpression(inst, node, dst, "CMOVNO operation");

        /* Spread taint and condition flag */
        if (op3->evaluate().is_zero()) {
          expr->isTainted = this->taintEngine->taintAssignment(dst, src);
          inst.setConditionTaken(true);
        }
        else {
          expr->isTainted = this->taintEngine->taintUnion(dst, dst);
        }

        expr->isTainted |= this->taintEngine->isTainted(of);

        /* Update the symbolic control flow */
        this->controlFlow_s(inst);
      }


      void x86Semantics::cmovnp_s(triton::arch::Instruction& inst) {
        auto& dst = inst.operands[0];
        auto& src = inst.operands[1];
        auto  pf  = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_PF));

        /* Create symbolic operands */
        auto op1 = this->symbolicEngine->getOperandAst(inst, dst);
        auto op2 = this->symbolicEngine->getOperandAst(inst, src);
        auto op3 = this->symbolicEngine->getOperandAst(inst, pf);

        /* Create the semantics */
        auto node = this->astCtxt->ite(this->astCtxt->equal(op3, this->astCtxt->bvfalse()), op2, op1);

        /* Create symbolic expression */
        auto expr = this->symbolicEngine->createSymbolicExpression(inst, node, dst, "CMOVNP operation");

        /* Spread taint and condition flag */
        if (op3->evaluate().is_zero()) {
          expr->isTainted = this->taintEngine->taintAssignment(dst, src);
          inst.setConditionTaken(true);
        }
        else {
          expr->isTainted = this->taintEngine->taintUnion(dst, dst);
        }

        expr->isTainted |= this->taintEngine->isTainted(pf);

        /* Update the symbolic control flow */
        this->controlFlow_s(inst);
      }


      void x86Semantics::cmovns_s(triton::arch::Instruction& inst) {
        auto& dst = inst.operands[0];
        auto& src = inst.operands[1];
        auto  sf  = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_SF));

        /* Create symbolic operands */
        auto op1 = this->symbolicEngine->getOperandAst(inst, dst);
        auto op2 = this->symbolicEngine->getOperandAst(inst, src);
        auto op3 = this->symbolicEngine->getOperandAst(inst, sf);

        /* Create the semantics */
        auto node = this->astCtxt->ite(this->astCtxt->equal(op3, this->astCtxt->bvfalse()), op2, op1);

        /* Create symbolic expression */
        auto expr = this->symbolicEngine->createSymbolicExpression(inst, node, dst, "CMOVNS operation");

        /* Spread taint and condition flag */
        if (op3->evaluate().is_zero()) {
          expr->isTainted = this->taintEngine->taintAssignment(dst, src);
          inst.setConditionTaken(true);
        }
        else {
          expr->isTainted = this->taintEngine->taintUnion(dst, dst);
        }

        expr->isTainted |= this->taintEngine->isTainted(sf);

        /* Update the symbolic control flow */
        this->controlFlow_s(inst);
      }


      void x86Semantics::cmovo_s(triton::arch::Instruction& inst) {
        auto& dst = inst.operands[0];
        auto& src = inst.operands[1];
        auto  of  = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_OF));

        /* Create symbolic operands */
        auto op1 = this->symbolicEngine->getOperandAst(inst, dst);
        auto op2 = this->symbolicEngine->getOperandAst(inst, src);
        auto op3 = this->symbolicEngine->getOperandAst(inst, of);

        /* Create the semantics */
        auto node = this->astCtxt->ite(this->astCtxt->equal(op3, this->astCtxt->bvtrue()), op2, op1);

        /* Create symbolic expression */
        auto expr = this->symbolicEngine->createSymbolicExpression(inst, node, dst, "CMOVO operation");

        /* Spread taint and condition flag */
        if (!op3->evaluate().is_zero()) {
          expr->isTainted = this->taintEngine->taintAssignment(dst, src);
          inst.setConditionTaken(true);
        }
        else {
          expr->isTainted = this->taintEngine->taintUnion(dst, dst);
        }

        expr->isTainted |= this->taintEngine->isTainted(of);

        /* Update the symbolic control flow */
        this->controlFlow_s(inst);
      }


      void x86Semantics::cmovp_s(triton::arch::Instruction& inst) {
        auto& dst = inst.operands[0];
        auto& src = inst.operands[1];
        auto  pf  = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_PF));

        /* Create symbolic operands */
        auto op1 = this->symbolicEngine->getOperandAst(inst, dst);
        auto op2 = this->symbolicEngine->getOperandAst(inst, src);
        auto op3 = this->symbolicEngine->getOperandAst(inst, pf);

        /* Create the semantics */
        auto node = this->astCtxt->ite(this->astCtxt->equal(op3, this->astCtxt->bvtrue()), op2, op1);

        /* Create symbolic expression */
        auto expr = this->symbolicEngine->createSymbolicExpression(inst, node, dst, "CMOVP operation");

        /* Spread taint and condition flag */
        if (!op3->evaluate().is_zero()) {
          expr->isTainted = this->taintEngine->taintAssignment(dst, src);
          inst.setConditionTaken(true);
        }
        else {
          expr->isTainted = this->taintEngine->taintUnion(dst, dst);
        }

        expr->isTainted |= this->taintEngine->isTainted(pf);

        /* Update the symbolic control flow */
        this->controlFlow_s(inst);
      }


      void x86Semantics::cmovs_s(triton::arch::Instruction& inst) {
        auto& dst = inst.operands[0];
        auto& src = inst.operands[1];
        auto  sf  = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_SF));

        /* Create symbolic operands */
        auto op1 = this->symbolicEngine->getOperandAst(inst, dst);
        auto op2 = this->symbolicEngine->getOperandAst(inst, src);
        auto op3 = this->symbolicEngine->getOperandAst(inst, sf);

        /* Create the semantics */
        auto node = this->astCtxt->ite(this->astCtxt->equal(op3, this->astCtxt->bvtrue()), op2, op1);

        /* Create symbolic expression */
        auto expr = this->symbolicEngine->createSymbolicExpression(inst, node, dst, "CMOVS operation");

        /* Spread taint and condition flag */
        if (!op3->evaluate().is_zero()) {
          expr->isTainted = this->taintEngine->taintAssignment(dst, src);
          inst.setConditionTaken(true);
        }
        else {
          expr->isTainted = this->taintEngine->taintUnion(dst, dst);
        }

        expr->isTainted |= this->taintEngine->isTainted(sf);

        /* Update the symbolic control flow */
        this->controlFlow_s(inst);
      }


      void x86Semantics::cmp_s(triton::arch::Instruction& inst) {
        auto& dst = inst.operands[0];
        auto& src = inst.operands[1];

        /* Create symbolic operands */
        auto op1 = this->symbolicEngine->getOperandAst(inst, dst);
        auto op2 = this->astCtxt->sx(dst.getBitSize() - src.getBitSize(), this->symbolicEngine->getOperandAst(inst, src));

        /* Create the semantics */
        auto node = this->astCtxt->bvsub(op1, op2);

        /* Create symbolic expression */
        auto expr = this->symbolicEngine->createSymbolicVolatileExpression(inst, node, "CMP operation");

        /* Spread taint */
        expr->isTainted = this->taintEngine->isTainted(dst) | this->taintEngine->isTainted(src);

        /* Update symbolic flags */
        this->af_s(inst, expr, dst, op1, op2, true);
        this->cfSub_s(inst, expr, dst, op1, op2, true);
        this->ofSub_s(inst, expr, dst, op1, op2, true);
        this->pf_s(inst, expr, dst, true);
        this->sf_s(inst, expr, dst, true);
        this->zf_s(inst, expr, dst, true);

        /* Update the symbolic control flow */
        this->controlFlow_s(inst);
      }


      void x86Semantics::cmpsb_s(triton::arch::Instruction& inst) {
        auto& dst    = inst.operands[0];
        auto& src    = inst.operands[1];
        auto  index1 = triton::arch::OperandWrapper(this->architecture->getParentRegister(ID_REG_X86_SI));
        auto  index2 = triton::arch::OperandWrapper(this->architecture->getParentRegister(ID_REG_X86_DI));
        auto  cx     = triton::arch::OperandWrapper(this->architecture->getParentRegister(ID_REG_X86_CX));
        auto  df     = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_DF));

        /* If the REP prefix is defined, convert REP into REPE */
        if (inst.getPrefix() == triton::arch::x86::ID_PREFIX_REP)
          inst.setPrefix(triton::arch::x86::ID_PREFIX_REPE);

        /* Check if there is a REP prefix and a counter to zero */
        if (inst.getPrefix() != triton::arch::x86::ID_PREFIX_INVALID && this->symbolicEngine->getOperandAst(cx)->evaluate().is_zero()) {
          this->controlFlow_s(inst);
          return;
        }

        /* Create symbolic operands */
        auto op1 = this->symbolicEngine->getOperandAst(inst, dst);
        auto op2 = this->symbolicEngine->getOperandAst(inst, src);
        auto op3 = this->symbolicEngine->getOperandAst(inst, index1);
        auto op4 = this->symbolicEngine->getOperandAst(inst, index2);
        auto op5 = this->symbolicEngine->getOperandAst(inst, df);

        /* Create the semantics */
        auto node1 = this->astCtxt->bvsub(op1, op2);
        auto node2 = this->astCtxt->ite(
                       this->astCtxt->equal(op5, this->astCtxt->bvfalse()),
                       this->astCtxt->bvadd(op3, this->astCtxt->bv(triton::size::byte, index1.getBitSize())),
                       this->astCtxt->bvsub(op3, this->astCtxt->bv(triton::size::byte, index1.getBitSize()))
                     );
        auto node3 = this->astCtxt->ite(
                       this->astCtxt->equal(op5, this->astCtxt->bvfalse()),
                       this->astCtxt->bvadd(op4, this->astCtxt->bv(triton::size::byte, index2.getBitSize())),
                       this->astCtxt->bvsub(op4, this->astCtxt->bv(triton::size::byte, index2.getBitSize()))
                     );

        /* Create symbolic expression */
        auto expr1 = this->symbolicEngine->createSymbolicVolatileExpression(inst, node1, "CMPSB operation");
        auto expr2 = this->symbolicEngine->createSymbolicExpression(inst, node2, index1, "Index (SI) operation");
        auto expr3 = this->symbolicEngine->createSymbolicExpression(inst, node3, index2, "Index (DI) operation");

        /* Spread taint */
        expr1->isTainted = this->taintEngine->isTainted(dst) | this->taintEngine->isTainted(src);
        expr2->isTainted = this->taintEngine->taintUnion(index1, index1);
        expr3->isTainted = this->taintEngine->taintUnion(index2, index2);

        /* Update symbolic flags */
        this->af_s(inst, expr1, dst, op1, op2, true);
        this->cfSub_s(inst, expr1, dst, op1, op2, true);
        this->ofSub_s(inst, expr1, dst, op1, op2, true);
        this->pf_s(inst, expr1, dst, true);
        this->sf_s(inst, expr1, dst, true);
        this->zf_s(inst, expr1, dst, true);

        /* Update the symbolic control flow */
        this->controlFlow_s(inst);
      }


      void x86Semantics::cmpsd_s(triton::arch::Instruction& inst) {
        auto& dst    = inst.operands[0];
        auto& src    = inst.operands[1];
        auto  index1 = triton::arch::OperandWrapper(this->architecture->getParentRegister(ID_REG_X86_SI));
        auto  index2 = triton::arch::OperandWrapper(this->architecture->getParentRegister(ID_REG_X86_DI));
        auto  cx     = triton::arch::OperandWrapper(this->architecture->getParentRegister(ID_REG_X86_CX));
        auto  df     = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_DF));

        /* If the REP prefix is defined, convert REP into REPE */
        if (inst.getPrefix() == triton::arch::x86::ID_PREFIX_REP)
          inst.setPrefix(triton::arch::x86::ID_PREFIX_REPE);

        /* Check if there is a REP prefix and a counter to zero */
        if (inst.getPrefix() != triton::arch::x86::ID_PREFIX_INVALID && this->symbolicEngine->getOperandAst(cx)->evaluate().is_zero()) {
          this->controlFlow_s(inst);
          return;
        }

        /* Create symbolic operands */
        auto op1 = this->symbolicEngine->getOperandAst(inst, dst);
        auto op2 = this->symbolicEngine->getOperandAst(inst, src);
        auto op3 = this->symbolicEngine->getOperandAst(inst, index1);
        auto op4 = this->symbolicEngine->getOperandAst(inst, index2);
        auto op5 = this->symbolicEngine->getOperandAst(inst, df);

        /* Create the semantics */
        auto node1 = this->astCtxt->bvsub(op1, op2);
        auto node2 = this->astCtxt->ite(
                       this->astCtxt->equal(op5, this->astCtxt->bvfalse()),
                       this->astCtxt->bvadd(op3, this->astCtxt->bv(triton::size::dword, index1.getBitSize())),
                       this->astCtxt->bvsub(op3, this->astCtxt->bv(triton::size::dword, index1.getBitSize()))
                     );
        auto node3 = this->astCtxt->ite(
                       this->astCtxt->equal(op5, this->astCtxt->bvfalse()),
                       this->astCtxt->bvadd(op4, this->astCtxt->bv(triton::size::dword, index2.getBitSize())),
                       this->astCtxt->bvsub(op4, this->astCtxt->bv(triton::size::dword, index2.getBitSize()))
                     );

        /* Create symbolic expression */
        auto expr1 = this->symbolicEngine->createSymbolicVolatileExpression(inst, node1, "CMPSD operation");
        auto expr2 = this->symbolicEngine->createSymbolicExpression(inst, node2, index1, "Index (SI) operation");
        auto expr3 = this->symbolicEngine->createSymbolicExpression(inst, node3, index2, "Index (DI) operation");

        /* Spread taint */
        expr1->isTainted = this->taintEngine->isTainted(dst) | this->taintEngine->isTainted(src);
        expr2->isTainted = this->taintEngine->taintUnion(index1, index1);
        expr3->isTainted = this->taintEngine->taintUnion(index2, index2);

        /* Update symbolic flags */
        this->af_s(inst, expr1, dst, op1, op2, true);
        this->cfSub_s(inst, expr1, dst, op1, op2, true);
        this->ofSub_s(inst, expr1, dst, op1, op2, true);
        this->pf_s(inst, expr1, dst, true);
        this->sf_s(inst, expr1, dst, true);
        this->zf_s(inst, expr1, dst, true);

        /* Update the symbolic control flow */
        this->controlFlow_s(inst);
      }


      void x86Semantics::cmpsq_s(triton::arch::Instruction& inst) {
        auto& dst    = inst.operands[0];
        auto& src    = inst.operands[1];
        auto  index1 = triton::arch::OperandWrapper(this->architecture->getParentRegister(ID_REG_X86_SI));
        auto  index2 = triton::arch::OperandWrapper(this->architecture->getParentRegister(ID_REG_X86_DI));
        auto  cx     = triton::arch::OperandWrapper(this->architecture->getParentRegister(ID_REG_X86_CX));
        auto  df     = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_DF));

        /* If the REP prefix is defined, convert REP into REPE */
        if (inst.getPrefix() == triton::arch::x86::ID_PREFIX_REP)
          inst.setPrefix(triton::arch::x86::ID_PREFIX_REPE);

        /* Check if there is a REP prefix and a counter to zero */
        if (inst.getPrefix() != triton::arch::x86::ID_PREFIX_INVALID && this->symbolicEngine->getOperandAst(cx)->evaluate().is_zero()) {
          this->controlFlow_s(inst);
          return;
        }

        /* Create symbolic operands */
        auto op1 = this->symbolicEngine->getOperandAst(inst, dst);
        auto op2 = this->symbolicEngine->getOperandAst(inst, src);
        auto op3 = this->symbolicEngine->getOperandAst(inst, index1);
        auto op4 = this->symbolicEngine->getOperandAst(inst, index2);
        auto op5 = this->symbolicEngine->getOperandAst(inst, df);

        /* Create the semantics */
        auto node1 = this->astCtxt->bvsub(op1, op2);
        auto node2 = this->astCtxt->ite(
                       this->astCtxt->equal(op5, this->astCtxt->bvfalse()),
                       this->astCtxt->bvadd(op3, this->astCtxt->bv(triton::size::qword, index1.getBitSize())),
                       this->astCtxt->bvsub(op3, this->astCtxt->bv(triton::size::qword, index1.getBitSize()))
                     );
        auto node3 = this->astCtxt->ite(
                       this->astCtxt->equal(op5, this->astCtxt->bvfalse()),
                       this->astCtxt->bvadd(op4, this->astCtxt->bv(triton::size::qword, index2.getBitSize())),
                       this->astCtxt->bvsub(op4, this->astCtxt->bv(triton::size::qword, index2.getBitSize()))
                     );

        /* Create symbolic expression */
        auto expr1 = this->symbolicEngine->createSymbolicVolatileExpression(inst, node1, "CMPSQ operation");
        auto expr2 = this->symbolicEngine->createSymbolicExpression(inst, node2, index1, "Index (SI) operation");
        auto expr3 = this->symbolicEngine->createSymbolicExpression(inst, node3, index2, "Index (DI) operation");

        /* Spread taint */
        expr1->isTainted = this->taintEngine->isTainted(dst) | this->taintEngine->isTainted(src);
        expr2->isTainted = this->taintEngine->taintUnion(index1, index1);
        expr3->isTainted = this->taintEngine->taintUnion(index2, index2);

        /* Update symbolic flags */
        this->af_s(inst, expr1, dst, op1, op2, true);
        this->cfSub_s(inst, expr1, dst, op1, op2, true);
        this->ofSub_s(inst, expr1, dst, op1, op2, true);
        this->pf_s(inst, expr1, dst, true);
        this->sf_s(inst, expr1, dst, true);
        this->zf_s(inst, expr1, dst, true);

        /* Update the symbolic control flow */
        this->controlFlow_s(inst);
      }


      void x86Semantics::cmpsw_s(triton::arch::Instruction& inst) {
        auto& dst    = inst.operands[0];
        auto& src    = inst.operands[1];
        auto  index1 = triton::arch::OperandWrapper(this->architecture->getParentRegister(ID_REG_X86_SI));
        auto  index2 = triton::arch::OperandWrapper(this->architecture->getParentRegister(ID_REG_X86_DI));
        auto  cx     = triton::arch::OperandWrapper(this->architecture->getParentRegister(ID_REG_X86_CX));
        auto  df     = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_DF));

        /* If the REP prefix is defined, convert REP into REPE */
        if (inst.getPrefix() == triton::arch::x86::ID_PREFIX_REP)
          inst.setPrefix(triton::arch::x86::ID_PREFIX_REPE);

        /* Check if there is a REP prefix and a counter to zero */
        if (inst.getPrefix() != triton::arch::x86::ID_PREFIX_INVALID && this->symbolicEngine->getOperandAst(cx)->evaluate().is_zero()) {
          this->controlFlow_s(inst);
          return;
        }

        /* Create symbolic operands */
        auto op1 = this->symbolicEngine->getOperandAst(inst, dst);
        auto op2 = this->symbolicEngine->getOperandAst(inst, src);
        auto op3 = this->symbolicEngine->getOperandAst(inst, index1);
        auto op4 = this->symbolicEngine->getOperandAst(inst, index2);
        auto op5 = this->symbolicEngine->getOperandAst(inst, df);

        /* Create the semantics */
        auto node1 = this->astCtxt->bvsub(op1, op2);
        auto node2 = this->astCtxt->ite(
                       this->astCtxt->equal(op5, this->astCtxt->bvfalse()),
                       this->astCtxt->bvadd(op3, this->astCtxt->bv(triton::size::word, index1.getBitSize())),
                       this->astCtxt->bvsub(op3, this->astCtxt->bv(triton::size::word, index1.getBitSize()))
                     );
        auto node3 = this->astCtxt->ite(
                       this->astCtxt->equal(op5, this->astCtxt->bvfalse()),
                       this->astCtxt->bvadd(op4, this->astCtxt->bv(triton::size::word, index2.getBitSize())),
                       this->astCtxt->bvsub(op4, this->astCtxt->bv(triton::size::word, index2.getBitSize()))
                     );

        /* Create symbolic expression */
        auto expr1 = this->symbolicEngine->createSymbolicVolatileExpression(inst, node1, "CMPSW operation");
        auto expr2 = this->symbolicEngine->createSymbolicExpression(inst, node2, index1, "Index (SI) operation");
        auto expr3 = this->symbolicEngine->createSymbolicExpression(inst, node3, index2, "Index (DI) operation");

        /* Spread taint */
        expr1->isTainted = this->taintEngine->isTainted(dst) | this->taintEngine->isTainted(src);
        expr2->isTainted = this->taintEngine->taintUnion(index1, index1);
        expr3->isTainted = this->taintEngine->taintUnion(index2, index2);

        /* Update symbolic flags */
        this->af_s(inst, expr1, dst, op1, op2, true);
        this->cfSub_s(inst, expr1, dst, op1, op2, true);
        this->ofSub_s(inst, expr1, dst, op1, op2, true);
        this->pf_s(inst, expr1, dst, true);
        this->sf_s(inst, expr1, dst, true);
        this->zf_s(inst, expr1, dst, true);

        /* Update the symbolic control flow */
        this->controlFlow_s(inst);
      }


      void x86Semantics::cmpxchg_s(triton::arch::Instruction& inst) {
        auto& src1  = inst.operands[0];
        auto& src2  = inst.operands[1];

        /* Create the tempory accumulator */
        triton::arch::OperandWrapper accumulator(this->architecture->getRegister(ID_REG_X86_AL));
        triton::arch::OperandWrapper accumulatorp(this->architecture->getParentRegister(ID_REG_X86_AL));

        switch (src1.getSize()) {
          case triton::size::word:
            accumulator.setRegister(arch::Register(this->architecture->getRegister(ID_REG_X86_AX)));
            break;
          case triton::size::dword:
            accumulator.setRegister(arch::Register(this->architecture->getRegister(ID_REG_X86_EAX)));
            break;
          case triton::size::qword:
            accumulator.setRegister(arch::Register(this->architecture->getRegister(ID_REG_X86_RAX)));
            break;
        }

        /* Create symbolic operands */
        auto op1  = this->symbolicEngine->getOperandAst(inst, accumulator);
        auto op2  = this->symbolicEngine->getOperandAst(inst, src1);
        auto op3  = this->symbolicEngine->getOperandAst(inst, src2);
        auto op1p = this->symbolicEngine->getOperandAst(accumulatorp);
        auto op2p = this->symbolicEngine->getRegisterAst((src1.getType() == triton::arch::OP_REG ? Register(this->architecture->getParentRegister(src1.getRegister())) : accumulatorp.getRegister()));
        auto op3p = this->symbolicEngine->getRegisterAst((src1.getType() == triton::arch::OP_REG ? Register(this->architecture->getParentRegister(src2.getRegister())) : accumulatorp.getRegister()));

        /* Create the semantics */
        auto nodeq  = this->astCtxt->equal(op1, op2);
        auto node1  = this->astCtxt->bvsub(op1, op2);
        auto node2  = this->astCtxt->ite(nodeq, op3, op2);
        auto node3  = this->astCtxt->ite(nodeq, op1, op2);
        auto node2p = this->astCtxt->ite(nodeq, op3p, op2p);
        auto node3p = this->astCtxt->ite(nodeq, op1p, op2p);

        /* Create symbolic expression */
        auto expr1 = this->symbolicEngine->createSymbolicVolatileExpression(inst, node1, "CMP operation");
        auto expr2 = this->symbolicEngine->createSymbolicVolatileExpression(inst, node2, "Temporary operation");
        auto expr3 = this->symbolicEngine->createSymbolicVolatileExpression(inst, node2p, "Temporary operation");
        auto expr4 = this->symbolicEngine->createSymbolicVolatileExpression(inst, node3, "Temporary operation");
        auto expr5 = this->symbolicEngine->createSymbolicVolatileExpression(inst, node3p, "Temporary operation");

        triton::engines::symbolic::SharedSymbolicExpression expr6 = nullptr;
        triton::engines::symbolic::SharedSymbolicExpression expr7 = nullptr;

        /* Destination */
        if (nodeq->evaluate() == false && src1.getType() == triton::arch::OP_REG) {
          const auto& src1p  = this->architecture->getParentRegister(src1.getRegister());
          expr6 = this->symbolicEngine->createSymbolicRegisterExpression(inst, node2p, src1p, "XCHG operation");
        } else
          expr6 = this->symbolicEngine->createSymbolicExpression(inst, node2, src1, "XCHG operation");

        /* Accumulator */
        if (nodeq->evaluate() == false)
          expr7 = this->symbolicEngine->createSymbolicExpression(inst, node3, accumulator, "XCHG operation");

        /* Spread taint */
        expr1->isTainted = this->taintEngine->isTainted(accumulator) | this->taintEngine->isTainted(src1);
        expr2->isTainted = expr1->isTainted;
        expr3->isTainted = expr1->isTainted;
        expr4->isTainted = expr1->isTainted;
        expr5->isTainted = expr1->isTainted;
        expr6->isTainted = this->taintEngine->taintAssignment(src1, src2);
        if (nodeq->evaluate() == false)
          expr7->isTainted = this->taintEngine->taintAssignment(accumulator, src1);

        /* Update symbolic flags */
        this->af_s(inst, expr1, accumulator, op1, op2, true);
        this->cfSub_s(inst, expr1, accumulator, op1, op2, true);
        this->ofSub_s(inst, expr1, accumulator, op1, op2, true);
        this->pf_s(inst, expr1, accumulator, true);
        this->sf_s(inst, expr1, accumulator, true);
        this->zf_s(inst, expr1, accumulator, true);

        /* Update the symbolic control flow */
        this->controlFlow_s(inst);
      }


      void x86Semantics::cmpxchg16b_s(triton::arch::Instruction& inst) {
        auto& src1 = inst.operands[0];
        auto  src2 = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_RDX));
        auto  src3 = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_RAX));
        auto  src4 = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_RCX));
        auto  src5 = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_RBX));

        /* Create symbolic operands */
        auto op1 = this->symbolicEngine->getOperandAst(inst, src1);
        auto op2 = this->symbolicEngine->getOperandAst(inst, src2);
        auto op3 = this->symbolicEngine->getOperandAst(inst, src3);
        auto op4 = this->symbolicEngine->getOperandAst(inst, src4);
        auto op5 = this->symbolicEngine->getOperandAst(inst, src5);

        /* Create the semantics */
        /* CMP8B */
        auto node1 = this->astCtxt->bvsub(this->astCtxt->concat(op2, op3), op1);
        /* Destination */
        auto node2 = this->astCtxt->ite(this->astCtxt->equal(node1, this->astCtxt->bv(0, triton::bitsize::dqword)), this->astCtxt->concat(op4, op5), op1);
        /* EDX:EAX */
        auto node3 = this->astCtxt->ite(this->astCtxt->equal(node1, this->astCtxt->bv(0, triton::bitsize::dqword)), this->astCtxt->concat(op2, op3), op1);

        /* Create symbolic expression */
        auto expr1 = this->symbolicEngine->createSymbolicVolatileExpression(inst, node1, "CMP operation");
        auto expr2 = this->symbolicEngine->createSymbolicExpression(inst, node2, src1, "XCHG16B memory operation");
        auto expr3 = this->symbolicEngine->createSymbolicExpression(inst, this->astCtxt->extract(127, 64, node3), src2, "XCHG16B RDX operation");
        auto expr4 = this->symbolicEngine->createSymbolicExpression(inst, this->astCtxt->extract(63, 0, node3), src3, "XCHG16B RAX operation");

        /* Spread taint */
        expr1->isTainted = this->taintEngine->isTainted(src1) | this->taintEngine->isTainted(src2) | this->taintEngine->isTainted(src3);
        expr2->isTainted = this->taintEngine->setTaint(src1, this->taintEngine->isTainted(src2) | this->taintEngine->isTainted(src3));
        expr3->isTainted = this->taintEngine->taintAssignment(src2, src1);
        expr4->isTainted = this->taintEngine->taintAssignment(src3, src1);

        /* Update symbolic flags */
        this->zf_s(inst, expr1, src1, true);

        /* Update the symbolic control flow */
        this->controlFlow_s(inst);
      }


      void x86Semantics::cmpxchg8b_s(triton::arch::Instruction& inst) {
        auto& src1  = inst.operands[0];
        auto  src2  = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_EDX));
        auto  src3  = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_EAX));
        auto  src4  = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_ECX));
        auto  src5  = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_EBX));
        auto  src2p = triton::arch::OperandWrapper(this->architecture->getParentRegister(ID_REG_X86_EDX));
        auto  src3p = triton::arch::OperandWrapper(this->architecture->getParentRegister(ID_REG_X86_EAX));

        /* Create symbolic operands */
        auto op1  = this->symbolicEngine->getOperandAst(inst, src1);
        auto op2  = this->symbolicEngine->getOperandAst(inst, src2);
        auto op3  = this->symbolicEngine->getOperandAst(inst, src3);
        auto op4  = this->symbolicEngine->getOperandAst(inst, src4);
        auto op5  = this->symbolicEngine->getOperandAst(inst, src5);
        auto op2p = this->symbolicEngine->getOperandAst(inst, src2p);
        auto op3p = this->symbolicEngine->getOperandAst(inst, src3p);

        /* Create the semantics */
        /* CMP8B */
        auto node1 = this->astCtxt->bvsub(this->astCtxt->concat(op2, op3), op1);
        /* Destination */
        auto node2 = this->astCtxt->ite(this->astCtxt->equal(node1, this->astCtxt->bv(0, triton::bitsize::qword)), this->astCtxt->concat(op4, op5), op1);
        /* EDX:EAX */
        auto node3  = this->astCtxt->ite(this->astCtxt->equal(node1, this->astCtxt->bv(0, triton::bitsize::qword)), this->astCtxt->concat(op2, op3), op1);
        auto node3p = this->astCtxt->ite(
                        this->astCtxt->equal(
                          node1,
                          this->astCtxt->bv(0, triton::bitsize::qword)),
                          this->astCtxt->concat(op2p, op3p),
                          this->astCtxt->zx(src2p.getBitSize() + src3p.getBitSize() - src1.getBitSize(), op1)
                      );

        /* Create symbolic expression */
        auto expr1 = this->symbolicEngine->createSymbolicVolatileExpression(inst, node1, "CMP operation");
        auto expr2 = this->symbolicEngine->createSymbolicExpression(inst, node2, src1, "XCHG8B memory operation");
        auto expr3 = this->symbolicEngine->createSymbolicVolatileExpression(inst, node3, "Temporary operation");
        auto expr4 = this->symbolicEngine->createSymbolicVolatileExpression(inst, node3p, "Temporary operation");

        triton::engines::symbolic::SharedSymbolicExpression expr5 = nullptr;
        triton::engines::symbolic::SharedSymbolicExpression expr6 = nullptr;

        /* EDX */
        if (node1->evaluate() == 0)
          expr5 = this->symbolicEngine->createSymbolicExpression(inst, this->astCtxt->extract((src2p.getBitSize() * 2 - 1), src2p.getBitSize(), node3p), src2p, "XCHG8B EDX operation");
        else
          expr5 = this->symbolicEngine->createSymbolicExpression(inst, this->astCtxt->extract(63, 32, node3), src2, "XCHG8B EDX operation");

        /* EAX */
        if (node1->evaluate() == 0)
          expr6 = this->symbolicEngine->createSymbolicExpression(inst, this->astCtxt->extract(src2p.getBitSize() - 1, 0, node3p), src3p, "XCHG8B EAX operation");
        else
          expr6 = this->symbolicEngine->createSymbolicExpression(inst, this->astCtxt->extract(31, 0, node3), src3, "XCHG8B EAX operation");

        /* Spread taint */
        expr1->isTainted = this->taintEngine->isTainted(src1) | this->taintEngine->isTainted(src2) | this->taintEngine->isTainted(src3);
        expr2->isTainted = this->taintEngine->setTaint(src1, this->taintEngine->isTainted(src2) | this->taintEngine->isTainted(src3));
        expr3->isTainted = this->taintEngine->isTainted(src1) | this->taintEngine->isTainted(src2) | this->taintEngine->isTainted(src3);
        expr4->isTainted = this->taintEngine->isTainted(src1) | this->taintEngine->isTainted(src2) | this->taintEngine->isTainted(src3);
        expr5->isTainted = this->taintEngine->taintAssignment(src2, src1);
        expr6->isTainted = this->taintEngine->taintAssignment(src3, src1);

        /* Update symbolic flags */
        this->zf_s(inst, expr1, src1, true);

        /* Update the symbolic control flow */
        this->controlFlow_s(inst);
      }


      void x86Semantics::cpuid_s(triton::arch::Instruction& inst) {
        auto src  = triton::arch::OperandWrapper(this->architecture->getParentRegister(ID_REG_X86_AX));
        auto dst1 = triton::arch::OperandWrapper(this->architecture->getParentRegister(ID_REG_X86_AX));
        auto dst2 = triton::arch::OperandWrapper(this->architecture->getParentRegister(ID_REG_X86_BX));
        auto dst3 = triton::arch::OperandWrapper(this->architecture->getParentRegister(ID_REG_X86_CX));
        auto dst4 = triton::arch::OperandWrapper(this->architecture->getParentRegister(ID_REG_X86_DX));

        /* Create symbolic operands */
        auto op1 = this->symbolicEngine->getOperandAst(inst, src);

        /* Create the semantics */
        triton::ast::SharedAbstractNode node1 = nullptr;
        triton::ast::SharedAbstractNode node2 = nullptr;
        triton::ast::SharedAbstractNode node3 = nullptr;
        triton::ast::SharedAbstractNode node4 = nullptr;

        /* In this case, we concretize the AX option */
        switch (static_cast<triton::uint32>(op1->evaluate())) {
          case 0:
            node1 = this->astCtxt->bv(0x0000000d, dst1.getBitSize());
            node2 = this->astCtxt->bv(0x756e6547, dst2.getBitSize());
            node3 = this->astCtxt->bv(0x6c65746e, dst3.getBitSize());
            node4 = this->astCtxt->bv(0x49656e69, dst4.getBitSize());
            break;
          case 1:
            node1 = this->astCtxt->bv(0x000306a9, dst1.getBitSize());
            node2 = this->astCtxt->bv(0x02100800, dst2.getBitSize());
            node3 = this->astCtxt->bv(0x7fbae3ff, dst3.getBitSize());
            node4 = this->astCtxt->bv(0xbfebfbff, dst4.getBitSize());
            break;
          case 2:
            node1 = this->astCtxt->bv(0x76035a01, dst1.getBitSize());
            node2 = this->astCtxt->bv(0x00f0b2ff, dst2.getBitSize());
            node3 = this->astCtxt->bv(0x00000000, dst3.getBitSize());
            node4 = this->astCtxt->bv(0x00ca0000, dst4.getBitSize());
            break;
          case 3:
            node1 = this->astCtxt->bv(0x00000000, dst1.getBitSize());
            node2 = this->astCtxt->bv(0x00000000, dst2.getBitSize());
            node3 = this->astCtxt->bv(0x00000000, dst3.getBitSize());
            node4 = this->astCtxt->bv(0x00000000, dst4.getBitSize());
            break;
          case 4:
            node1 = this->astCtxt->bv(0x1c004121, dst1.getBitSize());
            node2 = this->astCtxt->bv(0x01c0003f, dst2.getBitSize());
            node3 = this->astCtxt->bv(0x0000003f, dst3.getBitSize());
            node4 = this->astCtxt->bv(0x00000000, dst4.getBitSize());
            break;
          case 5:
            node1 = this->astCtxt->bv(0x00000040, dst1.getBitSize());
            node2 = this->astCtxt->bv(0x00000040, dst2.getBitSize());
            node3 = this->astCtxt->bv(0x00000003, dst3.getBitSize());
            node4 = this->astCtxt->bv(0x00021120, dst4.getBitSize());
            break;
          case 0x80000000:
            node1 = this->astCtxt->bv(0x80000008, dst1.getBitSize());
            node2 = this->astCtxt->bv(0x00000000, dst2.getBitSize());
            node3 = this->astCtxt->bv(0x00000000, dst3.getBitSize());
            node4 = this->astCtxt->bv(0x00000000, dst4.getBitSize());
            break;
          case 0x80000001:
            node1 = this->astCtxt->bv(0x00000000, dst1.getBitSize());
            node2 = this->astCtxt->bv(0x00000000, dst2.getBitSize());
            node3 = this->astCtxt->bv(0x00000001, dst3.getBitSize());
            node4 = this->astCtxt->bv(0x28100800, dst4.getBitSize());
            break;
          case 0x80000002:
            node1 = this->astCtxt->bv(0x20202020, dst1.getBitSize());
            node2 = this->astCtxt->bv(0x49202020, dst2.getBitSize());
            node3 = this->astCtxt->bv(0x6c65746e, dst3.getBitSize());
            node4 = this->astCtxt->bv(0x20295228, dst4.getBitSize());
            break;
          case 0x80000003:
            node1 = this->astCtxt->bv(0x65726f43, dst1.getBitSize());
            node2 = this->astCtxt->bv(0x294d5428, dst2.getBitSize());
            node3 = this->astCtxt->bv(0x2d376920, dst3.getBitSize());
            node4 = this->astCtxt->bv(0x30323533, dst4.getBitSize());
            break;
          case 0x80000004:
            node1 = this->astCtxt->bv(0x5043204d, dst1.getBitSize());
            node2 = this->astCtxt->bv(0x20402055, dst2.getBitSize());
            node3 = this->astCtxt->bv(0x30392e32, dst3.getBitSize());
            node4 = this->astCtxt->bv(0x007a4847, dst4.getBitSize());
            break;
          case 0x80000005:
            node1 = this->astCtxt->bv(0x00000000, dst1.getBitSize());
            node2 = this->astCtxt->bv(0x00000000, dst2.getBitSize());
            node3 = this->astCtxt->bv(0x00000000, dst3.getBitSize());
            node4 = this->astCtxt->bv(0x00000000, dst4.getBitSize());
            break;
          case 0x80000006:
            node1 = this->astCtxt->bv(0x00000000, dst1.getBitSize());
            node2 = this->astCtxt->bv(0x00000000, dst2.getBitSize());
            node3 = this->astCtxt->bv(0x01006040, dst3.getBitSize());
            node4 = this->astCtxt->bv(0x00000000, dst4.getBitSize());
            break;
          case 0x80000007:
            node1 = this->astCtxt->bv(0x00000000, dst1.getBitSize());
            node2 = this->astCtxt->bv(0x00000000, dst2.getBitSize());
            node3 = this->astCtxt->bv(0x00000000, dst3.getBitSize());
            node4 = this->astCtxt->bv(0x00000100, dst4.getBitSize());
            break;
          case 0x80000008:
            node1 = this->astCtxt->bv(0x00003024, dst1.getBitSize());
            node2 = this->astCtxt->bv(0x00000000, dst2.getBitSize());
            node3 = this->astCtxt->bv(0x00000000, dst3.getBitSize());
            node4 = this->astCtxt->bv(0x00000000, dst4.getBitSize());
            break;
          default:
            node1 = this->astCtxt->bv(0x00000007, dst1.getBitSize());
            node2 = this->astCtxt->bv(0x00000340, dst2.getBitSize());
            node3 = this->astCtxt->bv(0x00000340, dst3.getBitSize());
            node4 = this->astCtxt->bv(0x00000000, dst4.getBitSize());
            break;
        }

        /* Create symbolic expression */
        auto expr1 = this->symbolicEngine->createSymbolicExpression(inst, node1, dst1, "CPUID AX operation");
        auto expr2 = this->symbolicEngine->createSymbolicExpression(inst, node2, dst2, "CPUID BX operation");
        auto expr3 = this->symbolicEngine->createSymbolicExpression(inst, node3, dst3, "CPUID CX operation");
        auto expr4 = this->symbolicEngine->createSymbolicExpression(inst, node4, dst4, "CPUID DX operation");

        /* Spread taint */
        expr1->isTainted = this->taintEngine->setTaintRegister(this->architecture->getParentRegister(ID_REG_X86_AX), false);
        expr2->isTainted = this->taintEngine->setTaintRegister(this->architecture->getParentRegister(ID_REG_X86_BX), false);
        expr3->isTainted = this->taintEngine->setTaintRegister(this->architecture->getParentRegister(ID_REG_X86_CX), false);
        expr4->isTainted = this->taintEngine->setTaintRegister(this->architecture->getParentRegister(ID_REG_X86_DX), false);

        /* Update the symbolic control flow */
        this->controlFlow_s(inst);
      }


      void x86Semantics::cqo_s(triton::arch::Instruction& inst) {
        auto dst = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_RDX));
        auto src = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_RAX));

        /* Create symbolic operands */
        auto op1 = this->symbolicEngine->getOperandAst(inst, src);

        /* Create the semantics - TMP = 128 bitvec (RDX:RAX) */
        auto node1 = this->astCtxt->sx(triton::bitsize::qword, op1);

        /* Create symbolic expression */
        auto expr1 = this->symbolicEngine->createSymbolicVolatileExpression(inst, node1, "Temporary variable");

        /* Spread taint */
        expr1->isTainted = this->taintEngine->isRegisterTainted(this->architecture->getRegister(ID_REG_X86_RAX));

        /* Create the semantics - RDX = TMP[127...64] */
        auto node2 = this->astCtxt->extract(triton::bitsize::dqword-1, triton::bitsize::qword, this->astCtxt->reference(expr1));

        /* Create symbolic expression */
        auto expr2 = this->symbolicEngine->createSymbolicExpression(inst, node2, dst, "CQO operation");

        /* Spread taint */
        expr2->isTainted = this->taintEngine->taintAssignment(dst, src);

        /* Update the symbolic control flow */
        this->controlFlow_s(inst);
      }


      void x86Semantics::sseConvert_s(triton::arch::Instruction& inst) {
        using C = SseConversion;
        auto& ops = inst.operands;

        /* Lane conversions */
        const C singleToDouble = {C::FLOAT_TO_FLOAT, 8, 23, 11, 52};
        const C intToDouble    = {C::INT_TO_FLOAT, 0, 0, 11, 52};

        /* Lanes of a VEX packed form, from its destination */
        auto dstLanes  = [&](triton::uint32 laneSize) { return ops[0].getBitSize() / laneSize; };

        switch (inst.getType()) {
          /* Exact conversions */
          case ID_INS_CVTPS2PD:    this->ssePackedConvert_s(inst, singleToDouble, 32, 2,            false, false, "CVTPS2PD operation");   break;
          case ID_INS_VCVTPS2PD:   this->ssePackedConvert_s(inst, singleToDouble, 32, dstLanes(64), false, true,  "VCVTPS2PD operation");  break;
          case ID_INS_CVTSS2SD:    this->sseScalarConvert_s(inst, singleToDouble, 32, false, "CVTSS2SD operation");                       break;
          case ID_INS_VCVTSS2SD:   this->sseScalarConvert_s(inst, singleToDouble, 32, true,  "VCVTSS2SD operation");                      break;
          case ID_INS_CVTDQ2PD:    this->ssePackedConvert_s(inst, intToDouble,    32, 2,            false, false, "CVTDQ2PD operation");   break;
          case ID_INS_VCVTDQ2PD:   this->ssePackedConvert_s(inst, intToDouble,    32, dstLanes(64), false, true,  "VCVTDQ2PD operation");  break;
          case ID_INS_CVTPI2PD:    this->ssePackedConvert_s(inst, intToDouble,    32, 2,            false, false, "CVTPI2PD operation");   break;

          default:
            throw triton::exceptions::Semantics("x86Semantics::sseConvert_s(): Invalid instruction.");
        }
      }


      void x86Semantics::cwd_s(triton::arch::Instruction& inst) {
        auto dst = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_DX));
        auto src = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_AX));

        /* Create symbolic operands */
        auto op1 = this->symbolicEngine->getOperandAst(inst, src);

        /* Create the semantics - TMP = 32 bitvec (DX:AX) */
        auto node1 = this->astCtxt->sx(triton::bitsize::word, op1);

        /* Create symbolic expression */
        auto expr1 = this->symbolicEngine->createSymbolicVolatileExpression(inst, node1, "Temporary variable");

        /* Spread taint */
        expr1->isTainted = this->taintEngine->isRegisterTainted(this->architecture->getRegister(ID_REG_X86_AX));

        /* Create the semantics - DX = TMP[31...16] */
        auto node2 = this->astCtxt->extract(triton::bitsize::dword-1, triton::bitsize::word, this->astCtxt->reference(expr1));

        /* Create symbolic expression */
        auto expr2 = this->symbolicEngine->createSymbolicExpression(inst, node2, dst, "CWD operation");

        /* Spread taint */
        expr2->isTainted = this->taintEngine->taintAssignment(dst, src);

        /* Update the symbolic control flow */
        this->controlFlow_s(inst);
      }


      void x86Semantics::cwde_s(triton::arch::Instruction& inst) {
        auto dst = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_EAX));

        /* Create symbolic operands */
        auto op1 = this->symbolicEngine->getOperandAst(inst, dst);

        /* Create the semantics */
        auto node = this->astCtxt->sx(triton::bitsize::word, this->astCtxt->extract(triton::bitsize::word-1, 0, op1));

        /* Create symbolic expression */
        auto expr = this->symbolicEngine->createSymbolicExpression(inst, node, dst, "CWDE operation");

        /* Spread taint */
        expr->isTainted = this->taintEngine->taintAssignment(dst, dst);

        /* Update the symbolic control flow */
        this->controlFlow_s(inst);
      }


      void x86Semantics::dec_s(triton::arch::Instruction& inst) {
        auto& dst = inst.operands[0];

        /* Create symbolic operands */
        auto op1 = this->symbolicEngine->getOperandAst(inst, dst);
        auto op2 = this->astCtxt->bv(1, dst.getBitSize());

        /* Create the semantics */
        auto node = this->astCtxt->bvsub(op1, op2);

        /* Create symbolic expression */
        auto expr = this->symbolicEngine->createSymbolicExpression(inst, node, dst, "DEC operation");

        /* Spread taint */
        expr->isTainted = this->taintEngine->taintUnion(dst, dst);

        /* Update symbolic flags */
        this->af_s(inst, expr, dst, op1, op2);
        this->ofSub_s(inst, expr, dst, op1, op2);
        this->pf_s(inst, expr, dst);
        this->sf_s(inst, expr, dst);
        this->zf_s(inst, expr, dst);

        /* Update the symbolic control flow */
        this->controlFlow_s(inst);
      }


      void x86Semantics::div_s(triton::arch::Instruction& inst) {
        auto& src = inst.operands[0];

        /* Create symbolic operands */
        auto divisor = this->symbolicEngine->getOperandAst(inst, src);

        /* Create symbolic expression */
        switch (src.getSize()) {

          case triton::size::byte: {
            /* AX */
            auto ax = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_AX));
            auto dividend = this->symbolicEngine->getOperandAst(inst, ax);
            /* res = AX / Source */
            auto result = this->astCtxt->bvudiv(dividend, this->astCtxt->zx(triton::bitsize::byte, divisor));
            /* mod = AX % Source */
            auto mod = this->astCtxt->bvurem(dividend, this->astCtxt->zx(triton::bitsize::byte, divisor));
            /* AH = mod */
            /* AL = res */
            auto node = this->astCtxt->concat(
                          this->astCtxt->extract((triton::bitsize::byte - 1), 0, mod),   /* AH = mod */
                          this->astCtxt->extract((triton::bitsize::byte - 1), 0, result) /* AL = res */
                        );
            /* Create symbolic expression */
            auto expr = this->symbolicEngine->createSymbolicExpression(inst, node, ax, "DIV operation");
            /* Apply the taint */
            expr->isTainted = this->taintEngine->taintUnion(ax, src);
            /* Divide error */
            if (result->evaluate() > 0xff) {
              this->exception = triton::arch::FAULT_DE;
              return;
            }
            break;
          }

          case triton::size::word: {
            /* DX:AX */
            auto dx = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_DX));
            auto ax = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_AX));
            auto dividend = this->astCtxt->concat(this->symbolicEngine->getOperandAst(inst, dx), this->symbolicEngine->getOperandAst(inst, ax));
            /* res = DX:AX / Source */
            auto temp = this->astCtxt->bvudiv(dividend, this->astCtxt->zx(triton::bitsize::word, divisor));
            auto result = this->astCtxt->extract((triton::bitsize::word - 1), 0, temp);
            /* mod = DX:AX % Source */
            auto mod = this->astCtxt->extract((triton::bitsize::word - 1), 0, this->astCtxt->bvurem(dividend, this->astCtxt->zx(triton::bitsize::word, divisor)));
            /* Create the symbolic expression for AX */
            auto expr1 = this->symbolicEngine->createSymbolicExpression(inst, result, ax, "DIV operation");
            /* Apply the taint for AX */
            expr1->isTainted = this->taintEngine->taintUnion(ax, src);
            /* Create the symbolic expression for DX */
            auto expr2 = this->symbolicEngine->createSymbolicExpression(inst, mod, dx, "DIV operation");
            /* Apply the taint for DX */
            expr2->isTainted = this->taintEngine->taintUnion(dx, src);
            /* Divide error */
            if (temp->evaluate() > 0xffff) {
              this->exception = triton::arch::FAULT_DE;
              return;
            }
            break;
          }

          case triton::size::dword: {
            /* EDX:EAX */
            auto edx = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_EDX));
            auto eax = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_EAX));
            auto dividend = this->astCtxt->concat(this->symbolicEngine->getOperandAst(inst, edx), this->symbolicEngine->getOperandAst(inst, eax));
            /* res = EDX:EAX / Source */
            auto temp = this->astCtxt->bvudiv(dividend, this->astCtxt->zx(triton::bitsize::dword, divisor));
            auto result = this->astCtxt->extract((triton::bitsize::dword - 1), 0, temp);
            /* mod = EDX:EAX % Source */
            auto mod = this->astCtxt->extract((triton::bitsize::dword - 1), 0, this->astCtxt->bvurem(dividend, this->astCtxt->zx(triton::bitsize::dword, divisor)));
            /* Create the symbolic expression for EAX */
            auto expr1 = this->symbolicEngine->createSymbolicExpression(inst, result, eax, "DIV operation");
            /* Apply the taint for EAX */
            expr1->isTainted = this->taintEngine->taintUnion(eax, src);
            /* Create the symbolic expression for EDX */
            auto expr2 = this->symbolicEngine->createSymbolicExpression(inst, mod, edx, "DIV operation");
            /* Apply the taint for EDX */
            expr2->isTainted = this->taintEngine->taintUnion(edx, src);
            /* Divide error */
            if (temp->evaluate() > 0xffffffff) {
              this->exception = triton::arch::FAULT_DE;
              return;
            }
            break;
          }

          case triton::size::qword: {
            /* RDX:RAX */
            auto rdx = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_RDX));
            auto rax = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_RAX));
            auto dividend = this->astCtxt->concat(this->symbolicEngine->getOperandAst(inst, rdx), this->symbolicEngine->getOperandAst(inst, rax));
            /* res = RDX:RAX / Source */
            auto temp = this->astCtxt->bvudiv(dividend, this->astCtxt->zx(triton::bitsize::qword, divisor));
            auto result = this->astCtxt->extract((triton::bitsize::qword - 1), 0, temp);
            /* mod = RDX:RAX % Source */
            auto mod = this->astCtxt->extract((triton::bitsize::qword - 1), 0, this->astCtxt->bvurem(dividend, this->astCtxt->zx(triton::bitsize::qword, divisor)));
            /* Create the symbolic expression for RAX */
            auto expr1 = this->symbolicEngine->createSymbolicExpression(inst, result, rax, "DIV operation");
            /* Apply the taint for EAX */
            expr1->isTainted = this->taintEngine->taintUnion(rax, src);
            /* Create the symbolic expression for RDX */
            auto expr2 = this->symbolicEngine->createSymbolicExpression(inst, mod, rdx, "DIV operation");
            /* Apply the taint for EDX */
            expr2->isTainted = this->taintEngine->taintUnion(rdx, src);
            /* Divide error */
            if (temp->evaluate() > 0xffffffffffffffff) {
              this->exception = triton::arch::FAULT_DE;
              return;
            }
            break;
          }

        }

        /* Tag undefined flags */
        this->undefined_s(inst, this->architecture->getRegister(ID_REG_X86_AF));
        this->undefined_s(inst, this->architecture->getRegister(ID_REG_X86_CF));
        this->undefined_s(inst, this->architecture->getRegister(ID_REG_X86_OF));
        this->undefined_s(inst, this->architecture->getRegister(ID_REG_X86_PF));
        this->undefined_s(inst, this->architecture->getRegister(ID_REG_X86_SF));
        this->undefined_s(inst, this->architecture->getRegister(ID_REG_X86_ZF));

        /* Return an exception if the divisor is zero */
        if (divisor->evaluate() == 0) {
          this->exception = triton::arch::FAULT_DE;
          return;
        }

        /* Update the symbolic control flow */
        this->controlFlow_s(inst);
      }


      void x86Semantics::endbr32_s(triton::arch::Instruction& inst) {
        /* Update the symbolic control flow */
        this->controlFlow_s(inst);
      }


      void x86Semantics::endbr64_s(triton::arch::Instruction& inst) {
        /* Update the symbolic control flow */
        this->controlFlow_s(inst);
      }


      void x86Semantics::extractps_s(triton::arch::Instruction& inst) {
        auto& dst  = inst.operands[0];
        auto& src1 = inst.operands[1];
        auto& src2 = inst.operands[2];

        /* Create symbolic operands */
        auto op2 = this->symbolicEngine->getOperandAst(inst, src1);
        auto op3 = this->symbolicEngine->getOperandAst(inst, src2);

        /* Create the semantics */
        auto node = this->astCtxt->extract(triton::bitsize::dword-1, 0,
                      this->astCtxt->bvlshr(
                        op2,
                        this->astCtxt->bvmul(
                          this->astCtxt->zx(126, this->astCtxt->extract(1, 0, op3)),
                          this->astCtxt->bv(triton::bitsize::dword, triton::bitsize::dqword)
                        )
                      )
                    );

        switch (dst.getBitSize()) {
          case triton::bitsize::dword:
            break;
          case triton::bitsize::qword:
            node = this->astCtxt->zx(triton::bitsize::dword, node);
            break;
          default:
            throw triton::exceptions::Semantics("x86Semantics::extractps_s(): Invalid destination operand.");
        }

        /* Create symbolic expression */
        auto expr = this->symbolicEngine->createSymbolicExpression(inst, node, dst, "EXTRACTPS operation");

        /* Spread taint */
        expr->isTainted = this->taintEngine->taintAssignment(dst, src1);

        /* Update the symbolic control flow */
        this->controlFlow_s(inst);
      }


      void x86Semantics::fxrstor_s(triton::arch::Instruction& inst) {
        /* Fetch the current architecture */
        auto arch = this->architecture->getArchitecture();

        /* Determine if we are executing in 64 bit mode */
        auto is64bits = arch == triton::arch::architecture_e::ARCH_X86_64;

        /* Fetch the memory operand */
        auto& dst = inst.operands[0];
        auto& mem = dst.getMemory();
        auto m512byte = mem.getAddress();

        /* Check if the address is on a 16-byte boundary */
        if (m512byte & 0xF) {
          this->exception = triton::arch::FAULT_GP;
          return;
        }

        /* Fetch the FPU, STX, SSE, EFER and CS implicit operands */
        auto fcw        = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_FCW));
        auto fsw        = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_FSW));
        auto ftw        = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_FTW));
        auto fop        = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_FOP));
        auto fip        = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_FIP));
        auto fcs        = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_FCS));
        auto fdp        = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_FDP));
        auto fds        = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_FDS));
        auto mxcsr      = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_MXCSR));
        auto mxcsr_mask = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_MXCSR_MASK));
        auto st0        = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_ST0));
        auto st1        = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_ST1));
        auto st2        = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_ST2));
        auto st3        = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_ST3));
        auto st4        = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_ST4));
        auto st5        = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_ST5));
        auto st6        = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_ST6));
        auto st7        = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_ST7));
        auto xmm0       = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_XMM0));
        auto xmm1       = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_XMM1));
        auto xmm2       = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_XMM2));
        auto xmm3       = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_XMM3));
        auto xmm4       = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_XMM4));
        auto xmm5       = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_XMM5));
        auto xmm6       = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_XMM6));
        auto xmm7       = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_XMM7));
        auto ffxsr      = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_EFER_FFXSR));
        auto cs         = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_CS));

        /* Fetch the implicit memory slots for the 'Non-64-bit Mode Layout' */
        auto fcw_addr         = triton::arch::OperandWrapper(triton::arch::MemoryAccess(m512byte + 0, fcw.getSize()));
        auto fsw_addr         = triton::arch::OperandWrapper(triton::arch::MemoryAccess(m512byte + 2, fsw.getSize()));
        auto ftw_addr         = triton::arch::OperandWrapper(triton::arch::MemoryAccess(m512byte + 4, ftw.getSize() / 2));
        auto fop_addr         = triton::arch::OperandWrapper(triton::arch::MemoryAccess(m512byte + 6, fop.getSize()));
        auto fip_addr         = triton::arch::OperandWrapper(triton::arch::MemoryAccess(m512byte + 8, fip.getSize() / 2));
        auto fcs_addr         = triton::arch::OperandWrapper(triton::arch::MemoryAccess(m512byte + 12, fcs.getSize()));
        auto fdp_addr         = triton::arch::OperandWrapper(triton::arch::MemoryAccess(m512byte + 16, fdp.getSize() / 2));
        auto fds_addr         = triton::arch::OperandWrapper(triton::arch::MemoryAccess(m512byte + 20, fds.getSize()));
        auto mxcsr_addr       = triton::arch::OperandWrapper(triton::arch::MemoryAccess(m512byte + 24, mxcsr.getSize()));
        auto mxcsr_mask_addr  = triton::arch::OperandWrapper(triton::arch::MemoryAccess(m512byte + 28, mxcsr_mask.getSize()));
        auto st0_addr         = triton::arch::OperandWrapper(triton::arch::MemoryAccess(m512byte + 32,  st0.getSize()));
        auto st1_addr         = triton::arch::OperandWrapper(triton::arch::MemoryAccess(m512byte + 48,  st1.getSize()));
        auto st2_addr         = triton::arch::OperandWrapper(triton::arch::MemoryAccess(m512byte + 64,  st2.getSize()));
        auto st3_addr         = triton::arch::OperandWrapper(triton::arch::MemoryAccess(m512byte + 80,  st3.getSize()));
        auto st4_addr         = triton::arch::OperandWrapper(triton::arch::MemoryAccess(m512byte + 96,  st4.getSize()));
        auto st5_addr         = triton::arch::OperandWrapper(triton::arch::MemoryAccess(m512byte + 112, st5.getSize()));
        auto st6_addr         = triton::arch::OperandWrapper(triton::arch::MemoryAccess(m512byte + 128, st6.getSize()));
        auto st7_addr         = triton::arch::OperandWrapper(triton::arch::MemoryAccess(m512byte + 144, st7.getSize()));
        auto xmm0_addr        = triton::arch::OperandWrapper(triton::arch::MemoryAccess(m512byte + 160, xmm0.getSize()));
        auto xmm1_addr        = triton::arch::OperandWrapper(triton::arch::MemoryAccess(m512byte + 176, xmm1.getSize()));
        auto xmm2_addr        = triton::arch::OperandWrapper(triton::arch::MemoryAccess(m512byte + 192, xmm2.getSize()));
        auto xmm3_addr        = triton::arch::OperandWrapper(triton::arch::MemoryAccess(m512byte + 208, xmm3.getSize()));
        auto xmm4_addr        = triton::arch::OperandWrapper(triton::arch::MemoryAccess(m512byte + 224, xmm4.getSize()));
        auto xmm5_addr        = triton::arch::OperandWrapper(triton::arch::MemoryAccess(m512byte + 240, xmm5.getSize()));
        auto xmm6_addr        = triton::arch::OperandWrapper(triton::arch::MemoryAccess(m512byte + 256, xmm6.getSize()));
        auto xmm7_addr        = triton::arch::OperandWrapper(triton::arch::MemoryAccess(m512byte + 272, xmm7.getSize()));

        /* Create the symbolic operands */
        auto fcw_ast          = this->symbolicEngine->getOperandAst(inst, fcw_addr);
        auto fsw_ast          = this->symbolicEngine->getOperandAst(inst, fsw_addr);
        auto ftw_ast          = this->symbolicEngine->getOperandAst(inst, ftw_addr);
        auto fop_ast          = this->symbolicEngine->getOperandAst(inst, fop_addr);
        auto fip_ast          = this->astCtxt->zx(triton::bitsize::dword, this->symbolicEngine->getOperandAst(inst, fip_addr));
        auto fcs_ast          = this->symbolicEngine->getOperandAst(inst, fcs_addr);
        auto fdp_ast          = this->astCtxt->zx(triton::bitsize::dword, this->symbolicEngine->getOperandAst(inst, fdp_addr));
        auto fds_ast          = this->symbolicEngine->getOperandAst(inst, fds_addr);
        auto mxcsr_ast        = this->symbolicEngine->getOperandAst(inst, mxcsr_addr);
        auto mxcsr_mask_ast   = this->symbolicEngine->getOperandAst(inst, mxcsr_mask_addr);
        auto st0_ast          = this->symbolicEngine->getOperandAst(inst, st0_addr);
        auto st1_ast          = this->symbolicEngine->getOperandAst(inst, st1_addr);
        auto st2_ast          = this->symbolicEngine->getOperandAst(inst, st2_addr);
        auto st3_ast          = this->symbolicEngine->getOperandAst(inst, st3_addr);
        auto st4_ast          = this->symbolicEngine->getOperandAst(inst, st4_addr);
        auto st5_ast          = this->symbolicEngine->getOperandAst(inst, st5_addr);
        auto st6_ast          = this->symbolicEngine->getOperandAst(inst, st6_addr);
        auto st7_ast          = this->symbolicEngine->getOperandAst(inst, st7_addr);
        auto xmm0_ast         = this->symbolicEngine->getOperandAst(inst, xmm0_addr);
        auto xmm1_ast         = this->symbolicEngine->getOperandAst(inst, xmm1_addr);
        auto xmm2_ast         = this->symbolicEngine->getOperandAst(inst, xmm2_addr);
        auto xmm3_ast         = this->symbolicEngine->getOperandAst(inst, xmm3_addr);
        auto xmm4_ast         = this->symbolicEngine->getOperandAst(inst, xmm4_addr);
        auto xmm5_ast         = this->symbolicEngine->getOperandAst(inst, xmm5_addr);
        auto xmm6_ast         = this->symbolicEngine->getOperandAst(inst, xmm6_addr);
        auto xmm7_ast         = this->symbolicEngine->getOperandAst(inst, xmm7_addr);
        auto ffxsr_ast        = this->symbolicEngine->getOperandAst(inst, ffxsr);
        auto cs_ast           = this->symbolicEngine->getOperandAst(inst, cs);

        /* Fetch the original values for the XMM0-XMM7 registers */
        auto xmm0_orig = this->symbolicEngine->getOperandAst(inst, xmm0);
        auto xmm1_orig = this->symbolicEngine->getOperandAst(inst, xmm1);
        auto xmm2_orig = this->symbolicEngine->getOperandAst(inst, xmm2);
        auto xmm3_orig = this->symbolicEngine->getOperandAst(inst, xmm3);
        auto xmm4_orig = this->symbolicEngine->getOperandAst(inst, xmm4);
        auto xmm5_orig = this->symbolicEngine->getOperandAst(inst, xmm5);
        auto xmm6_orig = this->symbolicEngine->getOperandAst(inst, xmm6);
        auto xmm7_orig = this->symbolicEngine->getOperandAst(inst, xmm7);

        /* Check if we are running in CPL = 0 (ring 0) and if the FFXSR bit is set in EFER */
        auto cpl     = this->astCtxt->equal(this->astCtxt->extract(1, 0, cs_ast), this->astCtxt->bv(0, 2));
        auto ffx     = this->astCtxt->equal(ffxsr_ast, this->astCtxt->bv(1, 1));
        auto b64     = this->astCtxt->equal(this->astCtxt->bv(is64bits, 1), this->astCtxt->bv(1, 1));
        auto is_fast = this->astCtxt->land(this->astCtxt->land(cpl, ffx), b64);

        /* Apply the fast restore logic if needed */
        xmm0_ast = this->astCtxt->ite(is_fast, xmm0_orig, xmm0_ast);
        xmm1_ast = this->astCtxt->ite(is_fast, xmm1_orig, xmm1_ast);
        xmm2_ast = this->astCtxt->ite(is_fast, xmm2_orig, xmm2_ast);
        xmm3_ast = this->astCtxt->ite(is_fast, xmm3_orig, xmm3_ast);
        xmm4_ast = this->astCtxt->ite(is_fast, xmm4_orig, xmm4_ast);
        xmm5_ast = this->astCtxt->ite(is_fast, xmm5_orig, xmm5_ast);
        xmm6_ast = this->astCtxt->ite(is_fast, xmm6_orig, xmm6_ast);
        xmm7_ast = this->astCtxt->ite(is_fast, xmm7_orig, xmm7_ast);

        /* Fetch the abridged x87 FPU Tag Word Encoded Bits */
        auto eb_1_0   = this->astCtxt->extract(0, 0, ftw_ast);
        auto eb_3_2   = this->astCtxt->extract(1, 1, ftw_ast);
        auto eb_5_4   = this->astCtxt->extract(2, 2, ftw_ast);
        auto eb_7_6   = this->astCtxt->extract(3, 3, ftw_ast);
        auto eb_9_8   = this->astCtxt->extract(4, 4, ftw_ast);
        auto eb_11_10 = this->astCtxt->extract(5, 5, ftw_ast);
        auto eb_13_12 = this->astCtxt->extract(6, 6, ftw_ast);
        auto eb_15_14 = this->astCtxt->extract(7, 7, ftw_ast);

        /* Extract the fraction from the STX registers */
        auto fraction_st0 = this->astCtxt->extract(62, 0, st0_ast);
        auto fraction_st1 = this->astCtxt->extract(62, 0, st1_ast);
        auto fraction_st2 = this->astCtxt->extract(62, 0, st2_ast);
        auto fraction_st3 = this->astCtxt->extract(62, 0, st3_ast);
        auto fraction_st4 = this->astCtxt->extract(62, 0, st4_ast);
        auto fraction_st5 = this->astCtxt->extract(62, 0, st5_ast);
        auto fraction_st6 = this->astCtxt->extract(62, 0, st6_ast);
        auto fraction_st7 = this->astCtxt->extract(62, 0, st7_ast);

        /* Extract the integer bit from the STX registers */
        auto integer_st0 = this->astCtxt->extract(63, 63, st0_ast);
        auto integer_st1 = this->astCtxt->extract(63, 63, st1_ast);
        auto integer_st2 = this->astCtxt->extract(63, 63, st2_ast);
        auto integer_st3 = this->astCtxt->extract(63, 63, st3_ast);
        auto integer_st4 = this->astCtxt->extract(63, 63, st4_ast);
        auto integer_st5 = this->astCtxt->extract(63, 63, st5_ast);
        auto integer_st6 = this->astCtxt->extract(63, 63, st6_ast);
        auto integer_st7 = this->astCtxt->extract(63, 63, st7_ast);

        /* Extract the exponent from the STX registers */
        auto exponent_st0 = this->astCtxt->extract(79, 64, st0_ast);
        auto exponent_st1 = this->astCtxt->extract(79, 64, st1_ast);
        auto exponent_st2 = this->astCtxt->extract(79, 64, st2_ast);
        auto exponent_st3 = this->astCtxt->extract(79, 64, st3_ast);
        auto exponent_st4 = this->astCtxt->extract(79, 64, st4_ast);
        auto exponent_st5 = this->astCtxt->extract(79, 64, st5_ast);
        auto exponent_st6 = this->astCtxt->extract(79, 64, st6_ast);
        auto exponent_st7 = this->astCtxt->extract(79, 64, st7_ast);

        /* Exponent All Zeros */
        auto ea0_st0 = this->astCtxt->equal(exponent_st0, this->astCtxt->bv(0x0000, 16));
        auto ea0_st1 = this->astCtxt->equal(exponent_st1, this->astCtxt->bv(0x0000, 16));
        auto ea0_st2 = this->astCtxt->equal(exponent_st2, this->astCtxt->bv(0x0000, 16));
        auto ea0_st3 = this->astCtxt->equal(exponent_st3, this->astCtxt->bv(0x0000, 16));
        auto ea0_st4 = this->astCtxt->equal(exponent_st4, this->astCtxt->bv(0x0000, 16));
        auto ea0_st5 = this->astCtxt->equal(exponent_st5, this->astCtxt->bv(0x0000, 16));
        auto ea0_st6 = this->astCtxt->equal(exponent_st6, this->astCtxt->bv(0x0000, 16));
        auto ea0_st7 = this->astCtxt->equal(exponent_st7, this->astCtxt->bv(0x0000, 16));

        /* Exponent All Ones */
        auto ea1_st0 = this->astCtxt->equal(exponent_st0, this->astCtxt->bv(0xFFFF, 16));
        auto ea1_st1 = this->astCtxt->equal(exponent_st1, this->astCtxt->bv(0xFFFF, 16));
        auto ea1_st2 = this->astCtxt->equal(exponent_st2, this->astCtxt->bv(0xFFFF, 16));
        auto ea1_st3 = this->astCtxt->equal(exponent_st3, this->astCtxt->bv(0xFFFF, 16));
        auto ea1_st4 = this->astCtxt->equal(exponent_st4, this->astCtxt->bv(0xFFFF, 16));
        auto ea1_st5 = this->astCtxt->equal(exponent_st5, this->astCtxt->bv(0xFFFF, 16));
        auto ea1_st6 = this->astCtxt->equal(exponent_st6, this->astCtxt->bv(0xFFFF, 16));
        auto ea1_st7 = this->astCtxt->equal(exponent_st7, this->astCtxt->bv(0xFFFF, 16));

        /* Exponent Neither All Zeroes Or Ones */
        auto ena01_st0 = this->astCtxt->equal(this->astCtxt->lor(ea0_st0, ea1_st0), this->astCtxt->bvfalse());
        auto ena01_st1 = this->astCtxt->equal(this->astCtxt->lor(ea0_st1, ea1_st1), this->astCtxt->bvfalse());
        auto ena01_st2 = this->astCtxt->equal(this->astCtxt->lor(ea0_st2, ea1_st2), this->astCtxt->bvfalse());
        auto ena01_st3 = this->astCtxt->equal(this->astCtxt->lor(ea0_st3, ea1_st3), this->astCtxt->bvfalse());
        auto ena01_st4 = this->astCtxt->equal(this->astCtxt->lor(ea0_st4, ea1_st4), this->astCtxt->bvfalse());
        auto ena01_st5 = this->astCtxt->equal(this->astCtxt->lor(ea0_st5, ea1_st5), this->astCtxt->bvfalse());
        auto ena01_st6 = this->astCtxt->equal(this->astCtxt->lor(ea0_st6, ea1_st6), this->astCtxt->bvfalse());
        auto ena01_st7 = this->astCtxt->equal(this->astCtxt->lor(ea0_st7, ea1_st7), this->astCtxt->bvfalse());

        /* Integer Bit 0 */
        auto ib0_st0 = this->astCtxt->equal(integer_st0, this->astCtxt->bv(0, 1));
        auto ib0_st1 = this->astCtxt->equal(integer_st1, this->astCtxt->bv(0, 1));
        auto ib0_st2 = this->astCtxt->equal(integer_st2, this->astCtxt->bv(0, 1));
        auto ib0_st3 = this->astCtxt->equal(integer_st3, this->astCtxt->bv(0, 1));
        auto ib0_st4 = this->astCtxt->equal(integer_st4, this->astCtxt->bv(0, 1));
        auto ib0_st5 = this->astCtxt->equal(integer_st5, this->astCtxt->bv(0, 1));
        auto ib0_st6 = this->astCtxt->equal(integer_st6, this->astCtxt->bv(0, 1));
        auto ib0_st7 = this->astCtxt->equal(integer_st7, this->astCtxt->bv(0, 1));

        /* Fraction All Zeroes */
        auto fa0_st0 = this->astCtxt->equal(fraction_st0, this->astCtxt->bv(0, 63));
        auto fa0_st1 = this->astCtxt->equal(fraction_st1, this->astCtxt->bv(0, 63));
        auto fa0_st2 = this->astCtxt->equal(fraction_st2, this->astCtxt->bv(0, 63));
        auto fa0_st3 = this->astCtxt->equal(fraction_st3, this->astCtxt->bv(0, 63));
        auto fa0_st4 = this->astCtxt->equal(fraction_st4, this->astCtxt->bv(0, 63));
        auto fa0_st5 = this->astCtxt->equal(fraction_st5, this->astCtxt->bv(0, 63));
        auto fa0_st6 = this->astCtxt->equal(fraction_st6, this->astCtxt->bv(0, 63));
        auto fa0_st7 = this->astCtxt->equal(fraction_st7, this->astCtxt->bv(0, 63));

        /* Determine the x87 FPU Tag Word (Diagram at page 379 of the AMD Architecture Programmer's Manual, Volume 2: System Programming) */
        auto db_1_0 = this->astCtxt->ite(this->astCtxt->equal(eb_1_0, this->astCtxt->bv(0, 1)),
          this->astCtxt->bv(3, 2),          // Encoded x87 FPU Tag Bit = 0
          this->astCtxt->ite(ea0_st0,
            this->astCtxt->ite(ib0_st0,
              this->astCtxt->ite(fa0_st0,
                this->astCtxt->bv(1, 2),    // 'Exponent All 0' + 'Integer Bit 0' + 'Fraction All 0'
                this->astCtxt->bv(2, 2)),   // 'Exponent All 0' + 'Integer Bit 0' + 'Fraction Not All 0'
              this->astCtxt->bv(2, 2)),     // 'Exponent All 0' + 'Integer Bit 1'
            this->astCtxt->ite(ena01_st0,
              this->astCtxt->ite(ib0_st0,
                this->astCtxt->bv(2, 2),    // 'Exponent Not All 0/1' + 'Integer Bit 0'
                this->astCtxt->bv(0, 2)),   // 'Exponent Not All 0/1' + 'Integer Bit 1'
              this->astCtxt->bv(2, 2))));   // 'Exponent All 1'

        auto db_3_2 = this->astCtxt->ite(this->astCtxt->equal(eb_3_2, this->astCtxt->bv(0, 1)),
          this->astCtxt->bv(3, 2),          // Encoded x87 FPU Tag Bit = 0
          this->astCtxt->ite(ea0_st1,
            this->astCtxt->ite(ib0_st1,
              this->astCtxt->ite(fa0_st1,
                this->astCtxt->bv(1, 2),    // 'Exponent All 0' + 'Integer Bit 0' + 'Fraction All 0'
                this->astCtxt->bv(2, 2)),   // 'Exponent All 0' + 'Integer Bit 0' + 'Fraction Not All 0'
              this->astCtxt->bv(2, 2)),     // 'Exponent All 0' + 'Integer Bit 1'
            this->astCtxt->ite(ena01_st1,
              this->astCtxt->ite(ib0_st1,
                this->astCtxt->bv(2, 2),    // 'Exponent Not All 0/1' + 'Integer Bit 0'
                this->astCtxt->bv(0, 2)),   // 'Exponent Not All 0/1' + 'Integer Bit 1'
              this->astCtxt->bv(2, 2))));   // 'Exponent All 1'

        auto db_5_4 = this->astCtxt->ite(this->astCtxt->equal(eb_5_4, this->astCtxt->bv(0, 1)),
          this->astCtxt->bv(3, 2),          // Encoded x87 FPU Tag Bit = 0
          this->astCtxt->ite(ea0_st2,
            this->astCtxt->ite(ib0_st2,
              this->astCtxt->ite(fa0_st2,
                this->astCtxt->bv(1, 2),    // 'Exponent All 0' + 'Integer Bit 0' + 'Fraction All 0'
                this->astCtxt->bv(2, 2)),   // 'Exponent All 0' + 'Integer Bit 0' + 'Fraction Not All 0'
              this->astCtxt->bv(2, 2)),     // 'Exponent All 0' + 'Integer Bit 1'
            this->astCtxt->ite(ena01_st2,
              this->astCtxt->ite(ib0_st2,
                this->astCtxt->bv(2, 2),    // 'Exponent Not All 0/1' + 'Integer Bit 0'
                this->astCtxt->bv(0, 2)),   // 'Exponent Not All 0/1' + 'Integer Bit 1'
              this->astCtxt->bv(2, 2))));   // 'Exponent All 1'

        auto db_7_6 = this->astCtxt->ite(this->astCtxt->equal(eb_7_6, this->astCtxt->bv(0, 1)),
          this->astCtxt->bv(3, 2),          // Encoded x87 FPU Tag Bit = 0
          this->astCtxt->ite(ea0_st3,
            this->astCtxt->ite(ib0_st3,
              this->astCtxt->ite(fa0_st3,
                this->astCtxt->bv(1, 2),    // 'Exponent All 0' + 'Integer Bit 0' + 'Fraction All 0'
                this->astCtxt->bv(2, 2)),   // 'Exponent All 0' + 'Integer Bit 0' + 'Fraction Not All 0'
              this->astCtxt->bv(2, 2)),     // 'Exponent All 0' + 'Integer Bit 1'
            this->astCtxt->ite(ena01_st3,
              this->astCtxt->ite(ib0_st3,
                this->astCtxt->bv(2, 2),    // 'Exponent Not All 0/1' + 'Integer Bit 0'
                this->astCtxt->bv(0, 2)),   // 'Exponent Not All 0/1' + 'Integer Bit 1'
              this->astCtxt->bv(2, 2))));   // 'Exponent All 1'

        auto db_9_8 = this->astCtxt->ite(this->astCtxt->equal(eb_9_8, this->astCtxt->bv(0, 1)),
          this->astCtxt->bv(3, 2),          // Encoded x87 FPU Tag Bit = 0
          this->astCtxt->ite(ea0_st4,
            this->astCtxt->ite(ib0_st4,
              this->astCtxt->ite(fa0_st4,
                this->astCtxt->bv(1, 2),    // 'Exponent All 0' + 'Integer Bit 0' + 'Fraction All 0'
                this->astCtxt->bv(2, 2)),   // 'Exponent All 0' + 'Integer Bit 0' + 'Fraction Not All 0'
              this->astCtxt->bv(2, 2)),     // 'Exponent All 0' + 'Integer Bit 1'
            this->astCtxt->ite(ena01_st4,
              this->astCtxt->ite(ib0_st4,
                this->astCtxt->bv(2, 2),    // 'Exponent Not All 0/1' + 'Integer Bit 0'
                this->astCtxt->bv(0, 2)),   // 'Exponent Not All 0/1' + 'Integer Bit 1'
              this->astCtxt->bv(2, 2))));   // 'Exponent All 1'

        auto db_11_10 = this->astCtxt->ite(this->astCtxt->equal(eb_11_10, this->astCtxt->bv(0, 1)),
          this->astCtxt->bv(3, 2),          // Encoded x87 FPU Tag Bit = 0
          this->astCtxt->ite(ea0_st5,
            this->astCtxt->ite(ib0_st5,
              this->astCtxt->ite(fa0_st5,
                this->astCtxt->bv(1, 2),    // 'Exponent All 0' + 'Integer Bit 0' + 'Fraction All 0'
                this->astCtxt->bv(2, 2)),   // 'Exponent All 0' + 'Integer Bit 0' + 'Fraction Not All 0'
              this->astCtxt->bv(2, 2)),     // 'Exponent All 0' + 'Integer Bit 1'
            this->astCtxt->ite(ena01_st5,
              this->astCtxt->ite(ib0_st5,
                this->astCtxt->bv(2, 2),    // 'Exponent Not All 0/1' + 'Integer Bit 0'
                this->astCtxt->bv(0, 2)),   // 'Exponent Not All 0/1' + 'Integer Bit 1'
              this->astCtxt->bv(2, 2))));   // 'Exponent All 1'

        auto db_13_12 = this->astCtxt->ite(this->astCtxt->equal(eb_13_12, this->astCtxt->bv(0, 1)),
          this->astCtxt->bv(3, 2),          // Encoded x87 FPU Tag Bit = 0
          this->astCtxt->ite(ea0_st6,
            this->astCtxt->ite(ib0_st6,
              this->astCtxt->ite(fa0_st6,
                this->astCtxt->bv(1, 2),    // 'Exponent All 0' + 'Integer Bit 0' + 'Fraction All 0'
                this->astCtxt->bv(2, 2)),   // 'Exponent All 0' + 'Integer Bit 0' + 'Fraction Not All 0'
              this->astCtxt->bv(2, 2)),     // 'Exponent All 0' + 'Integer Bit 1'
            this->astCtxt->ite(ena01_st6,
              this->astCtxt->ite(ib0_st6,
                this->astCtxt->bv(2, 2),    // 'Exponent Not All 0/1' + 'Integer Bit 0'
                this->astCtxt->bv(0, 2)),   // 'Exponent Not All 0/1' + 'Integer Bit 1'
              this->astCtxt->bv(2, 2))));   // 'Exponent All 1'

        auto db_15_14 = this->astCtxt->ite(this->astCtxt->equal(eb_15_14, this->astCtxt->bv(0, 1)),
          this->astCtxt->bv(3, 2),          // Encoded x87 FPU Tag Bit = 0
          this->astCtxt->ite(ea0_st7,
            this->astCtxt->ite(ib0_st7,
              this->astCtxt->ite(fa0_st7,
                this->astCtxt->bv(1, 2),    // 'Exponent All 0' + 'Integer Bit 0' + 'Fraction All 0'
                this->astCtxt->bv(2, 2)),   // 'Exponent All 0' + 'Integer Bit 0' + 'Fraction Not All 0'
              this->astCtxt->bv(2, 2)),     // 'Exponent All 0' + 'Integer Bit 1'
            this->astCtxt->ite(ena01_st7,
              this->astCtxt->ite(ib0_st7,
                this->astCtxt->bv(2, 2),    // 'Exponent Not All 0/1' + 'Integer Bit 0'
                this->astCtxt->bv(0, 2)),   // 'Exponent Not All 0/1' + 'Integer Bit 1'
              this->astCtxt->bv(2, 2))));   // 'Exponent All 1'

        /* Restore the x87 FPU Tag Word */
        auto uftw_ast = this->astCtxt->concat(db_15_14,
          this->astCtxt->concat(db_13_12,
          this->astCtxt->concat(db_11_10,
          this->astCtxt->concat(db_9_8,
          this->astCtxt->concat(db_7_6,
          this->astCtxt->concat(db_5_4,
          this->astCtxt->concat(db_3_2, db_1_0)))))));

        /* Craft the symbolic expressions */
        auto fcw_expr        = this->symbolicEngine->createSymbolicExpression(inst, fcw_ast, fcw, "FXRSTOR FCW operation");
        auto fsw_expr        = this->symbolicEngine->createSymbolicExpression(inst, fsw_ast, fsw, "FXRSTOR FSW operation");
        auto ftw_expr        = this->symbolicEngine->createSymbolicExpression(inst, uftw_ast, ftw, "FXRSTOR Updated FTW operation");
        auto fop_expr        = this->symbolicEngine->createSymbolicExpression(inst, fop_ast, fop, "FXRSTOR FOP operation");
        auto fip_expr        = this->symbolicEngine->createSymbolicExpression(inst, fip_ast, fip, "FXRSTOR FIP operation");
        auto fcs_expr        = this->symbolicEngine->createSymbolicExpression(inst, fcs_ast, fcs, "FXRSTOR FCS operation");
        auto fdp_expr        = this->symbolicEngine->createSymbolicExpression(inst, fdp_ast, fdp, "FXRSTOR FDP operation");
        auto fds_expr        = this->symbolicEngine->createSymbolicExpression(inst, fds_ast, fds, "FXRSTOR FDS operation");
        auto mxcsr_expr      = this->symbolicEngine->createSymbolicExpression(inst, mxcsr_ast, mxcsr, "FXRSTOR MXCSR operation");
        auto mxcsr_mask_expr = this->symbolicEngine->createSymbolicExpression(inst, mxcsr_mask_ast, mxcsr_mask, "FXRSTOR MXCSR_MASK operation");
        auto st0_expr        = this->symbolicEngine->createSymbolicExpression(inst, st0_ast, st0, "FXRSTOR ST0 operation");
        auto st1_expr        = this->symbolicEngine->createSymbolicExpression(inst, st1_ast, st1, "FXRSTOR ST1 operation");
        auto st2_expr        = this->symbolicEngine->createSymbolicExpression(inst, st2_ast, st2, "FXRSTOR ST2 operation");
        auto st3_expr        = this->symbolicEngine->createSymbolicExpression(inst, st3_ast, st3, "FXRSTOR ST3 operation");
        auto st4_expr        = this->symbolicEngine->createSymbolicExpression(inst, st4_ast, st4, "FXRSTOR ST4 operation");
        auto st5_expr        = this->symbolicEngine->createSymbolicExpression(inst, st5_ast, st5, "FXRSTOR ST5 operation");
        auto st6_expr        = this->symbolicEngine->createSymbolicExpression(inst, st6_ast, st6, "FXRSTOR ST6 operation");
        auto st7_expr        = this->symbolicEngine->createSymbolicExpression(inst, st7_ast, st7, "FXRSTOR ST7 operation");
        auto xmm0_expr       = this->symbolicEngine->createSymbolicExpression(inst, xmm0_ast, xmm0, "FXRSTOR XMM0 operation");
        auto xmm1_expr       = this->symbolicEngine->createSymbolicExpression(inst, xmm1_ast, xmm1, "FXRSTOR XMM1 operation");
        auto xmm2_expr       = this->symbolicEngine->createSymbolicExpression(inst, xmm2_ast, xmm2, "FXRSTOR XMM2 operation");
        auto xmm3_expr       = this->symbolicEngine->createSymbolicExpression(inst, xmm3_ast, xmm3, "FXRSTOR XMM3 operation");
        auto xmm4_expr       = this->symbolicEngine->createSymbolicExpression(inst, xmm4_ast, xmm4, "FXRSTOR XMM4 operation");
        auto xmm5_expr       = this->symbolicEngine->createSymbolicExpression(inst, xmm5_ast, xmm5, "FXRSTOR XMM5 operation");
        auto xmm6_expr       = this->symbolicEngine->createSymbolicExpression(inst, xmm6_ast, xmm6, "FXRSTOR XMM6 operation");
        auto xmm7_expr       = this->symbolicEngine->createSymbolicExpression(inst, xmm7_ast, xmm7, "FXRSTOR XMM7 operation");

        /* Spread the taint */
        fcw_expr->isTainted        = this->taintEngine->taintAssignment(fcw, fcw_addr);
        fsw_expr->isTainted        = this->taintEngine->taintAssignment(fsw, fsw_addr);
        ftw_expr->isTainted        = this->taintEngine->taintAssignment(ftw, ftw_addr);
        fop_expr->isTainted        = this->taintEngine->taintAssignment(fop, fop_addr);
        fip_expr->isTainted        = this->taintEngine->taintAssignment(fip, fip_addr);
        fcs_expr->isTainted        = this->taintEngine->taintAssignment(fcs, fcs_addr);
        fdp_expr->isTainted        = this->taintEngine->taintAssignment(fdp, fdp_addr);
        fds_expr->isTainted        = this->taintEngine->taintAssignment(fds, fds_addr);
        mxcsr_expr->isTainted      = this->taintEngine->taintAssignment(mxcsr, mxcsr_addr);
        mxcsr_mask_expr->isTainted = this->taintEngine->taintAssignment(mxcsr_mask, mxcsr_mask_addr);
        st0_expr->isTainted        = this->taintEngine->taintAssignment(st0, st0_addr);
        st1_expr->isTainted        = this->taintEngine->taintAssignment(st1, st1_addr);
        st2_expr->isTainted        = this->taintEngine->taintAssignment(st2, st2_addr);
        st3_expr->isTainted        = this->taintEngine->taintAssignment(st3, st3_addr);
        st4_expr->isTainted        = this->taintEngine->taintAssignment(st4, st4_addr);
        st5_expr->isTainted        = this->taintEngine->taintAssignment(st5, st5_addr);
        st6_expr->isTainted        = this->taintEngine->taintAssignment(st6, st6_addr);
        st7_expr->isTainted        = this->taintEngine->taintAssignment(st7, st7_addr);
        xmm0_expr->isTainted       = this->taintEngine->taintAssignment(xmm0, xmm0_addr);
        xmm1_expr->isTainted       = this->taintEngine->taintAssignment(xmm1, xmm1_addr);
        xmm2_expr->isTainted       = this->taintEngine->taintAssignment(xmm2, xmm2_addr);
        xmm3_expr->isTainted       = this->taintEngine->taintAssignment(xmm3, xmm3_addr);
        xmm4_expr->isTainted       = this->taintEngine->taintAssignment(xmm4, xmm4_addr);
        xmm5_expr->isTainted       = this->taintEngine->taintAssignment(xmm5, xmm5_addr);
        xmm6_expr->isTainted       = this->taintEngine->taintAssignment(xmm6, xmm6_addr);
        xmm7_expr->isTainted       = this->taintEngine->taintAssignment(xmm7, xmm7_addr);

        /* Additional semantics, symbolic expressions and tainting for the '64-bit Mode Layout (with REX.W = 0)' */
        if (is64bits) {
          auto xmm8  = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_XMM8));
          auto xmm9  = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_XMM9));
          auto xmm10 = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_XMM10));
          auto xmm11 = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_XMM11));
          auto xmm12 = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_XMM12));
          auto xmm13 = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_XMM13));
          auto xmm14 = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_XMM14));
          auto xmm15 = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_XMM15));

          auto xmm8_addr  = triton::arch::OperandWrapper(triton::arch::MemoryAccess(m512byte + 288, xmm8.getSize()));
          auto xmm9_addr  = triton::arch::OperandWrapper(triton::arch::MemoryAccess(m512byte + 304, xmm9.getSize()));
          auto xmm10_addr = triton::arch::OperandWrapper(triton::arch::MemoryAccess(m512byte + 320, xmm10.getSize()));
          auto xmm11_addr = triton::arch::OperandWrapper(triton::arch::MemoryAccess(m512byte + 336, xmm11.getSize()));
          auto xmm12_addr = triton::arch::OperandWrapper(triton::arch::MemoryAccess(m512byte + 352, xmm12.getSize()));
          auto xmm13_addr = triton::arch::OperandWrapper(triton::arch::MemoryAccess(m512byte + 368, xmm13.getSize()));
          auto xmm14_addr = triton::arch::OperandWrapper(triton::arch::MemoryAccess(m512byte + 384, xmm14.getSize()));
          auto xmm15_addr = triton::arch::OperandWrapper(triton::arch::MemoryAccess(m512byte + 400, xmm15.getSize()));

          auto xmm8_ast  = this->symbolicEngine->getOperandAst(inst, xmm8_addr);
          auto xmm9_ast  = this->symbolicEngine->getOperandAst(inst, xmm9_addr);
          auto xmm10_ast = this->symbolicEngine->getOperandAst(inst, xmm10_addr);
          auto xmm11_ast = this->symbolicEngine->getOperandAst(inst, xmm11_addr);
          auto xmm12_ast = this->symbolicEngine->getOperandAst(inst, xmm12_addr);
          auto xmm13_ast = this->symbolicEngine->getOperandAst(inst, xmm13_addr);
          auto xmm14_ast = this->symbolicEngine->getOperandAst(inst, xmm14_addr);
          auto xmm15_ast = this->symbolicEngine->getOperandAst(inst, xmm15_addr);

          /* Fetch the original values for the XMM8-XMM15 registers */
          auto xmm8_orig  = this->symbolicEngine->getOperandAst(inst, xmm8);
          auto xmm9_orig  = this->symbolicEngine->getOperandAst(inst, xmm9);
          auto xmm10_orig = this->symbolicEngine->getOperandAst(inst, xmm10);
          auto xmm11_orig = this->symbolicEngine->getOperandAst(inst, xmm11);
          auto xmm12_orig = this->symbolicEngine->getOperandAst(inst, xmm12);
          auto xmm13_orig = this->symbolicEngine->getOperandAst(inst, xmm13);
          auto xmm14_orig = this->symbolicEngine->getOperandAst(inst, xmm14);
          auto xmm15_orig = this->symbolicEngine->getOperandAst(inst, xmm15);

          /* Apply the fast restore logic if needed */
          xmm8_ast  = this->astCtxt->ite(is_fast, xmm8_orig,  xmm8_ast);
          xmm9_ast  = this->astCtxt->ite(is_fast, xmm9_orig,  xmm9_ast);
          xmm10_ast = this->astCtxt->ite(is_fast, xmm10_orig, xmm10_ast);
          xmm11_ast = this->astCtxt->ite(is_fast, xmm11_orig, xmm11_ast);
          xmm12_ast = this->astCtxt->ite(is_fast, xmm12_orig, xmm12_ast);
          xmm13_ast = this->astCtxt->ite(is_fast, xmm13_orig, xmm13_ast);
          xmm14_ast = this->astCtxt->ite(is_fast, xmm14_orig, xmm14_ast);
          xmm15_ast = this->astCtxt->ite(is_fast, xmm15_orig, xmm15_ast);

          auto xmm8_expr  = this->symbolicEngine->createSymbolicExpression(inst, xmm8_ast, xmm8, "FXRSTOR XMM8 operation");
          auto xmm9_expr  = this->symbolicEngine->createSymbolicExpression(inst, xmm9_ast, xmm9, "FXRSTOR XMM9 operation");
          auto xmm10_expr = this->symbolicEngine->createSymbolicExpression(inst, xmm10_ast, xmm10, "FXRSTOR XMM10 operation");
          auto xmm11_expr = this->symbolicEngine->createSymbolicExpression(inst, xmm11_ast, xmm11, "FXRSTOR XMM11 operation");
          auto xmm12_expr = this->symbolicEngine->createSymbolicExpression(inst, xmm12_ast, xmm12, "FXRSTOR XMM12 operation");
          auto xmm13_expr = this->symbolicEngine->createSymbolicExpression(inst, xmm13_ast, xmm13, "FXRSTOR XMM13 operation");
          auto xmm14_expr = this->symbolicEngine->createSymbolicExpression(inst, xmm14_ast, xmm14, "FXRSTOR XMM14 operation");
          auto xmm15_expr = this->symbolicEngine->createSymbolicExpression(inst, xmm15_ast, xmm15, "FXRSTOR XMM15 operation");

          xmm8_expr->isTainted  = this->taintEngine->taintAssignment(xmm8, xmm8_addr);
          xmm9_expr->isTainted  = this->taintEngine->taintAssignment(xmm9, xmm9_addr);
          xmm10_expr->isTainted = this->taintEngine->taintAssignment(xmm10, xmm10_addr);
          xmm11_expr->isTainted = this->taintEngine->taintAssignment(xmm11, xmm11_addr);
          xmm12_expr->isTainted = this->taintEngine->taintAssignment(xmm12, xmm12_addr);
          xmm13_expr->isTainted = this->taintEngine->taintAssignment(xmm13, xmm13_addr);
          xmm14_expr->isTainted = this->taintEngine->taintAssignment(xmm14, xmm14_addr);
          xmm15_expr->isTainted = this->taintEngine->taintAssignment(xmm15, xmm15_addr);
        }

        /* Update the symbolic control flow */
        this->controlFlow_s(inst);
      }


      void x86Semantics::fxrstor64_s(triton::arch::Instruction& inst) {
        /* Fetch the memory operand */
        auto& dst = inst.operands[0];
        auto& mem = dst.getMemory();
        auto m512byte = mem.getAddress();

        /* Check if the address is on a 16-byte boundary */
        if (m512byte & 0xF) {
          this->exception = triton::arch::FAULT_GP;
          return;
        }

        /* Fetch the FPU, STX, SSE, EFER and CS implicit operands */
        auto fcw         = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_FCW));
        auto fsw         = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_FSW));
        auto ftw         = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_FTW));
        auto fop         = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_FOP));
        auto fip         = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_FIP));
        auto fcs         = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_FCS));
        auto fdp         = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_FDP));
        auto fds         = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_FDS));
        auto mxcsr       = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_MXCSR));
        auto mxcsr_mask  = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_MXCSR_MASK));
        auto st0         = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_ST0));
        auto st1         = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_ST1));
        auto st2         = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_ST2));
        auto st3         = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_ST3));
        auto st4         = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_ST4));
        auto st5         = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_ST5));
        auto st6         = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_ST6));
        auto st7         = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_ST7));
        auto xmm0        = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_XMM0));
        auto xmm1        = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_XMM1));
        auto xmm2        = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_XMM2));
        auto xmm3        = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_XMM3));
        auto xmm4        = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_XMM4));
        auto xmm5        = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_XMM5));
        auto xmm6        = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_XMM6));
        auto xmm7        = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_XMM7));
        auto xmm8        = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_XMM8));
        auto xmm9        = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_XMM9));
        auto xmm10       = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_XMM10));
        auto xmm11       = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_XMM11));
        auto xmm12       = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_XMM12));
        auto xmm13       = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_XMM13));
        auto xmm14       = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_XMM14));
        auto xmm15       = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_XMM15));
        auto ffxsr       = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_EFER_FFXSR));
        auto cs          = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_CS));

        /* Fetch the implicit memory slots for the '64-bit Mode Layout (with REX.W = 1)' */
        auto fcw_addr        = triton::arch::OperandWrapper(triton::arch::MemoryAccess(m512byte + 0, fcw.getSize()));
        auto fsw_addr        = triton::arch::OperandWrapper(triton::arch::MemoryAccess(m512byte + 2, fsw.getSize()));
        auto ftw_addr        = triton::arch::OperandWrapper(triton::arch::MemoryAccess(m512byte + 4, ftw.getSize() / 2));
        auto fop_addr        = triton::arch::OperandWrapper(triton::arch::MemoryAccess(m512byte + 6, fop.getSize()));
        auto fip_addr        = triton::arch::OperandWrapper(triton::arch::MemoryAccess(m512byte + 8, fip.getSize()));
        auto fcs_addr        = triton::arch::OperandWrapper(triton::arch::MemoryAccess(m512byte + 12, fcs.getSize()));
        auto fdp_addr        = triton::arch::OperandWrapper(triton::arch::MemoryAccess(m512byte + 16, fdp.getSize()));
        auto fds_addr        = triton::arch::OperandWrapper(triton::arch::MemoryAccess(m512byte + 20, fds.getSize()));
        auto mxcsr_addr      = triton::arch::OperandWrapper(triton::arch::MemoryAccess(m512byte + 24, mxcsr.getSize()));
        auto mxcsr_mask_addr = triton::arch::OperandWrapper(triton::arch::MemoryAccess(m512byte + 28, mxcsr_mask.getSize()));
        auto st0_addr        = triton::arch::OperandWrapper(triton::arch::MemoryAccess(m512byte + 32,  st0.getSize()));
        auto st1_addr        = triton::arch::OperandWrapper(triton::arch::MemoryAccess(m512byte + 48,  st1.getSize()));
        auto st2_addr        = triton::arch::OperandWrapper(triton::arch::MemoryAccess(m512byte + 64,  st2.getSize()));
        auto st3_addr        = triton::arch::OperandWrapper(triton::arch::MemoryAccess(m512byte + 80,  st3.getSize()));
        auto st4_addr        = triton::arch::OperandWrapper(triton::arch::MemoryAccess(m512byte + 96,  st4.getSize()));
        auto st5_addr        = triton::arch::OperandWrapper(triton::arch::MemoryAccess(m512byte + 112, st5.getSize()));
        auto st6_addr        = triton::arch::OperandWrapper(triton::arch::MemoryAccess(m512byte + 128, st6.getSize()));
        auto st7_addr        = triton::arch::OperandWrapper(triton::arch::MemoryAccess(m512byte + 144, st7.getSize()));
        auto xmm0_addr       = triton::arch::OperandWrapper(triton::arch::MemoryAccess(m512byte + 160, xmm0.getSize()));
        auto xmm1_addr       = triton::arch::OperandWrapper(triton::arch::MemoryAccess(m512byte + 176, xmm1.getSize()));
        auto xmm2_addr       = triton::arch::OperandWrapper(triton::arch::MemoryAccess(m512byte + 192, xmm2.getSize()));
        auto xmm3_addr       = triton::arch::OperandWrapper(triton::arch::MemoryAccess(m512byte + 208, xmm3.getSize()));
        auto xmm4_addr       = triton::arch::OperandWrapper(triton::arch::MemoryAccess(m512byte + 224, xmm4.getSize()));
        auto xmm5_addr       = triton::arch::OperandWrapper(triton::arch::MemoryAccess(m512byte + 240, xmm5.getSize()));
        auto xmm6_addr       = triton::arch::OperandWrapper(triton::arch::MemoryAccess(m512byte + 256, xmm6.getSize()));
        auto xmm7_addr       = triton::arch::OperandWrapper(triton::arch::MemoryAccess(m512byte + 272, xmm7.getSize()));
        auto xmm8_addr       = triton::arch::OperandWrapper(triton::arch::MemoryAccess(m512byte + 288, xmm8.getSize()));
        auto xmm9_addr       = triton::arch::OperandWrapper(triton::arch::MemoryAccess(m512byte + 304, xmm9.getSize()));
        auto xmm10_addr      = triton::arch::OperandWrapper(triton::arch::MemoryAccess(m512byte + 320, xmm10.getSize()));
        auto xmm11_addr      = triton::arch::OperandWrapper(triton::arch::MemoryAccess(m512byte + 336, xmm11.getSize()));
        auto xmm12_addr      = triton::arch::OperandWrapper(triton::arch::MemoryAccess(m512byte + 352, xmm12.getSize()));
        auto xmm13_addr      = triton::arch::OperandWrapper(triton::arch::MemoryAccess(m512byte + 368, xmm13.getSize()));
        auto xmm14_addr      = triton::arch::OperandWrapper(triton::arch::MemoryAccess(m512byte + 384, xmm14.getSize()));
        auto xmm15_addr      = triton::arch::OperandWrapper(triton::arch::MemoryAccess(m512byte + 400, xmm15.getSize()));

        /* Create the symbolic operands */
        auto fcw_ast        = this->symbolicEngine->getOperandAst(inst, fcw_addr);
        auto fsw_ast        = this->symbolicEngine->getOperandAst(inst, fsw_addr);
        auto ftw_ast        = this->symbolicEngine->getOperandAst(inst, ftw_addr);
        auto fop_ast        = this->symbolicEngine->getOperandAst(inst, fop_addr);
        auto fip_ast        = this->symbolicEngine->getOperandAst(inst, fip_addr);
        auto fcs_ast        = this->symbolicEngine->getOperandAst(inst, fcs_addr);
        auto fdp_ast        = this->symbolicEngine->getOperandAst(inst, fdp_addr);
        auto fds_ast        = this->symbolicEngine->getOperandAst(inst, fds_addr);
        auto mxcsr_ast      = this->symbolicEngine->getOperandAst(inst, mxcsr_addr);
        auto mxcsr_mask_ast = this->symbolicEngine->getOperandAst(inst, mxcsr_mask_addr);
        auto st0_ast        = this->symbolicEngine->getOperandAst(inst, st0_addr);
        auto st1_ast        = this->symbolicEngine->getOperandAst(inst, st1_addr);
        auto st2_ast        = this->symbolicEngine->getOperandAst(inst, st2_addr);
        auto st3_ast        = this->symbolicEngine->getOperandAst(inst, st3_addr);
        auto st4_ast        = this->symbolicEngine->getOperandAst(inst, st4_addr);
        auto st5_ast        = this->symbolicEngine->getOperandAst(inst, st5_addr);
        auto st6_ast        = this->symbolicEngine->getOperandAst(inst, st6_addr);
        auto st7_ast        = this->symbolicEngine->getOperandAst(inst, st7_addr);
        auto xmm0_ast       = this->symbolicEngine->getOperandAst(inst, xmm0_addr);
        auto xmm1_ast       = this->symbolicEngine->getOperandAst(inst, xmm1_addr);
        auto xmm2_ast       = this->symbolicEngine->getOperandAst(inst, xmm2_addr);
        auto xmm3_ast       = this->symbolicEngine->getOperandAst(inst, xmm3_addr);
        auto xmm4_ast       = this->symbolicEngine->getOperandAst(inst, xmm4_addr);
        auto xmm5_ast       = this->symbolicEngine->getOperandAst(inst, xmm5_addr);
        auto xmm6_ast       = this->symbolicEngine->getOperandAst(inst, xmm6_addr);
        auto xmm7_ast       = this->symbolicEngine->getOperandAst(inst, xmm7_addr);
        auto xmm8_ast       = this->symbolicEngine->getOperandAst(inst, xmm8_addr);
        auto xmm9_ast       = this->symbolicEngine->getOperandAst(inst, xmm9_addr);
        auto xmm10_ast      = this->symbolicEngine->getOperandAst(inst, xmm10_addr);
        auto xmm11_ast      = this->symbolicEngine->getOperandAst(inst, xmm11_addr);
        auto xmm12_ast      = this->symbolicEngine->getOperandAst(inst, xmm12_addr);
        auto xmm13_ast      = this->symbolicEngine->getOperandAst(inst, xmm13_addr);
        auto xmm14_ast      = this->symbolicEngine->getOperandAst(inst, xmm14_addr);
        auto xmm15_ast      = this->symbolicEngine->getOperandAst(inst, xmm15_addr);
        auto ffxsr_ast      = this->symbolicEngine->getOperandAst(inst, ffxsr);
        auto cs_ast         = this->symbolicEngine->getOperandAst(inst, cs);

        /* Fetch the original values for the XMM0-XMM15 registers */
        auto xmm0_orig  = this->symbolicEngine->getOperandAst(inst, xmm0);
        auto xmm1_orig  = this->symbolicEngine->getOperandAst(inst, xmm1);
        auto xmm2_orig  = this->symbolicEngine->getOperandAst(inst, xmm2);
        auto xmm3_orig  = this->symbolicEngine->getOperandAst(inst, xmm3);
        auto xmm4_orig  = this->symbolicEngine->getOperandAst(inst, xmm4);
        auto xmm5_orig  = this->symbolicEngine->getOperandAst(inst, xmm5);
        auto xmm6_orig  = this->symbolicEngine->getOperandAst(inst, xmm6);
        auto xmm7_orig  = this->symbolicEngine->getOperandAst(inst, xmm7);
        auto xmm8_orig  = this->symbolicEngine->getOperandAst(inst, xmm8);
        auto xmm9_orig  = this->symbolicEngine->getOperandAst(inst, xmm9);
        auto xmm10_orig = this->symbolicEngine->getOperandAst(inst, xmm10);
        auto xmm11_orig = this->symbolicEngine->getOperandAst(inst, xmm11);
        auto xmm12_orig = this->symbolicEngine->getOperandAst(inst, xmm12);
        auto xmm13_orig = this->symbolicEngine->getOperandAst(inst, xmm13);
        auto xmm14_orig = this->symbolicEngine->getOperandAst(inst, xmm14);
        auto xmm15_orig = this->symbolicEngine->getOperandAst(inst, xmm15);

        /* Check if we are running in CPL = 0 (ring 0) and if the FFXSR bit is set in EFER */
        auto cpl     = this->astCtxt->equal(this->astCtxt->extract(1, 0, cs_ast), this->astCtxt->bv(0, 2));
        auto ffx     = this->astCtxt->equal(ffxsr_ast, this->astCtxt->bv(1, 1));
        auto is_fast = this->astCtxt->land(cpl, ffx);

        /* Apply the fast restore logic if needed */
        xmm0_ast  = this->astCtxt->ite(is_fast, xmm0_orig,  xmm0_ast);
        xmm1_ast  = this->astCtxt->ite(is_fast, xmm1_orig,  xmm1_ast);
        xmm2_ast  = this->astCtxt->ite(is_fast, xmm2_orig,  xmm2_ast);
        xmm3_ast  = this->astCtxt->ite(is_fast, xmm3_orig,  xmm3_ast);
        xmm4_ast  = this->astCtxt->ite(is_fast, xmm4_orig,  xmm4_ast);
        xmm5_ast  = this->astCtxt->ite(is_fast, xmm5_orig,  xmm5_ast);
        xmm6_ast  = this->astCtxt->ite(is_fast, xmm6_orig,  xmm6_ast);
        xmm7_ast  = this->astCtxt->ite(is_fast, xmm7_orig,  xmm7_ast);
        xmm8_ast  = this->astCtxt->ite(is_fast, xmm8_orig,  xmm8_ast);
        xmm9_ast  = this->astCtxt->ite(is_fast, xmm9_orig,  xmm9_ast);
        xmm10_ast = this->astCtxt->ite(is_fast, xmm10_orig, xmm10_ast);
        xmm11_ast = this->astCtxt->ite(is_fast, xmm11_orig, xmm11_ast);
        xmm12_ast = this->astCtxt->ite(is_fast, xmm12_orig, xmm12_ast);
        xmm13_ast = this->astCtxt->ite(is_fast, xmm13_orig, xmm13_ast);
        xmm14_ast = this->astCtxt->ite(is_fast, xmm14_orig, xmm14_ast);
        xmm15_ast = this->astCtxt->ite(is_fast, xmm15_orig, xmm15_ast);

        /* Fetch the abridged x87 FPU Tag Word Encoded Bits */
        auto eb_1_0   = this->astCtxt->extract(0, 0, ftw_ast);
        auto eb_3_2   = this->astCtxt->extract(1, 1, ftw_ast);
        auto eb_5_4   = this->astCtxt->extract(2, 2, ftw_ast);
        auto eb_7_6   = this->astCtxt->extract(3, 3, ftw_ast);
        auto eb_9_8   = this->astCtxt->extract(4, 4, ftw_ast);
        auto eb_11_10 = this->astCtxt->extract(5, 5, ftw_ast);
        auto eb_13_12 = this->astCtxt->extract(6, 6, ftw_ast);
        auto eb_15_14 = this->astCtxt->extract(7, 7, ftw_ast);

        /* Extract the fraction from the STX registers */
        auto fraction_st0 = this->astCtxt->extract(62, 0, st0_ast);
        auto fraction_st1 = this->astCtxt->extract(62, 0, st1_ast);
        auto fraction_st2 = this->astCtxt->extract(62, 0, st2_ast);
        auto fraction_st3 = this->astCtxt->extract(62, 0, st3_ast);
        auto fraction_st4 = this->astCtxt->extract(62, 0, st4_ast);
        auto fraction_st5 = this->astCtxt->extract(62, 0, st5_ast);
        auto fraction_st6 = this->astCtxt->extract(62, 0, st6_ast);
        auto fraction_st7 = this->astCtxt->extract(62, 0, st7_ast);

        /* Extract the integer bit from the STX registers */
        auto integer_st0 = this->astCtxt->extract(63, 63, st0_ast);
        auto integer_st1 = this->astCtxt->extract(63, 63, st1_ast);
        auto integer_st2 = this->astCtxt->extract(63, 63, st2_ast);
        auto integer_st3 = this->astCtxt->extract(63, 63, st3_ast);
        auto integer_st4 = this->astCtxt->extract(63, 63, st4_ast);
        auto integer_st5 = this->astCtxt->extract(63, 63, st5_ast);
        auto integer_st6 = this->astCtxt->extract(63, 63, st6_ast);
        auto integer_st7 = this->astCtxt->extract(63, 63, st7_ast);

        /* Extract the exponent from the STX registers */
        auto exponent_st0 = this->astCtxt->extract(79, 64, st0_ast);
        auto exponent_st1 = this->astCtxt->extract(79, 64, st1_ast);
        auto exponent_st2 = this->astCtxt->extract(79, 64, st2_ast);
        auto exponent_st3 = this->astCtxt->extract(79, 64, st3_ast);
        auto exponent_st4 = this->astCtxt->extract(79, 64, st4_ast);
        auto exponent_st5 = this->astCtxt->extract(79, 64, st5_ast);
        auto exponent_st6 = this->astCtxt->extract(79, 64, st6_ast);
        auto exponent_st7 = this->astCtxt->extract(79, 64, st7_ast);

        /* Exponent All Zeros */
        auto ea0_st0 = this->astCtxt->equal(exponent_st0, this->astCtxt->bv(0x0000, 16));
        auto ea0_st1 = this->astCtxt->equal(exponent_st1, this->astCtxt->bv(0x0000, 16));
        auto ea0_st2 = this->astCtxt->equal(exponent_st2, this->astCtxt->bv(0x0000, 16));
        auto ea0_st3 = this->astCtxt->equal(exponent_st3, this->astCtxt->bv(0x0000, 16));
        auto ea0_st4 = this->astCtxt->equal(exponent_st4, this->astCtxt->bv(0x0000, 16));
        auto ea0_st5 = this->astCtxt->equal(exponent_st5, this->astCtxt->bv(0x0000, 16));
        auto ea0_st6 = this->astCtxt->equal(exponent_st6, this->astCtxt->bv(0x0000, 16));
        auto ea0_st7 = this->astCtxt->equal(exponent_st7, this->astCtxt->bv(0x0000, 16));

        /* Exponent All Ones */
        auto ea1_st0 = this->astCtxt->equal(exponent_st0, this->astCtxt->bv(0xFFFF, 16));
        auto ea1_st1 = this->astCtxt->equal(exponent_st1, this->astCtxt->bv(0xFFFF, 16));
        auto ea1_st2 = this->astCtxt->equal(exponent_st2, this->astCtxt->bv(0xFFFF, 16));
        auto ea1_st3 = this->astCtxt->equal(exponent_st3, this->astCtxt->bv(0xFFFF, 16));
        auto ea1_st4 = this->astCtxt->equal(exponent_st4, this->astCtxt->bv(0xFFFF, 16));
        auto ea1_st5 = this->astCtxt->equal(exponent_st5, this->astCtxt->bv(0xFFFF, 16));
        auto ea1_st6 = this->astCtxt->equal(exponent_st6, this->astCtxt->bv(0xFFFF, 16));
        auto ea1_st7 = this->astCtxt->equal(exponent_st7, this->astCtxt->bv(0xFFFF, 16));

        /* Exponent Neither All Zeroes Or Ones */
        auto ena01_st0 = this->astCtxt->equal(this->astCtxt->lor(ea0_st0, ea1_st0), this->astCtxt->bvfalse());
        auto ena01_st1 = this->astCtxt->equal(this->astCtxt->lor(ea0_st1, ea1_st1), this->astCtxt->bvfalse());
        auto ena01_st2 = this->astCtxt->equal(this->astCtxt->lor(ea0_st2, ea1_st2), this->astCtxt->bvfalse());
        auto ena01_st3 = this->astCtxt->equal(this->astCtxt->lor(ea0_st3, ea1_st3), this->astCtxt->bvfalse());
        auto ena01_st4 = this->astCtxt->equal(this->astCtxt->lor(ea0_st4, ea1_st4), this->astCtxt->bvfalse());
        auto ena01_st5 = this->astCtxt->equal(this->astCtxt->lor(ea0_st5, ea1_st5), this->astCtxt->bvfalse());
        auto ena01_st6 = this->astCtxt->equal(this->astCtxt->lor(ea0_st6, ea1_st6), this->astCtxt->bvfalse());
        auto ena01_st7 = this->astCtxt->equal(this->astCtxt->lor(ea0_st7, ea1_st7), this->astCtxt->bvfalse());

        /* Integer Bit 0 */
        auto ib0_st0 = this->astCtxt->equal(integer_st0, this->astCtxt->bv(0, 1));
        auto ib0_st1 = this->astCtxt->equal(integer_st1, this->astCtxt->bv(0, 1));
        auto ib0_st2 = this->astCtxt->equal(integer_st2, this->astCtxt->bv(0, 1));
        auto ib0_st3 = this->astCtxt->equal(integer_st3, this->astCtxt->bv(0, 1));
        auto ib0_st4 = this->astCtxt->equal(integer_st4, this->astCtxt->bv(0, 1));
        auto ib0_st5 = this->astCtxt->equal(integer_st5, this->astCtxt->bv(0, 1));
        auto ib0_st6 = this->astCtxt->equal(integer_st6, this->astCtxt->bv(0, 1));
        auto ib0_st7 = this->astCtxt->equal(integer_st7, this->astCtxt->bv(0, 1));

        /* Fraction All Zeroes */
        auto fa0_st0 = this->astCtxt->equal(fraction_st0, this->astCtxt->bv(0, 63));
        auto fa0_st1 = this->astCtxt->equal(fraction_st1, this->astCtxt->bv(0, 63));
        auto fa0_st2 = this->astCtxt->equal(fraction_st2, this->astCtxt->bv(0, 63));
        auto fa0_st3 = this->astCtxt->equal(fraction_st3, this->astCtxt->bv(0, 63));
        auto fa0_st4 = this->astCtxt->equal(fraction_st4, this->astCtxt->bv(0, 63));
        auto fa0_st5 = this->astCtxt->equal(fraction_st5, this->astCtxt->bv(0, 63));
        auto fa0_st6 = this->astCtxt->equal(fraction_st6, this->astCtxt->bv(0, 63));
        auto fa0_st7 = this->astCtxt->equal(fraction_st7, this->astCtxt->bv(0, 63));

        /* Determine the x87 FPU Tag Word (Diagram at page 379 of the AMD Architecture Programmer's Manual, Volume 2: System Programming) */
        auto db_1_0 = this->astCtxt->ite(this->astCtxt->equal(eb_1_0, this->astCtxt->bv(0, 1)),
          this->astCtxt->bv(3, 2),          // Encoded x87 FPU Tag Bit = 0
          this->astCtxt->ite(ea0_st0,
            this->astCtxt->ite(ib0_st0,
              this->astCtxt->ite(fa0_st0,
                this->astCtxt->bv(1, 2),    // 'Exponent All 0' + 'Integer Bit 0' + 'Fraction All 0'
                this->astCtxt->bv(2, 2)),   // 'Exponent All 0' + 'Integer Bit 0' + 'Fraction Not All 0'
              this->astCtxt->bv(2, 2)),     // 'Exponent All 0' + 'Integer Bit 1'
            this->astCtxt->ite(ena01_st0,
              this->astCtxt->ite(ib0_st0,
                this->astCtxt->bv(2, 2),    // 'Exponent Not All 0/1' + 'Integer Bit 0'
                this->astCtxt->bv(0, 2)),   // 'Exponent Not All 0/1' + 'Integer Bit 1'
              this->astCtxt->bv(2, 2))));   // 'Exponent All 1'

        auto db_3_2 = this->astCtxt->ite(this->astCtxt->equal(eb_3_2, this->astCtxt->bv(0, 1)),
          this->astCtxt->bv(3, 2),          // Encoded x87 FPU Tag Bit = 0
          this->astCtxt->ite(ea0_st1,
            this->astCtxt->ite(ib0_st1,
              this->astCtxt->ite(fa0_st1,
                this->astCtxt->bv(1, 2),    // 'Exponent All 0' + 'Integer Bit 0' + 'Fraction All 0'
                this->astCtxt->bv(2, 2)),   // 'Exponent All 0' + 'Integer Bit 0' + 'Fraction Not All 0'
              this->astCtxt->bv(2, 2)),     // 'Exponent All 0' + 'Integer Bit 1'
            this->astCtxt->ite(ena01_st1,
              this->astCtxt->ite(ib0_st1,
                this->astCtxt->bv(2, 2),    // 'Exponent Not All 0/1' + 'Integer Bit 0'
                this->astCtxt->bv(0, 2)),   // 'Exponent Not All 0/1' + 'Integer Bit 1'
              this->astCtxt->bv(2, 2))));   // 'Exponent All 1'

        auto db_5_4 = this->astCtxt->ite(this->astCtxt->equal(eb_5_4, this->astCtxt->bv(0, 1)),
          this->astCtxt->bv(3, 2),          // Encoded x87 FPU Tag Bit = 0
          this->astCtxt->ite(ea0_st2,
            this->astCtxt->ite(ib0_st2,
              this->astCtxt->ite(fa0_st2,
                this->astCtxt->bv(1, 2),    // 'Exponent All 0' + 'Integer Bit 0' + 'Fraction All 0'
                this->astCtxt->bv(2, 2)),   // 'Exponent All 0' + 'Integer Bit 0' + 'Fraction Not All 0'
              this->astCtxt->bv(2, 2)),     // 'Exponent All 0' + 'Integer Bit 1'
            this->astCtxt->ite(ena01_st2,
              this->astCtxt->ite(ib0_st2,
                this->astCtxt->bv(2, 2),    // 'Exponent Not All 0/1' + 'Integer Bit 0'
                this->astCtxt->bv(0, 2)),   // 'Exponent Not All 0/1' + 'Integer Bit 1'
              this->astCtxt->bv(2, 2))));   // 'Exponent All 1'

        auto db_7_6 = this->astCtxt->ite(this->astCtxt->equal(eb_7_6, this->astCtxt->bv(0, 1)),
          this->astCtxt->bv(3, 2),          // Encoded x87 FPU Tag Bit = 0
          this->astCtxt->ite(ea0_st3,
            this->astCtxt->ite(ib0_st3,
              this->astCtxt->ite(fa0_st3,
                this->astCtxt->bv(1, 2),    // 'Exponent All 0' + 'Integer Bit 0' + 'Fraction All 0'
                this->astCtxt->bv(2, 2)),   // 'Exponent All 0' + 'Integer Bit 0' + 'Fraction Not All 0'
              this->astCtxt->bv(2, 2)),     // 'Exponent All 0' + 'Integer Bit 1'
            this->astCtxt->ite(ena01_st3,
              this->astCtxt->ite(ib0_st3,
                this->astCtxt->bv(2, 2),    // 'Exponent Not All 0/1' + 'Integer Bit 0'
                this->astCtxt->bv(0, 2)),   // 'Exponent Not All 0/1' + 'Integer Bit 1'
              this->astCtxt->bv(2, 2))));   // 'Exponent All 1'

        auto db_9_8 = this->astCtxt->ite(this->astCtxt->equal(eb_9_8, this->astCtxt->bv(0, 1)),
          this->astCtxt->bv(3, 2),          // Encoded x87 FPU Tag Bit = 0
          this->astCtxt->ite(ea0_st4,
            this->astCtxt->ite(ib0_st4,
              this->astCtxt->ite(fa0_st4,
                this->astCtxt->bv(1, 2),    // 'Exponent All 0' + 'Integer Bit 0' + 'Fraction All 0'
                this->astCtxt->bv(2, 2)),   // 'Exponent All 0' + 'Integer Bit 0' + 'Fraction Not All 0'
              this->astCtxt->bv(2, 2)),     // 'Exponent All 0' + 'Integer Bit 1'
            this->astCtxt->ite(ena01_st4,
              this->astCtxt->ite(ib0_st4,
                this->astCtxt->bv(2, 2),    // 'Exponent Not All 0/1' + 'Integer Bit 0'
                this->astCtxt->bv(0, 2)),   // 'Exponent Not All 0/1' + 'Integer Bit 1'
              this->astCtxt->bv(2, 2))));   // 'Exponent All 1'

        auto db_11_10 = this->astCtxt->ite(this->astCtxt->equal(eb_11_10, this->astCtxt->bv(0, 1)),
          this->astCtxt->bv(3, 2),          // Encoded x87 FPU Tag Bit = 0
          this->astCtxt->ite(ea0_st5,
            this->astCtxt->ite(ib0_st5,
              this->astCtxt->ite(fa0_st5,
                this->astCtxt->bv(1, 2),    // 'Exponent All 0' + 'Integer Bit 0' + 'Fraction All 0'
                this->astCtxt->bv(2, 2)),   // 'Exponent All 0' + 'Integer Bit 0' + 'Fraction Not All 0'
              this->astCtxt->bv(2, 2)),     // 'Exponent All 0' + 'Integer Bit 1'
            this->astCtxt->ite(ena01_st5,
              this->astCtxt->ite(ib0_st5,
                this->astCtxt->bv(2, 2),    // 'Exponent Not All 0/1' + 'Integer Bit 0'
                this->astCtxt->bv(0, 2)),   // 'Exponent Not All 0/1' + 'Integer Bit 1'
              this->astCtxt->bv(2, 2))));   // 'Exponent All 1'

        auto db_13_12 = this->astCtxt->ite(this->astCtxt->equal(eb_13_12, this->astCtxt->bv(0, 1)),
          this->astCtxt->bv(3, 2),          // Encoded x87 FPU Tag Bit = 0
          this->astCtxt->ite(ea0_st6,
            this->astCtxt->ite(ib0_st6,
              this->astCtxt->ite(fa0_st6,
                this->astCtxt->bv(1, 2),    // 'Exponent All 0' + 'Integer Bit 0' + 'Fraction All 0'
                this->astCtxt->bv(2, 2)),   // 'Exponent All 0' + 'Integer Bit 0' + 'Fraction Not All 0'
              this->astCtxt->bv(2, 2)),     // 'Exponent All 0' + 'Integer Bit 1'
            this->astCtxt->ite(ena01_st6,
              this->astCtxt->ite(ib0_st6,
                this->astCtxt->bv(2, 2),    // 'Exponent Not All 0/1' + 'Integer Bit 0'
                this->astCtxt->bv(0, 2)),   // 'Exponent Not All 0/1' + 'Integer Bit 1'
              this->astCtxt->bv(2, 2))));   // 'Exponent All 1'

        auto db_15_14 = this->astCtxt->ite(this->astCtxt->equal(eb_15_14, this->astCtxt->bv(0, 1)),
          this->astCtxt->bv(3, 2),          // Encoded x87 FPU Tag Bit = 0
          this->astCtxt->ite(ea0_st7,
            this->astCtxt->ite(ib0_st7,
              this->astCtxt->ite(fa0_st7,
                this->astCtxt->bv(1, 2),    // 'Exponent All 0' + 'Integer Bit 0' + 'Fraction All 0'
                this->astCtxt->bv(2, 2)),   // 'Exponent All 0' + 'Integer Bit 0' + 'Fraction Not All 0'
              this->astCtxt->bv(2, 2)),     // 'Exponent All 0' + 'Integer Bit 1'
            this->astCtxt->ite(ena01_st7,
              this->astCtxt->ite(ib0_st7,
                this->astCtxt->bv(2, 2),    // 'Exponent Not All 0/1' + 'Integer Bit 0'
                this->astCtxt->bv(0, 2)),   // 'Exponent Not All 0/1' + 'Integer Bit 1'
              this->astCtxt->bv(2, 2))));   // 'Exponent All 1'

        /* Restore the x87 FPU Tag Word */
        auto uftw_ast = this->astCtxt->concat(db_15_14,
          this->astCtxt->concat(db_13_12,
          this->astCtxt->concat(db_11_10,
          this->astCtxt->concat(db_9_8,
          this->astCtxt->concat(db_7_6,
          this->astCtxt->concat(db_5_4,
          this->astCtxt->concat(db_3_2, db_1_0)))))));

        /* Craft the symbolic expressions */
        auto fcw_expr        = this->symbolicEngine->createSymbolicExpression(inst, fcw_ast, fcw, "FXRSTOR64 FCW operation");
        auto fsw_expr        = this->symbolicEngine->createSymbolicExpression(inst, fsw_ast, fsw, "FXRSTOR64 FSW operation");
        auto ftw_expr        = this->symbolicEngine->createSymbolicExpression(inst, uftw_ast, ftw, "FXRSTOR64 Updated FTW operation");
        auto fop_expr        = this->symbolicEngine->createSymbolicExpression(inst, fop_ast, fop, "FXRSTOR64 FOP operation");
        auto fip_expr        = this->symbolicEngine->createSymbolicExpression(inst, fip_ast, fip, "FXRSTOR64 FIP operation");
        auto fcs_expr        = this->symbolicEngine->createSymbolicExpression(inst, fcs_ast, fcs, "FXRSTOR64 FCS operation");
        auto fdp_expr        = this->symbolicEngine->createSymbolicExpression(inst, fdp_ast, fdp, "FXRSTOR64 FDP operation");
        auto fds_expr        = this->symbolicEngine->createSymbolicExpression(inst, fds_ast, fds, "FXRSTOR64 FDS operation");
        auto mxcsr_expr      = this->symbolicEngine->createSymbolicExpression(inst, mxcsr_ast, mxcsr, "FXRSTOR64 MXCSR operation");
        auto mxcsr_mask_expr = this->symbolicEngine->createSymbolicExpression(inst, mxcsr_mask_ast, mxcsr_mask, "FXRSTOR64 MXCSR_MASK operation");
        auto st0_expr        = this->symbolicEngine->createSymbolicExpression(inst, st0_ast, st0, "FXRSTOR64 ST0 operation");
        auto st1_expr        = this->symbolicEngine->createSymbolicExpression(inst, st1_ast, st1, "FXRSTOR64 ST1 operation");
        auto st2_expr        = this->symbolicEngine->createSymbolicExpression(inst, st2_ast, st2, "FXRSTOR64 ST2 operation");
        auto st3_expr        = this->symbolicEngine->createSymbolicExpression(inst, st3_ast, st3, "FXRSTOR64 ST3 operation");
        auto st4_expr        = this->symbolicEngine->createSymbolicExpression(inst, st4_ast, st4, "FXRSTOR64 ST4 operation");
        auto st5_expr        = this->symbolicEngine->createSymbolicExpression(inst, st5_ast, st5, "FXRSTOR64 ST5 operation");
        auto st6_expr        = this->symbolicEngine->createSymbolicExpression(inst, st6_ast, st6, "FXRSTOR64 ST6 operation");
        auto st7_expr        = this->symbolicEngine->createSymbolicExpression(inst, st7_ast, st7, "FXRSTOR64 ST7 operation");
        auto xmm0_expr       = this->symbolicEngine->createSymbolicExpression(inst, xmm0_ast, xmm0, "FXRSTOR64 XMM0 operation");
        auto xmm1_expr       = this->symbolicEngine->createSymbolicExpression(inst, xmm1_ast, xmm1, "FXRSTOR64 XMM1 operation");
        auto xmm2_expr       = this->symbolicEngine->createSymbolicExpression(inst, xmm2_ast, xmm2, "FXRSTOR64 XMM2 operation");
        auto xmm3_expr       = this->symbolicEngine->createSymbolicExpression(inst, xmm3_ast, xmm3, "FXRSTOR64 XMM3 operation");
        auto xmm4_expr       = this->symbolicEngine->createSymbolicExpression(inst, xmm4_ast, xmm4, "FXRSTOR64 XMM4 operation");
        auto xmm5_expr       = this->symbolicEngine->createSymbolicExpression(inst, xmm5_ast, xmm5, "FXRSTOR64 XMM5 operation");
        auto xmm6_expr       = this->symbolicEngine->createSymbolicExpression(inst, xmm6_ast, xmm6, "FXRSTOR64 XMM6 operation");
        auto xmm7_expr       = this->symbolicEngine->createSymbolicExpression(inst, xmm7_ast, xmm7, "FXRSTOR64 XMM7 operation");
        auto xmm8_expr       = this->symbolicEngine->createSymbolicExpression(inst, xmm8_ast, xmm8, "FXRSTOR64 XMM8 operation");
        auto xmm9_expr       = this->symbolicEngine->createSymbolicExpression(inst, xmm9_ast, xmm9, "FXRSTOR64 XMM9 operation");
        auto xmm10_expr      = this->symbolicEngine->createSymbolicExpression(inst, xmm10_ast, xmm10, "FXRSTOR64 XMM10 operation");
        auto xmm11_expr      = this->symbolicEngine->createSymbolicExpression(inst, xmm11_ast, xmm11, "FXRSTOR64 XMM11 operation");
        auto xmm12_expr      = this->symbolicEngine->createSymbolicExpression(inst, xmm12_ast, xmm12, "FXRSTOR64 XMM12 operation");
        auto xmm13_expr      = this->symbolicEngine->createSymbolicExpression(inst, xmm13_ast, xmm13, "FXRSTOR64 XMM13 operation");
        auto xmm14_expr      = this->symbolicEngine->createSymbolicExpression(inst, xmm14_ast, xmm14, "FXRSTOR64 XMM14 operation");
        auto xmm15_expr      = this->symbolicEngine->createSymbolicExpression(inst, xmm15_ast, xmm15, "FXRSTOR64 XMM15 operation");

        /* Spread the taint */
        fcw_expr->isTainted        = this->taintEngine->taintAssignment(fcw, fcw_addr);
        fsw_expr->isTainted        = this->taintEngine->taintAssignment(fsw, fsw_addr);
        ftw_expr->isTainted        = this->taintEngine->taintAssignment(ftw, ftw_addr);
        fop_expr->isTainted        = this->taintEngine->taintAssignment(fop, fop_addr);
        fip_expr->isTainted        = this->taintEngine->taintAssignment(fip, fip_addr);
        fcs_expr->isTainted        = this->taintEngine->taintAssignment(fcs, fcs_addr);
        fdp_expr->isTainted        = this->taintEngine->taintAssignment(fdp, fdp_addr);
        fds_expr->isTainted        = this->taintEngine->taintAssignment(fds, fds_addr);
        mxcsr_expr->isTainted      = this->taintEngine->taintAssignment(mxcsr, mxcsr_addr);
        mxcsr_mask_expr->isTainted = this->taintEngine->taintAssignment(mxcsr_mask, mxcsr_mask_addr);
        st0_expr->isTainted        = this->taintEngine->taintAssignment(st0, st0_addr);
        st1_expr->isTainted        = this->taintEngine->taintAssignment(st1, st1_addr);
        st2_expr->isTainted        = this->taintEngine->taintAssignment(st2, st2_addr);
        st3_expr->isTainted        = this->taintEngine->taintAssignment(st3, st3_addr);
        st4_expr->isTainted        = this->taintEngine->taintAssignment(st4, st4_addr);
        st5_expr->isTainted        = this->taintEngine->taintAssignment(st5, st5_addr);
        st6_expr->isTainted        = this->taintEngine->taintAssignment(st6, st6_addr);
        st7_expr->isTainted        = this->taintEngine->taintAssignment(st7, st7_addr);
        xmm0_expr->isTainted       = this->taintEngine->taintAssignment(xmm0, xmm0_addr);
        xmm1_expr->isTainted       = this->taintEngine->taintAssignment(xmm1, xmm1_addr);
        xmm2_expr->isTainted       = this->taintEngine->taintAssignment(xmm2, xmm2_addr);
        xmm3_expr->isTainted       = this->taintEngine->taintAssignment(xmm3, xmm3_addr);
        xmm4_expr->isTainted       = this->taintEngine->taintAssignment(xmm4, xmm4_addr);
        xmm5_expr->isTainted       = this->taintEngine->taintAssignment(xmm5, xmm5_addr);
        xmm6_expr->isTainted       = this->taintEngine->taintAssignment(xmm6, xmm6_addr);
        xmm7_expr->isTainted       = this->taintEngine->taintAssignment(xmm7, xmm7_addr);
        xmm8_expr->isTainted       = this->taintEngine->taintAssignment(xmm8, xmm8_addr);
        xmm9_expr->isTainted       = this->taintEngine->taintAssignment(xmm9, xmm9_addr);
        xmm10_expr->isTainted      = this->taintEngine->taintAssignment(xmm10, xmm10_addr);
        xmm11_expr->isTainted      = this->taintEngine->taintAssignment(xmm11, xmm11_addr);
        xmm12_expr->isTainted      = this->taintEngine->taintAssignment(xmm12, xmm12_addr);
        xmm13_expr->isTainted      = this->taintEngine->taintAssignment(xmm13, xmm13_addr);
        xmm14_expr->isTainted      = this->taintEngine->taintAssignment(xmm14, xmm14_addr);
        xmm15_expr->isTainted      = this->taintEngine->taintAssignment(xmm15, xmm15_addr);

        /* Update the symbolic control flow */
        this->controlFlow_s(inst);
      }


      void x86Semantics::fxsave_s(triton::arch::Instruction& inst) {
        /* Fetch the current architecture */
        auto arch = this->architecture->getArchitecture();

        /* Determine if we are executing in 64 bit mode */
        auto is64bits = arch == triton::arch::architecture_e::ARCH_X86_64;

        /* Fetch the memory operand */
        auto& dst = inst.operands[0];
        auto& mem = dst.getMemory();
        auto m512byte = mem.getAddress();

        /* Check if the address is on a 16-byte boundary */
        if (m512byte & 0xF) {
          this->exception = triton::arch::FAULT_GP;
          return;
        }

        /* Fetch the FPU, STX, SSE, EFER and CS implicit operands */
        auto fcw        = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_FCW));
        auto fsw        = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_FSW));
        auto ftw        = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_FTW));
        auto fop        = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_FOP));
        auto fip        = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_FIP));
        auto fcs        = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_FCS));
        auto fdp        = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_FDP));
        auto fds        = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_FDS));
        auto mxcsr      = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_MXCSR));
        auto mxcsr_mask = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_MXCSR_MASK));
        auto st0        = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_ST0));
        auto st1        = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_ST1));
        auto st2        = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_ST2));
        auto st3        = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_ST3));
        auto st4        = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_ST4));
        auto st5        = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_ST5));
        auto st6        = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_ST6));
        auto st7        = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_ST7));
        auto xmm0       = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_XMM0));
        auto xmm1       = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_XMM1));
        auto xmm2       = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_XMM2));
        auto xmm3       = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_XMM3));
        auto xmm4       = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_XMM4));
        auto xmm5       = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_XMM5));
        auto xmm6       = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_XMM6));
        auto xmm7       = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_XMM7));
        auto ffxsr      = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_EFER_FFXSR));
        auto cs         = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_CS));

        /* Create the symbolic operands */
        auto fcw_ast        = this->symbolicEngine->getOperandAst(inst, fcw);
        auto fsw_ast        = this->symbolicEngine->getOperandAst(inst, fsw);
        auto ftw_ast        = this->symbolicEngine->getOperandAst(inst, ftw);
        auto fop_ast        = this->symbolicEngine->getOperandAst(inst, fop);
        auto fip_ast        = this->astCtxt->extract(triton::bitsize::dword - 1, 0, this->symbolicEngine->getOperandAst(inst, fip));
        auto fcs_ast        = this->symbolicEngine->getOperandAst(inst, fcs);
        auto fdp_ast        = this->astCtxt->extract(triton::bitsize::dword - 1, 0, this->symbolicEngine->getOperandAst(inst, fdp));
        auto fds_ast        = this->symbolicEngine->getOperandAst(inst, fds);
        auto mxcsr_ast      = this->symbolicEngine->getOperandAst(inst, mxcsr);
        auto mxcsr_mask_ast = this->symbolicEngine->getOperandAst(inst, mxcsr_mask);
        auto st0_ast        = this->symbolicEngine->getOperandAst(inst, st0);
        auto st1_ast        = this->symbolicEngine->getOperandAst(inst, st1);
        auto st2_ast        = this->symbolicEngine->getOperandAst(inst, st2);
        auto st3_ast        = this->symbolicEngine->getOperandAst(inst, st3);
        auto st4_ast        = this->symbolicEngine->getOperandAst(inst, st4);
        auto st5_ast        = this->symbolicEngine->getOperandAst(inst, st5);
        auto st6_ast        = this->symbolicEngine->getOperandAst(inst, st6);
        auto st7_ast        = this->symbolicEngine->getOperandAst(inst, st7);
        auto xmm0_ast       = this->symbolicEngine->getOperandAst(inst, xmm0);
        auto xmm1_ast       = this->symbolicEngine->getOperandAst(inst, xmm1);
        auto xmm2_ast       = this->symbolicEngine->getOperandAst(inst, xmm2);
        auto xmm3_ast       = this->symbolicEngine->getOperandAst(inst, xmm3);
        auto xmm4_ast       = this->symbolicEngine->getOperandAst(inst, xmm4);
        auto xmm5_ast       = this->symbolicEngine->getOperandAst(inst, xmm5);
        auto xmm6_ast       = this->symbolicEngine->getOperandAst(inst, xmm6);
        auto xmm7_ast       = this->symbolicEngine->getOperandAst(inst, xmm7);
        auto ffxsr_ast      = this->symbolicEngine->getOperandAst(inst, ffxsr);
        auto cs_ast         = this->symbolicEngine->getOperandAst(inst, cs);

        /*
          Calculate the abridged x87 FPU Tag Word (from 2 bytes to 1 byte encoding)
          - Two-bit values of 00, 01, and 10 are encoded as a 1
          - A two-bit value of 11 is encoded as a 0
        */
        auto eb_1_0 = this->astCtxt->ite(
          this->astCtxt->equal(this->astCtxt->extract(1, 0, ftw_ast), this->astCtxt->bv(3, 2)),
          this->astCtxt->bv(0, 1), this->astCtxt->bv(1, 1));

        auto eb_3_2 = this->astCtxt->ite(
          this->astCtxt->equal(this->astCtxt->extract(3, 2, ftw_ast), this->astCtxt->bv(3, 2)),
          this->astCtxt->bv(0, 1), this->astCtxt->bv(1, 1));

        auto eb_5_4 = this->astCtxt->ite(
          this->astCtxt->equal(this->astCtxt->extract(5, 4, ftw_ast), this->astCtxt->bv(3, 2)),
          this->astCtxt->bv(0, 1), this->astCtxt->bv(1, 1));

        auto eb_7_6 = this->astCtxt->ite(
          this->astCtxt->equal(this->astCtxt->extract(7, 6, ftw_ast), this->astCtxt->bv(3, 2)),
          this->astCtxt->bv(0, 1), this->astCtxt->bv(1, 1));

        auto eb_9_8 = this->astCtxt->ite(
          this->astCtxt->equal(this->astCtxt->extract(9, 8, ftw_ast), this->astCtxt->bv(3, 2)),
          this->astCtxt->bv(0, 1), this->astCtxt->bv(1, 1));

        auto eb_11_10 = this->astCtxt->ite(
          this->astCtxt->equal(this->astCtxt->extract(11, 10, ftw_ast), this->astCtxt->bv(3, 2)),
          this->astCtxt->bv(0, 1), this->astCtxt->bv(1, 1));

        auto eb_13_12 = this->astCtxt->ite(
          this->astCtxt->equal(this->astCtxt->extract(13, 12, ftw_ast), this->astCtxt->bv(3, 2)),
          this->astCtxt->bv(0, 1), this->astCtxt->bv(1, 1));

        auto eb_15_14 = this->astCtxt->ite(
          this->astCtxt->equal(this->astCtxt->extract(15, 14, ftw_ast), this->astCtxt->bv(3, 2)),
          this->astCtxt->bv(0, 1), this->astCtxt->bv(1, 1));

        auto aftw_ast = this->astCtxt->concat(eb_15_14,
          this->astCtxt->concat(eb_13_12,
          this->astCtxt->concat(eb_11_10,
          this->astCtxt->concat(eb_9_8,
          this->astCtxt->concat(eb_7_6,
          this->astCtxt->concat(eb_5_4,
          this->astCtxt->concat(eb_3_2, eb_1_0)))))));

        /* Fetch the implicit memory slots for the 'Non-64-bit Mode Layout' */
        auto fcw_addr        = triton::arch::OperandWrapper(triton::arch::MemoryAccess(m512byte + 0, fcw.getSize()));
        auto fsw_addr        = triton::arch::OperandWrapper(triton::arch::MemoryAccess(m512byte + 2, fsw.getSize()));
        auto ftw_addr        = triton::arch::OperandWrapper(triton::arch::MemoryAccess(m512byte + 4, ftw.getSize() / 2));
        auto fop_addr        = triton::arch::OperandWrapper(triton::arch::MemoryAccess(m512byte + 6, fop.getSize()));
        auto fip_addr        = triton::arch::OperandWrapper(triton::arch::MemoryAccess(m512byte + 8, fip.getSize() / 2));
        auto fcs_addr        = triton::arch::OperandWrapper(triton::arch::MemoryAccess(m512byte + 12, fcs.getSize()));
        auto fdp_addr        = triton::arch::OperandWrapper(triton::arch::MemoryAccess(m512byte + 16, fdp.getSize() / 2));
        auto fds_addr        = triton::arch::OperandWrapper(triton::arch::MemoryAccess(m512byte + 20, fds.getSize()));
        auto mxcsr_addr      = triton::arch::OperandWrapper(triton::arch::MemoryAccess(m512byte + 24, mxcsr.getSize()));
        auto mxcsr_mask_addr = triton::arch::OperandWrapper(triton::arch::MemoryAccess(m512byte + 28, mxcsr_mask.getSize()));
        auto st0_addr        = triton::arch::OperandWrapper(triton::arch::MemoryAccess(m512byte + 32,  st0.getSize()));
        auto st1_addr        = triton::arch::OperandWrapper(triton::arch::MemoryAccess(m512byte + 48,  st1.getSize()));
        auto st2_addr        = triton::arch::OperandWrapper(triton::arch::MemoryAccess(m512byte + 64,  st2.getSize()));
        auto st3_addr        = triton::arch::OperandWrapper(triton::arch::MemoryAccess(m512byte + 80,  st3.getSize()));
        auto st4_addr        = triton::arch::OperandWrapper(triton::arch::MemoryAccess(m512byte + 96,  st4.getSize()));
        auto st5_addr        = triton::arch::OperandWrapper(triton::arch::MemoryAccess(m512byte + 112, st5.getSize()));
        auto st6_addr        = triton::arch::OperandWrapper(triton::arch::MemoryAccess(m512byte + 128, st6.getSize()));
        auto st7_addr        = triton::arch::OperandWrapper(triton::arch::MemoryAccess(m512byte + 144, st7.getSize()));
        auto xmm0_addr       = triton::arch::OperandWrapper(triton::arch::MemoryAccess(m512byte + 160, xmm0.getSize()));
        auto xmm1_addr       = triton::arch::OperandWrapper(triton::arch::MemoryAccess(m512byte + 176, xmm1.getSize()));
        auto xmm2_addr       = triton::arch::OperandWrapper(triton::arch::MemoryAccess(m512byte + 192, xmm2.getSize()));
        auto xmm3_addr       = triton::arch::OperandWrapper(triton::arch::MemoryAccess(m512byte + 208, xmm3.getSize()));
        auto xmm4_addr       = triton::arch::OperandWrapper(triton::arch::MemoryAccess(m512byte + 224, xmm4.getSize()));
        auto xmm5_addr       = triton::arch::OperandWrapper(triton::arch::MemoryAccess(m512byte + 240, xmm5.getSize()));
        auto xmm6_addr       = triton::arch::OperandWrapper(triton::arch::MemoryAccess(m512byte + 256, xmm6.getSize()));
        auto xmm7_addr       = triton::arch::OperandWrapper(triton::arch::MemoryAccess(m512byte + 272, xmm7.getSize()));

        /* Fetch the original values of the XMM0-XMM7 memory spaces */
        auto xmm0_orig = this->symbolicEngine->getOperandAst(xmm0_addr);
        auto xmm1_orig = this->symbolicEngine->getOperandAst(xmm1_addr);
        auto xmm2_orig = this->symbolicEngine->getOperandAst(xmm2_addr);
        auto xmm3_orig = this->symbolicEngine->getOperandAst(xmm3_addr);
        auto xmm4_orig = this->symbolicEngine->getOperandAst(xmm4_addr);
        auto xmm5_orig = this->symbolicEngine->getOperandAst(xmm5_addr);
        auto xmm6_orig = this->symbolicEngine->getOperandAst(xmm6_addr);
        auto xmm7_orig = this->symbolicEngine->getOperandAst(xmm7_addr);

        /* Check if we are running in CPL = 0 (ring 0) and if the FFXSR bit is set in EFER */
        auto cpl     = this->astCtxt->equal(this->astCtxt->extract(1, 0, cs_ast), this->astCtxt->bv(0, 2));
        auto ffx     = this->astCtxt->equal(ffxsr_ast, this->astCtxt->bv(1, 1));
        auto b64     = this->astCtxt->equal(this->astCtxt->bv(is64bits, 1), this->astCtxt->bv(1, 1));
        auto is_fast = this->astCtxt->land(this->astCtxt->land(cpl, ffx), b64);

        /* Apply the fast save logic if needed */
        xmm0_ast  = this->astCtxt->ite(is_fast, xmm0_orig,  xmm0_ast);
        xmm1_ast  = this->astCtxt->ite(is_fast, xmm1_orig,  xmm1_ast);
        xmm2_ast  = this->astCtxt->ite(is_fast, xmm2_orig,  xmm2_ast);
        xmm3_ast  = this->astCtxt->ite(is_fast, xmm3_orig,  xmm3_ast);
        xmm4_ast  = this->astCtxt->ite(is_fast, xmm4_orig,  xmm4_ast);
        xmm5_ast  = this->astCtxt->ite(is_fast, xmm5_orig,  xmm5_ast);
        xmm6_ast  = this->astCtxt->ite(is_fast, xmm6_orig,  xmm6_ast);
        xmm7_ast  = this->astCtxt->ite(is_fast, xmm7_orig,  xmm7_ast);

        /* Craft the symbolic expressions */
        auto fcw_expr        = this->symbolicEngine->createSymbolicExpression(inst, fcw_ast, fcw_addr, "FXSAVE FCW operation");
        auto fsw_expr        = this->symbolicEngine->createSymbolicExpression(inst, fsw_ast, fsw_addr, "FXSAVE FSW operation");
        auto ftw_expr        = this->symbolicEngine->createSymbolicExpression(inst, aftw_ast, ftw_addr, "FXSAVE Abridged FTW operation");
        auto fop_expr        = this->symbolicEngine->createSymbolicExpression(inst, fop_ast, fop_addr, "FXSAVE FOP operation");
        auto fip_expr        = this->symbolicEngine->createSymbolicExpression(inst, fip_ast, fip_addr, "FXSAVE FIP operation");
        auto fcs_expr        = this->symbolicEngine->createSymbolicExpression(inst, fcs_ast, fcs_addr, "FXSAVE FCS operation");
        auto fdp_expr        = this->symbolicEngine->createSymbolicExpression(inst, fdp_ast, fdp_addr, "FXSAVE FDP operation");
        auto fds_expr        = this->symbolicEngine->createSymbolicExpression(inst, fds_ast, fds_addr, "FXSAVE FDS operation");
        auto mxcsr_expr      = this->symbolicEngine->createSymbolicExpression(inst, mxcsr_ast, mxcsr_addr, "FXSAVE MXCSR operation");
        auto mxcsr_mask_expr = this->symbolicEngine->createSymbolicExpression(inst, mxcsr_mask_ast, mxcsr_mask_addr, "FXSAVE MXCSR_MASK operation");
        auto st0_expr        = this->symbolicEngine->createSymbolicExpression(inst, st0_ast, st0_addr, "FXSAVE ST0 operation");
        auto st1_expr        = this->symbolicEngine->createSymbolicExpression(inst, st1_ast, st1_addr, "FXSAVE ST1 operation");
        auto st2_expr        = this->symbolicEngine->createSymbolicExpression(inst, st2_ast, st2_addr, "FXSAVE ST2 operation");
        auto st3_expr        = this->symbolicEngine->createSymbolicExpression(inst, st3_ast, st3_addr, "FXSAVE ST3 operation");
        auto st4_expr        = this->symbolicEngine->createSymbolicExpression(inst, st4_ast, st4_addr, "FXSAVE ST4 operation");
        auto st5_expr        = this->symbolicEngine->createSymbolicExpression(inst, st5_ast, st5_addr, "FXSAVE ST5 operation");
        auto st6_expr        = this->symbolicEngine->createSymbolicExpression(inst, st6_ast, st6_addr, "FXSAVE ST6 operation");
        auto st7_expr        = this->symbolicEngine->createSymbolicExpression(inst, st7_ast, st7_addr, "FXSAVE ST7 operation");
        auto xmm0_expr       = this->symbolicEngine->createSymbolicExpression(inst, xmm0_ast, xmm0_addr, "FXSAVE XMM0 operation");
        auto xmm1_expr       = this->symbolicEngine->createSymbolicExpression(inst, xmm1_ast, xmm1_addr, "FXSAVE XMM1 operation");
        auto xmm2_expr       = this->symbolicEngine->createSymbolicExpression(inst, xmm2_ast, xmm2_addr, "FXSAVE XMM2 operation");
        auto xmm3_expr       = this->symbolicEngine->createSymbolicExpression(inst, xmm3_ast, xmm3_addr, "FXSAVE XMM3 operation");
        auto xmm4_expr       = this->symbolicEngine->createSymbolicExpression(inst, xmm4_ast, xmm4_addr, "FXSAVE XMM4 operation");
        auto xmm5_expr       = this->symbolicEngine->createSymbolicExpression(inst, xmm5_ast, xmm5_addr, "FXSAVE XMM5 operation");
        auto xmm6_expr       = this->symbolicEngine->createSymbolicExpression(inst, xmm6_ast, xmm6_addr, "FXSAVE XMM6 operation");
        auto xmm7_expr       = this->symbolicEngine->createSymbolicExpression(inst, xmm7_ast, xmm7_addr, "FXSAVE XMM7 operation");

        /* Spread the taint */
        fcw_expr->isTainted        = this->taintEngine->taintAssignment(fcw_addr, fcw);
        fsw_expr->isTainted        = this->taintEngine->taintAssignment(fsw_addr, fsw);
        ftw_expr->isTainted        = this->taintEngine->taintAssignment(ftw_addr, ftw);
        fop_expr->isTainted        = this->taintEngine->taintAssignment(fop_addr, fop);
        fip_expr->isTainted        = this->taintEngine->taintAssignment(fip_addr, fip);
        fcs_expr->isTainted        = this->taintEngine->taintAssignment(fcs_addr, fcs);
        fdp_expr->isTainted        = this->taintEngine->taintAssignment(fdp_addr, fdp);
        fds_expr->isTainted        = this->taintEngine->taintAssignment(fds_addr, fds);
        mxcsr_expr->isTainted      = this->taintEngine->taintAssignment(mxcsr_addr, mxcsr);
        mxcsr_mask_expr->isTainted = this->taintEngine->taintAssignment(mxcsr_mask_addr, mxcsr_mask);
        st0_expr->isTainted        = this->taintEngine->taintAssignment(st0_addr, st0);
        st1_expr->isTainted        = this->taintEngine->taintAssignment(st1_addr, st1);
        st2_expr->isTainted        = this->taintEngine->taintAssignment(st2_addr, st2);
        st3_expr->isTainted        = this->taintEngine->taintAssignment(st3_addr, st3);
        st4_expr->isTainted        = this->taintEngine->taintAssignment(st4_addr, st4);
        st5_expr->isTainted        = this->taintEngine->taintAssignment(st5_addr, st5);
        st6_expr->isTainted        = this->taintEngine->taintAssignment(st6_addr, st6);
        st7_expr->isTainted        = this->taintEngine->taintAssignment(st7_addr, st7);
        xmm0_expr->isTainted       = this->taintEngine->taintAssignment(xmm0_addr, xmm0);
        xmm1_expr->isTainted       = this->taintEngine->taintAssignment(xmm1_addr, xmm1);
        xmm2_expr->isTainted       = this->taintEngine->taintAssignment(xmm2_addr, xmm2);
        xmm3_expr->isTainted       = this->taintEngine->taintAssignment(xmm3_addr, xmm3);
        xmm4_expr->isTainted       = this->taintEngine->taintAssignment(xmm4_addr, xmm4);
        xmm5_expr->isTainted       = this->taintEngine->taintAssignment(xmm5_addr, xmm5);
        xmm6_expr->isTainted       = this->taintEngine->taintAssignment(xmm6_addr, xmm6);
        xmm7_expr->isTainted       = this->taintEngine->taintAssignment(xmm7_addr, xmm7);

        /* Additional semantics, symbolic expressions and tainting for the '64-bit Mode Layout (with REX.W = 0)' */
        if (is64bits) {
          auto xmm8  = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_XMM8));
          auto xmm9  = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_XMM9));
          auto xmm10 = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_XMM10));
          auto xmm11 = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_XMM11));
          auto xmm12 = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_XMM12));
          auto xmm13 = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_XMM13));
          auto xmm14 = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_XMM14));
          auto xmm15 = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_XMM15));

          auto xmm8_ast  = this->symbolicEngine->getOperandAst(inst, xmm8);
          auto xmm9_ast  = this->symbolicEngine->getOperandAst(inst, xmm9);
          auto xmm10_ast = this->symbolicEngine->getOperandAst(inst, xmm10);
          auto xmm11_ast = this->symbolicEngine->getOperandAst(inst, xmm11);
          auto xmm12_ast = this->symbolicEngine->getOperandAst(inst, xmm12);
          auto xmm13_ast = this->symbolicEngine->getOperandAst(inst, xmm13);
          auto xmm14_ast = this->symbolicEngine->getOperandAst(inst, xmm14);
          auto xmm15_ast = this->symbolicEngine->getOperandAst(inst, xmm15);

          auto xmm8_addr  = triton::arch::OperandWrapper(triton::arch::MemoryAccess(m512byte + 288, xmm8.getSize()));
          auto xmm9_addr  = triton::arch::OperandWrapper(triton::arch::MemoryAccess(m512byte + 304, xmm9.getSize()));
          auto xmm10_addr = triton::arch::OperandWrapper(triton::arch::MemoryAccess(m512byte + 320, xmm10.getSize()));
          auto xmm11_addr = triton::arch::OperandWrapper(triton::arch::MemoryAccess(m512byte + 336, xmm11.getSize()));
          auto xmm12_addr = triton::arch::OperandWrapper(triton::arch::MemoryAccess(m512byte + 352, xmm12.getSize()));
          auto xmm13_addr = triton::arch::OperandWrapper(triton::arch::MemoryAccess(m512byte + 368, xmm13.getSize()));
          auto xmm14_addr = triton::arch::OperandWrapper(triton::arch::MemoryAccess(m512byte + 384, xmm14.getSize()));
          auto xmm15_addr = triton::arch::OperandWrapper(triton::arch::MemoryAccess(m512byte + 400, xmm15.getSize()));

          /* Fetch the original values of the XMM8-XMM15 memory spaces */
          auto xmm8_orig  = this->symbolicEngine->getOperandAst(xmm8_addr);
          auto xmm9_orig  = this->symbolicEngine->getOperandAst(xmm9_addr);
          auto xmm10_orig = this->symbolicEngine->getOperandAst(xmm10_addr);
          auto xmm11_orig = this->symbolicEngine->getOperandAst(xmm11_addr);
          auto xmm12_orig = this->symbolicEngine->getOperandAst(xmm12_addr);
          auto xmm13_orig = this->symbolicEngine->getOperandAst(xmm13_addr);
          auto xmm14_orig = this->symbolicEngine->getOperandAst(xmm14_addr);
          auto xmm15_orig = this->symbolicEngine->getOperandAst(xmm15_addr);

          /* Check if we are running in CPL = 0 (ring 0) and if the FFXSR bit is set in EFER */
          auto cpl     = this->astCtxt->equal(this->astCtxt->extract(1, 0, cs_ast), this->astCtxt->bv(0, 2));
          auto ffx     = this->astCtxt->equal(ffxsr_ast, this->astCtxt->bv(1, 1));
          auto is_fast = this->astCtxt->land(cpl, ffx);

          /* Apply the fast save logic if needed */
          xmm8_ast  = this->astCtxt->ite(is_fast, xmm8_orig,  xmm8_ast);
          xmm9_ast  = this->astCtxt->ite(is_fast, xmm9_orig,  xmm9_ast);
          xmm10_ast = this->astCtxt->ite(is_fast, xmm10_orig, xmm10_ast);
          xmm11_ast = this->astCtxt->ite(is_fast, xmm11_orig, xmm11_ast);
          xmm12_ast = this->astCtxt->ite(is_fast, xmm12_orig, xmm12_ast);
          xmm13_ast = this->astCtxt->ite(is_fast, xmm13_orig, xmm13_ast);
          xmm14_ast = this->astCtxt->ite(is_fast, xmm14_orig, xmm14_ast);
          xmm15_ast = this->astCtxt->ite(is_fast, xmm15_orig, xmm15_ast);

          auto xmm8_expr  = this->symbolicEngine->createSymbolicExpression(inst, xmm8_ast, xmm8_addr, "FXSAVE XMM8 operation");
          auto xmm9_expr  = this->symbolicEngine->createSymbolicExpression(inst, xmm9_ast, xmm9_addr, "FXSAVE XMM9 operation");
          auto xmm10_expr = this->symbolicEngine->createSymbolicExpression(inst, xmm10_ast, xmm10_addr, "FXSAVE XMM10 operation");
          auto xmm11_expr = this->symbolicEngine->createSymbolicExpression(inst, xmm11_ast, xmm11_addr, "FXSAVE XMM11 operation");
          auto xmm12_expr = this->symbolicEngine->createSymbolicExpression(inst, xmm12_ast, xmm12_addr, "FXSAVE XMM12 operation");
          auto xmm13_expr = this->symbolicEngine->createSymbolicExpression(inst, xmm13_ast, xmm13_addr, "FXSAVE XMM13 operation");
          auto xmm14_expr = this->symbolicEngine->createSymbolicExpression(inst, xmm14_ast, xmm14_addr, "FXSAVE XMM14 operation");
          auto xmm15_expr = this->symbolicEngine->createSymbolicExpression(inst, xmm15_ast, xmm15_addr, "FXSAVE XMM15 operation");

          xmm8_expr->isTainted  = this->taintEngine->taintAssignment(xmm8_addr, xmm8);
          xmm9_expr->isTainted  = this->taintEngine->taintAssignment(xmm9_addr, xmm9);
          xmm10_expr->isTainted = this->taintEngine->taintAssignment(xmm10_addr, xmm10);
          xmm11_expr->isTainted = this->taintEngine->taintAssignment(xmm11_addr, xmm11);
          xmm12_expr->isTainted = this->taintEngine->taintAssignment(xmm12_addr, xmm12);
          xmm13_expr->isTainted = this->taintEngine->taintAssignment(xmm13_addr, xmm13);
          xmm14_expr->isTainted = this->taintEngine->taintAssignment(xmm14_addr, xmm14);
          xmm15_expr->isTainted = this->taintEngine->taintAssignment(xmm15_addr, xmm15);
        }

        /* Update the symbolic control flow */
        this->controlFlow_s(inst);
      }


      void x86Semantics::fxsave64_s(triton::arch::Instruction& inst) {
        /* Fetch the memory operand */
        auto& dst = inst.operands[0];
        auto& mem = dst.getMemory();
        auto m512byte = mem.getAddress();

        /* Check if the address is on a 16-byte boundary */
        if (m512byte & 0xF) {
          this->exception = triton::arch::FAULT_GP;
          return;
        }

        /* Fetch the FPU, STX, SSE, EFER and CS implicit operands */
        auto fcw        = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_FCW));
        auto fsw        = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_FSW));
        auto ftw        = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_FTW));
        auto fop        = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_FOP));
        auto fip        = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_FIP));
        auto fcs        = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_FCS));
        auto fdp        = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_FDP));
        auto fds        = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_FDS));
        auto mxcsr      = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_MXCSR));
        auto mxcsr_mask = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_MXCSR_MASK));
        auto st0        = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_ST0));
        auto st1        = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_ST1));
        auto st2        = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_ST2));
        auto st3        = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_ST3));
        auto st4        = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_ST4));
        auto st5        = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_ST5));
        auto st6        = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_ST6));
        auto st7        = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_ST7));
        auto xmm0       = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_XMM0));
        auto xmm1       = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_XMM1));
        auto xmm2       = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_XMM2));
        auto xmm3       = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_XMM3));
        auto xmm4       = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_XMM4));
        auto xmm5       = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_XMM5));
        auto xmm6       = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_XMM6));
        auto xmm7       = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_XMM7));
        auto xmm8       = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_XMM8));
        auto xmm9       = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_XMM9));
        auto xmm10      = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_XMM10));
        auto xmm11      = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_XMM11));
        auto xmm12      = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_XMM12));
        auto xmm13      = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_XMM13));
        auto xmm14      = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_XMM14));
        auto xmm15      = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_XMM15));
        auto ffxsr      = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_EFER_FFXSR));
        auto cs         = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_CS));

        /* Create the symbolic operands */
        auto fcw_ast        = this->symbolicEngine->getOperandAst(inst, fcw);
        auto fsw_ast        = this->symbolicEngine->getOperandAst(inst, fsw);
        auto ftw_ast        = this->symbolicEngine->getOperandAst(inst, ftw);
        auto fop_ast        = this->symbolicEngine->getOperandAst(inst, fop);
        auto fip_ast        = this->symbolicEngine->getOperandAst(inst, fip);
        auto fcs_ast        = this->symbolicEngine->getOperandAst(inst, fcs);
        auto fdp_ast        = this->symbolicEngine->getOperandAst(inst, fdp);
        auto fds_ast        = this->symbolicEngine->getOperandAst(inst, fds);
        auto mxcsr_ast      = this->symbolicEngine->getOperandAst(inst, mxcsr);
        auto mxcsr_mask_ast = this->symbolicEngine->getOperandAst(inst, mxcsr_mask);
        auto st0_ast        = this->symbolicEngine->getOperandAst(inst, st0);
        auto st1_ast        = this->symbolicEngine->getOperandAst(inst, st1);
        auto st2_ast        = this->symbolicEngine->getOperandAst(inst, st2);
        auto st3_ast        = this->symbolicEngine->getOperandAst(inst, st3);
        auto st4_ast        = this->symbolicEngine->getOperandAst(inst, st4);
        auto st5_ast        = this->symbolicEngine->getOperandAst(inst, st5);
        auto st6_ast        = this->symbolicEngine->getOperandAst(inst, st6);
        auto st7_ast        = this->symbolicEngine->getOperandAst(inst, st7);
        auto xmm0_ast       = this->symbolicEngine->getOperandAst(inst, xmm0);
        auto xmm1_ast       = this->symbolicEngine->getOperandAst(inst, xmm1);
        auto xmm2_ast       = this->symbolicEngine->getOperandAst(inst, xmm2);
        auto xmm3_ast       = this->symbolicEngine->getOperandAst(inst, xmm3);
        auto xmm4_ast       = this->symbolicEngine->getOperandAst(inst, xmm4);
        auto xmm5_ast       = this->symbolicEngine->getOperandAst(inst, xmm5);
        auto xmm6_ast       = this->symbolicEngine->getOperandAst(inst, xmm6);
        auto xmm7_ast       = this->symbolicEngine->getOperandAst(inst, xmm7);
        auto xmm8_ast       = this->symbolicEngine->getOperandAst(inst, xmm8);
        auto xmm9_ast       = this->symbolicEngine->getOperandAst(inst, xmm9);
        auto xmm10_ast      = this->symbolicEngine->getOperandAst(inst, xmm10);
        auto xmm11_ast      = this->symbolicEngine->getOperandAst(inst, xmm11);
        auto xmm12_ast      = this->symbolicEngine->getOperandAst(inst, xmm12);
        auto xmm13_ast      = this->symbolicEngine->getOperandAst(inst, xmm13);
        auto xmm14_ast      = this->symbolicEngine->getOperandAst(inst, xmm14);
        auto xmm15_ast      = this->symbolicEngine->getOperandAst(inst, xmm15);
        auto ffxsr_ast      = this->symbolicEngine->getOperandAst(inst, ffxsr);
        auto cs_ast         = this->symbolicEngine->getOperandAst(inst, cs);

        /*
          Calculate the abridged x87 FPU Tag Word (from 2 bytes to 1 byte encoding)
          - Two-bit values of 00, 01, and 10 are encoded as a 1
          - A two-bit value of 11 is encoded as a 0
        */
        auto eb_1_0 = this->astCtxt->ite(
          this->astCtxt->equal(this->astCtxt->extract(1, 0, ftw_ast), this->astCtxt->bv(3, 2)),
          this->astCtxt->bv(0, 1), this->astCtxt->bv(1, 1));

        auto eb_3_2 = this->astCtxt->ite(
          this->astCtxt->equal(this->astCtxt->extract(3, 2, ftw_ast), this->astCtxt->bv(3, 2)),
          this->astCtxt->bv(0, 1), this->astCtxt->bv(1, 1));

        auto eb_5_4 = this->astCtxt->ite(
          this->astCtxt->equal(this->astCtxt->extract(5, 4, ftw_ast), this->astCtxt->bv(3, 2)),
          this->astCtxt->bv(0, 1), this->astCtxt->bv(1, 1));

        auto eb_7_6 = this->astCtxt->ite(
          this->astCtxt->equal(this->astCtxt->extract(7, 6, ftw_ast), this->astCtxt->bv(3, 2)),
          this->astCtxt->bv(0, 1), this->astCtxt->bv(1, 1));

        auto eb_9_8 = this->astCtxt->ite(
          this->astCtxt->equal(this->astCtxt->extract(9, 8, ftw_ast), this->astCtxt->bv(3, 2)),
          this->astCtxt->bv(0, 1), this->astCtxt->bv(1, 1));

        auto eb_11_10 = this->astCtxt->ite(
          this->astCtxt->equal(this->astCtxt->extract(11, 10, ftw_ast), this->astCtxt->bv(3, 2)),
          this->astCtxt->bv(0, 1), this->astCtxt->bv(1, 1));

        auto eb_13_12 = this->astCtxt->ite(
          this->astCtxt->equal(this->astCtxt->extract(13, 12, ftw_ast), this->astCtxt->bv(3, 2)),
          this->astCtxt->bv(0, 1), this->astCtxt->bv(1, 1));

        auto eb_15_14 = this->astCtxt->ite(
          this->astCtxt->equal(this->astCtxt->extract(15, 14, ftw_ast), this->astCtxt->bv(3, 2)),
          this->astCtxt->bv(0, 1), this->astCtxt->bv(1, 1));

        auto aftw_ast = this->astCtxt->concat(eb_15_14,
          this->astCtxt->concat(eb_13_12,
          this->astCtxt->concat(eb_11_10,
          this->astCtxt->concat(eb_9_8,
          this->astCtxt->concat(eb_7_6,
          this->astCtxt->concat(eb_5_4,
          this->astCtxt->concat(eb_3_2, eb_1_0)))))));

        /* Fetch the implicit memory slots for the '64-bit Mode Layout (with REX.W = 1)' */
        auto fcw_addr        = triton::arch::OperandWrapper(triton::arch::MemoryAccess(m512byte + 0, fcw.getSize()));
        auto fsw_addr        = triton::arch::OperandWrapper(triton::arch::MemoryAccess(m512byte + 2, fsw.getSize()));
        auto ftw_addr        = triton::arch::OperandWrapper(triton::arch::MemoryAccess(m512byte + 4, ftw.getSize() / 2));
        auto fop_addr        = triton::arch::OperandWrapper(triton::arch::MemoryAccess(m512byte + 6, fop.getSize()));
        auto fip_addr        = triton::arch::OperandWrapper(triton::arch::MemoryAccess(m512byte + 8, fip.getSize()));
        auto fcs_addr        = triton::arch::OperandWrapper(triton::arch::MemoryAccess(m512byte + 12, fcs.getSize()));
        auto fdp_addr        = triton::arch::OperandWrapper(triton::arch::MemoryAccess(m512byte + 16, fdp.getSize()));
        auto fds_addr        = triton::arch::OperandWrapper(triton::arch::MemoryAccess(m512byte + 20, fds.getSize()));
        auto mxcsr_addr      = triton::arch::OperandWrapper(triton::arch::MemoryAccess(m512byte + 24, mxcsr.getSize()));
        auto mxcsr_mask_addr = triton::arch::OperandWrapper(triton::arch::MemoryAccess(m512byte + 28, mxcsr_mask.getSize()));
        auto st0_addr        = triton::arch::OperandWrapper(triton::arch::MemoryAccess(m512byte + 32,  st0.getSize()));
        auto st1_addr        = triton::arch::OperandWrapper(triton::arch::MemoryAccess(m512byte + 48,  st1.getSize()));
        auto st2_addr        = triton::arch::OperandWrapper(triton::arch::MemoryAccess(m512byte + 64,  st2.getSize()));
        auto st3_addr        = triton::arch::OperandWrapper(triton::arch::MemoryAccess(m512byte + 80,  st3.getSize()));
        auto st4_addr        = triton::arch::OperandWrapper(triton::arch::MemoryAccess(m512byte + 96,  st4.getSize()));
        auto st5_addr        = triton::arch::OperandWrapper(triton::arch::MemoryAccess(m512byte + 112, st5.getSize()));
        auto st6_addr        = triton::arch::OperandWrapper(triton::arch::MemoryAccess(m512byte + 128, st6.getSize()));
        auto st7_addr        = triton::arch::OperandWrapper(triton::arch::MemoryAccess(m512byte + 144, st7.getSize()));
        auto xmm0_addr       = triton::arch::OperandWrapper(triton::arch::MemoryAccess(m512byte + 160, xmm0.getSize()));
        auto xmm1_addr       = triton::arch::OperandWrapper(triton::arch::MemoryAccess(m512byte + 176, xmm1.getSize()));
        auto xmm2_addr       = triton::arch::OperandWrapper(triton::arch::MemoryAccess(m512byte + 192, xmm2.getSize()));
        auto xmm3_addr       = triton::arch::OperandWrapper(triton::arch::MemoryAccess(m512byte + 208, xmm3.getSize()));
        auto xmm4_addr       = triton::arch::OperandWrapper(triton::arch::MemoryAccess(m512byte + 224, xmm4.getSize()));
        auto xmm5_addr       = triton::arch::OperandWrapper(triton::arch::MemoryAccess(m512byte + 240, xmm5.getSize()));
        auto xmm6_addr       = triton::arch::OperandWrapper(triton::arch::MemoryAccess(m512byte + 256, xmm6.getSize()));
        auto xmm7_addr       = triton::arch::OperandWrapper(triton::arch::MemoryAccess(m512byte + 272, xmm7.getSize()));
        auto xmm8_addr       = triton::arch::OperandWrapper(triton::arch::MemoryAccess(m512byte + 288, xmm8.getSize()));
        auto xmm9_addr       = triton::arch::OperandWrapper(triton::arch::MemoryAccess(m512byte + 304, xmm9.getSize()));
        auto xmm10_addr      = triton::arch::OperandWrapper(triton::arch::MemoryAccess(m512byte + 320, xmm10.getSize()));
        auto xmm11_addr      = triton::arch::OperandWrapper(triton::arch::MemoryAccess(m512byte + 336, xmm11.getSize()));
        auto xmm12_addr      = triton::arch::OperandWrapper(triton::arch::MemoryAccess(m512byte + 352, xmm12.getSize()));
        auto xmm13_addr      = triton::arch::OperandWrapper(triton::arch::MemoryAccess(m512byte + 368, xmm13.getSize()));
        auto xmm14_addr      = triton::arch::OperandWrapper(triton::arch::MemoryAccess(m512byte + 384, xmm14.getSize()));
        auto xmm15_addr      = triton::arch::OperandWrapper(triton::arch::MemoryAccess(m512byte + 400, xmm15.getSize()));

        /* Fetch the original values of the XMM0-XMM7 memory spaces */
        auto xmm0_orig  = this->symbolicEngine->getOperandAst(xmm0_addr);
        auto xmm1_orig  = this->symbolicEngine->getOperandAst(xmm1_addr);
        auto xmm2_orig  = this->symbolicEngine->getOperandAst(xmm2_addr);
        auto xmm3_orig  = this->symbolicEngine->getOperandAst(xmm3_addr);
        auto xmm4_orig  = this->symbolicEngine->getOperandAst(xmm4_addr);
        auto xmm5_orig  = this->symbolicEngine->getOperandAst(xmm5_addr);
        auto xmm6_orig  = this->symbolicEngine->getOperandAst(xmm6_addr);
        auto xmm7_orig  = this->symbolicEngine->getOperandAst(xmm7_addr);
        auto xmm8_orig  = this->symbolicEngine->getOperandAst(xmm8_addr);
        auto xmm9_orig  = this->symbolicEngine->getOperandAst(xmm9_addr);
        auto xmm10_orig = this->symbolicEngine->getOperandAst(xmm10_addr);
        auto xmm11_orig = this->symbolicEngine->getOperandAst(xmm11_addr);
        auto xmm12_orig = this->symbolicEngine->getOperandAst(xmm12_addr);
        auto xmm13_orig = this->symbolicEngine->getOperandAst(xmm13_addr);
        auto xmm14_orig = this->symbolicEngine->getOperandAst(xmm14_addr);
        auto xmm15_orig = this->symbolicEngine->getOperandAst(xmm15_addr);

        /* Check if we are running in CPL = 0 (ring 0) and if the FFXSR bit is set in EFER */
        auto cpl     = this->astCtxt->equal(this->astCtxt->extract(1, 0, cs_ast), this->astCtxt->bv(0, 2));
        auto ffx     = this->astCtxt->equal(ffxsr_ast, this->astCtxt->bv(1, 1));
        auto is_fast = this->astCtxt->land(cpl, ffx);

        /* Apply the fast save logic if needed */
        xmm0_ast  = this->astCtxt->ite(is_fast, xmm0_orig,  xmm0_ast);
        xmm1_ast  = this->astCtxt->ite(is_fast, xmm1_orig,  xmm1_ast);
        xmm2_ast  = this->astCtxt->ite(is_fast, xmm2_orig,  xmm2_ast);
        xmm3_ast  = this->astCtxt->ite(is_fast, xmm3_orig,  xmm3_ast);
        xmm4_ast  = this->astCtxt->ite(is_fast, xmm4_orig,  xmm4_ast);
        xmm5_ast  = this->astCtxt->ite(is_fast, xmm5_orig,  xmm5_ast);
        xmm6_ast  = this->astCtxt->ite(is_fast, xmm6_orig,  xmm6_ast);
        xmm7_ast  = this->astCtxt->ite(is_fast, xmm7_orig,  xmm7_ast);
        xmm8_ast  = this->astCtxt->ite(is_fast, xmm8_orig,  xmm8_ast);
        xmm9_ast  = this->astCtxt->ite(is_fast, xmm9_orig,  xmm9_ast);
        xmm10_ast = this->astCtxt->ite(is_fast, xmm10_orig, xmm10_ast);
        xmm11_ast = this->astCtxt->ite(is_fast, xmm11_orig, xmm11_ast);
        xmm12_ast = this->astCtxt->ite(is_fast, xmm12_orig, xmm12_ast);
        xmm13_ast = this->astCtxt->ite(is_fast, xmm13_orig, xmm13_ast);
        xmm14_ast = this->astCtxt->ite(is_fast, xmm14_orig, xmm14_ast);
        xmm15_ast = this->astCtxt->ite(is_fast, xmm15_orig, xmm15_ast);

        /* Craft the symbolic expressions */
        auto fcw_expr        = this->symbolicEngine->createSymbolicExpression(inst, fcw_ast, fcw_addr, "FXSAVE64 FCW operation");
        auto fsw_expr        = this->symbolicEngine->createSymbolicExpression(inst, fsw_ast, fsw_addr, "FXSAVE64 FSW operation");
        auto ftw_expr        = this->symbolicEngine->createSymbolicExpression(inst, aftw_ast, ftw_addr, "FXSAVE64 Abridged FTW operation");
        auto fop_expr        = this->symbolicEngine->createSymbolicExpression(inst, fop_ast, fop_addr, "FXSAVE64 FOP operation");
        auto fip_expr        = this->symbolicEngine->createSymbolicExpression(inst, fip_ast, fip_addr, "FXSAVE64 FIP operation");
        auto fcs_expr        = this->symbolicEngine->createSymbolicExpression(inst, fcs_ast, fcs_addr, "FXSAVE64 FCS operation");
        auto fdp_expr        = this->symbolicEngine->createSymbolicExpression(inst, fdp_ast, fdp_addr, "FXSAVE64 FDP operation");
        auto fds_expr        = this->symbolicEngine->createSymbolicExpression(inst, fds_ast, fds_addr, "FXSAVE64 FDS operation");
        auto mxcsr_expr      = this->symbolicEngine->createSymbolicExpression(inst, mxcsr_ast, mxcsr_addr, "FXSAVE64 MXCSR operation");
        auto mxcsr_mask_expr = this->symbolicEngine->createSymbolicExpression(inst, mxcsr_mask_ast, mxcsr_mask_addr, "FXSAVE64 MXCSR_MASK operation");
        auto st0_expr        = this->symbolicEngine->createSymbolicExpression(inst, st0_ast, st0_addr, "FXSAVE64 ST0 operation");
        auto st1_expr        = this->symbolicEngine->createSymbolicExpression(inst, st1_ast, st1_addr, "FXSAVE64 ST1 operation");
        auto st2_expr        = this->symbolicEngine->createSymbolicExpression(inst, st2_ast, st2_addr, "FXSAVE64 ST2 operation");
        auto st3_expr        = this->symbolicEngine->createSymbolicExpression(inst, st3_ast, st3_addr, "FXSAVE64 ST3 operation");
        auto st4_expr        = this->symbolicEngine->createSymbolicExpression(inst, st4_ast, st4_addr, "FXSAVE64 ST4 operation");
        auto st5_expr        = this->symbolicEngine->createSymbolicExpression(inst, st5_ast, st5_addr, "FXSAVE64 ST5 operation");
        auto st6_expr        = this->symbolicEngine->createSymbolicExpression(inst, st6_ast, st6_addr, "FXSAVE64 ST6 operation");
        auto st7_expr        = this->symbolicEngine->createSymbolicExpression(inst, st7_ast, st7_addr, "FXSAVE64 ST7 operation");
        auto xmm0_expr       = this->symbolicEngine->createSymbolicExpression(inst, xmm0_ast, xmm0_addr, "FXSAVE64 XMM0 operation");
        auto xmm1_expr       = this->symbolicEngine->createSymbolicExpression(inst, xmm1_ast, xmm1_addr, "FXSAVE64 XMM1 operation");
        auto xmm2_expr       = this->symbolicEngine->createSymbolicExpression(inst, xmm2_ast, xmm2_addr, "FXSAVE64 XMM2 operation");
        auto xmm3_expr       = this->symbolicEngine->createSymbolicExpression(inst, xmm3_ast, xmm3_addr, "FXSAVE64 XMM3 operation");
        auto xmm4_expr       = this->symbolicEngine->createSymbolicExpression(inst, xmm4_ast, xmm4_addr, "FXSAVE64 XMM4 operation");
        auto xmm5_expr       = this->symbolicEngine->createSymbolicExpression(inst, xmm5_ast, xmm5_addr, "FXSAVE64 XMM5 operation");
        auto xmm6_expr       = this->symbolicEngine->createSymbolicExpression(inst, xmm6_ast, xmm6_addr, "FXSAVE64 XMM6 operation");
        auto xmm7_expr       = this->symbolicEngine->createSymbolicExpression(inst, xmm7_ast, xmm7_addr, "FXSAVE64 XMM7 operation");
        auto xmm8_expr       = this->symbolicEngine->createSymbolicExpression(inst, xmm8_ast, xmm8_addr, "FXSAVE64 XMM8 operation");
        auto xmm9_expr       = this->symbolicEngine->createSymbolicExpression(inst, xmm9_ast, xmm9_addr, "FXSAVE64 XMM9 operation");
        auto xmm10_expr      = this->symbolicEngine->createSymbolicExpression(inst, xmm10_ast, xmm10_addr, "FXSAVE64 XMM10 operation");
        auto xmm11_expr      = this->symbolicEngine->createSymbolicExpression(inst, xmm11_ast, xmm11_addr, "FXSAVE64 XMM11 operation");
        auto xmm12_expr      = this->symbolicEngine->createSymbolicExpression(inst, xmm12_ast, xmm12_addr, "FXSAVE64 XMM12 operation");
        auto xmm13_expr      = this->symbolicEngine->createSymbolicExpression(inst, xmm13_ast, xmm13_addr, "FXSAVE64 XMM13 operation");
        auto xmm14_expr      = this->symbolicEngine->createSymbolicExpression(inst, xmm14_ast, xmm14_addr, "FXSAVE64 XMM14 operation");
        auto xmm15_expr      = this->symbolicEngine->createSymbolicExpression(inst, xmm15_ast, xmm15_addr, "FXSAVE64 XMM15 operation");

        /* Spread the taint */
        fcw_expr->isTainted        = this->taintEngine->taintAssignment(fcw_addr, fcw);
        fsw_expr->isTainted        = this->taintEngine->taintAssignment(fsw_addr, fsw);
        ftw_expr->isTainted        = this->taintEngine->taintAssignment(ftw_addr, ftw);
        fop_expr->isTainted        = this->taintEngine->taintAssignment(fop_addr, fop);
        fip_expr->isTainted        = this->taintEngine->taintAssignment(fip_addr, fip);
        fcs_expr->isTainted        = this->taintEngine->taintAssignment(fcs_addr, fcs);
        fdp_expr->isTainted        = this->taintEngine->taintAssignment(fdp_addr, fdp);
        fds_expr->isTainted        = this->taintEngine->taintAssignment(fds_addr, fds);
        mxcsr_expr->isTainted      = this->taintEngine->taintAssignment(mxcsr_addr, mxcsr);
        mxcsr_mask_expr->isTainted = this->taintEngine->taintAssignment(mxcsr_mask_addr, mxcsr_mask);
        st0_expr->isTainted        = this->taintEngine->taintAssignment(st0_addr, st0);
        st1_expr->isTainted        = this->taintEngine->taintAssignment(st1_addr, st1);
        st2_expr->isTainted        = this->taintEngine->taintAssignment(st2_addr, st2);
        st3_expr->isTainted        = this->taintEngine->taintAssignment(st3_addr, st3);
        st4_expr->isTainted        = this->taintEngine->taintAssignment(st4_addr, st4);
        st5_expr->isTainted        = this->taintEngine->taintAssignment(st5_addr, st5);
        st6_expr->isTainted        = this->taintEngine->taintAssignment(st6_addr, st6);
        st7_expr->isTainted        = this->taintEngine->taintAssignment(st7_addr, st7);
        xmm0_expr->isTainted       = this->taintEngine->taintAssignment(xmm0_addr, xmm0);
        xmm1_expr->isTainted       = this->taintEngine->taintAssignment(xmm1_addr, xmm1);
        xmm2_expr->isTainted       = this->taintEngine->taintAssignment(xmm2_addr, xmm2);
        xmm3_expr->isTainted       = this->taintEngine->taintAssignment(xmm3_addr, xmm3);
        xmm4_expr->isTainted       = this->taintEngine->taintAssignment(xmm4_addr, xmm4);
        xmm5_expr->isTainted       = this->taintEngine->taintAssignment(xmm5_addr, xmm5);
        xmm6_expr->isTainted       = this->taintEngine->taintAssignment(xmm6_addr, xmm6);
        xmm7_expr->isTainted       = this->taintEngine->taintAssignment(xmm7_addr, xmm7);
        xmm8_expr->isTainted       = this->taintEngine->taintAssignment(xmm8_addr, xmm8);
        xmm9_expr->isTainted       = this->taintEngine->taintAssignment(xmm9_addr, xmm9);
        xmm10_expr->isTainted      = this->taintEngine->taintAssignment(xmm10_addr, xmm10);
        xmm11_expr->isTainted      = this->taintEngine->taintAssignment(xmm11_addr, xmm11);
        xmm12_expr->isTainted      = this->taintEngine->taintAssignment(xmm12_addr, xmm12);
        xmm13_expr->isTainted      = this->taintEngine->taintAssignment(xmm13_addr, xmm13);
        xmm14_expr->isTainted      = this->taintEngine->taintAssignment(xmm14_addr, xmm14);
        xmm15_expr->isTainted      = this->taintEngine->taintAssignment(xmm15_addr, xmm15);

        /* Update the symbolic control flow */
        this->controlFlow_s(inst);
      }


      void x86Semantics::idiv_s(triton::arch::Instruction& inst) {
        auto& src = inst.operands[0];

        /* Create symbolic operands */
        auto divisor = this->symbolicEngine->getOperandAst(inst, src);

        /* Create symbolic expression */
        switch (src.getSize()) {

          case triton::size::byte: {
            /* AX */
            auto ax = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_AX));
            auto dividend = this->symbolicEngine->getOperandAst(inst, ax);
            /* res = AX / Source */
            auto result = this->astCtxt->bvsdiv(dividend, this->astCtxt->sx(triton::bitsize::byte, divisor));
            /* mod = AX % Source */
            auto mod = this->astCtxt->bvsrem(dividend, this->astCtxt->sx(triton::bitsize::byte, divisor));
            /* AH = mod */
            /* AL = res */
            auto node = this->astCtxt->concat(
                          this->astCtxt->extract((triton::bitsize::byte - 1), 0, mod),   /* AH = mod */
                          this->astCtxt->extract((triton::bitsize::byte - 1), 0, result) /* AL = res */
                        );
            /* Create symbolic expression */
            auto expr = this->symbolicEngine->createSymbolicExpression(inst, node, ax, "IDIV operation");
            /* Apply the taint */
            expr->isTainted = this->taintEngine->taintUnion(ax, src);
            break;
          }

          case triton::size::word: {
            /* DX:AX */
            auto dx = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_DX));
            auto ax = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_AX));
            auto dividend = this->astCtxt->concat(this->symbolicEngine->getOperandAst(inst, dx), this->symbolicEngine->getOperandAst(inst, ax));
            /* res = DX:AX / Source */
            auto temp = this->astCtxt->bvsdiv(dividend, this->astCtxt->sx(triton::bitsize::word, divisor));
            auto result = this->astCtxt->extract((triton::bitsize::word - 1), 0, temp);
            /* mod = DX:AX % Source */
            auto mod = this->astCtxt->extract((triton::bitsize::word - 1), 0, this->astCtxt->bvsrem(dividend, this->astCtxt->sx(triton::bitsize::word, divisor)));
            /* Create the symbolic expression for AX */
            auto expr1 = this->symbolicEngine->createSymbolicExpression(inst, result, ax, "IDIV operation");
            /* Apply the taint for AX */
            expr1->isTainted = this->taintEngine->taintUnion(ax, src);
            /* Create the symbolic expression for DX */
            auto expr2 = this->symbolicEngine->createSymbolicExpression(inst, mod, dx, "IDIV operation");
            /* Apply the taint for DX */
            expr2->isTainted = this->taintEngine->taintUnion(dx, src);
            break;
          }

          case triton::size::dword: {
            /* EDX:EAX */
            auto edx = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_EDX));
            auto eax = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_EAX));
            auto dividend = this->astCtxt->concat(this->symbolicEngine->getOperandAst(inst, edx), this->symbolicEngine->getOperandAst(inst, eax));
            /* res = EDX:EAX / Source */
            auto temp = this->astCtxt->bvsdiv(dividend, this->astCtxt->sx(triton::bitsize::dword, divisor));
            auto result = this->astCtxt->extract((triton::bitsize::dword - 1), 0, temp);
            /* mod = EDX:EAX % Source */
            auto mod = this->astCtxt->extract((triton::bitsize::dword - 1), 0, this->astCtxt->bvsrem(dividend, this->astCtxt->sx(triton::bitsize::dword, divisor)));
            /* Create the symbolic expression for EAX */
            auto expr1 = this->symbolicEngine->createSymbolicExpression(inst, result, eax, "IDIV operation");
            /* Apply the taint for EAX */
            expr1->isTainted = this->taintEngine->taintUnion(eax, src);
            /* Create the symbolic expression for EDX */
            auto expr2 = this->symbolicEngine->createSymbolicExpression(inst, mod, edx, "IDIV operation");
            /* Apply the taint for EDX */
            expr2->isTainted = this->taintEngine->taintUnion(edx, src);
            break;
          }

          case triton::size::qword: {
            /* RDX:RAX */
            auto rdx = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_RDX));
            auto rax = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_RAX));
            auto dividend = this->astCtxt->concat(this->symbolicEngine->getOperandAst(inst, rdx), this->symbolicEngine->getOperandAst(inst, rax));
            /* res = RDX:RAX / Source */
            auto temp = this->astCtxt->bvsdiv(dividend, this->astCtxt->sx(triton::bitsize::qword, divisor));
            auto result = this->astCtxt->extract((triton::bitsize::qword - 1), 0, temp);
            /* mod = RDX:RAX % Source */
            auto mod = this->astCtxt->extract((triton::bitsize::qword - 1), 0, this->astCtxt->bvsrem(dividend, this->astCtxt->sx(triton::bitsize::qword, divisor)));
            /* Create the symbolic expression for RAX */
            auto expr1 = this->symbolicEngine->createSymbolicExpression(inst, result, rax, "IDIV operation");
            /* Apply the taint for EAX */
            expr1->isTainted = this->taintEngine->taintUnion(rax, src);
            /* Create the symbolic expression for RDX */
            auto expr2 = this->symbolicEngine->createSymbolicExpression(inst, mod, rdx, "IDIV operation");
            /* Apply the taint for EDX */
            expr2->isTainted = this->taintEngine->taintUnion(rdx, src);
            break;
          }

        }

        /* Tag undefined flags */
        this->undefined_s(inst, this->architecture->getRegister(ID_REG_X86_AF));
        this->undefined_s(inst, this->architecture->getRegister(ID_REG_X86_CF));
        this->undefined_s(inst, this->architecture->getRegister(ID_REG_X86_OF));
        this->undefined_s(inst, this->architecture->getRegister(ID_REG_X86_PF));
        this->undefined_s(inst, this->architecture->getRegister(ID_REG_X86_SF));
        this->undefined_s(inst, this->architecture->getRegister(ID_REG_X86_ZF));

        /* Return an exception if the divisor is zero */
        if (divisor->evaluate() == 0) {
          this->exception = triton::arch::FAULT_DE;
          return;
        }

        /* Update the symbolic control flow */
        this->controlFlow_s(inst);
      }


      void x86Semantics::imul_s(triton::arch::Instruction& inst) {
        switch (inst.operands.size()) {

          /* one operand */
          case 1: {
            auto& src = inst.operands[0];

            /* size of the Operand */
            switch (src.getSize()) {

              /* dst = AX */
              case triton::size::byte: {
                auto ax   = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_AX));
                auto al   = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_AL));
                auto op1  = this->symbolicEngine->getOperandAst(inst, al);
                auto op2  = this->symbolicEngine->getOperandAst(inst, src);
                auto node = this->astCtxt->bvmul(this->astCtxt->sx(triton::bitsize::byte, op1), this->astCtxt->sx(triton::bitsize::byte, op2));
                auto expr = this->symbolicEngine->createSymbolicExpression(inst, node, ax, "IMUL operation");
                expr->isTainted = this->taintEngine->taintUnion(ax, src);
                this->cfImul_s(inst, expr, al, this->astCtxt->bvmul(op1, op2), node);
                this->ofImul_s(inst, expr, al, this->astCtxt->bvmul(op1, op2), node);
                break;
              }

              /* dst = DX:AX */
              case triton::size::word: {
                auto ax    = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_AX));
                auto dx    = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_DX));
                auto op1   = this->symbolicEngine->getOperandAst(inst, ax);
                auto op2   = this->symbolicEngine->getOperandAst(inst, src);
                auto node1 = this->astCtxt->bvmul(op1, op2);
                auto node2 = this->astCtxt->bvmul(this->astCtxt->sx(triton::bitsize::word, op1), this->astCtxt->sx(triton::bitsize::word, op2));
                auto expr1 = this->symbolicEngine->createSymbolicExpression(inst, node1, ax, "IMUL operation");
                auto expr2 = this->symbolicEngine->createSymbolicExpression(inst, this->astCtxt->extract(triton::bitsize::dword-1, triton::bitsize::word, node2), dx, "IMUL operation");
                expr1->isTainted = this->taintEngine->taintUnion(ax, src);
                expr2->isTainted = this->taintEngine->taintUnion(dx, ax);
                this->cfImul_s(inst, expr1, ax, node1, node2);
                this->ofImul_s(inst, expr1, ax, node1, node2);
                break;
              }

              /* dst = EDX:EAX */
              case triton::size::dword: {
                auto eax   = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_EAX));
                auto edx   = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_EDX));
                auto op1   = this->symbolicEngine->getOperandAst(inst, eax);
                auto op2   = this->symbolicEngine->getOperandAst(inst, src);
                auto node1 = this->astCtxt->bvmul(op1, op2);
                auto node2 = this->astCtxt->bvmul(this->astCtxt->sx(triton::bitsize::dword, op1), this->astCtxt->sx(triton::bitsize::dword, op2));
                auto expr1 = this->symbolicEngine->createSymbolicExpression(inst, node1, eax, "IMUL operation");
                auto expr2 = this->symbolicEngine->createSymbolicExpression(inst, this->astCtxt->extract(triton::bitsize::qword-1, triton::bitsize::dword, node2), edx, "IMUL operation");
                expr1->isTainted = this->taintEngine->taintUnion(eax, src);
                expr2->isTainted = this->taintEngine->taintUnion(edx, eax);
                this->cfImul_s(inst, expr1, eax, node1, node2);
                this->ofImul_s(inst, expr1, eax, node1, node2);
                break;
              }

              /* dst = RDX:RAX */
              case triton::size::qword: {
                auto rax   = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_RAX));
                auto rdx   = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_RDX));
                auto op1   = this->symbolicEngine->getOperandAst(inst, rax);
                auto op2   = this->symbolicEngine->getOperandAst(inst, src);
                auto node1 = this->astCtxt->bvmul(op1, op2);
                auto node2 = this->astCtxt->bvmul(this->astCtxt->sx(triton::bitsize::qword, op1), this->astCtxt->sx(triton::bitsize::qword, op2));
                auto expr1 = this->symbolicEngine->createSymbolicExpression(inst, node1, rax, "IMUL operation");
                auto expr2 = this->symbolicEngine->createSymbolicExpression(inst, this->astCtxt->extract(triton::bitsize::dqword-1, triton::bitsize::qword, node2), rdx, "IMUL operation");
                expr1->isTainted = this->taintEngine->taintUnion(rax, src);
                expr2->isTainted = this->taintEngine->taintUnion(rdx, rax);
                this->cfImul_s(inst, expr1, rax, node1, node2);
                this->ofImul_s(inst, expr1, rax, node1, node2);
                break;
              }

            }
            break;
          }

          /* two operands */
          case 2: {
            auto& dst   = inst.operands[0];
            auto& src   = inst.operands[1];
            auto  op1   = this->symbolicEngine->getOperandAst(inst, dst);
            auto  op2   = this->symbolicEngine->getOperandAst(inst, src);
            auto  node1 = this->astCtxt->bvmul(op1, op2);
            auto  node2 = this->astCtxt->bvmul(this->astCtxt->sx(dst.getBitSize(), op1), this->astCtxt->sx(src.getBitSize(), op2));
            auto  expr  = this->symbolicEngine->createSymbolicExpression(inst, node1, dst, "IMUL operation");
            expr->isTainted = this->taintEngine->taintUnion(dst, src);
            this->cfImul_s(inst, expr, dst, node1, node2);
            this->ofImul_s(inst, expr, dst, node1, node2);
            break;
          }

          /* three operands */
          case 3: {
            auto& dst   = inst.operands[0];
            auto& src1  = inst.operands[1];
            auto& src2  = inst.operands[2];
            auto  op2   = this->symbolicEngine->getOperandAst(inst, src1);
            auto  op3   = this->astCtxt->sx(src1.getBitSize() - src2.getBitSize(), this->symbolicEngine->getOperandAst(inst, src2));
            auto  node1 = this->astCtxt->bvmul(op2, op3);
            auto  node2 = this->astCtxt->bvmul(this->astCtxt->sx(src1.getBitSize(), op2), this->astCtxt->sx(src2.getBitSize(), op3));
            auto  expr  = this->symbolicEngine->createSymbolicExpression(inst, node1, dst, "IMUL operation");
            expr->isTainted = this->taintEngine->setTaint(dst, this->taintEngine->isTainted(src1) | this->taintEngine->isTainted(src2));
            this->cfImul_s(inst, expr, dst, node1, node2);
            this->ofImul_s(inst, expr, dst, node1, node2);
            break;
          }

        }

        /* Tag undefined flags */
        this->undefined_s(inst, this->architecture->getRegister(ID_REG_X86_AF));
        this->undefined_s(inst, this->architecture->getRegister(ID_REG_X86_PF));
        this->undefined_s(inst, this->architecture->getRegister(ID_REG_X86_SF));
        this->undefined_s(inst, this->architecture->getRegister(ID_REG_X86_ZF));

        /* Update the symbolic control flow */
        this->controlFlow_s(inst);
      }


      void x86Semantics::inc_s(triton::arch::Instruction& inst) {
        auto& dst = inst.operands[0];

        /* Create symbolic operands */
        auto op1 = this->symbolicEngine->getOperandAst(inst, dst);
        auto op2 = this->astCtxt->bv(1, dst.getBitSize());

        /* Create the semantics */
        auto node = this->astCtxt->bvadd(op1, op2);

        /* Create symbolic expression */
        auto expr = this->symbolicEngine->createSymbolicExpression(inst, node, dst, "INC operation");

        /* Spread taint */
        expr->isTainted = this->taintEngine->taintUnion(dst, dst);

        /* Update symbolic flags */
        this->af_s(inst, expr, dst, op1, op2);
        this->ofAdd_s(inst, expr, dst, op1, op2);
        this->pf_s(inst, expr, dst);
        this->sf_s(inst, expr, dst);
        this->zf_s(inst, expr, dst);

        /* Update the symbolic control flow */
        this->controlFlow_s(inst);
      }


      void x86Semantics::invd_s(triton::arch::Instruction& inst) {
        /* Update the symbolic control flow */
        this->controlFlow_s(inst);
      }


      void x86Semantics::invlpg_s(triton::arch::Instruction& inst) {
        /* Update the symbolic control flow */
        this->controlFlow_s(inst);
      }


      void x86Semantics::ja_s(triton::arch::Instruction& inst) {
        auto  pc      = triton::arch::OperandWrapper(this->architecture->getProgramCounter());
        auto  cf      = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_CF));
        auto  zf      = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_ZF));
        auto  srcImm1 = triton::arch::OperandWrapper(Immediate(inst.getNextAddress(), pc.getSize()));
        auto& srcImm2 = inst.operands[0];

        /* Create symbolic operands */
        auto op1 = this->symbolicEngine->getOperandAst(inst, cf);
        auto op2 = this->symbolicEngine->getOperandAst(inst, zf);
        auto op3 = this->symbolicEngine->getOperandAst(inst, srcImm1);
        auto op4 = this->symbolicEngine->getOperandAst(inst, srcImm2);

        /* Create the semantics */
        auto node = this->astCtxt->ite(
                      this->astCtxt->equal(
                        this->astCtxt->bvand(
                          this->astCtxt->bvnot(op1),
                          this->astCtxt->bvnot(op2)
                        ),
                        this->astCtxt->bvtrue()
                      ), op4, op3);

        /* Create symbolic expression */
        auto expr = this->symbolicEngine->createSymbolicExpression(inst, node, pc, "Program Counter");

        /* Set condition flag */
        if (op1->evaluate().is_zero() && op2->evaluate().is_zero())
          inst.setConditionTaken(true);

        /* Spread taint */
        expr->isTainted = this->taintEngine->taintAssignment(pc, cf);
        expr->isTainted = this->taintEngine->taintUnion(pc, zf);

        /* Create the path constraint */
        this->symbolicEngine->pushPathConstraint(inst, expr);
      }


      void x86Semantics::jae_s(triton::arch::Instruction& inst) {
        auto  pc      = triton::arch::OperandWrapper(this->architecture->getProgramCounter());
        auto  cf      = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_CF));
        auto  srcImm1 = triton::arch::OperandWrapper(Immediate(inst.getNextAddress(), pc.getSize()));
        auto& srcImm2 = inst.operands[0];

        /* Create symbolic operands */
        auto op1 = this->symbolicEngine->getOperandAst(inst, cf);
        auto op2 = this->symbolicEngine->getOperandAst(inst, srcImm1);
        auto op3 = this->symbolicEngine->getOperandAst(inst, srcImm2);

        /* Create the semantics */
        auto node = this->astCtxt->ite(this->astCtxt->equal(op1, this->astCtxt->bvfalse()), op3, op2);

        /* Create symbolic expression */
        auto expr = this->symbolicEngine->createSymbolicExpression(inst, node, pc, "Program Counter");

        /* Set condition flag */
        if (op1->evaluate().is_zero())
          inst.setConditionTaken(true);

        /* Spread taint */
        expr->isTainted = this->taintEngine->taintAssignment(pc, cf);

        /* Create the path constraint */
        this->symbolicEngine->pushPathConstraint(inst, expr);
      }


      void x86Semantics::jb_s(triton::arch::Instruction& inst) {
        auto  pc      = triton::arch::OperandWrapper(this->architecture->getProgramCounter());
        auto  cf      = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_CF));
        auto  srcImm1 = triton::arch::OperandWrapper(Immediate(inst.getNextAddress(), pc.getSize()));
        auto& srcImm2 = inst.operands[0];

        /* Create symbolic operands */
        auto op1 = this->symbolicEngine->getOperandAst(inst, cf);
        auto op2 = this->symbolicEngine->getOperandAst(inst, srcImm1);
        auto op3 = this->symbolicEngine->getOperandAst(inst, srcImm2);

        /* Create the semantics */
        auto node = this->astCtxt->ite(this->astCtxt->equal(op1, this->astCtxt->bvtrue()), op3, op2);

        /* Create symbolic expression */
        auto expr = this->symbolicEngine->createSymbolicExpression(inst, node, pc, "Program Counter");

        /* Set condition flag */
        if (!op1->evaluate().is_zero())
          inst.setConditionTaken(true);

        /* Spread taint */
        expr->isTainted = this->taintEngine->taintAssignment(pc, cf);

        /* Create the path constraint */
        this->symbolicEngine->pushPathConstraint(inst, expr);
      }


      void x86Semantics::jbe_s(triton::arch::Instruction& inst) {
        auto  pc      = triton::arch::OperandWrapper(this->architecture->getProgramCounter());
        auto  cf      = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_CF));
        auto  zf      = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_ZF));
        auto  srcImm1 = triton::arch::OperandWrapper(Immediate(inst.getNextAddress(), pc.getSize()));
        auto& srcImm2 = inst.operands[0];

        /* Create symbolic operands */
        auto op1 = this->symbolicEngine->getOperandAst(inst, cf);
        auto op2 = this->symbolicEngine->getOperandAst(inst, zf);
        auto op3 = this->symbolicEngine->getOperandAst(inst, srcImm1);
        auto op4 = this->symbolicEngine->getOperandAst(inst, srcImm2);

        /* Create the semantics */
        auto node = this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->bvor(op1, op2), this->astCtxt->bvtrue()), op4, op3);

        /* Create symbolic expression */
        auto expr = this->symbolicEngine->createSymbolicExpression(inst, node, pc, "Program Counter");

        /* Set condition flag */
        if (!op1->evaluate().is_zero() || !op2->evaluate().is_zero())
          inst.setConditionTaken(true);

        /* Spread taint */
        expr->isTainted = this->taintEngine->taintAssignment(pc, cf);
        expr->isTainted = this->taintEngine->taintUnion(pc, zf);

        /* Create the path constraint */
        this->symbolicEngine->pushPathConstraint(inst, expr);
      }


      void x86Semantics::jcxz_s(triton::arch::Instruction& inst) {
        auto  pc      = triton::arch::OperandWrapper(this->architecture->getProgramCounter());
        auto  cx      = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_CX));
        auto  srcImm1 = triton::arch::OperandWrapper(Immediate(inst.getNextAddress(), pc.getSize()));
        auto& srcImm2 = inst.operands[0];

        /* Create symbolic operands */
        auto op1 = this->symbolicEngine->getOperandAst(inst, cx);
        auto op2 = this->symbolicEngine->getOperandAst(inst, srcImm1);
        auto op3 = this->symbolicEngine->getOperandAst(inst, srcImm2);

        auto node = this->astCtxt->ite(this->astCtxt->equal(op1, this->astCtxt->bv(0, triton::bitsize::word)), op3, op2);

        /* Create symbolic expression */
        auto expr = this->symbolicEngine->createSymbolicExpression(inst, node, pc, "Program Counter");

        /* Set condition flag */
        if (op1->evaluate().is_zero())
          inst.setConditionTaken(true);

        /* Spread taint */
        expr->isTainted = this->taintEngine->taintAssignment(pc, cx);

        /* Create the path constraint */
        this->symbolicEngine->pushPathConstraint(inst, expr);
      }


      void x86Semantics::je_s(triton::arch::Instruction& inst) {
        auto  pc      = triton::arch::OperandWrapper(this->architecture->getProgramCounter());
        auto  zf      = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_ZF));
        auto  srcImm1 = triton::arch::OperandWrapper(Immediate(inst.getNextAddress(), pc.getSize()));
        auto& srcImm2 = inst.operands[0];

        /* Create symbolic operands */
        auto op1 = this->symbolicEngine->getOperandAst(inst, zf);
        auto op2 = this->symbolicEngine->getOperandAst(inst, srcImm1);
        auto op3 = this->symbolicEngine->getOperandAst(inst, srcImm2);

        /* Create the semantics */
        auto node = this->astCtxt->ite(this->astCtxt->equal(op1, this->astCtxt->bvtrue()), op3, op2);

        /* Create symbolic expression */
        auto expr = this->symbolicEngine->createSymbolicExpression(inst, node, pc, "Program Counter");

        /* Set condition flag */
        if (!op1->evaluate().is_zero())
          inst.setConditionTaken(true);

        /* Spread taint */
        expr->isTainted = this->taintEngine->taintAssignment(pc, zf);

        /* Create the path constraint */
        this->symbolicEngine->pushPathConstraint(inst, expr);
      }


      void x86Semantics::jecxz_s(triton::arch::Instruction& inst) {
        auto  pc      = triton::arch::OperandWrapper(this->architecture->getProgramCounter());
        auto  ecx     = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_ECX));
        auto  srcImm1 = triton::arch::OperandWrapper(Immediate(inst.getNextAddress(), pc.getSize()));
        auto& srcImm2 = inst.operands[0];

        /* Create symbolic operands */
        auto op1 = this->symbolicEngine->getOperandAst(inst, ecx);
        auto op2 = this->symbolicEngine->getOperandAst(inst, srcImm1);
        auto op3 = this->symbolicEngine->getOperandAst(inst, srcImm2);

        auto node = this->astCtxt->ite(this->astCtxt->equal(op1, this->astCtxt->bv(0, triton::bitsize::dword)), op3, op2);

        /* Create symbolic expression */
        auto expr = this->symbolicEngine->createSymbolicExpression(inst, node, pc, "Program Counter");

        /* Set condition flag */
        if (op1->evaluate().is_zero())
          inst.setConditionTaken(true);

        /* Spread taint */
        expr->isTainted = this->taintEngine->taintAssignment(pc, ecx);

        /* Create the path constraint */
        this->symbolicEngine->pushPathConstraint(inst, expr);
      }


      void x86Semantics::jg_s(triton::arch::Instruction& inst) {
        auto  pc      = triton::arch::OperandWrapper(this->architecture->getProgramCounter());
        auto  sf      = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_SF));
        auto  of      = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_OF));
        auto  zf      = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_ZF));
        auto  srcImm1 = triton::arch::OperandWrapper(Immediate(inst.getNextAddress(), pc.getSize()));
        auto& srcImm2 = inst.operands[0];

        /* Create symbolic operands */
        auto op1 = this->symbolicEngine->getOperandAst(inst, sf);
        auto op2 = this->symbolicEngine->getOperandAst(inst, of);
        auto op3 = this->symbolicEngine->getOperandAst(inst, zf);
        auto op4 = this->symbolicEngine->getOperandAst(inst, srcImm1);
        auto op5 = this->symbolicEngine->getOperandAst(inst, srcImm2);

        /* Create the semantics */
        auto node = this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->bvor(this->astCtxt->bvxor(op1, op2), op3), this->astCtxt->bvfalse()), op5, op4);

        /* Create symbolic expression */
        auto expr = this->symbolicEngine->createSymbolicExpression(inst, node, pc, "Program Counter");

        /* Set condition flag */
        if ((op1->evaluate().is_zero() == op2->evaluate().is_zero()) && op3->evaluate().is_zero())
          inst.setConditionTaken(true);

        /* Spread taint */
        expr->isTainted = this->taintEngine->taintAssignment(pc, sf);
        expr->isTainted = this->taintEngine->taintUnion(pc, of);
        expr->isTainted = this->taintEngine->taintUnion(pc, zf);

        /* Create the path constraint */
        this->symbolicEngine->pushPathConstraint(inst, expr);
      }


      void x86Semantics::jge_s(triton::arch::Instruction& inst) {
        auto  pc      = triton::arch::OperandWrapper(this->architecture->getProgramCounter());
        auto  sf      = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_SF));
        auto  of      = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_OF));
        auto  srcImm1 = triton::arch::OperandWrapper(Immediate(inst.getNextAddress(), pc.getSize()));
        auto& srcImm2 = inst.operands[0];

        /* Create symbolic operands */
        auto op1 = this->symbolicEngine->getOperandAst(inst, sf);
        auto op2 = this->symbolicEngine->getOperandAst(inst, of);
        auto op3 = this->symbolicEngine->getOperandAst(inst, srcImm1);
        auto op4 = this->symbolicEngine->getOperandAst(inst, srcImm2);

        /* Create the semantics */
        auto node = this->astCtxt->ite(this->astCtxt->equal(op1, op2), op4, op3);

        /* Create symbolic expression */
        auto expr = this->symbolicEngine->createSymbolicExpression(inst, node, pc, "Program Counter");

        /* Set condition flag */
        if (op1->evaluate().is_zero() == op2->evaluate().is_zero())
          inst.setConditionTaken(true);

        /* Spread taint */
        expr->isTainted = this->taintEngine->taintAssignment(pc, sf);
        expr->isTainted = this->taintEngine->taintUnion(pc, of);

        /* Create the path constraint */
        this->symbolicEngine->pushPathConstraint(inst, expr);
      }


      void x86Semantics::jl_s(triton::arch::Instruction& inst) {
        auto  pc      = triton::arch::OperandWrapper(this->architecture->getProgramCounter());
        auto  sf      = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_SF));
        auto  of      = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_OF));
        auto  srcImm1 = triton::arch::OperandWrapper(Immediate(inst.getNextAddress(), pc.getSize()));
        auto& srcImm2 = inst.operands[0];

        /* Create symbolic operands */
        auto op1 = this->symbolicEngine->getOperandAst(inst, sf);
        auto op2 = this->symbolicEngine->getOperandAst(inst, of);
        auto op3 = this->symbolicEngine->getOperandAst(inst, srcImm1);
        auto op4 = this->symbolicEngine->getOperandAst(inst, srcImm2);

        /* Create the semantics */
        auto node = this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->bvxor(op1, op2), this->astCtxt->bvtrue()), op4, op3);

        /* Create symbolic expression */
        auto expr = this->symbolicEngine->createSymbolicExpression(inst, node, pc, "Program Counter");

        /* Set condition flag */
        if (op1->evaluate().is_zero() != op2->evaluate().is_zero())
          inst.setConditionTaken(true);

        /* Spread taint */
        expr->isTainted = this->taintEngine->taintAssignment(pc, sf);
        expr->isTainted = this->taintEngine->taintUnion(pc, of);

        /* Create the path constraint */
        this->symbolicEngine->pushPathConstraint(inst, expr);
      }


      void x86Semantics::jle_s(triton::arch::Instruction& inst) {
        auto  pc      = triton::arch::OperandWrapper(this->architecture->getProgramCounter());
        auto  sf      = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_SF));
        auto  of      = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_OF));
        auto  zf      = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_ZF));
        auto  srcImm1 = triton::arch::OperandWrapper(Immediate(inst.getNextAddress(), pc.getSize()));
        auto& srcImm2 = inst.operands[0];

        /* Create symbolic operands */
        auto op1 = this->symbolicEngine->getOperandAst(inst, sf);
        auto op2 = this->symbolicEngine->getOperandAst(inst, of);
        auto op3 = this->symbolicEngine->getOperandAst(inst, zf);
        auto op4 = this->symbolicEngine->getOperandAst(inst, srcImm1);
        auto op5 = this->symbolicEngine->getOperandAst(inst, srcImm2);

        /* Create the semantics */
        auto node = this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->bvor(this->astCtxt->bvxor(op1, op2), op3), this->astCtxt->bvtrue()), op5, op4);

        /* Create symbolic expression */
        auto expr = this->symbolicEngine->createSymbolicExpression(inst, node, pc, "Program Counter");

        /* Set condition flag */
        if ((op1->evaluate().is_zero() != op2->evaluate().is_zero()) || !op3->evaluate().is_zero())
          inst.setConditionTaken(true);

        /* Spread taint */
        expr->isTainted = this->taintEngine->taintAssignment(pc, sf);
        expr->isTainted = this->taintEngine->taintUnion(pc, of);
        expr->isTainted = this->taintEngine->taintUnion(pc, zf);

        /* Create the path constraint */
        this->symbolicEngine->pushPathConstraint(inst, expr);
      }


      void x86Semantics::jmp_s(triton::arch::Instruction& inst) {
        auto  pc  = triton::arch::OperandWrapper(this->architecture->getProgramCounter());
        auto& src = inst.operands[0];

        /* Create symbolic operands */
        auto op1 = this->symbolicEngine->getOperandAst(inst, src);

        /* Create the semantics */
        auto node = op1;

        /* Create symbolic expression */
        auto expr = this->symbolicEngine->createSymbolicExpression(inst, node, pc, "Program Counter");

        /* Set condition flag */
        inst.setConditionTaken(true);

        /* Spread taint */
        expr->isTainted = this->taintEngine->taintAssignment(pc, src);

        /* Create the path constraint */
        this->symbolicEngine->pushPathConstraint(inst, expr);
      }


      void x86Semantics::jne_s(triton::arch::Instruction& inst) {
        auto  pc      = triton::arch::OperandWrapper(this->architecture->getProgramCounter());
        auto  zf      = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_ZF));
        auto  srcImm1 = triton::arch::OperandWrapper(Immediate(inst.getNextAddress(), pc.getSize()));
        auto& srcImm2 = inst.operands[0];

        /* Create symbolic operands */
        auto op1 = this->symbolicEngine->getOperandAst(inst, zf);
        auto op2 = this->symbolicEngine->getOperandAst(inst, srcImm1);
        auto op3 = this->symbolicEngine->getOperandAst(inst, srcImm2);

        /* Create the semantics */
        auto node = this->astCtxt->ite(this->astCtxt->equal(op1, this->astCtxt->bvfalse()), op3, op2);

        /* Create symbolic expression */
        auto expr = this->symbolicEngine->createSymbolicExpression(inst, node, pc, "Program Counter");

        /* Set condition flag */
        if (op1->evaluate().is_zero())
          inst.setConditionTaken(true);

        /* Spread taint */
        expr->isTainted = this->taintEngine->taintAssignment(pc, zf);

        /* Create the path constraint */
        this->symbolicEngine->pushPathConstraint(inst, expr);
      }


      void x86Semantics::jno_s(triton::arch::Instruction& inst) {
        auto  pc      = triton::arch::OperandWrapper(this->architecture->getProgramCounter());
        auto  of      = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_OF));
        auto  srcImm1 = triton::arch::OperandWrapper(Immediate(inst.getNextAddress(), pc.getSize()));
        auto& srcImm2 = inst.operands[0];

        /* Create symbolic operands */
        auto op1 = this->symbolicEngine->getOperandAst(inst, of);
        auto op2 = this->symbolicEngine->getOperandAst(inst, srcImm1);
        auto op3 = this->symbolicEngine->getOperandAst(inst, srcImm2);

        /* Create the semantics */
        auto node = this->astCtxt->ite(this->astCtxt->equal(op1, this->astCtxt->bvfalse()), op3, op2);

        /* Create symbolic expression */
        auto expr = this->symbolicEngine->createSymbolicExpression(inst, node, pc, "Program Counter");

        /* Set condition flag */
        if (op1->evaluate().is_zero())
          inst.setConditionTaken(true);

        /* Spread taint */
        expr->isTainted = this->taintEngine->taintAssignment(pc, of);

        /* Create the path constraint */
        this->symbolicEngine->pushPathConstraint(inst, expr);
      }


      void x86Semantics::jnp_s(triton::arch::Instruction& inst) {
        auto  pc      = triton::arch::OperandWrapper(this->architecture->getProgramCounter());
        auto  pf      = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_PF));
        auto  srcImm1 = triton::arch::OperandWrapper(Immediate(inst.getNextAddress(), pc.getSize()));
        auto& srcImm2 = inst.operands[0];

        /* Create symbolic operands */
        auto op1 = this->symbolicEngine->getOperandAst(inst, pf);
        auto op2 = this->symbolicEngine->getOperandAst(inst, srcImm1);
        auto op3 = this->symbolicEngine->getOperandAst(inst, srcImm2);

        /* Create the semantics */
        auto node = this->astCtxt->ite(this->astCtxt->equal(op1, this->astCtxt->bvfalse()), op3, op2);

        /* Create symbolic expression */
        auto expr = this->symbolicEngine->createSymbolicExpression(inst, node, pc, "Program Counter");

        /* Set condition flag */
        if (op1->evaluate().is_zero())
          inst.setConditionTaken(true);

        /* Spread taint */
        expr->isTainted = this->taintEngine->taintAssignment(pc, pf);

        /* Create the path constraint */
        this->symbolicEngine->pushPathConstraint(inst, expr);
      }


      void x86Semantics::jns_s(triton::arch::Instruction& inst) {
        auto  pc      = triton::arch::OperandWrapper(this->architecture->getProgramCounter());
        auto  sf      = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_SF));
        auto  srcImm1 = triton::arch::OperandWrapper(Immediate(inst.getNextAddress(), pc.getSize()));
        auto& srcImm2 = inst.operands[0];

        /* Create symbolic operands */
        auto op1 = this->symbolicEngine->getOperandAst(inst, sf);
        auto op2 = this->symbolicEngine->getOperandAst(inst, srcImm1);
        auto op3 = this->symbolicEngine->getOperandAst(inst, srcImm2);

        /* Create the semantics */
        auto node = this->astCtxt->ite(this->astCtxt->equal(op1, this->astCtxt->bvfalse()), op3, op2);

        /* Create symbolic expression */
        auto expr = this->symbolicEngine->createSymbolicExpression(inst, node, pc, "Program Counter");

        /* Set condition flag */
        if (op1->evaluate().is_zero())
          inst.setConditionTaken(true);

        /* Spread taint */
        expr->isTainted = this->taintEngine->taintAssignment(pc, sf);

        /* Create the path constraint */
        this->symbolicEngine->pushPathConstraint(inst, expr);
      }


      void x86Semantics::jo_s(triton::arch::Instruction& inst) {
        auto  pc      = triton::arch::OperandWrapper(this->architecture->getProgramCounter());
        auto  of      = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_OF));
        auto  srcImm1 = triton::arch::OperandWrapper(Immediate(inst.getNextAddress(), pc.getSize()));
        auto& srcImm2 = inst.operands[0];

        /* Create symbolic operands */
        auto op1 = this->symbolicEngine->getOperandAst(inst, of);
        auto op2 = this->symbolicEngine->getOperandAst(inst, srcImm1);
        auto op3 = this->symbolicEngine->getOperandAst(inst, srcImm2);

        /* Create the semantics */
        auto node = this->astCtxt->ite(this->astCtxt->equal(op1, this->astCtxt->bvtrue()), op3, op2);

        /* Create symbolic expression */
        auto expr = this->symbolicEngine->createSymbolicExpression(inst, node, pc, "Program Counter");

        /* Set condition flag */
        if (!op1->evaluate().is_zero())
          inst.setConditionTaken(true);

        /* Spread taint */
        expr->isTainted = this->taintEngine->taintAssignment(pc, of);

        /* Create the path constraint */
        this->symbolicEngine->pushPathConstraint(inst, expr);
      }


      void x86Semantics::jp_s(triton::arch::Instruction& inst) {
        auto  pc      = triton::arch::OperandWrapper(this->architecture->getProgramCounter());
        auto  pf      = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_PF));
        auto  srcImm1 = triton::arch::OperandWrapper(Immediate(inst.getNextAddress(), pc.getSize()));
        auto& srcImm2 = inst.operands[0];

        /* Create symbolic operands */
        auto op1 = this->symbolicEngine->getOperandAst(inst, pf);
        auto op2 = this->symbolicEngine->getOperandAst(inst, srcImm1);
        auto op3 = this->symbolicEngine->getOperandAst(inst, srcImm2);

        /* Create the semantics */
        auto node = this->astCtxt->ite(this->astCtxt->equal(op1, this->astCtxt->bvtrue()), op3, op2);

        /* Create symbolic expression */
        auto expr = this->symbolicEngine->createSymbolicExpression(inst, node, pc, "Program Counter");

        /* Set condition flag */
        if (!op1->evaluate().is_zero())
          inst.setConditionTaken(true);

        /* Spread taint */
        expr->isTainted = this->taintEngine->taintAssignment(pc, pf);

        /* Create the path constraint */
        this->symbolicEngine->pushPathConstraint(inst, expr);
      }


      void x86Semantics::jrcxz_s(triton::arch::Instruction& inst) {
        auto  pc      = triton::arch::OperandWrapper(this->architecture->getProgramCounter());
        auto  rcx     = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_RCX));
        auto  srcImm1 = triton::arch::OperandWrapper(Immediate(inst.getNextAddress(), pc.getSize()));
        auto& srcImm2 = inst.operands[0];

        /* Create symbolic operands */
        auto op1 = this->symbolicEngine->getOperandAst(inst, rcx);
        auto op2 = this->symbolicEngine->getOperandAst(inst, srcImm1);
        auto op3 = this->symbolicEngine->getOperandAst(inst, srcImm2);

        auto node = this->astCtxt->ite(this->astCtxt->equal(op1, this->astCtxt->bv(0, triton::bitsize::qword)), op3, op2);

        /* Create symbolic expression */
        auto expr = this->symbolicEngine->createSymbolicExpression(inst, node, pc, "Program Counter");

        /* Set condition flag */
        if (op1->evaluate().is_zero())
          inst.setConditionTaken(true);

        /* Spread taint */
        expr->isTainted = this->taintEngine->taintAssignment(pc, rcx);

        /* Create the path constraint */
        this->symbolicEngine->pushPathConstraint(inst, expr);
      }


      void x86Semantics::js_s(triton::arch::Instruction& inst) {
        auto  pc      = triton::arch::OperandWrapper(this->architecture->getProgramCounter());
        auto  sf      = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_SF));
        auto  srcImm1 = triton::arch::OperandWrapper(Immediate(inst.getNextAddress(), pc.getSize()));
        auto& srcImm2 = inst.operands[0];

        /* Create symbolic operands */
        auto op1 = this->symbolicEngine->getOperandAst(inst, sf);
        auto op2 = this->symbolicEngine->getOperandAst(inst, srcImm1);
        auto op3 = this->symbolicEngine->getOperandAst(inst, srcImm2);

        /* Create the semantics */
        auto node = this->astCtxt->ite(this->astCtxt->equal(op1, this->astCtxt->bvtrue()), op3, op2);

        /* Create symbolic expression */
        auto expr = this->symbolicEngine->createSymbolicExpression(inst, node, pc, "Program Counter");

        /* Set condition flag */
        if (!op1->evaluate().is_zero())
          inst.setConditionTaken(true);

        /* Spread taint */
        expr->isTainted = this->taintEngine->taintAssignment(pc, sf);

        /* Create the path constraint */
        this->symbolicEngine->pushPathConstraint(inst, expr);
      }


      void x86Semantics::lahf_s(triton::arch::Instruction& inst) {
        auto dst  = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_AH));
        auto src1 = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_SF));
        auto src2 = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_ZF));
        auto src3 = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_AF));
        auto src4 = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_PF));
        auto src5 = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_CF));

        /* Create symbolic operands */
        auto op1 = this->symbolicEngine->getOperandAst(inst, src1);
        auto op2 = this->symbolicEngine->getOperandAst(inst, src2);
        auto op3 = this->symbolicEngine->getOperandAst(inst, src3);
        auto op4 = this->symbolicEngine->getOperandAst(inst, src4);
        auto op5 = this->symbolicEngine->getOperandAst(inst, src5);

        /* Create the semantics */
        std::vector<triton::ast::SharedAbstractNode> flags;
        flags.reserve(8);

        flags.push_back(op1);
        flags.push_back(op2);
        flags.push_back(this->astCtxt->bvfalse());
        flags.push_back(op3);
        flags.push_back(this->astCtxt->bvfalse());
        flags.push_back(op4);
        flags.push_back(this->astCtxt->bvtrue());
        flags.push_back(op5);

        auto node = this->astCtxt->concat(flags);

        /* Create symbolic expression */
        auto expr = this->symbolicEngine->createSymbolicExpression(inst, node, dst, "LAHF operation");

        /* Spread taint */
        this->taintEngine->taintUnion(dst, src1);
        this->taintEngine->taintUnion(dst, src2);
        this->taintEngine->taintUnion(dst, src3);
        this->taintEngine->taintUnion(dst, src4);
        expr->isTainted = this->taintEngine->taintUnion(dst, src5);

        /* Update the symbolic control flow */
        this->controlFlow_s(inst);
      }


      void x86Semantics::lddqu_s(triton::arch::Instruction& inst) {
        auto& dst = inst.operands[0];
        auto& src = inst.operands[1];

        /* Create the semantics */
        auto node = this->symbolicEngine->getOperandAst(inst, src);

        /* Create symbolic expression */
        auto expr = this->symbolicEngine->createSymbolicExpression(inst, node, dst, "LDDQU operation");

        /* Spread taint */
        expr->isTainted = this->taintEngine->taintAssignment(dst, src);

        /* Update the symbolic control flow */
        this->controlFlow_s(inst);
      }


      void x86Semantics::ldmxcsr_s(triton::arch::Instruction& inst) {
        auto  dst = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_MXCSR));
        auto& src = inst.operands[0];

        /* Create the semantics */
        auto node = this->symbolicEngine->getOperandAst(inst, src);

        /* Create symbolic expression */
        auto expr = this->symbolicEngine->createSymbolicExpression(inst, node, dst, "LDMXCSR operation");

        /* Spread taint */
        expr->isTainted = this->taintEngine->taintAssignment(dst, src);

        /* Update the symbolic control flow */
        this->controlFlow_s(inst);
      }


      void x86Semantics::lea_s(triton::arch::Instruction& inst) {
        auto& dst                = inst.operands[0].getRegister();
        auto& srcDisp            = inst.operands[1].getMemory().getDisplacement();
        auto& srcBase            = inst.operands[1].getMemory().getBaseRegister();
        auto& srcIndex           = inst.operands[1].getMemory().getIndexRegister();
        auto& srcScale           = inst.operands[1].getMemory().getScale();
        triton::uint32 leaSize   = 0;

        /* Setup LEA size */
        if (this->architecture->isRegisterValid(srcBase))
          leaSize = srcBase.getBitSize();
        else if (this->architecture->isRegisterValid(srcIndex))
          leaSize = srcIndex.getBitSize();
        else
          leaSize = srcDisp.getBitSize();

        /* Create symbolic operands */

        /* Displacement */
        auto op2 = this->symbolicEngine->getImmediateAst(inst, srcDisp);
        if (leaSize > srcDisp.getBitSize())
          op2 = this->astCtxt->zx(leaSize - srcDisp.getBitSize(), op2);

        /* Base */
        triton::ast::SharedAbstractNode op3 = nullptr;
        if (this->architecture->isRegisterValid(srcBase))
          op3 = this->symbolicEngine->getRegisterAst(inst, srcBase);
        else
          op3 = this->astCtxt->bv(0, leaSize);

        /* Base with PC */
        if (this->architecture->isRegisterValid(srcBase) && (this->architecture->getParentRegister(srcBase) == this->architecture->getProgramCounter()))
          op3 = this->astCtxt->bvadd(op3, this->astCtxt->bv(inst.getSize(), leaSize));

        /* Index */
        triton::ast::SharedAbstractNode op4 = nullptr;
        if (this->architecture->isRegisterValid(srcIndex))
          op4 = this->symbolicEngine->getRegisterAst(inst, srcIndex);
        else
          op4 = this->astCtxt->bv(0, leaSize);

        /* Scale */
        auto op5 = this->symbolicEngine->getImmediateAst(inst, srcScale);
        if (leaSize > srcScale.getBitSize())
          op5 = this->astCtxt->zx(leaSize - srcScale.getBitSize(), op5);

        /* Create the semantics */
        /* Effective address = Displacement + BaseReg + IndexReg * Scale */
        auto node = this->astCtxt->bvadd(op2, this->astCtxt->bvadd(op3, this->astCtxt->bvmul(op4, op5)));

        if (dst.getBitSize() > leaSize)
          node = this->astCtxt->zx(dst.getBitSize() - leaSize, node);

        if (dst.getBitSize() < leaSize)
          node = this->astCtxt->extract(dst.getHigh(), dst.getLow(), node);

        /* Create symbolic expression */
        auto expr = this->symbolicEngine->createSymbolicRegisterExpression(inst, node, dst, "LEA operation");

        /* Spread taint */
        expr->isTainted = this->taintEngine->setTaint(dst, this->taintEngine->isTainted(srcBase) | this->taintEngine->isTainted(srcIndex));

        /* Update the symbolic control flow */
        this->controlFlow_s(inst);
      }


      void x86Semantics::leave_s(triton::arch::Instruction& inst) {
        auto stack     = this->architecture->getStackPointer();
        auto base      = this->architecture->getParentRegister(ID_REG_X86_BP);
        auto baseValue = static_cast<triton::uint64>(this->architecture->getConcreteRegisterValue(base));
        auto bp1       = triton::arch::OperandWrapper(triton::arch::MemoryAccess(baseValue, base.getSize()));
        auto bp2       = triton::arch::OperandWrapper(this->architecture->getParentRegister(ID_REG_X86_BP));
        auto sp        = triton::arch::OperandWrapper(stack);

        /* Create symbolic operands */
        auto op1 = this->symbolicEngine->getOperandAst(inst, bp2);

        /* RSP = RBP */
        auto node1 = op1;

        /* Create the symbolic expression */
        auto expr1 = this->symbolicEngine->createSymbolicExpression(inst, node1, sp, "Stack Pointer");

        /* Spread taint */
        expr1->isTainted = this->taintEngine->taintAssignment(sp, bp2);

        /* Create symbolic operands */
        auto op2 = this->symbolicEngine->getOperandAst(inst, bp1);

        /* RBP = pop() */
        auto node2 = op2;

        /* Create the symbolic expression */
        auto expr2 = this->symbolicEngine->createSymbolicExpression(inst, node2, bp2, "Stack Top Pointer");

        /* Spread taint */
        expr2->isTainted = this->taintEngine->taintAssignment(bp2, bp1);

        /* Create the semantics - side effect */
        alignAddStack_s(inst, bp1.getSize());

        /* Update the symbolic control flow */
        this->controlFlow_s(inst);
      }


      void x86Semantics::lfence_s(triton::arch::Instruction& inst) {
        /* Update the symbolic control flow */
        this->controlFlow_s(inst);
      }


      void x86Semantics::lodsb_s(triton::arch::Instruction& inst) {
        auto& dst    = inst.operands[0];
        auto& src    = inst.operands[1];
        auto  index  = triton::arch::OperandWrapper(this->architecture->getParentRegister(ID_REG_X86_SI));
        auto  cx     = triton::arch::OperandWrapper(this->architecture->getParentRegister(ID_REG_X86_CX));
        auto  df     = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_DF));

        /* Check if there is a REP prefix and a counter to zero */
        if (inst.getPrefix() != triton::arch::x86::ID_PREFIX_INVALID && this->symbolicEngine->getOperandAst(cx)->evaluate().is_zero()) {
          this->controlFlow_s(inst);
          return;
        }

        /* Create symbolic operands */
        auto op1 = this->symbolicEngine->getOperandAst(inst, src);
        auto op2 = this->symbolicEngine->getOperandAst(inst, index);
        auto op3 = this->symbolicEngine->getOperandAst(inst, df);

        /* Create the semantics */
        auto node1 = op1;
        auto node2 = this->astCtxt->ite(
                       this->astCtxt->equal(op3, this->astCtxt->bvfalse()),
                       this->astCtxt->bvadd(op2, this->astCtxt->bv(triton::size::byte, index.getBitSize())),
                       this->astCtxt->bvsub(op2, this->astCtxt->bv(triton::size::byte, index.getBitSize()))
                     );

        /* Create symbolic expression */
        auto expr1 = this->symbolicEngine->createSymbolicExpression(inst, node1, dst, "LODSB operation");
        auto expr2 = this->symbolicEngine->createSymbolicExpression(inst, node2, index, "Index operation");

        /* Spread taint */
        expr1->isTainted = this->taintEngine->taintAssignment(dst, src);
        expr2->isTainted = this->taintEngine->taintUnion(index, index);

        /* Update the symbolic control flow */
        this->controlFlow_s(inst);
      }


      void x86Semantics::lodsd_s(triton::arch::Instruction& inst) {
        auto& dst    = inst.operands[0];
        auto& src    = inst.operands[1];
        auto  index  = triton::arch::OperandWrapper(this->architecture->getParentRegister(ID_REG_X86_SI));
        auto  cx     = triton::arch::OperandWrapper(this->architecture->getParentRegister(ID_REG_X86_CX));
        auto  df     = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_DF));

        /* Check if there is a REP prefix and a counter to zero */
        if (inst.getPrefix() != triton::arch::x86::ID_PREFIX_INVALID && this->symbolicEngine->getOperandAst(cx)->evaluate().is_zero()) {
          this->controlFlow_s(inst);
          return;
        }

        /* Create symbolic operands */
        auto op1 = this->symbolicEngine->getOperandAst(inst, src);
        auto op2 = this->symbolicEngine->getOperandAst(inst, index);
        auto op3 = this->symbolicEngine->getOperandAst(inst, df);

        /* Create the semantics */
        auto node1 = op1;
        auto node2 = this->astCtxt->ite(
                       this->astCtxt->equal(op3, this->astCtxt->bvfalse()),
                       this->astCtxt->bvadd(op2, this->astCtxt->bv(triton::size::dword, index.getBitSize())),
                       this->astCtxt->bvsub(op2, this->astCtxt->bv(triton::size::dword, index.getBitSize()))
                     );

        /* Create symbolic expression */
        auto expr1 = this->symbolicEngine->createSymbolicExpression(inst, node1, dst, "LODSD operation");
        auto expr2 = this->symbolicEngine->createSymbolicExpression(inst, node2, index, "Index operation");

        /* Spread taint */
        expr1->isTainted = this->taintEngine->taintAssignment(dst, src);
        expr2->isTainted = this->taintEngine->taintUnion(index, index);

        /* Update the symbolic control flow */
        this->controlFlow_s(inst);
      }


      void x86Semantics::lodsq_s(triton::arch::Instruction& inst) {
        auto& dst    = inst.operands[0];
        auto& src    = inst.operands[1];
        auto  index  = triton::arch::OperandWrapper(this->architecture->getParentRegister(ID_REG_X86_SI));
        auto  cx     = triton::arch::OperandWrapper(this->architecture->getParentRegister(ID_REG_X86_CX));
        auto  df     = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_DF));

        /* Check if there is a REP prefix and a counter to zero */
        if (inst.getPrefix() != triton::arch::x86::ID_PREFIX_INVALID && this->symbolicEngine->getOperandAst(cx)->evaluate().is_zero()) {
          this->controlFlow_s(inst);
          return;
        }

        /* Create symbolic operands */
        auto op1 = this->symbolicEngine->getOperandAst(inst, src);
        auto op2 = this->symbolicEngine->getOperandAst(inst, index);
        auto op3 = this->symbolicEngine->getOperandAst(inst, df);

        /* Create the semantics */
        auto node1 = op1;
        auto node2 = this->astCtxt->ite(
                       this->astCtxt->equal(op3, this->astCtxt->bvfalse()),
                       this->astCtxt->bvadd(op2, this->astCtxt->bv(triton::size::qword, index.getBitSize())),
                       this->astCtxt->bvsub(op2, this->astCtxt->bv(triton::size::qword, index.getBitSize()))
                     );

        /* Create symbolic expression */
        auto expr1 = this->symbolicEngine->createSymbolicExpression(inst, node1, dst, "LODSQ operation");
        auto expr2 = this->symbolicEngine->createSymbolicExpression(inst, node2, index, "Index operation");

        /* Spread taint */
        expr1->isTainted = this->taintEngine->taintAssignment(dst, src);
        expr2->isTainted = this->taintEngine->taintUnion(index, index);

        /* Update the symbolic control flow */
        this->controlFlow_s(inst);
      }


      void x86Semantics::lodsw_s(triton::arch::Instruction& inst) {
        auto& dst    = inst.operands[0];
        auto& src    = inst.operands[1];
        auto  index  = triton::arch::OperandWrapper(this->architecture->getParentRegister(ID_REG_X86_SI));
        auto  cx     = triton::arch::OperandWrapper(this->architecture->getParentRegister(ID_REG_X86_CX));
        auto  df     = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_DF));

        /* Check if there is a REP prefix and a counter to zero */
        if (inst.getPrefix() != triton::arch::x86::ID_PREFIX_INVALID && this->symbolicEngine->getOperandAst(cx)->evaluate().is_zero()) {
          this->controlFlow_s(inst);
          return;
        }

        /* Create symbolic operands */
        auto op1 = this->symbolicEngine->getOperandAst(inst, src);
        auto op2 = this->symbolicEngine->getOperandAst(inst, index);
        auto op3 = this->symbolicEngine->getOperandAst(inst, df);

        /* Create the semantics */
        auto node1 = op1;
        auto node2 = this->astCtxt->ite(
                       this->astCtxt->equal(op3, this->astCtxt->bvfalse()),
                       this->astCtxt->bvadd(op2, this->astCtxt->bv(triton::size::word, index.getBitSize())),
                       this->astCtxt->bvsub(op2, this->astCtxt->bv(triton::size::word, index.getBitSize()))
                     );

        /* Create symbolic expression */
        auto expr1 = this->symbolicEngine->createSymbolicExpression(inst, node1, dst, "LODSW operation");
        auto expr2 = this->symbolicEngine->createSymbolicExpression(inst, node2, index, "Index operation");

        /* Spread taint */
        expr1->isTainted = this->taintEngine->taintAssignment(dst, src);
        expr2->isTainted = this->taintEngine->taintUnion(index, index);

        /* Update the symbolic control flow */
        this->controlFlow_s(inst);
      }


      void x86Semantics::loop_s(triton::arch::Instruction& inst) {
        auto  count = triton::arch::OperandWrapper(this->architecture->getParentRegister(ID_REG_X86_CX));
        auto  pc    = triton::arch::OperandWrapper(this->architecture->getProgramCounter());
        auto& src   = inst.operands[0];

        /* Create symbolic operands */
        auto op1 = this->symbolicEngine->getOperandAst(inst, src);
        auto op2 = this->symbolicEngine->getOperandAst(inst, count);

        /* Create the semantics */
        auto node1 = this->astCtxt->bvsub(op2, this->astCtxt->bv(1, op2->getBitvectorSize()));

        /* Create symbolic expression */
        auto expr1 = this->symbolicEngine->createSymbolicExpression(inst, node1, count, "LOOP counter operation");

        /* Create the semantics */
        auto node2 = this->astCtxt->ite(
                       this->astCtxt->equal(node1, this->astCtxt->bv(0, node1->getBitvectorSize())),
                       this->astCtxt->bv(inst.getNextAddress(), pc.getBitSize()),
                       op1
                     );

        /* Create symbolic expression */
        auto expr2 = this->symbolicEngine->createSymbolicExpression(inst, node2, pc, "Program Counter");

        /* Set condition flag */
        if (node1->evaluate()) {
          inst.setConditionTaken(true);
          /* Spread taint */
          expr2->isTainted = this->taintEngine->taintAssignment(pc, count);
        }
        else {
          expr2->isTainted = this->taintEngine->taintAssignment(pc, src);
        }

        /* Create the path constraint */
        this->symbolicEngine->pushPathConstraint(inst, expr2);
      }


      void x86Semantics::loope_s(triton::arch::Instruction& inst) {
        auto  count = triton::arch::OperandWrapper(this->architecture->getParentRegister(ID_REG_X86_CX));
        auto  zf    = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_ZF));
        auto  pc    = triton::arch::OperandWrapper(this->architecture->getProgramCounter());
        auto& src   = inst.operands[0];

        /* Create symbolic operands */
        auto op1 = this->symbolicEngine->getOperandAst(inst, src);
        auto op2 = this->symbolicEngine->getOperandAst(inst, count);
        auto op3 = this->symbolicEngine->getOperandAst(inst, zf);

        /* Create the semantics */
        auto node1 = this->astCtxt->bvsub(op2, this->astCtxt->bv(1, op2->getBitvectorSize()));

        /* Create symbolic expression */
        auto expr1 = this->symbolicEngine->createSymbolicExpression(inst, node1, count, "LOOPE counter operation");

        /* Create the semantics */
        auto node2 = this->astCtxt->ite(
                       this->astCtxt->land(
                         this->astCtxt->lnot(this->astCtxt->equal(node1, this->astCtxt->bv(0, node1->getBitvectorSize()))),
                         this->astCtxt->equal(op3, this->astCtxt->bvtrue())
                       ),
                       op1,
                       this->astCtxt->bv(inst.getNextAddress(), pc.getBitSize())
                     );

        /* Create symbolic expression */
        auto expr2 = this->symbolicEngine->createSymbolicExpression(inst, node2, pc, "Program Counter");

        /* Set condition flag */
        if (!node1->evaluate().is_zero() && !op3->evaluate().is_zero())
          inst.setConditionTaken(true);

        /* Spread taint */
        expr2->isTainted = this->taintEngine->taintAssignment(pc, count);
        expr2->isTainted = this->taintEngine->taintUnion(pc, zf);

        /* Create the path constraint */
        this->symbolicEngine->pushPathConstraint(inst, expr2);
      }


      void x86Semantics::loopne_s(triton::arch::Instruction& inst) {
        auto  count = triton::arch::OperandWrapper(this->architecture->getParentRegister(ID_REG_X86_CX));
        auto  zf    = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_ZF));
        auto  pc    = triton::arch::OperandWrapper(this->architecture->getProgramCounter());
        auto& src   = inst.operands[0];

        /* Create symbolic operands */
        auto op1 = this->symbolicEngine->getOperandAst(inst, src);
        auto op2 = this->symbolicEngine->getOperandAst(inst, count);
        auto op3 = this->symbolicEngine->getOperandAst(inst, zf);

        /* Create the semantics */
        auto node1 = this->astCtxt->bvsub(op2, this->astCtxt->bv(1, op2->getBitvectorSize()));

        /* Create symbolic expression */
        auto expr1 = this->symbolicEngine->createSymbolicExpression(inst, node1, count, "LOOPNE counter operation");

        /* Create the semantics */
        auto node2 = this->astCtxt->ite(
                       this->astCtxt->land(
                         this->astCtxt->lnot(this->astCtxt->equal(node1, this->astCtxt->bv(0, node1->getBitvectorSize()))),
                         this->astCtxt->equal(op3, this->astCtxt->bvfalse())
                       ),
                       op1,
                       this->astCtxt->bv(inst.getNextAddress(), pc.getBitSize())
                     );

        /* Create symbolic expression */
        auto expr2 = this->symbolicEngine->createSymbolicExpression(inst, node2, pc, "Program Counter");

        /* Set condition flag */
        if (!node1->evaluate().is_zero() && op3->evaluate().is_zero())
          inst.setConditionTaken(true);

        /* Spread taint */
        expr2->isTainted = this->taintEngine->taintAssignment(pc, count);
        expr2->isTainted = this->taintEngine->taintUnion(pc, zf);

        /* Create the path constraint */
        this->symbolicEngine->pushPathConstraint(inst, expr2);
      }


      void x86Semantics::lzcnt_s(triton::arch::Instruction& inst) {
        auto& dst     = inst.operands[0];
        auto& src     = inst.operands[1];
        auto  bvSize1 = dst.getBitSize();
        auto  bvSize2 = src.getBitSize();

        /* Create symbolic operands */
        auto op1 = this->symbolicEngine->getOperandAst(inst, src);

        /* Create the semantics */
        triton::ast::SharedAbstractNode node = nullptr;
        switch (src.getSize()) {
          case triton::size::byte:
            node = this->astCtxt->ite(
              this->astCtxt->equal(op1, this->astCtxt->bv(0, bvSize2)),
              this->astCtxt->bv(bvSize2, bvSize1),
              this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(bvSize2 - 1, bvSize2 - 1, op1), this->astCtxt->bvtrue()), this->astCtxt->bv(0, bvSize1),
              this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(bvSize2 - 2, bvSize2 - 2, op1), this->astCtxt->bvtrue()), this->astCtxt->bv(1, bvSize1),
              this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(bvSize2 - 3, bvSize2 - 3, op1), this->astCtxt->bvtrue()), this->astCtxt->bv(2, bvSize1),
              this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(bvSize2 - 4, bvSize2 - 4, op1), this->astCtxt->bvtrue()), this->astCtxt->bv(3, bvSize1),
              this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(bvSize2 - 5, bvSize2 - 5, op1), this->astCtxt->bvtrue()), this->astCtxt->bv(4, bvSize1),
              this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(bvSize2 - 6, bvSize2 - 6, op1), this->astCtxt->bvtrue()), this->astCtxt->bv(5, bvSize1),
              this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(bvSize2 - 7, bvSize2 - 7, op1), this->astCtxt->bvtrue()), this->astCtxt->bv(6, bvSize1),
              this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(bvSize2 - 8, bvSize2 - 8, op1), this->astCtxt->bvtrue()), this->astCtxt->bv(7, bvSize1),
              this->astCtxt->bv(8, bvSize1))))))))));
            break;
          case triton::size::word:
            node = this->astCtxt->ite(
                this->astCtxt->equal(op1, this->astCtxt->bv(0, bvSize2)),
                this->astCtxt->bv(bvSize2, bvSize1),
                this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(bvSize2 - 1, bvSize2 - 1, op1), this->astCtxt->bvtrue()), this->astCtxt->bv(0, bvSize1),
                this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(bvSize2 - 2, bvSize2 - 2, op1), this->astCtxt->bvtrue()), this->astCtxt->bv(1, bvSize1),
                this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(bvSize2 - 3, bvSize2 - 3, op1), this->astCtxt->bvtrue()), this->astCtxt->bv(2, bvSize1),
                this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(bvSize2 - 4, bvSize2 - 4, op1), this->astCtxt->bvtrue()), this->astCtxt->bv(3, bvSize1),
                this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(bvSize2 - 5, bvSize2 - 5, op1), this->astCtxt->bvtrue()), this->astCtxt->bv(4, bvSize1),
                this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(bvSize2 - 6, bvSize2 - 6, op1), this->astCtxt->bvtrue()), this->astCtxt->bv(5, bvSize1),
                this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(bvSize2 - 7, bvSize2 - 7, op1), this->astCtxt->bvtrue()), this->astCtxt->bv(6, bvSize1),
                this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(bvSize2 - 8, bvSize2 - 8, op1), this->astCtxt->bvtrue()), this->astCtxt->bv(7, bvSize1),
                this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(bvSize2 - 9, bvSize2 - 9, op1), this->astCtxt->bvtrue()), this->astCtxt->bv(8, bvSize1),
                this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(bvSize2 - 10, bvSize2 - 10, op1), this->astCtxt->bvtrue()), this->astCtxt->bv(9, bvSize1),
                this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(bvSize2 - 11, bvSize2 - 11, op1), this->astCtxt->bvtrue()), this->astCtxt->bv(10, bvSize1),
                this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(bvSize2 - 12, bvSize2 - 12, op1), this->astCtxt->bvtrue()), this->astCtxt->bv(11, bvSize1),
                this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(bvSize2 - 13, bvSize2 - 13, op1), this->astCtxt->bvtrue()), this->astCtxt->bv(12, bvSize1),
                this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(bvSize2 - 14, bvSize2 - 14, op1), this->astCtxt->bvtrue()), this->astCtxt->bv(13, bvSize1),
                this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(bvSize2 - 15, bvSize2 - 15, op1), this->astCtxt->bvtrue()), this->astCtxt->bv(14, bvSize1),
                this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(bvSize2 - 16, bvSize2 - 16, op1), this->astCtxt->bvtrue()), this->astCtxt->bv(15, bvSize1),
                this->astCtxt->bv(16, bvSize1))))))))))))))))));
            break;
          case triton::size::dword:
            node = this->astCtxt->ite(
                this->astCtxt->equal(op1, this->astCtxt->bv(0, bvSize2)),
                this->astCtxt->bv(bvSize2, bvSize1),
                this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(bvSize2 - 1, bvSize2 - 1, op1), this->astCtxt->bvtrue()), this->astCtxt->bv(0, bvSize1),
                this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(bvSize2 - 2, bvSize2 - 2, op1), this->astCtxt->bvtrue()), this->astCtxt->bv(1, bvSize1),
                this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(bvSize2 - 3, bvSize2 - 3, op1), this->astCtxt->bvtrue()), this->astCtxt->bv(2, bvSize1),
                this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(bvSize2 - 4, bvSize2 - 4, op1), this->astCtxt->bvtrue()), this->astCtxt->bv(3, bvSize1),
                this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(bvSize2 - 5, bvSize2 - 5, op1), this->astCtxt->bvtrue()), this->astCtxt->bv(4, bvSize1),
                this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(bvSize2 - 6, bvSize2 - 6, op1), this->astCtxt->bvtrue()), this->astCtxt->bv(5, bvSize1),
                this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(bvSize2 - 7, bvSize2 - 7, op1), this->astCtxt->bvtrue()), this->astCtxt->bv(6, bvSize1),
                this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(bvSize2 - 8, bvSize2 - 8, op1), this->astCtxt->bvtrue()), this->astCtxt->bv(7, bvSize1),
                this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(bvSize2 - 9, bvSize2 - 9, op1), this->astCtxt->bvtrue()), this->astCtxt->bv(8, bvSize1),
                this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(bvSize2 - 10, bvSize2 - 10, op1), this->astCtxt->bvtrue()), this->astCtxt->bv(9, bvSize1),
                this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(bvSize2 - 11, bvSize2 - 11, op1), this->astCtxt->bvtrue()), this->astCtxt->bv(10, bvSize1),
                this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(bvSize2 - 12, bvSize2 - 12, op1), this->astCtxt->bvtrue()), this->astCtxt->bv(11, bvSize1),
                this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(bvSize2 - 13, bvSize2 - 13, op1), this->astCtxt->bvtrue()), this->astCtxt->bv(12, bvSize1),
                this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(bvSize2 - 14, bvSize2 - 14, op1), this->astCtxt->bvtrue()), this->astCtxt->bv(13, bvSize1),
                this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(bvSize2 - 15, bvSize2 - 15, op1), this->astCtxt->bvtrue()), this->astCtxt->bv(14, bvSize1),
                this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(bvSize2 - 16, bvSize2 - 16, op1), this->astCtxt->bvtrue()), this->astCtxt->bv(15, bvSize1),
                this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(bvSize2 - 17, bvSize2 - 17, op1), this->astCtxt->bvtrue()), this->astCtxt->bv(16, bvSize1),
                this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(bvSize2 - 18, bvSize2 - 18, op1), this->astCtxt->bvtrue()), this->astCtxt->bv(17, bvSize1),
                this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(bvSize2 - 19, bvSize2 - 19, op1), this->astCtxt->bvtrue()), this->astCtxt->bv(18, bvSize1),
                this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(bvSize2 - 20, bvSize2 - 20, op1), this->astCtxt->bvtrue()), this->astCtxt->bv(19, bvSize1),
                this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(bvSize2 - 21, bvSize2 - 21, op1), this->astCtxt->bvtrue()), this->astCtxt->bv(20, bvSize1),
                this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(bvSize2 - 22, bvSize2 - 22, op1), this->astCtxt->bvtrue()), this->astCtxt->bv(21, bvSize1),
                this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(bvSize2 - 23, bvSize2 - 23, op1), this->astCtxt->bvtrue()), this->astCtxt->bv(22, bvSize1),
                this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(bvSize2 - 24, bvSize2 - 24, op1), this->astCtxt->bvtrue()), this->astCtxt->bv(23, bvSize1),
                this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(bvSize2 - 25, bvSize2 - 25, op1), this->astCtxt->bvtrue()), this->astCtxt->bv(24, bvSize1),
                this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(bvSize2 - 26, bvSize2 - 26, op1), this->astCtxt->bvtrue()), this->astCtxt->bv(25, bvSize1),
                this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(bvSize2 - 27, bvSize2 - 27, op1), this->astCtxt->bvtrue()), this->astCtxt->bv(26, bvSize1),
                this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(bvSize2 - 28, bvSize2 - 28, op1), this->astCtxt->bvtrue()), this->astCtxt->bv(27, bvSize1),
                this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(bvSize2 - 29, bvSize2 - 29, op1), this->astCtxt->bvtrue()), this->astCtxt->bv(28, bvSize1),
                this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(bvSize2 - 30, bvSize2 - 30, op1), this->astCtxt->bvtrue()), this->astCtxt->bv(29, bvSize1),
                this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(bvSize2 - 31, bvSize2 - 31, op1), this->astCtxt->bvtrue()), this->astCtxt->bv(30, bvSize1),
                this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(bvSize2 - 32, bvSize2 - 32, op1), this->astCtxt->bvtrue()), this->astCtxt->bv(31, bvSize1),
                this->astCtxt->bv(32, bvSize1))))))))))))))))))))))))))))))))));
            break;
          case triton::size::qword:
            node = this->astCtxt->ite(
                this->astCtxt->equal(op1, this->astCtxt->bv(0, bvSize2)),
                this->astCtxt->bv(bvSize2, bvSize1),
                this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(bvSize2 - 1, bvSize2 - 1, op1), this->astCtxt->bvtrue()), this->astCtxt->bv(0, bvSize1),
                this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(bvSize2 - 2, bvSize2 - 2, op1), this->astCtxt->bvtrue()), this->astCtxt->bv(1, bvSize1),
                this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(bvSize2 - 3, bvSize2 - 3, op1), this->astCtxt->bvtrue()), this->astCtxt->bv(2, bvSize1),
                this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(bvSize2 - 4, bvSize2 - 4, op1), this->astCtxt->bvtrue()), this->astCtxt->bv(3, bvSize1),
                this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(bvSize2 - 5, bvSize2 - 5, op1), this->astCtxt->bvtrue()), this->astCtxt->bv(4, bvSize1),
                this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(bvSize2 - 6, bvSize2 - 6, op1), this->astCtxt->bvtrue()), this->astCtxt->bv(5, bvSize1),
                this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(bvSize2 - 7, bvSize2 - 7, op1), this->astCtxt->bvtrue()), this->astCtxt->bv(6, bvSize1),
                this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(bvSize2 - 8, bvSize2 - 8, op1), this->astCtxt->bvtrue()), this->astCtxt->bv(7, bvSize1),
                this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(bvSize2 - 9, bvSize2 - 9, op1), this->astCtxt->bvtrue()), this->astCtxt->bv(8, bvSize1),
                this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(bvSize2 - 10, bvSize2 - 10, op1), this->astCtxt->bvtrue()), this->astCtxt->bv(9, bvSize1),
                this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(bvSize2 - 11, bvSize2 - 11, op1), this->astCtxt->bvtrue()), this->astCtxt->bv(10, bvSize1),
                this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(bvSize2 - 12, bvSize2 - 12, op1), this->astCtxt->bvtrue()), this->astCtxt->bv(11, bvSize1),
                this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(bvSize2 - 13, bvSize2 - 13, op1), this->astCtxt->bvtrue()), this->astCtxt->bv(12, bvSize1),
                this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(bvSize2 - 14, bvSize2 - 14, op1), this->astCtxt->bvtrue()), this->astCtxt->bv(13, bvSize1),
                this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(bvSize2 - 15, bvSize2 - 15, op1), this->astCtxt->bvtrue()), this->astCtxt->bv(14, bvSize1),
                this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(bvSize2 - 16, bvSize2 - 16, op1), this->astCtxt->bvtrue()), this->astCtxt->bv(15, bvSize1),
                this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(bvSize2 - 17, bvSize2 - 17, op1), this->astCtxt->bvtrue()), this->astCtxt->bv(16, bvSize1),
                this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(bvSize2 - 18, bvSize2 - 18, op1), this->astCtxt->bvtrue()), this->astCtxt->bv(17, bvSize1),
                this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(bvSize2 - 19, bvSize2 - 19, op1), this->astCtxt->bvtrue()), this->astCtxt->bv(18, bvSize1),
                this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(bvSize2 - 20, bvSize2 - 20, op1), this->astCtxt->bvtrue()), this->astCtxt->bv(19, bvSize1),
                this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(bvSize2 - 21, bvSize2 - 21, op1), this->astCtxt->bvtrue()), this->astCtxt->bv(20, bvSize1),
                this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(bvSize2 - 22, bvSize2 - 22, op1), this->astCtxt->bvtrue()), this->astCtxt->bv(21, bvSize1),
                this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(bvSize2 - 23, bvSize2 - 23, op1), this->astCtxt->bvtrue()), this->astCtxt->bv(22, bvSize1),
                this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(bvSize2 - 24, bvSize2 - 24, op1), this->astCtxt->bvtrue()), this->astCtxt->bv(23, bvSize1),
                this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(bvSize2 - 25, bvSize2 - 25, op1), this->astCtxt->bvtrue()), this->astCtxt->bv(24, bvSize1),
                this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(bvSize2 - 26, bvSize2 - 26, op1), this->astCtxt->bvtrue()), this->astCtxt->bv(25, bvSize1),
                this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(bvSize2 - 27, bvSize2 - 27, op1), this->astCtxt->bvtrue()), this->astCtxt->bv(26, bvSize1),
                this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(bvSize2 - 28, bvSize2 - 28, op1), this->astCtxt->bvtrue()), this->astCtxt->bv(27, bvSize1),
                this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(bvSize2 - 29, bvSize2 - 29, op1), this->astCtxt->bvtrue()), this->astCtxt->bv(28, bvSize1),
                this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(bvSize2 - 30, bvSize2 - 30, op1), this->astCtxt->bvtrue()), this->astCtxt->bv(29, bvSize1),
                this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(bvSize2 - 31, bvSize2 - 31, op1), this->astCtxt->bvtrue()), this->astCtxt->bv(30, bvSize1),
                this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(bvSize2 - 32, bvSize2 - 32, op1), this->astCtxt->bvtrue()), this->astCtxt->bv(31, bvSize1),
                this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(bvSize2 - 33, bvSize2 - 33, op1), this->astCtxt->bvtrue()), this->astCtxt->bv(32, bvSize1),
                this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(bvSize2 - 34, bvSize2 - 34, op1), this->astCtxt->bvtrue()), this->astCtxt->bv(33, bvSize1),
                this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(bvSize2 - 35, bvSize2 - 35, op1), this->astCtxt->bvtrue()), this->astCtxt->bv(34, bvSize1),
                this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(bvSize2 - 36, bvSize2 - 36, op1), this->astCtxt->bvtrue()), this->astCtxt->bv(35, bvSize1),
                this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(bvSize2 - 37, bvSize2 - 37, op1), this->astCtxt->bvtrue()), this->astCtxt->bv(36, bvSize1),
                this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(bvSize2 - 38, bvSize2 - 38, op1), this->astCtxt->bvtrue()), this->astCtxt->bv(37, bvSize1),
                this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(bvSize2 - 39, bvSize2 - 39, op1), this->astCtxt->bvtrue()), this->astCtxt->bv(38, bvSize1),
                this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(bvSize2 - 40, bvSize2 - 40, op1), this->astCtxt->bvtrue()), this->astCtxt->bv(39, bvSize1),
                this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(bvSize2 - 41, bvSize2 - 41, op1), this->astCtxt->bvtrue()), this->astCtxt->bv(40, bvSize1),
                this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(bvSize2 - 42, bvSize2 - 42, op1), this->astCtxt->bvtrue()), this->astCtxt->bv(41, bvSize1),
                this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(bvSize2 - 43, bvSize2 - 43, op1), this->astCtxt->bvtrue()), this->astCtxt->bv(42, bvSize1),
                this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(bvSize2 - 44, bvSize2 - 44, op1), this->astCtxt->bvtrue()), this->astCtxt->bv(43, bvSize1),
                this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(bvSize2 - 45, bvSize2 - 45, op1), this->astCtxt->bvtrue()), this->astCtxt->bv(44, bvSize1),
                this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(bvSize2 - 46, bvSize2 - 46, op1), this->astCtxt->bvtrue()), this->astCtxt->bv(45, bvSize1),
                this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(bvSize2 - 47, bvSize2 - 47, op1), this->astCtxt->bvtrue()), this->astCtxt->bv(46, bvSize1),
                this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(bvSize2 - 48, bvSize2 - 48, op1), this->astCtxt->bvtrue()), this->astCtxt->bv(47, bvSize1),
                this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(bvSize2 - 49, bvSize2 - 49, op1), this->astCtxt->bvtrue()), this->astCtxt->bv(48, bvSize1),
                this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(bvSize2 - 50, bvSize2 - 50, op1), this->astCtxt->bvtrue()), this->astCtxt->bv(49, bvSize1),
                this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(bvSize2 - 51, bvSize2 - 51, op1), this->astCtxt->bvtrue()), this->astCtxt->bv(50, bvSize1),
                this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(bvSize2 - 52, bvSize2 - 52, op1), this->astCtxt->bvtrue()), this->astCtxt->bv(51, bvSize1),
                this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(bvSize2 - 53, bvSize2 - 53, op1), this->astCtxt->bvtrue()), this->astCtxt->bv(52, bvSize1),
                this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(bvSize2 - 54, bvSize2 - 54, op1), this->astCtxt->bvtrue()), this->astCtxt->bv(53, bvSize1),
                this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(bvSize2 - 55, bvSize2 - 55, op1), this->astCtxt->bvtrue()), this->astCtxt->bv(54, bvSize1),
                this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(bvSize2 - 56, bvSize2 - 56, op1), this->astCtxt->bvtrue()), this->astCtxt->bv(55, bvSize1),
                this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(bvSize2 - 57, bvSize2 - 57, op1), this->astCtxt->bvtrue()), this->astCtxt->bv(56, bvSize1),
                this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(bvSize2 - 58, bvSize2 - 58, op1), this->astCtxt->bvtrue()), this->astCtxt->bv(57, bvSize1),
                this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(bvSize2 - 59, bvSize2 - 59, op1), this->astCtxt->bvtrue()), this->astCtxt->bv(58, bvSize1),
                this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(bvSize2 - 60, bvSize2 - 60, op1), this->astCtxt->bvtrue()), this->astCtxt->bv(59, bvSize1),
                this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(bvSize2 - 61, bvSize2 - 61, op1), this->astCtxt->bvtrue()), this->astCtxt->bv(60, bvSize1),
                this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(bvSize2 - 62, bvSize2 - 62, op1), this->astCtxt->bvtrue()), this->astCtxt->bv(61, bvSize1),
                this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(bvSize2 - 63, bvSize2 - 63, op1), this->astCtxt->bvtrue()), this->astCtxt->bv(62, bvSize1),
                this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(bvSize2 - 64, bvSize2 - 64, op1), this->astCtxt->bvtrue()), this->astCtxt->bv(63, bvSize1),
                this->astCtxt->bv(64, bvSize1))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))));
            break;
          default:
            throw triton::exceptions::Semantics("x86Semantics::lzcnt_s(): Invalid operand size.");
        }

        /* Create symbolic expression */
        auto expr = this->symbolicEngine->createSymbolicExpression(inst, node, dst, "LZCNT operation");

        /* Spread taint */
        expr->isTainted = this->taintEngine->taintAssignment(dst, src);

        /* Update symbolic flags */
        this->cfLzcnt_s(inst, expr, src, op1);
        this->zf_s(inst, expr, src);

        /* Tag undefined flags */
        this->undefined_s(inst, this->architecture->getRegister(ID_REG_X86_OF));
        this->undefined_s(inst, this->architecture->getRegister(ID_REG_X86_SF));
        this->undefined_s(inst, this->architecture->getRegister(ID_REG_X86_PF));
        this->undefined_s(inst, this->architecture->getRegister(ID_REG_X86_AF));

        /* Update the symbolic control flow */
        this->controlFlow_s(inst);
      }


      void x86Semantics::int3_s(triton::arch::Instruction& inst) {
        /* Return a breakpoint fault */
        this->exception = triton::arch::FAULT_BP;
      }


      void x86Semantics::mfence_s(triton::arch::Instruction& inst) {
        /* Update the symbolic control flow */
        this->controlFlow_s(inst);
      }


      void x86Semantics::mov_s(triton::arch::Instruction& inst) {
        auto& dst   = inst.operands[0];
        auto& src   = inst.operands[1];
        bool  undef = false;

        /* Create the semantics */
        auto node = this->symbolicEngine->getOperandAst(inst, src);

        /*
         * Special cases:
         *
         * Triton defines segment registers as 32 or 64  bits vector to
         * avoid to simulate the GDT which allows users to directly define
         * their segments offset.
         *
         * The code below, handles the case: MOV r/m{16/32/64}, Sreg
         */
        if (src.getType() == triton::arch::OP_REG) {
          uint32 id = src.getConstRegister().getId();
          if (id >= triton::arch::ID_REG_X86_CS && id <= triton::arch::ID_REG_X86_SS) {
            node = this->astCtxt->extract(dst.getBitSize()-1, 0, node);
          }
          if (id >= triton::arch::ID_REG_X86_CR0 && id <= triton::arch::ID_REG_X86_CR15) {
            undef = true;
          }
        }

        /*
         * The code below, handles the case: MOV Sreg, r/m{16/32/64}
         */
        if (dst.getType() == triton::arch::OP_REG) {
          uint32 id = dst.getConstRegister().getId();
          if (id >= triton::arch::ID_REG_X86_CS && id <= triton::arch::ID_REG_X86_SS) {
            node = this->astCtxt->extract(triton::bitsize::word-1, 0, node);
          }
          if (id >= triton::arch::ID_REG_X86_CR0 && id <= triton::arch::ID_REG_X86_CR15) {
            undef = true;
          }
        }

        /* Create symbolic expression */
        auto expr = this->symbolicEngine->createSymbolicExpression(inst, node, dst, "MOV operation");

        /* Spread taint */
        expr->isTainted = this->taintEngine->taintAssignment(dst, src);

        /* Tag undefined flags */
        if (undef) {
          this->undefined_s(inst, this->architecture->getRegister(ID_REG_X86_AF));
          this->undefined_s(inst, this->architecture->getRegister(ID_REG_X86_CF));
          this->undefined_s(inst, this->architecture->getRegister(ID_REG_X86_OF));
          this->undefined_s(inst, this->architecture->getRegister(ID_REG_X86_PF));
          this->undefined_s(inst, this->architecture->getRegister(ID_REG_X86_SF));
          this->undefined_s(inst, this->architecture->getRegister(ID_REG_X86_ZF));
        }

        /* Update the symbolic control flow */
        this->controlFlow_s(inst);
      }


      void x86Semantics::movabs_s(triton::arch::Instruction& inst) {
        auto& dst = inst.operands[0];
        auto& src = inst.operands[1];

        /* Create the semantics */
        auto node = this->symbolicEngine->getOperandAst(inst, src);

        /* Create symbolic expression */
        auto expr = this->symbolicEngine->createSymbolicExpression(inst, node, dst, "MOVABS operation");

        /* Spread taint */
        expr->isTainted = this->taintEngine->taintAssignment(dst, src);

        /* Update the symbolic control flow */
        this->controlFlow_s(inst);
      }


      void x86Semantics::movapd_s(triton::arch::Instruction& inst) {
        auto& dst = inst.operands[0];
        auto& src = inst.operands[1];

        /* Create the semantics */
        auto node = this->symbolicEngine->getOperandAst(inst, src);

        /* Create symbolic expression */
        auto expr = this->symbolicEngine->createSymbolicExpression(inst, node, dst, "MOVAPD operation");

        /* Spread taint */
        expr->isTainted = this->taintEngine->taintAssignment(dst, src);

        /* Update the symbolic control flow */
        this->controlFlow_s(inst);
      }


      void x86Semantics::movaps_s(triton::arch::Instruction& inst) {
        auto& dst = inst.operands[0];
        auto& src = inst.operands[1];

        /* Create the semantics */
        auto node = this->symbolicEngine->getOperandAst(inst, src);

        /* Create symbolic expression */
        auto expr = this->symbolicEngine->createSymbolicExpression(inst, node, dst, "MOVAPS operation");

        /* Spread taint */
        expr->isTainted = this->taintEngine->taintAssignment(dst, src);

        /* Update the symbolic control flow */
        this->controlFlow_s(inst);
      }


      void x86Semantics::movbe_s(triton::arch::Instruction& inst) {
        auto &dst = inst.operands[0];
        auto &src = inst.operands[1];

        /* Create symbolic operands */
        auto op = this->symbolicEngine->getOperandAst(inst, src);

        /* Create the semantics */
        std::vector<triton::ast::SharedAbstractNode> exprs;
        for (size_t i = 0; i < src.getSize(); ++i) {
          exprs.push_back(this->astCtxt->extract(triton::bitsize::byte * i + (triton::bitsize::byte - 1),
                                                 triton::bitsize::byte * i,
                                                 op));
        }
        auto node = this->astCtxt->concat(exprs);

        /* Create symbolic expression */
        auto expr = this->symbolicEngine->createSymbolicExpression(inst, node, dst, "MOVBE operation");

        /* Spread taint */
        expr->isTainted = this->taintEngine->taintAssignment(dst, src);

        /* Update the symbolic control flow */
        this->controlFlow_s(inst);
      }


      void x86Semantics::movd_s(triton::arch::Instruction& inst) {
        auto& dst = inst.operands[0];
        auto& src = inst.operands[1];

        /* Create symbolic operands */
        auto op2 = this->symbolicEngine->getOperandAst(inst, src);

        /* Create the semantics */
        triton::ast::SharedAbstractNode node = nullptr;

        switch (dst.getBitSize()) {
          /* GPR 32-bits */
          case triton::bitsize::dword:
            node = this->astCtxt->extract(triton::bitsize::dword-1, 0, op2);
            break;

          /* MMX 64-bits */
          case triton::bitsize::qword:
            node = this->astCtxt->zx(triton::bitsize::dword, this->astCtxt->extract(triton::bitsize::dword-1, 0, op2));
            break;

          /* XMM 128-bits */
          case triton::bitsize::dqword:
            node = this->astCtxt->zx(triton::bitsize::qword + triton::bitsize::dword, this->astCtxt->extract(triton::bitsize::dword-1, 0, op2));
            break;
        }

        /* Create symbolic expression */
        auto expr = this->symbolicEngine->createSymbolicExpression(inst, node, dst, "MOVD operation");

        /* Update the x87 FPU Tag Word */
        if (dst.getBitSize() == triton::bitsize::qword) {
          this->updateFTW(inst, expr);
        }

        /* Spread taint */
        expr->isTainted = this->taintEngine->taintAssignment(dst, src);

        /* Update the symbolic control flow */
        this->controlFlow_s(inst);
      }


      void x86Semantics::movddup_s(triton::arch::Instruction& inst) {
        auto& dst = inst.operands[0];
        auto& src = inst.operands[1];

        /* Create symbolic operands */
        auto op2 = this->symbolicEngine->getOperandAst(inst, src);

        /* Create the semantics */
        auto node = this->astCtxt->concat(this->astCtxt->extract(triton::bitsize::qword-1, 0, op2), this->astCtxt->extract(triton::bitsize::qword-1, 0, op2));

        /* Create symbolic expression */
        auto expr = this->symbolicEngine->createSymbolicExpression(inst, node, dst, "MOVDDUP operation");

        /* Spread taint */
        expr->isTainted = this->taintEngine->taintAssignment(dst, src);

        /* Update the symbolic control flow */
        this->controlFlow_s(inst);
      }


      void x86Semantics::movdq2q_s(triton::arch::Instruction& inst) {
        auto& dst = inst.operands[0];
        auto& src = inst.operands[1];

        /* Create symbolic operands */
        auto op2 = this->symbolicEngine->getOperandAst(inst, src);

        /* Create the semantics */
        auto node = this->astCtxt->extract(triton::bitsize::qword-1, 0, op2);

        /* Create symbolic expression */
        auto expr = this->symbolicEngine->createSymbolicExpression(inst, node, dst, "MOVDQ2Q operation");

        /* Spread taint */
        expr->isTainted = this->taintEngine->taintAssignment(dst, src);

        /* Update the symbolic control flow */
        this->controlFlow_s(inst);
      }


      void x86Semantics::movdqa_s(triton::arch::Instruction& inst) {
        auto& dst = inst.operands[0];
        auto& src = inst.operands[1];

        /* Create the semantics */
        auto node = this->symbolicEngine->getOperandAst(inst, src);

        /* Create symbolic expression */
        auto expr = this->symbolicEngine->createSymbolicExpression(inst, node, dst, "MOVDQA operation");

        /* Spread taint */
        expr->isTainted = this->taintEngine->taintAssignment(dst, src);

        /* Update the symbolic control flow */
        this->controlFlow_s(inst);
      }


      void x86Semantics::movdqu_s(triton::arch::Instruction& inst) {
        auto& dst = inst.operands[0];
        auto& src = inst.operands[1];

        /* Create the semantics */
        auto node = this->symbolicEngine->getOperandAst(inst, src);

        /* Create symbolic expression */
        auto expr = this->symbolicEngine->createSymbolicExpression(inst, node, dst, "MOVDQU operation");

        /* Spread taint */
        expr->isTainted = this->taintEngine->taintAssignment(dst, src);

        /* Update the symbolic control flow */
        this->controlFlow_s(inst);
      }


      void x86Semantics::movhlps_s(triton::arch::Instruction& inst) {
        auto& dst = inst.operands[0];
        auto& src = inst.operands[1];

        /* Create symbolic operands */
        auto op1 = this->symbolicEngine->getOperandAst(inst, dst);
        auto op2 = this->symbolicEngine->getOperandAst(inst, src);

        /* Create the semantics */
        auto node = this->astCtxt->concat(
                      this->astCtxt->extract((triton::bitsize::dqword - 1), triton::bitsize::qword, op1), /* Destination[127..64] unchanged */
                      this->astCtxt->extract((triton::bitsize::dqword - 1), triton::bitsize::qword, op2)  /* Destination[63..0] = Source[127..64]; */
                    );

        /* Create symbolic expression */
        auto expr = this->symbolicEngine->createSymbolicExpression(inst, node, dst, "MOVHLPS operation");

        /* Spread taint */
        expr->isTainted = this->taintEngine->taintUnion(dst, src);

        /* Update the symbolic control flow */
        this->controlFlow_s(inst);
      }


      void x86Semantics::movhpd_s(triton::arch::Instruction& inst) {
        auto& dst = inst.operands[0];
        auto& src = inst.operands[1];

        /* Create symbolic operands */
        auto op1 = this->symbolicEngine->getOperandAst(inst, dst);
        auto op2 = this->symbolicEngine->getOperandAst(inst, src);

        /* Create the semantics */
        triton::ast::SharedAbstractNode node = nullptr;

        /* xmm, m64 */
        if (dst.getSize() == triton::size::dqword) {
          node = this->astCtxt->concat(
                   this->astCtxt->extract((triton::bitsize::qword - 1), 0, op2), /* Destination[127..64] = Source */
                   this->astCtxt->extract((triton::bitsize::qword - 1), 0, op1)  /* Destination[63..0] unchanged */
                 );
        }

        /* m64, xmm */
        else {
          node = this->astCtxt->extract((triton::bitsize::dqword - 1), triton::bitsize::qword, op2); /* Destination[63..00] = Source[127..64] */
        }

        /* Create symbolic expression */
        auto expr = this->symbolicEngine->createSymbolicExpression(inst, node, dst, "MOVHPD operation");

        /* Spread taint */
        expr->isTainted = this->taintEngine->taintUnion(dst, src);

        /* Update the symbolic control flow */
        this->controlFlow_s(inst);
      }


      void x86Semantics::movhps_s(triton::arch::Instruction& inst) {
        auto& dst = inst.operands[0];
        auto& src = inst.operands[1];

        /* Create symbolic operands */
        auto op1 = this->symbolicEngine->getOperandAst(inst, dst);
        auto op2 = this->symbolicEngine->getOperandAst(inst, src);

        /* Create the semantics */
        triton::ast::SharedAbstractNode node = nullptr;

        /* xmm, m64 */
        if (dst.getSize() == triton::size::dqword) {
          node = this->astCtxt->concat(
                   this->astCtxt->extract((triton::bitsize::qword - 1), 0, op2), /* Destination[127..64] = Source */
                   this->astCtxt->extract((triton::bitsize::qword - 1), 0, op1)  /* Destination[63..0] unchanged */
                 );
        }

        /* m64, xmm */
        else {
          node = this->astCtxt->extract((triton::bitsize::dqword - 1), triton::bitsize::qword, op2); /* Destination[63..00] = Source[127..64] */
        }

        /* Create symbolic expression */
        auto expr = this->symbolicEngine->createSymbolicExpression(inst, node, dst, "MOVHPS operation");

        /* Spread taint */
        expr->isTainted = this->taintEngine->taintUnion(dst, src);

        /* Update the symbolic control flow */
        this->controlFlow_s(inst);
      }


      void x86Semantics::movlhps_s(triton::arch::Instruction& inst) {
        auto& dst = inst.operands[0];
        auto& src = inst.operands[1];

        /* Create symbolic operands */
        auto op1 = this->symbolicEngine->getOperandAst(inst, dst);
        auto op2 = this->symbolicEngine->getOperandAst(inst, src);

        /* Create the semantics */
        auto node = this->astCtxt->concat(
                      this->astCtxt->extract((triton::bitsize::qword - 1), 0, op2), /* Destination[127..64] = Source[63..0] */
                      this->astCtxt->extract((triton::bitsize::qword - 1), 0, op1)  /* Destination[63..0] unchanged */
                    );

        /* Create symbolic expression */
        auto expr = this->symbolicEngine->createSymbolicExpression(inst, node, dst, "MOVLHPS operation");

        /* Spread taint */
        expr->isTainted = this->taintEngine->taintUnion(dst, src);

        /* Update the symbolic control flow */
        this->controlFlow_s(inst);
      }


      void x86Semantics::movlpd_s(triton::arch::Instruction& inst) {
        auto& dst = inst.operands[0];
        auto& src = inst.operands[1];

        /* Create symbolic operands */
        auto op1 = this->symbolicEngine->getOperandAst(inst, dst);
        auto op2 = this->symbolicEngine->getOperandAst(inst, src);

        /* Create the semantics */
        triton::ast::SharedAbstractNode node = nullptr;

        /* xmm, m64 */
        if (dst.getSize() == triton::size::dqword) {
          node = this->astCtxt->concat(
                   this->astCtxt->extract((triton::bitsize::dqword - 1), triton::bitsize::qword, op1), /* Destination[127..64] unchanged */
                   this->astCtxt->extract((triton::bitsize::qword - 1), 0, op2)                /* Destination[63..0] = Source */
                 );
        }

        /* m64, xmm */
        else {
          node = this->astCtxt->extract((triton::bitsize::qword - 1), 0, op2); /* Destination = Source[63..00] */
        }

        /* Create symbolic expression */
        auto expr = this->symbolicEngine->createSymbolicExpression(inst, node, dst, "MOVLPD operation");

        /* Spread taint */
        expr->isTainted = this->taintEngine->taintUnion(dst, src);

        /* Update the symbolic control flow */
        this->controlFlow_s(inst);
      }


      void x86Semantics::movlps_s(triton::arch::Instruction& inst) {
        auto& dst = inst.operands[0];
        auto& src = inst.operands[1];

        /* Create symbolic operands */
        auto op1 = this->symbolicEngine->getOperandAst(inst, dst);
        auto op2 = this->symbolicEngine->getOperandAst(inst, src);

        /* Create the semantics */
        triton::ast::SharedAbstractNode node = nullptr;

        /* xmm, m64 */
        if (dst.getSize() == triton::size::dqword) {
          node = this->astCtxt->concat(
                   this->astCtxt->extract((triton::bitsize::dqword - 1), triton::bitsize::qword, op1), /* Destination[127..64] unchanged */
                   this->astCtxt->extract((triton::bitsize::qword - 1), 0, op2)                /* Destination[63..0] = Source */
                 );
        }

        /* m64, xmm */
        else {
          node = this->astCtxt->extract((triton::bitsize::qword - 1), 0, op2); /* Destination = Source[63..00] */
        }

        /* Create symbolic expression */
        auto expr = this->symbolicEngine->createSymbolicExpression(inst, node, dst, "MOVLPS operation");

        /* Spread taint */
        expr->isTainted = this->taintEngine->taintUnion(dst, src);

        /* Update the symbolic control flow */
        this->controlFlow_s(inst);
      }


      void x86Semantics::movmskpd_s(triton::arch::Instruction& inst) {
        auto& dst = inst.operands[0];
        auto& src = inst.operands[1];

        /* Create symbolic operands */
        auto op2 = this->symbolicEngine->getOperandAst(inst, src);

        /* Create the semantics */
        auto node = this->astCtxt->zx(30,                       /* Destination[2..31] = 0        */
                      this->astCtxt->concat(
                        this->astCtxt->extract(127, 127, op2),  /* Destination[1] = Source[127]; */
                        this->astCtxt->extract(63, 63, op2)     /* Destination[0] = Source[63];  */
                      )
                    );

        /* Create symbolic expression */
        auto expr = this->symbolicEngine->createSymbolicExpression(inst, node, dst, "MOVMSKPD operation");

        /* Spread taint */
        expr->isTainted = this->taintEngine->taintAssignment(dst, src);

        /* Update the symbolic control flow */
        this->controlFlow_s(inst);
      }


      void x86Semantics::movmskps_s(triton::arch::Instruction& inst) {
        auto& dst = inst.operands[0];
        auto& src = inst.operands[1];

        /* Create symbolic operands */
        auto op2 = this->symbolicEngine->getOperandAst(inst, src);

        /* Create the semantics */
        std::vector<triton::ast::SharedAbstractNode> signs;
        signs.reserve(4);

        signs.push_back(this->astCtxt->extract(127, 127, op2)); /* Destination[3] = Source[127]; */
        signs.push_back(this->astCtxt->extract(95, 95,   op2)); /* Destination[2] = Source[95];  */
        signs.push_back(this->astCtxt->extract(63, 63,   op2)); /* Destination[1] = Source[63];  */
        signs.push_back(this->astCtxt->extract(31, 31,   op2)); /* Destination[0] = Source[31];  */

        auto node = this->astCtxt->zx(28, this->astCtxt->concat(signs));

        /* Create symbolic expression */
        auto expr = this->symbolicEngine->createSymbolicExpression(inst, node, dst, "MOVMSKPS operation");

        /* Spread taint */
        expr->isTainted = this->taintEngine->taintAssignment(dst, src);

        /* Update the symbolic control flow */
        this->controlFlow_s(inst);
      }


      void x86Semantics::movntdq_s(triton::arch::Instruction& inst) {
        auto& dst = inst.operands[0];
        auto& src = inst.operands[1];

        /* Create the semantics */
        auto node = this->symbolicEngine->getOperandAst(inst, src);

        /* Create symbolic expression */
        auto expr = this->symbolicEngine->createSymbolicExpression(inst, node, dst, "MOVNTDQ operation");

        /* Spread taint */
        expr->isTainted = this->taintEngine->taintAssignment(dst, src);

        /* Update the symbolic control flow */
        this->controlFlow_s(inst);
      }


      void x86Semantics::movnti_s(triton::arch::Instruction& inst) {
        auto& dst = inst.operands[0];
        auto& src = inst.operands[1];

        /* Create the semantics */
        auto node = this->symbolicEngine->getOperandAst(inst, src);

        /* Create symbolic expression */
        auto expr = this->symbolicEngine->createSymbolicExpression(inst, node, dst, "MOVNTI operation");

        /* Spread taint */
        expr->isTainted = this->taintEngine->taintAssignment(dst, src);

        /* Update the symbolic control flow */
        this->controlFlow_s(inst);
      }


      void x86Semantics::movntpd_s(triton::arch::Instruction& inst) {
        auto& dst = inst.operands[0];
        auto& src = inst.operands[1];

        /* Create the semantics */
        auto node = this->symbolicEngine->getOperandAst(inst, src);

        /* Create symbolic expression */
        auto expr = this->symbolicEngine->createSymbolicExpression(inst, node, dst, "MOVNTPD operation");

        /* Spread taint */
        expr->isTainted = this->taintEngine->taintAssignment(dst, src);

        /* Update the symbolic control flow */
        this->controlFlow_s(inst);
      }


      void x86Semantics::movntps_s(triton::arch::Instruction& inst) {
        auto& dst = inst.operands[0];
        auto& src = inst.operands[1];

        /* Create the semantics */
        auto node = this->symbolicEngine->getOperandAst(inst, src);

        /* Create symbolic expression */
        auto expr = this->symbolicEngine->createSymbolicExpression(inst, node, dst, "MOVNTPS operation");

        /* Spread taint */
        expr->isTainted = this->taintEngine->taintAssignment(dst, src);

        /* Update the symbolic control flow */
        this->controlFlow_s(inst);
      }


      void x86Semantics::movntq_s(triton::arch::Instruction& inst) {
        auto& dst = inst.operands[0];
        auto& src = inst.operands[1];

        /* Create the semantics */
        auto node = this->symbolicEngine->getOperandAst(inst, src);

        /* Create symbolic expression */
        auto expr = this->symbolicEngine->createSymbolicExpression(inst, node, dst, "MOVNTQ operation");

        /* Spread taint */
        expr->isTainted = this->taintEngine->taintAssignment(dst, src);

        /* Update the symbolic control flow */
        this->controlFlow_s(inst);
      }


      void x86Semantics::movshdup_s(triton::arch::Instruction& inst) {
        auto& dst = inst.operands[0];
        auto& src = inst.operands[1];

        auto op2 = this->symbolicEngine->getOperandAst(inst, src);

        /* Create the semantics */
        std::vector<triton::ast::SharedAbstractNode> bytes;
        bytes.reserve(4);

        bytes.push_back(this->astCtxt->extract(127, 96, op2));
        bytes.push_back(this->astCtxt->extract(127, 96, op2));
        bytes.push_back(this->astCtxt->extract(63, 32, op2));
        bytes.push_back(this->astCtxt->extract(63, 32, op2));

        auto node = this->astCtxt->concat(bytes);

        /* Create symbolic expression */
        auto expr = this->symbolicEngine->createSymbolicExpression(inst, node, dst, "MOVSHDUP operation");

        /* Spread taint */
        expr->isTainted = this->taintEngine->taintAssignment(dst, src);

        /* Update the symbolic control flow */
        this->controlFlow_s(inst);
      }


      void x86Semantics::movsldup_s(triton::arch::Instruction& inst) {
        auto& dst = inst.operands[0];
        auto& src = inst.operands[1];

        auto op2 = this->symbolicEngine->getOperandAst(inst, src);

        /* Create the semantics */
        std::vector<triton::ast::SharedAbstractNode> bytes;
        bytes.reserve(4);

        bytes.push_back(this->astCtxt->extract(95, 64, op2));
        bytes.push_back(this->astCtxt->extract(95, 64, op2));
        bytes.push_back(this->astCtxt->extract(31, 0, op2));
        bytes.push_back(this->astCtxt->extract(31, 0, op2));

        auto node = this->astCtxt->concat(bytes);

        /* Create symbolic expression */
        auto expr = this->symbolicEngine->createSymbolicExpression(inst, node, dst, "MOVSLDUP operation");

        /* Spread taint */
        expr->isTainted = this->taintEngine->taintAssignment(dst, src);

        /* Update the symbolic control flow */
        this->controlFlow_s(inst);
      }


      void x86Semantics::movq_s(triton::arch::Instruction& inst) {
        auto& dst = inst.operands[0];
        auto& src = inst.operands[1];

        auto op2 = this->symbolicEngine->getOperandAst(inst, src);

        /* Create the semantics */
        triton::ast::SharedAbstractNode node = nullptr;

        /* when operating on MMX technology registers and memory locations */
        if (dst.getBitSize() == triton::bitsize::qword && src.getBitSize() == triton::bitsize::qword) {
          node = op2;
        }

        /* when source and destination operands are XMM registers */
        else if (dst.getBitSize() == triton::bitsize::dqword && src.getBitSize() == triton::bitsize::dqword) {
          node = this->astCtxt->concat(
                  this->astCtxt->extract(triton::bitsize::dqword-1, triton::bitsize::qword, this->symbolicEngine->getOperandAst(inst, dst)),
                  this->astCtxt->extract(triton::bitsize::qword-1, 0, op2)
                 );
        }

        /* when source operand is XMM register and destination operand is memory location */
        else if (dst.getBitSize() < src.getBitSize()) {
          node = this->astCtxt->extract(triton::bitsize::qword-1, 0, op2);
        }

        /* when source operand is memory location and destination operand is XMM register */
        else if (dst.getBitSize() > src.getBitSize()) {
          node = this->astCtxt->zx(triton::bitsize::qword, op2);
        }

        /* Invalid operation */
        else {
          throw triton::exceptions::Semantics("x86Semantics::movq_s(): Invalid operation.");
        }

        /* Create symbolic expression */
        auto expr = this->symbolicEngine->createSymbolicExpression(inst, node, dst, "MOVQ operation");

        /* Update the x87 FPU Tag Word */
        if (dst.getBitSize() == triton::bitsize::qword && src.getBitSize() == triton::bitsize::qword) {
          this->updateFTW(inst, expr);
        }

        /* Spread taint */
        if (dst.getBitSize() == triton::bitsize::dqword && src.getBitSize() == triton::bitsize::dqword)
          expr->isTainted = this->taintEngine->taintUnion(dst, src);
        else
          expr->isTainted = this->taintEngine->taintAssignment(dst, src);

        /* Update the symbolic control flow */
        this->controlFlow_s(inst);
      }


      void x86Semantics::movq2dq_s(triton::arch::Instruction& inst) {
        auto& dst = inst.operands[0];
        auto& src = inst.operands[1];

        auto op2 = this->symbolicEngine->getOperandAst(inst, src);

        /* Create the semantics */
        auto node = this->astCtxt->zx(triton::bitsize::qword, op2);

        /* Create symbolic expression */
        auto expr = this->symbolicEngine->createSymbolicExpression(inst, node, dst, "MOVQ2DQ operation");

        /* TODO @fvrmatteo: the x87 FPU top-of-stack pointer is set to 0 and the x87 FPU tag word is set to all 0s [valid] */

        /* Spread taint */
        expr->isTainted = this->taintEngine->taintAssignment(dst, src);

        /* Update the symbolic control flow */
        this->controlFlow_s(inst);
      }


      void x86Semantics::movsb_s(triton::arch::Instruction& inst) {
        auto& dst    = inst.operands[0];
        auto& src    = inst.operands[1];
        auto  index1 = triton::arch::OperandWrapper(this->architecture->getParentRegister(ID_REG_X86_DI));
        auto  index2 = triton::arch::OperandWrapper(this->architecture->getParentRegister(ID_REG_X86_SI));
        auto  cx     = triton::arch::OperandWrapper(this->architecture->getParentRegister(ID_REG_X86_CX));
        auto  df     = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_DF));

        /* Check if there is a REP prefix and a counter to zero */
        if (inst.getPrefix() != triton::arch::x86::ID_PREFIX_INVALID && this->symbolicEngine->getOperandAst(cx)->evaluate().is_zero()) {
          this->controlFlow_s(inst);
          return;
        }

        /* Create symbolic operands */
        auto op1 = this->symbolicEngine->getOperandAst(inst, src);
        auto op2 = this->symbolicEngine->getOperandAst(inst, index1);
        auto op3 = this->symbolicEngine->getOperandAst(inst, index2);
        auto op4 = this->symbolicEngine->getOperandAst(inst, df);

        /* Create the semantics */
        auto node1 = op1;
        auto node2 = this->astCtxt->ite(
                       this->astCtxt->equal(op4, this->astCtxt->bvfalse()),
                       this->astCtxt->bvadd(op2, this->astCtxt->bv(triton::size::byte, index1.getBitSize())),
                       this->astCtxt->bvsub(op2, this->astCtxt->bv(triton::size::byte, index1.getBitSize()))
                     );
        auto node3 = this->astCtxt->ite(
                       this->astCtxt->equal(op4, this->astCtxt->bvfalse()),
                       this->astCtxt->bvadd(op3, this->astCtxt->bv(triton::size::byte, index2.getBitSize())),
                       this->astCtxt->bvsub(op3, this->astCtxt->bv(triton::size::byte, index2.getBitSize()))
                     );

        /* Create symbolic expression */
        auto expr1 = this->symbolicEngine->createSymbolicExpression(inst, node1, dst, "MOVSB operation");
        auto expr2 = this->symbolicEngine->createSymbolicExpression(inst, node2, index1, "Index (DI) operation");
        auto expr3 = this->symbolicEngine->createSymbolicExpression(inst, node3, index2, "Index (SI) operation");

        /* Spread taint */
        expr1->isTainted = this->taintEngine->taintAssignment(dst, src);
        expr2->isTainted = this->taintEngine->taintUnion(index1, index1);
        expr3->isTainted = this->taintEngine->taintUnion(index2, index2);

        /* Update the symbolic control flow */
        this->controlFlow_s(inst);
      }


      void x86Semantics::movsd_s(triton::arch::Instruction& inst) {
        auto& dst    = inst.operands[0];
        auto& src    = inst.operands[1];
        auto  index1 = triton::arch::OperandWrapper(this->architecture->getParentRegister(ID_REG_X86_DI));
        auto  index2 = triton::arch::OperandWrapper(this->architecture->getParentRegister(ID_REG_X86_SI));
        auto  cx     = triton::arch::OperandWrapper(this->architecture->getParentRegister(ID_REG_X86_CX));
        auto  df     = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_DF));

        /* Check if there is a REP prefix and a counter to zero */
        if (inst.getPrefix() != triton::arch::x86::ID_PREFIX_INVALID && this->symbolicEngine->getOperandAst(cx)->evaluate().is_zero()) {
          this->controlFlow_s(inst);
          return;
        }

        /*
         * F2 0F 10 /r MOVSD xmm1, xmm2
         * F2 0F 10 /r MOVSD xmm1, m64
         */
        if (dst.getBitSize() == triton::bitsize::dqword) {
          auto op1  = this->symbolicEngine->getOperandAst(inst, src);
          auto op2  = this->symbolicEngine->getOperandAst(dst);

          auto node = this->astCtxt->concat(
                        this->astCtxt->extract(127, 64, op2),
                        this->astCtxt->extract(63, 0, op1)
                      );

          auto expr = this->symbolicEngine->createSymbolicExpression(inst, node, dst, "MOVSD operation");
          expr->isTainted = this->taintEngine->taintAssignment(dst, src);
        }

        /*
         * F2 0F 11 /r MOVSD m64, xmm2
         */
        else if (dst.getBitSize() == triton::bitsize::qword && src.getBitSize() == triton::bitsize::dqword) {
          auto op1  = this->symbolicEngine->getOperandAst(inst, src);
          auto node = this->astCtxt->extract(63, 0, op1);
          auto expr = this->symbolicEngine->createSymbolicExpression(inst, node, dst, "MOVSD operation");
          expr->isTainted = this->taintEngine->taintAssignment(dst, src);
        }

        /* A5 MOVSD */
        else {
          /* Create symbolic operands */
          auto op1 = this->symbolicEngine->getOperandAst(inst, src);
          auto op2 = this->symbolicEngine->getOperandAst(inst, index1);
          auto op3 = this->symbolicEngine->getOperandAst(inst, index2);
          auto op4 = this->symbolicEngine->getOperandAst(inst, df);

          /* Create the semantics */
          auto node1 = op1;
          auto node2 = this->astCtxt->ite(
                         this->astCtxt->equal(op4, this->astCtxt->bvfalse()),
                         this->astCtxt->bvadd(op2, this->astCtxt->bv(triton::size::dword, index1.getBitSize())),
                         this->astCtxt->bvsub(op2, this->astCtxt->bv(triton::size::dword, index1.getBitSize()))
                       );
          auto node3 = this->astCtxt->ite(
                         this->astCtxt->equal(op4, this->astCtxt->bvfalse()),
                         this->astCtxt->bvadd(op3, this->astCtxt->bv(triton::size::dword, index2.getBitSize())),
                         this->astCtxt->bvsub(op3, this->astCtxt->bv(triton::size::dword, index2.getBitSize()))
                       );

          /* Create symbolic expression */
          auto expr1 = this->symbolicEngine->createSymbolicExpression(inst, node1, dst, "MOVSD operation");
          auto expr2 = this->symbolicEngine->createSymbolicExpression(inst, node2, index1, "Index (DI) operation");
          auto expr3 = this->symbolicEngine->createSymbolicExpression(inst, node3, index2, "Index (SI) operation");

          /* Spread taint */
          expr1->isTainted = this->taintEngine->taintAssignment(dst, src);
          expr2->isTainted = this->taintEngine->taintUnion(index1, index1);
          expr3->isTainted = this->taintEngine->taintUnion(index2, index2);
        }

        /* Update the symbolic control flow */
        this->controlFlow_s(inst);
      }


      void x86Semantics::movupd_s(triton::arch::Instruction& inst) {
        auto& dst = inst.operands[0];
        auto& src = inst.operands[1];

        /* Create the semantics */
        auto node = this->symbolicEngine->getOperandAst(inst, src);

        /* Create symbolic expression */
        auto expr = this->symbolicEngine->createSymbolicExpression(inst, node, dst, "MOVUPD operation");

        /* Spread taint */
        expr->isTainted = this->taintEngine->taintAssignment(dst, src);

        /* Update the symbolic control flow */
        this->controlFlow_s(inst);
      }


      void x86Semantics::movups_s(triton::arch::Instruction& inst) {
        auto& dst = inst.operands[0];
        auto& src = inst.operands[1];

        /* Create the semantics */
        auto node = this->symbolicEngine->getOperandAst(inst, src);

        /* Create symbolic expression */
        auto expr = this->symbolicEngine->createSymbolicExpression(inst, node, dst, "MOVUPS operation");

        /* Spread taint */
        expr->isTainted = this->taintEngine->taintAssignment(dst, src);

        /* Update the symbolic control flow */
        this->controlFlow_s(inst);
      }


      void x86Semantics::movss_s(triton::arch::Instruction& inst) {
        auto& dst = inst.operands[0];
        auto& src = inst.operands[1];

        /* Create symbolic operands */
        auto op = this->symbolicEngine->getOperandAst(inst, src);

        /* Create the semantics */
        auto node = op;
        if (src.getType() == OP_REG) {
          node = this->astCtxt->extract(triton::bitsize::dword - 1, 0, node);
          if (dst.getType() == OP_REG) {
            auto op1 = this->symbolicEngine->getOperandAst(inst, dst);
            auto upper = this->astCtxt->extract(triton::bitsize::dqword - 1, triton::bitsize::dword, op1);
            node = this->astCtxt->concat(upper, node);
          }
        }

        /* Create symbolic expression */
        auto expr = this->symbolicEngine->createSymbolicExpression(inst, node, dst, "MOVSS operation");

        /* Spread taint */
        expr->isTainted = this->taintEngine->taintAssignment(dst, src);

        /* Update the symbolic control flow */
        this->controlFlow_s(inst);
      }


      void x86Semantics::movsq_s(triton::arch::Instruction& inst) {
        auto& dst    = inst.operands[0];
        auto& src    = inst.operands[1];
        auto  index1 = triton::arch::OperandWrapper(this->architecture->getParentRegister(ID_REG_X86_DI));
        auto  index2 = triton::arch::OperandWrapper(this->architecture->getParentRegister(ID_REG_X86_SI));
        auto  cx     = triton::arch::OperandWrapper(this->architecture->getParentRegister(ID_REG_X86_CX));
        auto  df     = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_DF));

        /* Check if there is a REP prefix and a counter to zero */
        if (inst.getPrefix() != triton::arch::x86::ID_PREFIX_INVALID && this->symbolicEngine->getOperandAst(cx)->evaluate().is_zero()) {
          this->controlFlow_s(inst);
          return;
        }

        /* Create symbolic operands */
        auto op1 = this->symbolicEngine->getOperandAst(inst, src);
        auto op2 = this->symbolicEngine->getOperandAst(inst, index1);
        auto op3 = this->symbolicEngine->getOperandAst(inst, index2);
        auto op4 = this->symbolicEngine->getOperandAst(inst, df);

        /* Create the semantics */
        auto node1 = op1;
        auto node2 = this->astCtxt->ite(
                       this->astCtxt->equal(op4, this->astCtxt->bvfalse()),
                       this->astCtxt->bvadd(op2, this->astCtxt->bv(triton::size::qword, index1.getBitSize())),
                       this->astCtxt->bvsub(op2, this->astCtxt->bv(triton::size::qword, index1.getBitSize()))
                     );
        auto node3 = this->astCtxt->ite(
                       this->astCtxt->equal(op4, this->astCtxt->bvfalse()),
                       this->astCtxt->bvadd(op3, this->astCtxt->bv(triton::size::qword, index2.getBitSize())),
                       this->astCtxt->bvsub(op3, this->astCtxt->bv(triton::size::qword, index2.getBitSize()))
                     );

        /* Create symbolic expression */
        auto expr1 = this->symbolicEngine->createSymbolicExpression(inst, node1, dst, "MOVSQ operation");
        auto expr2 = this->symbolicEngine->createSymbolicExpression(inst, node2, index1, "Index (DI) operation");
        auto expr3 = this->symbolicEngine->createSymbolicExpression(inst, node3, index2, "Index (SI) operation");

        /* Spread taint */
        expr1->isTainted = this->taintEngine->taintAssignment(dst, src);
        expr2->isTainted = this->taintEngine->taintUnion(index1, index1);
        expr3->isTainted = this->taintEngine->taintUnion(index2, index2);

        /* Update the symbolic control flow */
        this->controlFlow_s(inst);
      }


      void x86Semantics::movsw_s(triton::arch::Instruction& inst) {
        auto& dst    = inst.operands[0];
        auto& src    = inst.operands[1];
        auto  index1 = triton::arch::OperandWrapper(this->architecture->getParentRegister(ID_REG_X86_DI));
        auto  index2 = triton::arch::OperandWrapper(this->architecture->getParentRegister(ID_REG_X86_SI));
        auto  cx     = triton::arch::OperandWrapper(this->architecture->getParentRegister(ID_REG_X86_CX));
        auto  df     = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_DF));

        /* Check if there is a REP prefix and a counter to zero */
        if (inst.getPrefix() != triton::arch::x86::ID_PREFIX_INVALID && this->symbolicEngine->getOperandAst(cx)->evaluate().is_zero()) {
          this->controlFlow_s(inst);
          return;
        }

        /* Create symbolic operands */
        auto op1 = this->symbolicEngine->getOperandAst(inst, src);
        auto op2 = this->symbolicEngine->getOperandAst(inst, index1);
        auto op3 = this->symbolicEngine->getOperandAst(inst, index2);
        auto op4 = this->symbolicEngine->getOperandAst(inst, df);

        /* Create the semantics */
        auto node1 = op1;
        auto node2 = this->astCtxt->ite(
                       this->astCtxt->equal(op4, this->astCtxt->bvfalse()),
                       this->astCtxt->bvadd(op2, this->astCtxt->bv(triton::size::word, index1.getBitSize())),
                       this->astCtxt->bvsub(op2, this->astCtxt->bv(triton::size::word, index1.getBitSize()))
                     );
        auto node3 = this->astCtxt->ite(
                       this->astCtxt->equal(op4, this->astCtxt->bvfalse()),
                       this->astCtxt->bvadd(op3, this->astCtxt->bv(triton::size::word, index2.getBitSize())),
                       this->astCtxt->bvsub(op3, this->astCtxt->bv(triton::size::word, index2.getBitSize()))
                     );

        /* Create symbolic expression */
        auto expr1 = this->symbolicEngine->createSymbolicExpression(inst, node1, dst, "MOVSW operation");
        auto expr2 = this->symbolicEngine->createSymbolicExpression(inst, node2, index1, "Index (DI) operation");
        auto expr3 = this->symbolicEngine->createSymbolicExpression(inst, node3, index2, "Index (SI) operation");

        /* Spread taint */
        expr1->isTainted = this->taintEngine->taintAssignment(dst, src);
        expr2->isTainted = this->taintEngine->taintUnion(index1, index1);
        expr3->isTainted = this->taintEngine->taintUnion(index2, index2);

        /* Update the symbolic control flow */
        this->controlFlow_s(inst);
      }


      void x86Semantics::movsx_s(triton::arch::Instruction& inst) {
        auto& dst = inst.operands[0];
        auto& src = inst.operands[1];

        /* Create symbolic operands */
        auto op1 = this->symbolicEngine->getOperandAst(inst, src);

        /* Create the semantics */
        auto node = this->astCtxt->sx(dst.getBitSize() - src.getBitSize(), op1);

        /* Create symbolic expression */
        auto expr = this->symbolicEngine->createSymbolicExpression(inst, node, dst, "MOVSX operation");

        /* Spread taint */
        expr->isTainted = this->taintEngine->taintAssignment(dst, src);

        /* Update the symbolic control flow */
        this->controlFlow_s(inst);
      }


      void x86Semantics::movsxd_s(triton::arch::Instruction& inst) {
        auto& dst = inst.operands[0];
        auto& src = inst.operands[1];

        /* Create symbolic operands */
        auto op1 = this->symbolicEngine->getOperandAst(inst, src);

        /* Create the semantics */
        auto node = this->astCtxt->sx(dst.getBitSize() - src.getBitSize(), op1);

        /* Create symbolic expression */
        auto expr = this->symbolicEngine->createSymbolicExpression(inst, node, dst, "MOVSXD operation");

        /* Spread taint */
        expr->isTainted = this->taintEngine->taintAssignment(dst, src);

        /* Update the symbolic control flow */
        this->controlFlow_s(inst);
      }


      void x86Semantics::movzx_s(triton::arch::Instruction& inst) {
        auto& dst = inst.operands[0];
        auto& src = inst.operands[1];

        /* Create symbolic operands */
        auto op1 = this->symbolicEngine->getOperandAst(inst, src);

        /* Create the semantics */
        auto node = this->astCtxt->zx(dst.getBitSize() - src.getBitSize(), op1);

        /* Create symbolic expression */
        auto expr = this->symbolicEngine->createSymbolicExpression(inst, node, dst, "MOVZX operation");

        /* Spread taint */
        expr->isTainted = this->taintEngine->taintAssignment(dst, src);

        /* Update the symbolic control flow */
        this->controlFlow_s(inst);
      }


      void x86Semantics::mul_s(triton::arch::Instruction& inst) {
        auto& src2 = inst.operands[0];

        switch (src2.getSize()) {

          /* AX = AL * r/m8 */
          case triton::size::byte: {
            auto dst  = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_AX));
            auto src1 = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_AL));
            /* Create symbolic operands */
            auto op1 = this->symbolicEngine->getOperandAst(inst, src1);
            auto op2 = this->symbolicEngine->getOperandAst(inst, src2);
            /* Create the semantics */
            auto node = this->astCtxt->bvmul(this->astCtxt->zx(triton::bitsize::byte, op1), this->astCtxt->zx(triton::bitsize::byte, op2));
            /* Create symbolic expression */
            auto expr = this->symbolicEngine->createSymbolicExpression(inst, node, dst, "MUL operation");
            /* Apply the taint */
            expr->isTainted = this->taintEngine->taintUnion(dst, src2);
            /* Update symbolic flags */
            auto ah = this->astCtxt->extract((triton::bitsize::word - 1), triton::bitsize::byte, node);
            this->cfMul_s(inst, expr, src2, ah);
            this->ofMul_s(inst, expr, src2, ah);
            break;
          }

          /* DX:AX = AX * r/m16 */
          case triton::size::word: {
            auto dst1 = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_AX));
            auto dst2 = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_DX));
            auto src1 = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_AX));
            /* Create symbolic operands */
            auto op1 = this->symbolicEngine->getOperandAst(inst, src1);
            auto op2 = this->symbolicEngine->getOperandAst(inst, src2);
            /* Create symbolic expression for ax */
            auto ax    = this->astCtxt->bvmul(op1, op2);
            auto expr1 = this->symbolicEngine->createSymbolicExpression(inst, ax, dst1, "MUL operation");
            /* Apply the taint */
            expr1->isTainted = this->taintEngine->taintUnion(dst1, src2);
            /* Create symbolic expression for dx */
            auto node  = this->astCtxt->bvmul(this->astCtxt->zx(triton::bitsize::word, op1), this->astCtxt->zx(triton::bitsize::word, op2));
            auto dx    = this->astCtxt->extract((triton::bitsize::dword - 1), triton::bitsize::word, node);
            auto expr2 = this->symbolicEngine->createSymbolicExpression(inst, dx, dst2, "MUL operation");
            /* Apply the taint */
            expr2->isTainted = this->taintEngine->taintUnion(dst2, src2);
            expr2->isTainted = this->taintEngine->taintUnion(dst2, src1);
            /* Update symbolic flags */
            this->cfMul_s(inst, expr2, src2, dx);
            this->ofMul_s(inst, expr2, src2, dx);
            break;
          }

          /* EDX:EAX = EAX * r/m32 */
          case triton::size::dword: {
            auto dst1 = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_EAX));
            auto dst2 = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_EDX));
            auto src1 = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_EAX));
            /* Create symbolic operands */
            auto op1 = this->symbolicEngine->getOperandAst(inst, src1);
            auto op2 = this->symbolicEngine->getOperandAst(inst, src2);
            /* Create symbolic expression for eax */
            auto eax   = this->astCtxt->bvmul(op1, op2);
            auto expr1 = this->symbolicEngine->createSymbolicExpression(inst, eax, dst1, "MUL operation");
            /* Apply the taint */
            expr1->isTainted = this->taintEngine->taintUnion(dst1, src2);
            /* Create symbolic expression for edx */
            auto node  = this->astCtxt->bvmul(this->astCtxt->zx(triton::bitsize::dword, op1), this->astCtxt->zx(triton::bitsize::dword, op2));
            auto edx   = this->astCtxt->extract((triton::bitsize::qword - 1), triton::bitsize::dword, node);
            auto expr2 = this->symbolicEngine->createSymbolicExpression(inst, edx, dst2, "MUL operation");
            /* Apply the taint */
            expr2->isTainted = this->taintEngine->taintUnion(dst2, src2);
            expr2->isTainted = this->taintEngine->taintUnion(dst2, src1);
            /* Update symbolic flags */
            this->cfMul_s(inst, expr2, src2, edx);
            this->ofMul_s(inst, expr2, src2, edx);
            break;
          }

          /* RDX:RAX = RAX * r/m64 */
          case triton::size::qword: {
            auto dst1 = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_RAX));
            auto dst2 = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_RDX));
            auto src1 = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_RAX));
            /* Create symbolic operands */
            auto op1 = this->symbolicEngine->getOperandAst(inst, src1);
            auto op2 = this->symbolicEngine->getOperandAst(inst, src2);
            /* Create the semantics */
            /* Create symbolic expression for eax */
            auto rax = this->astCtxt->bvmul(op1, op2);
            auto expr1 = this->symbolicEngine->createSymbolicExpression(inst, rax, dst1, "MUL operation");
            /* Apply the taint */
            expr1->isTainted = this->taintEngine->taintUnion(dst1, src2);
            /* Create symbolic expression for rdx */
            auto node = this->astCtxt->bvmul(this->astCtxt->zx(triton::bitsize::qword, op1), this->astCtxt->zx(triton::bitsize::qword, op2));
            auto rdx = this->astCtxt->extract((triton::bitsize::dqword - 1), triton::bitsize::qword, node);
            auto expr2 = this->symbolicEngine->createSymbolicExpression(inst, rdx, dst2, "MUL operation");
            /* Apply the taint */
            expr2->isTainted = this->taintEngine->taintUnion(dst2, src2);
            expr2->isTainted = this->taintEngine->taintUnion(dst2, src1);
            /* Update symbolic flags */
            this->cfMul_s(inst, expr2, src2, rdx);
            this->ofMul_s(inst, expr2, src2, rdx);
            break;
          }

        }

        /* Tag undefined flags */
        this->undefined_s(inst, this->architecture->getRegister(ID_REG_X86_AF));
        this->undefined_s(inst, this->architecture->getRegister(ID_REG_X86_PF));
        this->undefined_s(inst, this->architecture->getRegister(ID_REG_X86_SF));
        this->undefined_s(inst, this->architecture->getRegister(ID_REG_X86_ZF));

        /* Update the symbolic control flow */
        this->controlFlow_s(inst);
      }


      void x86Semantics::mulx_s(triton::arch::Instruction& inst) {
        switch (inst.operands[0].getSize()) {

          /* r32a, r32b, r/m32 */
          case triton::size::dword: {
            auto& dst1 = inst.operands[0];
            auto& dst2 = inst.operands[1];
            auto  src1 = inst.operands[2];
            auto  src2 = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_EDX));

            /* Create symbolic operands */
            auto op1 = this->symbolicEngine->getOperandAst(inst, src1);
            auto op2 = this->symbolicEngine->getOperandAst(inst, src2);

            /* Create the semantics */
            auto node  = this->astCtxt->bvmul(this->astCtxt->zx(triton::bitsize::dword, op1), this->astCtxt->zx(triton::bitsize::dword, op2));
            auto node1 = this->astCtxt->bvmul(op1, op2);
            auto node2 = this->astCtxt->extract((triton::bitsize::qword - 1), triton::bitsize::dword, node);

            /* Create symbolic expression */
            auto expr1 = this->symbolicEngine->createSymbolicExpression(inst, node1, dst2, "MULX operation");
            auto expr2 = this->symbolicEngine->createSymbolicExpression(inst, node2, dst1, "MULX operation");

            /* Apply the taint */
            expr1->isTainted = this->taintEngine->taintUnion(dst2, src1);
            expr1->isTainted = this->taintEngine->taintUnion(dst2, src2);

            expr2->isTainted = this->taintEngine->taintUnion(dst1, src1);
            expr2->isTainted = this->taintEngine->taintUnion(dst1, src2);
            break;
          }

          /* r64a, r64b, r/m64 */
          case triton::size::qword: {
            auto& dst1 = inst.operands[0];
            auto& dst2 = inst.operands[1];
            auto  src1 = inst.operands[2];
            auto  src2 = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_RDX));

            /* Create symbolic operands */
            auto op1 = this->symbolicEngine->getOperandAst(inst, src1);
            auto op2 = this->symbolicEngine->getOperandAst(inst, src2);

            /* Create the semantics */
            auto node  = this->astCtxt->bvmul(this->astCtxt->zx(triton::bitsize::qword, op1), this->astCtxt->zx(triton::bitsize::qword, op2));
            auto node1 = this->astCtxt->bvmul(op1, op2);
            auto node2 = this->astCtxt->extract((triton::bitsize::dqword - 1), triton::bitsize::qword, node);

            /* Create symbolic expression for eax */
            auto expr1 = this->symbolicEngine->createSymbolicExpression(inst, node1, dst2, "MULX operation");
            auto expr2 = this->symbolicEngine->createSymbolicExpression(inst, node2, dst1, "MULX operation");

            /* Apply the taint */
            expr1->isTainted = this->taintEngine->taintUnion(dst2, src1);
            expr1->isTainted = this->taintEngine->taintUnion(dst2, src2);

            expr2->isTainted = this->taintEngine->taintUnion(dst1, src1);
            expr2->isTainted = this->taintEngine->taintUnion(dst1, src2);
            break;
          }

        }

        /* Update the symbolic control flow */
        this->controlFlow_s(inst);
      }


      void x86Semantics::neg_s(triton::arch::Instruction& inst) {
        auto& src = inst.operands[0];

        /* Create symbolic operands */
        auto op1 = this->symbolicEngine->getOperandAst(inst, src);

        /* Create the semantics */
        auto node = this->astCtxt->bvneg(op1);

        /* Create symbolic expression */
        auto expr = this->symbolicEngine->createSymbolicExpression(inst, node, src, "NEG operation");

        /* Apply the taint */
        expr->isTainted = this->taintEngine->taintUnion(src, src);

        /* Update symbolic flags */
        this->afNeg_s(inst, expr, src, op1);
        this->cfNeg_s(inst, expr, src, op1);
        this->ofNeg_s(inst, expr, src, op1);
        this->pf_s(inst, expr, src);
        this->sf_s(inst, expr, src);
        this->zf_s(inst, expr, src);

        /* Update the symbolic control flow */
        this->controlFlow_s(inst);
      }


      void x86Semantics::nop_s(triton::arch::Instruction& inst) {
        /* Update the symbolic control flow */
        this->controlFlow_s(inst);
      }


      void x86Semantics::not_s(triton::arch::Instruction& inst) {
        auto& src = inst.operands[0];

        /* Create symbolic operands */
        auto op1 = this->symbolicEngine->getOperandAst(inst, src);

        /* Create the semantics */
        auto node = this->astCtxt->bvnot(op1);

        /* Create symbolic expression */
        auto expr = this->symbolicEngine->createSymbolicExpression(inst, node, src, "NOT operation");

        /* Apply the taint */
        expr->isTainted = this->taintEngine->taintUnion(src, src);

        /* Update the symbolic control flow */
        this->controlFlow_s(inst);
      }


      void x86Semantics::or_s(triton::arch::Instruction& inst) {
        auto& dst = inst.operands[0];
        auto& src = inst.operands[1];

        /* Create symbolic operands */
        auto op1 = this->symbolicEngine->getOperandAst(inst, dst);
        auto op2 = this->symbolicEngine->getOperandAst(inst, src);

        /* Create the semantics */
        auto node = this->astCtxt->bvor(op1, op2);

        /* Create symbolic expression */
        auto expr = this->symbolicEngine->createSymbolicExpression(inst, node, dst, "OR operation");

        /* Apply the taint */
        expr->isTainted = this->taintEngine->taintUnion(dst, src);

        /* Update symbolic flags */
        this->clearFlag_s(inst, this->architecture->getRegister(ID_REG_X86_CF), "Clears carry flag");
        this->clearFlag_s(inst, this->architecture->getRegister(ID_REG_X86_OF), "Clears overflow flag");
        this->pf_s(inst, expr, dst);
        this->sf_s(inst, expr, dst);
        this->zf_s(inst, expr, dst);

        /* Tag undefined flags */
        this->undefined_s(inst, this->architecture->getRegister(ID_REG_X86_AF));

        /* Update the symbolic control flow */
        this->controlFlow_s(inst);
      }


      void x86Semantics::orpd_s(triton::arch::Instruction& inst) {
        auto& dst = inst.operands[0];
        auto& src = inst.operands[1];

        /* Create symbolic operands */
        auto op1 = this->symbolicEngine->getOperandAst(inst, dst);
        auto op2 = this->symbolicEngine->getOperandAst(inst, src);

        /* Create the semantics */
        auto node = this->astCtxt->bvor(op1, op2);

        /* Create symbolic expression */
        auto expr = this->symbolicEngine->createSymbolicExpression(inst, node, dst, "ORPD operation");

        /* Apply the taint */
        expr->isTainted = this->taintEngine->taintUnion(dst, src);

        /* Update the symbolic control flow */
        this->controlFlow_s(inst);
      }


      void x86Semantics::orps_s(triton::arch::Instruction& inst) {
        auto& dst = inst.operands[0];
        auto& src = inst.operands[1];

        /* Create symbolic operands */
        auto op1 = this->symbolicEngine->getOperandAst(inst, dst);
        auto op2 = this->symbolicEngine->getOperandAst(inst, src);

        /* Create the semantics */
        auto node = this->astCtxt->bvor(op1, op2);

        /* Create symbolic expression */
        auto expr = this->symbolicEngine->createSymbolicExpression(inst, node, dst, "ORPS operation");

        /* Apply the taint */
        expr->isTainted = this->taintEngine->taintUnion(dst, src);

        /* Update the symbolic control flow */
        this->controlFlow_s(inst);
      }


      void x86Semantics::packuswb_s(triton::arch::Instruction& inst) {
        auto& dst = inst.operands[0];
        auto& src = inst.operands[1];

        /* Create symbolic operands */
        auto op1 = this->symbolicEngine->getOperandAst(inst, dst);
        auto op2 = this->symbolicEngine->getOperandAst(inst, src);

        /* Create the semantics */
        std::vector<triton::ast::SharedAbstractNode> pck;
        pck.reserve(dst.getSize());

        std::vector<triton::ast::SharedAbstractNode> ops{op2, op1};
        for (triton::uint32 i = 0; i < ops.size(); i++) {
          for (triton::uint32 index = 0; index < dst.getSize() / triton::size::word; index++) {
            uint32 high = (dst.getBitSize() - 1) - (index * triton::bitsize::word);
            uint32 low  = (dst.getBitSize() - triton::bitsize::word) - (index * triton::bitsize::word);
            auto signed_word = this->astCtxt->extract(high, low, ops[i]);
            pck.push_back(this->astCtxt->ite(
                           this->astCtxt->bvsge(signed_word, this->astCtxt->bv(0xff, triton::bitsize::word)),
                           this->astCtxt->bv(0xff, triton::bitsize::byte),
                           this->astCtxt->ite(
                             this->astCtxt->bvsle(signed_word, this->astCtxt->bv(0x00, triton::bitsize::word)),
                             this->astCtxt->bv(0x00, triton::bitsize::byte),
                             this->astCtxt->extract(triton::bitsize::byte - 1, 0, signed_word)))
                         );
          }
        }

        auto node = this->astCtxt->concat(pck);

        /* Create symbolic expression */
        auto expr = this->symbolicEngine->createSymbolicExpression(inst, node, dst, "PACKUSWB operation");

        /* Apply the taint */
        expr->isTainted = this->taintEngine->taintUnion(dst, src);

        /* Update the symbolic control flow */
        this->controlFlow_s(inst);
      }


      void x86Semantics::packssdw_s(triton::arch::Instruction& inst) {
        auto& dst = inst.operands[0];
        auto& src = inst.operands[1];

        /* Create symbolic operands */
        auto op1 = this->symbolicEngine->getOperandAst(inst, dst);
        auto op2 = this->symbolicEngine->getOperandAst(inst, src);

        /* Create the semantics */
        std::vector<triton::ast::SharedAbstractNode> pck;
        pck.reserve(dst.getSize() / triton::size::word);

        std::vector<triton::ast::SharedAbstractNode> ops{op2, op1};

          for (triton::uint32 idx = 0; idx < ops.size(); ++idx) {
            for (triton::uint32 i = 0; i < dst.getSize() / triton::size::dword; ++i) {
              uint32 high = (dst.getBitSize() - 1) - (i * triton::bitsize::dword);
              uint32 low = (dst.getBitSize() - triton::bitsize::dword) - (i * triton::bitsize::dword);
              auto signed_dword = this->astCtxt->extract(high, low, ops[idx]);
              pck.push_back(this->astCtxt->ite(
                      this->astCtxt->bvsge(signed_dword, this->astCtxt->bv(0x7fff, triton::bitsize::dword)),
                      this->astCtxt->bv(0x7fff, triton::bitsize::word),
                      this->astCtxt->ite(
                              this->astCtxt->bvsle(signed_dword, this->astCtxt->bv(0xffff8000, triton::bitsize::dword)),
                              this->astCtxt->bv(0x8000, triton::bitsize::word),
                              this->astCtxt->extract(triton::bitsize::word - 1, 0, signed_dword)))
              );
            }
          }

        auto node = this->astCtxt->concat(pck);

        /* Create symbolic expression */
        auto expr = this->symbolicEngine->createSymbolicExpression(inst, node, dst, "PACKSSDW operation");

        /* Apply the taint */
        expr->isTainted = this->taintEngine->taintUnion(dst, src);

        /* Update the symbolic control flow */
        this->controlFlow_s(inst);
      }


      void x86Semantics::packsswb_s(triton::arch::Instruction& inst) {
        auto& dst = inst.operands[0];
        auto& src = inst.operands[1];

        /* Create symbolic operands */
        auto op1 = this->symbolicEngine->getOperandAst(inst, dst);
        auto op2 = this->symbolicEngine->getOperandAst(inst, src);

        /* Create the semantics */
        std::vector<triton::ast::SharedAbstractNode> pck;
        pck.reserve(dst.getSize());

        std::vector<triton::ast::SharedAbstractNode> ops{op2, op1};
        for (triton::uint32 i = 0; i < ops.size(); i++) {
          for (triton::uint32 index = 0; index < dst.getSize() / triton::size::word; index++) {
            uint32 high = (dst.getBitSize() - 1) - (index * triton::bitsize::word);
            uint32 low  = (dst.getBitSize() - triton::bitsize::word) - (index * triton::bitsize::word);
            auto signed_word = this->astCtxt->extract(high, low, ops[i]);
            pck.push_back(this->astCtxt->ite(
                           this->astCtxt->bvsge(signed_word, this->astCtxt->bv(0x007f, triton::bitsize::word)),
                           this->astCtxt->bv(0x7f, triton::bitsize::byte),
                           this->astCtxt->ite(
                             this->astCtxt->bvsle(signed_word, this->astCtxt->bv(0xff80, triton::bitsize::word)),
                             this->astCtxt->bv(0x80, triton::bitsize::byte),
                             this->astCtxt->extract(triton::bitsize::byte - 1, 0, signed_word)))
                         );
          }
        }

        auto node = this->astCtxt->concat(pck);

        /* Create symbolic expression */
        auto expr = this->symbolicEngine->createSymbolicExpression(inst, node, dst, "PACKSSWB operation");

        /* Apply the taint */
        expr->isTainted = this->taintEngine->taintUnion(dst, src);

        /* Update the symbolic control flow */
        this->controlFlow_s(inst);
      }


      void x86Semantics::paddb_s(triton::arch::Instruction& inst) {
        auto& dst = inst.operands[0];
        auto& src = inst.operands[1];

        /* Create symbolic operands */
        auto op1 = this->symbolicEngine->getOperandAst(inst, dst);
        auto op2 = this->symbolicEngine->getOperandAst(inst, src);

        /* Create the semantics */
        std::vector<triton::ast::SharedAbstractNode> packed;
        packed.reserve(16);

        switch (dst.getBitSize()) {

          /* XMM */
          case triton::bitsize::dqword:
            packed.push_back(this->astCtxt->bvadd(this->astCtxt->extract(127, 120, op1), this->astCtxt->extract(127, 120, op2)));
            packed.push_back(this->astCtxt->bvadd(this->astCtxt->extract(119, 112, op1), this->astCtxt->extract(119, 112, op2)));
            packed.push_back(this->astCtxt->bvadd(this->astCtxt->extract(111, 104, op1), this->astCtxt->extract(111, 104, op2)));
            packed.push_back(this->astCtxt->bvadd(this->astCtxt->extract(103, 96,  op1), this->astCtxt->extract(103, 96,  op2)));
            packed.push_back(this->astCtxt->bvadd(this->astCtxt->extract(95,  88,  op1), this->astCtxt->extract(95,  88,  op2)));
            packed.push_back(this->astCtxt->bvadd(this->astCtxt->extract(87,  80,  op1), this->astCtxt->extract(87,  80,  op2)));
            packed.push_back(this->astCtxt->bvadd(this->astCtxt->extract(79,  72,  op1), this->astCtxt->extract(79,  72,  op2)));
            packed.push_back(this->astCtxt->bvadd(this->astCtxt->extract(71,  64,  op1), this->astCtxt->extract(71,  64,  op2)));

          /* MMX */
          case triton::bitsize::qword:
            packed.push_back(this->astCtxt->bvadd(this->astCtxt->extract(63,  56,  op1), this->astCtxt->extract(63,  56,  op2)));
            packed.push_back(this->astCtxt->bvadd(this->astCtxt->extract(55,  48,  op1), this->astCtxt->extract(55,  48,  op2)));
            packed.push_back(this->astCtxt->bvadd(this->astCtxt->extract(47,  40,  op1), this->astCtxt->extract(47,  40,  op2)));
            packed.push_back(this->astCtxt->bvadd(this->astCtxt->extract(39,  32,  op1), this->astCtxt->extract(39,  32,  op2)));
            packed.push_back(this->astCtxt->bvadd(this->astCtxt->extract(31,  24,  op1), this->astCtxt->extract(31,  24,  op2)));
            packed.push_back(this->astCtxt->bvadd(this->astCtxt->extract(23,  16,  op1), this->astCtxt->extract(23,  16,  op2)));
            packed.push_back(this->astCtxt->bvadd(this->astCtxt->extract(15,  8,   op1), this->astCtxt->extract(15,  8,   op2)));
            packed.push_back(this->astCtxt->bvadd(this->astCtxt->extract(7,   0,   op1), this->astCtxt->extract(7,   0,   op2)));
            break;

          default:
            throw triton::exceptions::Semantics("x86Semantics::paddb_s(): Invalid operand size.");

        }

        auto node = this->astCtxt->concat(packed);

        /* Create symbolic expression */
        auto expr = this->symbolicEngine->createSymbolicExpression(inst, node, dst, "PADDB operation");

        /* Update the x87 FPU Tag Word */
        if (dst.getBitSize() == triton::bitsize::qword) {
          this->updateFTW(inst, expr);
        }

        /* Spread taint */
        expr->isTainted = this->taintEngine->taintUnion(dst, src);

        /* Update the symbolic control flow */
        this->controlFlow_s(inst);
      }


      void x86Semantics::paddd_s(triton::arch::Instruction& inst) {
        auto& dst = inst.operands[0];
        auto& src = inst.operands[1];

        /* Create symbolic operands */
        auto op1 = this->symbolicEngine->getOperandAst(inst, dst);
        auto op2 = this->symbolicEngine->getOperandAst(inst, src);

        /* Create the semantics */
        std::vector<triton::ast::SharedAbstractNode> packed;
        packed.reserve(4);

        switch (dst.getBitSize()) {

          /* XMM */
          case triton::bitsize::dqword:
            packed.push_back(this->astCtxt->bvadd(this->astCtxt->extract(127, 96, op1), this->astCtxt->extract(127, 96, op2)));
            packed.push_back(this->astCtxt->bvadd(this->astCtxt->extract(95,  64, op1), this->astCtxt->extract(95,  64, op2)));

          /* MMX */
          case triton::bitsize::qword:
            packed.push_back(this->astCtxt->bvadd(this->astCtxt->extract(63,  32, op1), this->astCtxt->extract(63,  32, op2)));
            packed.push_back(this->astCtxt->bvadd(this->astCtxt->extract(31,  0,  op1), this->astCtxt->extract(31,  0,  op2)));
            break;

          default:
            throw triton::exceptions::Semantics("x86Semantics::paddd_s(): Invalid operand size.");

        }

        auto node = this->astCtxt->concat(packed);

        /* Create symbolic expression */
        auto expr = this->symbolicEngine->createSymbolicExpression(inst, node, dst, "PADDD operation");

        /* Update the x87 FPU Tag Word */
        if (dst.getBitSize() == triton::bitsize::qword) {
          this->updateFTW(inst, expr);
        }

        /* Spread taint */
        expr->isTainted = this->taintEngine->taintUnion(dst, src);

        /* Update the symbolic control flow */
        this->controlFlow_s(inst);
      }


      void x86Semantics::paddq_s(triton::arch::Instruction& inst) {
        auto& dst = inst.operands[0];
        auto& src = inst.operands[1];

        /* Create symbolic operands */
        auto op1 = this->symbolicEngine->getOperandAst(inst, dst);
        auto op2 = this->symbolicEngine->getOperandAst(inst, src);

        /* Create the semantics */
        std::vector<triton::ast::SharedAbstractNode> packed;
        packed.reserve(2);

        switch (dst.getBitSize()) {

          /* XMM */
          case triton::bitsize::dqword:
            packed.push_back(this->astCtxt->bvadd(this->astCtxt->extract(127, 64, op1), this->astCtxt->extract(127, 64, op2)));

          /* MMX */
          case triton::bitsize::qword:
            packed.push_back(this->astCtxt->bvadd(this->astCtxt->extract(63,  0,  op1), this->astCtxt->extract(63,  0,  op2)));
            break;

          default:
            throw triton::exceptions::Semantics("x86Semantics::paddq_s(): Invalid operand size.");

        }

        auto node = this->astCtxt->concat(packed);

        /* Create symbolic expression */
        auto expr = this->symbolicEngine->createSymbolicExpression(inst, node, dst, "PADDQ operation");

        /* Update the x87 FPU Tag Word */
        if (dst.getBitSize() == triton::bitsize::qword) {
          this->updateFTW(inst, expr);
        }

        /* Spread taint */
        expr->isTainted = this->taintEngine->taintUnion(dst, src);

        /* Update the symbolic control flow */
        this->controlFlow_s(inst);
      }


      void x86Semantics::paddw_s(triton::arch::Instruction& inst) {
        auto& dst = inst.operands[0];
        auto& src = inst.operands[1];

        /* Create symbolic operands */
        auto op1 = this->symbolicEngine->getOperandAst(inst, dst);
        auto op2 = this->symbolicEngine->getOperandAst(inst, src);

        /* Create the semantics */
        std::vector<triton::ast::SharedAbstractNode> packed;
        packed.reserve(8);

        switch (dst.getBitSize()) {

          /* XMM */
          case triton::bitsize::dqword:
            packed.push_back(this->astCtxt->bvadd(this->astCtxt->extract(127, 112, op1), this->astCtxt->extract(127, 112, op2)));
            packed.push_back(this->astCtxt->bvadd(this->astCtxt->extract(111, 96,  op1), this->astCtxt->extract(111, 96,  op2)));
            packed.push_back(this->astCtxt->bvadd(this->astCtxt->extract(95,  80,  op1), this->astCtxt->extract(95,  80,  op2)));
            packed.push_back(this->astCtxt->bvadd(this->astCtxt->extract(79,  64,  op1), this->astCtxt->extract(79,  64,  op2)));

          /* MMX */
          case triton::bitsize::qword:
            packed.push_back(this->astCtxt->bvadd(this->astCtxt->extract(63,  48,  op1), this->astCtxt->extract(63,  48,  op2)));
            packed.push_back(this->astCtxt->bvadd(this->astCtxt->extract(47,  32,  op1), this->astCtxt->extract(47,  32,  op2)));
            packed.push_back(this->astCtxt->bvadd(this->astCtxt->extract(31,  16,  op1), this->astCtxt->extract(31,  16,  op2)));
            packed.push_back(this->astCtxt->bvadd(this->astCtxt->extract(15,  0,   op1), this->astCtxt->extract(15,  0,   op2)));
            break;

          default:
            throw triton::exceptions::Semantics("x86Semantics::paddw_s(): Invalid operand size.");

        }

        auto node = this->astCtxt->concat(packed);

        /* Create symbolic expression */
        auto expr = this->symbolicEngine->createSymbolicExpression(inst, node, dst, "PADDW operation");

        /* Update the x87 FPU Tag Word */
        if (dst.getBitSize() == triton::bitsize::qword) {
          this->updateFTW(inst, expr);
        }

        /* Spread taint */
        expr->isTainted = this->taintEngine->taintUnion(dst, src);

        /* Update the symbolic control flow */
        this->controlFlow_s(inst);
      }


      void x86Semantics::palignr_s(triton::arch::Instruction& inst) {
        auto& dst = inst.operands[0];
        auto& src1 = inst.operands[1];
        auto& src2 = inst.operands[2];

        /* Create symbolic operands */
        auto size = 2 * dst.getBitSize();
        auto op1 = this->symbolicEngine->getOperandAst(inst, dst);
        auto op2 = this->symbolicEngine->getOperandAst(inst, src1);
        auto op3 = this->astCtxt->zx(size - src2.getBitSize(), this->symbolicEngine->getOperandAst(inst, src2));

        /* Create the semantics */
        auto node = this->astCtxt->extract(
                      dst.getBitSize() - 1, 0,
                      this->astCtxt->bvlshr(
                        this->astCtxt->concat(op1, op2),
                        this->astCtxt->bvmul(
                          this->astCtxt->ite(
                            this->astCtxt->bvuge(op3, this->astCtxt->bv(2 * dst.getSize(), size)),
                            this->astCtxt->bv(2 * dst.getSize(), size),
                            op3),
                          this->astCtxt->bv(triton::bitsize::byte, size)
                        )));

        /* Create symbolic expression */
        auto expr = this->symbolicEngine->createSymbolicExpression(inst, node, dst, "PALIGNR operation");

        /* Spread taint */
        expr->isTainted = this->taintEngine->taintUnion(dst, src1);

        /* Update the symbolic control flow */
        this->controlFlow_s(inst);
      }


      void x86Semantics::pand_s(triton::arch::Instruction& inst) {
        auto& dst = inst.operands[0];
        auto& src = inst.operands[1];

        /* Create symbolic operands */
        auto op1 = this->symbolicEngine->getOperandAst(inst, dst);
        auto op2 = this->symbolicEngine->getOperandAst(inst, src);

        /* Create the semantics */
        auto node = this->astCtxt->bvand(op1, op2);

        /* Create symbolic expression */
        auto expr = this->symbolicEngine->createSymbolicExpression(inst, node, dst, "PAND operation");

        /* Update the x87 FPU Tag Word */
        this->updateFTW(inst, expr);

        /* Spread taint */
        expr->isTainted = this->taintEngine->taintUnion(dst, src);

        /* Update the symbolic control flow */
        this->controlFlow_s(inst);
      }


      void x86Semantics::pandn_s(triton::arch::Instruction& inst) {
        auto& dst = inst.operands[0];
        auto& src = inst.operands[1];

        /* Create symbolic operands */
        auto op1 = this->symbolicEngine->getOperandAst(inst, dst);
        auto op2 = this->symbolicEngine->getOperandAst(inst, src);

        /* Create the semantics */
        auto node = this->astCtxt->bvand(this->astCtxt->bvnot(op1), op2);

        /* Create symbolic expression */
        auto expr = this->symbolicEngine->createSymbolicExpression(inst, node, dst, "PANDN operation");

        /* Update the x87 FPU Tag Word */
        this->updateFTW(inst, expr);

        /* Spread taint */
        expr->isTainted = this->taintEngine->taintUnion(dst, src);

        /* Update the symbolic control flow */
        this->controlFlow_s(inst);
      }


      void x86Semantics::pause_s(triton::arch::Instruction& inst) {
        /* Update the symbolic control flow */
        this->controlFlow_s(inst);
      }


      void x86Semantics::pavgb_s(triton::arch::Instruction& inst) {
        auto& dst = inst.operands[0];
        auto& src = inst.operands[1];

        /* Create symbolic operands */
        auto op1 = this->symbolicEngine->getOperandAst(inst, dst);
        auto op2 = this->symbolicEngine->getOperandAst(inst, src);

        /* Create the semantics */
        std::vector<triton::ast::SharedAbstractNode> pck;
        pck.reserve(dst.getSize());

        for (triton::uint32 index = 0; index < dst.getSize(); index++) {
          uint32 high = (dst.getBitSize() - 1) - (index * triton::bitsize::byte);
          uint32 low  = (dst.getBitSize() - triton::bitsize::byte) - (index * triton::bitsize::byte);
          pck.push_back(
            this->astCtxt->extract(triton::bitsize::byte-1, 0,
              this->astCtxt->bvlshr(
                this->astCtxt->bvadd(
                  this->astCtxt->bvadd(
                    this->astCtxt->zx(1, this->astCtxt->extract(high, low, op1)),
                    this->astCtxt->zx(1, this->astCtxt->extract(high, low, op2))
                  ),
                  this->astCtxt->bv(1, triton::bitsize::byte+1)
                ),
                this->astCtxt->bv(1, triton::bitsize::byte+1)
              )
            )
          );
        }

        auto node = this->astCtxt->concat(pck);

        /* Create symbolic expression */
        auto expr = this->symbolicEngine->createSymbolicExpression(inst, node, dst, "PAVGB operation");

        /* Spread taint */
        expr->isTainted = this->taintEngine->taintUnion(dst, src);

        /* Update the symbolic control flow */
        this->controlFlow_s(inst);
      }


      void x86Semantics::pavgw_s(triton::arch::Instruction& inst) {
        auto& dst = inst.operands[0];
        auto& src = inst.operands[1];

        /* Create symbolic operands */
        auto op1 = this->symbolicEngine->getOperandAst(inst, dst);
        auto op2 = this->symbolicEngine->getOperandAst(inst, src);

        /* Create the semantics */
        std::vector<triton::ast::SharedAbstractNode> pck;
        pck.reserve(dst.getSize());

        for (triton::uint32 index = 0; index < dst.getSize() / triton::size::word; index++) {
          uint32 high = (dst.getBitSize() - 1) - (index * triton::bitsize::word);
          uint32 low  = (dst.getBitSize() - triton::bitsize::word) - (index * triton::bitsize::word);
          pck.push_back(
            this->astCtxt->extract(triton::bitsize::word-1, 0,
              this->astCtxt->bvlshr(
                this->astCtxt->bvadd(
                  this->astCtxt->bvadd(
                    this->astCtxt->zx(1, this->astCtxt->extract(high, low, op1)),
                    this->astCtxt->zx(1, this->astCtxt->extract(high, low, op2))
                  ),
                  this->astCtxt->bv(1, triton::bitsize::word+1)
                ),
                this->astCtxt->bv(1, triton::bitsize::word+1)
              )
            )
          );
        }

        auto node = this->astCtxt->concat(pck);

        /* Create symbolic expression */
        auto expr = this->symbolicEngine->createSymbolicExpression(inst, node, dst, "PAVGW operation");

        /* Spread taint */
        expr->isTainted = this->taintEngine->taintUnion(dst, src);

        /* Update the symbolic control flow */
        this->controlFlow_s(inst);
      }


      void x86Semantics::pcmpeqb_s(triton::arch::Instruction& inst) {
        auto& dst = inst.operands[0];
        auto& src = inst.operands[1];

        /* Create symbolic operands */
        auto op1 = this->symbolicEngine->getOperandAst(inst, dst);
        auto op2 = this->symbolicEngine->getOperandAst(inst, src);

        /* Create the semantics */
        std::vector<triton::ast::SharedAbstractNode> pck;
        pck.reserve(dst.getSize());

        for (triton::uint32 index = 0; index < dst.getSize(); index++) {
          uint32 high = (dst.getBitSize() - 1) - (index * triton::bitsize::byte);
          uint32 low  = (dst.getBitSize() - triton::bitsize::byte) - (index * triton::bitsize::byte);
          pck.push_back(this->astCtxt->ite(
                          this->astCtxt->equal(
                            this->astCtxt->extract(high, low, op1),
                            this->astCtxt->extract(high, low, op2)),
                          this->astCtxt->bv(0xff, triton::bitsize::byte),
                          this->astCtxt->bv(0x00, triton::bitsize::byte))
                       );
        }

        auto node = this->astCtxt->concat(pck);

        /* Create symbolic expression */
        auto expr = this->symbolicEngine->createSymbolicExpression(inst, node, dst, "PCMPEQB operation");

        /* Apply the taint */
        expr->isTainted = this->taintEngine->taintUnion(dst, src);

        /* Update the symbolic control flow */
        this->controlFlow_s(inst);
      }


      void x86Semantics::pcmpeqd_s(triton::arch::Instruction& inst) {
        auto& dst = inst.operands[0];
        auto& src = inst.operands[1];

        /* Create symbolic operands */
        auto op1 = this->symbolicEngine->getOperandAst(inst, dst);
        auto op2 = this->symbolicEngine->getOperandAst(inst, src);

        /* Create the semantics */
        std::vector<triton::ast::SharedAbstractNode> pck;
        pck.reserve(dst.getSize() / triton::size::dword);

        for (triton::uint32 index = 0; index < dst.getSize() / triton::size::dword; index++) {
          uint32 high = (dst.getBitSize() - 1) - (index * triton::bitsize::dword);
          uint32 low  = (dst.getBitSize() - triton::bitsize::dword) - (index * triton::bitsize::dword);
          pck.push_back(this->astCtxt->ite(
                          this->astCtxt->equal(
                            this->astCtxt->extract(high, low, op1),
                            this->astCtxt->extract(high, low, op2)),
                          this->astCtxt->bv(0xffffffff, triton::bitsize::dword),
                          this->astCtxt->bv(0x00000000, triton::bitsize::dword))
                       );
        }

        auto node = this->astCtxt->concat(pck);

        /* Create symbolic expression */
        auto expr = this->symbolicEngine->createSymbolicExpression(inst, node, dst, "PCMPEQD operation");

        /* Apply the taint */
        expr->isTainted = this->taintEngine->taintUnion(dst, src);

        /* Update the symbolic control flow */
        this->controlFlow_s(inst);
      }


      void x86Semantics::pcmpeqw_s(triton::arch::Instruction& inst) {
        auto& dst = inst.operands[0];
        auto& src = inst.operands[1];

        /* Create symbolic operands */
        auto op1 = this->symbolicEngine->getOperandAst(inst, dst);
        auto op2 = this->symbolicEngine->getOperandAst(inst, src);

        /* Create the semantics */
        std::vector<triton::ast::SharedAbstractNode> pck;
        pck.reserve(dst.getSize() / triton::size::word);

        for (triton::uint32 index = 0; index < dst.getSize() / triton::size::word; index++) {
          uint32 high = (dst.getBitSize() - 1) - (index * triton::bitsize::word);
          uint32 low  = (dst.getBitSize() - triton::bitsize::word) - (index * triton::bitsize::word);
          pck.push_back(this->astCtxt->ite(
                          this->astCtxt->equal(
                            this->astCtxt->extract(high, low, op1),
                            this->astCtxt->extract(high, low, op2)),
                          this->astCtxt->bv(0xffff, triton::bitsize::word),
                          this->astCtxt->bv(0x0000, triton::bitsize::word))
                       );
        }

        auto node = this->astCtxt->concat(pck);

        /* Create symbolic expression */
        auto expr = this->symbolicEngine->createSymbolicExpression(inst, node, dst, "PCMPEQW operation");

        /* Apply the taint */
        expr->isTainted = this->taintEngine->taintUnion(dst, src);

        /* Update the symbolic control flow */
        this->controlFlow_s(inst);
      }


      void x86Semantics::pcmpgtb_s(triton::arch::Instruction& inst) {
        auto& dst = inst.operands[0];
        auto& src = inst.operands[1];

        /* Create symbolic operands */
        auto op1 = this->symbolicEngine->getOperandAst(inst, dst);
        auto op2 = this->symbolicEngine->getOperandAst(inst, src);

        /* Create the semantics */
        std::vector<triton::ast::SharedAbstractNode> pck;
        pck.reserve(dst.getSize());

        for (triton::uint32 index = 0; index < dst.getSize(); index++) {
          uint32 high = (dst.getBitSize() - 1) - (index * triton::bitsize::byte);
          uint32 low  = (dst.getBitSize() - triton::bitsize::byte) - (index * triton::bitsize::byte);
          pck.push_back(this->astCtxt->ite(
                          this->astCtxt->bvsgt(
                            this->astCtxt->extract(high, low, op1),
                            this->astCtxt->extract(high, low, op2)),
                          this->astCtxt->bv(0xff, triton::bitsize::byte),
                          this->astCtxt->bv(0x00, triton::bitsize::byte))
                       );
        }

        auto node = this->astCtxt->concat(pck);

        /* Create symbolic expression */
        auto expr = this->symbolicEngine->createSymbolicExpression(inst, node, dst, "PCMPGTB operation");

        /* Apply the taint */
        expr->isTainted = this->taintEngine->taintUnion(dst, src);

        /* Update the symbolic control flow */
        this->controlFlow_s(inst);
      }


      void x86Semantics::pcmpgtd_s(triton::arch::Instruction& inst) {
        auto& dst = inst.operands[0];
        auto& src = inst.operands[1];

        /* Create symbolic operands */
        auto op1 = this->symbolicEngine->getOperandAst(inst, dst);
        auto op2 = this->symbolicEngine->getOperandAst(inst, src);

        /* Create the semantics */
        std::vector<triton::ast::SharedAbstractNode> pck;
        pck.reserve(dst.getSize());

        for (triton::uint32 index = 0; index < dst.getSize() / triton::size::dword; index++) {
          uint32 high = (dst.getBitSize() - 1) - (index * triton::bitsize::dword);
          uint32 low  = (dst.getBitSize() - triton::bitsize::dword) - (index * triton::bitsize::dword);
          pck.push_back(this->astCtxt->ite(
                          this->astCtxt->bvsgt(
                            this->astCtxt->extract(high, low, op1),
                            this->astCtxt->extract(high, low, op2)),
                          this->astCtxt->bv(0xffffffff, triton::bitsize::dword),
                          this->astCtxt->bv(0x00000000, triton::bitsize::dword))
                       );
        }

        auto node = this->astCtxt->concat(pck);

        /* Create symbolic expression */
        auto expr = this->symbolicEngine->createSymbolicExpression(inst, node, dst, "PCMPGTD operation");

        /* Apply the taint */
        expr->isTainted = this->taintEngine->taintUnion(dst, src);

        /* Update the symbolic control flow */
        this->controlFlow_s(inst);
      }


      void x86Semantics::pcmpgtw_s(triton::arch::Instruction& inst) {
        auto& dst = inst.operands[0];
        auto& src = inst.operands[1];

        /* Create symbolic operands */
        auto op1 = this->symbolicEngine->getOperandAst(inst, dst);
        auto op2 = this->symbolicEngine->getOperandAst(inst, src);

        /* Create the semantics */
        std::vector<triton::ast::SharedAbstractNode> pck;
        pck.reserve(dst.getSize());

        for (triton::uint32 index = 0; index < dst.getSize() / triton::size::word; index++) {
          uint32 high = (dst.getBitSize() - 1) - (index * triton::bitsize::word);
          uint32 low  = (dst.getBitSize() - triton::bitsize::word) - (index * triton::bitsize::word);
          pck.push_back(this->astCtxt->ite(
                          this->astCtxt->bvsgt(
                            this->astCtxt->extract(high, low, op1),
                            this->astCtxt->extract(high, low, op2)),
                          this->astCtxt->bv(0xffff, triton::bitsize::word),
                          this->astCtxt->bv(0x0000, triton::bitsize::word))
                       );
        }

        auto node = this->astCtxt->concat(pck);

        /* Create symbolic expression */
        auto expr = this->symbolicEngine->createSymbolicExpression(inst, node, dst, "PCMPGTW operation");

        /* Apply the taint */
        expr->isTainted = this->taintEngine->taintUnion(dst, src);

        /* Update the symbolic control flow */
        this->controlFlow_s(inst);
      }


      void x86Semantics::pmaxsb_s(triton::arch::Instruction& inst) {
        auto& dst = inst.operands[0];
        auto& src = inst.operands[1];

        /* Create symbolic operands */
        auto op1 = this->symbolicEngine->getOperandAst(inst, dst);
        auto op2 = this->symbolicEngine->getOperandAst(inst, src);

        /* Create the semantics */
        std::vector<triton::ast::SharedAbstractNode> pck;
        pck.reserve(dst.getSize());

        for (triton::uint32 index = 0; index < dst.getSize(); index++) {
          uint32 high = (dst.getBitSize() - 1) - (index * triton::bitsize::byte);
          uint32 low  = (dst.getBitSize() - triton::bitsize::byte) - (index * triton::bitsize::byte);
          pck.push_back(this->astCtxt->ite(
                          this->astCtxt->bvsle(
                            this->astCtxt->extract(high, low, op1),
                            this->astCtxt->extract(high, low, op2)),
                          this->astCtxt->extract(high, low, op2),
                          this->astCtxt->extract(high, low, op1))
                       );
        }

        auto node = this->astCtxt->concat(pck);

        /* Create symbolic expression */
        auto expr = this->symbolicEngine->createSymbolicExpression(inst, node, dst, "PMAXSB operation");

        /* Apply the taint */
        expr->isTainted = this->taintEngine->taintUnion(dst, src);

        /* Update the symbolic control flow */
        this->controlFlow_s(inst);
      }


      void x86Semantics::pdep_s(triton::arch::Instruction& inst) {
        auto& dst    = inst.operands[0];
        auto& src1   = inst.operands[1];
        auto& src2   = inst.operands[2];
        auto  bvSize = src1.getBitSize();

        /* Create symbolic operands */
        auto op1 = this->symbolicEngine->getOperandAst(inst, src1);
        auto op2 = this->symbolicEngine->getOperandAst(inst, src2);

        /*
         * Create the semantics: the low bits of op1 go, in order, to the positions of the bits set in the
         * mask op2. count is the number of mask bits below the current position.
         */
        std::list<triton::ast::SharedAbstractNode> bits;
        auto count = this->astCtxt->bv(0, bvSize);
        for (triton::uint32 index = 0; index < bvSize; index++) {
          auto maskBit = this->astCtxt->extract(index, index, op2);
          bits.push_front(this->astCtxt->bvand(maskBit, this->astCtxt->extract(0, 0, this->astCtxt->bvlshr(op1, count))));
          count = this->astCtxt->bvadd(count, this->astCtxt->zx(bvSize - 1, maskBit));
        }
        auto node = this->astCtxt->concat(bits);

        /* Create symbolic expression */
        auto expr = this->symbolicEngine->createSymbolicExpression(inst, node, dst, "PDEP operation");

        /* Spread taint */
        expr->isTainted  = this->taintEngine->taintAssignment(dst, src1);
        expr->isTainted |= this->taintEngine->taintUnion(dst, src2);

        /* Update the symbolic control flow */
        this->controlFlow_s(inst);
      }


      void x86Semantics::pext_s(triton::arch::Instruction& inst) {
        auto& dst    = inst.operands[0];
        auto& src1   = inst.operands[1];
        auto& src2   = inst.operands[2];
        auto  bvSize = src1.getBitSize();

        /* Create symbolic operands */
        auto op1 = this->symbolicEngine->getOperandAst(inst, src1);
        auto op2 = this->symbolicEngine->getOperandAst(inst, src2);

        /*
         * Create the semantics: the bits of op1 at the positions of the bits set in the mask op2 go, in order,
         * to the low bits of the result. count is the number of mask bits below the current position.
         */
        auto node  = this->astCtxt->bv(0, bvSize);
        auto count = this->astCtxt->bv(0, bvSize);
        for (triton::uint32 index = 0; index < bvSize; index++) {
          auto maskBit = this->astCtxt->extract(index, index, op2);
          auto bit     = this->astCtxt->bvand(maskBit, this->astCtxt->extract(index, index, op1));
          node  = this->astCtxt->bvor(node, this->astCtxt->bvshl(this->astCtxt->zx(bvSize - 1, bit), count));
          count = this->astCtxt->bvadd(count, this->astCtxt->zx(bvSize - 1, maskBit));
        }

        /* Create symbolic expression */
        auto expr = this->symbolicEngine->createSymbolicExpression(inst, node, dst, "PEXT operation");

        /* Spread taint */
        expr->isTainted  = this->taintEngine->taintAssignment(dst, src1);
        expr->isTainted |= this->taintEngine->taintUnion(dst, src2);

        /* Update the symbolic control flow */
        this->controlFlow_s(inst);
      }


      void x86Semantics::pextrb_s(triton::arch::Instruction& inst) {
        auto& dst  = inst.operands[0];
        auto& src1 = inst.operands[1];
        auto& src2 = inst.operands[2];

        /* Create symbolic operands */
        auto op1 = this->symbolicEngine->getOperandAst(inst, dst);
        auto op2 = this->symbolicEngine->getOperandAst(inst, src1);
        auto op3 = this->symbolicEngine->getOperandAst(inst, src2);

        auto node = this->astCtxt->extract(triton::bitsize::byte - 1, 0,
                      this->astCtxt->bvlshr(
                        op2,
                        this->astCtxt->bv(((op3->evaluate() & 0x0f) * triton::bitsize::byte), op2->getBitvectorSize())
                      )
                    );

        /* Create symbolic expression */
        auto expr = this->symbolicEngine->createSymbolicExpression(inst, node, dst, "PEXTRB operation");

        /* Apply the taint */
        expr->isTainted = this->taintEngine->taintAssignment(dst, src1);

        /* Update the symbolic control flow */
        this->controlFlow_s(inst);
      }


      void x86Semantics::pextrd_s(triton::arch::Instruction& inst) {
        auto& dst  = inst.operands[0];
        auto& src1 = inst.operands[1];
        auto& src2 = inst.operands[2];

        /* Create symbolic operands */
        auto op1 = this->symbolicEngine->getOperandAst(inst, dst);
        auto op2 = this->symbolicEngine->getOperandAst(inst, src1);
        auto op3 = this->symbolicEngine->getOperandAst(inst, src2);

        auto node = this->astCtxt->extract(triton::bitsize::dword - 1, 0,
                      this->astCtxt->bvlshr(
                        op2,
                        this->astCtxt->bv(((op3->evaluate() & 0x3) * triton::bitsize::dword), op2->getBitvectorSize())
                      )
                    );

        /* Create symbolic expression */
        auto expr = this->symbolicEngine->createSymbolicExpression(inst, node, dst, "PEXTRD operation");

        /* Apply the taint */
        expr->isTainted = this->taintEngine->taintAssignment(dst, src1);

        /* Update the symbolic control flow */
        this->controlFlow_s(inst);
      }


      void x86Semantics::pextrq_s(triton::arch::Instruction& inst) {
        auto& dst  = inst.operands[0];
        auto& src1 = inst.operands[1];
        auto& src2 = inst.operands[2];

        /* Create symbolic operands */
        auto op1 = this->symbolicEngine->getOperandAst(inst, dst);
        auto op2 = this->symbolicEngine->getOperandAst(inst, src1);
        auto op3 = this->symbolicEngine->getOperandAst(inst, src2);

        auto node = this->astCtxt->extract(triton::bitsize::qword - 1, 0,
                      this->astCtxt->bvlshr(
                        op2,
                        this->astCtxt->bv(((op3->evaluate() & 0x1) * triton::bitsize::qword), op2->getBitvectorSize())
                      )
                    );

        /* Create symbolic expression */
        auto expr = this->symbolicEngine->createSymbolicExpression(inst, node, dst, "PEXTRQ operation");

        /* Apply the taint */
        expr->isTainted = this->taintEngine->taintAssignment(dst, src1);

        /* Update the symbolic control flow */
        this->controlFlow_s(inst);
      }


      void x86Semantics::pextrw_s(triton::arch::Instruction& inst) {
        triton::uint32 count = 0;
        auto& dst            = inst.operands[0];
        auto& src1           = inst.operands[1];
        auto& src2           = inst.operands[2];

        /*
         * When specifying a word location in an MMX technology register, the
         * 2 least-significant bits of the count operand specify the location;
         * for an XMM register, the 3 least-significant bits specify the
         * location.
         */
        if (src1.getBitSize() == triton::bitsize::qword) {
          count = 0x03;
        }
        else {
          count = 0x07;
        }

        /* Create symbolic operands */
        auto op1 = this->symbolicEngine->getOperandAst(inst, dst);
        auto op2 = this->symbolicEngine->getOperandAst(inst, src1);
        auto op3 = this->symbolicEngine->getOperandAst(inst, src2);

        auto node = this->astCtxt->extract(triton::bitsize::word - 1, 0,
                      this->astCtxt->bvlshr(
                        op2,
                        this->astCtxt->bv(((op3->evaluate() & count) * triton::bitsize::word), op2->getBitvectorSize())
                      )
                    );

        /* Create symbolic expression */
        auto expr = this->symbolicEngine->createSymbolicExpression(inst, node, dst, "PEXTRW operation");

        /* Apply the taint */
        expr->isTainted = this->taintEngine->taintAssignment(dst, src1);

        /* Update the symbolic control flow */
        this->controlFlow_s(inst);
      }


      void x86Semantics::pinsrb_s(triton::arch::Instruction& inst) {
        auto& dst  = inst.operands[0];
        auto& src1 = inst.operands[1];
        auto& src2 = inst.operands[2];

        /* Create symbolic operands */
        auto op1 = this->symbolicEngine->getOperandAst(inst, dst);
        auto op2 = this->symbolicEngine->getOperandAst(inst, src1);
        auto op3 = this->symbolicEngine->getOperandAst(inst, src2);

        // SEL  = COUNT[3:0];
        // MASK = (0FFH << (SEL * 8));
        triton::uint64 sel   = static_cast<triton::uint64>(op3->evaluate()) & 0x0f;
        triton::uint128 mask = 0xff;
        mask = mask << (sel * 8);

        // TEMP = ((SRC[7:0] << (SEL * 8)) AND MASK);
        auto temp = this->astCtxt->bvand(
                      this->astCtxt->bvshl(
                        this->astCtxt->zx(120, this->astCtxt->extract(7, 0, op2)),
                        this->astCtxt->bv(sel * 8, 128)
                      ),
                      this->astCtxt->bv(mask, 128)
                    );

        // DEST = ((DEST AND NOT MASK) OR TEMP);
        auto node = this->astCtxt->bvor(
                      this->astCtxt->bvand(
                        op1,
                        this->astCtxt->bvnot(this->astCtxt->bv(mask, 128))
                      ),
                      temp
                    );

        /* Create symbolic expression */
        auto expr = this->symbolicEngine->createSymbolicExpression(inst, node, dst, "PINSRB operation");

        /* Apply the taint */
        expr->isTainted = this->taintEngine->taintUnion(dst, src1);

        /* Update the symbolic control flow */
        this->controlFlow_s(inst);
      }


      void x86Semantics::pinsrd_s(triton::arch::Instruction& inst) {
        auto& dst  = inst.operands[0];
        auto& src1 = inst.operands[1];
        auto& src2 = inst.operands[2];

        /* Create symbolic operands */
        auto op1 = this->symbolicEngine->getOperandAst(inst, dst);
        auto op2 = this->symbolicEngine->getOperandAst(inst, src1);
        auto op3 = this->symbolicEngine->getOperandAst(inst, src2);

        // SEL  = COUNT[1:0];
        // MASK = (0FFFFFFFFH << (SEL * 32));
        triton::uint64 sel   = static_cast<triton::uint64>(op3->evaluate()) & 0x03;
        triton::uint128 mask = 0xffffffff;
        mask = mask << (sel * 32);

        // TEMP = ((SRC[31:0] << (SEL * 32)) AND MASK);
        auto temp = this->astCtxt->bvand(
                      this->astCtxt->bvshl(
                        this->astCtxt->zx(96, this->astCtxt->extract(31, 0, op2)),
                        this->astCtxt->bv(sel * 32, 128)
                      ),
                      this->astCtxt->bv(mask, 128)
                    );

        // DEST = ((DEST AND NOT MASK) OR TEMP);
        auto node = this->astCtxt->bvor(
                      this->astCtxt->bvand(
                        op1,
                        this->astCtxt->bvnot(this->astCtxt->bv(mask, 128))
                      ),
                      temp
                    );

        /* Create symbolic expression */
        auto expr = this->symbolicEngine->createSymbolicExpression(inst, node, dst, "PINSRD operation");

        /* Apply the taint */
        expr->isTainted = this->taintEngine->taintUnion(dst, src1);

        /* Update the symbolic control flow */
        this->controlFlow_s(inst);
      }


      void x86Semantics::pinsrq_s(triton::arch::Instruction& inst) {
        auto& dst  = inst.operands[0];
        auto& src1 = inst.operands[1];
        auto& src2 = inst.operands[2];

        /* Create symbolic operands */
        auto op1 = this->symbolicEngine->getOperandAst(inst, dst);
        auto op2 = this->symbolicEngine->getOperandAst(inst, src1);
        auto op3 = this->symbolicEngine->getOperandAst(inst, src2);

        // SEL  = COUNT[0:0];
        // MASK = (0FFFFFFFFFFFFFFFFH << (SEL * 64));
        triton::uint64 sel   = static_cast<triton::uint64>(op3->evaluate()) & 0x1;
        triton::uint128 mask = 0xffffffffffffffff;
        mask = mask << (sel * 64);

        // TEMP = ((SRC[63:0] << (SEL * 64)) AND MASK);
        auto temp = this->astCtxt->bvand(
                      this->astCtxt->bvshl(
                        this->astCtxt->zx(64, this->astCtxt->extract(63, 0, op2)),
                        this->astCtxt->bv(sel * 64, 128)
                      ),
                      this->astCtxt->bv(mask, 128)
                    );

        // DEST = ((DEST AND NOT MASK) OR TEMP);
        auto node = this->astCtxt->bvor(
                      this->astCtxt->bvand(
                        op1,
                        this->astCtxt->bvnot(this->astCtxt->bv(mask, 128))
                      ),
                      temp
                    );

        /* Create symbolic expression */
        auto expr = this->symbolicEngine->createSymbolicExpression(inst, node, dst, "PINSRQ operation");

        /* Apply the taint */
        expr->isTainted = this->taintEngine->taintUnion(dst, src1);

        /* Update the symbolic control flow */
        this->controlFlow_s(inst);
      }


      void x86Semantics::pinsrw_s(triton::arch::Instruction& inst) {
        triton::uint128 mask = 0xffff;
        triton::uint64 sel   = 0;
        auto& dst            = inst.operands[0];
        auto& src1           = inst.operands[1];
        auto& src2           = inst.operands[2];

        /* Create symbolic operands */
        auto op1 = this->symbolicEngine->getOperandAst(inst, dst);
        auto op2 = this->symbolicEngine->getOperandAst(inst, src1);
        auto op3 = this->symbolicEngine->getOperandAst(inst, src2);

        /*
         * PINSRW (with 64-bit source operand)
         *
         * SEL = COUNT AND 3H;
         * CASE (Determine word position) {
         *   if SEL == 0: MASK = 000000000000FFFFH;
         *   if SEL == 1: MASK = 00000000FFFF0000H;
         *   if SEL == 2: MASK = 0000FFFF00000000H;
         *   if SEL == 3: MASK = FFFF000000000000H;
         * }
         */
        if (dst.getBitSize() == triton::bitsize::qword) {
          sel = static_cast<triton::uint64>(op3->evaluate()) & 0x3;
          switch (sel) {
            case 1: mask = mask << 16; break;
            case 2: mask = mask << 32; break;
            case 3: mask = mask << 48; break;
          }
        }

        /*
         * PINSRW (with 128-bit source operand)
         *
         * SEL ← COUNT AND 7H;
         * CASE (Determine word position) {
         *   SEL == 0: MASK = 0000000000000000000000000000FFFFH;
         *   SEL == 1: MASK = 000000000000000000000000FFFF0000H;
         *   SEL == 2: MASK = 00000000000000000000FFFF00000000H;
         *   SEL == 3: MASK = 0000000000000000FFFF000000000000H;
         *   SEL == 4: MASK = 000000000000FFFF0000000000000000H;
         *   SEL == 5: MASK = 00000000FFFF00000000000000000000H;
         *   SEL == 6: MASK = 0000FFFF000000000000000000000000H;
         *   SEL == 7: MASK = FFFF0000000000000000000000000000H;
         * }
         */
        else {
          sel = static_cast<triton::uint64>(op3->evaluate()) & 0x7;
          switch (sel) {
            case 1: mask = mask << 16;  break;
            case 2: mask = mask << 32;  break;
            case 3: mask = mask << 48;  break;
            case 4: mask = mask << 64;  break;
            case 5: mask = mask << 80;  break;
            case 6: mask = mask << 96;  break;
            case 7: mask = mask << 112; break;
          }
        }

        // TEMP = ((SRC << (SEL ∗ 16)) AND MASK);
        auto temp = this->astCtxt->bvand(
                      this->astCtxt->bvshl(
                        this->astCtxt->zx(112, this->astCtxt->extract(15, 0, op2)),
                        this->astCtxt->bv(sel * 16, 128)
                      ),
                      this->astCtxt->bv(mask, 128)
                    );

        // DEST = ((DEST AND NOT MASK) OR TEMP);
        auto node = this->astCtxt->bvor(
                      this->astCtxt->bvand(
                        op1,
                        this->astCtxt->bvnot(this->astCtxt->bv(mask, 128))
                      ),
                      temp
                    );

        /* Create symbolic expression */
        auto expr = this->symbolicEngine->createSymbolicExpression(inst, node, dst, "PINSRW operation");

        /* Apply the taint */
        expr->isTainted = this->taintEngine->taintUnion(dst, src1);

        /* Update the symbolic control flow */
        this->controlFlow_s(inst);
      }


      void x86Semantics::pmaddwd_s(triton::arch::Instruction& inst) {
        auto& dst = inst.operands[0];
        auto& src = inst.operands[1];

        /* Create symbolic operands */
        auto op1 = this->symbolicEngine->getOperandAst(inst, dst);
        auto op2 = this->symbolicEngine->getOperandAst(inst, src);

        /* Create the semantics */
        std::vector<triton::ast::SharedAbstractNode> pck;
        pck.reserve(dst.getSize() / triton::size::dword);

        for (triton::uint32 i = 0; i < dst.getSize() / triton::size::word; i += 2) {
          uint32 high = (dst.getBitSize() - 1) - (i * triton::bitsize::word);
          uint32 low  = (dst.getBitSize() - triton::bitsize::word) - (i * triton::bitsize::word);
          auto node1 = this->astCtxt->bvmul(
                         this->astCtxt->sx(triton::bitsize::word, this->astCtxt->extract(high, low, op1)),
                         this->astCtxt->sx(triton::bitsize::word, this->astCtxt->extract(high, low, op2))
                       );
          high -= triton::bitsize::word;
          low  -= triton::bitsize::word;
          auto node2 = this->astCtxt->bvmul(
                         this->astCtxt->sx(triton::bitsize::word, this->astCtxt->extract(high, low, op1)),
                         this->astCtxt->sx(triton::bitsize::word, this->astCtxt->extract(high, low, op2))
                       );
          pck.push_back(this->astCtxt->bvadd(node1, node2));
        }

        auto node = this->astCtxt->concat(pck);

        /* Create symbolic expression */
        auto expr = this->symbolicEngine->createSymbolicExpression(inst, node, dst, "PMADDWD operation");

        /* Apply the taint */
        expr->isTainted = this->taintEngine->taintUnion(dst, src);

        /* Update the symbolic control flow */
        this->controlFlow_s(inst);
      }


      void x86Semantics::pmaxsd_s(triton::arch::Instruction& inst) {
        auto& dst = inst.operands[0];
        auto& src = inst.operands[1];

        /* Create symbolic operands */
        auto op1 = this->symbolicEngine->getOperandAst(inst, dst);
        auto op2 = this->symbolicEngine->getOperandAst(inst, src);

        /* Create the semantics */
        std::vector<triton::ast::SharedAbstractNode> pck;
        pck.reserve(dst.getSize());

        for (triton::uint32 index = 0; index < dst.getSize() / triton::size::dword; index++) {
          uint32 high = (dst.getBitSize() - 1) - (index * triton::bitsize::dword);
          uint32 low  = (dst.getBitSize() - triton::bitsize::dword) - (index * triton::bitsize::dword);
          pck.push_back(this->astCtxt->ite(
                          this->astCtxt->bvsle(
                            this->astCtxt->extract(high, low, op1),
                            this->astCtxt->extract(high, low, op2)),
                          this->astCtxt->extract(high, low, op2),
                          this->astCtxt->extract(high, low, op1))
                       );
        }

        auto node = this->astCtxt->concat(pck);

        /* Create symbolic expression */
        auto expr = this->symbolicEngine->createSymbolicExpression(inst, node, dst, "PMAXSD operation");

        /* Apply the taint */
        expr->isTainted = this->taintEngine->taintUnion(dst, src);

        /* Update the symbolic control flow */
        this->controlFlow_s(inst);
      }


      void x86Semantics::pmaxsw_s(triton::arch::Instruction& inst) {
        auto& dst = inst.operands[0];
        auto& src = inst.operands[1];

        /* Create symbolic operands */
        auto op1 = this->symbolicEngine->getOperandAst(inst, dst);
        auto op2 = this->symbolicEngine->getOperandAst(inst, src);

        /* Create the semantics */
        std::vector<triton::ast::SharedAbstractNode> pck;
        pck.reserve(dst.getSize());

        for (triton::uint32 index = 0; index < dst.getSize() / triton::size::word; index++) {
          uint32 high = (dst.getBitSize() - 1) - (index * triton::bitsize::word);
          uint32 low  = (dst.getBitSize() - triton::bitsize::word) - (index * triton::bitsize::word);
          pck.push_back(this->astCtxt->ite(
                          this->astCtxt->bvsle(
                            this->astCtxt->extract(high, low, op1),
                            this->astCtxt->extract(high, low, op2)),
                          this->astCtxt->extract(high, low, op2),
                          this->astCtxt->extract(high, low, op1))
                       );
        }

        auto node = this->astCtxt->concat(pck);

        /* Create symbolic expression */
        auto expr = this->symbolicEngine->createSymbolicExpression(inst, node, dst, "PMAXSW operation");

        /* Apply the taint */
        expr->isTainted = this->taintEngine->taintUnion(dst, src);

        /* Update the symbolic control flow */
        this->controlFlow_s(inst);
      }


      void x86Semantics::pmaxub_s(triton::arch::Instruction& inst) {
        auto& dst = inst.operands[0];
        auto& src = inst.operands[1];

        /* Create symbolic operands */
        auto op1 = this->symbolicEngine->getOperandAst(inst, dst);
        auto op2 = this->symbolicEngine->getOperandAst(inst, src);

        /* Create the semantics */
        std::vector<triton::ast::SharedAbstractNode> pck;
        pck.reserve(dst.getSize());

        for (triton::uint32 index = 0; index < dst.getSize(); index++) {
          uint32 high = (dst.getBitSize() - 1) - (index * triton::bitsize::byte);
          uint32 low  = (dst.getBitSize() - triton::bitsize::byte) - (index * triton::bitsize::byte);
          pck.push_back(this->astCtxt->ite(
                          this->astCtxt->bvule(
                            this->astCtxt->extract(high, low, op1),
                            this->astCtxt->extract(high, low, op2)),
                          this->astCtxt->extract(high, low, op2),
                          this->astCtxt->extract(high, low, op1))
                       );
        }

        auto node = this->astCtxt->concat(pck);

        /* Create symbolic expression */
        auto expr = this->symbolicEngine->createSymbolicExpression(inst, node, dst, "PMAXUB operation");

        /* Apply the taint */
        expr->isTainted = this->taintEngine->taintUnion(dst, src);

        /* Update the symbolic control flow */
        this->controlFlow_s(inst);
      }


      void x86Semantics::pmaxud_s(triton::arch::Instruction& inst) {
        auto& dst = inst.operands[0];
        auto& src = inst.operands[1];

        /* Create symbolic operands */
        auto op1 = this->symbolicEngine->getOperandAst(inst, dst);
        auto op2 = this->symbolicEngine->getOperandAst(inst, src);

        /* Create the semantics */
        std::vector<triton::ast::SharedAbstractNode> pck;
        pck.reserve(dst.getSize());

        for (triton::uint32 index = 0; index < dst.getSize() / triton::size::dword; index++) {
          uint32 high = (dst.getBitSize() - 1) - (index * triton::bitsize::dword);
          uint32 low  = (dst.getBitSize() - triton::bitsize::dword) - (index * triton::bitsize::dword);
          pck.push_back(this->astCtxt->ite(
                          this->astCtxt->bvule(
                            this->astCtxt->extract(high, low, op1),
                            this->astCtxt->extract(high, low, op2)),
                          this->astCtxt->extract(high, low, op2),
                          this->astCtxt->extract(high, low, op1))
                       );
        }

        auto node = this->astCtxt->concat(pck);

        /* Create symbolic expression */
        auto expr = this->symbolicEngine->createSymbolicExpression(inst, node, dst, "PMAXUD operation");

        /* Apply the taint */
        expr->isTainted = this->taintEngine->taintUnion(dst, src);

        /* Update the symbolic control flow */
        this->controlFlow_s(inst);
      }


      void x86Semantics::pmaxuw_s(triton::arch::Instruction& inst) {
        auto& dst = inst.operands[0];
        auto& src = inst.operands[1];

        /* Create symbolic operands */
        auto op1 = this->symbolicEngine->getOperandAst(inst, dst);
        auto op2 = this->symbolicEngine->getOperandAst(inst, src);

        /* Create the semantics */
        std::vector<triton::ast::SharedAbstractNode> pck;
        pck.reserve(dst.getSize());

        for (triton::uint32 index = 0; index < dst.getSize() / triton::size::word; index++) {
          uint32 high = (dst.getBitSize() - 1) - (index * triton::bitsize::word);
          uint32 low  = (dst.getBitSize() - triton::bitsize::word) - (index * triton::bitsize::word);
          pck.push_back(this->astCtxt->ite(
                          this->astCtxt->bvule(
                            this->astCtxt->extract(high, low, op1),
                            this->astCtxt->extract(high, low, op2)),
                          this->astCtxt->extract(high, low, op2),
                          this->astCtxt->extract(high, low, op1))
                       );
        }

        auto node = this->astCtxt->concat(pck);

        /* Create symbolic expression */
        auto expr = this->symbolicEngine->createSymbolicExpression(inst, node, dst, "PMAXUW operation");

        /* Apply the taint */
        expr->isTainted = this->taintEngine->taintUnion(dst, src);

        /* Update the symbolic control flow */
        this->controlFlow_s(inst);
      }


      void x86Semantics::pminsb_s(triton::arch::Instruction& inst) {
        auto& dst = inst.operands[0];
        auto& src = inst.operands[1];

        /* Create symbolic operands */
        auto op1 = this->symbolicEngine->getOperandAst(inst, dst);
        auto op2 = this->symbolicEngine->getOperandAst(inst, src);

        /* Create the semantics */
        std::vector<triton::ast::SharedAbstractNode> pck;
        pck.reserve(dst.getSize());

        for (triton::uint32 index = 0; index < dst.getSize(); index++) {
          uint32 high = (dst.getBitSize() - 1) - (index * triton::bitsize::byte);
          uint32 low  = (dst.getBitSize() - triton::bitsize::byte) - (index * triton::bitsize::byte);
          pck.push_back(this->astCtxt->ite(
                          this->astCtxt->bvsge(
                            this->astCtxt->extract(high, low, op1),
                            this->astCtxt->extract(high, low, op2)),
                          this->astCtxt->extract(high, low, op2),
                          this->astCtxt->extract(high, low, op1))
                       );
        }

        auto node = this->astCtxt->concat(pck);

        /* Create symbolic expression */
        auto expr = this->symbolicEngine->createSymbolicExpression(inst, node, dst, "PMINSB operation");

        /* Apply the taint */
        expr->isTainted = this->taintEngine->taintUnion(dst, src);

        /* Update the symbolic control flow */
        this->controlFlow_s(inst);
      }


      void x86Semantics::pminsd_s(triton::arch::Instruction& inst) {
        auto& dst = inst.operands[0];
        auto& src = inst.operands[1];

        /* Create symbolic operands */
        auto op1 = this->symbolicEngine->getOperandAst(inst, dst);
        auto op2 = this->symbolicEngine->getOperandAst(inst, src);

        /* Create the semantics */
        std::vector<triton::ast::SharedAbstractNode> pck;
        pck.reserve(dst.getSize());

        for (triton::uint32 index = 0; index < dst.getSize() / triton::size::dword; index++) {
          uint32 high = (dst.getBitSize() - 1) - (index * triton::bitsize::dword);
          uint32 low  = (dst.getBitSize() - triton::bitsize::dword) - (index * triton::bitsize::dword);
          pck.push_back(this->astCtxt->ite(
                          this->astCtxt->bvsge(
                            this->astCtxt->extract(high, low, op1),
                            this->astCtxt->extract(high, low, op2)),
                          this->astCtxt->extract(high, low, op2),
                          this->astCtxt->extract(high, low, op1))
                       );
        }

        auto node = this->astCtxt->concat(pck);

        /* Create symbolic expression */
        auto expr = this->symbolicEngine->createSymbolicExpression(inst, node, dst, "PMINSD operation");

        /* Apply the taint */
        expr->isTainted = this->taintEngine->taintUnion(dst, src);

        /* Update the symbolic control flow */
        this->controlFlow_s(inst);
      }


      void x86Semantics::pminsw_s(triton::arch::Instruction& inst) {
        auto& dst = inst.operands[0];
        auto& src = inst.operands[1];

        /* Create symbolic operands */
        auto op1 = this->symbolicEngine->getOperandAst(inst, dst);
        auto op2 = this->symbolicEngine->getOperandAst(inst, src);

        /* Create the semantics */
        std::vector<triton::ast::SharedAbstractNode> pck;
        pck.reserve(dst.getSize());

        for (triton::uint32 index = 0; index < dst.getSize() / triton::size::word; index++) {
          uint32 high = (dst.getBitSize() - 1) - (index * triton::bitsize::word);
          uint32 low  = (dst.getBitSize() - triton::bitsize::word) - (index * triton::bitsize::word);
          pck.push_back(this->astCtxt->ite(
                          this->astCtxt->bvsge(
                            this->astCtxt->extract(high, low, op1),
                            this->astCtxt->extract(high, low, op2)),
                          this->astCtxt->extract(high, low, op2),
                          this->astCtxt->extract(high, low, op1))
                       );
        }

        auto node = this->astCtxt->concat(pck);

        /* Create symbolic expression */
        auto expr = this->symbolicEngine->createSymbolicExpression(inst, node, dst, "PMINSW operation");

        /* Apply the taint */
        expr->isTainted = this->taintEngine->taintUnion(dst, src);

        /* Update the symbolic control flow */
        this->controlFlow_s(inst);
      }


      void x86Semantics::pminub_s(triton::arch::Instruction& inst) {
        auto& dst = inst.operands[0];
        auto& src = inst.operands[1];

        /* Create symbolic operands */
        auto op1 = this->symbolicEngine->getOperandAst(inst, dst);
        auto op2 = this->symbolicEngine->getOperandAst(inst, src);

        /* Create the semantics */
        std::vector<triton::ast::SharedAbstractNode> pck;
        pck.reserve(dst.getSize());

        for (triton::uint32 index = 0; index < dst.getSize(); index++) {
          uint32 high = (dst.getBitSize() - 1) - (index * triton::bitsize::byte);
          uint32 low  = (dst.getBitSize() - triton::bitsize::byte) - (index * triton::bitsize::byte);
          pck.push_back(this->astCtxt->ite(
                          this->astCtxt->bvuge(
                            this->astCtxt->extract(high, low, op1),
                            this->astCtxt->extract(high, low, op2)),
                          this->astCtxt->extract(high, low, op2),
                          this->astCtxt->extract(high, low, op1))
                       );
        }

        auto node = this->astCtxt->concat(pck);

        /* Create symbolic expression */
        auto expr = this->symbolicEngine->createSymbolicExpression(inst, node, dst, "PMINUB operation");

        /* Apply the taint */
        expr->isTainted = this->taintEngine->taintUnion(dst, src);

        /* Update the symbolic control flow */
        this->controlFlow_s(inst);
      }


      void x86Semantics::pminud_s(triton::arch::Instruction& inst) {
        auto& dst = inst.operands[0];
        auto& src = inst.operands[1];

        /* Create symbolic operands */
        auto op1 = this->symbolicEngine->getOperandAst(inst, dst);
        auto op2 = this->symbolicEngine->getOperandAst(inst, src);

        /* Create the semantics */
        std::vector<triton::ast::SharedAbstractNode> pck;
        pck.reserve(dst.getSize());

        for (triton::uint32 index = 0; index < dst.getSize() / triton::size::dword; index++) {
          uint32 high = (dst.getBitSize() - 1) - (index * triton::bitsize::dword);
          uint32 low  = (dst.getBitSize() - triton::bitsize::dword) - (index * triton::bitsize::dword);
          pck.push_back(this->astCtxt->ite(
                          this->astCtxt->bvuge(
                            this->astCtxt->extract(high, low, op1),
                            this->astCtxt->extract(high, low, op2)),
                          this->astCtxt->extract(high, low, op2),
                          this->astCtxt->extract(high, low, op1))
                       );
        }

        auto node = this->astCtxt->concat(pck);

        /* Create symbolic expression */
        auto expr = this->symbolicEngine->createSymbolicExpression(inst, node, dst, "PMINUD operation");

        /* Apply the taint */
        expr->isTainted = this->taintEngine->taintUnion(dst, src);

        /* Update the symbolic control flow */
        this->controlFlow_s(inst);
      }


      void x86Semantics::pminuw_s(triton::arch::Instruction& inst) {
        auto& dst = inst.operands[0];
        auto& src = inst.operands[1];

        /* Create symbolic operands */
        auto op1 = this->symbolicEngine->getOperandAst(inst, dst);
        auto op2 = this->symbolicEngine->getOperandAst(inst, src);

        /* Create the semantics */
        std::vector<triton::ast::SharedAbstractNode> pck;
        pck.reserve(dst.getSize());

        for (triton::uint32 index = 0; index < dst.getSize() / triton::size::word; index++) {
          uint32 high = (dst.getBitSize() - 1) - (index * triton::bitsize::word);
          uint32 low  = (dst.getBitSize() - triton::bitsize::word) - (index * triton::bitsize::word);
          pck.push_back(this->astCtxt->ite(
                          this->astCtxt->bvuge(
                            this->astCtxt->extract(high, low, op1),
                            this->astCtxt->extract(high, low, op2)),
                          this->astCtxt->extract(high, low, op2),
                          this->astCtxt->extract(high, low, op1))
                       );
        }

        auto node = this->astCtxt->concat(pck);

        /* Create symbolic expression */
        auto expr = this->symbolicEngine->createSymbolicExpression(inst, node, dst, "PMINUW operation");

        /* Apply the taint */
        expr->isTainted = this->taintEngine->taintUnion(dst, src);

        /* Update the symbolic control flow */
        this->controlFlow_s(inst);
      }


      void x86Semantics::pmovmskb_s(triton::arch::Instruction& inst) {
        auto& dst = inst.operands[0];
        auto& src = inst.operands[1];

        /* Create symbolic operands */
        auto op2 = this->symbolicEngine->getOperandAst(inst, src);

        /* Create the semantics */
        std::vector<triton::ast::SharedAbstractNode> mskb;
        mskb.reserve(16);

        switch (src.getSize()) {
          case triton::size::dqword:
            mskb.push_back(this->astCtxt->extract(127, 127, op2));
            mskb.push_back(this->astCtxt->extract(119, 119, op2));
            mskb.push_back(this->astCtxt->extract(111, 111, op2));
            mskb.push_back(this->astCtxt->extract(103, 103, op2));
            mskb.push_back(this->astCtxt->extract(95,  95,  op2));
            mskb.push_back(this->astCtxt->extract(87,  87,  op2));
            mskb.push_back(this->astCtxt->extract(79,  79,  op2));
            mskb.push_back(this->astCtxt->extract(71,  71,  op2));

          case triton::size::qword:
            mskb.push_back(this->astCtxt->extract(63,  63,  op2));
            mskb.push_back(this->astCtxt->extract(55,  55,  op2));
            mskb.push_back(this->astCtxt->extract(47,  47,  op2));
            mskb.push_back(this->astCtxt->extract(39,  39,  op2));
            mskb.push_back(this->astCtxt->extract(31,  31,  op2));
            mskb.push_back(this->astCtxt->extract(23,  23,  op2));
            mskb.push_back(this->astCtxt->extract(15,  15,  op2));
            mskb.push_back(this->astCtxt->extract(7,   7,   op2));
        }

        auto node = this->astCtxt->zx(
                      dst.getBitSize() - static_cast<triton::uint32>(mskb.size()),
                      this->astCtxt->concat(mskb)
                    );

        /* Create symbolic expression */
        auto expr = this->symbolicEngine->createSymbolicExpression(inst, node, dst, "PMOVMSKB operation");

        /* Apply the taint */
        expr->isTainted = this->taintEngine->taintAssignment(dst, src);

        /* Update the symbolic control flow */
        this->controlFlow_s(inst);
      }


      void x86Semantics::pmovsxbd_s(triton::arch::Instruction& inst) {
        auto& dst = inst.operands[0];
        auto& src = inst.operands[1];

        /* Create symbolic operands */
        auto op2 = this->symbolicEngine->getOperandAst(inst, src);

        /* Create the semantics */
        std::vector<triton::ast::SharedAbstractNode> pck;
        pck.reserve(4);

        pck.push_back(this->astCtxt->sx(triton::bitsize::dword - triton::bitsize::byte, this->astCtxt->extract(31, 24, op2)));
        pck.push_back(this->astCtxt->sx(triton::bitsize::dword - triton::bitsize::byte, this->astCtxt->extract(23, 16, op2)));
        pck.push_back(this->astCtxt->sx(triton::bitsize::dword - triton::bitsize::byte, this->astCtxt->extract(15, 8,  op2)));
        pck.push_back(this->astCtxt->sx(triton::bitsize::dword - triton::bitsize::byte, this->astCtxt->extract(7,  0,  op2)));

        auto node = this->astCtxt->concat(pck);

        /* Create symbolic expression */
        auto expr = this->symbolicEngine->createSymbolicExpression(inst, node, dst, "PMOVSXBD operation");

        /* Apply the taint */
        expr->isTainted = this->taintEngine->taintAssignment(dst, src);

        /* Update the symbolic control flow */
        this->controlFlow_s(inst);
      }


      void x86Semantics::pmovsxbq_s(triton::arch::Instruction& inst) {
        auto& dst = inst.operands[0];
        auto& src = inst.operands[1];

        /* Create symbolic operands */
        auto op2 = this->symbolicEngine->getOperandAst(inst, src);

        /* Create the semantics */
        std::vector<triton::ast::SharedAbstractNode> pck;
        pck.reserve(2);

        pck.push_back(this->astCtxt->sx(triton::bitsize::qword - triton::bitsize::byte, this->astCtxt->extract(15, 8,  op2)));
        pck.push_back(this->astCtxt->sx(triton::bitsize::qword - triton::bitsize::byte, this->astCtxt->extract(7,  0,  op2)));

        auto node = this->astCtxt->concat(pck);

        /* Create symbolic expression */
        auto expr = this->symbolicEngine->createSymbolicExpression(inst, node, dst, "PMOVSXBQ operation");

        /* Apply the taint */
        expr->isTainted = this->taintEngine->taintAssignment(dst, src);

        /* Update the symbolic control flow */
        this->controlFlow_s(inst);
      }


      void x86Semantics::pmovsxbw_s(triton::arch::Instruction& inst) {
        auto& dst = inst.operands[0];
        auto& src = inst.operands[1];

        /* Create symbolic operands */
        auto op2 = this->symbolicEngine->getOperandAst(inst, src);

        /* Create the semantics */
        std::vector<triton::ast::SharedAbstractNode> pck;
        pck.reserve(8);

        pck.push_back(this->astCtxt->sx(triton::bitsize::word - triton::bitsize::byte, this->astCtxt->extract(63, 56, op2)));
        pck.push_back(this->astCtxt->sx(triton::bitsize::word - triton::bitsize::byte, this->astCtxt->extract(55, 48, op2)));
        pck.push_back(this->astCtxt->sx(triton::bitsize::word - triton::bitsize::byte, this->astCtxt->extract(47, 40, op2)));
        pck.push_back(this->astCtxt->sx(triton::bitsize::word - triton::bitsize::byte, this->astCtxt->extract(39, 32, op2)));
        pck.push_back(this->astCtxt->sx(triton::bitsize::word - triton::bitsize::byte, this->astCtxt->extract(31, 24, op2)));
        pck.push_back(this->astCtxt->sx(triton::bitsize::word - triton::bitsize::byte, this->astCtxt->extract(23, 16, op2)));
        pck.push_back(this->astCtxt->sx(triton::bitsize::word - triton::bitsize::byte, this->astCtxt->extract(15, 8,  op2)));
        pck.push_back(this->astCtxt->sx(triton::bitsize::word - triton::bitsize::byte, this->astCtxt->extract(7,  0,  op2)));

        auto node = this->astCtxt->concat(pck);

        /* Create symbolic expression */
        auto expr = this->symbolicEngine->createSymbolicExpression(inst, node, dst, "PMOVSXBW operation");

        /* Apply the taint */
        expr->isTainted = this->taintEngine->taintAssignment(dst, src);

        /* Update the symbolic control flow */
        this->controlFlow_s(inst);
      }


      void x86Semantics::pmovsxdq_s(triton::arch::Instruction& inst) {
        auto& dst = inst.operands[0];
        auto& src = inst.operands[1];

        /* Create symbolic operands */
        auto op2 = this->symbolicEngine->getOperandAst(inst, src);

        /* Create the semantics */
        std::vector<triton::ast::SharedAbstractNode> pck;
        pck.reserve(2);

        pck.push_back(this->astCtxt->sx(triton::bitsize::qword - triton::bitsize::dword, this->astCtxt->extract(63, 32, op2)));
        pck.push_back(this->astCtxt->sx(triton::bitsize::qword - triton::bitsize::dword, this->astCtxt->extract(31, 0,  op2)));

        auto node = this->astCtxt->concat(pck);

        /* Create symbolic expression */
        auto expr = this->symbolicEngine->createSymbolicExpression(inst, node, dst, "PMOVSXDQ operation");

        /* Apply the taint */
        expr->isTainted = this->taintEngine->taintAssignment(dst, src);

        /* Update the symbolic control flow */
        this->controlFlow_s(inst);
      }


      void x86Semantics::pmovsxwd_s(triton::arch::Instruction& inst) {
        auto& dst = inst.operands[0];
        auto& src = inst.operands[1];

        /* Create symbolic operands */
        auto op2 = this->symbolicEngine->getOperandAst(inst, src);

        /* Create the semantics */
        std::vector<triton::ast::SharedAbstractNode> pck;
        pck.reserve(4);

        pck.push_back(this->astCtxt->sx(triton::bitsize::dword - triton::bitsize::word, this->astCtxt->extract(63, 48, op2)));
        pck.push_back(this->astCtxt->sx(triton::bitsize::dword - triton::bitsize::word, this->astCtxt->extract(47, 32, op2)));
        pck.push_back(this->astCtxt->sx(triton::bitsize::dword - triton::bitsize::word, this->astCtxt->extract(31, 16, op2)));
        pck.push_back(this->astCtxt->sx(triton::bitsize::dword - triton::bitsize::word, this->astCtxt->extract(15, 0,  op2)));

        auto node = this->astCtxt->concat(pck);

        /* Create symbolic expression */
        auto expr = this->symbolicEngine->createSymbolicExpression(inst, node, dst, "PMOVSXWD operation");

        /* Apply the taint */
        expr->isTainted = this->taintEngine->taintAssignment(dst, src);

        /* Update the symbolic control flow */
        this->controlFlow_s(inst);
      }


      void x86Semantics::pmovsxwq_s(triton::arch::Instruction& inst) {
        auto& dst = inst.operands[0];
        auto& src = inst.operands[1];

        /* Create symbolic operands */
        auto op2 = this->symbolicEngine->getOperandAst(inst, src);

        /* Create the semantics */
        std::vector<triton::ast::SharedAbstractNode> pck;
        pck.reserve(2);

        pck.push_back(this->astCtxt->sx(triton::bitsize::qword - triton::bitsize::word, this->astCtxt->extract(31, 16, op2)));
        pck.push_back(this->astCtxt->sx(triton::bitsize::qword - triton::bitsize::word, this->astCtxt->extract(15, 0,  op2)));

        auto node = this->astCtxt->concat(pck);

        /* Create symbolic expression */
        auto expr = this->symbolicEngine->createSymbolicExpression(inst, node, dst, "PMOVSXWQ operation");

        /* Apply the taint */
        expr->isTainted = this->taintEngine->taintAssignment(dst, src);

        /* Update the symbolic control flow */
        this->controlFlow_s(inst);
      }


      void x86Semantics::pmovzxbd_s(triton::arch::Instruction& inst) {
        auto& dst = inst.operands[0];
        auto& src = inst.operands[1];

        /* Create symbolic operands */
        auto op2 = this->symbolicEngine->getOperandAst(inst, src);

        /* Create the semantics */
        std::vector<triton::ast::SharedAbstractNode> pck;
        pck.reserve(4);

        pck.push_back(this->astCtxt->zx(triton::bitsize::dword - triton::bitsize::byte, this->astCtxt->extract(31, 24, op2)));
        pck.push_back(this->astCtxt->zx(triton::bitsize::dword - triton::bitsize::byte, this->astCtxt->extract(23, 16, op2)));
        pck.push_back(this->astCtxt->zx(triton::bitsize::dword - triton::bitsize::byte, this->astCtxt->extract(15, 8,  op2)));
        pck.push_back(this->astCtxt->zx(triton::bitsize::dword - triton::bitsize::byte, this->astCtxt->extract(7,  0,  op2)));

        auto node = this->astCtxt->concat(pck);

        /* Create symbolic expression */
        auto expr = this->symbolicEngine->createSymbolicExpression(inst, node, dst, "PMOVZXBD operation");

        /* Apply the taint */
        expr->isTainted = this->taintEngine->taintAssignment(dst, src);

        /* Update the symbolic control flow */
        this->controlFlow_s(inst);
      }


      void x86Semantics::pmovzxbq_s(triton::arch::Instruction& inst) {
        auto& dst = inst.operands[0];
        auto& src = inst.operands[1];

        /* Create symbolic operands */
        auto op2 = this->symbolicEngine->getOperandAst(inst, src);

        /* Create the semantics */
        std::vector<triton::ast::SharedAbstractNode> pck;
        pck.reserve(2);

        pck.push_back(this->astCtxt->zx(triton::bitsize::qword - triton::bitsize::byte, this->astCtxt->extract(15, 8,  op2)));
        pck.push_back(this->astCtxt->zx(triton::bitsize::qword - triton::bitsize::byte, this->astCtxt->extract(7,  0,  op2)));

        auto node = this->astCtxt->concat(pck);

        /* Create symbolic expression */
        auto expr = this->symbolicEngine->createSymbolicExpression(inst, node, dst, "PMOVZXBQ operation");

        /* Apply the taint */
        expr->isTainted = this->taintEngine->taintAssignment(dst, src);

        /* Update the symbolic control flow */
        this->controlFlow_s(inst);
      }


      void x86Semantics::pmovzxbw_s(triton::arch::Instruction& inst) {
        auto& dst = inst.operands[0];
        auto& src = inst.operands[1];

        /* Create symbolic operands */
        auto op2 = this->symbolicEngine->getOperandAst(inst, src);

        /* Create the semantics */
        std::vector<triton::ast::SharedAbstractNode> pck;
        pck.reserve(8);

        pck.push_back(this->astCtxt->zx(triton::bitsize::word - triton::bitsize::byte, this->astCtxt->extract(63, 56, op2)));
        pck.push_back(this->astCtxt->zx(triton::bitsize::word - triton::bitsize::byte, this->astCtxt->extract(55, 48, op2)));
        pck.push_back(this->astCtxt->zx(triton::bitsize::word - triton::bitsize::byte, this->astCtxt->extract(47, 40, op2)));
        pck.push_back(this->astCtxt->zx(triton::bitsize::word - triton::bitsize::byte, this->astCtxt->extract(39, 32, op2)));
        pck.push_back(this->astCtxt->zx(triton::bitsize::word - triton::bitsize::byte, this->astCtxt->extract(31, 24, op2)));
        pck.push_back(this->astCtxt->zx(triton::bitsize::word - triton::bitsize::byte, this->astCtxt->extract(23, 16, op2)));
        pck.push_back(this->astCtxt->zx(triton::bitsize::word - triton::bitsize::byte, this->astCtxt->extract(15, 8,  op2)));
        pck.push_back(this->astCtxt->zx(triton::bitsize::word - triton::bitsize::byte, this->astCtxt->extract(7,  0,  op2)));

        auto node = this->astCtxt->concat(pck);

        /* Create symbolic expression */
        auto expr = this->symbolicEngine->createSymbolicExpression(inst, node, dst, "PMOVZXBW operation");

        /* Apply the taint */
        expr->isTainted = this->taintEngine->taintAssignment(dst, src);

        /* Update the symbolic control flow */
        this->controlFlow_s(inst);
      }


      void x86Semantics::pmovzxdq_s(triton::arch::Instruction& inst) {
        auto& dst = inst.operands[0];
        auto& src = inst.operands[1];

        /* Create symbolic operands */
        auto op2 = this->symbolicEngine->getOperandAst(inst, src);

        /* Create the semantics */
        std::vector<triton::ast::SharedAbstractNode> pck;
        pck.reserve(2);

        pck.push_back(this->astCtxt->zx(triton::bitsize::qword - triton::bitsize::dword, this->astCtxt->extract(63, 32, op2)));
        pck.push_back(this->astCtxt->zx(triton::bitsize::qword - triton::bitsize::dword, this->astCtxt->extract(31, 0,  op2)));

        auto node = this->astCtxt->concat(pck);

        /* Create symbolic expression */
        auto expr = this->symbolicEngine->createSymbolicExpression(inst, node, dst, "PMOVZXDQ operation");

        /* Apply the taint */
        expr->isTainted = this->taintEngine->taintAssignment(dst, src);

        /* Update the symbolic control flow */
        this->controlFlow_s(inst);
      }


      void x86Semantics::pmovzxwd_s(triton::arch::Instruction& inst) {
        auto& dst = inst.operands[0];
        auto& src = inst.operands[1];

        /* Create symbolic operands */
        auto op2 = this->symbolicEngine->getOperandAst(inst, src);

        /* Create the semantics */
        std::vector<triton::ast::SharedAbstractNode> pck;
        pck.reserve(4);

        pck.push_back(this->astCtxt->zx(triton::bitsize::dword - triton::bitsize::word, this->astCtxt->extract(63, 48, op2)));
        pck.push_back(this->astCtxt->zx(triton::bitsize::dword - triton::bitsize::word, this->astCtxt->extract(47, 32, op2)));
        pck.push_back(this->astCtxt->zx(triton::bitsize::dword - triton::bitsize::word, this->astCtxt->extract(31, 16, op2)));
        pck.push_back(this->astCtxt->zx(triton::bitsize::dword - triton::bitsize::word, this->astCtxt->extract(15, 0,  op2)));

        auto node = this->astCtxt->concat(pck);

        /* Create symbolic expression */
        auto expr = this->symbolicEngine->createSymbolicExpression(inst, node, dst, "PMOVZXWD operation");

        /* Apply the taint */
        expr->isTainted = this->taintEngine->taintAssignment(dst, src);

        /* Update the symbolic control flow */
        this->controlFlow_s(inst);
      }


      void x86Semantics::pmovzxwq_s(triton::arch::Instruction& inst) {
        auto& dst = inst.operands[0];
        auto& src = inst.operands[1];

        /* Create symbolic operands */
        auto op2 = this->symbolicEngine->getOperandAst(inst, src);

        /* Create the semantics */
        std::vector<triton::ast::SharedAbstractNode> pck;
        pck.reserve(2);

        pck.push_back(this->astCtxt->zx(triton::bitsize::qword - triton::bitsize::word, this->astCtxt->extract(31, 16, op2)));
        pck.push_back(this->astCtxt->zx(triton::bitsize::qword - triton::bitsize::word, this->astCtxt->extract(15, 0,  op2)));

        auto node = this->astCtxt->concat(pck);

        /* Create symbolic expression */
        auto expr = this->symbolicEngine->createSymbolicExpression(inst, node, dst, "PMOVZXWQ operation");

        /* Apply the taint */
        expr->isTainted = this->taintEngine->taintAssignment(dst, src);

        /* Update the symbolic control flow */
        this->controlFlow_s(inst);
      }


      void x86Semantics::pmulhw_s(triton::arch::Instruction& inst) {
        auto& dst = inst.operands[0];
        auto& src = inst.operands[1];

        /* Create symbolic operands */
        auto op1 = this->symbolicEngine->getOperandAst(inst, dst);
        auto op2 = this->symbolicEngine->getOperandAst(inst, src);

        /* Create the semantics */
        std::vector<triton::ast::SharedAbstractNode> pck;
        pck.reserve(dst.getSize() / triton::size::word);

        for (triton::uint32 i = 0; i < dst.getSize() / triton::size::word; ++i) {
          uint32 high = (dst.getBitSize() - 1) - (i * triton::bitsize::word);
          uint32 low = (dst.getBitSize() - triton::bitsize::word) - (i * triton::bitsize::word);
          auto n1 = this->astCtxt->sx(triton::bitsize::word, this->astCtxt->extract(high, low, op1));
          auto n2 = this->astCtxt->sx(triton::bitsize::word, this->astCtxt->extract(high, low, op2));
          auto node = this->astCtxt->extract(triton::bitsize::dword - 1, triton::bitsize::word, this->astCtxt->bvmul(n1, n2));
          pck.push_back(node);
        }
        auto node = this->astCtxt->concat(pck);

        /* Create symbolic expression */
        auto expr = this->symbolicEngine->createSymbolicExpression(inst, node, dst, "PMULHW operation");

        /* Apply the taint */
        expr->isTainted = this->taintEngine->taintUnion(dst, src);

        /* Update the symbolic control flow */
        this->controlFlow_s(inst);
      }


      void x86Semantics::pmulld_s(triton::arch::Instruction& inst) {
        auto& dst = inst.operands[0];
        auto& src = inst.operands[1];

        /* Create symbolic operands */
        auto op1 = this->symbolicEngine->getOperandAst(inst, dst);
        auto op2 = this->symbolicEngine->getOperandAst(inst, src);

        /* Create the semantics */
        std::vector<triton::ast::SharedAbstractNode> pck;
        pck.reserve(dst.getSize() / triton::size::dword);

        for (triton::uint32 i = 0; i < dst.getSize() / triton::size::dword; ++i) {
          uint32 high = (dst.getBitSize() - 1) - (i * triton::bitsize::dword);
          uint32 low = (dst.getBitSize() - triton::bitsize::dword) - (i * triton::bitsize::dword);
          auto n1 = this->astCtxt->sx(triton::bitsize::dword, this->astCtxt->extract(high, low, op1));
          auto n2 = this->astCtxt->sx(triton::bitsize::dword, this->astCtxt->extract(high, low, op2));
          auto node = this->astCtxt->extract(triton::bitsize::dword - 1, 0, this->astCtxt->bvmul(n1, n2));
          pck.push_back(node);
        }
        auto node = this->astCtxt->concat(pck);

        /* Create symbolic expression */
        auto expr = this->symbolicEngine->createSymbolicExpression(inst, node, dst, "PMULLD operation");

        /* Apply the taint */
        expr->isTainted = this->taintEngine->taintUnion(dst, src);

        /* Update the symbolic control flow */
        this->controlFlow_s(inst);
      }


      void x86Semantics::pmullw_s(triton::arch::Instruction& inst) {
        auto& dst = inst.operands[0];
        auto& src = inst.operands[1];

        /* Create symbolic operands */
        auto op1 = this->symbolicEngine->getOperandAst(inst, dst);
        auto op2 = this->symbolicEngine->getOperandAst(inst, src);

        /* Create the semantics */
        std::vector<triton::ast::SharedAbstractNode> pck;
        pck.reserve(dst.getSize() / triton::size::word);

        for (triton::uint32 i = 0; i < dst.getSize() / triton::size::word; ++i) {
          uint32 high = (dst.getBitSize() - 1) - (i * triton::bitsize::word);
          uint32 low = (dst.getBitSize() - triton::bitsize::word) - (i * triton::bitsize::word);
          auto n1 = this->astCtxt->sx(triton::bitsize::word, this->astCtxt->extract(high, low, op1));
          auto n2 = this->astCtxt->sx(triton::bitsize::word, this->astCtxt->extract(high, low, op2));
          auto node = this->astCtxt->extract(triton::bitsize::word - 1, 0, this->astCtxt->bvmul(n1, n2));
          pck.push_back(node);
        }
        auto node = this->astCtxt->concat(pck);

        /* Create symbolic expression */
        auto expr = this->symbolicEngine->createSymbolicExpression(inst, node, dst, "PMULLW operation");

        /* Apply the taint */
        expr->isTainted = this->taintEngine->taintUnion(dst, src);

        /* Update the symbolic control flow */
        this->controlFlow_s(inst);
      }


      void x86Semantics::pmuludq_s(triton::arch::Instruction& inst) {
        triton::ast::SharedAbstractNode node = nullptr;
        auto& dst = inst.operands[0];
        auto& src = inst.operands[1];

        /* Create symbolic operands */
        auto op1 = this->symbolicEngine->getOperandAst(inst, dst);
        auto op2 = this->symbolicEngine->getOperandAst(inst, src);

        /* Create the semantics */
        switch (dst.getBitSize()) {
          case triton::bitsize::qword: {
            auto n1 = this->astCtxt->zx(triton::bitsize::dword, this->astCtxt->extract(triton::bitsize::dword-1, 0, op1));
            auto n2 = this->astCtxt->zx(triton::bitsize::dword, this->astCtxt->extract(triton::bitsize::dword-1, 0, op2));
            node = this->astCtxt->bvmul(n1, n2);
            break;
          }

          case triton::bitsize::dqword: {
            std::vector<triton::ast::SharedAbstractNode> pck;
            pck.reserve(2);

            auto n1 = this->astCtxt->zx(triton::bitsize::dword, this->astCtxt->extract(triton::bitsize::dword-1, 0, op1));
            auto n2 = this->astCtxt->zx(triton::bitsize::dword, this->astCtxt->extract(triton::bitsize::dword-1, 0, op2));

            auto n3 = this->astCtxt->zx(triton::bitsize::dword, this->astCtxt->extract(triton::bitsize::qword+triton::bitsize::dword-1, triton::bitsize::qword, op1));
            auto n4 = this->astCtxt->zx(triton::bitsize::dword, this->astCtxt->extract(triton::bitsize::qword+triton::bitsize::dword-1, triton::bitsize::qword, op2));

            pck.push_back(this->astCtxt->bvmul(n3, n4));
            pck.push_back(this->astCtxt->bvmul(n1, n2));

            node = this->astCtxt->concat(pck);
            break;
          }

          default:
            throw triton::exceptions::Semantics("x86Semantics::pmuludq_s(): Invalid operand size.");
        }

        /* Create symbolic expression */
        auto expr = this->symbolicEngine->createSymbolicExpression(inst, node, dst, "PMULUDQ operation");

        /* Apply the taint */
        expr->isTainted = this->taintEngine->taintUnion(dst, src);

        /* Update the symbolic control flow */
        this->controlFlow_s(inst);
        return;
      }


      void x86Semantics::popcnt_s(triton::arch::Instruction& inst) {
        auto& dst = inst.operands[0];
        auto& src = inst.operands[1];

        /* Create symbolic operands */
        auto op1 = this->symbolicEngine->getOperandAst(inst, dst);
        auto op2 = this->symbolicEngine->getOperandAst(inst, src);

        /* Create the semantics */
        auto node = this->astCtxt->bv(0, dst.getBitSize());
        for (triton::uint32 i = 0; i < src.getBitSize(); ++i) {
          node = this->astCtxt->bvadd(
                   node,
                   this->astCtxt->zx(dst.getBitSize() - 1, this->astCtxt->extract(i, i, op2))
                 );
        }

        /* Create symbolic expression */
        auto expr = this->symbolicEngine->createSymbolicExpression(inst, node, dst, "POPCNT operation");

        /* Spread taint */
        expr->isTainted = this->taintEngine->taintAssignment(dst, src);

        /* Update symbolic flags */
        this->clearFlag_s(inst, this->architecture->getRegister(ID_REG_X86_OF),
                          "Clears overflow flag");
        this->clearFlag_s(inst, this->architecture->getRegister(ID_REG_X86_SF),
                          "Clears sign flag");
        this->clearFlag_s(inst, this->architecture->getRegister(ID_REG_X86_AF),
                          "Clears auxiliary flag");
        this->clearFlag_s(inst, this->architecture->getRegister(ID_REG_X86_CF),
                          "Clears carry flag");
        this->clearFlag_s(inst, this->architecture->getRegister(ID_REG_X86_PF),
                          "Clears parity flag");
        this->zf_s(inst, expr, dst, true);

        /* Update the symbolic control flow */
        this->controlFlow_s(inst);
      }


      void x86Semantics::pop_s(triton::arch::Instruction& inst) {
        bool  stackRelative = false;
        auto  stack         = this->architecture->getStackPointer();
        auto  stackValue    = static_cast<triton::uint64>(this->architecture->getConcreteRegisterValue(stack));
        auto& dst           = inst.operands[0];
        auto  src           = triton::arch::OperandWrapper(triton::arch::MemoryAccess(stackValue, dst.getSize()));

        /* Create symbolic operands */
        auto op1 = this->symbolicEngine->getOperandAst(inst, src);

        /* Create the semantics */
        auto node = op1;

        /*
         * Create the semantics - side effect
         *
         * Intel: If the ESP register is used as a base register for addressing a destination operand in
         * memory, the POP instruction computes the effective address of the operand after it increments
         * the ESP register.
         */
        if (dst.getType() == triton::arch::OP_MEM) {
          const triton::arch::Register& base = dst.getMemory().getConstBaseRegister();
          /* Check if the base register is the stack pointer */
          if (this->architecture->isRegisterValid(base) && this->architecture->getParentRegister(base) == stack) {
            /* Align the stack */
            alignAddStack_s(inst, src.getSize());
            /* Re-initialize the memory access */
            this->symbolicEngine->initLeaAst(dst.getMemory());
            stackRelative = true;
          }
        }

        /*
         * Create the semantics - side effect
         *
         * Don't increment SP if the destination register is SP.
         */
        else if (dst.getType() == triton::arch::OP_REG) {
          if (this->architecture->getParentRegister(dst.getRegister()) == stack) {
            stackRelative = true;
          }
        }

        /* Create symbolic expression */
        auto expr = this->symbolicEngine->createSymbolicExpression(inst, node, dst, "POP operation");

        /* Spread taint */
        expr->isTainted = this->taintEngine->taintAssignment(dst, src);

        /* Create the semantics - side effect */
        if (!stackRelative)
          alignAddStack_s(inst, src.getSize());

        /* Update the symbolic control flow */
        this->controlFlow_s(inst);
      }


      void x86Semantics::popal_s(triton::arch::Instruction& inst) {
        auto stack      = this->architecture->getStackPointer();
        auto stackValue = static_cast<triton::uint64>(this->architecture->getConcreteRegisterValue(stack));
        auto dst1       = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_EDI));
        auto dst2       = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_ESI));
        auto dst3       = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_EBP));
        auto dst4       = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_EBX));
        auto dst5       = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_EDX));
        auto dst6       = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_ECX));
        auto dst7       = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_EAX));
        auto src1       = triton::arch::OperandWrapper(triton::arch::MemoryAccess(stackValue+(stack.getSize() * 0), stack.getSize()));
        auto src2       = triton::arch::OperandWrapper(triton::arch::MemoryAccess(stackValue+(stack.getSize() * 1), stack.getSize()));
        auto src3       = triton::arch::OperandWrapper(triton::arch::MemoryAccess(stackValue+(stack.getSize() * 2), stack.getSize()));
        /* stack.getSize() * 3 (ESP) is voluntarily omitted */
        auto src4       = triton::arch::OperandWrapper(triton::arch::MemoryAccess(stackValue+(stack.getSize() * 4), stack.getSize()));
        auto src5       = triton::arch::OperandWrapper(triton::arch::MemoryAccess(stackValue+(stack.getSize() * 5), stack.getSize()));
        auto src6       = triton::arch::OperandWrapper(triton::arch::MemoryAccess(stackValue+(stack.getSize() * 6), stack.getSize()));
        auto src7       = triton::arch::OperandWrapper(triton::arch::MemoryAccess(stackValue+(stack.getSize() * 7), stack.getSize()));

        /* Create symbolic operands and semantics */
        auto node1 = this->symbolicEngine->getOperandAst(inst, src1);
        auto node2 = this->symbolicEngine->getOperandAst(inst, src2);
        auto node3 = this->symbolicEngine->getOperandAst(inst, src3);
        auto node4 = this->symbolicEngine->getOperandAst(inst, src4);
        auto node5 = this->symbolicEngine->getOperandAst(inst, src5);
        auto node6 = this->symbolicEngine->getOperandAst(inst, src6);
        auto node7 = this->symbolicEngine->getOperandAst(inst, src7);

        /* Create symbolic expression */
        auto expr1 = this->symbolicEngine->createSymbolicExpression(inst, node1, dst1, "POPAL EDI operation");
        auto expr2 = this->symbolicEngine->createSymbolicExpression(inst, node2, dst2, "POPAL ESI operation");
        auto expr3 = this->symbolicEngine->createSymbolicExpression(inst, node3, dst3, "POPAL EBP operation");
        auto expr4 = this->symbolicEngine->createSymbolicExpression(inst, node4, dst4, "POPAL EBX operation");
        auto expr5 = this->symbolicEngine->createSymbolicExpression(inst, node5, dst5, "POPAL EDX operation");
        auto expr6 = this->symbolicEngine->createSymbolicExpression(inst, node6, dst6, "POPAL ECX operation");
        auto expr7 = this->symbolicEngine->createSymbolicExpression(inst, node7, dst7, "POPAL EAX operation");

        /* Spread taint */
        expr1->isTainted = this->taintEngine->taintAssignment(dst1, src1);
        expr2->isTainted = this->taintEngine->taintAssignment(dst2, src2);
        expr3->isTainted = this->taintEngine->taintAssignment(dst3, src3);
        expr4->isTainted = this->taintEngine->taintAssignment(dst4, src4);
        expr5->isTainted = this->taintEngine->taintAssignment(dst5, src5);
        expr6->isTainted = this->taintEngine->taintAssignment(dst6, src6);
        expr7->isTainted = this->taintEngine->taintAssignment(dst7, src7);

        /* Create the semantics - side effect */
        alignAddStack_s(inst, stack.getSize() * 8);

        /* Update the symbolic control flow */
        this->controlFlow_s(inst);
      }


      void x86Semantics::popf_s(triton::arch::Instruction& inst) {
        auto  stack      = this->architecture->getStackPointer();
        auto  stackValue = static_cast<triton::uint64>(this->architecture->getConcreteRegisterValue(stack));
        auto  dst1       = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_CF));
        auto  dst2       = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_PF));
        auto  dst3       = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_AF));
        auto  dst4       = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_ZF));
        auto  dst5       = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_SF));
        auto  dst6       = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_TF));
        auto  dst7       = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_IF));
        auto  dst8       = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_DF));
        auto  dst9       = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_OF));
        auto  dst10      = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_NT));
        auto  src        = triton::arch::OperandWrapper(triton::arch::MemoryAccess(stackValue, stack.getSize()));

        /* Create symbolic operands */
        auto op1 = this->symbolicEngine->getOperandAst(inst, src);

        /* Create the semantics */
        auto node1  = this->astCtxt->extract(0,  0,  op1);
        auto node2  = this->astCtxt->extract(2,  2,  op1);
        auto node3  = this->astCtxt->extract(4,  4,  op1);
        auto node4  = this->astCtxt->extract(6,  6,  op1);
        auto node5  = this->astCtxt->extract(7,  7,  op1);
        auto node6  = this->astCtxt->extract(8,  8,  op1);
        auto node7  = this->astCtxt->bvtrue(); /* IF true? */
        auto node8  = this->astCtxt->extract(10, 10, op1);
        auto node9  = this->astCtxt->extract(11, 11, op1);
        /* IOPL don't support */
        auto node10 = this->astCtxt->extract(14, 14, op1);

        /* Create symbolic expression */
        auto expr1  = this->symbolicEngine->createSymbolicExpression(inst, node1, dst1.getRegister(),   "POPF CF operation");
        auto expr2  = this->symbolicEngine->createSymbolicExpression(inst, node2, dst2.getRegister(),   "POPF PF operation");
        auto expr3  = this->symbolicEngine->createSymbolicExpression(inst, node3, dst3.getRegister(),   "POPF AF operation");
        auto expr4  = this->symbolicEngine->createSymbolicExpression(inst, node4, dst4.getRegister(),   "POPF ZF operation");
        auto expr5  = this->symbolicEngine->createSymbolicExpression(inst, node5, dst5.getRegister(),   "POPF SF operation");
        auto expr6  = this->symbolicEngine->createSymbolicExpression(inst, node6, dst6.getRegister(),   "POPF TF operation");
        auto expr7  = this->symbolicEngine->createSymbolicExpression(inst, node7, dst7.getRegister(),   "POPF IF operation");
        auto expr8  = this->symbolicEngine->createSymbolicExpression(inst, node8, dst8.getRegister(),   "POPF DF operation");
        auto expr9  = this->symbolicEngine->createSymbolicExpression(inst, node9, dst9.getRegister(),   "POPF OF operation");
        auto expr10 = this->symbolicEngine->createSymbolicExpression(inst, node10, dst10.getRegister(), "POPF NT operation");

        /* Spread taint */
        expr1->isTainted  = this->taintEngine->taintAssignment(dst1, src);
        expr2->isTainted  = this->taintEngine->taintAssignment(dst2, src);
        expr3->isTainted  = this->taintEngine->taintAssignment(dst3, src);
        expr4->isTainted  = this->taintEngine->taintAssignment(dst4, src);
        expr5->isTainted  = this->taintEngine->taintAssignment(dst5, src);
        expr6->isTainted  = this->taintEngine->taintAssignment(dst6, src);
        expr7->isTainted  = this->taintEngine->taintAssignment(dst7, src);
        expr8->isTainted  = this->taintEngine->taintAssignment(dst8, src);
        expr9->isTainted  = this->taintEngine->taintAssignment(dst9, src);
        expr10->isTainted = this->taintEngine->taintAssignment(dst10, src);

        /* Create the semantics - side effect */
        alignAddStack_s(inst, src.getSize());

        /* Update the symbolic control flow */
        this->controlFlow_s(inst);
      }


      void x86Semantics::popfd_s(triton::arch::Instruction& inst) {
        auto  stack      = this->architecture->getStackPointer();
        auto  stackValue = static_cast<triton::uint64>(this->architecture->getConcreteRegisterValue(stack));
        auto  dst1       = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_CF));
        auto  dst2       = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_PF));
        auto  dst3       = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_AF));
        auto  dst4       = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_ZF));
        auto  dst5       = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_SF));
        auto  dst6       = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_TF));
        auto  dst7       = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_IF));
        auto  dst8       = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_DF));
        auto  dst9       = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_OF));
        auto  dst10      = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_NT));
        auto  dst11      = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_RF));
        auto  dst12      = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_AC));
        auto  dst13      = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_ID));
        auto  src        = triton::arch::OperandWrapper(triton::arch::MemoryAccess(stackValue, stack.getSize()));

        /* Create symbolic operands */
        auto op1 = this->symbolicEngine->getOperandAst(inst, src);

        /* Create the semantics */
        auto node1  = this->astCtxt->extract(0,  0,  op1);
        auto node2  = this->astCtxt->extract(2,  2,  op1);
        auto node3  = this->astCtxt->extract(4,  4,  op1);
        auto node4  = this->astCtxt->extract(6,  6,  op1);
        auto node5  = this->astCtxt->extract(7,  7,  op1);
        auto node6  = this->astCtxt->extract(8,  8,  op1);
        auto node7  = this->astCtxt->bvtrue(); /* IF true? */
        auto node8  = this->astCtxt->extract(10, 10, op1);
        auto node9  = this->astCtxt->extract(11, 11, op1);
        /* IOPL don't support */
        auto node10 = this->astCtxt->extract(14, 14, op1);
        auto node11 = this->astCtxt->bvfalse(); /* RF clear */
        /* VM not changed */
        auto node12 = this->astCtxt->extract(18, 18, op1);
        /* VIP not changed */
        /* VIF not changed */
        auto node13 = this->astCtxt->extract(21, 21, op1);

        /* Create symbolic expression */
        auto expr1  = this->symbolicEngine->createSymbolicExpression(inst, node1, dst1.getRegister(),   "POPFD CF operation");
        auto expr2  = this->symbolicEngine->createSymbolicExpression(inst, node2, dst2.getRegister(),   "POPFD PF operation");
        auto expr3  = this->symbolicEngine->createSymbolicExpression(inst, node3, dst3.getRegister(),   "POPFD AF operation");
        auto expr4  = this->symbolicEngine->createSymbolicExpression(inst, node4, dst4.getRegister(),   "POPFD ZF operation");
        auto expr5  = this->symbolicEngine->createSymbolicExpression(inst, node5, dst5.getRegister(),   "POPFD SF operation");
        auto expr6  = this->symbolicEngine->createSymbolicExpression(inst, node6, dst6.getRegister(),   "POPFD TF operation");
        auto expr7  = this->symbolicEngine->createSymbolicExpression(inst, node7, dst7.getRegister(),   "POPFD IF operation");
        auto expr8  = this->symbolicEngine->createSymbolicExpression(inst, node8, dst8.getRegister(),   "POPFD DF operation");
        auto expr9  = this->symbolicEngine->createSymbolicExpression(inst, node9, dst9.getRegister(),   "POPFD OF operation");
        auto expr10 = this->symbolicEngine->createSymbolicExpression(inst, node10, dst10.getRegister(), "POPFD NT operation");
        auto expr11 = this->symbolicEngine->createSymbolicExpression(inst, node11, dst11.getRegister(), "POPFD RF operation");
        auto expr12 = this->symbolicEngine->createSymbolicExpression(inst, node12, dst12.getRegister(), "POPFD AC operation");
        auto expr13 = this->symbolicEngine->createSymbolicExpression(inst, node13, dst13.getRegister(), "POPFD ID operation");

        /* Spread taint */
        expr1->isTainted  = this->taintEngine->taintAssignment(dst1, src);
        expr2->isTainted  = this->taintEngine->taintAssignment(dst2, src);
        expr3->isTainted  = this->taintEngine->taintAssignment(dst3, src);
        expr4->isTainted  = this->taintEngine->taintAssignment(dst4, src);
        expr5->isTainted  = this->taintEngine->taintAssignment(dst5, src);
        expr6->isTainted  = this->taintEngine->taintAssignment(dst6, src);
        expr7->isTainted  = this->taintEngine->taintAssignment(dst7, src);
        expr8->isTainted  = this->taintEngine->taintAssignment(dst8, src);
        expr9->isTainted  = this->taintEngine->taintAssignment(dst9, src);
        expr10->isTainted = this->taintEngine->taintAssignment(dst10, src);
        expr11->isTainted = this->taintEngine->taintAssignment(dst11, src);
        expr12->isTainted = this->taintEngine->taintAssignment(dst12, src);
        expr13->isTainted = this->taintEngine->taintAssignment(dst13, src);

        /* Create the semantics - side effect */
        alignAddStack_s(inst, src.getSize());

        /* Update the symbolic control flow */
        this->controlFlow_s(inst);
      }


      void x86Semantics::popfq_s(triton::arch::Instruction& inst) {
        auto  stack      = this->architecture->getStackPointer();
        auto  stackValue = static_cast<triton::uint64>(this->architecture->getConcreteRegisterValue(stack));
        auto  dst1       = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_CF));
        auto  dst2       = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_PF));
        auto  dst3       = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_AF));
        auto  dst4       = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_ZF));
        auto  dst5       = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_SF));
        auto  dst6       = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_TF));
        auto  dst7       = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_IF));
        auto  dst8       = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_DF));
        auto  dst9       = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_OF));
        auto  dst10      = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_NT));
        auto  dst11      = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_RF));
        auto  dst12      = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_AC));
        auto  dst13      = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_ID));
        auto  src        = triton::arch::OperandWrapper(triton::arch::MemoryAccess(stackValue, stack.getSize()));

        /* Create symbolic operands */
        auto op1 = this->symbolicEngine->getOperandAst(inst, src);

        /* Create the semantics */
        auto node1  = this->astCtxt->extract(0,  0,  op1);
        auto node2  = this->astCtxt->extract(2,  2,  op1);
        auto node3  = this->astCtxt->extract(4,  4,  op1);
        auto node4  = this->astCtxt->extract(6,  6,  op1);
        auto node5  = this->astCtxt->extract(7,  7,  op1);
        auto node6  = this->astCtxt->extract(8,  8,  op1);
        auto node7  = this->astCtxt->bvtrue(); /* IF true? */
        auto node8  = this->astCtxt->extract(10, 10, op1);
        auto node9  = this->astCtxt->extract(11, 11, op1);
        /* IOPL don't support */
        auto node10 = this->astCtxt->extract(14, 14, op1);
        auto node11 = this->astCtxt->bvfalse(); /* RF clear */
        /* VM not changed */
        auto node12 = this->astCtxt->extract(18, 18, op1);
        /* VIP not changed */
        /* VIF not changed */
        auto node13 = this->astCtxt->extract(21, 21, op1);

        /* Create symbolic expression */
        auto expr1  = this->symbolicEngine->createSymbolicExpression(inst, node1, dst1.getRegister(),   "POPFQ CF operation");
        auto expr2  = this->symbolicEngine->createSymbolicExpression(inst, node2, dst2.getRegister(),   "POPFQ PF operation");
        auto expr3  = this->symbolicEngine->createSymbolicExpression(inst, node3, dst3.getRegister(),   "POPFQ AF operation");
        auto expr4  = this->symbolicEngine->createSymbolicExpression(inst, node4, dst4.getRegister(),   "POPFQ ZF operation");
        auto expr5  = this->symbolicEngine->createSymbolicExpression(inst, node5, dst5.getRegister(),   "POPFQ SF operation");
        auto expr6  = this->symbolicEngine->createSymbolicExpression(inst, node6, dst6.getRegister(),   "POPFQ TF operation");
        auto expr7  = this->symbolicEngine->createSymbolicExpression(inst, node7, dst7.getRegister(),   "POPFQ IF operation");
        auto expr8  = this->symbolicEngine->createSymbolicExpression(inst, node8, dst8.getRegister(),   "POPFQ DF operation");
        auto expr9  = this->symbolicEngine->createSymbolicExpression(inst, node9, dst9.getRegister(),   "POPFQ OF operation");
        auto expr10 = this->symbolicEngine->createSymbolicExpression(inst, node10, dst10.getRegister(), "POPFD NT operation");
        auto expr11 = this->symbolicEngine->createSymbolicExpression(inst, node11, dst11.getRegister(), "POPFD RF operation");
        auto expr12 = this->symbolicEngine->createSymbolicExpression(inst, node12, dst12.getRegister(), "POPFD AC operation");
        auto expr13 = this->symbolicEngine->createSymbolicExpression(inst, node13, dst13.getRegister(), "POPFD ID operation");

        /* Spread taint */
        expr1->isTainted  = this->taintEngine->taintAssignment(dst1, src);
        expr2->isTainted  = this->taintEngine->taintAssignment(dst2, src);
        expr3->isTainted  = this->taintEngine->taintAssignment(dst3, src);
        expr4->isTainted  = this->taintEngine->taintAssignment(dst4, src);
        expr5->isTainted  = this->taintEngine->taintAssignment(dst5, src);
        expr6->isTainted  = this->taintEngine->taintAssignment(dst6, src);
        expr7->isTainted  = this->taintEngine->taintAssignment(dst7, src);
        expr8->isTainted  = this->taintEngine->taintAssignment(dst8, src);
        expr9->isTainted  = this->taintEngine->taintAssignment(dst9, src);
        expr10->isTainted = this->taintEngine->taintAssignment(dst10, src);
        expr11->isTainted = this->taintEngine->taintAssignment(dst11, src);
        expr12->isTainted = this->taintEngine->taintAssignment(dst12, src);
        expr13->isTainted = this->taintEngine->taintAssignment(dst13, src);

        /* Create the semantics - side effect */
        alignAddStack_s(inst, src.getSize());

        /* Update the symbolic control flow */
        this->controlFlow_s(inst);
      }


      void x86Semantics::por_s(triton::arch::Instruction& inst) {
        auto& dst = inst.operands[0];
        auto& src = inst.operands[1];

        /* Create symbolic operands */
        auto op1 = this->symbolicEngine->getOperandAst(inst, dst);
        auto op2 = this->symbolicEngine->getOperandAst(inst, src);

        /* Create the semantics */
        auto node = this->astCtxt->bvor(op1, op2);

        /* Create symbolic expression */
        auto expr = this->symbolicEngine->createSymbolicExpression(inst, node, dst, "POR operation");

        /* Update the x87 FPU Tag Word */
        this->updateFTW(inst, expr);

        /* Spread taint */
        expr->isTainted = this->taintEngine->taintUnion(dst, src);

        /* Update the symbolic control flow */
        this->controlFlow_s(inst);
      }


      void x86Semantics::prefetchx_s(triton::arch::Instruction& inst) {
        auto& src = inst.operands[0];

        /* Only specify that the instruction performs an implicit memory read */
        this->symbolicEngine->getOperandAst(inst, src);

        /* Update the symbolic control flow */
        this->controlFlow_s(inst);
      }


      void x86Semantics::pshufb_s(triton::arch::Instruction& inst) {
        auto& dst = inst.operands[0];
        auto& src = inst.operands[1];

        /* Create symbolic operands */
        auto op1 = this->symbolicEngine->getOperandAst(inst, dst);
        auto op2 = this->symbolicEngine->getOperandAst(inst, src);

        std::vector<triton::ast::SharedAbstractNode> pack;
        pack.reserve(dst.getSize());

        /* Create the semantics */
        for (int i = dst.getBitSize(); i > 0;) {
          i -= 8;
          int control = i+7;
          int index_low = i;
          int index_high = i+(dst.getSize() == 8 ? 2 : 3);
          pack.push_back(
            this->astCtxt->bvmul(
              this->astCtxt->zx(triton::bitsize::byte-1, this->astCtxt->bvnot(
                this->astCtxt->extract(control, control, op2))),
              this->astCtxt->extract(triton::bitsize::byte-1, 0,
                this->astCtxt->bvlshr(
                  op1,
                  this->astCtxt->bvmul(
                    this->astCtxt->zx(triton::bitsize::dqword-(index_high-index_low)-1,
                      this->astCtxt->extract(index_high, index_low, op2)),
                    this->astCtxt->bv(8, triton::bitsize::dqword))))));
        }

        auto node = this->astCtxt->concat(pack);

        /* Create symbolic expression */
        auto expr = this->symbolicEngine->createSymbolicExpression(inst, node, dst, "PSHUFD operation");

        /* Spread taint */
        expr->isTainted = this->taintEngine->taintAssignment(dst, src);

        /* Update the symbolic control flow */
        this->controlFlow_s(inst);
      }


      void x86Semantics::pshufd_s(triton::arch::Instruction& inst) {
        auto& dst = inst.operands[0];
        auto& src = inst.operands[1];
        auto& ord = inst.operands[2];

        /* Create symbolic operands */
        auto op2 = this->symbolicEngine->getOperandAst(inst, src);
        auto op3 = this->symbolicEngine->getOperandAst(inst, ord);

        /* Create the semantics */
        std::vector<triton::ast::SharedAbstractNode> pack;
        pack.reserve(4);

        pack.push_back(
          this->astCtxt->extract(31, 0,
            this->astCtxt->bvlshr(
              op2,
              this->astCtxt->bvmul(
                this->astCtxt->zx(triton::bitsize::dqword-2, this->astCtxt->extract(7, 6, op3)),
                this->astCtxt->bv(32, triton::bitsize::dqword)
              )
            )
          )
        );
        pack.push_back(
          this->astCtxt->extract(31, 0,
            this->astCtxt->bvlshr(
              op2,
              this->astCtxt->bvmul(
                this->astCtxt->zx(triton::bitsize::dqword-2, this->astCtxt->extract(5, 4, op3)),
                this->astCtxt->bv(32, triton::bitsize::dqword)
              )
            )
          )
        );
        pack.push_back(
          this->astCtxt->extract(31, 0,
            this->astCtxt->bvlshr(
              op2,
              this->astCtxt->bvmul(
                this->astCtxt->zx(triton::bitsize::dqword-2, this->astCtxt->extract(3, 2, op3)),
                this->astCtxt->bv(32, triton::bitsize::dqword)
              )
            )
          )
        );
        pack.push_back(
          this->astCtxt->extract(31, 0,
            this->astCtxt->bvlshr(
              op2,
              this->astCtxt->bvmul(
                this->astCtxt->zx(triton::bitsize::dqword-2, this->astCtxt->extract(1, 0, op3)),
                this->astCtxt->bv(32, triton::bitsize::dqword)
              )
            )
          )
        );

        auto node = this->astCtxt->concat(pack);

        /* Create symbolic expression */
        auto expr = this->symbolicEngine->createSymbolicExpression(inst, node, dst, "PSHUFD operation");

        /* Spread taint */
        expr->isTainted = this->taintEngine->taintAssignment(dst, src);

        /* Update the symbolic control flow */
        this->controlFlow_s(inst);
      }


      void x86Semantics::pshufhw_s(triton::arch::Instruction& inst) {
        auto& dst = inst.operands[0];
        auto& src = inst.operands[1];
        auto& ord = inst.operands[2];

        /* Create symbolic operands */
        auto op2 = this->symbolicEngine->getOperandAst(inst, src);
        auto op3 = this->symbolicEngine->getOperandAst(inst, ord);

        /* Create the semantics */
        std::vector<triton::ast::SharedAbstractNode> pack;
        pack.reserve(5);

        pack.push_back(
          this->astCtxt->extract(79, 64,
            this->astCtxt->bvlshr(
              op2,
              this->astCtxt->bvmul(
                this->astCtxt->zx(triton::bitsize::dqword-2, this->astCtxt->extract(7, 6, op3)),
                this->astCtxt->bv(16, triton::bitsize::dqword)
              )
            )
          )
        );
        pack.push_back(
          this->astCtxt->extract(79, 64,
            this->astCtxt->bvlshr(
              op2,
              this->astCtxt->bvmul(
                this->astCtxt->zx(triton::bitsize::dqword-2, this->astCtxt->extract(5, 4, op3)),
                this->astCtxt->bv(16, triton::bitsize::dqword)
              )
            )
          )
        );
        pack.push_back(
          this->astCtxt->extract(79, 64,
            this->astCtxt->bvlshr(
              op2,
              this->astCtxt->bvmul(
                this->astCtxt->zx(triton::bitsize::dqword-2, this->astCtxt->extract(3, 2, op3)),
                this->astCtxt->bv(16, triton::bitsize::dqword)
              )
            )
          )
        );
        pack.push_back(
          this->astCtxt->extract(79, 64,
            this->astCtxt->bvlshr(
              op2,
              this->astCtxt->bvmul(
                this->astCtxt->zx(triton::bitsize::dqword-2, this->astCtxt->extract(1, 0, op3)),
                this->astCtxt->bv(16, triton::bitsize::dqword)
              )
            )
          )
        );
        pack.push_back(
          this->astCtxt->extract(63, 0, op2)
        );

        auto node = this->astCtxt->concat(pack);

        /* Create symbolic expression */
        auto expr = this->symbolicEngine->createSymbolicExpression(inst, node, dst, "PSHUFHW operation");

        /* Spread taint */
        expr->isTainted = this->taintEngine->taintAssignment(dst, src);

        /* Update the symbolic control flow */
        this->controlFlow_s(inst);
      }


      void x86Semantics::pshuflw_s(triton::arch::Instruction& inst) {
        auto& dst = inst.operands[0];
        auto& src = inst.operands[1];
        auto& ord = inst.operands[2];

        /* Create symbolic operands */
        auto op2 = this->symbolicEngine->getOperandAst(inst, src);
        auto op3 = this->symbolicEngine->getOperandAst(inst, ord);

        /* Create the semantics */
        std::vector<triton::ast::SharedAbstractNode> pack;
        pack.reserve(5);

        pack.push_back(
          this->astCtxt->extract(127, 64, op2)
        );
        pack.push_back(
          this->astCtxt->extract(15, 0,
            this->astCtxt->bvlshr(
              op2,
              this->astCtxt->bvmul(
                this->astCtxt->zx(triton::bitsize::dqword-2, this->astCtxt->extract(7, 6, op3)),
                this->astCtxt->bv(16, triton::bitsize::dqword)
              )
            )
          )
        );
        pack.push_back(
          this->astCtxt->extract(15, 0,
            this->astCtxt->bvlshr(
              op2,
              this->astCtxt->bvmul(
                this->astCtxt->zx(triton::bitsize::dqword-2, this->astCtxt->extract(5, 4, op3)),
                this->astCtxt->bv(16, triton::bitsize::dqword)
              )
            )
          )
        );
        pack.push_back(
          this->astCtxt->extract(15, 0,
            this->astCtxt->bvlshr(
              op2,
              this->astCtxt->bvmul(
                this->astCtxt->zx(triton::bitsize::dqword-2, this->astCtxt->extract(3, 2, op3)),
                this->astCtxt->bv(16, triton::bitsize::dqword)
              )
            )
          )
        );
        pack.push_back(
          this->astCtxt->extract(15, 0,
            this->astCtxt->bvlshr(
              op2,
              this->astCtxt->bvmul(
                this->astCtxt->zx(triton::bitsize::dqword-2, this->astCtxt->extract(1, 0, op3)),
                this->astCtxt->bv(16, triton::bitsize::dqword)
              )
            )
          )
        );

        auto node = this->astCtxt->concat(pack);

        /* Create symbolic expression */
        auto expr = this->symbolicEngine->createSymbolicExpression(inst, node, dst, "PSHUFLW operation");

        /* Spread taint */
        expr->isTainted = this->taintEngine->taintAssignment(dst, src);

        /* Update the symbolic control flow */
        this->controlFlow_s(inst);
      }


      void x86Semantics::pshufw_s(triton::arch::Instruction& inst) {
        auto& dst = inst.operands[0];
        auto& src = inst.operands[1];
        auto& ord = inst.operands[2];

        /* Create symbolic operands */
        auto op2 = this->symbolicEngine->getOperandAst(inst, src);
        auto op3 = this->symbolicEngine->getOperandAst(inst, ord);

        /* Create the semantics */
        std::vector<triton::ast::SharedAbstractNode> pack;
        pack.reserve(4);

        pack.push_back(
          this->astCtxt->extract(15, 0,
            this->astCtxt->bvlshr(
              op2,
              this->astCtxt->bvmul(
                this->astCtxt->zx(triton::bitsize::qword-2, this->astCtxt->extract(7, 6, op3)),
                this->astCtxt->bv(16, triton::bitsize::qword)
              )
            )
          )
        );
        pack.push_back(
          this->astCtxt->extract(15, 0,
            this->astCtxt->bvlshr(
              op2,
              this->astCtxt->bvmul(
                this->astCtxt->zx(triton::bitsize::qword-2, this->astCtxt->extract(5, 4, op3)),
                this->astCtxt->bv(16, triton::bitsize::qword)
              )
            )
          )
        );
        pack.push_back(
          this->astCtxt->extract(15, 0,
            this->astCtxt->bvlshr(
              op2,
              this->astCtxt->bvmul(
                this->astCtxt->zx(triton::bitsize::qword-2, this->astCtxt->extract(3, 2, op3)),
                this->astCtxt->bv(16, triton::bitsize::qword)
              )
            )
          )
        );
        pack.push_back(
          this->astCtxt->extract(15, 0,
            this->astCtxt->bvlshr(
              op2,
              this->astCtxt->bvmul(
                this->astCtxt->zx(triton::bitsize::qword-2, this->astCtxt->extract(1, 0, op3)),
                this->astCtxt->bv(16, triton::bitsize::qword)
              )
            )
          )
        );

        auto node = this->astCtxt->concat(pack);

        /* Create symbolic expression */
        auto expr = this->symbolicEngine->createSymbolicExpression(inst, node, dst, "PSHUFW operation");

        /* Spread taint */
        expr->isTainted = this->taintEngine->taintAssignment(dst, src);

        /* Update the symbolic control flow */
        this->controlFlow_s(inst);
      }


      void x86Semantics::pslld_s(triton::arch::Instruction& inst) {
        auto& dst = inst.operands[0];
        auto& src = inst.operands[1];

        /* Create symbolic operands */
        auto op1 = this->symbolicEngine->getOperandAst(inst, dst);
        auto op2 = this->packedShiftCount_s(inst, src, triton::bitsize::dword);

        /* Create the semantics */
        std::vector<triton::ast::SharedAbstractNode> packed;
        packed.reserve(4);

        switch (dst.getBitSize()) {
          /* XMM */
          case triton::bitsize::dqword:
            packed.push_back(this->astCtxt->bvshl(this->astCtxt->extract(127, 96, op1), op2));
            packed.push_back(this->astCtxt->bvshl(this->astCtxt->extract( 95, 64, op1), op2));

          /* MMX */
          case triton::bitsize::qword:
            packed.push_back(this->astCtxt->bvshl(this->astCtxt->extract(63, 32, op1), op2));
            packed.push_back(this->astCtxt->bvshl(this->astCtxt->extract(31,  0, op1), op2));
            break;

          default:
            throw triton::exceptions::Semantics("x86Semantics::pslld_s(): Invalid operand size.");
        }

        auto node = this->astCtxt->concat(packed);

        /* Create symbolic expression */
        auto expr = this->symbolicEngine->createSymbolicExpression(inst, node, dst, "PSLLD operation");

        /* Update the x87 FPU Tag Word */
        if (dst.getBitSize() == triton::bitsize::qword) {
          this->updateFTW(inst, expr);
        }

        /* Spread taint */
        expr->isTainted = this->taintEngine->taintUnion(dst, src);

        /* Update the symbolic control flow */
        this->controlFlow_s(inst);
      }


      void x86Semantics::pslldq_s(triton::arch::Instruction& inst) {
        auto& dst = inst.operands[0];
        auto& src = inst.operands[1];

        /* Create symbolic operands */
        auto op1 = this->symbolicEngine->getOperandAst(inst, dst);
        auto op2 = this->astCtxt->zx(dst.getBitSize() - src.getBitSize(), this->symbolicEngine->getOperandAst(inst, src));

        /* Create the semantics */
        auto node = this->astCtxt->bvshl(
                      op1,
                      this->astCtxt->bvmul(
                        this->astCtxt->ite(
                          this->astCtxt->bvuge(op2, this->astCtxt->bv(triton::bitsize::word, dst.getBitSize())),
                          this->astCtxt->bv(triton::bitsize::word, dst.getBitSize()),
                          op2
                        ),
                        this->astCtxt->bv(triton::size::qword, dst.getBitSize())
                      )
                    );

        /* Create symbolic expression */
        auto expr = this->symbolicEngine->createSymbolicExpression(inst, node, dst, "PSLLDQ operation");

        /* Spread taint */
        expr->isTainted = this->taintEngine->taintUnion(dst, src);

        /* Update the symbolic control flow */
        this->controlFlow_s(inst);
      }


      void x86Semantics::psllq_s(triton::arch::Instruction& inst) {
        auto& dst = inst.operands[0];
        auto& src = inst.operands[1];

        /* Create symbolic operands */
        auto op1 = this->symbolicEngine->getOperandAst(inst, dst);
        auto op2 = this->astCtxt->zx(dst.getBitSize() - src.getBitSize(), this->symbolicEngine->getOperandAst(inst, src));

        /* Create the semantics */
        triton::ast::SharedAbstractNode node;

        std::vector<triton::ast::SharedAbstractNode> packed;
        packed.reserve(2);

        switch (dst.getBitSize()) {
          /* XMM */
          case triton::bitsize::dqword:
            packed.push_back(this->astCtxt->bvshl(this->astCtxt->extract(127, 64, op1), this->astCtxt->extract(63, 0, op2)));
            packed.push_back(this->astCtxt->bvshl(this->astCtxt->extract( 63,  0, op1), this->astCtxt->extract(63, 0, op2)));
            node = this->astCtxt->concat(packed);
            break;

          /* MMX */
          case triton::bitsize::qword:
            /* MMX register is only one QWORD so it's a simple shl */
            node = this->astCtxt->bvshl(op1, op2);
            break;

          default:
            throw triton::exceptions::Semantics("x86Semantics::psllq_s(): Invalid operand size.");
        }

        /* Create symbolic expression */
        auto expr = this->symbolicEngine->createSymbolicExpression(inst, node, dst, "PSLLQ operation");

        /* Update the x87 FPU Tag Word */
        if (dst.getBitSize() == triton::bitsize::qword) {
          this->updateFTW(inst, expr);
        }

        /* Spread taint */
        expr->isTainted = this->taintEngine->taintUnion(dst, src);

        /* Update the symbolic control flow */
        this->controlFlow_s(inst);
      }


      void x86Semantics::psllw_s(triton::arch::Instruction& inst) {
        auto& dst = inst.operands[0];
        auto& src = inst.operands[1];

        /* Create symbolic operands */
        auto op1 = this->symbolicEngine->getOperandAst(inst, dst);
        auto op2 = this->packedShiftCount_s(inst, src, triton::bitsize::word);

        /* Create the semantics */
        std::vector<triton::ast::SharedAbstractNode> packed;
        packed.reserve(8);

        switch (dst.getBitSize()) {
          /* XMM */
          case triton::bitsize::dqword:
            packed.push_back(this->astCtxt->bvshl(this->astCtxt->extract(127, 112, op1), op2));
            packed.push_back(this->astCtxt->bvshl(this->astCtxt->extract(111,  96, op1), op2));
            packed.push_back(this->astCtxt->bvshl(this->astCtxt->extract( 95,  80, op1), op2));
            packed.push_back(this->astCtxt->bvshl(this->astCtxt->extract( 79,  64, op1), op2));

          /* MMX */
          case triton::bitsize::qword:
            packed.push_back(this->astCtxt->bvshl(this->astCtxt->extract(63, 48, op1), op2));
            packed.push_back(this->astCtxt->bvshl(this->astCtxt->extract(47, 32, op1), op2));
            packed.push_back(this->astCtxt->bvshl(this->astCtxt->extract(31, 16, op1), op2));
            packed.push_back(this->astCtxt->bvshl(this->astCtxt->extract(15,  0, op1), op2));
            break;

          default:
            throw triton::exceptions::Semantics("x86Semantics::psllw_s(): Invalid operand size.");
        }

        auto node = this->astCtxt->concat(packed);

        /* Create symbolic expression */
        auto expr = this->symbolicEngine->createSymbolicExpression(inst, node, dst, "PSLLW operation");

        /* Update the x87 FPU Tag Word */
        if (dst.getBitSize() == triton::bitsize::qword) {
          this->updateFTW(inst, expr);
        }

        /* Spread taint */
        expr->isTainted = this->taintEngine->taintUnion(dst, src);

        /* Update the symbolic control flow */
        this->controlFlow_s(inst);
      }


      void x86Semantics::psrad_s(triton::arch::Instruction& inst) {
        auto& dst = inst.operands[0];
        auto& src = inst.operands[1];

        /* Create symbolic operands */
        auto op1 = this->symbolicEngine->getOperandAst(inst, dst);
        auto op2 = this->packedShiftCount_s(inst, src, triton::bitsize::dword);

        /* Create the semantics */
        std::vector<triton::ast::SharedAbstractNode> pck;
        pck.reserve(dst.getSize() / triton::size::dword);

        for (triton::uint32 i = 0; i < dst.getSize() / triton::size::dword; ++i) {
          uint32 high = (dst.getBitSize() - 1) - (i * triton::bitsize::dword);
          uint32 low = (dst.getBitSize() - triton::bitsize::dword) - (i * triton::bitsize::dword);
          pck.push_back(this->astCtxt->bvashr(this->astCtxt->extract(high, low, op1), op2));
        }
        auto node = this->astCtxt->concat(pck);

        /* Create symbolic expression */
        auto expr = this->symbolicEngine->createSymbolicExpression(inst, node, dst, "PSRAD operation");

        /* Spread taint */
        expr->isTainted = this->taintEngine->taintUnion(dst, src);

        /* Update the symbolic control flow */
        this->controlFlow_s(inst);
      }


      void x86Semantics::psraw_s(triton::arch::Instruction& inst) {
        auto& dst = inst.operands[0];
        auto& src = inst.operands[1];

        /* Create symbolic operands */
        auto op1 = this->symbolicEngine->getOperandAst(inst, dst);
        auto op2 = this->packedShiftCount_s(inst, src, triton::bitsize::word);

        /* Create the semantics */
        std::vector<triton::ast::SharedAbstractNode> pck;
        pck.reserve(dst.getSize() / triton::size::word);

        for (triton::uint32 i = 0; i < dst.getSize() / triton::size::word; ++i) {
          uint32 high = (dst.getBitSize() - 1) - (i * triton::bitsize::word);
          uint32 low = (dst.getBitSize() - triton::bitsize::word) - (i * triton::bitsize::word);
          pck.push_back(this->astCtxt->bvashr(this->astCtxt->extract(high, low, op1), op2));
        }
        auto node = this->astCtxt->concat(pck);

        /* Create symbolic expression */
        auto expr = this->symbolicEngine->createSymbolicExpression(inst, node, dst, "PSRAW operation");

        /* Spread taint */
        expr->isTainted = this->taintEngine->taintUnion(dst, src);

        /* Update the symbolic control flow */
        this->controlFlow_s(inst);
      }


      void x86Semantics::psrld_s(triton::arch::Instruction& inst) {
        auto& dst = inst.operands[0];
        auto& src = inst.operands[1];

        /* Create symbolic operands */
        auto op1 = this->symbolicEngine->getOperandAst(inst, dst);
        auto op2 = this->packedShiftCount_s(inst, src, triton::bitsize::dword);

        /* Create the semantics */
        std::vector<triton::ast::SharedAbstractNode> packed;
        packed.reserve(4);

        switch (dst.getBitSize()) {
          /* XMM */
          case triton::bitsize::dqword:
            packed.push_back(this->astCtxt->bvlshr(this->astCtxt->extract(127, 96, op1), op2));
            packed.push_back(this->astCtxt->bvlshr(this->astCtxt->extract( 95, 64, op1), op2));

          /* MMX */
          case triton::bitsize::qword:
            packed.push_back(this->astCtxt->bvlshr(this->astCtxt->extract(63, 32, op1), op2));
            packed.push_back(this->astCtxt->bvlshr(this->astCtxt->extract(31,  0, op1), op2));
            break;

          default:
            throw triton::exceptions::Semantics("x86Semantics::psrld_s(): Invalid operand size.");
        }

        auto node = this->astCtxt->concat(packed);

        /* Create symbolic expression */
        auto expr = this->symbolicEngine->createSymbolicExpression(inst, node, dst, "PSRLD operation");

        /* Update the x87 FPU Tag Word */
        if (dst.getBitSize() == triton::bitsize::qword) {
          this->updateFTW(inst, expr);
        }

        /* Spread taint */
        expr->isTainted = this->taintEngine->taintUnion(dst, src);

        /* Update the symbolic control flow */
        this->controlFlow_s(inst);
      }


      void x86Semantics::psrldq_s(triton::arch::Instruction& inst) {
        auto& dst = inst.operands[0];
        auto& src = inst.operands[1];

        /* Create symbolic operands */
        auto op1 = this->symbolicEngine->getOperandAst(inst, dst);
        auto op2 = this->astCtxt->zx(dst.getBitSize() - src.getBitSize(), this->symbolicEngine->getOperandAst(inst, src));

        /* Create the semantics */
        auto node = this->astCtxt->bvlshr(
                      op1,
                      this->astCtxt->bvmul(
                        this->astCtxt->ite(
                          this->astCtxt->bvuge(op2, this->astCtxt->bv(triton::bitsize::word, dst.getBitSize())),
                          this->astCtxt->bv(triton::bitsize::word, dst.getBitSize()),
                          op2
                        ),
                        this->astCtxt->bv(triton::size::qword, dst.getBitSize())
                      )
                    );

        /* Create symbolic expression */
        auto expr = this->symbolicEngine->createSymbolicExpression(inst, node, dst, "PSRLDQ operation");

        /* Spread taint */
        expr->isTainted = this->taintEngine->taintUnion(dst, src);

        /* Update the symbolic control flow */
        this->controlFlow_s(inst);
      }


      void x86Semantics::psrlq_s(triton::arch::Instruction& inst) {
        auto& dst = inst.operands[0];
        auto& src = inst.operands[1];

        /* Create symbolic operands */
        auto op1 = this->symbolicEngine->getOperandAst(inst, dst);
        auto op2 = this->astCtxt->zx(dst.getBitSize() - src.getBitSize(), this->symbolicEngine->getOperandAst(inst, src));

        /* Create the semantics */
        triton::ast::SharedAbstractNode node;

        std::vector<triton::ast::SharedAbstractNode> packed;
        packed.reserve(2);

        switch (dst.getBitSize()) {
          /* XMM */
          case triton::bitsize::dqword:
            packed.push_back(this->astCtxt->bvlshr(this->astCtxt->extract(127, 64, op1), this->astCtxt->extract(63, 0, op2)));
            packed.push_back(this->astCtxt->bvlshr(this->astCtxt->extract( 63,  0, op1), this->astCtxt->extract(63, 0, op2)));
            node = this->astCtxt->concat(packed);
            break;

          /* MMX */
          case triton::bitsize::qword:
            /* MMX register is only one QWORD so it's a simple shr */
            node = this->astCtxt->bvlshr(op1, op2);
            break;

          default:
            throw triton::exceptions::Semantics("x86Semantics::psrlq_s(): Invalid operand size.");
        }

        /* Create symbolic expression */
        auto expr = this->symbolicEngine->createSymbolicExpression(inst, node, dst, "PSRLQ operation");

        /* Update the x87 FPU Tag Word */
        if (dst.getBitSize() == triton::bitsize::qword) {
          this->updateFTW(inst, expr);
        }

        /* Spread taint */
        expr->isTainted = this->taintEngine->taintUnion(dst, src);

        /* Update the symbolic control flow */
        this->controlFlow_s(inst);
      }


      void x86Semantics::psrlw_s(triton::arch::Instruction& inst) {
        auto& dst = inst.operands[0];
        auto& src = inst.operands[1];

        /* Create symbolic operands */
        auto op1 = this->symbolicEngine->getOperandAst(inst, dst);
        auto op2 = this->packedShiftCount_s(inst, src, triton::bitsize::word);

        /* Create the semantics */
        std::vector<triton::ast::SharedAbstractNode> packed;
        packed.reserve(8);

        switch (dst.getBitSize()) {
          /* XMM */
          case triton::bitsize::dqword:
            packed.push_back(this->astCtxt->bvlshr(this->astCtxt->extract(127, 112, op1), op2));
            packed.push_back(this->astCtxt->bvlshr(this->astCtxt->extract(111,  96, op1), op2));
            packed.push_back(this->astCtxt->bvlshr(this->astCtxt->extract( 95,  80, op1), op2));
            packed.push_back(this->astCtxt->bvlshr(this->astCtxt->extract( 79,  64, op1), op2));

          /* MMX */
          case triton::bitsize::qword:
            packed.push_back(this->astCtxt->bvlshr(this->astCtxt->extract(63, 48, op1), op2));
            packed.push_back(this->astCtxt->bvlshr(this->astCtxt->extract(47, 32, op1), op2));
            packed.push_back(this->astCtxt->bvlshr(this->astCtxt->extract(31, 16, op1), op2));
            packed.push_back(this->astCtxt->bvlshr(this->astCtxt->extract(15,  0, op1), op2));
            break;

          default:
            throw triton::exceptions::Semantics("x86Semantics::psrlw_s(): Invalid operand size.");
        }

        auto node = this->astCtxt->concat(packed);

        /* Create symbolic expression */
        auto expr = this->symbolicEngine->createSymbolicExpression(inst, node, dst, "PSRLW operation");

        /* Update the x87 FPU Tag Word */
        if (dst.getBitSize() == triton::bitsize::qword) {
          this->updateFTW(inst, expr);
        }

        /* Spread taint */
        expr->isTainted = this->taintEngine->taintUnion(dst, src);

        /* Update the symbolic control flow */
        this->controlFlow_s(inst);
      }


      void x86Semantics::psubb_s(triton::arch::Instruction& inst) {
        auto& dst = inst.operands[0];
        auto& src = inst.operands[1];

        /* Create symbolic operands */
        auto op1 = this->symbolicEngine->getOperandAst(inst, dst);
        auto op2 = this->symbolicEngine->getOperandAst(inst, src);

        /* Create the semantics */
        std::vector<triton::ast::SharedAbstractNode> packed;
        packed.reserve(16);

        switch (dst.getBitSize()) {

          /* XMM */
          case triton::bitsize::dqword:
            packed.push_back(this->astCtxt->bvsub(this->astCtxt->extract(127, 120, op1), this->astCtxt->extract(127, 120, op2)));
            packed.push_back(this->astCtxt->bvsub(this->astCtxt->extract(119, 112, op1), this->astCtxt->extract(119, 112, op2)));
            packed.push_back(this->astCtxt->bvsub(this->astCtxt->extract(111, 104, op1), this->astCtxt->extract(111, 104, op2)));
            packed.push_back(this->astCtxt->bvsub(this->astCtxt->extract(103, 96,  op1), this->astCtxt->extract(103, 96,  op2)));
            packed.push_back(this->astCtxt->bvsub(this->astCtxt->extract(95,  88,  op1), this->astCtxt->extract(95,  88,  op2)));
            packed.push_back(this->astCtxt->bvsub(this->astCtxt->extract(87,  80,  op1), this->astCtxt->extract(87,  80,  op2)));
            packed.push_back(this->astCtxt->bvsub(this->astCtxt->extract(79,  72,  op1), this->astCtxt->extract(79,  72,  op2)));
            packed.push_back(this->astCtxt->bvsub(this->astCtxt->extract(71,  64,  op1), this->astCtxt->extract(71,  64,  op2)));

          /* MMX */
          case triton::bitsize::qword:
            packed.push_back(this->astCtxt->bvsub(this->astCtxt->extract(63,  56,  op1), this->astCtxt->extract(63,  56,  op2)));
            packed.push_back(this->astCtxt->bvsub(this->astCtxt->extract(55,  48,  op1), this->astCtxt->extract(55,  48,  op2)));
            packed.push_back(this->astCtxt->bvsub(this->astCtxt->extract(47,  40,  op1), this->astCtxt->extract(47,  40,  op2)));
            packed.push_back(this->astCtxt->bvsub(this->astCtxt->extract(39,  32,  op1), this->astCtxt->extract(39,  32,  op2)));
            packed.push_back(this->astCtxt->bvsub(this->astCtxt->extract(31,  24,  op1), this->astCtxt->extract(31,  24,  op2)));
            packed.push_back(this->astCtxt->bvsub(this->astCtxt->extract(23,  16,  op1), this->astCtxt->extract(23,  16,  op2)));
            packed.push_back(this->astCtxt->bvsub(this->astCtxt->extract(15,  8,   op1), this->astCtxt->extract(15,  8,   op2)));
            packed.push_back(this->astCtxt->bvsub(this->astCtxt->extract(7,   0,   op1), this->astCtxt->extract(7,   0,   op2)));
            break;

          default:
            throw triton::exceptions::Semantics("x86Semantics::psubb_s(): Invalid operand size.");

        }

        auto node = this->astCtxt->concat(packed);

        /* Create symbolic expression */
        auto expr = this->symbolicEngine->createSymbolicExpression(inst, node, dst, "PSUBB operation");

        /* Update the x87 FPU Tag Word */
        if (dst.getBitSize() == triton::bitsize::qword) {
          this->updateFTW(inst, expr);
        }

        /* Spread taint */
        expr->isTainted = this->taintEngine->taintUnion(dst, src);

        /* Update the symbolic control flow */
        this->controlFlow_s(inst);
      }


      void x86Semantics::psubd_s(triton::arch::Instruction& inst) {
        auto& dst = inst.operands[0];
        auto& src = inst.operands[1];

        /* Create symbolic operands */
        auto op1 = this->symbolicEngine->getOperandAst(inst, dst);
        auto op2 = this->symbolicEngine->getOperandAst(inst, src);

        /* Create the semantics */
        std::vector<triton::ast::SharedAbstractNode> packed;
        packed.reserve(4);

        switch (dst.getBitSize()) {

          /* XMM */
          case triton::bitsize::dqword:
            packed.push_back(this->astCtxt->bvsub(this->astCtxt->extract(127, 96, op1), this->astCtxt->extract(127, 96, op2)));
            packed.push_back(this->astCtxt->bvsub(this->astCtxt->extract(95,  64, op1), this->astCtxt->extract(95,  64, op2)));

          /* MMX */
          case triton::bitsize::qword:
            packed.push_back(this->astCtxt->bvsub(this->astCtxt->extract(63,  32, op1), this->astCtxt->extract(63,  32, op2)));
            packed.push_back(this->astCtxt->bvsub(this->astCtxt->extract(31,  0,  op1), this->astCtxt->extract(31,  0,  op2)));
            break;

          default:
            throw triton::exceptions::Semantics("x86Semantics::psubd_s(): Invalid operand size.");

        }

        auto node = this->astCtxt->concat(packed);

        /* Create symbolic expression */
        auto expr = this->symbolicEngine->createSymbolicExpression(inst, node, dst, "PSUBD operation");

        /* Update the x87 FPU Tag Word */
        if (dst.getBitSize() == triton::bitsize::qword) {
          this->updateFTW(inst, expr);
        }

        /* Spread taint */
        expr->isTainted = this->taintEngine->taintUnion(dst, src);

        /* Update the symbolic control flow */
        this->controlFlow_s(inst);
      }


      void x86Semantics::psubq_s(triton::arch::Instruction& inst) {
        auto& dst = inst.operands[0];
        auto& src = inst.operands[1];

        /* Create symbolic operands */
        auto op1 = this->symbolicEngine->getOperandAst(inst, dst);
        auto op2 = this->symbolicEngine->getOperandAst(inst, src);

        /* Create the semantics */
        std::vector<triton::ast::SharedAbstractNode> packed;
        packed.reserve(2);

        switch (dst.getBitSize()) {

          /* XMM */
          case triton::bitsize::dqword:
            packed.push_back(this->astCtxt->bvsub(this->astCtxt->extract(127, 64, op1), this->astCtxt->extract(127, 64, op2)));

          /* MMX */
          case triton::bitsize::qword:
            packed.push_back(this->astCtxt->bvsub(this->astCtxt->extract(63,  0,  op1), this->astCtxt->extract(63,  0,  op2)));
            break;

          default:
            throw triton::exceptions::Semantics("x86Semantics::psubq_s(): Invalid operand size.");

        }

        auto node = this->astCtxt->concat(packed);

        /* Create symbolic expression */
        auto expr = this->symbolicEngine->createSymbolicExpression(inst, node, dst, "PSUBQ operation");

        /* Update the x87 FPU Tag Word */
        if (dst.getBitSize() == triton::bitsize::qword) {
          this->updateFTW(inst, expr);
        }

        /* Spread taint */
        expr->isTainted = this->taintEngine->taintUnion(dst, src);

        /* Update the symbolic control flow */
        this->controlFlow_s(inst);
      }


      void x86Semantics::psubw_s(triton::arch::Instruction& inst) {
        auto& dst = inst.operands[0];
        auto& src = inst.operands[1];

        /* Create symbolic operands */
        auto op1 = this->symbolicEngine->getOperandAst(inst, dst);
        auto op2 = this->symbolicEngine->getOperandAst(inst, src);

        /* Create the semantics */
        std::vector<triton::ast::SharedAbstractNode> packed;
        packed.reserve(8);

        switch (dst.getBitSize()) {

          /* XMM */
          case triton::bitsize::dqword:
            packed.push_back(this->astCtxt->bvsub(this->astCtxt->extract(127, 112, op1), this->astCtxt->extract(127, 112, op2)));
            packed.push_back(this->astCtxt->bvsub(this->astCtxt->extract(111, 96,  op1), this->astCtxt->extract(111, 96,  op2)));
            packed.push_back(this->astCtxt->bvsub(this->astCtxt->extract(95,  80,  op1), this->astCtxt->extract(95,  80,  op2)));
            packed.push_back(this->astCtxt->bvsub(this->astCtxt->extract(79,  64,  op1), this->astCtxt->extract(79,  64,  op2)));

          /* MMX */
          case triton::bitsize::qword:
            packed.push_back(this->astCtxt->bvsub(this->astCtxt->extract(63,  48,  op1), this->astCtxt->extract(63,  48,  op2)));
            packed.push_back(this->astCtxt->bvsub(this->astCtxt->extract(47,  32,  op1), this->astCtxt->extract(47,  32,  op2)));
            packed.push_back(this->astCtxt->bvsub(this->astCtxt->extract(31,  16,  op1), this->astCtxt->extract(31,  16,  op2)));
            packed.push_back(this->astCtxt->bvsub(this->astCtxt->extract(15,  0,   op1), this->astCtxt->extract(15,  0,   op2)));
            break;

          default:
            throw triton::exceptions::Semantics("x86Semantics::psubw_s(): Invalid operand size.");

        }

        auto node = this->astCtxt->concat(packed);

        /* Create symbolic expression */
        auto expr = this->symbolicEngine->createSymbolicExpression(inst, node, dst, "PSUBW operation");

        /* Update the x87 FPU Tag Word */
        if (dst.getBitSize() == triton::bitsize::qword) {
          this->updateFTW(inst, expr);
        }

        /* Spread taint */
        expr->isTainted = this->taintEngine->taintUnion(dst, src);

        /* Update the symbolic control flow */
        this->controlFlow_s(inst);
      }


      void x86Semantics::ptest_s(triton::arch::Instruction& inst) {
        auto& src1 = inst.operands[0];
        auto& src2 = inst.operands[1];

        /* Create symbolic operands */
        auto op1 = this->symbolicEngine->getOperandAst(inst, src1);
        auto op2 = this->symbolicEngine->getOperandAst(inst, src2);

        /* Create the semantics */
        auto node1 = this->astCtxt->bvand(op1, op2);
        auto node2 = this->astCtxt->bvand(op1, this->astCtxt->bvnot(op2));

        /* Create symbolic expression */
        auto expr1 = this->symbolicEngine->createSymbolicVolatileExpression(inst, node1, "PTEST operation");
        auto expr2 = this->symbolicEngine->createSymbolicVolatileExpression(inst, node2, "PTEST operation");

        /* Spread taint */
        expr1->isTainted = this->taintEngine->isTainted(src1) | this->taintEngine->isTainted(src2);
        expr2->isTainted = this->taintEngine->isTainted(src1) | this->taintEngine->isTainted(src2);

        /* Update symbolic flags */
        this->clearFlag_s(inst, this->architecture->getRegister(ID_REG_X86_AF), "Clears adjust flag");
        this->cfPtest_s(inst, expr2, src1, true);
        this->clearFlag_s(inst, this->architecture->getRegister(ID_REG_X86_OF), "Clears overflow flag");
        this->clearFlag_s(inst, this->architecture->getRegister(ID_REG_X86_PF), "Clears parity flag");
        this->clearFlag_s(inst, this->architecture->getRegister(ID_REG_X86_SF), "Clears sign flag");
        this->zf_s(inst, expr1, src1, true);

        /* Update the symbolic control flow */
        this->controlFlow_s(inst);
      }


      void x86Semantics::punpckhbw_s(triton::arch::Instruction& inst) {
        auto& dst = inst.operands[0];
        auto& src = inst.operands[1];

        /* Create symbolic operands */
        auto op1 = this->symbolicEngine->getOperandAst(inst, dst);
        auto op2 = this->symbolicEngine->getOperandAst(inst, src);

        /* Create the semantics */
        std::vector<triton::ast::SharedAbstractNode> unpack;
        unpack.reserve(24);

        switch (dst.getBitSize()) {

          /* MMX */
          case triton::bitsize::qword:
            unpack.push_back(this->astCtxt->extract(63, 56, op2));
            unpack.push_back(this->astCtxt->extract(63, 56, op1));
            unpack.push_back(this->astCtxt->extract(55, 48, op2));
            unpack.push_back(this->astCtxt->extract(55, 48, op1));
            unpack.push_back(this->astCtxt->extract(47, 40, op2));
            unpack.push_back(this->astCtxt->extract(55, 40, op1));
            unpack.push_back(this->astCtxt->extract(39, 32, op2));
            unpack.push_back(this->astCtxt->extract(39, 32, op1));
            break;

          /* XMM */
          case triton::bitsize::dqword:
            unpack.push_back(this->astCtxt->extract(127, 120, op2));
            unpack.push_back(this->astCtxt->extract(127, 120, op1));
            unpack.push_back(this->astCtxt->extract(119, 112, op2));
            unpack.push_back(this->astCtxt->extract(119, 112, op1));
            unpack.push_back(this->astCtxt->extract(111, 104, op2));
            unpack.push_back(this->astCtxt->extract(111, 104, op1));
            unpack.push_back(this->astCtxt->extract(103, 96,  op2));
            unpack.push_back(this->astCtxt->extract(103, 96,  op1));
            unpack.push_back(this->astCtxt->extract(95,  88,  op2));
            unpack.push_back(this->astCtxt->extract(95,  88,  op1));
            unpack.push_back(this->astCtxt->extract(87,  80,  op2));
            unpack.push_back(this->astCtxt->extract(87,  80,  op1));
            unpack.push_back(this->astCtxt->extract(79,  72,  op2));
            unpack.push_back(this->astCtxt->extract(79,  72,  op1));
            unpack.push_back(this->astCtxt->extract(71,  64,  op2));
            unpack.push_back(this->astCtxt->extract(71,  64,  op1));
            break;

          default:
            throw triton::exceptions::Semantics("x86Semantics::punpckhbw_s(): Invalid operand size.");
        }

        auto node = this->astCtxt->concat(unpack);

        /* Create symbolic expression */
        auto expr = this->symbolicEngine->createSymbolicExpression(inst, node, dst, "PUNPCKHBW operation");

        /* Update the x87 FPU Tag Word */
        if (dst.getBitSize() == triton::bitsize::qword) {
          this->updateFTW(inst, expr);
        }

        /* Apply the taint */
        expr->isTainted = this->taintEngine->taintUnion(dst, src);

        /* Update the symbolic control flow */
        this->controlFlow_s(inst);
      }


      void x86Semantics::punpckhdq_s(triton::arch::Instruction& inst) {
        auto& dst = inst.operands[0];
        auto& src = inst.operands[1];

        /* Create symbolic operands */
        auto op1 = this->symbolicEngine->getOperandAst(inst, dst);
        auto op2 = this->symbolicEngine->getOperandAst(inst, src);

        /* Create the semantics */
        std::vector<triton::ast::SharedAbstractNode> unpack;
        unpack.reserve(6);

        switch (dst.getBitSize()) {

          /* MMX */
          case triton::bitsize::qword:
            unpack.push_back(this->astCtxt->extract(63, 32, op2));
            unpack.push_back(this->astCtxt->extract(63, 32, op1));
            break;

          /* XMM */
          case triton::bitsize::dqword:
            unpack.push_back(this->astCtxt->extract(127, 96, op2));
            unpack.push_back(this->astCtxt->extract(127, 96, op1));
            unpack.push_back(this->astCtxt->extract(95,  64, op2));
            unpack.push_back(this->astCtxt->extract(95,  64, op1));
            break;

          default:
            throw triton::exceptions::Semantics("x86Semantics::punpckhdq_s(): Invalid operand size.");
        }

        auto node = this->astCtxt->concat(unpack);

        /* Create symbolic expression */
        auto expr = this->symbolicEngine->createSymbolicExpression(inst, node, dst, "PUNPCKHDQ operation");

        /* Update the x87 FPU Tag Word */
        if (dst.getBitSize() == triton::bitsize::qword) {
          this->updateFTW(inst, expr);
        }

        /* Apply the taint */
        expr->isTainted = this->taintEngine->taintUnion(dst, src);

        /* Update the symbolic control flow */
        this->controlFlow_s(inst);
      }


      void x86Semantics::punpckhqdq_s(triton::arch::Instruction& inst) {
        auto& dst = inst.operands[0];
        auto& src = inst.operands[1];

        /* Create symbolic operands */
        auto op1 = this->symbolicEngine->getOperandAst(inst, dst);
        auto op2 = this->symbolicEngine->getOperandAst(inst, src);

        /* Create the semantics */
        std::vector<triton::ast::SharedAbstractNode> unpack;
        unpack.reserve(2);

        switch (dst.getBitSize()) {

          /* XMM */
          case triton::bitsize::dqword:
            unpack.push_back(this->astCtxt->extract(127, 64, op2));
            unpack.push_back(this->astCtxt->extract(127, 64, op1));
            break;

          default:
            throw triton::exceptions::Semantics("x86Semantics::punpckhqdq_s(): Invalid operand size.");
        }

        auto node = this->astCtxt->concat(unpack);

        /* Create symbolic expression */
        auto expr = this->symbolicEngine->createSymbolicExpression(inst, node, dst, "PUNPCKHQDQ operation");

        /* Apply the taint */
        expr->isTainted = this->taintEngine->taintUnion(dst, src);

        /* Update the symbolic control flow */
        this->controlFlow_s(inst);
      }


      void x86Semantics::punpckhwd_s(triton::arch::Instruction& inst) {
        auto& dst = inst.operands[0];
        auto& src = inst.operands[1];

        /* Create symbolic operands */
        auto op1 = this->symbolicEngine->getOperandAst(inst, dst);
        auto op2 = this->symbolicEngine->getOperandAst(inst, src);

        /* Create the semantics */
        std::vector<triton::ast::SharedAbstractNode> unpack;
        unpack.reserve(12);

        switch (dst.getBitSize()) {

          /* MMX */
          case triton::bitsize::qword:
            unpack.push_back(this->astCtxt->extract(63, 48, op2));
            unpack.push_back(this->astCtxt->extract(63, 48, op1));
            unpack.push_back(this->astCtxt->extract(47, 32, op2));
            unpack.push_back(this->astCtxt->extract(47, 32, op1));
            break;

          /* XMM */
          case triton::bitsize::dqword:
            unpack.push_back(this->astCtxt->extract(127, 112, op2));
            unpack.push_back(this->astCtxt->extract(127, 112, op1));
            unpack.push_back(this->astCtxt->extract(111, 96,  op2));
            unpack.push_back(this->astCtxt->extract(111, 96,  op1));
            unpack.push_back(this->astCtxt->extract(95,  80,  op2));
            unpack.push_back(this->astCtxt->extract(95,  80,  op1));
            unpack.push_back(this->astCtxt->extract(79,  64,  op2));
            unpack.push_back(this->astCtxt->extract(79,  64,  op1));
            break;

          default:
            throw triton::exceptions::Semantics("x86Semantics::punpckhwd_s(): Invalid operand size.");
        }

        auto node = this->astCtxt->concat(unpack);

        /* Create symbolic expression */
        auto expr = this->symbolicEngine->createSymbolicExpression(inst, node, dst, "PUNPCKHWD operation");

        /* Update the x87 FPU Tag Word */
        if (dst.getBitSize() == triton::bitsize::qword) {
          this->updateFTW(inst, expr);
        }

        /* Apply the taint */
        expr->isTainted = this->taintEngine->taintUnion(dst, src);

        /* Update the symbolic control flow */
        this->controlFlow_s(inst);
      }


      void x86Semantics::punpcklbw_s(triton::arch::Instruction& inst) {
        auto& dst = inst.operands[0];
        auto& src = inst.operands[1];

        /* Create symbolic operands */
        auto op1 = this->symbolicEngine->getOperandAst(inst, dst);
        auto op2 = this->symbolicEngine->getOperandAst(inst, src);

        /* Create the semantics */
        std::vector<triton::ast::SharedAbstractNode> unpack;
        unpack.reserve(24);

        switch (dst.getBitSize()) {

          /* MMX */
          case triton::bitsize::qword:
            unpack.push_back(this->astCtxt->extract(31, 24, op2));
            unpack.push_back(this->astCtxt->extract(31, 24, op1));
            unpack.push_back(this->astCtxt->extract(23, 16, op2));
            unpack.push_back(this->astCtxt->extract(23, 16, op1));
            unpack.push_back(this->astCtxt->extract(15, 8,  op2));
            unpack.push_back(this->astCtxt->extract(15, 8,  op1));
            unpack.push_back(this->astCtxt->extract(7,  0,  op2));
            unpack.push_back(this->astCtxt->extract(7,  0,  op1));
            break;

          /* XMM */
          case triton::bitsize::dqword:
            unpack.push_back(this->astCtxt->extract(63, 56, op2));
            unpack.push_back(this->astCtxt->extract(63, 56, op1));
            unpack.push_back(this->astCtxt->extract(55, 48, op2));
            unpack.push_back(this->astCtxt->extract(55, 48, op1));
            unpack.push_back(this->astCtxt->extract(47, 40, op2));
            unpack.push_back(this->astCtxt->extract(47, 40, op1));
            unpack.push_back(this->astCtxt->extract(39, 32, op2));
            unpack.push_back(this->astCtxt->extract(39, 32, op1));
            unpack.push_back(this->astCtxt->extract(31, 24, op2));
            unpack.push_back(this->astCtxt->extract(31, 24, op1));
            unpack.push_back(this->astCtxt->extract(23, 16, op2));
            unpack.push_back(this->astCtxt->extract(23, 16, op1));
            unpack.push_back(this->astCtxt->extract(15, 8,  op2));
            unpack.push_back(this->astCtxt->extract(15, 8,  op1));
            unpack.push_back(this->astCtxt->extract(7,  0,  op2));
            unpack.push_back(this->astCtxt->extract(7,  0,  op1));
            break;

          default:
            throw triton::exceptions::Semantics("x86Semantics::punpcklbw_s(): Invalid operand size.");
        }

        auto node = this->astCtxt->concat(unpack);

        /* Create symbolic expression */
        auto expr = this->symbolicEngine->createSymbolicExpression(inst, node, dst, "PUNPCKLBW operation");

        /* Update the x87 FPU Tag Word */
        if (dst.getBitSize() == triton::bitsize::qword) {
          this->updateFTW(inst, expr);
        }

        /* Apply the taint */
        expr->isTainted = this->taintEngine->taintUnion(dst, src);

        /* Update the symbolic control flow */
        this->controlFlow_s(inst);
      }


      void x86Semantics::punpckldq_s(triton::arch::Instruction& inst) {
        auto& dst = inst.operands[0];
        auto& src = inst.operands[1];

        /* Create symbolic operands */
        auto op1 = this->symbolicEngine->getOperandAst(inst, dst);
        auto op2 = this->symbolicEngine->getOperandAst(inst, src);

        /* Create the semantics */
        std::vector<triton::ast::SharedAbstractNode> unpack;
        unpack.reserve(6);

        switch (dst.getBitSize()) {

          /* MMX */
          case triton::bitsize::qword:
            unpack.push_back(this->astCtxt->extract(31, 0, op2));
            unpack.push_back(this->astCtxt->extract(31, 0, op1));
            break;

          /* XMM */
          case triton::bitsize::dqword:
            unpack.push_back(this->astCtxt->extract(63, 32, op2));
            unpack.push_back(this->astCtxt->extract(63, 32, op1));
            unpack.push_back(this->astCtxt->extract(31, 0,  op2));
            unpack.push_back(this->astCtxt->extract(31, 0,  op1));
            break;

          default:
            throw triton::exceptions::Semantics("x86Semantics::punpckldq_s(): Invalid operand size.");
        }

        auto node = this->astCtxt->concat(unpack);

        /* Create symbolic expression */
        auto expr = this->symbolicEngine->createSymbolicExpression(inst, node, dst, "PUNPCKLDQ operation");

        /* Update the x87 FPU Tag Word */
        if (dst.getBitSize() == triton::bitsize::qword) {
          this->updateFTW(inst, expr);
        }

        /* Apply the taint */
        expr->isTainted = this->taintEngine->taintUnion(dst, src);

        /* Update the symbolic control flow */
        this->controlFlow_s(inst);
      }


      void x86Semantics::punpcklqdq_s(triton::arch::Instruction& inst) {
        auto& dst = inst.operands[0];
        auto& src = inst.operands[1];

        /* Create symbolic operands */
        auto op1 = this->symbolicEngine->getOperandAst(inst, dst);
        auto op2 = this->symbolicEngine->getOperandAst(inst, src);

        /* Create the semantics */
        std::vector<triton::ast::SharedAbstractNode> unpack;
        unpack.reserve(2);

        switch (dst.getBitSize()) {

          /* XMM */
          case triton::bitsize::dqword:
            unpack.push_back(this->astCtxt->extract(63, 0, op2));
            unpack.push_back(this->astCtxt->extract(63, 0, op1));
            break;

          default:
            throw triton::exceptions::Semantics("x86Semantics::punpcklqdq_s(): Invalid operand size.");
        }

        auto node = this->astCtxt->concat(unpack);

        /* Create symbolic expression */
        auto expr = this->symbolicEngine->createSymbolicExpression(inst, node, dst, "PUNPCKLQDQ operation");

        /* Apply the taint */
        expr->isTainted = this->taintEngine->taintUnion(dst, src);

        /* Update the symbolic control flow */
        this->controlFlow_s(inst);
      }


      void x86Semantics::punpcklwd_s(triton::arch::Instruction& inst) {
        auto& dst = inst.operands[0];
        auto& src = inst.operands[1];

        /* Create symbolic operands */
        auto op1 = this->symbolicEngine->getOperandAst(inst, dst);
        auto op2 = this->symbolicEngine->getOperandAst(inst, src);

        /* Create the semantics */
        std::vector<triton::ast::SharedAbstractNode> unpack;
        unpack.reserve(12);

        switch (dst.getBitSize()) {

          /* MMX */
          case triton::bitsize::qword:
            unpack.push_back(this->astCtxt->extract(31, 16, op2));
            unpack.push_back(this->astCtxt->extract(31, 16, op1));
            unpack.push_back(this->astCtxt->extract(15, 0,  op2));
            unpack.push_back(this->astCtxt->extract(15, 0,  op1));
            break;

          /* XMM */
          case triton::bitsize::dqword:
            unpack.push_back(this->astCtxt->extract(63, 48, op2));
            unpack.push_back(this->astCtxt->extract(63, 48, op1));
            unpack.push_back(this->astCtxt->extract(47, 32, op2));
            unpack.push_back(this->astCtxt->extract(47, 32, op1));
            unpack.push_back(this->astCtxt->extract(31, 16, op2));
            unpack.push_back(this->astCtxt->extract(31, 16, op1));
            unpack.push_back(this->astCtxt->extract(15, 0,  op2));
            unpack.push_back(this->astCtxt->extract(15, 0,  op1));
            break;

          default:
            throw triton::exceptions::Semantics("x86Semantics::punpcklwd_s(): Invalid operand size.");
        }

        auto node = this->astCtxt->concat(unpack);

        /* Create symbolic expression */
        auto expr = this->symbolicEngine->createSymbolicExpression(inst, node, dst, "PUNPCKLWD operation");

        /* Update the x87 FPU Tag Word */
        if (dst.getBitSize() == triton::bitsize::qword) {
          this->updateFTW(inst, expr);
        }

        /* Apply the taint */
        expr->isTainted = this->taintEngine->taintUnion(dst, src);

        /* Update the symbolic control flow */
        this->controlFlow_s(inst);
      }


      void x86Semantics::push_s(triton::arch::Instruction& inst) {
        auto& src           = inst.operands[0];
        triton::uint32 size = src.getSize();

        /* Create symbolic operands */
        auto op1 = this->symbolicEngine->getOperandAst(inst, src);

        /* Create the semantics - side effect */
        auto  stackValue = alignSubStack_s(inst, size);
        auto  dst        = triton::arch::OperandWrapper(triton::arch::MemoryAccess(stackValue, size));

        /* Create the semantics */
        auto node = this->astCtxt->zx(dst.getBitSize() - src.getBitSize(), op1);

        /* Create symbolic expression */
        auto expr = this->symbolicEngine->createSymbolicExpression(inst, node, dst, "PUSH operation");

        /* Spread taint */
        expr->isTainted = this->taintEngine->taintAssignment(dst, src);

        /* Update the symbolic control flow */
        this->controlFlow_s(inst);
      }


      void x86Semantics::pushal_s(triton::arch::Instruction& inst) {
        auto stack      = this->architecture->getStackPointer();
        auto stackValue = static_cast<triton::uint64>(this->architecture->getConcreteRegisterValue(stack));
        auto dst1       = triton::arch::OperandWrapper(triton::arch::MemoryAccess(stackValue-(stack.getSize() * 1), stack.getSize()));
        auto dst2       = triton::arch::OperandWrapper(triton::arch::MemoryAccess(stackValue-(stack.getSize() * 2), stack.getSize()));
        auto dst3       = triton::arch::OperandWrapper(triton::arch::MemoryAccess(stackValue-(stack.getSize() * 3), stack.getSize()));
        auto dst4       = triton::arch::OperandWrapper(triton::arch::MemoryAccess(stackValue-(stack.getSize() * 4), stack.getSize()));
        auto dst5       = triton::arch::OperandWrapper(triton::arch::MemoryAccess(stackValue-(stack.getSize() * 5), stack.getSize()));
        auto dst6       = triton::arch::OperandWrapper(triton::arch::MemoryAccess(stackValue-(stack.getSize() * 6), stack.getSize()));
        auto dst7       = triton::arch::OperandWrapper(triton::arch::MemoryAccess(stackValue-(stack.getSize() * 7), stack.getSize()));
        auto dst8       = triton::arch::OperandWrapper(triton::arch::MemoryAccess(stackValue-(stack.getSize() * 8), stack.getSize()));
        auto src1       = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_EAX));
        auto src2       = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_ECX));
        auto src3       = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_EDX));
        auto src4       = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_EBX));
        auto src5       = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_ESP));
        auto src6       = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_EBP));
        auto src7       = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_ESI));
        auto src8       = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_EDI));

        /* Create symbolic operands */
        auto op1 = this->symbolicEngine->getOperandAst(inst, src1);
        auto op2 = this->symbolicEngine->getOperandAst(inst, src2);
        auto op3 = this->symbolicEngine->getOperandAst(inst, src3);
        auto op4 = this->symbolicEngine->getOperandAst(inst, src4);
        auto op5 = this->symbolicEngine->getOperandAst(inst, src5);
        auto op6 = this->symbolicEngine->getOperandAst(inst, src6);
        auto op7 = this->symbolicEngine->getOperandAst(inst, src7);
        auto op8 = this->symbolicEngine->getOperandAst(inst, src8);

        /* Create the semantics */
        auto node1 = this->astCtxt->zx(dst1.getBitSize() - src1.getBitSize(), op1);
        auto node2 = this->astCtxt->zx(dst2.getBitSize() - src2.getBitSize(), op2);
        auto node3 = this->astCtxt->zx(dst3.getBitSize() - src3.getBitSize(), op3);
        auto node4 = this->astCtxt->zx(dst4.getBitSize() - src4.getBitSize(), op4);
        auto node5 = this->astCtxt->zx(dst5.getBitSize() - src5.getBitSize(), op5);
        auto node6 = this->astCtxt->zx(dst6.getBitSize() - src6.getBitSize(), op6);
        auto node7 = this->astCtxt->zx(dst7.getBitSize() - src7.getBitSize(), op7);
        auto node8 = this->astCtxt->zx(dst8.getBitSize() - src8.getBitSize(), op8);

        /* Create symbolic expression */
        alignSubStack_s(inst, 32);
        auto expr1 = this->symbolicEngine->createSymbolicExpression(inst, node1, dst1, "PUSHAL EAX operation");
        auto expr2 = this->symbolicEngine->createSymbolicExpression(inst, node2, dst2, "PUSHAL ECX operation");
        auto expr3 = this->symbolicEngine->createSymbolicExpression(inst, node3, dst3, "PUSHAL EDX operation");
        auto expr4 = this->symbolicEngine->createSymbolicExpression(inst, node4, dst4, "PUSHAL EBX operation");
        auto expr5 = this->symbolicEngine->createSymbolicExpression(inst, node5, dst5, "PUSHAL ESP operation");
        auto expr6 = this->symbolicEngine->createSymbolicExpression(inst, node6, dst6, "PUSHAL EBP operation");
        auto expr7 = this->symbolicEngine->createSymbolicExpression(inst, node7, dst7, "PUSHAL ESI operation");
        auto expr8 = this->symbolicEngine->createSymbolicExpression(inst, node8, dst8, "PUSHAL EDI operation");

        /* Spread taint */
        expr1->isTainted = this->taintEngine->taintAssignment(dst1, src1);
        expr2->isTainted = this->taintEngine->taintAssignment(dst2, src2);
        expr3->isTainted = this->taintEngine->taintAssignment(dst3, src3);
        expr4->isTainted = this->taintEngine->taintAssignment(dst4, src4);
        expr5->isTainted = this->taintEngine->taintAssignment(dst5, src5);
        expr6->isTainted = this->taintEngine->taintAssignment(dst6, src6);
        expr7->isTainted = this->taintEngine->taintAssignment(dst7, src7);
        expr8->isTainted = this->taintEngine->taintAssignment(dst8, src8);

        /* Update the symbolic control flow */
        this->controlFlow_s(inst);
      }


      void x86Semantics::pushfd_s(triton::arch::Instruction& inst) {
        auto stack = this->architecture->getStackPointer();

        /* Create the semantics - side effect */
        auto stackValue = alignSubStack_s(inst, stack.getSize());
        auto dst        = triton::arch::OperandWrapper(triton::arch::MemoryAccess(stackValue, stack.getSize()));
        auto src1       = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_CF));
        auto src2       = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_PF));
        auto src3       = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_AF));
        auto src4       = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_ZF));
        auto src5       = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_SF));
        auto src6       = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_TF));
        auto src7       = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_IF));
        auto src8       = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_DF));
        auto src9       = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_OF));
        auto src10      = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_NT));
        auto src11      = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_AC));
        auto src12      = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_VIF));
        auto src13      = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_VIP));
        auto src14      = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_ID));

        /* Create symbolic operands */
        auto op1  = this->symbolicEngine->getOperandAst(inst, src1);
        auto op2  = this->symbolicEngine->getOperandAst(inst, src2);
        auto op3  = this->symbolicEngine->getOperandAst(inst, src3);
        auto op4  = this->symbolicEngine->getOperandAst(inst, src4);
        auto op5  = this->symbolicEngine->getOperandAst(inst, src5);
        auto op6  = this->symbolicEngine->getOperandAst(inst, src6);
        auto op7  = this->symbolicEngine->getOperandAst(inst, src7);
        auto op8  = this->symbolicEngine->getOperandAst(inst, src8);
        auto op9  = this->symbolicEngine->getOperandAst(inst, src9);
        auto op10 = this->symbolicEngine->getOperandAst(inst, src10);
        auto op11 = this->symbolicEngine->getOperandAst(inst, src11);
        auto op12 = this->symbolicEngine->getOperandAst(inst, src12);
        auto op13 = this->symbolicEngine->getOperandAst(inst, src13);
        auto op14 = this->symbolicEngine->getOperandAst(inst, src14);

        /* Create the semantics */
        std::vector<triton::ast::SharedAbstractNode> eflags;
        eflags.reserve(22);

        eflags.push_back(op14);
        eflags.push_back(op13);
        eflags.push_back(op12);
        eflags.push_back(op11);
        eflags.push_back(this->astCtxt->bvfalse()); /* vm */
        eflags.push_back(this->astCtxt->bvfalse()); /* rf */
        eflags.push_back(this->astCtxt->bvfalse()); /* Reserved */
        eflags.push_back(op10);
        eflags.push_back(this->astCtxt->bvfalse()); /* iopl */
        eflags.push_back(this->astCtxt->bvfalse()); /* iopl */
        eflags.push_back(op9);
        eflags.push_back(op8);
        eflags.push_back(op7);
        eflags.push_back(op6);
        eflags.push_back(op5);
        eflags.push_back(op4);
        eflags.push_back(this->astCtxt->bvfalse()); /* Reserved */
        eflags.push_back(op3);
        eflags.push_back(this->astCtxt->bvfalse()); /* Reserved */
        eflags.push_back(op2);
        eflags.push_back(this->astCtxt->bvtrue()); /* Reserved */
        eflags.push_back(op1);

        auto node = this->astCtxt->zx(
                      dst.getBitSize() - static_cast<triton::uint32>(eflags.size()),
                      this->astCtxt->concat(eflags)
                    );

        /* Create symbolic expression */
        auto expr = this->symbolicEngine->createSymbolicExpression(inst, node, dst, "PUSHFD operation");

        /* Spread taint */
        expr->isTainted = this->taintEngine->taintAssignment(dst, src1);
        expr->isTainted = this->taintEngine->taintUnion(dst, src2);
        expr->isTainted = this->taintEngine->taintUnion(dst, src3);
        expr->isTainted = this->taintEngine->taintUnion(dst, src4);
        expr->isTainted = this->taintEngine->taintUnion(dst, src5);
        expr->isTainted = this->taintEngine->taintUnion(dst, src6);
        expr->isTainted = this->taintEngine->taintUnion(dst, src7);
        expr->isTainted = this->taintEngine->taintUnion(dst, src8);
        expr->isTainted = this->taintEngine->taintUnion(dst, src9);
        expr->isTainted = this->taintEngine->taintUnion(dst, src10);
        expr->isTainted = this->taintEngine->taintUnion(dst, src11);
        expr->isTainted = this->taintEngine->taintUnion(dst, src12);
        expr->isTainted = this->taintEngine->taintUnion(dst, src13);
        expr->isTainted = this->taintEngine->taintUnion(dst, src14);

        /* Update the symbolic control flow */
        this->controlFlow_s(inst);
      }


      void x86Semantics::pushfq_s(triton::arch::Instruction& inst) {
        auto stack = this->architecture->getStackPointer();

        /* Create the semantics - side effect */
        auto stackValue = alignSubStack_s(inst, stack.getSize());
        auto dst        = triton::arch::OperandWrapper(triton::arch::MemoryAccess(stackValue, stack.getSize()));
        auto src1       = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_CF));
        auto src2       = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_PF));
        auto src3       = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_AF));
        auto src4       = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_ZF));
        auto src5       = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_SF));
        auto src6       = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_TF));
        auto src7       = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_IF));
        auto src8       = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_DF));
        auto src9       = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_OF));
        auto src10      = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_NT));
        auto src11      = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_AC));
        auto src12      = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_VIF));
        auto src13      = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_VIP));
        auto src14      = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_ID));

        /* Create symbolic operands */
        auto op1  = this->symbolicEngine->getOperandAst(inst, src1);
        auto op2  = this->symbolicEngine->getOperandAst(inst, src2);
        auto op3  = this->symbolicEngine->getOperandAst(inst, src3);
        auto op4  = this->symbolicEngine->getOperandAst(inst, src4);
        auto op5  = this->symbolicEngine->getOperandAst(inst, src5);
        auto op6  = this->symbolicEngine->getOperandAst(inst, src6);
        auto op7  = this->symbolicEngine->getOperandAst(inst, src7);
        auto op8  = this->symbolicEngine->getOperandAst(inst, src8);
        auto op9  = this->symbolicEngine->getOperandAst(inst, src9);
        auto op10 = this->symbolicEngine->getOperandAst(inst, src10);
        auto op11 = this->symbolicEngine->getOperandAst(inst, src11);
        auto op12 = this->symbolicEngine->getOperandAst(inst, src12);
        auto op13 = this->symbolicEngine->getOperandAst(inst, src13);
        auto op14 = this->symbolicEngine->getOperandAst(inst, src14);

        /* Create the semantics */
        std::vector<triton::ast::SharedAbstractNode> eflags;
        eflags.reserve(22);

        eflags.push_back(op14);
        eflags.push_back(op13);
        eflags.push_back(op12);
        eflags.push_back(op11);
        eflags.push_back(this->astCtxt->bvfalse()); /* vm */
        eflags.push_back(this->astCtxt->bvfalse()); /* rf */
        eflags.push_back(this->astCtxt->bvfalse()); /* Reserved */
        eflags.push_back(op10);
        eflags.push_back(this->astCtxt->bvfalse()); /* iopl */
        eflags.push_back(this->astCtxt->bvfalse()); /* iopl */
        eflags.push_back(op9);
        eflags.push_back(op8);
        eflags.push_back(op7);
        eflags.push_back(op6);
        eflags.push_back(op5);
        eflags.push_back(op4);
        eflags.push_back(this->astCtxt->bvfalse()); /* Reserved */
        eflags.push_back(op3);
        eflags.push_back(this->astCtxt->bvfalse()); /* Reserved */
        eflags.push_back(op2);
        eflags.push_back(this->astCtxt->bvtrue()); /* Reserved */
        eflags.push_back(op1);

        auto node = this->astCtxt->zx(
                      dst.getBitSize() - static_cast<triton::uint32>(eflags.size()),
                      this->astCtxt->concat(eflags)
                    );

        /* Create symbolic expression */
        auto expr = this->symbolicEngine->createSymbolicExpression(inst, node, dst, "PUSHFQ operation");

        /* Spread taint */
        expr->isTainted = this->taintEngine->taintAssignment(dst, src1);
        expr->isTainted = this->taintEngine->taintUnion(dst, src2);
        expr->isTainted = this->taintEngine->taintUnion(dst, src3);
        expr->isTainted = this->taintEngine->taintUnion(dst, src4);
        expr->isTainted = this->taintEngine->taintUnion(dst, src5);
        expr->isTainted = this->taintEngine->taintUnion(dst, src6);
        expr->isTainted = this->taintEngine->taintUnion(dst, src7);
        expr->isTainted = this->taintEngine->taintUnion(dst, src8);
        expr->isTainted = this->taintEngine->taintUnion(dst, src9);
        expr->isTainted = this->taintEngine->taintUnion(dst, src10);
        expr->isTainted = this->taintEngine->taintUnion(dst, src11);
        expr->isTainted = this->taintEngine->taintUnion(dst, src12);
        expr->isTainted = this->taintEngine->taintUnion(dst, src13);
        expr->isTainted = this->taintEngine->taintUnion(dst, src14);

        /* Update the symbolic control flow */
        this->controlFlow_s(inst);
      }


      void x86Semantics::pxor_s(triton::arch::Instruction& inst) {
        auto& dst = inst.operands[0];
        auto& src = inst.operands[1];

        /* Create symbolic operands */
        auto op1 = this->symbolicEngine->getOperandAst(inst, dst);
        auto op2 = this->symbolicEngine->getOperandAst(inst, src);

        /* Create the semantics */
        auto node = this->astCtxt->bvxor(op1, op2);

        /* Create symbolic expression */
        auto expr = this->symbolicEngine->createSymbolicExpression(inst, node, dst, "PXOR operation");

        /* Update the x87 FPU Tag Word */
        this->updateFTW(inst, expr);

        /* Spread taint */
        if (dst.getType() == OP_REG && src.getRegister() == dst.getRegister())
          this->taintEngine->setTaint(src, false);
        else
          expr->isTainted = this->taintEngine->taintUnion(dst, src);

        /* Update the symbolic control flow */
        this->controlFlow_s(inst);
      }


      void x86Semantics::rcl_s(triton::arch::Instruction& inst) {
        auto& dst   = inst.operands[0];
        auto& src   = inst.operands[1];
        auto  srcCf = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_CF));

        /* Create symbolic operands */
        auto op1    = this->symbolicEngine->getOperandAst(inst, dst);
        auto op2    = this->symbolicEngine->getOperandAst(inst, src);
        auto op3    = this->symbolicEngine->getOperandAst(inst, srcCf);

        switch (dst.getBitSize()) {
          /* Mask: 0x1f without MOD */
          case triton::bitsize::qword:
            op2 = this->astCtxt->bvand(
                    op2,
                    this->astCtxt->bv(triton::bitsize::qword-1, src.getBitSize())
                  );
            break;

          /* Mask: 0x1f without MOD */
          case triton::bitsize::dword:
            op2 = this->astCtxt->bvand(
                    op2,
                    this->astCtxt->bv(triton::bitsize::dword-1, src.getBitSize())
                  );
            break;

          /* Mask: 0x1f MOD size + 1 */
          case triton::bitsize::word:
          case triton::bitsize::byte:
            op2 = this->astCtxt->bvsmod(
                    this->astCtxt->bvand(
                      op2,
                      this->astCtxt->bv(triton::bitsize::dword-1, src.getBitSize())),
                    this->astCtxt->bv(dst.getBitSize()+1, src.getBitSize())
                  );
            break;

          default:
            throw triton::exceptions::Semantics("x86Semantics::rcl_s(): Invalid destination size");
        }

        /* Create the semantics */
        auto node1 = this->astCtxt->bvrol(
                       this->astCtxt->concat(op3, op1),
                       this->astCtxt->zx(((op1->getBitvectorSize() + op3->getBitvectorSize()) - op2->getBitvectorSize()), op2)
                     );

        /* Create symbolic expression */
        auto expr1 = this->symbolicEngine->createSymbolicVolatileExpression(inst, node1, "RCL tempory operation");

        /* Spread taint */
        expr1->isTainted = this->taintEngine->isTainted(dst) | this->taintEngine->isTainted(src);

        /* Create the semantics */
        auto node2 = this->astCtxt->extract(dst.getBitSize()-1, 0, node1);

        /* Create symbolic expression */
        auto expr2 = this->symbolicEngine->createSymbolicExpression(inst, node2, dst, "RCL operation");

        /* Spread taint */
        expr2->isTainted = this->taintEngine->taintUnion(dst, src);
        expr2->isTainted = this->taintEngine->taintUnion(dst, srcCf);

        /* Update symbolic flags */
        this->cfRcl_s(inst, expr2, node1, op2);
        this->ofRol_s(inst, expr2, dst, op2); /* Same as ROL */

        /* Tag undefined flags */
        if (op2->evaluate() > 1) {
          this->undefined_s(inst, this->architecture->getRegister(ID_REG_X86_OF));
        }

        /* Update the symbolic control flow */
        this->controlFlow_s(inst);
      }


      void x86Semantics::rcr_s(triton::arch::Instruction& inst) {
        auto& dst   = inst.operands[0];
        auto& src   = inst.operands[1];
        auto  srcCf = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_CF));

        /* Create symbolic operands */
        auto op1    = this->symbolicEngine->getOperandAst(inst, dst);
        auto op2    = this->symbolicEngine->getOperandAst(inst, src);
        auto op3    = this->symbolicEngine->getOperandAst(inst, srcCf);

        switch (dst.getBitSize()) {
          /* Mask: 0x3f without MOD */
          case triton::bitsize::qword:
            op2 = this->astCtxt->bvand(
                    op2,
                    this->astCtxt->bv(triton::bitsize::qword-1, src.getBitSize())
                  );
            break;

          /* Mask: 0x1f without MOD */
          case triton::bitsize::dword:
            op2 = this->astCtxt->bvand(
                    op2,
                    this->astCtxt->bv(triton::bitsize::dword-1, src.getBitSize())
                  );
            break;

          /* Mask: 0x1f MOD size + 1 */
          case triton::bitsize::word:
          case triton::bitsize::byte:
            op2 = this->astCtxt->bvsmod(
                    this->astCtxt->bvand(
                      op2,
                      this->astCtxt->bv(triton::bitsize::dword-1, src.getBitSize())),
                    this->astCtxt->bv(dst.getBitSize()+1, src.getBitSize())
                  );
            break;

          default:
            throw triton::exceptions::Semantics("x86Semantics::rcr_s(): Invalid destination size");
        }

        /* Create the semantics */
        auto node1 = this->astCtxt->bvror(
                       this->astCtxt->concat(op3, op1),
                       this->astCtxt->zx(((op1->getBitvectorSize() + op3->getBitvectorSize()) - op2->getBitvectorSize()), op2)
                     );

        /* Create symbolic expression */
        auto expr1 = this->symbolicEngine->createSymbolicVolatileExpression(inst, node1, "RCR tempory operation");

        /* Spread taint */
        expr1->isTainted = this->taintEngine->isTainted(dst) | this->taintEngine->isTainted(src);

        /* Create the semantics */
        auto node2 = this->astCtxt->extract(dst.getBitSize()-1, 0, node1);

        /* Create symbolic expression */
        auto expr2 = this->symbolicEngine->createSymbolicExpression(inst, node2, dst, "RCR operation");

        /* Spread taint */
        expr2->isTainted = this->taintEngine->taintUnion(dst, src);
        expr2->isTainted = this->taintEngine->taintUnion(dst, srcCf);

        /* Update symbolic flags */
        this->ofRcr_s(inst, expr2, dst, op1, op2); /* OF must be set before CF */
        this->cfRcr_s(inst, expr2, dst, node1, op2);

        /* Tag undefined flags */
        if (op2->evaluate() > 1) {
          this->undefined_s(inst, this->architecture->getRegister(ID_REG_X86_OF));
        }

        /* Update the symbolic control flow */
        this->controlFlow_s(inst);
      }


      void x86Semantics::rdtsc_s(triton::arch::Instruction& inst) {
        auto src  = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_TSC));
        auto dst1 = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_EDX));
        auto dst2 = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_EAX));

        /* Create symbolic operands */
        auto op   = this->symbolicEngine->getOperandAst(inst, src);
        auto high = this->astCtxt->extract((triton::bitsize::qword - 1), triton::bitsize::dword, op);
        auto low  = this->astCtxt->extract((triton::bitsize::dword - 1), 0, op);

        /* Create symbolic expression */
        auto expr1 = this->symbolicEngine->createSymbolicExpression(inst, high, dst1, "RDTSC EDX operation");
        auto expr2 = this->symbolicEngine->createSymbolicExpression(inst, low, dst2, "RDTSC EAX operation");

        /* Spread taint */
        expr1->isTainted = this->taintEngine->taintUnion(dst1, src);
        expr2->isTainted = this->taintEngine->taintUnion(dst2, src);

        /* Update the symbolic control flow */
        this->controlFlow_s(inst);
      }


      void x86Semantics::ret_s(triton::arch::Instruction& inst) {
        auto stack      = this->architecture->getStackPointer();
        auto stackValue = static_cast<triton::uint64>(this->architecture->getConcreteRegisterValue(stack));
        auto pc         = triton::arch::OperandWrapper(this->architecture->getProgramCounter());
        auto sp         = triton::arch::OperandWrapper(triton::arch::MemoryAccess(stackValue, stack.getSize()));

        /* Create symbolic operands */
        auto op1 = this->symbolicEngine->getOperandAst(inst, sp);

        /* Create the semantics */
        auto node = op1;

        /* Create symbolic expression */
        auto expr = this->symbolicEngine->createSymbolicExpression(inst, node, pc, "Program Counter");

        /* Spread taint */
        expr->isTainted = this->taintEngine->taintAssignment(pc, sp);

        /* Create the semantics - side effect */
        alignAddStack_s(inst, sp.getSize());

        /* Create the semantics - side effect */
        if (inst.operands.size() > 0) {
          auto offset = inst.operands[0].getImmediate();
          this->symbolicEngine->getImmediateAst(inst, offset);
          alignAddStack_s(inst, static_cast<triton::uint32>(offset.getValue()));
        }

        /* Create the path constraint */
        this->symbolicEngine->pushPathConstraint(inst, expr);
      }


      void x86Semantics::rol_s(triton::arch::Instruction& inst) {
        auto& dst = inst.operands[0];
        auto& src = inst.operands[1];

        /* Create symbolic operands */
        auto op1    = this->symbolicEngine->getOperandAst(inst, dst);
        auto op2    = this->symbolicEngine->getOperandAst(inst, src);
        auto op2bis = this->symbolicEngine->getOperandAst(src);

        switch (dst.getBitSize()) {
          /* Mask 0x3f MOD size */
          case triton::bitsize::qword:
            op2 = this->astCtxt->bvsmod(
                    this->astCtxt->bvand(
                      op2,
                      this->astCtxt->bv(triton::bitsize::qword-1, src.getBitSize())),
                    this->astCtxt->bv(dst.getBitSize(), src.getBitSize())
                  );

            op2bis = this->astCtxt->bvand(
                       op2bis,
                       this->astCtxt->bv(triton::bitsize::qword-1, src.getBitSize())
                     );
            break;

          /* Mask 0x1f MOD size */
          case triton::bitsize::dword:
          case triton::bitsize::word:
          case triton::bitsize::byte:
            op2 = this->astCtxt->bvsmod(
                    this->astCtxt->bvand(
                      op2,
                      this->astCtxt->bv(triton::bitsize::dword-1, src.getBitSize())),
                    this->astCtxt->bv(dst.getBitSize(), src.getBitSize())
                  );

            op2bis = this->astCtxt->bvand(
                       op2bis,
                       this->astCtxt->bv(triton::bitsize::dword-1, src.getBitSize())
                     );
            break;

          default:
            throw triton::exceptions::Semantics("x86Semantics::rol_s(): Invalid destination size");
        }

        /* Create the semantics */
        auto node = this->astCtxt->bvrol(
                      op1,
                      this->astCtxt->zx(op1->getBitvectorSize() - op2->getBitvectorSize(), op2)
                    );

        /* Create symbolic expression */
        auto expr = this->symbolicEngine->createSymbolicExpression(inst, node, dst, "ROL operation");

        /* Spread taint */
        expr->isTainted = this->taintEngine->taintUnion(dst, src);

        /* Update symbolic flags */
        this->cfRol_s(inst, expr, dst, op2bis);
        this->ofRol_s(inst, expr, dst, op2bis);

        /* Tag undefined flags */
        if (op2->evaluate() > 1) {
          this->undefined_s(inst, this->architecture->getRegister(ID_REG_X86_OF));
        }

        /* Update the symbolic control flow */
        this->controlFlow_s(inst);
      }


      void x86Semantics::ror_s(triton::arch::Instruction& inst) {
        auto& dst = inst.operands[0];
        auto& src = inst.operands[1];

        /* Create symbolic operands */
        auto op1    = this->symbolicEngine->getOperandAst(inst, dst);
        auto op2    = this->symbolicEngine->getOperandAst(inst, src);
        auto op2bis = this->symbolicEngine->getOperandAst(src);

        switch (dst.getBitSize()) {
          /* Mask 0x3f MOD size */
          case triton::bitsize::qword:
            op2 = this->astCtxt->bvsmod(
                    this->astCtxt->bvand(
                      op2,
                      this->astCtxt->bv(triton::bitsize::qword-1, src.getBitSize())),
                    this->astCtxt->bv(dst.getBitSize(), src.getBitSize())
                  );

            op2bis = this->astCtxt->bvand(
                       op2bis,
                       this->astCtxt->bv(triton::bitsize::qword-1, src.getBitSize())
                     );
            break;

          /* Mask 0x1f MOD size */
          case triton::bitsize::dword:
          case triton::bitsize::word:
          case triton::bitsize::byte:
            op2 = this->astCtxt->bvsmod(
                    this->astCtxt->bvand(
                      op2,
                      this->astCtxt->bv(triton::bitsize::dword-1, src.getBitSize())),
                    this->astCtxt->bv(dst.getBitSize(), src.getBitSize())
                  );

            op2bis = this->astCtxt->bvand(
                       op2bis,
                       this->astCtxt->bv(triton::bitsize::dword-1, src.getBitSize())
                     );
            break;

          default:
            throw triton::exceptions::Semantics("x86Semantics::ror_s(): Invalid destination size");
        }

        /* Create the semantics */
        auto node = this->astCtxt->bvror(
                      op1,
                      this->astCtxt->zx(op1->getBitvectorSize() - op2->getBitvectorSize(), op2)
                    );

        /* Create symbolic expression */
        auto expr = this->symbolicEngine->createSymbolicExpression(inst, node, dst, "ROR operation");

        /* Spread taint */
        expr->isTainted = this->taintEngine->taintUnion(dst, src);

        /* Update symbolic flags */
        this->cfRor_s(inst, expr, dst, op2bis);
        this->ofRor_s(inst, expr, dst, op2bis);

        /* Tag undefined flags */
        if (op2->evaluate() > 1) {
          this->undefined_s(inst, this->architecture->getRegister(ID_REG_X86_OF));
        }

        /* Update the symbolic control flow */
        this->controlFlow_s(inst);
      }


      void x86Semantics::rorx_s(triton::arch::Instruction& inst) {
        auto& dst  = inst.operands[0];
        auto& src1 = inst.operands[1];
        auto& src2 = inst.operands[2];

        /* Create symbolic operands */
        auto op1 = this->symbolicEngine->getOperandAst(inst, src1);
        auto op2 = this->symbolicEngine->getOperandAst(inst, src2);

        switch (dst.getBitSize()) {
          /* Mask 0x3f MOD size */
          case triton::bitsize::qword:
            op2 = this->astCtxt->bvand(op2, this->astCtxt->bv(triton::bitsize::qword-1, src2.getBitSize()));
            break;

          /* Mask 0x1f MOD size */
          case triton::bitsize::dword:
            op2 = this->astCtxt->bvand(op2, this->astCtxt->bv(triton::bitsize::dword-1, src2.getBitSize()));
            break;

          default:
            throw triton::exceptions::Semantics("x86Semantics::rorx_s(): Invalid destination size");
        }

        /* Create the semantics */
        auto node = this->astCtxt->bvror(
                      op1,
                      this->astCtxt->zx(op1->getBitvectorSize() - op2->getBitvectorSize(), op2)
                    );

        /* Create symbolic expression */
        auto expr = this->symbolicEngine->createSymbolicExpression(inst, node, dst, "RORX operation");

        /* Spread taint */
        expr->isTainted = this->taintEngine->taintAssignment(dst, src1);
        expr->isTainted |= this->taintEngine->taintUnion(dst, src2);

        /* Update the symbolic control flow */
        this->controlFlow_s(inst);
      }


      void x86Semantics::sahf_s(triton::arch::Instruction& inst) {
        auto dst1 = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_SF));
        auto dst2 = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_ZF));
        auto dst3 = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_AF));
        auto dst4 = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_PF));
        auto dst5 = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_CF));
        auto src  = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_AH));

        /* Create symbolic operands */
        auto op1 = this->symbolicEngine->getOperandAst(inst, src);

        /* Create the semantics */
        auto node1 = this->astCtxt->extract(7, 7, op1);
        auto node2 = this->astCtxt->extract(6, 6, op1);
        auto node3 = this->astCtxt->extract(4, 4, op1);
        auto node4 = this->astCtxt->extract(2, 2, op1);
        auto node5 = this->astCtxt->extract(0, 0, op1);

        /* Create symbolic expression */
        auto expr1 = this->symbolicEngine->createSymbolicExpression(inst, node1, dst1.getRegister(), "SAHF SF operation");
        auto expr2 = this->symbolicEngine->createSymbolicExpression(inst, node2, dst2.getRegister(), "SAHF ZF operation");
        auto expr3 = this->symbolicEngine->createSymbolicExpression(inst, node3, dst3.getRegister(), "SAHF AF operation");
        auto expr4 = this->symbolicEngine->createSymbolicExpression(inst, node4, dst4.getRegister(), "SAHF PF operation");
        auto expr5 = this->symbolicEngine->createSymbolicExpression(inst, node5, dst5.getRegister(), "SAHF CF operation");

        /* Spread taint */
        expr1->isTainted = this->taintEngine->taintAssignment(dst1, src);
        expr2->isTainted = this->taintEngine->taintAssignment(dst2, src);
        expr3->isTainted = this->taintEngine->taintAssignment(dst3, src);
        expr4->isTainted = this->taintEngine->taintAssignment(dst4, src);
        expr5->isTainted = this->taintEngine->taintAssignment(dst5, src);

        /* Update the symbolic control flow */
        this->controlFlow_s(inst);
      }


      void x86Semantics::sar_s(triton::arch::Instruction& inst) {
        auto& dst   = inst.operands[0];
        auto& src   = inst.operands[1];

        /* Create symbolic operands */
        auto op1 = this->symbolicEngine->getOperandAst(inst, dst);
        auto op2 = this->astCtxt->zx(dst.getBitSize() - src.getBitSize(), this->symbolicEngine->getOperandAst(inst, src));

        if (dst.getBitSize() == triton::bitsize::qword)
          op2 = this->astCtxt->bvand(op2, this->astCtxt->bv(triton::bitsize::qword-1, dst.getBitSize()));
        else
          op2 = this->astCtxt->bvand(op2, this->astCtxt->bv(triton::bitsize::dword-1, dst.getBitSize()));

        /* Create the semantics */
        auto node = this->astCtxt->bvashr(op1, op2);

        /* Create symbolic expression */
        auto expr = this->symbolicEngine->createSymbolicExpression(inst, node, dst, "SAR operation");

        /* Spread taint */
        expr->isTainted = this->taintEngine->taintUnion(dst, src);

        /* Update symbolic flags */
        this->cfSar_s(inst, expr, dst, op1, op2);
        this->ofSar_s(inst, expr, dst, op2);
        this->pfShl_s(inst, expr, dst, op2); /* Same that shl */
        this->sfShl_s(inst, expr, dst, op2); /* Same that shl */
        this->zfShl_s(inst, expr, dst, op2); /* Same that shl */

        /* Tag undefined flags */
        if (op2->evaluate() != 0) {
          this->undefined_s(inst, this->architecture->getRegister(ID_REG_X86_AF));
        }

        if (op2->evaluate() > 1) {
          this->undefined_s(inst, this->architecture->getRegister(ID_REG_X86_OF));
        }

        /* Update the symbolic control flow */
        this->controlFlow_s(inst);
      }


      void x86Semantics::sarx_s(triton::arch::Instruction& inst) {
        auto& dst  = inst.operands[0];
        auto& src1 = inst.operands[1];
        auto& src2 = inst.operands[2];

        /* Create symbolic operands */
        auto op1 = this->symbolicEngine->getOperandAst(inst, src1);
        auto op2 = this->symbolicEngine->getOperandAst(inst, src2);

        switch (dst.getBitSize()) {
          /* Mask 0x3f MOD size */
          case triton::bitsize::qword:
            op2 = this->astCtxt->bvand(op2, this->astCtxt->bv(triton::bitsize::qword-1, src2.getBitSize()));
            break;

          /* Mask 0x1f MOD size */
          case triton::bitsize::dword:
            op2 = this->astCtxt->bvand(op2, this->astCtxt->bv(triton::bitsize::dword-1, src2.getBitSize()));
            break;

          default:
            throw triton::exceptions::Semantics("x86Semantics::sarx_s(): Invalid destination size");
        }

        /* Create the semantics */
        auto node = this->astCtxt->bvashr(op1, op2);

        /* Create symbolic expression */
        auto expr = this->symbolicEngine->createSymbolicExpression(inst, node, dst, "SARX operation");

        /* Spread taint */
        expr->isTainted = this->taintEngine->taintAssignment(dst, src1);
        expr->isTainted |= this->taintEngine->taintUnion(dst, src2);

        /* Update the symbolic control flow */
        this->controlFlow_s(inst);
      }


      void x86Semantics::sbb_s(triton::arch::Instruction& inst) {
        auto& dst   = inst.operands[0];
        auto& src   = inst.operands[1];
        auto  srcCf = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_CF));

        /* Create symbolic operands */
        auto op1 = this->symbolicEngine->getOperandAst(inst, dst);
        auto op2 = this->symbolicEngine->getOperandAst(inst, src);
        auto op3 = this->astCtxt->zx(src.getBitSize()-1, this->symbolicEngine->getOperandAst(inst, srcCf));

        /* Create the semantics */
        auto node = this->astCtxt->bvsub(op1, this->astCtxt->bvadd(op2, op3));

        /* Create symbolic expression */
        auto expr = this->symbolicEngine->createSymbolicExpression(inst, node, dst, "SBB operation");

        /* Spread taint */
        expr->isTainted = this->taintEngine->taintUnion(dst, src);
        expr->isTainted = this->taintEngine->taintUnion(dst, srcCf);

        /* Update symbolic flags */
        this->af_s(inst, expr, dst, op1, op2);
        this->cfSub_s(inst, expr, dst, op1, op2);
        this->ofSub_s(inst, expr, dst, op1, op2);
        this->pf_s(inst, expr, dst);
        this->sf_s(inst, expr, dst);
        this->zf_s(inst, expr, dst);

        /* Update the symbolic control flow */
        this->controlFlow_s(inst);
      }


      void x86Semantics::scasb_s(triton::arch::Instruction& inst) {
        auto& dst    = inst.operands[0];
        auto& src    = inst.operands[1];
        auto  index  = triton::arch::OperandWrapper(this->architecture->getParentRegister(ID_REG_X86_DI));
        auto  cx     = triton::arch::OperandWrapper(this->architecture->getParentRegister(ID_REG_X86_CX));
        auto  df     = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_DF));

        /* If the REP prefix is defined, convert REP into REPE */
        if (inst.getPrefix() == triton::arch::x86::ID_PREFIX_REP)
          inst.setPrefix(triton::arch::x86::ID_PREFIX_REPE);

        /* Check if there is a REP prefix and a counter to zero */
        if (inst.getPrefix() != triton::arch::x86::ID_PREFIX_INVALID && this->symbolicEngine->getOperandAst(cx)->evaluate().is_zero()) {
          this->controlFlow_s(inst);
          return;
        }

        /* Create symbolic operands */
        auto op1 = this->symbolicEngine->getOperandAst(inst, dst);
        auto op2 = this->symbolicEngine->getOperandAst(inst, src);
        auto op3 = this->symbolicEngine->getOperandAst(inst, index);
        auto op4 = this->symbolicEngine->getOperandAst(inst, df);

        /* Create the semantics */
        auto node1 = this->astCtxt->bvsub(op1, op2);
        auto node2 = this->astCtxt->ite(
                       this->astCtxt->equal(op4, this->astCtxt->bvfalse()),
                       this->astCtxt->bvadd(op3, this->astCtxt->bv(triton::size::byte, index.getBitSize())),
                       this->astCtxt->bvsub(op3, this->astCtxt->bv(triton::size::byte, index.getBitSize()))
                     );

        /* Create symbolic expression */
        auto expr1 = this->symbolicEngine->createSymbolicVolatileExpression(inst, node1, "SCASB operation");
        auto expr2 = this->symbolicEngine->createSymbolicExpression(inst, node2, index, "Index operation");

        /* Spread taint */
        expr1->isTainted = this->taintEngine->isTainted(dst) | this->taintEngine->isTainted(src);
        expr2->isTainted = this->taintEngine->taintUnion(index, index);

        /* Update symbolic flags */
        this->af_s(inst, expr1, dst, op1, op2, true);
        this->cfSub_s(inst, expr1, dst, op1, op2, true);
        this->ofSub_s(inst, expr1, dst, op1, op2, true);
        this->pf_s(inst, expr1, dst, true);
        this->sf_s(inst, expr1, dst, true);
        this->zf_s(inst, expr1, dst, true);

        /* Update the symbolic control flow */
        this->controlFlow_s(inst);
      }


      void x86Semantics::scasd_s(triton::arch::Instruction& inst) {
        auto& dst    = inst.operands[0];
        auto& src    = inst.operands[1];
        auto  index  = triton::arch::OperandWrapper(this->architecture->getParentRegister(ID_REG_X86_DI));
        auto  cx     = triton::arch::OperandWrapper(this->architecture->getParentRegister(ID_REG_X86_CX));
        auto  df     = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_DF));

        /* If the REP prefix is defined, convert REP into REPE */
        if (inst.getPrefix() == triton::arch::x86::ID_PREFIX_REP)
          inst.setPrefix(triton::arch::x86::ID_PREFIX_REPE);

        /* Check if there is a REP prefix and a counter to zero */
        if (inst.getPrefix() != triton::arch::x86::ID_PREFIX_INVALID && this->symbolicEngine->getOperandAst(cx)->evaluate().is_zero()) {
          this->controlFlow_s(inst);
          return;
        }

        /* Create symbolic operands */
        auto op1 = this->symbolicEngine->getOperandAst(inst, dst);
        auto op2 = this->symbolicEngine->getOperandAst(inst, src);
        auto op3 = this->symbolicEngine->getOperandAst(inst, index);
        auto op4 = this->symbolicEngine->getOperandAst(inst, df);

        /* Create the semantics */
        auto node1 = this->astCtxt->bvsub(op1, op2);
        auto node2 = this->astCtxt->ite(
                       this->astCtxt->equal(op4, this->astCtxt->bvfalse()),
                       this->astCtxt->bvadd(op3, this->astCtxt->bv(triton::size::dword, index.getBitSize())),
                       this->astCtxt->bvsub(op3, this->astCtxt->bv(triton::size::dword, index.getBitSize()))
                     );

        /* Create symbolic expression */
        auto expr1 = this->symbolicEngine->createSymbolicVolatileExpression(inst, node1, "SCASD operation");
        auto expr2 = this->symbolicEngine->createSymbolicExpression(inst, node2, index, "Index operation");

        /* Spread taint */
        expr1->isTainted = this->taintEngine->isTainted(dst) | this->taintEngine->isTainted(src);
        expr2->isTainted = this->taintEngine->taintUnion(index, index);

        /* Update symbolic flags */
        this->af_s(inst, expr1, dst, op1, op2, true);
        this->cfSub_s(inst, expr1, dst, op1, op2, true);
        this->ofSub_s(inst, expr1, dst, op1, op2, true);
        this->pf_s(inst, expr1, dst, true);
        this->sf_s(inst, expr1, dst, true);
        this->zf_s(inst, expr1, dst, true);

        /* Update the symbolic control flow */
        this->controlFlow_s(inst);
      }


      void x86Semantics::scasq_s(triton::arch::Instruction& inst) {
        auto& dst    = inst.operands[0];
        auto& src    = inst.operands[1];
        auto  index  = triton::arch::OperandWrapper(this->architecture->getParentRegister(ID_REG_X86_DI));
        auto  cx     = triton::arch::OperandWrapper(this->architecture->getParentRegister(ID_REG_X86_CX));
        auto  df     = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_DF));

        /* If the REP prefix is defined, convert REP into REPE */
        if (inst.getPrefix() == triton::arch::x86::ID_PREFIX_REP)
          inst.setPrefix(triton::arch::x86::ID_PREFIX_REPE);

        /* Check if there is a REP prefix and a counter to zero */
        if (inst.getPrefix() != triton::arch::x86::ID_PREFIX_INVALID && this->symbolicEngine->getOperandAst(cx)->evaluate().is_zero()) {
          this->controlFlow_s(inst);
          return;
        }

        /* Create symbolic operands */
        auto op1 = this->symbolicEngine->getOperandAst(inst, dst);
        auto op2 = this->symbolicEngine->getOperandAst(inst, src);
        auto op3 = this->symbolicEngine->getOperandAst(inst, index);
        auto op4 = this->symbolicEngine->getOperandAst(inst, df);

        /* Create the semantics */
        auto node1 = this->astCtxt->bvsub(op1, op2);
        auto node2 = this->astCtxt->ite(
                       this->astCtxt->equal(op4, this->astCtxt->bvfalse()),
                       this->astCtxt->bvadd(op3, this->astCtxt->bv(triton::size::qword, index.getBitSize())),
                       this->astCtxt->bvsub(op3, this->astCtxt->bv(triton::size::qword, index.getBitSize()))
                     );

        /* Create symbolic expression */
        auto expr1 = this->symbolicEngine->createSymbolicVolatileExpression(inst, node1, "SCASQ operation");
        auto expr2 = this->symbolicEngine->createSymbolicExpression(inst, node2, index, "Index operation");

        /* Spread taint */
        expr1->isTainted = this->taintEngine->isTainted(dst) | this->taintEngine->isTainted(src);
        expr2->isTainted = this->taintEngine->taintUnion(index, index);

        /* Update symbolic flags */
        this->af_s(inst, expr1, dst, op1, op2, true);
        this->cfSub_s(inst, expr1, dst, op1, op2, true);
        this->ofSub_s(inst, expr1, dst, op1, op2, true);
        this->pf_s(inst, expr1, dst, true);
        this->sf_s(inst, expr1, dst, true);
        this->zf_s(inst, expr1, dst, true);

        /* Update the symbolic control flow */
        this->controlFlow_s(inst);
      }


      void x86Semantics::scasw_s(triton::arch::Instruction& inst) {
        auto& dst    = inst.operands[0];
        auto& src    = inst.operands[1];
        auto  index  = triton::arch::OperandWrapper(this->architecture->getParentRegister(ID_REG_X86_DI));
        auto  cx     = triton::arch::OperandWrapper(this->architecture->getParentRegister(ID_REG_X86_CX));
        auto  df     = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_DF));

        /* If the REP prefix is defined, convert REP into REPE */
        if (inst.getPrefix() == triton::arch::x86::ID_PREFIX_REP)
          inst.setPrefix(triton::arch::x86::ID_PREFIX_REPE);

        /* Check if there is a REP prefix and a counter to zero */
        if (inst.getPrefix() != triton::arch::x86::ID_PREFIX_INVALID && this->symbolicEngine->getOperandAst(cx)->evaluate().is_zero()) {
          this->controlFlow_s(inst);
          return;
        }

        /* Create symbolic operands */
        auto op1 = this->symbolicEngine->getOperandAst(inst, dst);
        auto op2 = this->symbolicEngine->getOperandAst(inst, src);
        auto op3 = this->symbolicEngine->getOperandAst(inst, index);
        auto op4 = this->symbolicEngine->getOperandAst(inst, df);

        /* Create the semantics */
        auto node1 = this->astCtxt->bvsub(op1, op2);
        auto node2 = this->astCtxt->ite(
                       this->astCtxt->equal(op4, this->astCtxt->bvfalse()),
                       this->astCtxt->bvadd(op3, this->astCtxt->bv(triton::size::word, index.getBitSize())),
                       this->astCtxt->bvsub(op3, this->astCtxt->bv(triton::size::word, index.getBitSize()))
                     );

        /* Create symbolic expression */
        auto expr1 = this->symbolicEngine->createSymbolicVolatileExpression(inst, node1, "SCASW operation");
        auto expr2 = this->symbolicEngine->createSymbolicExpression(inst, node2, index, "Index operation");

        /* Spread taint */
        expr1->isTainted = this->taintEngine->isTainted(dst) | this->taintEngine->isTainted(src);
        expr2->isTainted = this->taintEngine->taintUnion(index, index);

        /* Update symbolic flags */
        this->af_s(inst, expr1, dst, op1, op2, true);
        this->cfSub_s(inst, expr1, dst, op1, op2, true);
        this->ofSub_s(inst, expr1, dst, op1, op2, true);
        this->pf_s(inst, expr1, dst, true);
        this->sf_s(inst, expr1, dst, true);
        this->zf_s(inst, expr1, dst, true);

        /* Update the symbolic control flow */
        this->controlFlow_s(inst);
      }


      void x86Semantics::seta_s(triton::arch::Instruction& inst) {
        auto& dst = inst.operands[0];
        auto  cf  = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_CF));
        auto  zf  = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_ZF));

        /* Create symbolic operands */
        auto op2 = this->symbolicEngine->getOperandAst(inst, cf);
        auto op3 = this->symbolicEngine->getOperandAst(inst, zf);

        /* Create the semantics */
        auto node = this->astCtxt->ite(
                      this->astCtxt->equal(
                        this->astCtxt->bvand(
                          this->astCtxt->bvnot(op2),
                          this->astCtxt->bvnot(op3)
                        ),
                        this->astCtxt->bvtrue()
                      ),
                      this->astCtxt->bv(1, dst.getBitSize()),
                      this->astCtxt->bv(0, dst.getBitSize())
                    );

        /* Create symbolic expression */
        auto expr = this->symbolicEngine->createSymbolicExpression(inst, node, dst, "SETA operation");

        /* Set condition flag */
        if (op2->evaluate().is_zero() && op3->evaluate().is_zero()) {
          inst.setConditionTaken(true);
        }

        /* Spread taint */
        expr->isTainted = this->taintEngine->taintAssignment(dst, cf);
        expr->isTainted = this->taintEngine->taintUnion(dst, zf);

        /* Update the symbolic control flow */
        this->controlFlow_s(inst);
      }


      void x86Semantics::setae_s(triton::arch::Instruction& inst) {
        auto& dst = inst.operands[0];
        auto  cf  = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_CF));

        /* Create symbolic operands */
        auto op2 = this->symbolicEngine->getOperandAst(inst, cf);

        /* Create the semantics */
        auto node = this->astCtxt->ite(
                      this->astCtxt->equal(op2, this->astCtxt->bvfalse()),
                      this->astCtxt->bv(1, dst.getBitSize()),
                      this->astCtxt->bv(0, dst.getBitSize())
                    );

        /* Create symbolic expression */
        auto expr = this->symbolicEngine->createSymbolicExpression(inst, node, dst, "SETAE operation");

        /* Set condition flag */
        if (op2->evaluate().is_zero()) {
          inst.setConditionTaken(true);
        }

        /* Spread taint */
        expr->isTainted = this->taintEngine->taintAssignment(dst, cf);

        /* Update the symbolic control flow */
        this->controlFlow_s(inst);
      }


      void x86Semantics::setb_s(triton::arch::Instruction& inst) {
        auto& dst = inst.operands[0];
        auto  cf  = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_CF));

        /* Create symbolic operands */
        auto op2 = this->symbolicEngine->getOperandAst(inst, cf);

        /* Create the semantics */
        auto node = this->astCtxt->ite(
                      this->astCtxt->equal(op2, this->astCtxt->bvtrue()),
                      this->astCtxt->bv(1, dst.getBitSize()),
                      this->astCtxt->bv(0, dst.getBitSize())
                    );

        /* Create symbolic expression */
        auto expr = this->symbolicEngine->createSymbolicExpression(inst, node, dst, "SETB operation");

        /* Set condition flag */
        if (!op2->evaluate().is_zero()) {
          inst.setConditionTaken(true);
        }

        /* Spread taint */
        expr->isTainted = this->taintEngine->taintAssignment(dst, cf);

        /* Update the symbolic control flow */
        this->controlFlow_s(inst);
      }


      void x86Semantics::setbe_s(triton::arch::Instruction& inst) {
        auto& dst = inst.operands[0];
        auto  cf  = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_CF));
        auto  zf  = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_ZF));

        /* Create symbolic operands */
        auto op2 = this->symbolicEngine->getOperandAst(inst, cf);
        auto op3 = this->symbolicEngine->getOperandAst(inst, zf);

        /* Create the semantics */
        auto node = this->astCtxt->ite(
                      this->astCtxt->equal(this->astCtxt->bvor(op2, op3), this->astCtxt->bvtrue()),
                      this->astCtxt->bv(1, dst.getBitSize()),
                      this->astCtxt->bv(0, dst.getBitSize())
                    );

        /* Create symbolic expression */
        auto expr = this->symbolicEngine->createSymbolicExpression(inst, node, dst, "SETBE operation");

        /* Set condition flag */
        if (!op2->evaluate().is_zero() || !op3->evaluate().is_zero()) {
          inst.setConditionTaken(true);
        }

        /* Spread taint */
        expr->isTainted = this->taintEngine->taintAssignment(dst, cf);
        expr->isTainted = this->taintEngine->taintUnion(dst, zf);

        /* Update the symbolic control flow */
        this->controlFlow_s(inst);
      }


      void x86Semantics::sete_s(triton::arch::Instruction& inst) {
        auto& dst = inst.operands[0];
        auto  zf  = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_ZF));

        /* Create symbolic operands */
        auto op2 = this->symbolicEngine->getOperandAst(inst, zf);

        /* Create the semantics */
        auto node = this->astCtxt->ite(
                      this->astCtxt->equal(op2, this->astCtxt->bvtrue()),
                      this->astCtxt->bv(1, dst.getBitSize()),
                      this->astCtxt->bv(0, dst.getBitSize())
                    );

        /* Create symbolic expression */
        auto expr = this->symbolicEngine->createSymbolicExpression(inst, node, dst, "SETE operation");

        /* Set condition flag */
        if (!op2->evaluate().is_zero()) {
          inst.setConditionTaken(true);
        }

        /* Spread taint */
        expr->isTainted = this->taintEngine->taintAssignment(dst, zf);

        /* Update the symbolic control flow */
        this->controlFlow_s(inst);
      }


      void x86Semantics::setg_s(triton::arch::Instruction& inst) {
        auto& dst = inst.operands[0];
        auto  sf  = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_SF));
        auto  of  = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_OF));
        auto  zf  = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_ZF));

        /* Create symbolic operands */
        auto op2 = this->symbolicEngine->getOperandAst(inst, sf);
        auto op3 = this->symbolicEngine->getOperandAst(inst, of);
        auto op4 = this->symbolicEngine->getOperandAst(inst, zf);

        /* Create the semantics */
        auto node = this->astCtxt->ite(
                      this->astCtxt->equal(this->astCtxt->bvor(this->astCtxt->bvxor(op2, op3), op4), this->astCtxt->bvfalse()),
                      this->astCtxt->bv(1, dst.getBitSize()),
                      this->astCtxt->bv(0, dst.getBitSize())
                    );

        /* Create symbolic expression */
        auto expr = this->symbolicEngine->createSymbolicExpression(inst, node, dst, "SETG operation");

        /* Set condition flag */
        if ((op2->evaluate().is_zero() == op3->evaluate().is_zero()) && op4->evaluate().is_zero()) {
          inst.setConditionTaken(true);
        }

        /* Spread taint */
        expr->isTainted = this->taintEngine->taintAssignment(dst, sf);
        expr->isTainted = this->taintEngine->taintUnion(dst, of);
        expr->isTainted = this->taintEngine->taintUnion(dst, zf);

        /* Update the symbolic control flow */
        this->controlFlow_s(inst);
      }


      void x86Semantics::setge_s(triton::arch::Instruction& inst) {
        auto& dst = inst.operands[0];
        auto  sf  = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_SF));
        auto  of  = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_OF));

        /* Create symbolic operands */
        auto op2 = this->symbolicEngine->getOperandAst(inst, sf);
        auto op3 = this->symbolicEngine->getOperandAst(inst, of);

        /* Create the semantics */
        auto node = this->astCtxt->ite(
                      this->astCtxt->equal(op2, op3),
                      this->astCtxt->bv(1, dst.getBitSize()),
                      this->astCtxt->bv(0, dst.getBitSize())
                    );

        /* Create symbolic expression */
        auto expr = this->symbolicEngine->createSymbolicExpression(inst, node, dst, "SETGE operation");

        /* Set condition flag */
        if (op2->evaluate().is_zero() == op3->evaluate().is_zero()) {
          inst.setConditionTaken(true);
        }

        /* Spread taint */
        expr->isTainted = this->taintEngine->taintAssignment(dst, sf);
        expr->isTainted = this->taintEngine->taintUnion(dst, of);

        /* Update the symbolic control flow */
        this->controlFlow_s(inst);
      }


      void x86Semantics::setl_s(triton::arch::Instruction& inst) {
        auto& dst = inst.operands[0];
        auto  sf  = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_SF));
        auto  of  = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_OF));

        /* Create symbolic operands */
        auto op2 = this->symbolicEngine->getOperandAst(inst, sf);
        auto op3 = this->symbolicEngine->getOperandAst(inst, of);

        /* Create the semantics */
        auto node = this->astCtxt->ite(
                      this->astCtxt->equal(this->astCtxt->bvxor(op2, op3), this->astCtxt->bvtrue()),
                      this->astCtxt->bv(1, dst.getBitSize()),
                      this->astCtxt->bv(0, dst.getBitSize())
                    );

        /* Create symbolic expression */
        auto expr = this->symbolicEngine->createSymbolicExpression(inst, node, dst, "SETL operation");

        /* Set condition flag */
        if (op2->evaluate().is_zero() != op3->evaluate().is_zero()) {
          inst.setConditionTaken(true);
        }

        /* Spread taint */
        expr->isTainted = this->taintEngine->taintAssignment(dst, sf);
        expr->isTainted = this->taintEngine->taintUnion(dst, of);

        /* Update the symbolic control flow */
        this->controlFlow_s(inst);
      }


      void x86Semantics::setle_s(triton::arch::Instruction& inst) {
        auto& dst = inst.operands[0];
        auto  sf  = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_SF));
        auto  of  = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_OF));
        auto  zf  = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_ZF));

        /* Create symbolic operands */
        auto op2 = this->symbolicEngine->getOperandAst(inst, sf);
        auto op3 = this->symbolicEngine->getOperandAst(inst, of);
        auto op4 = this->symbolicEngine->getOperandAst(inst, zf);

        /* Create the semantics */
        auto node = this->astCtxt->ite(
                      this->astCtxt->equal(this->astCtxt->bvor(this->astCtxt->bvxor(op2, op3), op4), this->astCtxt->bvtrue()),
                      this->astCtxt->bv(1, dst.getBitSize()),
                      this->astCtxt->bv(0, dst.getBitSize())
                    );

        /* Create symbolic expression */
        auto expr = this->symbolicEngine->createSymbolicExpression(inst, node, dst, "SETLE operation");

        /* Set condition flag */
        if ((op2->evaluate().is_zero() != op3->evaluate().is_zero()) || !op4->evaluate().is_zero()) {
          inst.setConditionTaken(true);
        }

        /* Spread taint */
        expr->isTainted = this->taintEngine->taintAssignment(dst, sf);
        expr->isTainted = this->taintEngine->taintUnion(dst, of);
        expr->isTainted = this->taintEngine->taintUnion(dst, zf);

        /* Update the symbolic control flow */
        this->controlFlow_s(inst);
      }


      void x86Semantics::setne_s(triton::arch::Instruction& inst) {
        auto& dst = inst.operands[0];
        auto  zf  = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_ZF));

        /* Create symbolic operands */
        auto op2 = this->symbolicEngine->getOperandAst(inst, zf);

        /* Create the semantics */
        auto node = this->astCtxt->ite(
                      this->astCtxt->equal(op2, this->astCtxt->bvfalse()),
                      this->astCtxt->bv(1, dst.getBitSize()),
                      this->astCtxt->bv(0, dst.getBitSize())
                    );

        /* Create symbolic expression */
        auto expr = this->symbolicEngine->createSymbolicExpression(inst, node, dst, "SETNE operation");

        /* Set condition flag */
        if (op2->evaluate().is_zero()) {
          inst.setConditionTaken(true);
        }

        /* Spread taint */
        expr->isTainted = this->taintEngine->taintAssignment(dst, zf);

        /* Update the symbolic control flow */
        this->controlFlow_s(inst);
      }


      void x86Semantics::setno_s(triton::arch::Instruction& inst) {
        auto& dst = inst.operands[0];
        auto  of  = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_OF));

        /* Create symbolic operands */
        auto op2 = this->symbolicEngine->getOperandAst(inst, of);

        /* Create the semantics */
        auto node = this->astCtxt->ite(
                      this->astCtxt->equal(op2, this->astCtxt->bvfalse()),
                      this->astCtxt->bv(1, dst.getBitSize()),
                      this->astCtxt->bv(0, dst.getBitSize())
                    );

        /* Create symbolic expression */
        auto expr = this->symbolicEngine->createSymbolicExpression(inst, node, dst, "SETNO operation");

        /* Set condition flag */
        if (op2->evaluate().is_zero()) {
          inst.setConditionTaken(true);
        }

        /* Spread taint */
        expr->isTainted = this->taintEngine->taintAssignment(dst, of);

        /* Update the symbolic control flow */
        this->controlFlow_s(inst);
      }


      void x86Semantics::setnp_s(triton::arch::Instruction& inst) {
        auto& dst = inst.operands[0];
        auto  pf  = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_PF));

        /* Create symbolic operands */
        auto op2 = this->symbolicEngine->getOperandAst(inst, pf);

        /* Create the semantics */
        auto node = this->astCtxt->ite(
                      this->astCtxt->equal(op2, this->astCtxt->bvfalse()),
                      this->astCtxt->bv(1, dst.getBitSize()),
                      this->astCtxt->bv(0, dst.getBitSize())
                    );

        /* Create symbolic expression */
        auto expr = this->symbolicEngine->createSymbolicExpression(inst, node, dst, "SETNP operation");

        /* Set condition flag */
        if (op2->evaluate().is_zero()) {
          inst.setConditionTaken(true);
        }

        /* Spread taint */
        expr->isTainted = this->taintEngine->taintAssignment(dst, pf);

        /* Update the symbolic control flow */
        this->controlFlow_s(inst);
      }


      void x86Semantics::setns_s(triton::arch::Instruction& inst) {
        auto& dst = inst.operands[0];
        auto  sf  = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_SF));

        /* Create symbolic operands */
        auto op2 = this->symbolicEngine->getOperandAst(inst, sf);

        /* Create the semantics */
        auto node = this->astCtxt->ite(
                      this->astCtxt->equal(op2, this->astCtxt->bvfalse()),
                      this->astCtxt->bv(1, dst.getBitSize()),
                      this->astCtxt->bv(0, dst.getBitSize())
                    );

        /* Create symbolic expression */
        auto expr = this->symbolicEngine->createSymbolicExpression(inst, node, dst, "SETNS operation");

        /* Set condition flag */
        if (op2->evaluate().is_zero()) {
          inst.setConditionTaken(true);
        }

        /* Spread taint */
        expr->isTainted = this->taintEngine->taintAssignment(dst, sf);

        /* Update the symbolic control flow */
        this->controlFlow_s(inst);
      }


      void x86Semantics::seto_s(triton::arch::Instruction& inst) {
        auto& dst = inst.operands[0];
        auto  of  = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_OF));

        /* Create symbolic operands */
        auto op2 = this->symbolicEngine->getOperandAst(inst, of);

        /* Create the semantics */
        auto node = this->astCtxt->ite(
                      this->astCtxt->equal(op2, this->astCtxt->bvtrue()),
                      this->astCtxt->bv(1, dst.getBitSize()),
                      this->astCtxt->bv(0, dst.getBitSize())
                    );

        /* Create symbolic expression */
        auto expr = this->symbolicEngine->createSymbolicExpression(inst, node, dst, "SETO operation");

        /* Set condition flag */
        if (!op2->evaluate().is_zero()) {
          inst.setConditionTaken(true);
        }

        /* Spread taint */
        expr->isTainted = this->taintEngine->taintAssignment(dst, of);

        /* Update the symbolic control flow */
        this->controlFlow_s(inst);
      }


      void x86Semantics::setp_s(triton::arch::Instruction& inst) {
        auto& dst = inst.operands[0];
        auto  pf  = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_PF));

        /* Create symbolic operands */
        auto op2 = this->symbolicEngine->getOperandAst(inst, pf);

        /* Create the semantics */
        auto node = this->astCtxt->ite(
                      this->astCtxt->equal(op2, this->astCtxt->bvtrue()),
                      this->astCtxt->bv(1, dst.getBitSize()),
                      this->astCtxt->bv(0, dst.getBitSize())
                    );

        /* Create symbolic expression */
        auto expr = this->symbolicEngine->createSymbolicExpression(inst, node, dst, "SETP operation");

        /* Set condition flag */
        if (!op2->evaluate().is_zero()) {
          inst.setConditionTaken(true);
        }

        /* Spread taint */
        expr->isTainted = this->taintEngine->taintAssignment(dst, pf);

        /* Update the symbolic control flow */
        this->controlFlow_s(inst);
      }


      void x86Semantics::sets_s(triton::arch::Instruction& inst) {
        auto& dst = inst.operands[0];
        auto  sf  = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_SF));

        /* Create symbolic operands */
        auto op2 = this->symbolicEngine->getOperandAst(inst, sf);

        /* Create the semantics */
        auto node = this->astCtxt->ite(
                      this->astCtxt->equal(op2, this->astCtxt->bvtrue()),
                      this->astCtxt->bv(1, dst.getBitSize()),
                      this->astCtxt->bv(0, dst.getBitSize())
                    );

        /* Create symbolic expression */
        auto expr = this->symbolicEngine->createSymbolicExpression(inst, node, dst, "SETS operation");

        /* Set condition flag */
        if (!op2->evaluate().is_zero()) {
          inst.setConditionTaken(true);
        }

        /* Spread taint */
        expr->isTainted = this->taintEngine->taintAssignment(dst, sf);

        /* Update the symbolic control flow */
        this->controlFlow_s(inst);
      }


      void x86Semantics::sfence_s(triton::arch::Instruction& inst) {
        /* Update the symbolic control flow */
        this->controlFlow_s(inst);
      }


      void x86Semantics::shl_s(triton::arch::Instruction& inst) {
        auto& dst   = inst.operands[0];
        auto& src   = inst.operands[1];

        /* Create symbolic operands */
        auto op1    = this->symbolicEngine->getOperandAst(inst, dst);
        auto op2    = this->astCtxt->zx(dst.getBitSize() - src.getBitSize(), this->symbolicEngine->getOperandAst(inst, src));
        auto op2bis = op2;

        if (dst.getBitSize() == triton::bitsize::qword)
          op2 = this->astCtxt->bvand(op2, this->astCtxt->bv(triton::bitsize::qword-1, dst.getBitSize()));
        else
          op2 = this->astCtxt->bvand(op2, this->astCtxt->bv(triton::bitsize::dword-1, dst.getBitSize()));

        /* Create the semantics */
        auto node = this->astCtxt->bvshl(op1, op2);

        /* Create symbolic expression */
        auto expr = this->symbolicEngine->createSymbolicExpression(inst, node, dst, "SHL operation");

        /* Spread taint */
        expr->isTainted = this->taintEngine->taintUnion(dst, src);

        /* Update symbolic flags */
        this->cfShl_s(inst, expr, dst, op1, op2);
        this->ofShl_s(inst, expr, dst, op1, op2);
        this->pfShl_s(inst, expr, dst, op2);
        this->sfShl_s(inst, expr, dst, op2);
        this->zfShl_s(inst, expr, dst, op2);

        /* Tag undefined flags */
        if (op2->evaluate() != 0) {
          this->undefined_s(inst, this->architecture->getRegister(ID_REG_X86_AF));
        }

        if (op2bis->evaluate() > dst.getBitSize()) {
          this->undefined_s(inst, this->architecture->getRegister(ID_REG_X86_CF));
        }

        if (op2->evaluate() > 1) {
          this->undefined_s(inst, this->architecture->getRegister(ID_REG_X86_OF));
        }

        /* Update the symbolic control flow */
        this->controlFlow_s(inst);
      }


      void x86Semantics::shld_s(triton::arch::Instruction& inst) {
        auto& dst  = inst.operands[0];
        auto& src1 = inst.operands[1];
        auto& src2 = inst.operands[2];

        /* Create symbolic operands */
        auto op1    = this->symbolicEngine->getOperandAst(inst, dst);
        auto op2    = this->symbolicEngine->getOperandAst(inst, src1);
        auto op3    = this->symbolicEngine->getOperandAst(inst, src2);
        auto op3bis = op3;

        switch (dst.getBitSize()) {
          /* Mask 0x3f MOD size */
          case triton::bitsize::qword:
            op3 = this->astCtxt->bvsmod(
                    this->astCtxt->bvand(
                      op3,
                      this->astCtxt->bv(triton::bitsize::qword-1, src2.getBitSize())),
                    this->astCtxt->bv(dst.getBitSize(), src2.getBitSize())
                  );
            break;

          /* Mask 0x1f MOD size */
          case triton::bitsize::dword:
          case triton::bitsize::word:
            op3 = this->astCtxt->bvsmod(
                    this->astCtxt->bvand(
                      op3,
                      this->astCtxt->bv(triton::bitsize::dword-1, src2.getBitSize())),
                    this->astCtxt->bv(triton::bitsize::dword, src2.getBitSize())
                  );
            break;

          default:
            throw triton::exceptions::Semantics("x86Semantics::shld_s(): Invalid destination size");
        }

        /* Create the semantics */
        auto node = this->astCtxt->extract(
                      dst.getBitSize()-1, 0,
                      this->astCtxt->bvrol(
                        this->astCtxt->concat(op2, op1),
                        this->astCtxt->zx(((op1->getBitvectorSize() + op2->getBitvectorSize()) - op3->getBitvectorSize()), op3)
                      )
                    );

        /* Create symbolic expression */
        auto expr = this->symbolicEngine->createSymbolicExpression(inst, node, dst, "SHLD operation");

        /* Spread taint */
        expr->isTainted = this->taintEngine->taintAssignment(dst, src1);
        expr->isTainted |= this->taintEngine->taintUnion(dst, src2);

        /* Update symbolic flags */
        this->cfShld_s(inst, expr, dst, op1, op2, op3);
        this->ofShld_s(inst, expr, dst, op1, op2, op3);
        this->pfShl_s(inst, expr, dst, op3); /* Same that shl */
        this->sfShld_s(inst, expr, dst, op1, op2, op3);
        this->zfShl_s(inst, expr, dst, op3); /* Same that shl */

        /* Tag undefined flags */
        if (op3->evaluate() != 0) {
          this->undefined_s(inst, this->architecture->getRegister(ID_REG_X86_AF));
        }

        if (op3->evaluate() > 1) {
          this->undefined_s(inst, this->architecture->getRegister(ID_REG_X86_OF));
        }

        if (op3bis->evaluate() > dst.getBitSize()) {
          this->undefined_s(inst, this->architecture->getRegister(ID_REG_X86_AF));
          this->undefined_s(inst, this->architecture->getRegister(ID_REG_X86_CF));
          this->undefined_s(inst, this->architecture->getRegister(ID_REG_X86_OF));
          this->undefined_s(inst, this->architecture->getRegister(ID_REG_X86_PF));
          this->undefined_s(inst, this->architecture->getRegister(ID_REG_X86_SF));
          this->undefined_s(inst, this->architecture->getRegister(ID_REG_X86_ZF));
          if (dst.getType() == triton::arch::OP_REG)
            this->undefined_s(inst, dst.getRegister());
        }

        /* Update the symbolic control flow */
        this->controlFlow_s(inst);
      }


      void x86Semantics::shlx_s(triton::arch::Instruction& inst) {
        auto& dst  = inst.operands[0];
        auto& src1 = inst.operands[1];
        auto& src2 = inst.operands[2];

        /* Create symbolic operands */
        auto op1 = this->symbolicEngine->getOperandAst(inst, src1);
        auto op2 = this->symbolicEngine->getOperandAst(inst, src2);

        switch (dst.getBitSize()) {
          /* Mask 0x3f MOD size */
          case triton::bitsize::qword:
            op2 = this->astCtxt->bvand(op2, this->astCtxt->bv(triton::bitsize::qword-1, src2.getBitSize()));
            break;

          /* Mask 0x1f MOD size */
          case triton::bitsize::dword:
            op2 = this->astCtxt->bvand(op2, this->astCtxt->bv(triton::bitsize::dword-1, src2.getBitSize()));
            break;

          default:
            throw triton::exceptions::Semantics("x86Semantics::shlx_s(): Invalid destination size");
        }

        /* Create the semantics */
        auto node = this->astCtxt->bvshl(op1, op2);

        /* Create symbolic expression */
        auto expr = this->symbolicEngine->createSymbolicExpression(inst, node, dst, "SHLX operation");

        /* Spread taint */
        expr->isTainted = this->taintEngine->taintAssignment(dst, src1);
        expr->isTainted |= this->taintEngine->taintUnion(dst, src2);

        /* Update the symbolic control flow */
        this->controlFlow_s(inst);
      }


      void x86Semantics::shr_s(triton::arch::Instruction& inst) {
        auto& dst   = inst.operands[0];
        auto& src   = inst.operands[1];

        /* Create symbolic operands */
        auto op1    = this->symbolicEngine->getOperandAst(inst, dst);
        auto op2    = this->astCtxt->zx(dst.getBitSize() - src.getBitSize(), this->symbolicEngine->getOperandAst(inst, src));
        auto op2bis = op2;

        if (dst.getBitSize() == triton::bitsize::qword)
          op2 = this->astCtxt->bvand(op2, this->astCtxt->bv(triton::bitsize::qword-1, dst.getBitSize()));
        else
          op2 = this->astCtxt->bvand(op2, this->astCtxt->bv(triton::bitsize::dword-1, dst.getBitSize()));

        /* Create the semantics */
        auto node = this->astCtxt->bvlshr(op1, op2);

        /* Create symbolic expression */
        auto expr = this->symbolicEngine->createSymbolicExpression(inst, node, dst, "SHR operation");

        /* Spread taint */
        expr->isTainted = this->taintEngine->taintUnion(dst, src);

        /* Update symbolic flags */
        this->cfShr_s(inst, expr, dst, op1, op2);
        this->ofShr_s(inst, expr, dst, op1, op2);
        this->pfShl_s(inst, expr, dst, op2); /* Same that shl */
        this->sfShl_s(inst, expr, dst, op2); /* Same that shl */
        this->zfShl_s(inst, expr, dst, op2); /* Same that shl */

        /* Tag undefined flags */
        if (op2->evaluate() != 0) {
          this->undefined_s(inst, this->architecture->getRegister(ID_REG_X86_AF));
        }

        if (op2bis->evaluate() > dst.getBitSize()) {
          this->undefined_s(inst, this->architecture->getRegister(ID_REG_X86_CF));
        }

        if (op2->evaluate() > 1) {
          this->undefined_s(inst, this->architecture->getRegister(ID_REG_X86_OF));
        }

        /* Update the symbolic control flow */
        this->controlFlow_s(inst);
      }


      void x86Semantics::shrd_s(triton::arch::Instruction& inst) {
        auto& dst  = inst.operands[0];
        auto& src1 = inst.operands[1];
        auto& src2 = inst.operands[2];

        /* Create symbolic operands */
        auto op1    = this->symbolicEngine->getOperandAst(inst, dst);
        auto op2    = this->symbolicEngine->getOperandAst(inst, src1);
        auto op3    = this->symbolicEngine->getOperandAst(inst, src2);
        auto op3bis = op3;

        switch (dst.getBitSize()) {
          /* Mask 0x3f MOD size */
          case triton::bitsize::qword:
            op3 = this->astCtxt->bvsmod(
                    this->astCtxt->bvand(
                      op3,
                      this->astCtxt->bv(triton::bitsize::qword-1, src2.getBitSize())),
                    this->astCtxt->bv(dst.getBitSize(), src2.getBitSize())
                  );
            break;

          /* Mask 0x1f MOD size */
          case triton::bitsize::dword:
          case triton::bitsize::word:
            op3 = this->astCtxt->bvsmod(
                    this->astCtxt->bvand(
                      op3,
                      this->astCtxt->bv(triton::bitsize::dword-1, src2.getBitSize())),
                    this->astCtxt->bv(triton::bitsize::dword, src2.getBitSize())
                  );
            break;

          default:
            throw triton::exceptions::Semantics("x86Semantics::shrd_s(): Invalid destination size");
        }

        /* Create the semantics */
        auto node = this->astCtxt->extract(
                      dst.getBitSize()-1, 0,
                      this->astCtxt->bvror(
                        this->astCtxt->concat(op2, op1),
                        this->astCtxt->zx(((op1->getBitvectorSize() + op2->getBitvectorSize()) - op3->getBitvectorSize()), op3)
                      )
                    );

        /* Create symbolic expression */
        auto expr = this->symbolicEngine->createSymbolicExpression(inst, node, dst, "SHRD operation");

        /* Spread taint */
        expr->isTainted = this->taintEngine->taintAssignment(dst, src1);
        expr->isTainted |= this->taintEngine->taintUnion(dst, src2);

        /* Update symbolic flags */
        this->cfShrd_s(inst, expr, dst, op1, op2, op3);
        this->ofShrd_s(inst, expr, dst, op1, op2, op3);
        this->pfShl_s(inst, expr, dst, op3); /* Same that shl */
        this->sfShrd_s(inst, expr, dst, op1, op2, op3);
        this->zfShl_s(inst, expr, dst, op3); /* Same that shl */

        /* Tag undefined flags */
        if (op3->evaluate() != 0) {
          this->undefined_s(inst, this->architecture->getRegister(ID_REG_X86_AF));
        }

        if (op3->evaluate() > 1) {
          this->undefined_s(inst, this->architecture->getRegister(ID_REG_X86_OF));
        }

        if (op3bis->evaluate() > dst.getBitSize()) {
          this->undefined_s(inst, this->architecture->getRegister(ID_REG_X86_AF));
          this->undefined_s(inst, this->architecture->getRegister(ID_REG_X86_CF));
          this->undefined_s(inst, this->architecture->getRegister(ID_REG_X86_OF));
          this->undefined_s(inst, this->architecture->getRegister(ID_REG_X86_PF));
          this->undefined_s(inst, this->architecture->getRegister(ID_REG_X86_SF));
          this->undefined_s(inst, this->architecture->getRegister(ID_REG_X86_ZF));
          if (dst.getType() == triton::arch::OP_REG)
            this->undefined_s(inst, dst.getRegister());
        }

        /* Update the symbolic control flow */
        this->controlFlow_s(inst);
      }


      void x86Semantics::shrx_s(triton::arch::Instruction& inst) {
        auto& dst  = inst.operands[0];
        auto& src1 = inst.operands[1];
        auto& src2 = inst.operands[2];

        /* Create symbolic operands */
        auto op1 = this->symbolicEngine->getOperandAst(inst, src1);
        auto op2 = this->symbolicEngine->getOperandAst(inst, src2);

        switch (dst.getBitSize()) {
          /* Mask 0x3f MOD size */
          case triton::bitsize::qword:
            op2 = this->astCtxt->bvand(op2, this->astCtxt->bv(triton::bitsize::qword-1, src2.getBitSize()));
            break;

          /* Mask 0x1f MOD size */
          case triton::bitsize::dword:
            op2 = this->astCtxt->bvand(op2, this->astCtxt->bv(triton::bitsize::dword-1, src2.getBitSize()));
            break;

          default:
            throw triton::exceptions::Semantics("x86Semantics::shrx_s(): Invalid destination size");
        }

        /* Create the semantics */
        auto node = this->astCtxt->bvlshr(op1, op2);

        /* Create symbolic expression */
        auto expr = this->symbolicEngine->createSymbolicExpression(inst, node, dst, "SHRX operation");

        /* Spread taint */
        expr->isTainted = this->taintEngine->taintAssignment(dst, src1);
        expr->isTainted |= this->taintEngine->taintUnion(dst, src2);

        /* Update the symbolic control flow */
        this->controlFlow_s(inst);
      }


      void x86Semantics::stc_s(triton::arch::Instruction& inst) {
        this->setFlag_s(inst, this->architecture->getRegister(ID_REG_X86_CF), "Sets carry flag");
        /* Update the symbolic control flow */
        this->controlFlow_s(inst);
      }


      void x86Semantics::std_s(triton::arch::Instruction& inst) {
        this->setFlag_s(inst, this->architecture->getRegister(ID_REG_X86_DF), "Sets direction flag");
        /* Update the symbolic control flow */
        this->controlFlow_s(inst);
      }


      void x86Semantics::sti_s(triton::arch::Instruction& inst) {
        this->setFlag_s(inst, this->architecture->getRegister(ID_REG_X86_IF), "Sets interrupt flag");
        /* Update the symbolic control flow */
        this->controlFlow_s(inst);
      }


      void x86Semantics::stmxcsr_s(triton::arch::Instruction& inst) {
        auto& dst = inst.operands[0];
        auto  src = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_MXCSR));

        /* Create symbolic operands */
        auto op2 = this->symbolicEngine->getOperandAst(inst, src);

        /* Create the semantics */
        auto node = this->astCtxt->extract(triton::bitsize::dword-1, 0, op2);

        /* Create symbolic expression */
        auto expr = this->symbolicEngine->createSymbolicExpression(inst, node, dst, "STMXCSR operation");

        /* Spread taint */
        expr->isTainted = this->taintEngine->taintAssignment(dst, src);

        /* Update the symbolic control flow */
        this->controlFlow_s(inst);
      }


      void x86Semantics::stosb_s(triton::arch::Instruction& inst) {
        auto& dst    = inst.operands[0];
        auto& src    = inst.operands[1];
        auto  index  = triton::arch::OperandWrapper(this->architecture->getParentRegister(ID_REG_X86_DI));
        auto  cx     = triton::arch::OperandWrapper(this->architecture->getParentRegister(ID_REG_X86_CX));
        auto  df     = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_DF));

        /* Check if there is a REP prefix and a counter to zero */
        if (inst.getPrefix() != triton::arch::x86::ID_PREFIX_INVALID && this->symbolicEngine->getOperandAst(cx)->evaluate().is_zero()) {
          this->controlFlow_s(inst);
          return;
        }

        /* Create symbolic operands */
        auto op1 = this->symbolicEngine->getOperandAst(inst, src);
        auto op2 = this->symbolicEngine->getOperandAst(inst, index);
        auto op3 = this->symbolicEngine->getOperandAst(inst, df);

        /* Create the semantics */
        auto node1 = op1;
        auto node2 = this->astCtxt->ite(
                       this->astCtxt->equal(op3, this->astCtxt->bvfalse()),
                       this->astCtxt->bvadd(op2, this->astCtxt->bv(triton::size::byte, index.getBitSize())),
                       this->astCtxt->bvsub(op2, this->astCtxt->bv(triton::size::byte, index.getBitSize()))
                     );

        /* Create symbolic expression */
        auto expr1 = this->symbolicEngine->createSymbolicExpression(inst, node1, dst, "STOSB operation");
        auto expr2 = this->symbolicEngine->createSymbolicExpression(inst, node2, index, "Index operation");

        /* Spread taint */
        expr1->isTainted = this->taintEngine->taintAssignment(dst, src);
        expr2->isTainted = this->taintEngine->taintUnion(index, index);

        /* Update the symbolic control flow */
        this->controlFlow_s(inst);
      }


      void x86Semantics::stosd_s(triton::arch::Instruction& inst) {
        auto& dst    = inst.operands[0];
        auto& src    = inst.operands[1];
        auto  index  = triton::arch::OperandWrapper(this->architecture->getParentRegister(ID_REG_X86_DI));
        auto  cx     = triton::arch::OperandWrapper(this->architecture->getParentRegister(ID_REG_X86_CX));
        auto  df     = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_DF));

        /* Check if there is a REP prefix and a counter to zero */
        if (inst.getPrefix() != triton::arch::x86::ID_PREFIX_INVALID && this->symbolicEngine->getOperandAst(cx)->evaluate().is_zero()) {
          this->controlFlow_s(inst);
          return;
        }

        /* Create symbolic operands */
        auto op1 = this->symbolicEngine->getOperandAst(inst, src);
        auto op2 = this->symbolicEngine->getOperandAst(inst, index);
        auto op3 = this->symbolicEngine->getOperandAst(inst, df);

        /* Create the semantics */
        auto node1 = op1;
        auto node2 = this->astCtxt->ite(
                       this->astCtxt->equal(op3, this->astCtxt->bvfalse()),
                       this->astCtxt->bvadd(op2, this->astCtxt->bv(triton::size::dword, index.getBitSize())),
                       this->astCtxt->bvsub(op2, this->astCtxt->bv(triton::size::dword, index.getBitSize()))
                     );

        /* Create symbolic expression */
        auto expr1 = this->symbolicEngine->createSymbolicExpression(inst, node1, dst, "STOSD operation");
        auto expr2 = this->symbolicEngine->createSymbolicExpression(inst, node2, index, "Index operation");

        /* Spread taint */
        expr1->isTainted = this->taintEngine->taintAssignment(dst, src);
        expr2->isTainted = this->taintEngine->taintUnion(index, index);

        /* Update the symbolic control flow */
        this->controlFlow_s(inst);
      }


      void x86Semantics::stosq_s(triton::arch::Instruction& inst) {
        auto& dst    = inst.operands[0];
        auto& src    = inst.operands[1];
        auto  index  = triton::arch::OperandWrapper(this->architecture->getParentRegister(ID_REG_X86_DI));
        auto  cx     = triton::arch::OperandWrapper(this->architecture->getParentRegister(ID_REG_X86_CX));
        auto  df     = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_DF));

        /* Check if there is a REP prefix and a counter to zero */
        if (inst.getPrefix() != triton::arch::x86::ID_PREFIX_INVALID && this->symbolicEngine->getOperandAst(cx)->evaluate().is_zero()) {
          this->controlFlow_s(inst);
          return;
        }

        /* Create symbolic operands */
        auto op1 = this->symbolicEngine->getOperandAst(inst, src);
        auto op2 = this->symbolicEngine->getOperandAst(inst, index);
        auto op3 = this->symbolicEngine->getOperandAst(inst, df);

        /* Create the semantics */
        auto node1 = op1;
        auto node2 = this->astCtxt->ite(
                       this->astCtxt->equal(op3, this->astCtxt->bvfalse()),
                       this->astCtxt->bvadd(op2, this->astCtxt->bv(triton::size::qword, index.getBitSize())),
                       this->astCtxt->bvsub(op2, this->astCtxt->bv(triton::size::qword, index.getBitSize()))
                     );

        /* Create symbolic expression */
        auto expr1 = this->symbolicEngine->createSymbolicExpression(inst, node1, dst, "STOSQ operation");
        auto expr2 = this->symbolicEngine->createSymbolicExpression(inst, node2, index, "Index operation");

        /* Spread taint */
        expr1->isTainted = this->taintEngine->taintAssignment(dst, src);
        expr2->isTainted = this->taintEngine->taintUnion(index, index);

        /* Update the symbolic control flow */
        this->controlFlow_s(inst);
      }


      void x86Semantics::stosw_s(triton::arch::Instruction& inst) {
        auto& dst    = inst.operands[0];
        auto& src    = inst.operands[1];
        auto  index  = triton::arch::OperandWrapper(this->architecture->getParentRegister(ID_REG_X86_DI));
        auto  cx     = triton::arch::OperandWrapper(this->architecture->getParentRegister(ID_REG_X86_CX));
        auto  df     = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_DF));

        /* Check if there is a REP prefix and a counter to zero */
        if (inst.getPrefix() != triton::arch::x86::ID_PREFIX_INVALID && this->symbolicEngine->getOperandAst(cx)->evaluate().is_zero()) {
          this->controlFlow_s(inst);
          return;
        }

        /* Create symbolic operands */
        auto op1 = this->symbolicEngine->getOperandAst(inst, src);
        auto op2 = this->symbolicEngine->getOperandAst(inst, index);
        auto op3 = this->symbolicEngine->getOperandAst(inst, df);

        /* Create the semantics */
        auto node1 = op1;
        auto node2 = this->astCtxt->ite(
                       this->astCtxt->equal(op3, this->astCtxt->bvfalse()),
                       this->astCtxt->bvadd(op2, this->astCtxt->bv(triton::size::word, index.getBitSize())),
                       this->astCtxt->bvsub(op2, this->astCtxt->bv(triton::size::word, index.getBitSize()))
                     );

        /* Create symbolic expression */
        auto expr1 = this->symbolicEngine->createSymbolicExpression(inst, node1, dst, "STOSW operation");
        auto expr2 = this->symbolicEngine->createSymbolicExpression(inst, node2, index, "Index operation");

        /* Spread taint */
        expr1->isTainted = this->taintEngine->taintAssignment(dst, src);
        expr2->isTainted = this->taintEngine->taintUnion(index, index);

        /* Update the symbolic control flow */
        this->controlFlow_s(inst);
      }


      void x86Semantics::sub_s(triton::arch::Instruction& inst) {
        auto& dst = inst.operands[0];
        auto& src = inst.operands[1];

        /* Create symbolic operands */
        auto op1 = this->symbolicEngine->getOperandAst(inst, dst);
        auto op2 = this->symbolicEngine->getOperandAst(inst, src);

        /* Create the semantics */
        auto node = this->astCtxt->bvsub(op1, op2);

        /* Create symbolic expression */
        auto expr = this->symbolicEngine->createSymbolicExpression(inst, node, dst, "SUB operation");

        /* Spread taint */
        expr->isTainted = this->taintEngine->taintUnion(dst, src);

        /* Update symbolic flags */
        this->af_s(inst, expr, dst, op1, op2);
        this->cfSub_s(inst, expr, dst, op1, op2);
        this->ofSub_s(inst, expr, dst, op1, op2);
        this->pf_s(inst, expr, dst);
        this->sf_s(inst, expr, dst);
        this->zf_s(inst, expr, dst);

        /* Update the symbolic control flow */
        this->controlFlow_s(inst);
      }


      void x86Semantics::syscall_s(triton::arch::Instruction& inst) {
        auto dst1 = triton::arch::OperandWrapper(this->architecture->getParentRegister(ID_REG_X86_CX));
        auto src1 = triton::arch::OperandWrapper(this->architecture->getProgramCounter());

        /* Create symbolic operands */
        auto op1 = this->symbolicEngine->getOperandAst(inst, src1);

        /* Create the semantics */
        auto node1 = this->astCtxt->bvadd(op1, this->astCtxt->bv(inst.getSize(), src1.getBitSize()));

        /* Create symbolic expression */
        auto expr1 = this->symbolicEngine->createSymbolicExpression(inst, node1, dst1, "SYSCALL RCX operation");

        /* Spread taint */
        expr1->isTainted = this->taintEngine->taintAssignment(dst1, src1);

        /* 64-bit */
        if (src1.getBitSize() == 64) {
          auto dst2 = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_R11));
          auto src2 = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_EFLAGS));
          /* Create symbolic operands */
          auto op2 = this->symbolicEngine->getOperandAst(inst, src2);
          /* Create symbolic expression */
          auto expr2 = this->symbolicEngine->createSymbolicExpression(inst, op2, dst2, "SYSCALL R11 operation");
          /* Spread taint */
          expr2->isTainted = this->taintEngine->taintAssignment(dst2, src2);
        }

        /* Update the symbolic control flow */
        this->controlFlow_s(inst);
      }


      void x86Semantics::sysenter_s(triton::arch::Instruction& inst) {
        /* Update the symbolic control flow */
        this->controlFlow_s(inst);
      }


      void x86Semantics::test_s(triton::arch::Instruction& inst) {
        auto& src1 = inst.operands[0];
        auto& src2 = inst.operands[1];

        /* Create symbolic operands */
        auto op1 = this->symbolicEngine->getOperandAst(inst, src1);
        auto op2 = this->symbolicEngine->getOperandAst(inst, src2);

        /* Create the semantics */
        auto node = this->astCtxt->bvand(op1, op2);

        /* Create symbolic expression */
        auto expr = this->symbolicEngine->createSymbolicVolatileExpression(inst, node, "TEST operation");

        /* Spread taint */
        expr->isTainted = this->taintEngine->isTainted(src1) | this->taintEngine->isTainted(src2);

        /* Update symbolic flags */
        this->undefined_s(inst, this->architecture->getRegister(ID_REG_X86_AF));
        this->clearFlag_s(inst, this->architecture->getRegister(ID_REG_X86_CF), "Clears carry flag");
        this->clearFlag_s(inst, this->architecture->getRegister(ID_REG_X86_OF), "Clears overflow flag");
        this->pf_s(inst, expr, src1, true);
        this->sf_s(inst, expr, src1, true);
        this->zf_s(inst, expr, src1, true);

        /* Update the symbolic control flow */
        this->controlFlow_s(inst);
      }


      void x86Semantics::tzcnt_s(triton::arch::Instruction& inst) {
        auto& dst     = inst.operands[0];
        auto& src     = inst.operands[1];
        auto  bvSize1 = dst.getBitSize();
        auto  bvSize2 = src.getBitSize();

        /* Create symbolic operands */
        auto op1 = this->symbolicEngine->getOperandAst(inst, src);

        /* Create the semantics */
        triton::ast::SharedAbstractNode node = nullptr;
        switch (src.getSize()) {
          case triton::size::byte:
            node = this->astCtxt->ite(
                     this->astCtxt->equal(op1, this->astCtxt->bv(0, bvSize2)),
                     this->astCtxt->bv(bvSize1, bvSize1),
                     this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(0, 0, op1), this->astCtxt->bvtrue()), this->astCtxt->bv(0, bvSize1),
                     this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(1, 1, op1), this->astCtxt->bvtrue()), this->astCtxt->bv(1, bvSize1),
                     this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(2, 2, op1), this->astCtxt->bvtrue()), this->astCtxt->bv(2, bvSize1),
                     this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(3, 3, op1), this->astCtxt->bvtrue()), this->astCtxt->bv(3, bvSize1),
                     this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(4, 4, op1), this->astCtxt->bvtrue()), this->astCtxt->bv(4, bvSize1),
                     this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(5, 5, op1), this->astCtxt->bvtrue()), this->astCtxt->bv(5, bvSize1),
                     this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(6, 6, op1), this->astCtxt->bvtrue()), this->astCtxt->bv(6, bvSize1),
                     this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(7, 7, op1), this->astCtxt->bvtrue()), this->astCtxt->bv(7, bvSize1),
                     this->astCtxt->bv(0, bvSize1)
                     ))))))))
                   );
            break;
          case triton::size::word:
            node = this->astCtxt->ite(
                     this->astCtxt->equal(op1, this->astCtxt->bv(0, bvSize2)),
                     this->astCtxt->bv(bvSize1, bvSize1),
                     this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(0, 0, op1), this->astCtxt->bvtrue()), this->astCtxt->bv(0, bvSize1),
                     this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(1, 1, op1), this->astCtxt->bvtrue()), this->astCtxt->bv(1, bvSize1),
                     this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(2, 2, op1), this->astCtxt->bvtrue()), this->astCtxt->bv(2, bvSize1),
                     this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(3, 3, op1), this->astCtxt->bvtrue()), this->astCtxt->bv(3, bvSize1),
                     this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(4, 4, op1), this->astCtxt->bvtrue()), this->astCtxt->bv(4, bvSize1),
                     this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(5, 5, op1), this->astCtxt->bvtrue()), this->astCtxt->bv(5, bvSize1),
                     this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(6, 6, op1), this->astCtxt->bvtrue()), this->astCtxt->bv(6, bvSize1),
                     this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(7, 7, op1), this->astCtxt->bvtrue()), this->astCtxt->bv(7, bvSize1),
                     this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(8, 8, op1), this->astCtxt->bvtrue()), this->astCtxt->bv(8, bvSize1),
                     this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(9, 9, op1), this->astCtxt->bvtrue()), this->astCtxt->bv(9, bvSize1),
                     this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(10, 10, op1), this->astCtxt->bvtrue()), this->astCtxt->bv(10, bvSize1),
                     this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(11, 11, op1), this->astCtxt->bvtrue()), this->astCtxt->bv(11, bvSize1),
                     this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(12, 12, op1), this->astCtxt->bvtrue()), this->astCtxt->bv(12, bvSize1),
                     this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(13, 13, op1), this->astCtxt->bvtrue()), this->astCtxt->bv(13, bvSize1),
                     this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(14, 14, op1), this->astCtxt->bvtrue()), this->astCtxt->bv(14, bvSize1),
                     this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(15, 15, op1), this->astCtxt->bvtrue()), this->astCtxt->bv(15, bvSize1),
                     this->astCtxt->bv(0, bvSize1)
                     ))))))))))))))))
                   );
            break;
          case triton::size::dword:
            node = this->astCtxt->ite(
                     this->astCtxt->equal(op1, this->astCtxt->bv(0, bvSize2)),
                     this->astCtxt->bv(bvSize1, bvSize1),
                     this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(0, 0, op1), this->astCtxt->bvtrue()), this->astCtxt->bv(0, bvSize1),
                     this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(1, 1, op1), this->astCtxt->bvtrue()), this->astCtxt->bv(1, bvSize1),
                     this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(2, 2, op1), this->astCtxt->bvtrue()), this->astCtxt->bv(2, bvSize1),
                     this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(3, 3, op1), this->astCtxt->bvtrue()), this->astCtxt->bv(3, bvSize1),
                     this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(4, 4, op1), this->astCtxt->bvtrue()), this->astCtxt->bv(4, bvSize1),
                     this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(5, 5, op1), this->astCtxt->bvtrue()), this->astCtxt->bv(5, bvSize1),
                     this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(6, 6, op1), this->astCtxt->bvtrue()), this->astCtxt->bv(6, bvSize1),
                     this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(7, 7, op1), this->astCtxt->bvtrue()), this->astCtxt->bv(7, bvSize1),
                     this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(8, 8, op1), this->astCtxt->bvtrue()), this->astCtxt->bv(8, bvSize1),
                     this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(9, 9, op1), this->astCtxt->bvtrue()), this->astCtxt->bv(9, bvSize1),
                     this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(10, 10, op1), this->astCtxt->bvtrue()), this->astCtxt->bv(10, bvSize1),
                     this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(11, 11, op1), this->astCtxt->bvtrue()), this->astCtxt->bv(11, bvSize1),
                     this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(12, 12, op1), this->astCtxt->bvtrue()), this->astCtxt->bv(12, bvSize1),
                     this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(13, 13, op1), this->astCtxt->bvtrue()), this->astCtxt->bv(13, bvSize1),
                     this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(14, 14, op1), this->astCtxt->bvtrue()), this->astCtxt->bv(14, bvSize1),
                     this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(15, 15, op1), this->astCtxt->bvtrue()), this->astCtxt->bv(15, bvSize1),
                     this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(16, 16, op1), this->astCtxt->bvtrue()), this->astCtxt->bv(16, bvSize1),
                     this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(17, 17, op1), this->astCtxt->bvtrue()), this->astCtxt->bv(17, bvSize1),
                     this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(18, 18, op1), this->astCtxt->bvtrue()), this->astCtxt->bv(18, bvSize1),
                     this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(19, 19, op1), this->astCtxt->bvtrue()), this->astCtxt->bv(19, bvSize1),
                     this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(20, 20, op1), this->astCtxt->bvtrue()), this->astCtxt->bv(20, bvSize1),
                     this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(21, 21, op1), this->astCtxt->bvtrue()), this->astCtxt->bv(21, bvSize1),
                     this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(22, 22, op1), this->astCtxt->bvtrue()), this->astCtxt->bv(22, bvSize1),
                     this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(23, 23, op1), this->astCtxt->bvtrue()), this->astCtxt->bv(23, bvSize1),
                     this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(24, 24, op1), this->astCtxt->bvtrue()), this->astCtxt->bv(24, bvSize1),
                     this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(25, 25, op1), this->astCtxt->bvtrue()), this->astCtxt->bv(25, bvSize1),
                     this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(26, 26, op1), this->astCtxt->bvtrue()), this->astCtxt->bv(26, bvSize1),
                     this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(27, 27, op1), this->astCtxt->bvtrue()), this->astCtxt->bv(27, bvSize1),
                     this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(28, 28, op1), this->astCtxt->bvtrue()), this->astCtxt->bv(28, bvSize1),
                     this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(29, 29, op1), this->astCtxt->bvtrue()), this->astCtxt->bv(29, bvSize1),
                     this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(30, 30, op1), this->astCtxt->bvtrue()), this->astCtxt->bv(30, bvSize1),
                     this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(31, 31, op1), this->astCtxt->bvtrue()), this->astCtxt->bv(31, bvSize1),
                     this->astCtxt->bv(0, bvSize1)
                     ))))))))))))))))))))))))))))))))
                   );
            break;
          case triton::size::qword:
            node = this->astCtxt->ite(
                     this->astCtxt->equal(op1, this->astCtxt->bv(0, bvSize2)),
                     this->astCtxt->bv(bvSize1, bvSize1),
                     this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(0, 0, op1), this->astCtxt->bvtrue()), this->astCtxt->bv(0, bvSize1),
                     this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(1, 1, op1), this->astCtxt->bvtrue()), this->astCtxt->bv(1, bvSize1),
                     this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(2, 2, op1), this->astCtxt->bvtrue()), this->astCtxt->bv(2, bvSize1),
                     this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(3, 3, op1), this->astCtxt->bvtrue()), this->astCtxt->bv(3, bvSize1),
                     this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(4, 4, op1), this->astCtxt->bvtrue()), this->astCtxt->bv(4, bvSize1),
                     this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(5, 5, op1), this->astCtxt->bvtrue()), this->astCtxt->bv(5, bvSize1),
                     this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(6, 6, op1), this->astCtxt->bvtrue()), this->astCtxt->bv(6, bvSize1),
                     this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(7, 7, op1), this->astCtxt->bvtrue()), this->astCtxt->bv(7, bvSize1),
                     this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(8, 8, op1), this->astCtxt->bvtrue()), this->astCtxt->bv(8, bvSize1),
                     this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(9, 9, op1), this->astCtxt->bvtrue()), this->astCtxt->bv(9, bvSize1),
                     this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(10, 10, op1), this->astCtxt->bvtrue()), this->astCtxt->bv(10, bvSize1),
                     this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(11, 11, op1), this->astCtxt->bvtrue()), this->astCtxt->bv(11, bvSize1),
                     this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(12, 12, op1), this->astCtxt->bvtrue()), this->astCtxt->bv(12, bvSize1),
                     this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(13, 13, op1), this->astCtxt->bvtrue()), this->astCtxt->bv(13, bvSize1),
                     this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(14, 14, op1), this->astCtxt->bvtrue()), this->astCtxt->bv(14, bvSize1),
                     this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(15, 15, op1), this->astCtxt->bvtrue()), this->astCtxt->bv(15, bvSize1),
                     this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(16, 16, op1), this->astCtxt->bvtrue()), this->astCtxt->bv(16, bvSize1),
                     this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(17, 17, op1), this->astCtxt->bvtrue()), this->astCtxt->bv(17, bvSize1),
                     this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(18, 18, op1), this->astCtxt->bvtrue()), this->astCtxt->bv(18, bvSize1),
                     this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(19, 19, op1), this->astCtxt->bvtrue()), this->astCtxt->bv(19, bvSize1),
                     this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(20, 20, op1), this->astCtxt->bvtrue()), this->astCtxt->bv(20, bvSize1),
                     this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(21, 21, op1), this->astCtxt->bvtrue()), this->astCtxt->bv(21, bvSize1),
                     this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(22, 22, op1), this->astCtxt->bvtrue()), this->astCtxt->bv(22, bvSize1),
                     this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(23, 23, op1), this->astCtxt->bvtrue()), this->astCtxt->bv(23, bvSize1),
                     this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(24, 24, op1), this->astCtxt->bvtrue()), this->astCtxt->bv(24, bvSize1),
                     this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(25, 25, op1), this->astCtxt->bvtrue()), this->astCtxt->bv(25, bvSize1),
                     this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(26, 26, op1), this->astCtxt->bvtrue()), this->astCtxt->bv(26, bvSize1),
                     this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(27, 27, op1), this->astCtxt->bvtrue()), this->astCtxt->bv(27, bvSize1),
                     this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(28, 28, op1), this->astCtxt->bvtrue()), this->astCtxt->bv(28, bvSize1),
                     this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(29, 29, op1), this->astCtxt->bvtrue()), this->astCtxt->bv(29, bvSize1),
                     this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(30, 30, op1), this->astCtxt->bvtrue()), this->astCtxt->bv(30, bvSize1),
                     this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(31, 31, op1), this->astCtxt->bvtrue()), this->astCtxt->bv(31, bvSize1),
                     this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(32, 32, op1), this->astCtxt->bvtrue()), this->astCtxt->bv(32, bvSize1),
                     this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(33, 33, op1), this->astCtxt->bvtrue()), this->astCtxt->bv(33, bvSize1),
                     this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(34, 34, op1), this->astCtxt->bvtrue()), this->astCtxt->bv(34, bvSize1),
                     this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(35, 35, op1), this->astCtxt->bvtrue()), this->astCtxt->bv(35, bvSize1),
                     this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(36, 36, op1), this->astCtxt->bvtrue()), this->astCtxt->bv(36, bvSize1),
                     this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(37, 37, op1), this->astCtxt->bvtrue()), this->astCtxt->bv(37, bvSize1),
                     this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(38, 38, op1), this->astCtxt->bvtrue()), this->astCtxt->bv(38, bvSize1),
                     this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(39, 39, op1), this->astCtxt->bvtrue()), this->astCtxt->bv(39, bvSize1),
                     this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(40, 40, op1), this->astCtxt->bvtrue()), this->astCtxt->bv(40, bvSize1),
                     this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(41, 41, op1), this->astCtxt->bvtrue()), this->astCtxt->bv(41, bvSize1),
                     this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(42, 42, op1), this->astCtxt->bvtrue()), this->astCtxt->bv(42, bvSize1),
                     this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(43, 43, op1), this->astCtxt->bvtrue()), this->astCtxt->bv(43, bvSize1),
                     this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(44, 44, op1), this->astCtxt->bvtrue()), this->astCtxt->bv(44, bvSize1),
                     this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(45, 45, op1), this->astCtxt->bvtrue()), this->astCtxt->bv(45, bvSize1),
                     this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(46, 46, op1), this->astCtxt->bvtrue()), this->astCtxt->bv(46, bvSize1),
                     this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(47, 47, op1), this->astCtxt->bvtrue()), this->astCtxt->bv(47, bvSize1),
                     this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(48, 48, op1), this->astCtxt->bvtrue()), this->astCtxt->bv(48, bvSize1),
                     this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(49, 49, op1), this->astCtxt->bvtrue()), this->astCtxt->bv(49, bvSize1),
                     this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(50, 50, op1), this->astCtxt->bvtrue()), this->astCtxt->bv(50, bvSize1),
                     this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(51, 51, op1), this->astCtxt->bvtrue()), this->astCtxt->bv(51, bvSize1),
                     this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(52, 52, op1), this->astCtxt->bvtrue()), this->astCtxt->bv(52, bvSize1),
                     this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(53, 53, op1), this->astCtxt->bvtrue()), this->astCtxt->bv(53, bvSize1),
                     this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(54, 54, op1), this->astCtxt->bvtrue()), this->astCtxt->bv(54, bvSize1),
                     this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(55, 55, op1), this->astCtxt->bvtrue()), this->astCtxt->bv(55, bvSize1),
                     this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(56, 56, op1), this->astCtxt->bvtrue()), this->astCtxt->bv(56, bvSize1),
                     this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(57, 57, op1), this->astCtxt->bvtrue()), this->astCtxt->bv(57, bvSize1),
                     this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(58, 58, op1), this->astCtxt->bvtrue()), this->astCtxt->bv(58, bvSize1),
                     this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(59, 59, op1), this->astCtxt->bvtrue()), this->astCtxt->bv(59, bvSize1),
                     this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(60, 60, op1), this->astCtxt->bvtrue()), this->astCtxt->bv(60, bvSize1),
                     this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(61, 61, op1), this->astCtxt->bvtrue()), this->astCtxt->bv(61, bvSize1),
                     this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(62, 62, op1), this->astCtxt->bvtrue()), this->astCtxt->bv(62, bvSize1),
                     this->astCtxt->ite(this->astCtxt->equal(this->astCtxt->extract(63, 63, op1), this->astCtxt->bvtrue()), this->astCtxt->bv(63, bvSize1),
                     this->astCtxt->bv(0, bvSize1)
                     ))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
                   );
            break;
          default:
            throw triton::exceptions::Semantics("x86Semantics::tzcnt_s(): Invalid operand size.");
        }

        /* Create symbolic expression */
        auto expr = this->symbolicEngine->createSymbolicExpression(inst, node, dst, "TZCNT operation");

        /* Spread taint */
        expr->isTainted = this->taintEngine->taintAssignment(dst, src);

        /* Update symbolic flags */
        this->cfTzcnt_s(inst, expr, src, op1);
        this->zf_s(inst, expr, src);

        /* Tag undefined flags */
        this->undefined_s(inst, this->architecture->getRegister(ID_REG_X86_OF));
        this->undefined_s(inst, this->architecture->getRegister(ID_REG_X86_SF));
        this->undefined_s(inst, this->architecture->getRegister(ID_REG_X86_PF));
        this->undefined_s(inst, this->architecture->getRegister(ID_REG_X86_AF));

        /* Update the symbolic control flow */
        this->controlFlow_s(inst);
      }


      void x86Semantics::unpckhpd_s(triton::arch::Instruction& inst) {
        auto& dst = inst.operands[0];
        auto& src = inst.operands[1];

        /* Create symbolic operands */
        auto op1 = this->symbolicEngine->getOperandAst(inst, dst);
        auto op2 = this->symbolicEngine->getOperandAst(inst, src);

        /* Create the semantics */
        auto node = this->astCtxt->concat(
                      this->astCtxt->extract(127, 64, op2),
                      this->astCtxt->extract(127, 64, op1)
                    );

        /* Create symbolic expression */
        auto expr = this->symbolicEngine->createSymbolicExpression(inst, node, dst, "UNPCKHPD operation");

        /* Spread taint */
        expr->isTainted = this->taintEngine->taintUnion(dst, src);

        /* Update the symbolic control flow */
        this->controlFlow_s(inst);
      }


      void x86Semantics::unpckhps_s(triton::arch::Instruction& inst) {
        auto& dst = inst.operands[0];
        auto& src = inst.operands[1];

        /* Create symbolic operands */
        auto op1 = this->symbolicEngine->getOperandAst(inst, dst);
        auto op2 = this->symbolicEngine->getOperandAst(inst, src);

        /* Create the semantics */
        std::vector<triton::ast::SharedAbstractNode> unpack;
        unpack.reserve(4);

        unpack.push_back(this->astCtxt->extract(127, 96, op2));
        unpack.push_back(this->astCtxt->extract(127, 96, op1));
        unpack.push_back(this->astCtxt->extract(95, 64, op2));
        unpack.push_back(this->astCtxt->extract(95, 64, op1));

        auto node = this->astCtxt->concat(unpack);

        /* Create symbolic expression */
        auto expr = this->symbolicEngine->createSymbolicExpression(inst, node, dst, "UNPCKHPS operation");

        /* Spread taint */
        expr->isTainted = this->taintEngine->taintUnion(dst, src);

        /* Update the symbolic control flow */
        this->controlFlow_s(inst);
      }


      void x86Semantics::unpcklpd_s(triton::arch::Instruction& inst) {
        auto& dst = inst.operands[0];
        auto& src = inst.operands[1];

        /* Create symbolic operands */
        auto op1 = this->symbolicEngine->getOperandAst(inst, dst);
        auto op2 = this->symbolicEngine->getOperandAst(inst, src);

        /* Create the semantics */
        auto node = this->astCtxt->concat(
                      this->astCtxt->extract(63, 0, op2),
                      this->astCtxt->extract(63, 0, op1)
                    );

        /* Create symbolic expression */
        auto expr = this->symbolicEngine->createSymbolicExpression(inst, node, dst, "UNPCKLPD operation");

        /* Spread taint */
        expr->isTainted = this->taintEngine->taintUnion(dst, src);

        /* Update the symbolic control flow */
        this->controlFlow_s(inst);
      }


      void x86Semantics::unpcklps_s(triton::arch::Instruction& inst) {
        auto& dst = inst.operands[0];
        auto& src = inst.operands[1];

        /* Create symbolic operands */
        auto op1 = this->symbolicEngine->getOperandAst(inst, dst);
        auto op2 = this->symbolicEngine->getOperandAst(inst, src);

        /* Create the semantics */
        std::vector<triton::ast::SharedAbstractNode> unpack;
        unpack.reserve(4);

        unpack.push_back(this->astCtxt->extract(63, 32, op2));
        unpack.push_back(this->astCtxt->extract(63, 32, op1));
        unpack.push_back(this->astCtxt->extract(31, 0, op2));
        unpack.push_back(this->astCtxt->extract(31, 0, op1));

        auto node = this->astCtxt->concat(unpack);

        /* Create symbolic expression */
        auto expr = this->symbolicEngine->createSymbolicExpression(inst, node, dst, "UNPCKLPS operation");

        /* Spread taint */
        expr->isTainted = this->taintEngine->taintUnion(dst, src);

        /* Update the symbolic control flow */
        this->controlFlow_s(inst);
      }


      void x86Semantics::verr_s(triton::arch::Instruction& inst) {
        auto& src = inst.operands[0];
        auto  dst = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_ZF));

        /* Link the source to the instruction */
        this->symbolicEngine->getOperandAst(inst, src);

        /* Create the semantics */
        auto node = this->astCtxt->bvtrue();

        /* Create symbolic expression */
        auto expr = this->symbolicEngine->createSymbolicExpression(inst, node, dst, "VERR operation");

        /* Spread taint */
        expr->isTainted = this->taintEngine->taintAssignment(dst, src);

        /* Update the symbolic control flow */
        this->controlFlow_s(inst);
      }


      void x86Semantics::verw_s(triton::arch::Instruction& inst) {
        auto& src = inst.operands[0];
        auto  dst = triton::arch::OperandWrapper(this->architecture->getRegister(ID_REG_X86_ZF));

        /* Link the source to the instruction */
        this->symbolicEngine->getOperandAst(inst, src);

        /* Create the semantics */
        auto node = this->astCtxt->bvtrue();

        /* Create symbolic expression */
        auto expr = this->symbolicEngine->createSymbolicExpression(inst, node, dst, "VERW operation");

        /* Spread taint */
        expr->isTainted = this->taintEngine->taintAssignment(dst, src);

        /* Update the symbolic control flow */
        this->controlFlow_s(inst);
      }


      void x86Semantics::vextracti128_s(triton::arch::Instruction& inst) {
        auto& dst  = inst.operands[0];
        auto& src1 = inst.operands[1];
        auto& src2 = inst.operands[2];

        /* Create symbolic operands */
        auto op1 = this->symbolicEngine->getOperandAst(inst, src1);
        auto op2 = this->symbolicEngine->getOperandAst(inst, src2);

        /* Create the semantics */
        triton::ast::SharedAbstractNode node;
        if (op2->evaluate() & 0b00000001) {
          node = this->astCtxt->extract(255, 128, op1);
        } else {
          node = this->astCtxt->extract(127, 0, op1);
        }

        /* Create symbolic expression */
        auto expr = this->symbolicEngine->createSymbolicExpression(inst, node, dst, "VEXTRACTI128 operation");

        /* Spread taint */
        expr->isTainted = this->taintEngine->taintAssignment(dst, src1);

        /* Update the symbolic control flow */
        this->controlFlow_s(inst);
      }


      void x86Semantics::vinsertf128_s(triton::arch::Instruction& inst) {
        auto& dst  = inst.operands[0];
        auto& src1 = inst.operands[1];
        auto& src2 = inst.operands[2];
        auto& src3 = inst.operands[3];

        /* Create symbolic operands */
        auto op1 = this->symbolicEngine->getOperandAst(inst, src1);
        auto op2 = this->symbolicEngine->getOperandAst(inst, src2);
        auto op3 = this->symbolicEngine->getOperandAst(inst, src3);

        /* Create the semantics */
        triton::ast::SharedAbstractNode node;
        if (op3->evaluate() & 0b00000001) {
          node = this->astCtxt->concat(op2, this->astCtxt->extract(127, 0, op1));
        } else {
          node = this->astCtxt->concat(this->astCtxt->extract(255, 128, op1), op2);
        }

        /* Create symbolic expression */
        auto expr = this->symbolicEngine->createSymbolicExpression(inst, node, dst, "VINSERT128 operation");

        /* Spread taint */
        this->taintEngine->taintAssignment(dst, src1);
        expr->isTainted = this->taintEngine->taintUnion(dst, src2);

        /* Update the symbolic control flow */
        this->controlFlow_s(inst);
      }


      void x86Semantics::vmovd_s(triton::arch::Instruction& inst) {
        auto& dst = inst.operands[0];
        auto& src = inst.operands[1];

        /* Create symbolic operands */
        auto op2 = this->symbolicEngine->getOperandAst(inst, src);

        /* Create the semantics */
        auto node = this->astCtxt->extract(triton::bitsize::dword-1, 0, op2);

        /* Create symbolic expression */
        auto expr = this->symbolicEngine->createSymbolicExpression(inst, node, dst, "VMOVD operation");

        /* Spread taint */
        expr->isTainted = this->taintEngine->taintAssignment(dst, src);

        /* Update the symbolic control flow */
        this->controlFlow_s(inst);
      }


      void x86Semantics::vmovdqa_s(triton::arch::Instruction& inst) {
        auto& dst = inst.operands[0];
        auto& src = inst.operands[1];

        /* Create the semantics */
        auto node = this->symbolicEngine->getOperandAst(inst, src);

        /* Create symbolic expression */
        auto expr = this->symbolicEngine->createSymbolicExpression(inst, node, dst, "VMOVDQA operation");

        /* Spread taint */
        expr->isTainted = this->taintEngine->taintAssignment(dst, src);

        /* Update the symbolic control flow */
        this->controlFlow_s(inst);
      }


      void x86Semantics::vmovdqu_s(triton::arch::Instruction& inst) {
        auto& dst = inst.operands[0];
        auto& src = inst.operands[1];

        /* Create the semantics */
        auto node = this->symbolicEngine->getOperandAst(inst, src);

        /* Create symbolic expression */
        auto expr = this->symbolicEngine->createSymbolicExpression(inst, node, dst, "VMOVDQU operation");

        /* Spread taint */
        expr->isTainted = this->taintEngine->taintAssignment(dst, src);

        /* Update the symbolic control flow */
        this->controlFlow_s(inst);
      }


      void x86Semantics::vmovntdq_s(triton::arch::Instruction& inst) {
        auto& dst = inst.operands[0];
        auto& src = inst.operands[1];

        /* Create the semantics */
        auto node = this->symbolicEngine->getOperandAst(inst, src);

        /* Create symbolic expression */
        auto expr = this->symbolicEngine->createSymbolicExpression(inst, node, dst, "VMOVNTDQ operation");

        /* Spread taint */
        expr->isTainted = this->taintEngine->taintAssignment(dst, src);

        /* Update the symbolic control flow */
        this->controlFlow_s(inst);
      }


      void x86Semantics::vmovq_s(triton::arch::Instruction& inst) {
        auto& dst = inst.operands[0];
        auto& src = inst.operands[1];

        /* Create symbolic operands */
        auto op2 = this->symbolicEngine->getOperandAst(inst, src);

        /* Create the semantics */
        auto node = this->astCtxt->extract(triton::bitsize::qword-1, 0, op2);

        /* Create symbolic expression */
        auto expr = this->symbolicEngine->createSymbolicExpression(inst, node, dst, "VMOVQ operation");

        /* Spread taint */
        expr->isTainted = this->taintEngine->taintAssignment(dst, src);

        /* Update the symbolic control flow */
        this->controlFlow_s(inst);
      }


      void x86Semantics::vmovsd_s(triton::arch::Instruction& inst) {
        /* Move scalar double-precision floating-point value */
        if (inst.operands.size() == 2) {
          auto& dst = inst.operands[0];
          auto& src = inst.operands[1];

          /* Create symbolic operands */
          auto op1  = this->symbolicEngine->getOperandAst(inst, dst);
          auto op2  = this->symbolicEngine->getOperandAst(inst, src);

          /* Create the semantics */
          triton::ast::SharedAbstractNode node;
          if (dst.getSize() == triton::size::dqword && src.getSize() == triton::size::qword) {
            /* VEX.LIG.F2.0F.WIG 10 /r VMOVSD xmm1, m64 */
            node = op2;
          }
          else if (dst.getSize() == triton::size::qword && src.getSize() == triton::size::dqword) {
            /* VEX.LIG.F2.0F.WIG 11 /r VMOVSD m64, xmm1 */
            node = this->astCtxt->extract(triton::bitsize::qword - 1, 0, op2);
          }
          else {
            throw triton::exceptions::Semantics("x86Semantics::vmovsd_s(): Invalid operand size.");
          }

          /* Create symbolic expression */
          auto expr = this->symbolicEngine->createSymbolicExpression(inst, node, dst, "VMOVSD operation");

          /* Spread taint */
          expr->isTainted = this->taintEngine->taintAssignment(dst, src);
        }

        /* Merge scalar double-precision floating-point value
         *
         * VEX.NDS.LIG.F2.0F.WIG 10 /r VMOVSD xmm1, xmm2, xmm3
         * VEX.NDS.LIG.F2.0F.WIG 11 /r VMOVSD xmm1, xmm2, xmm3
         */
        else if (inst.operands.size() == 3) {
          auto& dst = inst.operands[0];
          auto& src1 = inst.operands[1];
          auto& src2 = inst.operands[2];

           /* Create symbolic operands */
          auto op1  = this->symbolicEngine->getOperandAst(inst, dst);
          auto op2  = this->symbolicEngine->getOperandAst(inst, src1);
          auto op3  = this->symbolicEngine->getOperandAst(inst, src2);

          /* Create the semantics */
          auto node = this->astCtxt->concat(
                        this->astCtxt->extract(triton::bitsize::dqword - 1, triton::bitsize::qword, op2),
                        this->astCtxt->extract(triton::bitsize::qword - 1, 0, op3)
                      );

          /* Create symbolic expression */
          auto expr = this->symbolicEngine->createSymbolicExpression(inst, node, dst, "VMOVSD operation");

          /* Spread taint */
          expr->isTainted  = this->taintEngine->taintAssignment(dst, src1);
          expr->isTainted |= this->taintEngine->taintUnion(dst, src2);
        }

        /* Update the symbolic control flow */
        this->controlFlow_s(inst);
      }


      void x86Semantics::vmovaps_s(triton::arch::Instruction& inst) {
        auto& dst = inst.operands[0];
        auto& src = inst.operands[1];

        /* Create the semantics */
        auto node = this->symbolicEngine->getOperandAst(inst, src);

        /* Create symbolic expression */
        auto expr = this->symbolicEngine->createSymbolicExpression(inst, node, dst, "VMOVAPS operation");

        /* Spread taint */
        expr->isTainted = this->taintEngine->taintAssignment(dst, src);

        /* Update the symbolic control flow */
        this->controlFlow_s(inst);
      }


      void x86Semantics::vmovups_s(triton::arch::Instruction& inst) {
        auto& dst = inst.operands[0];
        auto& src = inst.operands[1];

        /* Create the semantics */
        auto node = this->symbolicEngine->getOperandAst(inst, src);

        /* Create symbolic expression */
        auto expr = this->symbolicEngine->createSymbolicExpression(inst, node, dst, "VMOVUPS operation");

        /* Spread taint */
        expr->isTainted = this->taintEngine->taintAssignment(dst, src);

        /* Update the symbolic control flow */
        this->controlFlow_s(inst);
      }


      void x86Semantics::vpackuswb_s(triton::arch::Instruction& inst) {
        auto& dst = inst.operands[0];
        auto& src1 = inst.operands[1];
        auto& src2 = inst.operands[2];

        /* Create symbolic operands */
        auto op1 = this->symbolicEngine->getOperandAst(inst, src1);
        auto op2 = this->symbolicEngine->getOperandAst(inst, src2);

        /* Create the semantics */
        std::vector<triton::ast::SharedAbstractNode> pck;
        pck.reserve(dst.getSize());

        std::vector<triton::ast::SharedAbstractNode> ops{op2, op1};
        for (triton::uint32 k = 0; k < dst.getSize() / triton::size::dqword; ++k) {
          for (triton::uint32 idx = 0; idx < ops.size(); ++idx) {
            for (triton::uint32 i = triton::size::qword * k; i < triton::size::qword * (k + 1); ++i) {
              uint32 high = (dst.getBitSize() - 1) - (i * triton::bitsize::word);
              uint32 low = (dst.getBitSize() - triton::bitsize::word) - (i * triton::bitsize::word);
              auto signed_word = this->astCtxt->extract(high, low, ops[idx]);
              pck.push_back(this->astCtxt->ite(
                      this->astCtxt->bvsge(signed_word, this->astCtxt->bv(0xff, triton::bitsize::word)),
                      this->astCtxt->bv(0xff, triton::bitsize::byte),
                      this->astCtxt->ite(
                              this->astCtxt->bvsle(signed_word, this->astCtxt->bv(0x00, triton::bitsize::word)),
                              this->astCtxt->bv(0x00, triton::bitsize::byte),
                              this->astCtxt->extract(triton::bitsize::byte - 1, 0, signed_word)))
              );
            }
          }
        }

        auto node = this->astCtxt->concat(pck);

        /* Create symbolic expression */
        auto expr = this->symbolicEngine->createSymbolicExpression(inst, node, dst, "VPACKUSWB operation");

        /* Apply the taint */
        expr->isTainted  = this->taintEngine->taintAssignment(dst, src1);
        expr->isTainted |= this->taintEngine->taintUnion(dst, src2);

        /* Update the symbolic control flow */
        this->controlFlow_s(inst);
      }


      void x86Semantics::vpackssdw_s(triton::arch::Instruction& inst) {
        auto& dst = inst.operands[0];
        auto& src1 = inst.operands[1];
        auto& src2 = inst.operands[2];

        /* Create symbolic operands */
        auto op1 = this->symbolicEngine->getOperandAst(inst, src1);
        auto op2 = this->symbolicEngine->getOperandAst(inst, src2);

        /* Create the semantics */
        std::vector<triton::ast::SharedAbstractNode> pck;
        pck.reserve(dst.getSize() / triton::size::word);

        std::vector<triton::ast::SharedAbstractNode> ops{op2, op1};
        for (triton::uint32 k = 0; k < dst.getSize() / triton::size::dqword; ++k) {
          for (triton::uint32 idx = 0; idx < ops.size(); ++idx) {
            for (triton::uint32 i = triton::size::dword * k; i < triton::size::dword * (k + 1); ++i) {
              uint32 high = (dst.getBitSize() - 1) - (i * triton::bitsize::dword);
              uint32 low = (dst.getBitSize() - triton::bitsize::dword) - (i * triton::bitsize::dword);
              auto signed_dword = this->astCtxt->extract(high, low, ops[idx]);
              pck.push_back(this->astCtxt->ite(
                      this->astCtxt->bvsge(signed_dword, this->astCtxt->bv(0x7fff, triton::bitsize::dword)),
                      this->astCtxt->bv(0x7fff, triton::bitsize::word),
                      this->astCtxt->ite(
                              this->astCtxt->bvsle(signed_dword, this->astCtxt->bv(0xffff8000, triton::bitsize::dword)),
                              this->astCtxt->bv(0x8000, triton::bitsize::word),
                              this->astCtxt->extract(triton::bitsize::word - 1, 0, signed_dword)))
              );
            }
          }
        }

        auto node = this->astCtxt->concat(pck);

        /* Create symbolic expression */
        auto expr = this->symbolicEngine->createSymbolicExpression(inst, node, dst, "VPACKSSDW operation");

        /* Apply the taint */
        expr->isTainted  = this->taintEngine->taintAssignment(dst, src1);
        expr->isTainted |= this->taintEngine->taintUnion(dst, src2);

        /* Update the symbolic control flow */
        this->controlFlow_s(inst);
      }


      void x86Semantics::vpacksswb_s(triton::arch::Instruction& inst) {
        auto& dst = inst.operands[0];
        auto& src1 = inst.operands[1];
        auto& src2 = inst.operands[2];

        /* Create symbolic operands */
        auto op1 = this->symbolicEngine->getOperandAst(inst, src1);
        auto op2 = this->symbolicEngine->getOperandAst(inst, src2);

        /* Create the semantics */
        std::vector<triton::ast::SharedAbstractNode> pck;
        pck.reserve(dst.getSize());

        std::vector<triton::ast::SharedAbstractNode> ops{op2, op1};
        for (triton::uint32 k = 0; k < dst.getSize() / triton::size::dqword; ++k) {
          for (triton::uint32 idx = 0; idx < ops.size(); ++idx) {
            for (triton::uint32 i = triton::size::qword * k; i < triton::size::qword * (k + 1); ++i) {
              uint32 high = (dst.getBitSize() - 1) - (i * triton::bitsize::word);
              uint32 low = (dst.getBitSize() - triton::bitsize::word) - (i * triton::bitsize::word);
              auto signed_word = this->astCtxt->extract(high, low, ops[idx]);
              pck.push_back(this->astCtxt->ite(
                      this->astCtxt->bvsge(signed_word, this->astCtxt->bv(0x007f, triton::bitsize::word)),
                      this->astCtxt->bv(0x7f, triton::bitsize::byte),
                      this->astCtxt->ite(
                              this->astCtxt->bvsle(signed_word, this->astCtxt->bv(0xff80, triton::bitsize::word)),
                              this->astCtxt->bv(0x80, triton::bitsize::byte),
                              this->astCtxt->extract(triton::bitsize::byte - 1, 0, signed_word)))
              );
            }
          }
        }

        auto node = this->astCtxt->concat(pck);

        /* Create symbolic expression */
        auto expr = this->symbolicEngine->createSymbolicExpression(inst, node, dst, "VPACKSSWB operation");

        /* Apply the taint */
        expr->isTainted  = this->taintEngine->taintAssignment(dst, src1);
        expr->isTainted |= this->taintEngine->taintUnion(dst, src2);

        /* Update the symbolic control flow */
        this->controlFlow_s(inst);
      }


      void x86Semantics::vpaddb_s(triton::arch::Instruction& inst) {
        auto& dst = inst.operands[0];
        auto& src1 = inst.operands[1];
        auto& src2 = inst.operands[2];

        /* Create symbolic operands */
        auto op1 = this->symbolicEngine->getOperandAst(inst, src1);
        auto op2 = this->symbolicEngine->getOperandAst(inst, src2);

        /* Create the semantics */
        std::vector<triton::ast::SharedAbstractNode> pck;
        pck.reserve(dst.getSize() / triton::size::byte);

        for (triton::uint32 i = 0; i < dst.getSize() / triton::size::byte; ++i) {
          uint32 high = (dst.getBitSize() - 1) - (i * triton::bitsize::byte);
          uint32 low = (dst.getBitSize() - triton::bitsize::byte) - (i * triton::bitsize::byte);
          pck.push_back(this->astCtxt->bvadd(this->astCtxt->extract(high, low, op1), this->astCtxt->extract(high, low, op2)));
        }
        auto node = this->astCtxt->concat(pck);

        /* Create symbolic expression */
        auto expr = this->symbolicEngine->createSymbolicExpression(inst, node, dst, "VPADDB operation");

        /* Spread taint */
        expr->isTainted  = this->taintEngine->taintAssignment(dst, src1);
        expr->isTainted |= this->taintEngine->taintUnion(dst, src2);

        /* Update the symbolic control flow */
        this->controlFlow_s(inst);
      }


      void x86Semantics::vpaddd_s(triton::arch::Instruction& inst) {
        auto& dst = inst.operands[0];
        auto& src1 = inst.operands[1];
        auto& src2 = inst.operands[2];

        /* Create symbolic operands */
        auto op1 = this->symbolicEngine->getOperandAst(inst, src1);
        auto op2 = this->symbolicEngine->getOperandAst(inst, src2);

        /* Create the semantics */
        std::vector<triton::ast::SharedAbstractNode> pck;
        pck.reserve(dst.getSize() / triton::size::dword);

        for (triton::uint32 i = 0; i < dst.getSize() / triton::size::dword; ++i) {
          uint32 high = (dst.getBitSize() - 1) - (i * triton::bitsize::dword);
          uint32 low = (dst.getBitSize() - triton::bitsize::dword) - (i * triton::bitsize::dword);
          pck.push_back(this->astCtxt->bvadd(this->astCtxt->extract(high, low, op1), this->astCtxt->extract(high, low, op2)));
        }
        auto node = this->astCtxt->concat(pck);

        /* Create symbolic expression */
        auto expr = this->symbolicEngine->createSymbolicExpression(inst, node, dst, "VPADDD operation");

        /* Spread taint */
        expr->isTainted  = this->taintEngine->taintAssignment(dst, src1);
        expr->isTainted |= this->taintEngine->taintUnion(dst, src2);

        /* Update the symbolic control flow */
        this->controlFlow_s(inst);
      }


      void x86Semantics::vpaddw_s(triton::arch::Instruction& inst) {
        auto& dst = inst.operands[0];
        auto& src1 = inst.operands[1];
        auto& src2 = inst.operands[2];

        /* Create symbolic operands */
        auto op1 = this->symbolicEngine->getOperandAst(inst, src1);
        auto op2 = this->symbolicEngine->getOperandAst(inst, src2);

        /* Create the semantics */
        std::vector<triton::ast::SharedAbstractNode> pck;
        pck.reserve(dst.getSize() / triton::size::word);

        for (triton::uint32 i = 0; i < dst.getSize() / triton::size::word; ++i) {
          uint32 high = (dst.getBitSize() - 1) - (i * triton::bitsize::word);
          uint32 low = (dst.getBitSize() - triton::bitsize::word) - (i * triton::bitsize::word);
          pck.push_back(this->astCtxt->bvadd(this->astCtxt->extract(high, low, op1), this->astCtxt->extract(high, low, op2)));
        }
        auto node = this->astCtxt->concat(pck);

        /* Create symbolic expression */
        auto expr = this->symbolicEngine->createSymbolicExpression(inst, node, dst, "VPADDW operation");

        /* Spread taint */
        expr->isTainted  = this->taintEngine->taintAssignment(dst, src1);
        expr->isTainted |= this->taintEngine->taintUnion(dst, src2);

        /* Update the symbolic control flow */
        this->controlFlow_s(inst);
      }


      void x86Semantics::vpand_s(triton::arch::Instruction& inst) {
        auto& dst  = inst.operands[0];
        auto& src1 = inst.operands[1];
        auto& src2 = inst.operands[2];

        /* Create symbolic operands */
        auto op2 = this->symbolicEngine->getOperandAst(inst, src1);
        auto op3 = this->symbolicEngine->getOperandAst(inst, src2);

        /* Create the semantics */
        auto node = this->astCtxt->bvand(op2, op3);

        /* Create symbolic expression */
        auto expr = this->symbolicEngine->createSymbolicExpression(inst, node, dst, "VPAND operation");

        /* Spread taint */
        expr->isTainted  = this->taintEngine->taintAssignment(dst, src1);
        expr->isTainted |= this->taintEngine->taintUnion(dst, src2);

        /* Update the symbolic control flow */
        this->controlFlow_s(inst);
      }


      void x86Semantics::vpandn_s(triton::arch::Instruction& inst) {
        auto& dst  = inst.operands[0];
        auto& src1 = inst.operands[1];
        auto& src2 = inst.operands[2];

        /* Create symbolic operands */
        auto op2 = this->symbolicEngine->getOperandAst(inst, src1);
        auto op3 = this->symbolicEngine->getOperandAst(inst, src2);

        /* Create the semantics */
        auto node = this->astCtxt->bvand(this->astCtxt->bvnot(op2), op3);

        /* Create symbolic expression */
        auto expr = this->symbolicEngine->createSymbolicExpression(inst, node, dst, "VPANDN operation");

        /* Spread taint */
        expr->isTainted  = this->taintEngine->taintAssignment(dst, src1);
        expr->isTainted |= this->taintEngine->taintUnion(dst, src2);

        /* Update the symbolic control flow */
        this->controlFlow_s(inst);
      }


      void x86Semantics::vperm2i128_s(triton::arch::Instruction& inst) {
        auto& dst  = inst.operands[0];
        auto& src1 = inst.operands[1];
        auto& src2 = inst.operands[2];
        auto& src3 = inst.operands[3];

        /* Create symbolic operands */
        auto op1 = this->symbolicEngine->getOperandAst(inst, src1);
        auto op2 = this->symbolicEngine->getOperandAst(inst, src2);
        auto op3 = this->symbolicEngine->getOperandAst(inst, src3);

        /* Create the semantics */
        std::deque<triton::arch::OperandWrapper> taint;
        auto permute = [&] (triton::uint8 control) {
          switch (control) {
            case 0:
              taint.push_back(src1);
              return this->astCtxt->extract(127, 0, op1);
            case 1:
              taint.push_back(src1);
              return this->astCtxt->extract(255, 128, op1);
            case 2:
              taint.push_back(src2);
              return this->astCtxt->extract(127, 0, op2);
            case 3:
            default:
              taint.push_back(src2);
              return this->astCtxt->extract(255, 128, op2);
          }
        };

        auto ctrl = static_cast<triton::uint8>(op3->evaluate());
        auto high = permute((ctrl >> 4) & 0b00000011);
        auto low = permute(ctrl & 0b00000011);

        if (ctrl & 0b00001000) {
          low = this->astCtxt->bv(0, 128);
          taint.pop_back();
        }

        if (ctrl & 0b10000000) {
          high = this->astCtxt->bv(0, 128);
          taint.pop_front();
        }

        auto node = this->astCtxt->concat(high, low);

        /* Create symbolic expression */
        auto expr = this->symbolicEngine->createSymbolicExpression(inst, node, dst, "VPERM2I128 operation");

        /* Spread taint */
        if (taint.empty()) {
          this->taintEngine->setTaint(dst, false);
        } else if (taint.size() == 1) {
          expr->isTainted = this->taintEngine->taintAssignment(dst, taint[0]);
        } else {
          expr->isTainted  = this->taintEngine->taintAssignment(dst, taint[0]);
          expr->isTainted |= this->taintEngine->taintUnion(dst, taint[1]);
        }

        /* Update the symbolic control flow */
        this->controlFlow_s(inst);
      }


      void x86Semantics::vpermq_s(triton::arch::Instruction& inst) {
        auto& dst  = inst.operands[0];
        auto& src1 = inst.operands[1];
        auto& src2 = inst.operands[2];

        /* Create symbolic operands */
        auto op1 = this->symbolicEngine->getOperandAst(inst, src1);
        auto op2 = this->symbolicEngine->getOperandAst(inst, src2);

        /* Create the semantics */
        std::vector<triton::ast::SharedAbstractNode> pck;
        pck.reserve(dst.getSize() / triton::size::byte);

        for (triton::uint32 i = 0; i < dst.getSize() / triton::size::qword; ++i) {
          auto high = triton::bitsize::byte - 1 - 2 * i;
          auto shift = this->astCtxt->bvmul(
                         this->astCtxt->bv(triton::bitsize::qword, src1.getBitSize()),
                         this->astCtxt->zx(src1.getBitSize() - 2,
                           this->astCtxt->extract(high, high - 1, op2)));
          pck.push_back(this->astCtxt->extract(triton::bitsize::qword - 1, 0, this->astCtxt->bvlshr(op1, shift)));
        }

        auto node = this->astCtxt->concat(pck);

        /* Create symbolic expression */
        auto expr = this->symbolicEngine->createSymbolicExpression(inst, node, dst, "VPERMQ operation");

        /* Spread taint */
        expr->isTainted = this->taintEngine->taintUnion(dst, src1);

        /* Update the symbolic control flow */
        this->controlFlow_s(inst);
      }


      void x86Semantics::vpextrb_s(triton::arch::Instruction& inst) {
        auto& dst  = inst.operands[0];
        auto& src1 = inst.operands[1];
        auto& src2 = inst.operands[2];

        /* Create symbolic operands */
        auto op1 = this->symbolicEngine->getOperandAst(inst, dst);
        auto op2 = this->symbolicEngine->getOperandAst(inst, src1);
        auto op3 = this->symbolicEngine->getOperandAst(inst, src2);

        auto node = this->astCtxt->extract(7, 0,
                      this->astCtxt->bvlshr(
                        op2,
                        this->astCtxt->bv(((op3->evaluate() & 0x0f) * 8), op2->getBitvectorSize())
                      )
                    );

        /* Create symbolic expression */
        auto expr = this->symbolicEngine->createSymbolicExpression(inst, node, dst, "VPEXTRB operation");

        /* Apply the taint */
        expr->isTainted = this->taintEngine->taintAssignment(dst, src1);

        /* Update the symbolic control flow */
        this->controlFlow_s(inst);
      }


      void x86Semantics::vpextrd_s(triton::arch::Instruction& inst) {
        auto& dst  = inst.operands[0];
        auto& src1 = inst.operands[1];
        auto& src2 = inst.operands[2];

        /* Create symbolic operands */
        auto op1 = this->symbolicEngine->getOperandAst(inst, dst);
        auto op2 = this->symbolicEngine->getOperandAst(inst, src1);
        auto op3 = this->symbolicEngine->getOperandAst(inst, src2);

        auto node = this->astCtxt->extract(triton::bitsize::dword - 1, 0,
                      this->astCtxt->bvlshr(
                        op2,
                        this->astCtxt->bv(((op3->evaluate() & 0x3) * triton::bitsize::dword), op2->getBitvectorSize())
                      )
                    );

        /* Create symbolic expression */
        auto expr = this->symbolicEngine->createSymbolicExpression(inst, node, dst, "VPEXTRD operation");

        /* Apply the taint */
        expr->isTainted = this->taintEngine->taintAssignment(dst, src1);

        /* Update the symbolic control flow */
        this->controlFlow_s(inst);
      }


      void x86Semantics::vpextrq_s(triton::arch::Instruction& inst) {
        auto& dst  = inst.operands[0];
        auto& src1 = inst.operands[1];
        auto& src2 = inst.operands[2];

        /* Create symbolic operands */
        auto op1 = this->symbolicEngine->getOperandAst(inst, dst);
        auto op2 = this->symbolicEngine->getOperandAst(inst, src1);
        auto op3 = this->symbolicEngine->getOperandAst(inst, src2);

        auto node = this->astCtxt->extract(triton::bitsize::qword - 1, 0,
                      this->astCtxt->bvlshr(
                        op2,
                        this->astCtxt->bv(((op3->evaluate() & 0x1) * triton::bitsize::qword), op2->getBitvectorSize())
                      )
                    );

        /* Create symbolic expression */
        auto expr = this->symbolicEngine->createSymbolicExpression(inst, node, dst, "VPEXTRQ operation");

        /* Apply the taint */
        expr->isTainted = this->taintEngine->taintAssignment(dst, src1);

        /* Update the symbolic control flow */
        this->controlFlow_s(inst);
      }


      void x86Semantics::vpextrw_s(triton::arch::Instruction& inst) {
        triton::uint32 count = 0;
        auto& dst            = inst.operands[0];
        auto& src1           = inst.operands[1];
        auto& src2           = inst.operands[2];

        /*
         * When specifying a word location in an MMX technology register, the
         * 2 least-significant bits of the count operand specify the location;
         * for an XMM register, the 3 least-significant bits specify the
         * location.
         */
        if (src1.getBitSize() == triton::bitsize::qword) {
          count = 0x03;
        }
        else {
          count = 0x07;
        }

        /* Create symbolic operands */
        auto op1 = this->symbolicEngine->getOperandAst(inst, dst);
        auto op2 = this->symbolicEngine->getOperandAst(inst, src1);
        auto op3 = this->symbolicEngine->getOperandAst(inst, src2);

        auto node = this->astCtxt->extract(triton::bitsize::word - 1, 0,
                      this->astCtxt->bvlshr(
                        op2,
                        this->astCtxt->bv(((op3->evaluate() & count) * triton::bitsize::word), op2->getBitvectorSize())
                      )
                    );

        /* Create symbolic expression */
        auto expr = this->symbolicEngine->createSymbolicExpression(inst, node, dst, "VPEXTRW operation");

        /* Apply the taint */
        expr->isTainted = this->taintEngine->taintAssignment(dst, src1);

        /* Update the symbolic control flow */
        this->controlFlow_s(inst);
      }


      void x86Semantics::vpbroadcastb_s(triton::arch::Instruction& inst) {
        auto &dst = inst.operands[0];
        auto &src = inst.operands[1];

        /* Create symbolic operands */
        auto op = this->symbolicEngine->getOperandAst(inst, src);

        /* Create the semantics */
        auto src_node = this->astCtxt->extract(triton::bitsize::byte - 1, 0, op);
        std::vector<triton::ast::SharedAbstractNode> exprs(dst.getSize(), src_node);
        auto node = this->astCtxt->concat(exprs);

        /* Create symbolic expression */
        auto expr = this->symbolicEngine->createSymbolicExpression(inst, node, dst, "VPBROADCASTB operation");

        /* Spread taint */
        expr->isTainted = this->taintEngine->taintAssignment(dst, src);

        /* Update the symbolic control flow */
        this->controlFlow_s(inst);
      }


      void x86Semantics::vpcmpeqb_s(triton::arch::Instruction& inst) {
        auto& dst = inst.operands[0];
        auto& src1 = inst.operands[1];
        auto& src2 = inst.operands[2];

        /* Create symbolic operands */
        auto op1 = this->symbolicEngine->getOperandAst(inst, src1);
        auto op2 = this->symbolicEngine->getOperandAst(inst, src2);

        /* Create the semantics */
        std::vector<triton::ast::SharedAbstractNode> pck;
        pck.reserve(dst.getSize());

        for (triton::uint32 index = 0; index < src1.getSize(); index++) {
          uint32 high = (src1.getBitSize() - 1) - (index * triton::bitsize::byte);
          uint32 low  = (src1.getBitSize() - triton::bitsize::byte) - (index * triton::bitsize::byte);
          pck.push_back(this->astCtxt->ite(
                          this->astCtxt->equal(
                            this->astCtxt->extract(high, low, op1),
                            this->astCtxt->extract(high, low, op2)),
                          this->astCtxt->bv(0xff, triton::bitsize::byte),
                          this->astCtxt->bv(0x00, triton::bitsize::byte))
                       );
        }

        auto node = this->astCtxt->concat(pck);

        /* Create symbolic expression */
        auto expr = this->symbolicEngine->createSymbolicExpression(inst, node, dst, "VPCMPEQB operation");

        /* Apply the taint */
        expr->isTainted  = this->taintEngine->taintAssignment(dst, src1);
        expr->isTainted |= this->taintEngine->taintUnion(dst, src2);

        /* Update the symbolic control flow */
        this->controlFlow_s(inst);
      }


      void x86Semantics::vpcmpeqd_s(triton::arch::Instruction& inst) {
        auto& dst = inst.operands[0];
        auto& src1 = inst.operands[1];
        auto& src2 = inst.operands[2];

        /* Create symbolic operands */
        auto op1 = this->symbolicEngine->getOperandAst(inst, src1);
        auto op2 = this->symbolicEngine->getOperandAst(inst, src2);

        /* Create the semantics */
        std::vector<triton::ast::SharedAbstractNode> pck;
        pck.reserve(dst.getSize() / triton::size::dword);

        for (triton::uint32 index = 0; index < dst.getSize() / triton::size::dword; index++) {
          uint32 high = (dst.getBitSize() - 1) - (index * triton::bitsize::dword);
          uint32 low  = (dst.getBitSize() - triton::bitsize::dword) - (index * triton::bitsize::dword);
          pck.push_back(this->astCtxt->ite(
                          this->astCtxt->equal(
                            this->astCtxt->extract(high, low, op1),
                            this->astCtxt->extract(high, low, op2)),
                          this->astCtxt->bv(0xffffffff, triton::bitsize::dword),
                          this->astCtxt->bv(0x00000000, triton::bitsize::dword))
                       );
        }

        auto node = this->astCtxt->concat(pck);

        /* Create symbolic expression */
        auto expr = this->symbolicEngine->createSymbolicExpression(inst, node, dst, "VPCMPEQD operation");

        /* Apply the taint */
        expr->isTainted  = this->taintEngine->taintAssignment(dst, src1);
        expr->isTainted |= this->taintEngine->taintUnion(dst, src2);

        /* Update the symbolic control flow */
        this->controlFlow_s(inst);
      }


      void x86Semantics::vpcmpeqq_s(triton::arch::Instruction& inst) {
        auto& dst = inst.operands[0];
        auto& src1 = inst.operands[1];
        auto& src2 = inst.operands[2];

        /* Create symbolic operands */
        auto op1 = this->symbolicEngine->getOperandAst(inst, src1);
        auto op2 = this->symbolicEngine->getOperandAst(inst, src2);

        /* Create the semantics */
        std::vector<triton::ast::SharedAbstractNode> pck;
        pck.reserve(dst.getSize() / triton::size::qword);

        for (triton::uint32 index = 0; index < dst.getSize() / triton::size::qword; index++) {
          uint32 high = (dst.getBitSize() - 1) - (index * triton::bitsize::qword);
          uint32 low  = (dst.getBitSize() - triton::bitsize::qword) - (index * triton::bitsize::qword);
          pck.push_back(this->astCtxt->ite(
                          this->astCtxt->equal(
                            this->astCtxt->extract(high, low, op1),
                            this->astCtxt->extract(high, low, op2)),
                          this->astCtxt->bv(0xffffffffffffffff, triton::bitsize::qword),
                          this->astCtxt->bv(0x0000000000000000, triton::bitsize::qword))
                       );
        }

        auto node = this->astCtxt->concat(pck);

        /* Create symbolic expression */
        auto expr = this->symbolicEngine->createSymbolicExpression(inst, node, dst, "VPCMPEQQ operation");

        /* Apply the taint */
        expr->isTainted  = this->taintEngine->taintAssignment(dst, src1);
        expr->isTainted |= this->taintEngine->taintUnion(dst, src2);

        /* Update the symbolic control flow */
        this->controlFlow_s(inst);
      }


      void x86Semantics::vpcmpeqw_s(triton::arch::Instruction& inst) {
        auto& dst = inst.operands[0];
        auto& src1 = inst.operands[1];
        auto& src2 = inst.operands[2];

        /* Create symbolic operands */
        auto op1 = this->symbolicEngine->getOperandAst(inst, src1);
        auto op2 = this->symbolicEngine->getOperandAst(inst, src2);

        /* Create the semantics */
        std::vector<triton::ast::SharedAbstractNode> pck;
        pck.reserve(dst.getSize() / triton::size::word);

        for (triton::uint32 index = 0; index < dst.getSize() / triton::size::word; index++) {
          uint32 high = (dst.getBitSize() - 1) - (index * triton::bitsize::word);
          uint32 low  = (dst.getBitSize() - triton::bitsize::word) - (index * triton::bitsize::word);
          pck.push_back(this->astCtxt->ite(
                          this->astCtxt->equal(
                            this->astCtxt->extract(high, low, op1),
                            this->astCtxt->extract(high, low, op2)),
                          this->astCtxt->bv(0xffff, triton::bitsize::word),
                          this->astCtxt->bv(0x0000, triton::bitsize::word))
                       );
        }

        auto node = this->astCtxt->concat(pck);

        /* Create symbolic expression */
        auto expr = this->symbolicEngine->createSymbolicExpression(inst, node, dst, "VPCMPEQW operation");

        /* Apply the taint */
        expr->isTainted  = this->taintEngine->taintAssignment(dst, src1);
        expr->isTainted |= this->taintEngine->taintUnion(dst, src2);

        /* Update the symbolic control flow */
        this->controlFlow_s(inst);
      }


      void x86Semantics::vpcmpgtb_s(triton::arch::Instruction& inst) {
        auto& dst = inst.operands[0];
        auto& src1 = inst.operands[1];
        auto& src2 = inst.operands[2];

        /* Create symbolic operands */
        auto op1 = this->symbolicEngine->getOperandAst(inst, src1);
        auto op2 = this->symbolicEngine->getOperandAst(inst, src2);

        /* Create the semantics */
        std::vector<triton::ast::SharedAbstractNode> pck;
        pck.reserve(dst.getSize());

        for (triton::uint32 index = 0; index < dst.getSize(); index++) {
          uint32 high = (dst.getBitSize() - 1) - (index * triton::bitsize::byte);
          uint32 low  = (dst.getBitSize() - triton::bitsize::byte) - (index * triton::bitsize::byte);
          pck.push_back(this->astCtxt->ite(
                          this->astCtxt->bvsgt(
                            this->astCtxt->extract(high, low, op1),
                            this->astCtxt->extract(high, low, op2)),
                          this->astCtxt->bv(0xff, triton::bitsize::byte),
                          this->astCtxt->bv(0x00, triton::bitsize::byte))
                       );
        }

        auto node = this->astCtxt->concat(pck);

        /* Create symbolic expression */
        auto expr = this->symbolicEngine->createSymbolicExpression(inst, node, dst, "VPCMPGTB operation");

        /* Apply the taint */
        expr->isTainted  = this->taintEngine->taintAssignment(dst, src1);
        expr->isTainted |= this->taintEngine->taintUnion(dst, src2);

        /* Update the symbolic control flow */
        this->controlFlow_s(inst);
      }


      void x86Semantics::vpcmpgtd_s(triton::arch::Instruction& inst) {
        auto& dst = inst.operands[0];
        auto& src1 = inst.operands[1];
        auto& src2 = inst.operands[2];

        /* Create symbolic operands */
        auto op1 = this->symbolicEngine->getOperandAst(inst, src1);
        auto op2 = this->symbolicEngine->getOperandAst(inst, src2);

        /* Create the semantics */
        std::vector<triton::ast::SharedAbstractNode> pck;
        pck.reserve(dst.getSize() / triton::size::dword);

        for (triton::uint32 index = 0; index < dst.getSize() / triton::size::dword; index++) {
          uint32 high = (dst.getBitSize() - 1) - (index * triton::bitsize::dword);
          uint32 low  = (dst.getBitSize() - triton::bitsize::dword) - (index * triton::bitsize::dword);
          pck.push_back(this->astCtxt->ite(
                          this->astCtxt->bvsgt(
                            this->astCtxt->extract(high, low, op1),
                            this->astCtxt->extract(high, low, op2)),
                          this->astCtxt->bv(0xffffffff, triton::bitsize::dword),
                          this->astCtxt->bv(0x00000000, triton::bitsize::dword))
                       );
        }

        auto node = this->astCtxt->concat(pck);

        /* Create symbolic expression */
        auto expr = this->symbolicEngine->createSymbolicExpression(inst, node, dst, "VPCMPGTD operation");

        /* Apply the taint */
        expr->isTainted  = this->taintEngine->taintAssignment(dst, src1);
        expr->isTainted |= this->taintEngine->taintUnion(dst, src2);

        /* Update the symbolic control flow */
        this->controlFlow_s(inst);
      }


      void x86Semantics::vpcmpgtw_s(triton::arch::Instruction& inst) {
        auto& dst = inst.operands[0];
        auto& src1 = inst.operands[1];
        auto& src2 = inst.operands[2];

        /* Create symbolic operands */
        auto op1 = this->symbolicEngine->getOperandAst(inst, src1);
        auto op2 = this->symbolicEngine->getOperandAst(inst, src2);

        /* Create the semantics */
        std::vector<triton::ast::SharedAbstractNode> pck;
        pck.reserve(dst.getSize() / triton::size::word);

        for (triton::uint32 index = 0; index < dst.getSize() / triton::size::word; index++) {
          uint32 high = (dst.getBitSize() - 1) - (index * triton::bitsize::word);
          uint32 low  = (dst.getBitSize() - triton::bitsize::word) - (index * triton::bitsize::word);
          pck.push_back(this->astCtxt->ite(
                          this->astCtxt->bvsgt(
                            this->astCtxt->extract(high, low, op1),
                            this->astCtxt->extract(high, low, op2)),
                          this->astCtxt->bv(0xffff, triton::bitsize::word),
                          this->astCtxt->bv(0x0000, triton::bitsize::word))
                       );
        }

        auto node = this->astCtxt->concat(pck);

        /* Create symbolic expression */
        auto expr = this->symbolicEngine->createSymbolicExpression(inst, node, dst, "VPCMPGTW operation");

        /* Apply the taint */
        expr->isTainted  = this->taintEngine->taintAssignment(dst, src1);
        expr->isTainted |= this->taintEngine->taintUnion(dst, src2);

        /* Update the symbolic control flow */
        this->controlFlow_s(inst);
      }


      void x86Semantics::vpmaddwd_s(triton::arch::Instruction& inst) {
        auto& dst = inst.operands[0];
        auto& src1 = inst.operands[1];
        auto& src2 = inst.operands[2];

        /* Create symbolic operands */
        auto op1 = this->symbolicEngine->getOperandAst(inst, src1);
        auto op2 = this->symbolicEngine->getOperandAst(inst, src2);

        /* Create the semantics */
        std::vector<triton::ast::SharedAbstractNode> pck;
        pck.reserve(dst.getSize() / triton::size::dword);

        for (triton::uint32 i = 0; i < dst.getSize() / triton::size::word; i += 2) {
          uint32 high = (dst.getBitSize() - 1) - (i * triton::bitsize::word);
          uint32 low  = (dst.getBitSize() - triton::bitsize::word) - (i * triton::bitsize::word);
          auto node1 = this->astCtxt->bvmul(
                         this->astCtxt->sx(triton::bitsize::word, this->astCtxt->extract(high, low, op1)),
                         this->astCtxt->sx(triton::bitsize::word, this->astCtxt->extract(high, low, op2))
                       );
          high -= triton::bitsize::word;
          low  -= triton::bitsize::word;
          auto node2 = this->astCtxt->bvmul(
                         this->astCtxt->sx(triton::bitsize::word, this->astCtxt->extract(high, low, op1)),
                         this->astCtxt->sx(triton::bitsize::word, this->astCtxt->extract(high, low, op2))
                       );
          pck.push_back(this->astCtxt->bvadd(node1, node2));
        }

        auto node = this->astCtxt->concat(pck);

        /* Create symbolic expression */
        auto expr = this->symbolicEngine->createSymbolicExpression(inst, node, dst, "VPMADDWD operation");

        /* Apply the taint */
        expr->isTainted  = this->taintEngine->taintAssignment(dst, src1);
        expr->isTainted |= this->taintEngine->taintUnion(dst, src2);

        /* Update the symbolic control flow */
        this->controlFlow_s(inst);
      }


      void x86Semantics::vpmovmskb_s(triton::arch::Instruction& inst) {
        auto& dst = inst.operands[0];
        auto& src = inst.operands[1];

        /* Create symbolic operands */
        auto op2 = this->symbolicEngine->getOperandAst(inst, src);

        /* Create the semantics */
        std::vector<triton::ast::SharedAbstractNode> mskb;
        mskb.reserve(32);

        switch (src.getSize()) {
          case triton::size::qqword:
            mskb.push_back(this->astCtxt->extract(255, 255, op2));
            mskb.push_back(this->astCtxt->extract(247, 247, op2));
            mskb.push_back(this->astCtxt->extract(239, 239, op2));
            mskb.push_back(this->astCtxt->extract(231, 231, op2));
            mskb.push_back(this->astCtxt->extract(223, 223, op2));
            mskb.push_back(this->astCtxt->extract(215, 215, op2));
            mskb.push_back(this->astCtxt->extract(207, 207, op2));
            mskb.push_back(this->astCtxt->extract(199, 199, op2));
            mskb.push_back(this->astCtxt->extract(191, 191, op2));
            mskb.push_back(this->astCtxt->extract(183, 183, op2));
            mskb.push_back(this->astCtxt->extract(175, 175, op2));
            mskb.push_back(this->astCtxt->extract(167, 167, op2));
            mskb.push_back(this->astCtxt->extract(159, 159, op2));
            mskb.push_back(this->astCtxt->extract(151, 151, op2));
            mskb.push_back(this->astCtxt->extract(143, 143, op2));
            mskb.push_back(this->astCtxt->extract(135, 135, op2));

          case triton::size::dqword:
            mskb.push_back(this->astCtxt->extract(127, 127, op2));
            mskb.push_back(this->astCtxt->extract(119, 119, op2));
            mskb.push_back(this->astCtxt->extract(111, 111, op2));
            mskb.push_back(this->astCtxt->extract(103, 103, op2));
            mskb.push_back(this->astCtxt->extract(95 , 95 , op2));
            mskb.push_back(this->astCtxt->extract(87 , 87 , op2));
            mskb.push_back(this->astCtxt->extract(79 , 79 , op2));
            mskb.push_back(this->astCtxt->extract(71 , 71 , op2));
            mskb.push_back(this->astCtxt->extract(63 , 63 , op2));
            mskb.push_back(this->astCtxt->extract(55 , 55 , op2));
            mskb.push_back(this->astCtxt->extract(47 , 47 , op2));
            mskb.push_back(this->astCtxt->extract(39 , 39 , op2));
            mskb.push_back(this->astCtxt->extract(31 , 31 , op2));
            mskb.push_back(this->astCtxt->extract(23 , 23 , op2));
            mskb.push_back(this->astCtxt->extract(15 , 15 , op2));
            mskb.push_back(this->astCtxt->extract(7  , 7  , op2));
            break;

          default:
            throw triton::exceptions::Semantics("x86Semantics::vpmovmskb_s(): Invalid operand size.");
        }

        auto node = this->astCtxt->zx(
                      dst.getBitSize() - static_cast<triton::uint32>(mskb.size()),
                      this->astCtxt->concat(mskb)
                    );

        /* Create symbolic expression */
        auto expr = this->symbolicEngine->createSymbolicExpression(inst, node, dst, "VPMOVMSKB operation");

        /* Apply the taint */
        expr->isTainted = this->taintEngine->taintAssignment(dst, src);

        /* Update the symbolic control flow */
        this->controlFlow_s(inst);
      }


      void x86Semantics::vpminub_s(triton::arch::Instruction& inst) {
        auto& dst = inst.operands[0];
        auto& src1 = inst.operands[1];
        auto& src2 = inst.operands[2];

        /* Create symbolic operands */
        auto op1 = this->symbolicEngine->getOperandAst(inst, src1);
        auto op2 = this->symbolicEngine->getOperandAst(inst, src2);

        /* Create the semantics */
        std::vector<triton::ast::SharedAbstractNode> pck;
        pck.reserve(dst.getSize());

        for (triton::uint32 index = 0; index < dst.getSize(); index++) {
          uint32 high = (dst.getBitSize() - 1) - (index * triton::bitsize::byte);
          uint32 low  = (dst.getBitSize() - triton::bitsize::byte) - (index * triton::bitsize::byte);
          pck.push_back(this->astCtxt->ite(
                          this->astCtxt->bvuge(
                            this->astCtxt->extract(high, low, op1),
                            this->astCtxt->extract(high, low, op2)),
                          this->astCtxt->extract(high, low, op2),
                          this->astCtxt->extract(high, low, op1))
                       );
        }

        auto node = this->astCtxt->concat(pck);

        /* Create symbolic expression */
        auto expr = this->symbolicEngine->createSymbolicExpression(inst, node, dst, "VPMINUB operation");

        /* Apply the taint */
        expr->isTainted  = this->taintEngine->taintAssignment(dst, src1);
        expr->isTainted |= this->taintEngine->taintUnion(dst, src2);

        /* Update the symbolic control flow */
        this->controlFlow_s(inst);
      }


      void x86Semantics::vpmulhw_s(triton::arch::Instruction& inst) {
        auto& dst = inst.operands[0];
        auto& src1 = inst.operands[1];
        auto& src2 = inst.operands[2];

        /* Create symbolic operands */
        auto op1 = this->symbolicEngine->getOperandAst(inst, src1);
        auto op2 = this->symbolicEngine->getOperandAst(inst, src2);

        /* Create the semantics */
        std::vector<triton::ast::SharedAbstractNode> pck;
        pck.reserve(dst.getSize() / triton::size::word);

        for (triton::uint32 i = 0; i < dst.getSize() / triton::size::word; ++i) {
          uint32 high = (dst.getBitSize() - 1) - (i * triton::bitsize::word);
          uint32 low = (dst.getBitSize() - triton::bitsize::word) - (i * triton::bitsize::word);
          auto n1 = this->astCtxt->sx(triton::bitsize::word, this->astCtxt->extract(high, low, op1));
          auto n2 = this->astCtxt->sx(triton::bitsize::word, this->astCtxt->extract(high, low, op2));
          auto node = this->astCtxt->extract(triton::bitsize::dword - 1, triton::bitsize::word, this->astCtxt->bvmul(n1, n2));
          pck.push_back(node);
        }
        auto node = this->astCtxt->concat(pck);

        /* Create symbolic expression */
        auto expr = this->symbolicEngine->createSymbolicExpression(inst, node, dst, "VPMULHW operation");

        /* Apply the taint */
        expr->isTainted  = this->taintEngine->taintAssignment(dst, src1);
        expr->isTainted |= this->taintEngine->taintUnion(dst, src2);

        /* Update the symbolic control flow */
        this->controlFlow_s(inst);
      }


      void x86Semantics::vpmullw_s(triton::arch::Instruction& inst) {
        auto& dst = inst.operands[0];
        auto& src1 = inst.operands[1];
        auto& src2 = inst.operands[2];

        /* Create symbolic operands */
        auto op1 = this->symbolicEngine->getOperandAst(inst, src1);
        auto op2 = this->symbolicEngine->getOperandAst(inst, src2);

        /* Create the semantics */
        std::vector<triton::ast::SharedAbstractNode> pck;
        pck.reserve(dst.getSize() / triton::size::word);

        for (triton::uint32 i = 0; i < dst.getSize() / triton::size::word; ++i) {
          uint32 high = (dst.getBitSize() - 1) - (i * triton::bitsize::word);
          uint32 low = (dst.getBitSize() - triton::bitsize::word) - (i * triton::bitsize::word);
          auto n1 = this->astCtxt->sx(triton::bitsize::word, this->astCtxt->extract(high, low, op1));
          auto n2 = this->astCtxt->sx(triton::bitsize::word, this->astCtxt->extract(high, low, op2));
          auto node = this->astCtxt->extract(triton::bitsize::word - 1, 0, this->astCtxt->bvmul(n1, n2));
          pck.push_back(node);
        }
        auto node = this->astCtxt->concat(pck);

        /* Create symbolic expression */
        auto expr = this->symbolicEngine->createSymbolicExpression(inst, node, dst, "VPMULLW operation");

        /* Apply the taint */
        expr->isTainted  = this->taintEngine->taintAssignment(dst, src1);
        expr->isTainted |= this->taintEngine->taintUnion(dst, src2);

        /* Update the symbolic control flow */
        this->controlFlow_s(inst);
      }


      void x86Semantics::vpor_s(triton::arch::Instruction& inst) {
        auto& dst  = inst.operands[0];
        auto& src1 = inst.operands[1];
        auto& src2 = inst.operands[2];

        /* Create symbolic operands */
        auto op2 = this->symbolicEngine->getOperandAst(inst, src1);
        auto op3 = this->symbolicEngine->getOperandAst(inst, src2);

        /* Create the semantics */
        auto node = this->astCtxt->bvor(op2, op3);

        /* Create symbolic expression */
        auto expr = this->symbolicEngine->createSymbolicExpression(inst, node, dst, "VPOR operation");

        /* Spread taint */
        expr->isTainted  = this->taintEngine->taintAssignment(dst, src1);
        expr->isTainted |= this->taintEngine->taintUnion(dst, src2);

        /* Update the symbolic control flow */
        this->controlFlow_s(inst);
      }


      void x86Semantics::vpshufd_s(triton::arch::Instruction& inst) {
        auto& dst               = inst.operands[0];
        auto& src               = inst.operands[1];
        auto& ord               = inst.operands[2];
        triton::uint32 dstSize  = dst.getBitSize();

        /* Create symbolic operands */
        auto op2 = this->symbolicEngine->getOperandAst(inst, src);
        auto op3 = this->symbolicEngine->getOperandAst(inst, ord);

        /* Create the semantics */
        std::vector<triton::ast::SharedAbstractNode> pack;
        pack.reserve(8);

        switch (dstSize) {

          /* YMM */
          case triton::bitsize::qqword:
            pack.push_back(
              this->astCtxt->extract(31, 0,
                this->astCtxt->bvlshr(
                  op2,
                  this->astCtxt->bvmul(
                    this->astCtxt->zx(dstSize-2, this->astCtxt->extract(7, 6, op3)),
                    this->astCtxt->bv(32, dstSize)
                  )
                )
              )
            );
            pack.push_back(
              this->astCtxt->extract(31, 0,
                this->astCtxt->bvlshr(
                  op2,
                  this->astCtxt->bvmul(
                    this->astCtxt->zx(dstSize-2, this->astCtxt->extract(5, 4, op3)),
                    this->astCtxt->bv(32, dstSize)
                  )
                )
              )
            );
            pack.push_back(
              this->astCtxt->extract(31, 0,
                this->astCtxt->bvlshr(
                  op2,
                  this->astCtxt->bvmul(
                    this->astCtxt->zx(dstSize-2, this->astCtxt->extract(3, 2, op3)),
                    this->astCtxt->bv(32, dstSize)
                  )
                )
              )
            );
            pack.push_back(
              this->astCtxt->extract(31, 0,
                this->astCtxt->bvlshr(
                  op2,
                  this->astCtxt->bvmul(
                    this->astCtxt->zx(dstSize-2, this->astCtxt->extract(1, 0, op3)),
                    this->astCtxt->bv(32, dstSize)
                  )
                )
              )
            );

          /* XMM */
          case triton::bitsize::dqword:
            pack.push_back(
              this->astCtxt->extract(31, 0,
                this->astCtxt->bvlshr(
                  op2,
                  this->astCtxt->bvmul(
                    this->astCtxt->zx(dstSize-2, this->astCtxt->extract(7, 6, op3)),
                    this->astCtxt->bv(32, dstSize)
                  )
                )
              )
            );
            pack.push_back(
              this->astCtxt->extract(31, 0,
                this->astCtxt->bvlshr(
                  op2,
                  this->astCtxt->bvmul(
                    this->astCtxt->zx(dstSize-2, this->astCtxt->extract(5, 4, op3)),
                    this->astCtxt->bv(32, dstSize)
                  )
                )
              )
            );
            pack.push_back(
              this->astCtxt->extract(31, 0,
                this->astCtxt->bvlshr(
                  op2,
                  this->astCtxt->bvmul(
                    this->astCtxt->zx(dstSize-2, this->astCtxt->extract(3, 2, op3)),
                    this->astCtxt->bv(32, dstSize)
                  )
                )
              )
            );
            pack.push_back(
              this->astCtxt->extract(31, 0,
                this->astCtxt->bvlshr(
                  op2,
                  this->astCtxt->bvmul(
                    this->astCtxt->zx(dstSize-2, this->astCtxt->extract(1, 0, op3)),
                    this->astCtxt->bv(32, dstSize)
                  )
                )
              )
            );
            break;

          default:
            throw triton::exceptions::Semantics("x86Semantics::vpshufd_s(): Invalid operand size.");
        }

        auto node = this->astCtxt->concat(pack);

        /* Create symbolic expression */
        auto expr = this->symbolicEngine->createSymbolicExpression(inst, node, dst, "VPSHUFD operation");

        /* Spread taint */
        expr->isTainted = this->taintEngine->taintAssignment(dst, src);

        /* Update the symbolic control flow */
        this->controlFlow_s(inst);
      }


      void x86Semantics::vpsignw_s(triton::arch::Instruction& inst) {
        auto& dst = inst.operands[0];
        auto& src1 = inst.operands[1];
        auto& src2 = inst.operands[2];

        /* Create symbolic operands */
        auto op1 = this->symbolicEngine->getOperandAst(inst, src1);
        auto op2 = this->symbolicEngine->getOperandAst(inst, src2);

        /* Create the semantics */
        std::vector<triton::ast::SharedAbstractNode> pck;
        pck.reserve(dst.getSize() / triton::size::word);

        for (triton::uint32 index = 0; index < dst.getSize() / triton::size::word; index++) {
          uint32 high = (dst.getBitSize() - 1) - (index * triton::bitsize::word);
          uint32 low = (dst.getBitSize() - triton::bitsize::word) - (index * triton::bitsize::word);
          auto val = this->astCtxt->extract(high, low, op2);
          pck.push_back(this->astCtxt->ite(
                          this->astCtxt->bvsgt(val, this->astCtxt->bv(0, triton::bitsize::word)),
                          this->astCtxt->extract(high, low, op1),
                          this->astCtxt->ite(
                            this->astCtxt->bvslt(val, this->astCtxt->bv(0, triton::bitsize::word)),
                            this->astCtxt->bvneg(this->astCtxt->extract(high, low, op1)),
                            this->astCtxt->bv(0, triton::bitsize::word)))
                       );
        }

        auto node = this->astCtxt->concat(pck);

        /* Create symbolic expression */
        auto expr = this->symbolicEngine->createSymbolicExpression(inst, node, dst, "VPSIGNW operation");

        /* Spread taint */
        this->taintEngine->setTaint(dst, false);

        /* Update the symbolic control flow */
        this->controlFlow_s(inst);
      }


      void x86Semantics::vpslldq_s(triton::arch::Instruction& inst) {
        auto& dst = inst.operands[0];
        auto& src1 = inst.operands[1];
        auto& src2 = inst.operands[2];

        /* Create symbolic operands */
        auto op1 = this->symbolicEngine->getOperandAst(inst, src1);
        auto op2 = this->astCtxt->zx(triton::bitsize::dqword - src2.getBitSize(), this->symbolicEngine->getOperandAst(inst, src2));

        /* Create the semantics */
        triton::ast::SharedAbstractNode node;

        std::vector<triton::ast::SharedAbstractNode> pck;
        pck.reserve(dst.getSize() / triton::size::dqword);

        for (triton::uint32 index = 0; index < dst.getSize() / triton::size::dqword; index++) {
          uint32 high = (dst.getBitSize() - 1) - (index * triton::bitsize::dqword);
          uint32 low = (dst.getBitSize() - triton::bitsize::dqword) - (index * triton::bitsize::dqword);
          pck.push_back(this->astCtxt->bvshl(
                         this->astCtxt->extract(high, low, op1),
                         this->astCtxt->bvmul(
                           this->astCtxt->ite(
                             this->astCtxt->bvuge(op2, this->astCtxt->bv(triton::bitsize::word, triton::bitsize::dqword)),
                             this->astCtxt->bv(triton::bitsize::word, triton::bitsize::dqword),
                             op2
                           ),
                           this->astCtxt->bv(triton::bitsize::byte, triton::bitsize::dqword)
                         )
                       ));
        }

        node = pck.size() > 1 ? this->astCtxt->concat(pck) : pck[0];

        /* Create symbolic expression */
        auto expr = this->symbolicEngine->createSymbolicExpression(inst, node, dst, "VPSLLDQ operation");

        /* Spread taint */
        expr->isTainted  = this->taintEngine->taintAssignment(dst, src1);
        expr->isTainted |= this->taintEngine->taintUnion(dst, src2);

        /* Update the symbolic control flow */
        this->controlFlow_s(inst);
      }


      void x86Semantics::vpsllw_s(triton::arch::Instruction& inst) {
        auto& dst = inst.operands[0];
        auto& src1 = inst.operands[1];
        auto& src2 = inst.operands[2];

        /* Create symbolic operands */
        auto op1 = this->symbolicEngine->getOperandAst(inst, src1);
        auto op2 = this->packedShiftCount_s(inst, src2, triton::bitsize::word);

        /* Create the semantics */
        std::vector<triton::ast::SharedAbstractNode> pck;
        pck.reserve(dst.getSize() / triton::size::word);

        for (triton::uint32 i = 0; i < dst.getSize() / triton::size::word; ++i) {
          uint32 high = (dst.getBitSize() - 1) - (i * triton::bitsize::word);
          uint32 low = (dst.getBitSize() - triton::bitsize::word) - (i * triton::bitsize::word);
          pck.push_back(this->astCtxt->bvshl(this->astCtxt->extract(high, low, op1), op2));
        }
        auto node = this->astCtxt->concat(pck);

        /* Create symbolic expression */
        auto expr = this->symbolicEngine->createSymbolicExpression(inst, node, dst, "VPSLLW operation");

        /* Spread taint */
        expr->isTainted  = this->taintEngine->taintAssignment(dst, src1);
        expr->isTainted |= this->taintEngine->taintUnion(dst, src2);

        /* Update the symbolic control flow */
        this->controlFlow_s(inst);
      }


      void x86Semantics::vpsrad_s(triton::arch::Instruction& inst) {
        auto& dst = inst.operands[0];
        auto& src1 = inst.operands[1];
        auto& src2 = inst.operands[2];

        /* Create symbolic operands */
        auto op1 = this->symbolicEngine->getOperandAst(inst, src1);
        auto op2 = this->packedShiftCount_s(inst, src2, triton::bitsize::dword);

        /* Create the semantics */
        std::vector<triton::ast::SharedAbstractNode> pck;
        pck.reserve(dst.getSize() / triton::size::dword);

        for (triton::uint32 i = 0; i < dst.getSize() / triton::size::dword; ++i) {
          uint32 high = (dst.getBitSize() - 1) - (i * triton::bitsize::dword);
          uint32 low = (dst.getBitSize() - triton::bitsize::dword) - (i * triton::bitsize::dword);
          pck.push_back(this->astCtxt->bvashr(this->astCtxt->extract(high, low, op1), op2));
        }
        auto node = this->astCtxt->concat(pck);

        /* Create symbolic expression */
        auto expr = this->symbolicEngine->createSymbolicExpression(inst, node, dst, "VPSRAD operation");

        /* Spread taint */
        expr->isTainted  = this->taintEngine->taintAssignment(dst, src1);
        expr->isTainted |= this->taintEngine->taintUnion(dst, src2);

        /* Update the symbolic control flow */
        this->controlFlow_s(inst);
      }


      void x86Semantics::vpsraw_s(triton::arch::Instruction& inst) {
        auto& dst = inst.operands[0];
        auto& src1 = inst.operands[1];
        auto& src2 = inst.operands[2];

        /* Create symbolic operands */
        auto op1 = this->symbolicEngine->getOperandAst(inst, src1);
        auto op2 = this->packedShiftCount_s(inst, src2, triton::bitsize::word);

        /* Create the semantics */
        std::vector<triton::ast::SharedAbstractNode> pck;
        pck.reserve(dst.getSize() / triton::size::word);

        for (triton::uint32 i = 0; i < dst.getSize() / triton::size::word; ++i) {
          uint32 high = (dst.getBitSize() - 1) - (i * triton::bitsize::word);
          uint32 low = (dst.getBitSize() - triton::bitsize::word) - (i * triton::bitsize::word);
          pck.push_back(this->astCtxt->bvashr(this->astCtxt->extract(high, low, op1), op2));
        }
        auto node = this->astCtxt->concat(pck);

        /* Create symbolic expression */
        auto expr = this->symbolicEngine->createSymbolicExpression(inst, node, dst, "VPSRAW operation");

        /* Spread taint */
        expr->isTainted  = this->taintEngine->taintAssignment(dst, src1);
        expr->isTainted |= this->taintEngine->taintUnion(dst, src2);

        /* Update the symbolic control flow */
        this->controlFlow_s(inst);
      }


      void x86Semantics::vpsrldq_s(triton::arch::Instruction& inst) {
        auto& dst = inst.operands[0];
        auto& src1 = inst.operands[1];
        auto& src2 = inst.operands[2];

        /* Create symbolic operands */
        auto op1 = this->symbolicEngine->getOperandAst(inst, src1);
        auto op2 = this->symbolicEngine->getOperandAst(inst, src2);

        /* Create the semantics */
        std::vector<triton::ast::SharedAbstractNode> pck;
        pck.reserve(dst.getSize() / triton::size::dqword);

        auto shift = this->astCtxt->ite(
          this->astCtxt->bvuge(op2, this->astCtxt->bv(triton::bitsize::word, src2.getBitSize())),
          this->astCtxt->bv(triton::bitsize::word, src2.getBitSize()),
          op2
        );

        if (shift->getBitvectorSize() < triton::bitsize::dqword) {
          shift = this->astCtxt->zx(triton::bitsize::dqword - shift->getBitvectorSize(), shift);
        }
        else {
          shift = this->astCtxt->extract(triton::bitsize::dqword - 1, 0, shift);
        }
        shift = this->astCtxt->bvmul(shift, this->astCtxt->bv(triton::bitsize::byte, triton::bitsize::dqword));

        for (triton::uint32 i = 0; i < dst.getSize() / triton::size::dqword; ++i) {
          uint32 high = (dst.getBitSize() - 1) - (i * triton::bitsize::dqword);
          uint32 low = (dst.getBitSize() - triton::bitsize::dqword) - (i * triton::bitsize::dqword);
          pck.push_back(this->astCtxt->bvlshr(this->astCtxt->extract(high, low, op1), shift));
        }
        auto node = pck.size() > 1 ? this->astCtxt->concat(pck) : pck[0];

        /* Create symbolic expression */
        auto expr = this->symbolicEngine->createSymbolicExpression(inst, node, dst, "VPSRLDQ operation");

        /* Spread taint */
        expr->isTainted  = this->taintEngine->taintAssignment(dst, src1);
        expr->isTainted |= this->taintEngine->taintUnion(dst, src2);

        /* Update the symbolic control flow */
        this->controlFlow_s(inst);
      }


      void x86Semantics::vpsrlw_s(triton::arch::Instruction& inst) {
        auto& dst = inst.operands[0];
        auto& src1 = inst.operands[1];
        auto& src2 = inst.operands[2];

        /* Create symbolic operands */
        auto op1 = this->symbolicEngine->getOperandAst(inst, src1);
        auto op2 = this->packedShiftCount_s(inst, src2, triton::bitsize::word);

        /* Create the semantics */
        std::vector<triton::ast::SharedAbstractNode> pck;
        pck.reserve(dst.getSize() / triton::size::word);

        for (triton::uint32 i = 0; i < dst.getSize() / triton::size::word; ++i) {
          uint32 high = (dst.getBitSize() - 1) - (i * triton::bitsize::word);
          uint32 low = (dst.getBitSize() - triton::bitsize::word) - (i * triton::bitsize::word);
          pck.push_back(this->astCtxt->bvlshr(this->astCtxt->extract(high, low, op1), op2));
        }
        auto node = this->astCtxt->concat(pck);

        /* Create symbolic expression */
        auto expr = this->symbolicEngine->createSymbolicExpression(inst, node, dst, "VPSRLW operation");

        /* Spread taint */
        expr->isTainted  = this->taintEngine->taintAssignment(dst, src1);
        expr->isTainted |= this->taintEngine->taintUnion(dst, src2);

        /* Update the symbolic control flow */
        this->controlFlow_s(inst);
      }


      void x86Semantics::vpsubb_s(triton::arch::Instruction& inst) {
        auto& dst = inst.operands[0];
        auto& src1 = inst.operands[1];
        auto& src2 = inst.operands[2];

        /* Create symbolic operands */
        auto op1 = this->symbolicEngine->getOperandAst(inst, src1);
        auto op2 = this->symbolicEngine->getOperandAst(inst, src2);

        /* Create the semantics */
        std::vector<triton::ast::SharedAbstractNode> pck;
        pck.reserve(dst.getSize());

        for (triton::uint32 index = 0; index < dst.getSize(); index++) {
          uint32 high = (dst.getBitSize() - 1) - (index * triton::bitsize::byte);
          uint32 low  = (dst.getBitSize() - triton::bitsize::byte) - (index * triton::bitsize::byte);
          pck.push_back(this->astCtxt->bvsub(
                          this->astCtxt->extract(high, low, op1),
                          this->astCtxt->extract(high, low, op2))
                       );
        }

        auto node = this->astCtxt->concat(pck);

        /* Create symbolic expression */
        auto expr = this->symbolicEngine->createSymbolicExpression(inst, node, dst, "VPSUBB operation");

        /* Apply the taint */
        expr->isTainted  = this->taintEngine->taintAssignment(dst, src1);
        expr->isTainted |= this->taintEngine->taintUnion(dst, src2);

        /* Update the symbolic control flow */
        this->controlFlow_s(inst);
      }


      void x86Semantics::vpsubd_s(triton::arch::Instruction& inst) {
        auto& dst = inst.operands[0];
        auto& src1 = inst.operands[1];
        auto& src2 = inst.operands[2];

        /* Create symbolic operands */
        auto op1 = this->symbolicEngine->getOperandAst(inst, src1);
        auto op2 = this->symbolicEngine->getOperandAst(inst, src2);

        /* Create the semantics */
        std::vector<triton::ast::SharedAbstractNode> pck;
        pck.reserve(dst.getSize() / triton::size::dword);

        for (triton::uint32 index = 0; index < dst.getSize() / triton::size::dword; index++) {
          uint32 high = (dst.getBitSize() - 1) - (index * triton::bitsize::dword);
          uint32 low  = (dst.getBitSize() - triton::bitsize::dword) - (index * triton::bitsize::dword);
          pck.push_back(this->astCtxt->bvsub(
                         this->astCtxt->extract(high, low, op1),
                         this->astCtxt->extract(high, low, op2))
                       );
        }

        auto node = this->astCtxt->concat(pck);

        /* Create symbolic expression */
        auto expr = this->symbolicEngine->createSymbolicExpression(inst, node, dst, "VPSUBD operation");

        /* Apply the taint */
        expr->isTainted  = this->taintEngine->taintAssignment(dst, src1);
        expr->isTainted |= this->taintEngine->taintUnion(dst, src2);

        /* Update the symbolic control flow */
        this->controlFlow_s(inst);
      }


      void x86Semantics::vpsubq_s(triton::arch::Instruction& inst) {
        auto& dst = inst.operands[0];
        auto& src1 = inst.operands[1];
        auto& src2 = inst.operands[2];

        /* Create symbolic operands */
        auto op1 = this->symbolicEngine->getOperandAst(inst, src1);
        auto op2 = this->symbolicEngine->getOperandAst(inst, src2);

        /* Create the semantics */
        std::vector<triton::ast::SharedAbstractNode> pck;
        pck.reserve(dst.getSize() / triton::size::qword);

        for (triton::uint32 index = 0; index < dst.getSize() / triton::size::qword; index++) {
          uint32 high = (dst.getBitSize() - 1) - (index * triton::bitsize::qword);
          uint32 low  = (dst.getBitSize() - triton::bitsize::qword) - (index * triton::bitsize::qword);
          pck.push_back(this->astCtxt->bvsub(
                         this->astCtxt->extract(high, low, op1),
                         this->astCtxt->extract(high, low, op2))
                       );
        }

        auto node = this->astCtxt->concat(pck);

        /* Create symbolic expression */
        auto expr = this->symbolicEngine->createSymbolicExpression(inst, node, dst, "VPSUBQ operation");

        /* Apply the taint */
        expr->isTainted  = this->taintEngine->taintAssignment(dst, src1);
        expr->isTainted |= this->taintEngine->taintUnion(dst, src2);

        /* Update the symbolic control flow */
        this->controlFlow_s(inst);
      }


      void x86Semantics::vpsubw_s(triton::arch::Instruction& inst) {
        auto& dst = inst.operands[0];
        auto& src1 = inst.operands[1];
        auto& src2 = inst.operands[2];

        /* Create symbolic operands */
        auto op1 = this->symbolicEngine->getOperandAst(inst, src1);
        auto op2 = this->symbolicEngine->getOperandAst(inst, src2);

        /* Create the semantics */
        std::vector<triton::ast::SharedAbstractNode> pck;
        pck.reserve(dst.getSize() / triton::size::word);

        for (triton::uint32 index = 0; index < dst.getSize() / triton::size::word; index++) {
          uint32 high = (dst.getBitSize() - 1) - (index * triton::bitsize::word);
          uint32 low  = (dst.getBitSize() - triton::bitsize::word) - (index * triton::bitsize::word);
          pck.push_back(this->astCtxt->bvsub(
                         this->astCtxt->extract(high, low, op1),
                         this->astCtxt->extract(high, low, op2))
                       );
        }

        auto node = this->astCtxt->concat(pck);

        /* Create symbolic expression */
        auto expr = this->symbolicEngine->createSymbolicExpression(inst, node, dst, "VPSUBW operation");

        /* Apply the taint */
        expr->isTainted  = this->taintEngine->taintAssignment(dst, src1);
        expr->isTainted |= this->taintEngine->taintUnion(dst, src2);

        /* Update the symbolic control flow */
        this->controlFlow_s(inst);
      }


      void x86Semantics::vptest_s(triton::arch::Instruction& inst) {
        auto& src1 = inst.operands[0];
        auto& src2 = inst.operands[1];

        /* Create symbolic operands */
        auto op1 = this->symbolicEngine->getOperandAst(inst, src1);
        auto op2 = this->symbolicEngine->getOperandAst(inst, src2);

        /* Create the semantics */
        auto node1 = this->astCtxt->bvand(op1, op2);
        auto node2 = this->astCtxt->bvand(op1, this->astCtxt->bvnot(op2));

        /* Create symbolic expression */
        auto expr1 = this->symbolicEngine->createSymbolicVolatileExpression(inst, node1, "VPTEST operation");
        auto expr2 = this->symbolicEngine->createSymbolicVolatileExpression(inst, node2, "VPTEST operation");

        /* Spread taint */
        expr1->isTainted = this->taintEngine->isTainted(src1) | this->taintEngine->isTainted(src2);
        expr2->isTainted = this->taintEngine->isTainted(src1) | this->taintEngine->isTainted(src2);

        /* Update symbolic flags */
        this->clearFlag_s(inst, this->architecture->getRegister(ID_REG_X86_AF), "Clears adjust flag");
        this->cfPtest_s(inst, expr2, src1, true);
        this->clearFlag_s(inst, this->architecture->getRegister(ID_REG_X86_OF), "Clears overflow flag");
        this->clearFlag_s(inst, this->architecture->getRegister(ID_REG_X86_PF), "Clears parity flag");
        this->clearFlag_s(inst, this->architecture->getRegister(ID_REG_X86_SF), "Clears sign flag");
        this->zf_s(inst, expr1, src1, true);

        /* Update the symbolic control flow */
        this->controlFlow_s(inst);
      }


      void x86Semantics::vpunpckhbw_s(triton::arch::Instruction& inst) {
        auto& dst = inst.operands[0];
        auto& src1 = inst.operands[1];
        auto& src2 = inst.operands[2];

        /* Create symbolic operands */
        auto op1 = this->symbolicEngine->getOperandAst(inst, src1);
        auto op2 = this->symbolicEngine->getOperandAst(inst, src2);

        /* Create the semantics */
        std::vector<triton::ast::SharedAbstractNode> unpack;
        unpack.reserve(dst.getSize());

        uint32 start_index = dst.getBitSize();
        for (triton::uint32 k = 0; k < dst.getSize() / triton::size::dqword; ++k) {
          start_index -= k * triton::bitsize::dqword;
          for (triton::uint32 i = 0; i < triton::size::dqword / triton::size::word; ++i) {
            uint32 high = (start_index - 1) - (i * triton::bitsize::byte);
            uint32 low = (start_index - triton::bitsize::byte) - (i * triton::bitsize::byte);
            unpack.push_back(this->astCtxt->extract(high, low, op2));
            unpack.push_back(this->astCtxt->extract(high, low, op1));
          }
        }

        auto node = this->astCtxt->concat(unpack);

        /* Create symbolic expression */
        auto expr = this->symbolicEngine->createSymbolicExpression(inst, node, dst, "VPUNPCKHBW operation");

        /* Apply the taint */
        expr->isTainted  = this->taintEngine->taintAssignment(dst, src1);
        expr->isTainted |= this->taintEngine->taintUnion(dst, src2);

        /* Update the symbolic control flow */
        this->controlFlow_s(inst);
      }


      void x86Semantics::vpunpckhdq_s(triton::arch::Instruction& inst)  {
        auto& dst = inst.operands[0];
        auto& src1 = inst.operands[1];
        auto& src2 = inst.operands[2];

        /* Create symbolic operands */
        auto op1 = this->symbolicEngine->getOperandAst(inst, src1);
        auto op2 = this->symbolicEngine->getOperandAst(inst, src2);

        /* Create the semantics */
        std::vector<triton::ast::SharedAbstractNode> unpack;
        unpack.reserve(dst.getSize() / triton::size::dword);

        uint32 start_index = dst.getBitSize();
        for (triton::uint32 k = 0; k < dst.getSize() / triton::size::dqword; ++k) {
          start_index -= k * triton::bitsize::dqword;
          for (triton::uint32 i = 0; i < triton::size::dqword / triton::size::qword; ++i) {
            uint32 high = (start_index - 1) - (i * triton::bitsize::dword);
            uint32 low = (start_index - triton::bitsize::dword) - (i * triton::bitsize::dword);
            unpack.push_back(this->astCtxt->extract(high, low, op2));
            unpack.push_back(this->astCtxt->extract(high, low, op1));
          }
        }

        auto node = this->astCtxt->concat(unpack);

        /* Create symbolic expression */
        auto expr = this->symbolicEngine->createSymbolicExpression(inst, node, dst, "VPUNPCKHDQ operation");

        /* Apply the taint */
        expr->isTainted  = this->taintEngine->taintAssignment(dst, src1);
        expr->isTainted |= this->taintEngine->taintUnion(dst, src2);

        /* Update the symbolic control flow */
        this->controlFlow_s(inst);
      }


      void x86Semantics::vpunpckhqdq_s(triton::arch::Instruction& inst) {
        auto& dst = inst.operands[0];
        auto& src1 = inst.operands[1];
        auto& src2 = inst.operands[2];

        /* Create symbolic operands */
        auto op1 = this->symbolicEngine->getOperandAst(inst, src1);
        auto op2 = this->symbolicEngine->getOperandAst(inst, src2);

        /* Create the semantics */
        std::vector<triton::ast::SharedAbstractNode> unpack;
        unpack.reserve(dst.getSize() / triton::size::qword);

        uint32 start_index = dst.getBitSize();
        for (triton::uint32 k = 0; k < dst.getSize() / triton::size::dqword; ++k) {
          start_index -= k * triton::bitsize::dqword;
          for (triton::uint32 i = 0; i < triton::size::dqword / triton::size::dqword; ++i) {
            uint32 high = (start_index - 1) - (i * triton::bitsize::qword);
            uint32 low = (start_index - triton::bitsize::qword) - (i * triton::bitsize::qword);
            unpack.push_back(this->astCtxt->extract(high, low, op2));
            unpack.push_back(this->astCtxt->extract(high, low, op1));
          }
        }

        auto node = this->astCtxt->concat(unpack);

        /* Create symbolic expression */
        auto expr = this->symbolicEngine->createSymbolicExpression(inst, node, dst, "VPUNPCKHQDQ operation");

        /* Apply the taint */
        expr->isTainted  = this->taintEngine->taintAssignment(dst, src1);
        expr->isTainted |= this->taintEngine->taintUnion(dst, src2);

        /* Update the symbolic control flow */
        this->controlFlow_s(inst);
      }


      void x86Semantics::vpunpckhwd_s(triton::arch::Instruction& inst) {
        auto& dst = inst.operands[0];
        auto& src1 = inst.operands[1];
        auto& src2 = inst.operands[2];

        /* Create symbolic operands */
        auto op1 = this->symbolicEngine->getOperandAst(inst, src1);
        auto op2 = this->symbolicEngine->getOperandAst(inst, src2);

        /* Create the semantics */
        std::vector<triton::ast::SharedAbstractNode> unpack;
        unpack.reserve(dst.getSize() / triton::size::word);

        uint32 start_index = dst.getBitSize();
        for (triton::uint32 k = 0; k < dst.getSize() / triton::size::dqword; ++k) {
          start_index -= k * triton::bitsize::dqword;
          for (triton::uint32 i = 0; i < triton::size::dqword / triton::size::dword; ++i) {
            uint32 high = (start_index - 1) - (i * triton::bitsize::word);
            uint32 low = (start_index - triton::bitsize::word) - (i * triton::bitsize::word);
            unpack.push_back(this->astCtxt->extract(high, low, op2));
            unpack.push_back(this->astCtxt->extract(high, low, op1));
          }
        }

        auto node = this->astCtxt->concat(unpack);

        /* Create symbolic expression */
        auto expr = this->symbolicEngine->createSymbolicExpression(inst, node, dst, "VPUNPCKHWD operation");

        /* Apply the taint */
        expr->isTainted  = this->taintEngine->taintAssignment(dst, src1);
        expr->isTainted |= this->taintEngine->taintUnion(dst, src2);

        /* Update the symbolic control flow */
        this->controlFlow_s(inst);
      }


      void x86Semantics::vpunpcklbw_s(triton::arch::Instruction& inst) {
        auto& dst = inst.operands[0];
        auto& src1 = inst.operands[1];
        auto& src2 = inst.operands[2];

        /* Create symbolic operands */
        auto op1 = this->symbolicEngine->getOperandAst(inst, src1);
        auto op2 = this->symbolicEngine->getOperandAst(inst, src2);

        /* Create the semantics */
        std::vector<triton::ast::SharedAbstractNode> unpack;
        unpack.reserve(dst.getSize());

        uint32 start_index = dst.getBitSize() - triton::bitsize::qword;
        for (triton::uint32 k = 0; k < dst.getSize() / triton::size::dqword; ++k) {
          start_index -= k * triton::bitsize::dqword;
          for (triton::uint32 i = 0; i < triton::size::dqword / triton::size::word; ++i) {
            uint32 high = (start_index - 1) - (i * triton::bitsize::byte);
            uint32 low = (start_index - triton::bitsize::byte) - (i * triton::bitsize::byte);
            unpack.push_back(this->astCtxt->extract(high, low, op2));
            unpack.push_back(this->astCtxt->extract(high, low, op1));
          }
        }

        auto node = this->astCtxt->concat(unpack);

        /* Create symbolic expression */
        auto expr = this->symbolicEngine->createSymbolicExpression(inst, node, dst, "VPUNPCKLBW operation");

        /* Apply the taint */
        expr->isTainted  = this->taintEngine->taintAssignment(dst, src1);
        expr->isTainted |= this->taintEngine->taintUnion(dst, src2);

        /* Update the symbolic control flow */
        this->controlFlow_s(inst);
      }


      void x86Semantics::vpunpckldq_s(triton::arch::Instruction& inst) {
        auto& dst = inst.operands[0];
        auto& src1 = inst.operands[1];
        auto& src2 = inst.operands[2];

        /* Create symbolic operands */
        auto op1 = this->symbolicEngine->getOperandAst(inst, src1);
        auto op2 = this->symbolicEngine->getOperandAst(inst, src2);

        /* Create the semantics */
        std::vector<triton::ast::SharedAbstractNode> unpack;
        unpack.reserve(dst.getSize() / triton::size::dword);

        uint32 start_index = dst.getBitSize() - triton::bitsize::qword;
        for (triton::uint32 k = 0; k < dst.getSize() / triton::size::dqword; ++k) {
          start_index -= k * triton::bitsize::dqword;
          for (triton::uint32 i = 0; i < triton::size::dqword / triton::size::qword; ++i) {
            uint32 high = (start_index - 1) - (i * triton::bitsize::dword);
            uint32 low = (start_index - triton::bitsize::dword) - (i * triton::bitsize::dword);
            unpack.push_back(this->astCtxt->extract(high, low, op2));
            unpack.push_back(this->astCtxt->extract(high, low, op1));
          }
        }

        auto node = this->astCtxt->concat(unpack);

        /* Create symbolic expression */
        auto expr = this->symbolicEngine->createSymbolicExpression(inst, node, dst, "VPUNPCKLDQ operation");

        /* Apply the taint */
        expr->isTainted  = this->taintEngine->taintAssignment(dst, src1);
        expr->isTainted |= this->taintEngine->taintUnion(dst, src2);

        /* Update the symbolic control flow */
        this->controlFlow_s(inst);
      }


      void x86Semantics::vpunpcklqdq_s(triton::arch::Instruction& inst) {
        auto& dst = inst.operands[0];
        auto& src1 = inst.operands[1];
        auto& src2 = inst.operands[2];

        /* Create symbolic operands */
        auto op1 = this->symbolicEngine->getOperandAst(inst, src1);
        auto op2 = this->symbolicEngine->getOperandAst(inst, src2);

        /* Create the semantics */
        std::vector<triton::ast::SharedAbstractNode> unpack;
        unpack.reserve(dst.getSize() / triton::size::qword);

        uint32 start_index = dst.getBitSize() - triton::bitsize::qword;
        for (triton::uint32 k = 0; k < dst.getSize() / triton::size::dqword; ++k) {
          start_index -= k * triton::bitsize::dqword;
          for (triton::uint32 i = 0; i < triton::size::dqword / triton::size::dqword; ++i) {
            uint32 high = (start_index - 1) - (i * triton::bitsize::qword);
            uint32 low = (start_index - triton::bitsize::qword) - (i * triton::bitsize::qword);
            unpack.push_back(this->astCtxt->extract(high, low, op2));
            unpack.push_back(this->astCtxt->extract(high, low, op1));
          }
        }

        auto node = this->astCtxt->concat(unpack);

        /* Create symbolic expression */
        auto expr = this->symbolicEngine->createSymbolicExpression(inst, node, dst, "VPUNPCKLQDQ operation");

        /* Apply the taint */
        expr->isTainted  = this->taintEngine->taintAssignment(dst, src1);
        expr->isTainted |= this->taintEngine->taintUnion(dst, src2);

        /* Update the symbolic control flow */
        this->controlFlow_s(inst);
      }


      void x86Semantics::vpunpcklwd_s(triton::arch::Instruction& inst) {
        auto& dst = inst.operands[0];
        auto& src1 = inst.operands[1];
        auto& src2 = inst.operands[2];

        /* Create symbolic operands */
        auto op1 = this->symbolicEngine->getOperandAst(inst, src1);
        auto op2 = this->symbolicEngine->getOperandAst(inst, src2);

        /* Create the semantics */
        std::vector<triton::ast::SharedAbstractNode> unpack;
        unpack.reserve(dst.getSize() / triton::size::word);

        uint32 start_index = dst.getBitSize() - triton::bitsize::qword;
        for (triton::uint32 k = 0; k < dst.getSize() / triton::size::dqword; ++k) {
          start_index -= k * triton::bitsize::dqword;
          for (triton::uint32 i = 0; i < triton::size::dqword / triton::size::dword; ++i) {
            uint32 high = (start_index - 1) - (i * triton::bitsize::word);
            uint32 low = (start_index - triton::bitsize::word) - (i * triton::bitsize::word);
            unpack.push_back(this->astCtxt->extract(high, low, op2));
            unpack.push_back(this->astCtxt->extract(high, low, op1));
          }
        }

        auto node = this->astCtxt->concat(unpack);

        /* Create symbolic expression */
        auto expr = this->symbolicEngine->createSymbolicExpression(inst, node, dst, "VPUNPCKLWD operation");

        /* Apply the taint */
        expr->isTainted  = this->taintEngine->taintAssignment(dst, src1);
        expr->isTainted |= this->taintEngine->taintUnion(dst, src2);

        /* Update the symbolic control flow */
        this->controlFlow_s(inst);
      }


      void x86Semantics::vpxor_s(triton::arch::Instruction& inst) {
        auto& dst  = inst.operands[0];
        auto& src1 = inst.operands[1];
        auto& src2 = inst.operands[2];

        /* Create symbolic operands */
        auto op2 = this->symbolicEngine->getOperandAst(inst, src1);
        auto op3 = this->symbolicEngine->getOperandAst(inst, src2);

        /* Create the semantics */
        auto node = this->astCtxt->bvxor(op2, op3);

        /* Create symbolic expression */
        auto expr = this->symbolicEngine->createSymbolicExpression(inst, node, dst, "VPXOR operation");

        /* Spread taint */
        expr->isTainted  = this->taintEngine->taintAssignment(dst, src1);
        expr->isTainted |= this->taintEngine->taintUnion(dst, src2);

        /* Update the symbolic control flow */
        this->controlFlow_s(inst);
      }


      void x86Semantics::vxorps_s(triton::arch::Instruction& inst) {
        auto& dst = inst.operands[0];
        auto& src1 = inst.operands[1];
        auto& src2 = inst.operands[2];

        /* Create symbolic operands */
        auto op1 = this->symbolicEngine->getOperandAst(inst, src1);
        auto op2 = this->symbolicEngine->getOperandAst(inst, src2);

        /* Create the semantics */
        auto node = this->astCtxt->bvxor(op1, op2);

        /* Create symbolic expression */
        auto expr = this->symbolicEngine->createSymbolicExpression(inst, node, dst, "VXORPS operation");

        /* Apply the taint */
        expr->isTainted  = this->taintEngine->taintAssignment(dst, src1);
        expr->isTainted |= this->taintEngine->taintUnion(dst, src2);

        /* Update the symbolic control flow */
        this->controlFlow_s(inst);
      }


      void x86Semantics::vzeroall_s(triton::arch::Instruction& inst) {
        /* ZMM0-15 in 64-bit mode, YMM0-7 otherwise */
        auto is64bits = this->architecture->getArchitecture() == triton::arch::architecture_e::ARCH_X86_64;
        auto first    = is64bits ? ID_REG_X86_ZMM0 : ID_REG_X86_YMM0;
        auto count    = is64bits ? 16u : 8u;

        for (triton::uint32 i = 0; i < count; i++) {
          auto dst  = triton::arch::OperandWrapper(this->architecture->getRegister(static_cast<triton::arch::register_e>(first + i)));
          auto node = this->astCtxt->bv(0, dst.getBitSize());
          this->symbolicEngine->createSymbolicExpression(inst, node, dst, "VZEROALL operation");
          this->taintEngine->setTaint(dst, false);
        }

        /* Update the symbolic control flow */
        this->controlFlow_s(inst);
      }


      void x86Semantics::vzeroupper_s(triton::arch::Instruction& inst) {
        /* ZMM0-15 in 64-bit mode, YMM0-7 otherwise */
        auto is64bits = this->architecture->getArchitecture() == triton::arch::architecture_e::ARCH_X86_64;
        auto first    = is64bits ? ID_REG_X86_ZMM0 : ID_REG_X86_YMM0;
        auto count    = is64bits ? 16u : 8u;

        for (triton::uint32 i = 0; i < count; i++) {
          auto dst  = triton::arch::OperandWrapper(this->architecture->getRegister(static_cast<triton::arch::register_e>(first + i)));
          auto op   = this->symbolicEngine->getOperandAst(inst, dst);
          auto node = this->astCtxt->zx(dst.getBitSize() - 128, this->astCtxt->extract(127, 0, op));
          auto expr = this->symbolicEngine->createSymbolicExpression(inst, node, dst, "VZEROUPPER operation");
          expr->isTainted = this->taintEngine->isTainted(dst);
        }

        /* Update the symbolic control flow */
        this->controlFlow_s(inst);
      }


      void x86Semantics::wait_s(triton::arch::Instruction& inst) {
        /* Update the symbolic control flow */
        this->controlFlow_s(inst);
      }


      void x86Semantics::wbinvd_s(triton::arch::Instruction& inst) {
        /* Update the symbolic control flow */
        this->controlFlow_s(inst);
      }


      void x86Semantics::xadd_s(triton::arch::Instruction& inst) {
        auto& dst  = inst.operands[0];
        auto& src  = inst.operands[1];
        bool  dstT = this->taintEngine->isTainted(dst);

        /* Create symbolic operands */
        auto op1 = this->symbolicEngine->getOperandAst(inst, dst);
        auto op2 = this->symbolicEngine->getOperandAst(inst, src);

        /* Create the semantics */
        auto node = this->astCtxt->bvadd(op1, op2);

        /* Create symbolic expression */
        auto expr1 = this->symbolicEngine->createSymbolicExpression(inst, op1, src, "XADD operation");
        auto expr2 = this->symbolicEngine->createSymbolicExpression(inst, node, dst, "XADD operation");

        /* Spread taint */
        expr2->isTainted = this->taintEngine->taintUnion(dst, src);
        expr1->isTainted = this->taintEngine->setTaint(src, dstT);

        /* Update symbolic flags */
        this->af_s(inst, expr2, dst, op1, op2);
        this->cfAdd_s(inst, expr2, dst, op1, op2);
        this->ofAdd_s(inst, expr2, dst, op1, op2);
        this->pf_s(inst, expr2, dst);
        this->sf_s(inst, expr2, dst);
        this->zf_s(inst, expr2, dst);

        /* Update the symbolic control flow */
        this->controlFlow_s(inst);
      }


      void x86Semantics::xchg_s(triton::arch::Instruction& inst) {
        auto& dst  = inst.operands[0];
        auto& src  = inst.operands[1];
        bool  dstT = this->taintEngine->isTainted(dst);
        bool  srcT = this->taintEngine->isTainted(src);

        /* Create symbolic operands */
        auto op1 = this->symbolicEngine->getOperandAst(inst, dst);
        auto op2 = this->symbolicEngine->getOperandAst(inst, src);

        /* Create the semantics */
        auto node1 = op2;
        auto node2 = op1;

        /* Create symbolic expression */
        auto expr1 = this->symbolicEngine->createSymbolicExpression(inst, node1, dst, "XCHG operation");
        auto expr2 = this->symbolicEngine->createSymbolicExpression(inst, node2, src, "XCHG operation");

        /* Spread taint */
        expr1->isTainted = this->taintEngine->setTaint(dst, srcT);
        expr2->isTainted = this->taintEngine->setTaint(src, dstT);

        /* Update the symbolic control flow */
        this->controlFlow_s(inst);
      }


      void x86Semantics::xor_s(triton::arch::Instruction& inst) {
        auto& dst = inst.operands[0];
        auto& src = inst.operands[1];

        /* Create symbolic operands */
        auto op1 = this->symbolicEngine->getOperandAst(inst, dst);
        auto op2 = this->symbolicEngine->getOperandAst(inst, src);

        /* Create the semantics */
        auto node = this->astCtxt->bvxor(op1, op2);

        /* Create symbolic expression */
        auto expr = this->symbolicEngine->createSymbolicExpression(inst, node, dst, "XOR operation");

        /* Spread taint */
        /* clear taint if the registers are the same */
        if (dst.getType() == OP_REG && src.getRegister() == dst.getRegister())
          this->taintEngine->setTaint(src, false);
        else
          expr->isTainted = this->taintEngine->taintUnion(dst, src);

        /* Update symbolic flags */
        this->undefined_s(inst, this->architecture->getRegister(ID_REG_X86_AF));
        this->clearFlag_s(inst, this->architecture->getRegister(ID_REG_X86_CF), "Clears carry flag");
        this->clearFlag_s(inst, this->architecture->getRegister(ID_REG_X86_OF), "Clears overflow flag");
        this->pf_s(inst, expr, dst);
        this->sf_s(inst, expr, dst);
        this->zf_s(inst, expr, dst);

        /* Update the symbolic control flow */
        this->controlFlow_s(inst);
      }


      void x86Semantics::xorpd_s(triton::arch::Instruction& inst) {
        auto& dst = inst.operands[0];
        auto& src = inst.operands[1];

        /* Create symbolic operands */
        auto op1 = this->symbolicEngine->getOperandAst(inst, dst);
        auto op2 = this->symbolicEngine->getOperandAst(inst, src);

        /* Create the semantics */
        auto node = this->astCtxt->bvxor(op1, op2);

        /* Create symbolic expression */
        auto expr = this->symbolicEngine->createSymbolicExpression(inst, node, dst, "XORPD operation");

        /* Spread taint */
        expr->isTainted = this->taintEngine->taintUnion(dst, src);

        /* Update the symbolic control flow */
        this->controlFlow_s(inst);
      }


      void x86Semantics::xorps_s(triton::arch::Instruction& inst) {
        auto& dst = inst.operands[0];
        auto& src = inst.operands[1];

        /* Create symbolic operands */
        auto op1 = this->symbolicEngine->getOperandAst(inst, dst);
        auto op2 = this->symbolicEngine->getOperandAst(inst, src);

        /* Create the semantics */
        auto node = this->astCtxt->bvxor(op1, op2);

        /* Create symbolic expression */
        auto expr = this->symbolicEngine->createSymbolicExpression(inst, node, dst, "XORPS operation");

        /* Spread taint */
        expr->isTainted = this->taintEngine->taintUnion(dst, src);

        /* Update the symbolic control flow */
        this->controlFlow_s(inst);
      }

    }; /* x86 namespace */
  }; /* arch namespace */
}; /* triton namespace */
