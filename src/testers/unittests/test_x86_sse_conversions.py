#!/usr/bin/env python3
# coding: utf-8
"""Test the x86 conversions between integers, single and double precision values against results of a CPU."""

import struct
import unittest

from triton import ARCH, AST_NODE, EXCEPTION, MODE, Instruction, TritonContext


YMM0 = 0x0123456789ABCDEF_FEDCBA9876543210_0F1E2D3C4B5A6978_8796A5B4C3D2E1F0
YMM2 = 0x1111111122222222_3333333344444444_5555555566666666_7777777788888888
RAX  = 0xDEADBEEFCAFEBABE
MM0  = 0x0102030405060708
LOW64 = (1 << 64) - 1

# (code, destination, MXCSR, source, destination after, MXCSR after), recorded on a CPU. Before the instruction
# ymm0, ymm2, rax and mm0 hold the values above, and ymm1 holds the source (mm1 and rcx its low 64 bits). The MXCSR
# values cover the four rounding modes with DAZ and FTZ, all exceptions masked.
VECTORS = [
    # cvtps2pd xmm0, xmm1
    ("0f5ac1", "ymm0", 0x5fc0, 0x501fcc714effffff80461c7d80802489004af30500000001ffc00001004a98cc, 0x123456789abcdeffedcba9876543210fff80000200000000000000000000000, 0x5fc0),
    ("0f5ac1", "ymm0", 0x7f80, 0xbf000000dce05e8e00c000005a4000007fa61165007fffff000000017f67e9dd, 0x123456789abcdeffedcba987654321036a000000000000047ecfd3ba0000000, 0x7f82),
    ("0f5ac1", "ymm0", 0xdf80, 0x804cdcf680400000808000007fc00000008009d07fffffffffc0000100400000, 0x123456789abcdeffedcba9876543210fff80000200000003800000000000000, 0xdf82),
    ("0f5ac1", "ymm0", 0x9f80, 0xcf000000d5400000803299158000000009817cbb008000007f800000007fffff, 0x123456789abcdeffedcba98765432107ff0000000000000380fffffc0000000, 0x9f82),
    ("0f5ac1", "ymm0", 0x3f80, 0x3effffff007f80ff8a6389949b00002ecb4f2d793fb93065d0ffffff801321bd, 0x123456789abcdeffedcba9876543210c21fffffe0000000b7e321bd00000000, 0x3f82),
    ("0f5ac1", "ymm0", 0x3fc0, 0x807fffff59ffffffc500000a004000007f8162b57fc00000007fffff7f800001, 0x123456789abcdeffedcba987654321000000000000000007ff8000020000000, 0x3fc1),
    ("0f5ac1", "ymm0", 0x9f80, 0x5f0000003d40ff57cb250bff7fffffff3effffff3f8000007fc000007fb589a4, 0x123456789abcdeffedcba98765432107ff80000000000007ffeb13480000000, 0x9f81),
    ("0f5ac1", "ymm0", 0xbf80, 0x0006fc9f4020000000222047007fffff807fffff00129af50000001f5280002d, 0x123456789abcdeffedcba987654321036ef00000000000042500005a0000000, 0xbf82),
    # vcvtps2pd ymm0, xmm1
    ("c5fc5ac1", "ymm0", 0x9f80, 0x4f0000005effffff4effffff5f3bc71c512afe2000ffffff54c00000bc400000, 0x42255fc400000000381fffffe00000004298000000000000bf88000000000000, 0x9f80),
    ("c5fc5ac1", "ymm0", 0x3f80, 0x7f800001804000003ebd5d0600580fdc00800000804000002b7fffffff800007, 0x3810000000000000b8000000000000003d6fffffe0000000fff80000e0000000, 0x3f83),
    ("c5fc5ac1", "ymm0", 0xbf80, 0x927fffff5effffff5effffff5effffff8000031880000431cbfe4247d17fffff, 0xb738c00000000000b740c40000000000c17fc848e0000000c22fffffe0000000, 0xbf82),
    ("c5fc5ac1", "ymm0", 0x1f80, 0x00ffffff0013fe15007fffff4700000052c00000c020000000800000807fffff, 0x4258000000000000c0040000000000003810000000000000b80fffffc0000000, 0x1f82),
    ("c5fc5ac1", "ymm0", 0xdfc0, 0x7f40000000837bbcbf000000458b823e5effffffffbfffff7f7fffffdf00002e, 0x43dfffffe0000000ffffffffe000000047efffffe0000000c3e00005c0000000, 0xdfc1),
    ("c5fc5ac1", "ymm0", 0x1f80, 0x3fc00000ff80000000c00000bb13f7477fa10771808000007f800001008740c9, 0x7ffc20ee20000000b8100000000000007ff80000200000003810e81920000000, 0x1f81),
    ("c5fc5ac1", "ymm0", 0x3f80, 0x00c0000000000000ffc713ce3f0000007f800001bf000000ffbfffff80800000, 0x7ff8000020000000bfe0000000000000ffffffffe0000000b810000000000000, 0x3f81),
    ("c5fc5ac1", "ymm0", 0x9f80, 0xff57d0097f5debad3fc0000000612bfd402000008000000140200000ff4c3298, 0x4004000000000000b6a00000000000004004000000000000c7e9865300000000, 0x9f82),
    # cvtss2sd xmm0, xmm1
    ("f30f5ac1", "ymm0", 0x7f80, 0x4f12aa90802675ce8cb083b2ff4000007fdfbf457f800001dbffffff7f400000, 0x123456789abcdeffedcba98765432100f1e2d3c4b5a697847e8000000000000, 0x7f80),
    ("f30f5ac1", "ymm0", 0x5fc0, 0x0016261fbf0000003f000000de7fffff80c000005f0000003f8000007f8c02f3, 0x123456789abcdeffedcba98765432100f1e2d3c4b5a69787ff9805e60000000, 0x5fc1),
    ("f30f5ac1", "ymm0", 0xdf80, 0x00000000ffbfffff807fffff3f800000ff0fbb9f807fffffffd5d99d801a4885, 0x123456789abcdeffedcba98765432100f1e2d3c4b5a6978b7ea488500000000, 0xdf82),
    ("f30f5ac1", "ymm0", 0xff80, 0x3e0bbf7e00000001d76874ebffc00001c67fffff7f800000ceffffff805d56ea, 0x123456789abcdeffedcba98765432100f1e2d3c4b5a6978b80755ba80000000, 0xff82),
    ("f30f5ac1", "ymm0", 0x7f80, 0x00000001000000008058f305ff2bbe037f800001406000004f0000008052eae9, 0x123456789abcdeffedcba98765432100f1e2d3c4b5a6978b804baba40000000, 0x7f82),
    ("f30f5ac1", "ymm0", 0x5f80, 0xdc7fb3b47f345dfc3cab861effd6b5034f0000007f004bcc8080000080003652, 0x123456789abcdeffedcba98765432100f1e2d3c4b5a6978b77b290000000000, 0x5f82),
    ("f30f5ac1", "ymm0", 0x1f80, 0x8000000100c95b0a3f0000007f7fffffffc00001007efdb83f80000000000001, 0x123456789abcdeffedcba98765432100f1e2d3c4b5a697836a0000000000000, 0x1f82),
    ("f30f5ac1", "ymm0", 0xdf80, 0x00ffffff0040000080663ade9840000047c0df1b00c00000cf000001ffbfffff, 0x123456789abcdeffedcba98765432100f1e2d3c4b5a6978ffffffffe0000000, 0xdf81),
    # vcvtss2sd xmm0, xmm2, xmm1
    ("c5ea5ac1", "ymm0", 0x7f80, 0x00000000ffbfffffff7fffff7f7fffff806748df00000ded7f384724807fffff, 0x5555555566666666b80fffffc0000000, 0x7f82),
    ("c5ea5ac1", "ymm0", 0x5fc0, 0xffbfffff000a389700800000cdf21676ca40000085c000008040000080800000, 0x5555555566666666b810000000000000, 0x5fc0),
    ("c5ea5ac1", "ymm0", 0x1f80, 0x4f000000e5891a0c5f000000ac8261fb7f7fffffff8061973effffff005a3bd0, 0x555555556666666638068ef400000000, 0x1f82),
    ("c5ea5ac1", "ymm0", 0xdf80, 0x00000001007fffffd1c00000807fffff80400000df0c2ae361ffffff80004444, 0x5555555566666666b781110000000000, 0xdf82),
    ("c5ea5ac1", "ymm0", 0x7f80, 0x90fbe263107f1a255379194bffbfffff5effffffff03b49d807fffffffbfffff, 0x5555555566666666ffffffffe0000000, 0x7f81),
    ("c5ea5ac1", "ymm0", 0x3f80, 0x7f1286bb979387a6d697ea4f398002b5800000005f000000ff4000000000000d, 0x555555556666666636da000000000000, 0x3f82),
    ("c5ea5ac1", "ymm0", 0x9f80, 0xff7fffff51ffffffff48373f00400000ff4000003f80000000000000807fffff, 0x5555555566666666b80fffffc0000000, 0x9f82),
    ("c5ea5ac1", "ymm0", 0xbf80, 0xcfffffff53ffffffcf00000000fdc2b04f000000ff7fffff00000001007fffff, 0x5555555566666666380fffffc0000000, 0xbf82),
    # cvtdq2pd xmm0, xmm1
    ("f30fe6c1", "ymm0", 0x9fc0, 0x031c55f89f622c91ffffffcb000000020000000001000003fffffffd03e7ca80, 0x123456789abcdeffedcba9876543210c008000000000000418f3e5400000000, 0x9fc0),
    # vcvtdq2pd ymm0, xmm1
    ("c5fee6c1", "ymm0", 0x5fc0, 0x000000010000077fffffffe80000000000000178ffffff7001000001ffffa53b, 0x4077800000000000c0620000000000004170000010000000c0d6b14000000000, 0x5fc0),
    # cvtpi2pd xmm0, mm1
    ("660f2ac1", "ymm0", 0x7fc0, 0x00000001003a61a7ffffffff7fffffff7fffffc0000000000000024901b6dd29, 0x123456789abcdeffedcba98765432104082480000000000417b6dd290000000, 0x7fc0),
]


def double(value):
    return struct.unpack("<Q", struct.pack("<d", value))[0]


def tree_size(node, limit):
    # Nodes of the tree a node expands to (a reference is a leaf), counted up to the limit
    count, stack = 0, [node]
    while stack and count < limit:
        node = stack.pop()
        count += 1
        if node.getType() != AST_NODE.REFERENCE:
            stack.extend(node.getChildren())
    return count


class TestX86SseConversions(unittest.TestCase):

    def process(self, code, mxcsr, source, mode=None, symbolic=False):
        ctx = TritonContext(ARCH.X86_64)
        if mode is not None:
            ctx.setMode(mode, True)
        ctx.setConcreteRegisterValue(ctx.registers.ymm0, YMM0)
        ctx.setConcreteRegisterValue(ctx.registers.ymm1, source)
        ctx.setConcreteRegisterValue(ctx.registers.ymm2, YMM2)
        ctx.setConcreteRegisterValue(ctx.registers.mm0, MM0)
        ctx.setConcreteRegisterValue(ctx.registers.mm1, source & LOW64)
        ctx.setConcreteRegisterValue(ctx.registers.rax, RAX)
        ctx.setConcreteRegisterValue(ctx.registers.rcx, source & LOW64)
        ctx.setConcreteRegisterValue(ctx.registers.mxcsr, mxcsr)
        if symbolic:
            for reg in (ctx.registers.ymm1, ctx.registers.mm1, ctx.registers.rcx):
                ctx.symbolizeRegister(reg)
        inst = Instruction(0x1000, bytes.fromhex(code))
        self.assertEqual(ctx.processing(inst), EXCEPTION.NO_FAULT, inst)
        return ctx

    def check(self, mode=None, symbolic=False):
        for code, dst, mxcsr, source, expected, flags in VECTORS:
            with self.subTest(code=code, mxcsr=hex(mxcsr), source=hex(source)):
                ctx = self.process(code, mxcsr, source, mode, symbolic)
                self.assertEqual(ctx.getConcreteRegisterValue(getattr(ctx.registers, dst)), expected)
                self.assertEqual(ctx.getConcreteRegisterValue(ctx.registers.mxcsr), flags)
                if symbolic:
                    self.assertEqual(ctx.isRegisterSymbolized(getattr(ctx.registers, dst)), True)

    def test_vectors(self):
        self.check()

    def test_vectors_constant_folding(self):
        self.check(MODE.CONSTANT_FOLDING)

    def test_vectors_symbolic(self):
        self.check(symbolic=True)

    def test_vectors_symbolic_constant_folding(self):
        self.check(MODE.CONSTANT_FOLDING, symbolic=True)

    def test_symbolic_trees_stay_small(self):
        # The values a conversion uses several times are shared through references, so that printing or lifting
        # an expression does not expand an exponential tree
        for code in sorted({vector[0] for vector in VECTORS}):
            with self.subTest(code=code):
                ctx = TritonContext(ARCH.X86_64)
                ctx.setConcreteRegisterValue(ctx.registers.mxcsr, 0x1F80)
                for reg in (ctx.registers.ymm1, ctx.registers.mm1, ctx.registers.rcx):
                    ctx.symbolizeRegister(reg)
                inst = Instruction(0x1000, bytes.fromhex(code))
                self.assertEqual(ctx.processing(inst), EXCEPTION.NO_FAULT)
                for expr in inst.getSymbolicExpressions():
                    self.assertLess(tree_size(expr.getAst(), 10000), 10000)

    def test_vex_zeroes_upper(self):
        ctx = TritonContext(ARCH.X86_64)
        ctx.setConcreteRegisterValue(ctx.registers.zmm0, (1 << 511) | YMM0)
        ctx.setConcreteRegisterValue(ctx.registers.xmm1, 0x3F800000)
        ctx.setConcreteRegisterValue(ctx.registers.mxcsr, 0x1F80)
        ctx.processing(Instruction(0x1000, b"\xc5\xf8\x5a\xc1"))  # vcvtps2pd xmm0, xmm1
        self.assertEqual(ctx.getConcreteRegisterValue(ctx.registers.zmm0), double(1.0))

    def test_legacy_keeps_upper(self):
        ctx = TritonContext(ARCH.X86_64)
        ctx.setConcreteRegisterValue(ctx.registers.zmm0, (1 << 511) | YMM0)
        ctx.setConcreteRegisterValue(ctx.registers.xmm1, 0x3F800000)
        ctx.setConcreteRegisterValue(ctx.registers.mxcsr, 0x1F80)
        ctx.processing(Instruction(0x1000, b"\x0f\x5a\xc1"))  # cvtps2pd xmm0, xmm1
        self.assertEqual(ctx.getConcreteRegisterValue(ctx.registers.zmm0), (1 << 511) | (YMM0 >> 128 << 128) | double(1.0))

    def test_unmasked_exception(self):
        # An exception that MXCSR unmasks would raise #XM: the instruction is not processed
        ctx = TritonContext(ARCH.X86_64)
        ctx.setConcreteRegisterValue(ctx.registers.xmm1, 0x7F800001)  # SNaN
        ctx.setConcreteRegisterValue(ctx.registers.mxcsr, 0x1F00)       # IM clear
        self.assertEqual(ctx.processing(Instruction(0x1000, b"\x0f\x5a\xc1")), EXCEPTION.FAULT_UD)
        self.assertEqual(ctx.getConcreteRegisterValue(ctx.registers.xmm0), 0)
        self.assertEqual(ctx.getConcreteRegisterValue(ctx.registers.mxcsr), 0x1F00)

    def test_solver(self):
        # cvtdq2pd xmm0, xmm1: which integer gives -1234.0, and none gives 0.5
        ctx = TritonContext(ARCH.X86_64)
        ctx.setConcreteRegisterValue(ctx.registers.mxcsr, 0x1F80)
        var = ctx.symbolizeRegister(ctx.registers.xmm1, "x")
        ctx.processing(Instruction(0x1000, b"\xf3\x0f\xe6\xc1"))
        ast = ctx.getAstContext()
        low = ast.extract(63, 0, ctx.getRegisterAst(ctx.registers.xmm0))
        model = ctx.getModel(low == double(-1234.0))
        self.assertEqual(model[var.getId()].getValue() & 0xFFFFFFFF, (-1234) & 0xFFFFFFFF)
        self.assertFalse(ctx.isSat(low == double(0.5)))

    def test_taint(self):
        for tainted in (None, "xmm1", "mxcsr"):
            with self.subTest(tainted=tainted):
                ctx = TritonContext(ARCH.X86_64)
                ctx.setConcreteRegisterValue(ctx.registers.mxcsr, 0x1F80)
                if tainted:
                    ctx.taintRegister(getattr(ctx.registers, tainted))
                ctx.processing(Instruction(0x1000, b"\x0f\x5a\xc1"))  # cvtps2pd xmm0, xmm1
                self.assertEqual(ctx.isRegisterTainted(ctx.registers.xmm0), tainted is not None)
