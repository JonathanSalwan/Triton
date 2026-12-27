#!/usr/bin/env python3
# coding: utf-8
"""Test what the scalar SSE moves leave in the upper bits of the XMM destination."""

import unittest

from triton import ARCH, Instruction, MemoryAccess, TritonContext


DST = 0x1111111122222222_3333333344444444
SRC = 0x5555555566666666_7777777788888888
LOW32 = (1 << 32) - 1
LOW64 = (1 << 64) - 1
ADDRESS = 0x2000

# code, whether the source is memory, expected xmm0
FORMS = [
    (b"\xf2\x0f\x10\x00", True, SRC & LOW64),                             # movsd xmm0, qword ptr [rax]
    (b"\xf2\x0f\x10\xc1", False, DST & ~LOW64 | SRC & LOW64),             # movsd xmm0, xmm1
    (b"\xf3\x0f\x7e\x00", True, SRC & LOW64),                             # movq xmm0, qword ptr [rax]
    (b"\xf3\x0f\x7e\xc1", False, SRC & LOW64),                            # movq xmm0, xmm1
    (b"\x66\x0f\xd6\xc8", False, SRC & LOW64),                            # movq xmm0, xmm1 (store form)
    (b"\xf3\x0f\x10\x00", True, SRC & LOW32),                             # movss xmm0, dword ptr [rax]
    (b"\xf3\x0f\x10\xc1", False, DST & ~LOW32 | SRC & LOW32),             # movss xmm0, xmm1
]


class TestX86SSEMoveUpper(unittest.TestCase):

    def context(self, arch):
        ctx = TritonContext(arch)
        ctx.setConcreteRegisterValue(ctx.registers.rax if arch == ARCH.X86_64 else ctx.registers.eax, ADDRESS)
        ctx.setConcreteRegisterValue(ctx.registers.xmm0, DST)
        ctx.setConcreteRegisterValue(ctx.registers.xmm1, SRC)
        ctx.setConcreteMemoryValue(MemoryAccess(ADDRESS, 16), SRC)
        return ctx

    def test_values(self):
        for arch in (ARCH.X86, ARCH.X86_64):
            for code, _, expected in FORMS:
                with self.subTest(arch=arch, code=code.hex()):
                    ctx = self.context(arch)
                    ctx.processing(Instruction(0x1000, code))
                    self.assertEqual(ctx.getConcreteRegisterValue(ctx.registers.xmm0), expected)

    def test_symbolic_source(self):
        for code, memory, expected in FORMS:
            with self.subTest(code=code.hex()):
                ctx = self.context(ARCH.X86_64)
                if memory:
                    ctx.symbolizeMemory(MemoryAccess(ADDRESS, 16))
                else:
                    ctx.symbolizeRegister(ctx.registers.xmm1)
                ctx.processing(Instruction(0x1000, code))
                self.assertTrue(ctx.isRegisterSymbolized(ctx.registers.xmm0))
                self.assertEqual(ctx.getRegisterAst(ctx.registers.xmm0).evaluate(), expected)

    def test_store(self):
        for code in (b"\xf2\x0f\x11\x08", b"\x66\x0f\xd6\x08"):  # movsd/movq qword ptr [rax], xmm1
            with self.subTest(code=code.hex()):
                ctx = self.context(ARCH.X86_64)
                ctx.setConcreteMemoryValue(MemoryAccess(ADDRESS, 16), DST)
                ctx.processing(Instruction(0x1000, code))
                self.assertEqual(ctx.getConcreteMemoryValue(MemoryAccess(ADDRESS, 16)), DST & ~LOW64 | SRC & LOW64)


if __name__ == "__main__":
    unittest.main()
