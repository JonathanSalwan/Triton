#!/usr/bin/env python3
# coding: utf-8
"""Test the count of the x86 packed shifts. The expected values were recorded on a CPU."""

import unittest

from triton import ARCH, Instruction, TritonContext


VALUE = 0x80017ffe89abcdef01234567fedcba98f00f0ff0800000017fffffffc3a55a3c

# The count is the low quadword of its operand. The last one has a bit above it, which the CPU ignores.
COUNTS = (0x3, 0x10003, 0x100000003, 0x8000000000000003, 0x10000000000000003)

# Disassembly, opcode, destination, result for each count
VECTORS = [
    ("psrlw xmm0, xmm1", "660fd1c1", "xmm0", (
        0x1e0101fe100000000fff1fff18740b47,
        0x0,
        0x0,
        0x0,
        0x1e0101fe100000000fff1fff18740b47,
    )),
    ("psrlw xmm0, [rdx]", "660fd102", "xmm0", (
        0x1e0101fe100000000fff1fff18740b47,
        0x0,
        0x0,
        0x0,
        0x1e0101fe100000000fff1fff18740b47,
    )),
    ("psrlw mm0, mm1", "0fd1c1", "mm0", (
        0xfff1fff18740b47,
        0x0,
        0x0,
        0x0,
        0xfff1fff18740b47,
    )),
    ("psrld xmm0, xmm1", "660fd2c1", "xmm0", (
        0x1e01e1fe100000000fffffff1874ab47,
        0x0,
        0x0,
        0x0,
        0x1e01e1fe100000000fffffff1874ab47,
    )),
    ("psrld xmm0, [rdx]", "660fd202", "xmm0", (
        0x1e01e1fe100000000fffffff1874ab47,
        0x0,
        0x0,
        0x0,
        0x1e01e1fe100000000fffffff1874ab47,
    )),
    ("psrld mm0, mm1", "0fd2c1", "mm0", (
        0xfffffff1874ab47,
        0x0,
        0x0,
        0x0,
        0xfffffff1874ab47,
    )),
    ("psraw xmm0, xmm1", "660fe1c1", "xmm0", (
        0xfe0101fef00000000ffffffff8740b47,
        0xffff0000ffff00000000ffffffff0000,
        0xffff0000ffff00000000ffffffff0000,
        0xffff0000ffff00000000ffffffff0000,
        0xfe0101fef00000000ffffffff8740b47,
    )),
    ("psraw xmm0, [rdx]", "660fe102", "xmm0", (
        0xfe0101fef00000000ffffffff8740b47,
        0xffff0000ffff00000000ffffffff0000,
        0xffff0000ffff00000000ffffffff0000,
        0xffff0000ffff00000000ffffffff0000,
        0xfe0101fef00000000ffffffff8740b47,
    )),
    ("psraw mm0, mm1", "0fe1c1", "mm0", (
        0xffffffff8740b47,
        0xffffffff0000,
        0xffffffff0000,
        0xffffffff0000,
        0xffffffff8740b47,
    )),
    ("psrad xmm0, xmm1", "660fe2c1", "xmm0", (
        0xfe01e1fef00000000ffffffff874ab47,
        0xffffffffffffffff00000000ffffffff,
        0xffffffffffffffff00000000ffffffff,
        0xffffffffffffffff00000000ffffffff,
        0xfe01e1fef00000000ffffffff874ab47,
    )),
    ("psrad xmm0, [rdx]", "660fe202", "xmm0", (
        0xfe01e1fef00000000ffffffff874ab47,
        0xffffffffffffffff00000000ffffffff,
        0xffffffffffffffff00000000ffffffff,
        0xffffffffffffffff00000000ffffffff,
        0xfe01e1fef00000000ffffffff874ab47,
    )),
    ("psrad mm0, mm1", "0fe2c1", "mm0", (
        0xffffffff874ab47,
        0xffffffff,
        0xffffffff,
        0xffffffff,
        0xffffffff874ab47,
    )),
    ("psllw xmm0, xmm1", "660ff1c1", "xmm0", (
        0x80787f8000000008fff8fff81d28d1e0,
        0x0,
        0x0,
        0x0,
        0x80787f8000000008fff8fff81d28d1e0,
    )),
    ("psllw xmm0, [rdx]", "660ff102", "xmm0", (
        0x80787f8000000008fff8fff81d28d1e0,
        0x0,
        0x0,
        0x0,
        0x80787f8000000008fff8fff81d28d1e0,
    )),
    ("psllw mm0, mm1", "0ff1c1", "mm0", (
        0xfff8fff81d28d1e0,
        0x0,
        0x0,
        0x0,
        0xfff8fff81d28d1e0,
    )),
    ("pslld xmm0, xmm1", "660ff2c1", "xmm0", (
        0x80787f8000000008fffffff81d2ad1e0,
        0x0,
        0x0,
        0x0,
        0x80787f8000000008fffffff81d2ad1e0,
    )),
    ("pslld xmm0, [rdx]", "660ff202", "xmm0", (
        0x80787f8000000008fffffff81d2ad1e0,
        0x0,
        0x0,
        0x0,
        0x80787f8000000008fffffff81d2ad1e0,
    )),
    ("pslld mm0, mm1", "0ff2c1", "mm0", (
        0xfffffff81d2ad1e0,
        0x0,
        0x0,
        0x0,
        0xfffffff81d2ad1e0,
    )),
    ("vpsrlw ymm0, ymm2, xmm1", "c5edd1c1", "ymm0", (
        0x10000fff113519bd002408ac1fdb17531e0101fe100000000fff1fff18740b47,
        0x0,
        0x0,
        0x0,
        0x10000fff113519bd002408ac1fdb17531e0101fe100000000fff1fff18740b47,
    )),
    ("vpsraw ymm0, ymm2, xmm1", "c5ede1c1", "ymm0", (
        0xf0000ffff135f9bd002408acffdbf753fe0101fef00000000ffffffff8740b47,
        0xffff0000ffffffff00000000ffffffffffff0000ffff00000000ffffffff0000,
        0xffff0000ffffffff00000000ffffffffffff0000ffff00000000ffffffff0000,
        0xffff0000ffffffff00000000ffffffffffff0000ffff00000000ffffffff0000,
        0xf0000ffff135f9bd002408acffdbf753fe0101fef00000000ffffffff8740b47,
    )),
    ("vpsrad ymm0, ymm2, xmm1", "c5ede2c1", "ymm0", (
        0xf0002ffff13579bd002468acffdb9753fe01e1fef00000000ffffffff874ab47,
        0xffffffffffffffff00000000ffffffffffffffffffffffff00000000ffffffff,
        0xffffffffffffffff00000000ffffffffffffffffffffffff00000000ffffffff,
        0xffffffffffffffff00000000ffffffffffffffffffffffff00000000ffffffff,
        0xf0002ffff13579bd002468acffdb9753fe01e1fef00000000ffffffff874ab47,
    )),
    ("vpsllw ymm0, ymm2, xmm1", "c5edf1c1", "ymm0", (
        0x8fff04d586f7809182b38f6e0d4c080787f8000000008fff8fff81d28d1e0,
        0x0,
        0x0,
        0x0,
        0x8fff04d586f7809182b38f6e0d4c080787f8000000008fff8fff81d28d1e0,
    )),
]


class TestX86PackedShiftCount(unittest.TestCase):

    def run_vector(self, code, dst, count, symbolic):
        ctx = TritonContext(ARCH.X86_64)
        ctx.setConcreteRegisterValue(ctx.registers.ymm0, VALUE)
        ctx.setConcreteRegisterValue(ctx.registers.ymm2, VALUE)
        ctx.setConcreteRegisterValue(ctx.registers.mm0, VALUE & 0xffffffffffffffff)
        ctx.setConcreteRegisterValue(ctx.registers.rdx, 0x5000)
        ctx.setConcreteMemoryAreaValue(0x5000, count.to_bytes(16, "little"))
        ctx.setConcreteRegisterValue(ctx.registers.xmm1, count)
        ctx.setConcreteRegisterValue(ctx.registers.mm1, count & 0xffffffffffffffff)
        if symbolic:
            ctx.symbolizeRegister(ctx.registers.xmm1)
            ctx.symbolizeRegister(ctx.registers.mm1)
        self.assertEqual(ctx.processing(Instruction(0x1000, bytes.fromhex(code))), 0)
        return ctx, getattr(ctx.registers, dst)

    def test_value(self):
        """The concrete result is the one of the CPU."""
        for text, code, dst, results in VECTORS:
            for count, expected in zip(COUNTS, results):
                for symbolic in (False, True):
                    with self.subTest(inst=text, count=hex(count), symbolic=symbolic):
                        ctx, reg = self.run_vector(code, dst, count, symbolic)
                        self.assertEqual(ctx.getConcreteRegisterValue(reg), expected)

    def test_formula(self):
        """The solver gets the same result from the expression."""
        for text, code, dst, results in VECTORS:
            for count, expected in zip(COUNTS, results):
                with self.subTest(inst=text, count=hex(count)):
                    ctx, reg = self.run_vector(code, dst, count, False)
                    node = ctx.getAstContext().unroll(ctx.getRegisterAst(reg))
                    self.assertEqual(ctx.evaluateAstViaSolver(node), expected)


if __name__ == "__main__":
    unittest.main()
