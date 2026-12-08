module

import KernelFast

/-! `decide_fast` from a `module` file. In modules the kernel sees only exposed definitions, and
plain `decide +kernel` gets stuck on some of these goals: `Array.ofFn` and `Vector.ofFn` on
v4.34.1 and earlier, `String.toUTF8` on v4.35.0 and earlier, `String.toUpper` and `toLower` on
every toolchain tested (v4.29.0 to v4.37.0-rc1). -/

namespace KernelFastTest.InModule

public theorem contains : (Array.range 500).contains 499 = true := by decide_fast
public theorem pow : (3 : UInt8) ^ (2 ^ 200 + 1) = 3 := by decide_fast
public theorem ofFn : (Array.ofFn (n := 1024) fun i => i.val).size = 1024 := by decide_fast
public def table : Vector Nat 1024 := Vector.ofFn fun i => i.val * 3 % 1024
public theorem tableLookup : table[1000] = 952 := by unfold table; decide_fast
public theorem toUpper : "HeLLo".toUpper = "HELLO" := by decide_fast
public theorem toLower : "HeLLo".toLower = "hello" := by decide_fast
public theorem toUTF8 : "ab".toUTF8.size = 2 := by decide_fast
public theorem reverse : #[1, 2, 3, 4, 5].reverse = #[5, 4, 3, 2, 1] := by decide_fast

end KernelFastTest.InModule
