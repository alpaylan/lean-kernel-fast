import KernelFast

/-! `decide_fast` proves true goals and refutes false ones. -/

-- powers and logarithms, far past what unary recursion allows
example : (3 : UInt8) ^ (2 ^ 200 + 1) = 3 := by decide_fast
example : (7 : UInt64) ^ (2 ^ 64) = 1 := by decide_fast
example : (5#256) ^ (2 ^ 300 + 7) = 5#256 ^ 7 := by decide_fast
example : ¬ ((3 : UInt8) ^ (2 ^ 200 + 1) = 4) := by decide_fast
example : Nat.log2 (2 ^ 100000 + 12345) = 100000 := by decide_fast
example : Nat.log2 0 = 0 := by decide_fast

-- arrays
example : #[1, 2, 3, 4, 5].reverse = #[5, 4, 3, 2, 1] := by decide_fast
example : (#[1, 2] ++ #[3]).take 2 = #[1, 2] := by decide_fast
example : #[1, 2, 3].zip #["a", "b"] = #[(1, "a"), (2, "b")] := by decide_fast
example : (#[3, 1, 2].map (· * 2)).filter (· > 2) = #[6, 4] := by decide_fast
example : (Array.ofFn (n := 4) fun i => i.val * i.val) = #[0, 1, 4, 9] := by decide_fast
-- Limit: `List.mergeSort` uses well-founded recursion, which the kernel cannot unfold, so
-- `#[3, 1, 2].mergeSort = #[1, 2, 3]` is out of reach with or without the rewrite.
example : (#[1, 2, 3].push 4).pop = #[1, 2, 3] := by decide_fast
example : ¬ (#[1, 2, 3].reverse = #[1, 2, 3]) := by decide_fast
example : (Array.range 300).reverse.reverse = Array.range 300 := by decide_fast

-- byte arrays and strings
example : (ByteArray.mk #[1, 2, 3]).toList = [1, 2, 3] := by decide_fast
example : "HeLLo λ".toLower = "hello λ" := by decide_fast
example : ", ".intercalate ["a", "b", "c"] = "a, b, c" := by decide_fast
example : String.join ["ab", "", "c"] = "abc" := by decide_fast
example : ("ab" ++ "λ€").push '!' = "abλ€!" := by decide_fast
example : ¬ ("ab" ++ "c" = "abd") := by decide_fast
