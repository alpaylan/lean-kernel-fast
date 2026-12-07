import KernelFast.Attr

/-- `decide +kernel`, after rewriting the goal with the `kernel_fast` equations. If the rewrite
closes the goal, or makes no progress, that is fine. -/
macro "decide_fast" : tactic => `(tactic| ((try simp only [kernel_fast]) <;> decide +kernel))
