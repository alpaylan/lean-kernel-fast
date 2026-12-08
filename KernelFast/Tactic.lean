module

public import KernelFast.Attr

@[expose] public section

/-- `decide +kernel`, after rewriting the goal with the `kernel_fast` equations.

If the rewrite closes the goal, or makes no progress, that is fine. If the rewritten goal does not
decide (say an equation led to a function the kernel cannot unfold), `decide_fast` falls back to
`decide +kernel` on the original goal, so it proves at least what `decide +kernel` proves. -/
macro "decide_fast" : tactic =>
  `(tactic| first
    | ((try simp only [kernel_fast]) <;> decide +kernel)
    | decide +kernel)

end
