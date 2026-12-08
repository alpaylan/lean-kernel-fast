module

public meta import Lean

@[expose] public meta section

/-- Equations `f x = fFast x` where `fFast` is cheap for the kernel to evaluate. `decide_fast`
rewrites with them before handing the goal to the kernel. -/
register_simp_attr kernel_fast

end
