import Mathlib
import Sequencelib.Meta

/-!
# Closed form for OEIS A343176

The sequence starts at 3. At a positive index `k + 1`, the exponent
`n - 1` is `k`. See [OEIS A343176](https://oeis.org/A343176).
-/

namespace Sequence

/-- A343176, defined at zero and at each successor index. -/
@[OEIS := A343176, offset := 0, maxIndex := 100, derive := true]
def A343176ClosedForm : ℕ → ℕ
  | 0 => 3
  | k + 1 => 2 ^ (2 * (k + 1)) + 3 * 2 ^ k + 1

/-- The OEIS formula at every positive index. -/
theorem A343176ClosedForm_of_pos (n : ℕ) (hn : 0 < n) :
    A343176ClosedForm n = 2 ^ (2 * n) + 3 * 2 ^ (n - 1) + 1 := by
  cases n with
  | zero => omega
  | succ k => rfl

end Sequence
