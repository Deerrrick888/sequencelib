
import Mathlib
import Sequencelib.Meta

namespace Sequence


@[OEIS := A343175, offset := 0]
def A343175ClosedForm : ℕ → ℕ
  | 0 => 2
  | k + 1 => 2 ^ (2 * k + 1) + 2 ^ (k + 1) + 1

end Sequence

lemma A343175ClosedForm_zero : Sequence.A343175ClosedForm 0 = 2 := rfl

lemma A343175ClosedForm_one : Sequence.A343175ClosedForm 1 = 5 := rfl

lemma A343175ClosedForm_two : Sequence.A343175ClosedForm 2 = 13 := rfl

lemma A343175ClosedForm_three : Sequence.A343175ClosedForm 3 = 41 := rfl


lemma A343175ClosedForm_of_pos (n : ℕ) (hn : 0 < n) :
    Sequence.A343175ClosedForm n = 2 ^ (2 * n - 1) + 2 ^ n + 1 := by
  cases n with
  | zero => omega
  | succ k =>
    change 2 ^ (2 * k + 1) + 2 ^ (k + 1) + 1 =
      2 ^ (2 * (k + 1) - 1) + 2 ^ (k + 1) + 1
    have h : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
    rw [h]
