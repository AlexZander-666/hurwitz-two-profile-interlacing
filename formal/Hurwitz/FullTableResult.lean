import Hurwitz.FullTableResult32
import Hurwitz.FullTableResult42

/-! Strict interlacing of the original, exactly enumerated matching polynomials. -/

namespace Hurwitz.Dag.FullTable

theorem original_interlaces {b : ℝ} (hb : b ≠ -1) :
    InterlaceAtZero (originalP b) (originalQ b) := by
  rw [originalP_eq, originalQ_eq]
  exact normalized_interlaces hb

theorem original_at_neg_one : originalP (-1) = 0 ∧ originalQ (-1) = 0 := by
  simp [originalP_eq, originalQ_eq]

#print axioms original_interlaces
#print axioms original_at_neg_one

end Hurwitz.Dag.FullTable
