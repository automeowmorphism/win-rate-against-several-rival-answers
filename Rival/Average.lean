module

public import Rival.Defs

/-!
# Averages over policies
-/

@[expose] public section

namespace AnswerRates

variable {Y : Type} [Fintype Y] {k l : ℕ}

theorem sum_toReal {α : Type*} [Fintype α] (p : PMF α) : ∑ a, (p a).toReal = 1 := by
  rw [← ENNReal.toReal_sum fun a _ ↦ p.apply_ne_top a, ← tsum_fintype (L := .unconditional _),
    p.tsum_coe, ENNReal.toReal_one]

omit [Fintype Y] in
theorem IsIndependentDraws.toReal {p : PMF Y} {π : Policy Y k} (h : IsIndependentDraws p π)
    (s : Fin k → Y) : (π s).toReal = ∏ i, (p (s i)).toReal := by
  rw [h s, ENNReal.toReal_prod]

/-- An average of numbers that are at most c is at most c. -/
theorem average_le (π : Policy Y k) (σ : Policy Y l) (f : (Fin k → Y) → (Fin l → Y) → ℝ) (c : ℝ)
    (h : ∀ s t, f s t ≤ c) : ∑ s, ∑ t, (π s).toReal * (σ t).toReal * f s t ≤ c := by
  calc _ ≤ ∑ s, ∑ t, (π s).toReal * (σ t).toReal * c := by
        gcongr with s _ t _
        exact h s t
    _ = c := by simp_rw [← Finset.sum_mul, ← Finset.mul_sum, sum_toReal, mul_one, sum_toReal, one_mul]

/-- An average of numbers that are at least c is at least c. -/
theorem le_average (π : Policy Y k) (σ : Policy Y l) (f : (Fin k → Y) → (Fin l → Y) → ℝ) (c : ℝ)
    (h : ∀ s t, c ≤ f s t) : c ≤ ∑ s, ∑ t, (π s).toReal * (σ t).toReal * f s t := by
  have := average_le π σ (fun s t ↦ -f s t) (-c) fun s t ↦ neg_le_neg (h s t)
  simp only [mul_neg, Finset.sum_neg_distrib] at this
  linarith

end AnswerRates
