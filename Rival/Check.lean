module
public import Rival.Defs
namespace AnswerRates
open MeasureTheory ProbabilityTheory
example : anyRate 2 2 = 1/2 := by norm_num [anyRate]
example : independentRate 2 2 = 5/12 := by norm_num [independentRate]
example : anyRate 3 2 = 7/12 := by norm_num [anyRate]
example : independentRate 3 2 = 17/32 := by norm_num [independentRate]
example : anyRate 1 2 = 1/4 ∧ independentRate 1 2 = 1/4 := by norm_num [anyRate, independentRate]
/-- One answer alone is always independent. -/
example (Y : Type) [Fintype Y] (π : Policy Y 1) : π ∈ IndependentPolicy Y 1 := by
  refine ⟨π.map (fun s ↦ s 0), fun s ↦ ?_⟩
  rw [Fin.prod_univ_one, PMF.map_apply, tsum_eq_single s]
  · simp
  · intro t ht
    rw [ite_eq_right]
    intro h
    exact ht (funext fun i ↦ by rw [Subsingleton.elim i 0]; exact h.symm)
/-- If all utilities are zero, all comparisons are ties, and we always win. -/
example (P : Population) (h : ∀ y ω, P.utility y ω = Measure.dirac 0) {k l : ℕ} [NeZero k]
    [NeZero l] (ω : P.Ω) (s : Fin k → P.Y) (t : Fin l → P.Y) : winGiven P ω s t = 1 := by
  have : (Measure.pi fun i : Fin k ⊕ Fin l ↦ P.utility (Sum.elim s t i) ω)
      = Measure.dirac (fun _ ↦ 0) := by
    simp only [h]
    refine Measure.pi_eq fun A hA ↦ ?_
    rw [Measure.dirac_apply' _ (MeasurableSet.univ_pi hA)]
    simp only [Measure.dirac_apply' _ (hA _)]
    rw [← Set.indicator_pi_one_apply, Finset.coe_univ]
  simp only [winGiven]
  rw [this, Measure.dirac_apply_of_mem]
  · rfl
  · exact ⟨0, fun _ ↦ le_rfl⟩
end AnswerRates
