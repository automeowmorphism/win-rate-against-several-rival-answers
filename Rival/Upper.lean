module

public import Rival.Count

/-!
# The first two rates

The example: l answers and l equally likely users. User i gives every copy of answer i a fresh
uniform score between 0 and 1, and all other answers the score 0.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set

namespace AnswerRates

/-- The uniform law on the interval from 0 to 1. -/
noncomputable def unitLaw : Measure ℝ := volume.restrict (Ioo (0 : ℝ) 1)

instance : IsProbabilityMeasure unitLaw := ⟨by simp [unitLaw]⟩

theorem unitLaw_Iio {m : ℝ} (hm : m ∈ Ioo (0 : ℝ) 1) : unitLaw (Iio m) = ENNReal.ofReal m := by
  rw [unitLaw, Measure.restrict_apply measurableSet_Iio, inter_comm]
  have : Ioo (0 : ℝ) 1 ∩ Iio m = Ioo 0 m := by
    ext x
    simp only [mem_inter_iff, mem_Ioo, mem_Iio]
    exact ⟨fun h ↦ ⟨h.1.1, h.2⟩, fun h ↦ ⟨⟨h.1, h.2.trans hm.2⟩, h.2⟩⟩
  rw [this, Real.volume_Ioo, sub_zero]

/-- The uniform distribution on l users. -/
noncomputable def evenly (l : ℕ) [NeZero l] : PMF (Fin l) :=
  PMF.ofFintype (fun _ ↦ (l : ENNReal)⁻¹) (by
    simp [ENNReal.mul_inv_cancel (Nat.cast_ne_zero.2 (NeZero.ne l))])

/-- The example with l answers and l users. -/
@[reducible] noncomputable def example₁ (l : ℕ) [NeZero l] : Population.{0} where
  Y := Fin l
  Ω := Fin l
  meas := ⊤
  users := ⟨@PMF.toMeasure _ ⊤ (evenly l), @PMF.toMeasure.isProbabilityMeasure _ ⊤ (evenly l)⟩
  utility y := @Kernel.mk _ _ ⊤ _ (fun i ↦ if y = i then unitLaw else Measure.dirac 0)
    measurable_from_top
  markov y := ⟨fun i ↦ by
    change IsProbabilityMeasure (if y = i then unitLaw else Measure.dirac 0)
    split_ifs <;> infer_instance⟩

variable {k l : ℕ} [NeZero l]

theorem example₁_utility (y i : Fin l) :
    (example₁ l).utility y i = if y = i then unitLaw else Measure.dirac 0 := rfl

theorem dirac_Iio (m : ℝ) : Measure.dirac (0 : ℝ) (Iio m) = if 0 < m then 1 else 0 := by
  rw [Measure.dirac_apply' _ measurableSet_Iio]
  simp [indicator_apply]

/-- If the rival shows every answer once, their largest score is uniform. -/
theorem example₁_topLaw (i : Fin l) :
    topLaw (example₁ l) i (fun j : Fin l ↦ (j : Fin l)) = unitLaw := by
  refine topLaw_eq _ fun m ↦ ?_
  rw [below]
  rcases le_or_gt m 0 with hm | hm
  · have : unitLaw (Iio m) = 0 := by
      rw [unitLaw, Measure.restrict_apply measurableSet_Iio]
      convert measure_empty (μ := (volume : Measure ℝ))
      ext x
      simp only [mem_inter_iff, mem_Ioo, mem_Iio, mem_empty_iff_false, iff_false]
      intro h
      linarith [h.1, h.2.1]
    rw [this]
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    rw [example₁_utility, ite_eq_left rfl, this]
  · rw [Finset.prod_eq_single i]
    · rw [example₁_utility, ite_eq_left rfl]
    · intro j _ hj
      rw [example₁_utility, ite_eq_right hj, dirac_Iio, ite_eq_left hm]
    · simp

/-- User i sides with the rival with chance 1 / (n + 1), where n counts our copies of i. -/
theorem example₁_lose (s : Fin k → Fin l) (i : Fin l) :
    (lose (example₁ l) i s (fun j : Fin l ↦ (j : Fin l))).toReal =
      1 / ((inGroup id s i : ℝ) + 1) := by
  rw [toReal_lose_eq, example₁_topLaw, unitLaw]
  calc _ = ∫ m in Ioo (0 : ℝ) 1, m ^ inGroup id s i := by
        refine setIntegral_congr_fun measurableSet_Ioo fun m hm ↦ ?_
        have h (a : Fin k) : ((example₁ l).utility (s a) i (Iio m)).toReal =
            if s a = i then m else 1 := by
          rw [example₁_utility]
          split_ifs
          · rw [unitLaw_Iio hm, ENNReal.toReal_ofReal hm.1.le]
          · rw [dirac_Iio, ite_eq_left hm.1, ENNReal.toReal_one]
        simp_rw [h, inGroup, Finset.prod_ite]
        simp
    _ = _ := by
        rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
        simp [integral_pow]

theorem example₁_meanLose (s : Fin k → Fin l) :
    meanLose (example₁ l) s (fun j : Fin l ↦ (j : Fin l)) = cost id s := by
  change ∫ i, _ ∂(@PMF.toMeasure _ ⊤ (evenly l)) = _
  rw [@PMF.integral_eq_sum (Fin l) ⊤ ⟨fun _ ↦ trivial⟩]
  rw [cost, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [example₁_lose]
  simp [evenly]

theorem example₁_canHoldTo (k l : ℕ) [NeZero k] [NeZero l] :
    CanHoldTo (example₁ l) k l AnyPolicy AnyPolicy (anyRate k l) ∧
      CanHoldTo (example₁ l) k l IndependentPolicy AnyPolicy (independentRate k l) := by
  have := canHoldTo_of_cost (example₁ l) (k := k) id (PMF.pure fun j : Fin l ↦ (j : Fin l)) 0
    fun s ↦ by
      rw [Finset.sum_eq_single fun j : Fin l ↦ (j : Fin l)]
      · simp [example₁_meanLose]
      · intro t _ ht
        simp [PMF.pure_apply, ht]
      · simp
  simpa using this

universe u

/-- Theorem A. Arbitrary policies against arbitrary rivals. -/
theorem anyPolicy_rate (k l : ℕ) [NeZero k] [NeZero l] :
    IsOptimalRate.{u} k l AnyPolicy AnyPolicy (anyRate k l) :=
  ⟨anyPolicy_lower k l, _, (example₁_canHoldTo k l).1⟩

/-- Theorem B. Independent policies against arbitrary rivals. -/
theorem independentPolicy_rate (k l : ℕ) [NeZero k] [NeZero l] :
    IsOptimalRate.{u} k l IndependentPolicy AnyPolicy (independentRate k l) :=
  ⟨independentPolicy_lower k l, _, (example₁_canHoldTo k l).2⟩

end AnswerRates
