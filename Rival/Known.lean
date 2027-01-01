module

public import Rival.Win

/-!
# Replies to a known rival

If a random reply of ours stays below m rarely enough, compared with the largest utility of the
rival, then we rarely lose.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set

namespace AnswerRates

universe u

variable (P : Population.{u}) {k l : ℕ} [NeZero l]

/-- The chance that all utilities of the list stay below m. -/
noncomputable def below {l : ℕ} (ω : P.Ω) (t : Fin l → P.Y) (m : ℝ) : ENNReal :=
  ∏ j, P.utility (t j) ω (Iio m)

omit [NeZero l] in
theorem below_le_one (ω : P.Ω) (t : Fin l → P.Y) (m : ℝ) : below P ω t m ≤ 1 :=
  Finset.prod_le_one fun _ _ ↦ prob_le_one

theorem measurable_Iio (ν : Measure ℝ) : Measurable fun m ↦ ν (Iio m) :=
  Monotone.measurable fun _ _ h ↦ measure_mono (Iio_subset_Iio h)

omit [NeZero l] in
theorem measurable_below (ω : P.Ω) (t : Fin l → P.Y) : Measurable (below P ω t) :=
  Finset.measurable_prod _ fun _ _ ↦ measurable_Iio _

/-- The law of the largest utility of a list. -/
noncomputable def topLaw (ω : P.Ω) (t : Fin l → P.Y) : Measure ℝ :=
  (Measure.pi fun j ↦ P.utility (t j) ω).map top

instance (ω : P.Ω) (t : Fin l → P.Y) : IsProbabilityMeasure (topLaw P ω t) :=
  (Measure.isProbabilityMeasure_map_iff measurable_top.aemeasurable).2 inferInstance

theorem topLaw_Iio (ω : P.Ω) (t : Fin l → P.Y) (m : ℝ) : topLaw P ω t (Iio m) = below P ω t m := by
  rw [topLaw, Measure.map_apply measurable_top measurableSet_Iio, below, ← Measure.pi_pi]
  congr 1
  ext z
  simp [top]

/-- A law is determined by the chances to stay below each m. -/
theorem eq_of_Iio {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (h : ∀ m, μ (Iio m) = ν (Iio m)) : μ = ν := by
  refine Measure.ext_of_Ici _ _ fun m ↦ ?_
  rw [← compl_Iio, prob_compl_eq_one_sub measurableSet_Iio,
    prob_compl_eq_one_sub measurableSet_Iio, h]

theorem topLaw_eq {ω : P.Ω} {t : Fin l → P.Y} {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (h : ∀ m, below P ω t m = ν (Iio m)) : topLaw P ω t = ν :=
  eq_of_Iio fun m ↦ (topLaw_Iio P ω t m).trans (h m)

theorem lose_eq_lintegral (ω : P.Ω) (s : Fin k → P.Y) (t : Fin l → P.Y) :
    lose P ω s t = ∫⁻ m, below P ω s m ∂topLaw P ω t := by
  rw [lose_eq, topLaw, lintegral_map (measurable_below P ω s) measurable_top]
  rfl

/-- The law of the largest utility of the rival. -/
noncomputable def rivalLaw (σ : Policy P.Y l) (ω : P.Ω) : Measure ℝ :=
  Measure.sum fun t ↦ σ t • topLaw P ω t

theorem sum_coe {A : Type} [Fintype A] (p : PMF A) : ∑ a, p a = 1 := by
  rw [← tsum_fintype (L := .unconditional _), p.tsum_coe]

instance (σ : Policy P.Y l) (ω : P.Ω) : IsProbabilityMeasure (rivalLaw P σ ω) := ⟨by
  simp [rivalLaw, sum_coe]⟩

theorem rivalLaw_Iio (σ : Policy P.Y l) (ω : P.Ω) (m : ℝ) :
    rivalLaw P σ ω (Iio m) = ∑ t, σ t * below P ω t m := by
  simp [rivalLaw, topLaw_Iio]

/-- The chance to lose for a random reply. The bound is a polynomial in the chance that the rival
stays below m, and each power n contributes 1 / (n + 1). -/
theorem sum_lose_le (σ : Policy P.Y l) (ω : P.Ω) {R : Type} [Fintype R] (w : R → ENNReal)
    (s : R → Fin k → P.Y) (a : ℕ → ENNReal) (N : ℕ)
    (h : ∀ m, ∑ ρ, w ρ * below P ω (s ρ) m ≤
      ∑ n ∈ Finset.range N, a n * (∑ t, σ t * below P ω t m) ^ n) :
    ∑ ρ, w ρ * ∑ t, σ t * lose P ω (s ρ) t ≤
      ∑ n ∈ Finset.range N, a n * ENNReal.ofReal (1 / ((n : ℝ) + 1)) := by
  calc _ = ∫⁻ m, ∑ ρ, w ρ * below P ω (s ρ) m ∂rivalLaw P σ ω := by
        rw [lintegral_finsetSum _ fun ρ _ ↦ (measurable_below P ω (s ρ)).const_mul _]
        refine Finset.sum_congr rfl fun ρ _ ↦ ?_
        rw [lintegral_const_mul _ (measurable_below P ω (s ρ)), rivalLaw, lintegral_sum_measure,
          tsum_fintype]
        simp_rw [lintegral_smul_measure, lose_eq_lintegral, smul_eq_mul]
    _ ≤ ∫⁻ m, ∑ n ∈ Finset.range N, a n * rivalLaw P σ ω (Iio m) ^ n ∂rivalLaw P σ ω := by
        refine lintegral_mono fun m ↦ ?_
        simpa only [rivalLaw_Iio] using h m
    _ ≤ _ := by
        rw [lintegral_finsetSum _ fun n _ ↦ ((measurable_Iio _).pow_const n).const_mul _]
        gcongr with n
        rw [lintegral_const_mul _ ((measurable_Iio _).pow_const n)]
        gcongr
        exact lintegral_pow_le n _

end AnswerRates
