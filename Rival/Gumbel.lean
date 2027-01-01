module

public import Rival.Upper

/-!
# Plackett–Luce preferences

The largest of several rewards plus Gumbel noise is again a reward plus Gumbel noise. So each list
wins in proportion to the sum of its exponentiated rewards.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set

namespace AnswerRates

universe u

instance (c : ℝ) : IsProbabilityMeasure (standardGumbel.map (c + ·)) :=
  (Measure.isProbabilityMeasure_map_iff (by fun_prop)).2 inferInstance

theorem gumbel_Iio (c m : ℝ) : standardGumbel.map (c + ·) (Iio m) =
    ENNReal.ofReal (Real.exp (-(Real.exp c * Real.exp (-m)))) := by
  have hE : Real.exp (-(Real.exp c * Real.exp (-m))) ∈ Ioo (0 : ℝ) 1 :=
    ⟨Real.exp_pos _, Real.exp_lt_one_iff.2 (by have := mul_pos (Real.exp_pos c) (Real.exp_pos (-m)); linarith)⟩
  rw [Measure.map_apply (by fun_prop) measurableSet_Iio, standardGumbel,
    Measure.map_apply (by fun_prop) (measurableSet_Iio.preimage (by fun_prop)), ← unitLaw_Iio hE,
    unitLaw, Measure.restrict_apply' measurableSet_Ioo, Measure.restrict_apply' measurableSet_Ioo]
  congr 1
  ext u
  simp only [mem_inter_iff, mem_preimage, mem_Iio, and_congr_left_iff]
  intro hu
  have h1 : 0 < -Real.log u := neg_pos.2 (Real.log_neg hu.1 hu.2)
  rw [← Real.exp_add, ← Real.log_lt_iff_lt_exp hu.1, lt_neg, ← Real.lt_log_iff_exp_lt h1]
  constructor <;> intro h <;> linarith

variable (P : Population.{u}) {k l : ℕ} [NeZero k] [NeZero l]

omit [NeZero k] [NeZero l] in
theorem below_gumbel {ω : P.Ω} {a : P.Y → ℝ}
    (h : ∀ y, P.utility y ω = standardGumbel.map (a y + ·)) (t : Fin l → P.Y) (m : ℝ) :
    below P ω t m =
      ENNReal.ofReal (Real.exp (-((∑ j, Real.exp (a (t j))) * Real.exp (-m)))) := by
  simp_rw [below, h, gumbel_Iio]
  rw [← ENNReal.ofReal_prod_of_nonneg fun _ _ ↦ (Real.exp_pos _).le, ← Real.exp_sum,
    Finset.sum_neg_distrib, Finset.sum_mul]

theorem winGiven_gumbel {ω : P.Ω} {a : P.Y → ℝ}
    (h : ∀ y, P.utility y ω = standardGumbel.map (a y + ·)) (s : Fin k → P.Y) (t : Fin l → P.Y) :
    winGiven P ω s t = (∑ i, Real.exp (a (s i))) /
      ((∑ i, Real.exp (a (s i))) + ∑ j, Real.exp (a (t j))) := by
  set A := ∑ i, Real.exp (a (s i))
  set B := ∑ j, Real.exp (a (t j)) with hB
  have hA : 0 < A := Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty
  have hB0 : 0 < B := Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty
  have ht : topLaw P ω t = standardGumbel.map (Real.log B + ·) := topLaw_eq P fun m ↦ by
    rw [below_gumbel P h, gumbel_Iio, Real.exp_log hB0]
  have hs : (lose P ω s t).toReal = ∫ m, (below P ω s m).toReal ∂topLaw P ω t := by
    rw [toReal_lose_eq]
    simp_rw [below, ENNReal.toReal_prod]
  have key : (lose P ω s t).toReal = 1 / (A / B + 1) := by
    rw [hs, ht]
    simp_rw [below_gumbel P h, ENNReal.toReal_ofReal (Real.exp_pos _).le]
    rw [integral_map (by fun_prop) (by fun_prop), standardGumbel,
      integral_map (by fun_prop) (by fun_prop)]
    calc _ = ∫ u in Ioo (0 : ℝ) 1, u ^ (A / B) := by
          refine setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
          have h1 : 0 < -Real.log u := neg_pos.2 (Real.log_neg hu.1 hu.2)
          have e : Real.exp (-(Real.log B + -Real.log (-Real.log u))) = -Real.log u / B := by
            rw [neg_add, neg_neg, Real.exp_add, Real.exp_log h1, ← Real.log_inv,
              Real.exp_log (by positivity)]
            ring
          change Real.exp (-(A * Real.exp (-(Real.log B + -Real.log (-Real.log u))))) = _
          rw [e, Real.rpow_def_of_pos hu.1]
          congr 1
          ring
      _ = _ := by
          have : 0 < A / B := by positivity
          rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
            integral_rpow (Or.inl (by linarith))]
          simp [Real.zero_rpow (by positivity : A / B + 1 ≠ 0)]
  rw [winGiven_eq, key]
  field_simp
  ring

/-- Given the user type, each list wins in proportion to the sum
of its exponentiated rewards, counting every copy. -/
theorem plackettLuce_winGiven
    {Y I : Type} [Fintype Y] [Nonempty Y] [Fintype I]
    (p : PMF I) (r : I → Y → ℝ)
    {k l : ℕ} [NeZero k] [NeZero l]
    (i : I) (s : Fin k → Y) (t : Fin l → Y) :
    winGiven (plackettLucePopulation p r) i s t =
      (∑ a : Fin k, Real.exp (r i (s a))) /
        ((∑ a : Fin k, Real.exp (r i (s a))) +
          (∑ b : Fin l, Real.exp (r i (t b)))) :=
  winGiven_gumbel (plackettLucePopulation p r) (a := r i) (fun _ ↦ rfl) s t

end AnswerRates
