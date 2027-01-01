module

public import Rival.Gumbel

/-!
# Theorem C: independent rivals

If both sides draw their answers from the same mixture, all k + l utilities have the same law,
and we win with chance at least k / (k + l).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set

namespace AnswerRates

universe u

variable (P : Population.{u}) {k l : ℕ} [NeZero k] [NeZero l]

omit [NeZero l] in
/-- The chance to win, drawing our utilities first. -/
theorem one_sub_lose (ω : P.Ω) (s : Fin k → P.Y) (t : Fin l → P.Y) :
    1 - (lose P ω s t).toReal =
      ∫ m, ∏ j, (P.utility (t j) ω (Iic m)).toReal ∂topLaw P ω s := by
  have h := measurePreserving_sumPiEquivProdPi_symm (laws P ω s t)
  have hm : Measurable fun m ↦ ∏ j, P.utility (t j) ω (Iic m) :=
    Finset.measurable_prod _ fun j _ ↦
      Monotone.measurable fun _ _ h ↦ measure_mono (Iic_subset_Iic.2 h)
  have hwin : 1 - lose P ω s t = ∫⁻ m, ∏ j, P.utility (t j) ω (Iic m) ∂topLaw P ω s := by
    rw [lose, ← prob_compl_eq_one_sub measurableSet_loseSet,
      ← h.measure_preimage measurableSet_loseSet.compl.nullMeasurableSet,
      Measure.prod_apply (h.measurable measurableSet_loseSet.compl), topLaw,
      lintegral_map hm measurable_top]
    refine lintegral_congr fun z ↦ ?_
    rw [← Measure.pi_pi]
    congr 1
    ext x
    simp [loseSet, top, MeasurableEquiv.sumPiEquivProdPi, Equiv.sumPiEquivProdPi, Pi.le_def]
  simp_rw [← ENNReal.toReal_prod]
  rw [integral_toReal hm.aemeasurable (.of_forall fun m ↦
    (Finset.prod_le_one fun _ _ ↦ prob_le_one).trans_lt ENNReal.one_lt_top), ← hwin,
    ENNReal.toReal_sub_of_le (lose_le_one P ω s t) ENNReal.one_ne_top, ENNReal.toReal_one]

omit [NeZero l] in
theorem integrable_prod_Iic (ω : P.Ω) (s : Fin k → P.Y) (t : Fin l → P.Y) :
    Integrable (fun m ↦ ∏ j, (P.utility (t j) ω (Iic m)).toReal) (topLaw P ω s) := by
  refine Integrable.of_bound (Finset.measurable_prod _ fun i _ ↦
    (Monotone.measurable fun _ _ h ↦ measure_mono (Iic_subset_Iic.2 h)).ennreal_toReal
    ).aestronglyMeasurable 1 (.of_forall fun m ↦ ?_)
  rw [Real.norm_of_nonneg (Finset.prod_nonneg fun _ _ ↦ ENNReal.toReal_nonneg)]
  exact Finset.prod_le_one₀ (fun _ _ ↦ ENNReal.toReal_nonneg)
    fun _ _ ↦ ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)

omit [NeZero l] in
/-- More even mixtures of the rival win less. -/
theorem convexOn_drawWin (s : Fin k → P.Y) : ConvexOn ℝ (Mixed P.Y) fun y ↦
    ∑ t : Fin l → P.Y, (∏ j, y (t j)) * (1 - meanLose P s t) := by
  have h1 (ω : P.Ω) : ConvexOn ℝ (Mixed P.Y) fun x ↦
      ∑ t : Fin l → P.Y, (∏ i, x (t i)) * (1 - (lose P ω s t).toReal) := by
    have := convexOn_integral (ν := topLaw P ω s) (convex_mixed P.Y)
      (fun m x ↦ (∑ y, x y * (P.utility y ω (Iic m)).toReal) ^ l) (fun m ↦ ?_) fun x _ ↦ ?_
    · convert this using 2 with x
      simp_rw [Fintype.sum_pow, Finset.prod_mul_distrib]
      rw [integral_finsetSum _ fun t _ ↦ (integrable_prod_Iic P ω s t).const_mul _]
      simp_rw [integral_const_mul, one_sub_lose]
    · exact (convexOn_linear fun y ↦ (P.utility y ω (Iic m)).toReal).pow
        (fun x hx ↦ Finset.sum_nonneg fun y _ ↦ mul_nonneg (hx.1 y) ENNReal.toReal_nonneg) l
    · simp_rw [Fintype.sum_pow, Finset.prod_mul_distrib]
      exact integrable_finsetSum _ fun t _ ↦ (integrable_prod_Iic P ω s t).const_mul _
  have hi (t : Fin l → P.Y) : Integrable (fun ω ↦ 1 - (lose P ω s t).toReal)
      (P.users : Measure P.Ω) := (integrable_const _).sub (integrable_lose P s t)
  have := convexOn_integral (ν := (P.users : Measure P.Ω)) (convex_mixed P.Y) _ h1 fun x _ ↦
    integrable_finsetSum _ fun t _ ↦ (hi t).const_mul _
  convert this using 2 with x
  rw [integral_finsetSum _ fun t _ ↦ (hi t).const_mul _]
  simp_rw [integral_const_mul]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [integral_sub (integrable_const _) (integrable_lose P s t)]
  simp [meanLose]

omit [NeZero k] in
/-- If both sides draw from p, we lose with chance at most l / (l + k). -/
theorem same_lose (p : PMF P.Y) :
    ∑ t : Fin l → P.Y, (∏ j, (p (t j)).toReal) * drawLose P (fun y ↦ (p y).toReal) t k ≤
      (l : ℝ) / (k + l) := by
  have key := mean_le P (fun s : Fin k → P.Y ↦ ∏ i, p (s i))
    (fun s ↦ ENNReal.prod_ne_top fun i _ ↦ PMF.apply_ne_top _ _) (fun s ↦ s) (drawPolicy p l)
    ((l : ℝ) / (k + l)) (by positivity) fun ω ↦ by
    let ν : Measure ℝ := Measure.sum fun y ↦ p y • P.utility y ω
    have : IsProbabilityMeasure ν := ⟨by simp [ν, sum_coe]⟩
    have hν (n : ℕ) (m : ℝ) :
        ∑ s : Fin n → P.Y, (∏ i, p (s i)) * below P ω s m = ν (Iio m) ^ n := by
      simp_rw [below, ← Finset.prod_mul_distrib]
      rw [← Fintype.sum_pow (fun y ↦ p y * P.utility y ω (Iio m)) n]
      simp [ν]
    have : IsProbabilityMeasure ((Measure.pi fun _ : Fin l ↦ ν).map top) :=
      (Measure.isProbabilityMeasure_map_iff measurable_top.aemeasurable).2 inferInstance
    have hr : rivalLaw P (drawPolicy p l) ω = (Measure.pi fun _ : Fin l ↦ ν).map top := by
      refine eq_of_Iio fun m ↦ ?_
      rw [rivalLaw_Iio, Measure.map_apply measurable_top measurableSet_Iio]
      refine (hν l m).trans ?_
      have : top ⁻¹' Iio m = Set.pi univ fun _ : Fin l ↦ Iio m := by
        ext z
        simp [top]
      rw [this, Measure.pi_pi]
      simp
    refine le_trans (le_of_eq ?_) (iid_loseSet_le k l ν)
    rw [pi_loseSet, ← lintegral_map (f := fun m ↦ ∏ _ : Fin k, ν (Iio m)) (by
      exact Finset.measurable_prod _ fun _ _ ↦ measurable_Iio _) measurable_top, ← hr]
    simp_rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← hν]
    rw [lintegral_finsetSum _ fun ρ _ ↦ (measurable_below P ω ρ).const_mul _]
    refine Finset.sum_congr rfl fun ρ _ ↦ ?_
    rw [lintegral_const_mul _ (measurable_below P ω ρ), rivalLaw, lintegral_sum_measure,
      tsum_fintype]
    simp_rw [lintegral_smul_measure, lose_eq_lintegral, smul_eq_mul]
  refine le_of_eq_of_le ?_ key
  simp_rw [drawLose, ENNReal.toReal_prod, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun t _ ↦ ?_
  change _ = _ * ((∏ j, p (t j)).toReal * _)
  rw [ENNReal.toReal_prod]
  ring

/-- Theorem C, lower bound. -/
theorem independentRival_lower (k l : ℕ) [NeZero k] [NeZero l] (P : Population.{u}) :
    ∃ π ∈ IndependentPolicy P.Y k, ∀ σ ∈ IndependentPolicy P.Y l,
      (k : ℝ) / (k + l) ≤ winProb P π σ := by
  have hk : (0 : ℝ) < k := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne k)
  obtain ⟨x, hx, h⟩ := exists_good
    (fun (x : P.Y → ℝ) (y : P.Y → ℝ) ↦ ∑ t : Fin l → P.Y, (∏ j, y (t j)) * drawLose P x t k)
    ((l : ℝ) / (k + l))
    (fun y hy ↦ convexOn_sum_mul (convex_mixed P.Y)
      (fun t ↦ Finset.prod_nonneg fun j _ ↦ hy.1 (t j)) fun t ↦ convexOn_drawLose P t)
    (fun y ↦ continuous_finsetSum _ fun t _ ↦ (continuous_drawLose P t).const_mul _)
    (fun x hx ↦ by
      have := convexOn_sum_mul (convex_mixed P.Y) (y := fun s : Fin k → P.Y ↦ ∏ i, x (s i))
        (fun s ↦ Finset.prod_nonneg fun j _ ↦ hx.1 (s j))
        fun s ↦ convexOn_drawWin P (l := l) s
      refine ((concaveOn_const 1 (convex_mixed P.Y)).sub this).congr fun y hy ↦ ?_
      have h1 (n : ℕ) {z : P.Y → ℝ} (hz : z ∈ Mixed P.Y) :
          ∑ s : Fin n → P.Y, ∏ i, z (s i) = 1 := by rw [← Fintype.sum_pow, hz.2, one_pow]
      simp_rw [Pi.sub_apply, mul_sub, mul_one, Finset.sum_sub_distrib, h1 l hy, mul_sub, mul_one,
        Finset.sum_sub_distrib, h1 k hx, sub_sub_cancel, drawLose, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun s _ ↦ by ring)
    (fun x ↦ by fun_prop) fun y hy ↦
      ⟨y, hy, by simpa [toPMF_toReal] using same_lose P (k := k) (l := l) (toPMF y hy)⟩
  refine ⟨_, drawPolicy_mem (toPMF x hx) k, fun σ ⟨p, hp⟩ ↦ ?_⟩
  have := h _ (toReal_mem p)
  rw [winProb_draws P (p := toPMF x hx) fun _ ↦ rfl]
  simp_rw [toPMF_toReal, hp.toReal]
  have : (k : ℝ) / (k + l) + l / (k + l) = 1 := by field_simp
  linarith

theorem winProb_const (c : ℝ) (h : ∀ ω (s : Fin k → P.Y) (t : Fin l → P.Y), winGiven P ω s t = c)
    (π : Policy P.Y k) (σ : Policy P.Y l) : winProb P π σ = c := by
  simp_rw [winProb, h]
  simp only [integral_const, probReal_univ, one_smul]
  exact le_antisymm (average_le π σ _ _ fun _ _ ↦ le_rfl) (le_average π σ _ _ fun _ _ ↦ le_rfl)

/-- With a single answer and Gumbel noise the win probability is always k / (k + l). -/
theorem example₂ (k l : ℕ) [NeZero k] [NeZero l] : ∃ P : Population.{0},
    ∀ (π : Policy P.Y k) (σ : Policy P.Y l), winProb P π σ = (k : ℝ) / (k + l) := by
  refine ⟨plackettLucePopulation (PMF.pure ()) fun _ (_ : Unit) ↦ 0, fun π σ ↦ ?_⟩
  exact winProb_const _ _ (fun ω s t ↦ (plackettLuce_winGiven
    (PMF.pure ()) (fun _ (_ : Unit) ↦ 0) ω s t).trans (by simp)) π σ

/-- Theorem C. Against independent rivals, both policy classes have
the same rate. -/
theorem independentRival_rate (k l : ℕ) [NeZero k] [NeZero l] :
    IsOptimalRate.{u} k l AnyPolicy IndependentPolicy
      ((k : ℝ) / ((k : ℝ) + (l : ℝ))) ∧
    IsOptimalRate.{u} k l IndependentPolicy IndependentPolicy
      ((k : ℝ) / ((k : ℝ) + (l : ℝ))) := by
  obtain ⟨P, hP⟩ := example₂ k l
  have σ : PMF P.Y := PMF.pure (Classical.arbitrary P.Y)
  refine ⟨⟨fun P ↦ ?_, P, fun π _ ↦ ⟨_, drawPolicy_mem σ l, (hP π _).le⟩⟩,
    ⟨independentRival_lower k l, P, fun π _ ↦ ⟨_, drawPolicy_mem σ l, (hP π _).le⟩⟩⟩
  obtain ⟨π, -, h⟩ := independentRival_lower k l P
  exact ⟨π, mem_univ _, h⟩

end AnswerRates
