module

public import Rival.LowerAny

/-!
# Independent answers: the lower bound

Against a known rival every answer of ours is one position, chosen at random, of a fresh draw from
the rival's policy.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set

namespace AnswerRates

universe u

variable (P : Population.{u}) {k l : ℕ}

theorem convexOn_integral {A : Type*} [MeasurableSpace A] {ν : Measure A} {E : Type*}
    [AddCommGroup E] [Module ℝ E] {S : Set E} (hS : Convex ℝ S) (g : A → E → ℝ)
    (hg : ∀ a, ConvexOn ℝ S (g a)) (hi : ∀ x ∈ S, Integrable (fun a ↦ g a x) ν) :
    ConvexOn ℝ S fun x ↦ ∫ a, g a x ∂ν := by
  refine ⟨hS, fun x hx y hy a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add ((hi x hx).const_mul a)
    ((hi y hy).const_mul b)]
  refine integral_mono (hi _ (hS hx hy ha hb hab)) (((hi x hx).const_mul a).add
    ((hi y hy).const_mul b)) fun c ↦ ?_
  exact (hg c).2 hx hy ha hb hab

theorem convexOn_sum_mul {A E : Type*} [Fintype A] [AddCommGroup E] [Module ℝ E] {S : Set E}
    (hS : Convex ℝ S) {y : A → ℝ} (hy : ∀ a, 0 ≤ y a) {g : A → E → ℝ}
    (hg : ∀ a, ConvexOn ℝ S (g a)) : ConvexOn ℝ S fun x ↦ ∑ a, y a * g a x := by
  refine ⟨hS, fun x hx x' hx' b c hb hc hbc ↦ ?_⟩
  simp only [smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun a _ ↦ ?_
  have := mul_le_mul_of_nonneg_left ((hg a).2 hx hx' hb hc hbc) (hy a)
  simp only [smul_eq_mul] at this
  linarith

/-- The chance to lose for independent draws from x. -/
noncomputable def drawLose (x : P.Y → ℝ) (t : Fin l → P.Y) (k : ℕ) : ℝ :=
  ∑ s : Fin k → P.Y, (∏ i, x (s i)) * meanLose P s t

theorem continuous_drawLose (t : Fin l → P.Y) : Continuous fun x ↦ drawLose P x t k := by
  unfold drawLose
  fun_prop

theorem toReal_lose_eq [NeZero l] (ω : P.Ω) (s : Fin k → P.Y) (t : Fin l → P.Y) :
    (lose P ω s t).toReal = ∫ m, ∏ i, (P.utility (s i) ω (Iio m)).toReal ∂topLaw P ω t := by
  rw [lose_eq_lintegral, ← integral_toReal (measurable_below P ω s).aemeasurable
    (.of_forall fun m ↦ (below_le_one P ω s m).trans_lt ENNReal.one_lt_top)]
  simp_rw [below, ENNReal.toReal_prod]

theorem integrable_prod_Iio [NeZero l] (ω : P.Ω) (s : Fin k → P.Y) (t : Fin l → P.Y) :
    Integrable (fun m ↦ ∏ i, (P.utility (s i) ω (Iio m)).toReal) (topLaw P ω t) := by
  refine Integrable.of_bound (Finset.measurable_prod _ fun i _ ↦
    (measurable_Iio _).ennreal_toReal).aestronglyMeasurable 1 (.of_forall fun m ↦ ?_)
  rw [Real.norm_of_nonneg (Finset.prod_nonneg fun _ _ ↦ ENNReal.toReal_nonneg)]
  exact Finset.prod_le_one₀ (fun _ _ ↦ ENNReal.toReal_nonneg)
    fun _ _ ↦ ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)

/-- More even mixtures lose less. -/
theorem convexOn_drawLose [NeZero l] (t : Fin l → P.Y) :
    ConvexOn ℝ (Mixed P.Y) fun x ↦ drawLose P x t k := by
  have h1 (ω : P.Ω) : ConvexOn ℝ (Mixed P.Y) fun x ↦
      ∑ s : Fin k → P.Y, (∏ i, x (s i)) * (lose P ω s t).toReal := by
    have := convexOn_integral (ν := topLaw P ω t) (convex_mixed P.Y)
      (fun m x ↦ (∑ y, x y * (P.utility y ω (Iio m)).toReal) ^ k) (fun m ↦ ?_) fun x _ ↦ ?_
    · convert this using 2 with x
      simp_rw [Fintype.sum_pow, Finset.prod_mul_distrib]
      rw [integral_finsetSum _ fun s _ ↦ (integrable_prod_Iio P ω s t).const_mul _]
      simp_rw [integral_const_mul, toReal_lose_eq]
    · exact (convexOn_linear fun y ↦ (P.utility y ω (Iio m)).toReal).pow
        (fun x hx ↦ Finset.sum_nonneg fun y _ ↦ mul_nonneg (hx.1 y) ENNReal.toReal_nonneg) k
    · simp_rw [Fintype.sum_pow, Finset.prod_mul_distrib]
      exact integrable_finsetSum _ fun s _ ↦ (integrable_prod_Iio P ω s t).const_mul _
  have := convexOn_integral (ν := (P.users : Measure P.Ω)) (convex_mixed P.Y) _ h1 fun x _ ↦
    integrable_finsetSum _ fun s _ ↦ (integrable_lose P s t).const_mul _
  convert this using 2 with x
  rw [integral_finsetSum _ fun s _ ↦ (integrable_lose P s t).const_mul _]
  simp_rw [integral_const_mul]
  rfl

open scoped Classical in
theorem sum_position_aux [NeZero l] {Y : Type} [Fintype Y] (σ : Policy Y l) (F : Y → ENNReal) :
    ∑ y, (∑ t, σ t * ∑ c, (l : ENNReal)⁻¹ * if t c = y then 1 else 0) * F y =
      ∑ t, σ t * ∑ c, (l : ENNReal)⁻¹ * F (t c) := by
  simp only [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  simp [mul_assoc]

open scoped Classical in
/-- One random position of a random draw from the rival's policy. -/
noncomputable def position [NeZero l] {Y : Type} [Fintype Y] (σ : Policy Y l) : PMF Y :=
  PMF.ofFintype (fun y ↦ ∑ t, σ t * ∑ c, (l : ENNReal)⁻¹ * if t c = y then 1 else 0) (by
    have := sum_position_aux σ fun _ ↦ 1
    simp only [mul_one] at this
    rw [this]
    simp [sum_coe, ENNReal.mul_inv_cancel (Nat.cast_ne_zero.2 (NeZero.ne l))])

theorem sum_position [NeZero l] {Y : Type} [Fintype Y] (σ : Policy Y l) (F : Y → ENNReal) :
    ∑ y, position σ y * F y = ∑ t, σ t * ∑ c, (l : ENNReal)⁻¹ * F (t c) :=
  sum_position_aux σ F

theorem one_sub_independentRate (k l : ℕ) [NeZero l] :
    ∑ n ∈ Finset.range (k + 1), (1 / (l : ℝ)) ^ n * (1 - 1 / l) ^ (k - n) * (k.choose n) *
      (1 / ((n : ℝ) + 1)) = 1 - independentRate k l := by
  have hl : (0 : ℝ) < l := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne l)
  have h := add_pow (1 / (l : ℝ)) (1 - 1 / l) (k + 1)
  rw [Finset.sum_range_succ', add_sub_cancel, one_pow] at h
  have h2 : ∑ n ∈ Finset.range (k + 1), (1 / (l : ℝ)) ^ n * (1 - 1 / l) ^ (k - n) *
      (k.choose n) * (1 / ((n : ℝ) + 1)) =
      l / (k + 1) * ∑ n ∈ Finset.range (k + 1), (1 / (l : ℝ)) ^ (n + 1) *
        (1 - 1 / l) ^ (k + 1 - (n + 1)) * ((k + 1).choose (n + 1)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    have hc : ((k : ℝ) + 1) * k.choose n = (k + 1).choose (n + 1) * (n + 1) := by
      exact_mod_cast Nat.add_one_mul_choose_eq k n
    have hc' : ((k + 1).choose (n + 1) : ℝ) = (k + 1) * k.choose n / (n + 1) := by
      rw [hc]; field_simp
    rw [hc', Nat.add_sub_add_right, pow_succ]
    field_simp
  rw [h2]
  have h3 : ∑ n ∈ Finset.range (k + 1), (1 / (l : ℝ)) ^ (n + 1) *
      (1 - 1 / l) ^ (k + 1 - (n + 1)) * ((k + 1).choose (n + 1)) =
      1 - (1 - 1 / (l : ℝ)) ^ (k + 1) := by
    simp only [pow_zero, one_mul, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one] at h
    linarith
  rw [h3, independentRate]
  ring

/-- Against a known rival, independent random positions lose with chance at most
1 - independentRate. -/
theorem position_lose [NeZero l] (σ : Policy P.Y l) :
    ∑ t, (σ t).toReal * drawLose P (fun y ↦ (position σ y).toReal) t k ≤
      1 - independentRate k l := by
  have hl : (0 : ℝ) < l := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne l)
  have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne l)
  have h1 : 0 ≤ 1 - 1 / (l : ℝ) := by
    rw [sub_nonneg, div_le_one hl]
    exact hl1
  have key := mean_le P (fun s : Fin k → P.Y ↦ ∏ i, position σ (s i))
    (fun s ↦ ENNReal.prod_ne_top fun i _ ↦ PMF.apply_ne_top _ _) (fun s ↦ s) σ
    (1 - independentRate k l) (by rw [← one_sub_independentRate]; positivity) fun ω ↦ by
    refine (sum_lose_le P σ ω _ (fun s ↦ s) (fun n ↦ ENNReal.ofReal (1 / l) ^ n *
      ENNReal.ofReal (1 - 1 / l) ^ (k - n) * (k.choose n)) (k + 1) fun m ↦ ?_).trans
      (le_of_eq ?_)
    · simp_rw [below, ← Finset.prod_mul_distrib]
      rw [← Fintype.sum_pow (fun y ↦ position σ y * P.utility y ω (Iio m)) k, sum_position]
      calc _ ≤ (ENNReal.ofReal (1 / l) * (∑ t, σ t * below P ω t m) +
            ENNReal.ofReal (1 - 1 / l)) ^ k := by
            gcongr
            calc _ ≤ ∑ t, σ t * (ENNReal.ofReal (1 - 1 / l) +
                  ENNReal.ofReal (1 / l) * below P ω t m) := by
                  gcongr with t
                  have := window_le P 1 (Nat.one_le_iff_ne_zero.2 (NeZero.ne l)) ω t m
                  simpa [sub_div, hl.ne'] using this
              _ = _ := by
                  simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, sum_coe,
                    mul_left_comm _ (ENNReal.ofReal (1 / l)), ← Finset.mul_sum]
                  ring
        _ = _ := by
            rw [add_pow]
            refine Finset.sum_congr rfl fun n _ ↦ ?_
            rw [mul_pow]
            simp only [below]
            ring
    · rw [← one_sub_independentRate, ENNReal.ofReal_sum_of_nonneg fun n _ ↦ by positivity]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
        ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by positivity),
        ENNReal.ofReal_pow h1, ENNReal.ofReal_natCast]
  refine le_of_eq_of_le ?_ key
  simp_rw [drawLose, ENNReal.toReal_prod, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun t _ ↦ by ring

/-- Independent draws as a policy. -/
noncomputable def drawPolicy {Y : Type} [Fintype Y] (p : PMF Y) (k : ℕ) : Policy Y k :=
  PMF.ofFintype (fun s ↦ ∏ i, p (s i)) (by rw [← Fintype.sum_pow, sum_coe, one_pow])

theorem drawPolicy_mem {Y : Type} [Fintype Y] (p : PMF Y) (k : ℕ) :
    drawPolicy p k ∈ IndependentPolicy Y k := ⟨p, fun _ ↦ rfl⟩

theorem winProb_draws [NeZero k] [NeZero l] {p : PMF P.Y} {π : Policy P.Y k}
    (h : IsIndependentDraws p π) (σ : Policy P.Y l) :
    winProb P π σ = 1 - ∑ t, (σ t).toReal * drawLose P (fun y ↦ (p y).toReal) t k := by
  rw [winProb_eq, Finset.sum_comm]
  simp_rw [drawLose, Finset.mul_sum, h.toReal]
  congr 1
  exact Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun s _ ↦ by ring

/-- Theorem B, lower bound. -/
theorem independentPolicy_lower (k l : ℕ) [NeZero k] [NeZero l] (P : Population.{u}) :
    ∃ π ∈ IndependentPolicy P.Y k, ∀ σ ∈ AnyPolicy P.Y l, independentRate k l ≤ winProb P π σ := by
  obtain ⟨x, hx, h⟩ := exists_good
    (fun (x : P.Y → ℝ) (y : (Fin l → P.Y) → ℝ) ↦ ∑ t, y t * drawLose P x t k)
    (1 - independentRate k l)
    (fun y hy ↦ convexOn_sum_mul (convex_mixed P.Y) hy.1 fun t ↦ convexOn_drawLose P t)
    (fun y ↦ continuous_finsetSum _ fun t _ ↦ (continuous_drawLose P t).const_mul _)
    (fun x _ ↦ concaveOn_linear _)
    (fun x ↦ by fun_prop) fun y hy ↦
      ⟨_, toReal_mem (position (toPMF y hy)), by
        simpa [toPMF_toReal] using position_lose P (k := k) (toPMF y hy)⟩
  refine ⟨_, drawPolicy_mem (toPMF x hx) k, fun σ _ ↦ ?_⟩
  have := h _ (toReal_mem σ)
  rw [winProb_draws P (p := toPMF x hx) fun _ ↦ rfl]
  simp_rw [toPMF_toReal]
  linarith

end AnswerRates
