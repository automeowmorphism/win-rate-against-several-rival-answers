module

public import Rival.Known

/-!
# Arbitrary policies: the lower bound

Against a known rival we show q full draws from the rival's policy, and r neighbouring positions of
one more draw, starting at a random place.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set

namespace AnswerRates

universe u

/-- The random window of r positions misses a value that is hit somewhere with chance at most
1 - r / l. Stated for products of numbers in [0, 1]. -/
theorem sum_window_le {l : ℕ} [NeZero l] (r : ℕ) (hr : r ≤ l) (F : Fin l → ℝ) (h0 : ∀ j, 0 ≤ F j)
    (h1 : ∀ j, F j ≤ 1) :
    ∑ c, ∏ b : Fin r, F (c + Fin.ofNat l b) ≤ (l - r) + r * ∏ j, F j := by
  let d (j : Fin l) : ℝ := (1 - F j) * ∏ i ∈ Finset.univ.filter (· < j), F i
  have hd (S : Finset (Fin l)) : ∏ j ∈ S, F j ≤ 1 - ∑ j ∈ S, d j := by
    have := Finset.prod_one_sub_ordered S fun j ↦ 1 - F j
    simp only [sub_sub_cancel] at this
    rw [this]
    refine sub_le_sub_left (Finset.sum_le_sum fun j _ ↦
      mul_le_mul_of_nonneg_left ?_ (sub_nonneg.2 (h1 j))) _
    exact Finset.prod_le_prod_of_subset_of_le_one₀
      (fun i hi ↦ Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hi).2⟩)
      (fun i _ ↦ h0 i) fun i _ _ ↦ h1 i
  have hall : ∑ j, d j = 1 - ∏ j, F j := by
    have := Finset.prod_one_sub_ordered Finset.univ fun j ↦ 1 - F j
    simp only [sub_sub_cancel] at this
    rw [this]
    simp [d]
  have hinj (c : Fin l) : Function.Injective fun b : Fin r ↦ c + Fin.ofNat l b := by
    intro b b' h
    have := congrArg Fin.val (add_left_cancel h)
    simp only [Fin.ofNat, Nat.mod_eq_of_lt (b.2.trans_le hr), Nat.mod_eq_of_lt (b'.2.trans_le hr)]
      at this
    exact Fin.ext this
  calc _ = ∑ c, ∏ j ∈ Finset.univ.map ⟨_, hinj c⟩, F j := by simp
    _ ≤ ∑ c, (1 - ∑ j ∈ Finset.univ.map ⟨_, hinj c⟩, d j) := Finset.sum_le_sum fun c _ ↦ hd _
    _ = l - ∑ b : Fin r, ∑ c, d (c + Fin.ofNat l b) := by
        rw [Finset.sum_sub_distrib, Finset.sum_comm]
        simp
    _ = _ := by
        have (b : Fin r) : ∑ c, d (c + Fin.ofNat l b) = ∑ j, d j :=
          Equiv.sum_comp (Equiv.addRight (Fin.ofNat l b)) d
        simp_rw [this, hall]
        simp
        ring

variable (P : Population.{u}) {k l : ℕ} [NeZero l]

/-- The same for the chances that utilities stay below m. -/
theorem window_le (r : ℕ) (hr : r ≤ l) (ω : P.Ω) (t : Fin l → P.Y) (m : ℝ) :
    ∑ c : Fin l, (l : ENNReal)⁻¹ * ∏ b : Fin r, P.utility (t (c + Fin.ofNat l b)) ω (Iio m) ≤
      ENNReal.ofReal ((l - r) / l) + ENNReal.ofReal (r / l) * below P ω t m := by
  have hl : (0 : ℝ) < l := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne l)
  have hr' : (r : ℝ) ≤ l := by exact_mod_cast hr
  have key := sum_window_le r hr (fun j ↦ (P.utility (t j) ω (Iio m)).toReal)
    (fun _ ↦ ENNReal.toReal_nonneg)
    fun _ ↦ ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)
  have hF (j : Fin l) : P.utility (t j) ω (Iio m) =
      ENNReal.ofReal (P.utility (t j) ω (Iio m)).toReal :=
    (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
  rw [← Finset.mul_sum, below]
  simp_rw [← ENNReal.toReal_prod] at key
  have hne (s : Finset (Fin r)) (c : Fin l) :
      ∏ b ∈ s, P.utility (t (c + Fin.ofNat l b)) ω (Iio m) ≠ ⊤ :=
    ENNReal.prod_ne_top fun _ _ ↦ measure_ne_top _ _
  rw [← ENNReal.ofReal_toReal (a := ∑ c : Fin l, _) (ENNReal.sum_ne_top.2 fun c _ ↦ hne _ c),
    ENNReal.toReal_sum fun c _ ↦ hne _ c,
    ← ENNReal.ofReal_toReal (a := ∏ j, _) (ENNReal.prod_ne_top fun _ _ ↦ measure_ne_top _ _),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by
      exact div_nonneg (by linarith) hl.le) (by positivity),
    ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_inv_of_pos hl, ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  calc _ ≤ (l : ℝ)⁻¹ * ((l - r) + r * (∏ j, P.utility (t j) ω (Iio m)).toReal) := by gcongr
    _ = _ := by field_simp

omit [NeZero l] in
/-- Averages over users of the chance to lose. -/
theorem mean_le {R : Type} [Fintype R] (w : R → ENNReal) (hw : ∀ ρ, w ρ ≠ ⊤)
    (s : R → Fin k → P.Y) (σ : Policy P.Y l) (c : ℝ) (hc : 0 ≤ c)
    (h : ∀ ω, ∑ ρ, w ρ * ∑ t, σ t * lose P ω (s ρ) t ≤ ENNReal.ofReal c) :
    ∑ ρ, (w ρ).toReal * ∑ t, (σ t).toReal * meanLose P (s ρ) t ≤ c := by
  have hne (ω : P.Ω) (s : Fin k → P.Y) (t : Fin l → P.Y) : σ t * lose P ω s t ≠ ⊤ :=
    ENNReal.mul_ne_top (σ.apply_ne_top t) ((lose_le_one P ω s t).trans_lt ENNReal.one_lt_top).ne
  calc _ = ∫ ω, ∑ ρ, (w ρ).toReal * ∑ t, (σ t).toReal * (lose P ω (s ρ) t).toReal
        ∂(P.users : Measure P.Ω) := by
        rw [integral_finsetSum _ fun ρ _ ↦ (integrable_finsetSum _ fun t _ ↦
          (integrable_lose P (s ρ) t).const_mul _).const_mul _]
        refine Finset.sum_congr rfl fun ρ _ ↦ ?_
        rw [integral_const_mul, integral_finsetSum _ fun t _ ↦
          (integrable_lose P (s ρ) t).const_mul _]
        simp_rw [integral_const_mul, meanLose]
    _ ≤ ∫ _, c ∂(P.users : Measure P.Ω) := by
        refine integral_mono (integrable_finsetSum _ fun ρ _ ↦ (integrable_finsetSum _ fun t _ ↦
          (integrable_lose P (s ρ) t).const_mul _).const_mul _) (integrable_const _) fun ω ↦ ?_
        have := ENNReal.toReal_mono ENNReal.ofReal_ne_top (h ω)
        rw [ENNReal.toReal_ofReal hc, ENNReal.toReal_sum fun ρ _ ↦
          ENNReal.mul_ne_top (hw ρ) (ENNReal.sum_ne_top.2 fun t _ ↦ hne ω _ t)] at this
        simpa only [ENNReal.toReal_mul, ENNReal.toReal_sum fun t _ ↦ hne ω _ t] using this
    _ = c := by simp

theorem convexOn_linear {A : Type} [Fintype A] (C : A → ℝ) :
    ConvexOn ℝ (Mixed A) fun x ↦ ∑ a, x a * C a :=
  ⟨convex_mixed A, fun x _ y _ a b _ _ _ ↦ le_of_eq (by
    simp [add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc])⟩

theorem concaveOn_linear {A : Type} [Fintype A] (C : A → ℝ) :
    ConcaveOn ℝ (Mixed A) fun x ↦ ∑ a, x a * C a :=
  ⟨convex_mixed A, fun x _ y _ a b _ _ _ ↦ le_of_eq (by
    simp [add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc])⟩

variable [NeZero k]

/-- The positions of our list: q full draws and r single positions. -/
noncomputable def positions (k l : ℕ) : Fin k ≃ (Fin (k / l) × Fin l) ⊕ Fin (k % l) :=
  Fintype.equivOfCardEq (by simp [Nat.div_add_mod'])

/-- The reply made of q draws and a window of one more draw. -/
noncomputable def reply {Y : Type} (ρ : (Fin (k / l) → Fin l → Y) × (Fin l → Y) × Fin l) :
    Fin k → Y :=
  fun i ↦ Sum.elim (fun a ↦ ρ.1 a.1 a.2) (fun b : Fin (k % l) ↦ ρ.2.1 (ρ.2.2 + Fin.ofNat l b))
    (positions k l i)

omit [NeZero k] in
theorem below_reply (ω : P.Ω) (ρ : (Fin (k / l) → Fin l → P.Y) × (Fin l → P.Y) × Fin l) (m : ℝ) :
    below P ω (reply (k := k) ρ) m = (∏ a, below P ω (ρ.1 a) m) *
      ∏ b : Fin (k % l), P.utility (ρ.2.1 (ρ.2.2 + Fin.ofNat l b)) ω (Iio m) := by
  rw [below, ← (positions k l).symm.prod_comp, Fintype.prod_sum_type, Fintype.prod_prod_type]
  simp [reply, below]

theorem one_sub_anyRate (k l : ℕ) [NeZero l] :
    ((l : ℝ) - (k % l : ℕ)) / l * (1 / ((k / l : ℕ) + 1)) +
      ((k % l : ℕ) : ℝ) / l * (1 / (((k / l : ℕ) + 1 : ℕ) + 1)) = 1 - anyRate k l := by
  have hl : (0 : ℝ) < l := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne l)
  have hq : (0 : ℝ) ≤ (k / l : ℕ) := Nat.cast_nonneg _
  simp only [anyRate]
  push_cast [-Nat.cast_div_charZero]
  generalize ((k / l : ℕ) : ℝ) = q at *
  field_simp
  ring

omit [NeZero k] in
/-- Against every known rival some list loses with chance at most 1 - anyRate. -/
theorem exists_reply (σ : Policy P.Y l) :
    ∃ s : Fin k → P.Y, ∑ t, (σ t).toReal * meanLose P s t ≤ 1 - anyRate k l := by
  have hr : k % l < l := Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne l))
  have hr' : ((k % l : ℕ) : ℝ) ≤ l := by exact_mod_cast hr.le
  have hl : (0 : ℝ) < l := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne l)
  let w (ρ : (Fin (k / l) → Fin l → P.Y) × (Fin l → P.Y) × Fin l) : ENNReal :=
    (∏ a, σ (ρ.1 a)) * (σ ρ.2.1 * (l : ENNReal)⁻¹)
  let c₀ := ENNReal.ofReal ((l - (k % l : ℕ)) / l)
  let c₁ := ENNReal.ofReal ((k % l : ℕ) / l)
  let a (n : ℕ) : ENNReal := if n = k / l then c₀ else if n = k / l + 1 then c₁ else 0
  have ha (g : ℕ → ENNReal) : ∑ n ∈ Finset.range (k / l + 2), a n * g n =
      c₀ * g (k / l) + c₁ * g (k / l + 1) := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_eq_zero fun n hn ↦ ?_]
    · simp [a]
    · have := Finset.mem_range.1 hn
      have h1 : n ≠ k / l := by omega
      have h2 : n ≠ k / l + 1 := by omega
      simp [a, h1, h2]
  have hsum (g : (Fin (k / l) → Fin l → P.Y) → ENNReal) (g' : (Fin l → P.Y) → Fin l → ENNReal) :
      ∑ ρ, w ρ * (g ρ.1 * g' ρ.2.1 ρ.2.2) = (∑ T, (∏ a, σ (T a)) * g T) *
        ∑ t, σ t * ∑ c, (l : ENNReal)⁻¹ * g' t c := by
    simp_rw [Fintype.sum_prod_type, Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun T _ ↦ Finset.sum_congr rfl fun t _ ↦
      Finset.sum_congr rfl fun c _ ↦ ?_
    simp only [w]
    ring
  have hw : ∑ ρ, w ρ = 1 := by
    have := hsum (fun _ ↦ 1) fun _ _ ↦ 1
    simp only [mul_one] at this
    rw [this, ← Fintype.sum_pow]
    simp [sum_coe, ENNReal.mul_inv_cancel (Nat.cast_ne_zero.2 (NeZero.ne l))]
  have hw' (ρ) : w ρ ≠ ⊤ := ne_top_of_le_ne_top (hw ▸ ENNReal.one_ne_top)
    (Finset.single_le_sum (fun _ _ ↦ bot_le) (Finset.mem_univ ρ))
  have h0 : 0 ≤ 1 - anyRate k l := by
    rw [← one_sub_anyRate]
    have : 0 ≤ (l : ℝ) - (k % l : ℕ) := by linarith
    positivity
  have key := mean_le P w hw' (reply (k := k)) σ (1 - anyRate k l) h0 fun ω ↦ by
    refine (sum_lose_le P σ ω w (reply (k := k)) a (k / l + 2) fun m ↦ ?_).trans (le_of_eq ?_)
    · simp_rw [below_reply]
      rw [hsum (fun T ↦ ∏ a, below P ω (T a) m) fun t c ↦
        ∏ b : Fin (k % l), P.utility (t (c + Fin.ofNat l b)) ω (Iio m), ha]
      simp_rw [← Finset.prod_mul_distrib]
      rw [← Fintype.sum_pow (fun t ↦ σ t * below P ω t m) (k / l)]
      calc _ ≤ (∑ t, σ t * below P ω t m) ^ (k / l) *
            ∑ t, σ t * (c₀ + c₁ * below P ω t m) := by
            gcongr with t
            exact window_le P _ hr.le ω t m
        _ = _ := by
            simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, sum_coe, mul_left_comm _ c₁,
              ← Finset.mul_sum]
            ring
    · rw [ha, ← ENNReal.ofReal_mul (div_nonneg (by linarith) hl.le),
        ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add
          (mul_nonneg (div_nonneg (by linarith) hl.le) (by positivity)) (by positivity),
        one_sub_anyRate]
  by_contra hc
  push Not at hc
  have hw1 : ∑ ρ, (w ρ).toReal = 1 := by rw [← ENNReal.toReal_sum fun ρ _ ↦ hw' ρ, hw]; simp
  have : ∑ ρ, (w ρ).toReal * (1 - anyRate k l) <
      ∑ ρ, (w ρ).toReal * ∑ t, (σ t).toReal * meanLose P (reply (k := k) ρ) t := by
    obtain ⟨ρ, -, hρ⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hw1 ▸ one_ne_zero)
    refine Finset.sum_lt_sum (fun ρ _ ↦ by gcongr; exact (hc _).le) ⟨ρ, Finset.mem_univ _, ?_⟩
    exact mul_lt_mul_of_pos_left (hc _) (lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hρ))
  rw [← Finset.sum_mul, hw1, one_mul] at this
  exact absurd key (not_le.2 this)

/-- Theorem A, lower bound. -/
theorem anyPolicy_lower (k l : ℕ) [NeZero k] [NeZero l] (P : Population.{u}) :
    ∃ π ∈ AnyPolicy P.Y k, ∀ σ ∈ AnyPolicy P.Y l, anyRate k l ≤ winProb P π σ := by
  obtain ⟨x, hx, h⟩ := exists_good
    (fun (x : (Fin k → P.Y) → ℝ) (y : (Fin l → P.Y) → ℝ) ↦
      ∑ s, ∑ t, x s * y t * meanLose P s t) (1 - anyRate k l)
    (fun y _ ↦ by
      simpa only [Finset.mul_sum, mul_assoc] using convexOn_linear fun s ↦
        ∑ t, y t * meanLose P s t)
    (fun y ↦ by fun_prop)
    (fun x _ ↦ by
      have := concaveOn_linear fun t : Fin l → P.Y ↦ ∑ s, x s * meanLose P s t
      convert this using 2 with y
      rw [Finset.sum_comm]
      simp_rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun s _ ↦ by ring)
    (fun x ↦ by fun_prop) fun y hy ↦ by
      obtain ⟨s, hs⟩ := exists_reply P (k := k) (toPMF y hy)
      refine ⟨_, toReal_mem (PMF.pure s), ?_⟩
      rw [Finset.sum_eq_single s]
      · simpa [toPMF_toReal] using hs
      · intro s' _ hs'
        simp [PMF.pure_apply, hs']
      · simp
  refine ⟨toPMF x hx, mem_univ _, fun σ _ ↦ ?_⟩
  have := h _ (toReal_mem σ)
  rw [winProb_eq]
  simp_rw [toPMF_toReal]
  linarith

end AnswerRates
