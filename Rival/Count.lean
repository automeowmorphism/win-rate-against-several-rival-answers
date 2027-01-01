module

public import Rival.LowerIndependent

/-!
# Answers in l groups

The answers are divided into l groups. If against some rival we lose at least with the average chance
of 1 / (n + 1), where n is the number of our answers in a random group, then the two rates are
upper bounds.
-/

@[expose] public section

open MeasureTheory Set

namespace AnswerRates

variable {Y : Type} {k l : ℕ}

/-- The number of our answers in group i. -/
def inGroup (g : Y → Fin l) (s : Fin k → Y) (i : Fin l) : ℕ :=
  (Finset.univ.filter fun a ↦ g (s a) = i).card

/-- The average over the groups of 1 / (n + 1). -/
noncomputable def cost (g : Y → Fin l) (s : Fin k → Y) : ℝ :=
  (1 / (l : ℝ)) * ∑ i, 1 / ((inGroup g s i : ℝ) + 1)

theorem sum_inGroup (g : Y → Fin l) (s : Fin k → Y) : ∑ i, inGroup g s i = k := by
  simpa [inGroup] using (Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (Fin k)))
    (t := Finset.univ) (f := fun a ↦ g (s a)) fun _ _ ↦ Finset.mem_coe.2 (Finset.mem_univ _)).symm

/-- The cost is smallest if the answers are spread as evenly as possible. -/
theorem le_cost [NeZero l] (g : Y → Fin l) (s : Fin k → Y) : 1 - anyRate k l ≤ cost g s := by
  have hl : (0 : ℝ) < l := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne l)
  set q : ℕ := k / l with hq
  have tangent (n : ℕ) : 1 / ((q : ℝ) + 1) - ((n : ℝ) - q) * (1 / ((q + 1) * (q + 2))) ≤
      1 / ((n : ℝ) + 1) := by
    have h : (0 : ℝ) ≤ ((n : ℝ) - q) * ((n : ℝ) - q - 1) := by
      rcases le_or_gt n q with h | h
      · have : (n : ℝ) ≤ q := by exact_mod_cast h
        nlinarith
      · have : (q : ℝ) + 1 ≤ n := by exact_mod_cast h
        nlinarith
    rw [← sub_nonneg]
    have : 1 / ((n : ℝ) + 1) - (1 / ((q : ℝ) + 1) - ((n : ℝ) - q) * (1 / ((q + 1) * (q + 2)))) =
        ((n : ℝ) - q) * ((n : ℝ) - q - 1) / ((n + 1) * ((q + 1) * (q + 2))) := by
      field_simp
      ring
    rw [this]
    positivity
  have hsum : ∑ i, ((inGroup g s i : ℝ)) = k := by exact_mod_cast sum_inGroup g s
  have hk : (k : ℝ) = q * l + (k % l : ℕ) := by exact_mod_cast (Nat.div_add_mod' k l).symm
  calc _ = (1 / (l : ℝ)) * ∑ i, (1 / ((q : ℝ) + 1) -
        ((inGroup g s i : ℝ) - q) * (1 / ((q + 1) * (q + 2)))) := by
        rw [Finset.sum_sub_distrib, ← Finset.sum_mul, Finset.sum_sub_distrib, hsum, hk]
        simp only [anyRate, ← hq, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]
        field_simp
        ring
    _ ≤ _ := by
        rw [cost]
        gcongr
        exact tangent _

/-- For independent draws the average cost is smallest if every group is equally likely. -/
theorem le_sum_cost [NeZero l] [Fintype Y] (g : Y → Fin l) {x : Y → ℝ} (hx : x ∈ Mixed Y) :
    1 - independentRate k l ≤ ∑ s : Fin k → Y, (∏ a, x (s a)) * cost g s := by
  classical
  have hl : (0 : ℝ) < l := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne l)
  let P (i : Fin l) : ℝ := ∑ y, if g y = i then x y else 0
  have hP : ∑ i, P i = 1 := by
    simp only [P]
    rw [Finset.sum_comm]
    simpa using hx.2
  have hP0 (i : Fin l) : 0 ≤ P i :=
    Finset.sum_nonneg fun y _ ↦ by split_ifs <;> simp [hx.1 y]
  have hP1 (i : Fin l) : P i ≤ 1 :=
    hP ▸ Finset.single_le_sum (fun i _ ↦ hP0 i) (Finset.mem_univ i)
  have hint (n : ℕ) : 1 / ((n : ℝ) + 1) = ∫ m in (0 : ℝ)..1, m ^ n := by simp [integral_pow]
  have hgroup (i : Fin l) (m : ℝ) : ∑ s : Fin k → Y, (∏ a, x (s a)) * m ^ inGroup g s i =
      (1 - P i * (1 - m)) ^ k := by
    have h1 (s : Fin k → Y) : (∏ a, x (s a)) * m ^ inGroup g s i =
        ∏ a, x (s a) * (if g (s a) = i then m else 1) := by
      rw [Finset.prod_mul_distrib, inGroup, Finset.prod_ite]
      simp
    simp_rw [h1]
    rw [← Fintype.sum_pow (fun y ↦ x y * (if g y = i then m else 1))]
    congr 1
    simp only [P, Finset.sum_mul]
    trans ∑ y, x y - ∑ y, (if g y = i then x y else 0) * (1 - m)
    · rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      split_ifs <;> ring
    · rw [hx.2]
  have hright : ∑ s : Fin k → Y, (∏ a, x (s a)) * cost g s =
      ∫ m in (0 : ℝ)..1, ∑ i, (1 / (l : ℝ)) * (1 - P i * (1 - m)) ^ k := by
    rw [intervalIntegral.integral_finsetSum fun i _ ↦ by
      apply Continuous.intervalIntegrable; fun_prop]
    simp_rw [← hgroup, cost, hint, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [intervalIntegral.integral_finsetSum fun i _ ↦ by
      apply Continuous.intervalIntegrable; fun_prop]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    ring
  have hleft : 1 - independentRate k l = ∫ m in (0 : ℝ)..1, ((1 / (l : ℝ)) * m + (1 - 1 / l)) ^ k := by
    rw [← one_sub_independentRate]
    simp_rw [add_pow, mul_pow]
    rw [intervalIntegral.integral_finsetSum fun i _ ↦ by
      apply Continuous.intervalIntegrable; fun_prop]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [hint, ← intervalIntegral.integral_const_mul]
    congr 1
    ext m
    ring
  rw [hright, hleft]
  refine intervalIntegral.integral_mono_on zero_le_one
    (by apply Continuous.intervalIntegrable; fun_prop)
    (by apply Continuous.intervalIntegrable; fun_prop) fun m hm ↦ ?_
  have := Real.pow_arith_mean_le_arith_mean_pow Finset.univ (fun _ : Fin l ↦ 1 / (l : ℝ))
    (fun i ↦ 1 - P i * (1 - m)) (fun _ _ ↦ by positivity) (by simp [hl.ne'])
    (fun i _ ↦ by nlinarith [hP1 i, hm.1, hm.2]) k
  refine le_trans (le_of_eq ?_) this
  congr 1
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.sum_mul, hP]
  simp
  field_simp
  ring

/-- Both upper bounds, up to the error e. -/
theorem canHoldTo_of_cost (P : Population.{0}) [NeZero k] [NeZero l] (g : P.Y → Fin l)
    (σ : Policy P.Y l) (e : ℝ)
    (h : ∀ s : Fin k → P.Y, cost g s - e ≤ ∑ t, (σ t).toReal * meanLose P s t) :
    CanHoldTo P k l AnyPolicy AnyPolicy (anyRate k l + e) ∧
      CanHoldTo P k l IndependentPolicy AnyPolicy (independentRate k l + e) := by
  have key (π : Policy P.Y k) : winProb P π σ ≤ 1 - ∑ s, (π s).toReal * cost g s + e := by
    rw [winProb_eq]
    have : ∑ s, (π s).toReal * (cost g s - e) ≤
        ∑ s, ∑ t, (π s).toReal * (σ t).toReal * meanLose P s t := by
      gcongr with s
      simpa only [Finset.mul_sum, mul_assoc] using
        mul_le_mul_of_nonneg_left (h s) ENNReal.toReal_nonneg
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, sum_toReal] at this
    linarith
  refine ⟨fun π _ ↦ ⟨σ, mem_univ _, (key π).trans ?_⟩, fun π ⟨p, hp⟩ ↦ ⟨σ, mem_univ _,
    (key π).trans ?_⟩⟩
  · have : ∑ s, (π s).toReal * (1 - anyRate k l) ≤ ∑ s, (π s).toReal * cost g s := by
      gcongr with s
      exact le_cost g s
    rw [← Finset.sum_mul, sum_toReal] at this
    linarith
  · have := le_sum_cost (k := k) g (toReal_mem p)
    simp_rw [hp.toReal]
    linarith

end AnswerRates
