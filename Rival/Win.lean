module

public import Rival.Race
public import Mathlib.Topology.Sion

/-!
# Win probabilities

We lose if some rival utility is larger than all of ours. For one user we compute the chance to
lose by drawing one side first.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set

namespace AnswerRates

universe u

variable (P : Population.{u}) {k l : ℕ} [NeZero k] [NeZero l]

/-- The laws of all utilities, given the user and both lists. -/
noncomputable abbrev laws {k l : ℕ} (ω : P.Ω) (s : Fin k → P.Y) (t : Fin l → P.Y)
    (i : Fin k ⊕ Fin l) : Measure ℝ := P.utility (Sum.elim s t i) ω

/-- The chance to lose, given the user and both lists. -/
noncomputable def lose {k l : ℕ} (ω : P.Ω) (s : Fin k → P.Y) (t : Fin l → P.Y) : ENNReal :=
  Measure.pi (laws P ω s t) (loseSet (Fin k) (Fin l))

/-- The chance to lose, given both lists. -/
noncomputable def meanLose {k l : ℕ} (s : Fin k → P.Y) (t : Fin l → P.Y) : ℝ :=
  ∫ ω, (lose P ω s t).toReal ∂(P.users : Measure P.Ω)

omit [NeZero k] [NeZero l] in
theorem lose_le_one (ω : P.Ω) (s : Fin k → P.Y) (t : Fin l → P.Y) : lose P ω s t ≤ 1 := prob_le_one

omit [NeZero k] [NeZero l] in
theorem measurable_lose (s : Fin k → P.Y) (t : Fin l → P.Y) :
    Measurable fun ω ↦ lose P ω s t := by
  have : Measurable fun ω ↦ Measure.pi (laws P ω s t) := by
    refine Measurable.measure_of_isPiSystem_of_isProbabilityMeasure
      generateFrom_pi.symm isPiSystem_pi ?_
    rintro _ ⟨B, hB, rfl⟩
    simp_rw [Measure.pi_pi]
    exact Finset.measurable_prod _ fun i _ ↦ (P.utility _).measurable_coe (hB i (mem_univ i))
  exact (Measure.measurable_coe measurableSet_loseSet).comp this

omit [NeZero k] [NeZero l] in
theorem integrable_lose (s : Fin k → P.Y) (t : Fin l → P.Y) :
    Integrable (fun ω ↦ (lose P ω s t).toReal) (P.users : Measure P.Ω) := by
  refine Integrable.of_bound (measurable_lose P s t).ennreal_toReal.aestronglyMeasurable 1
    (.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using lose_le_one P ω s t)

theorem winGiven_eq (ω : P.Ω) (s : Fin k → P.Y) (t : Fin l → P.Y) :
    winGiven P ω s t = 1 - (lose P ω s t).toReal := by
  have : {v : (Fin k ⊕ Fin l) → ℝ | ∃ i : Fin k, ∀ j : Fin l, v (Sum.inr j) ≤ v (Sum.inl i)} =
      (loseSet (Fin k) (Fin l))ᶜ := by
    ext v
    rw [mem_compl_iff, mem_loseSet]
    push Not
    simp [top]
  change (Measure.pi (laws P ω s t) _).toReal = _
  rw [this, prob_compl_eq_one_sub measurableSet_loseSet,
    ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top]
  rfl

theorem integral_winGiven (s : Fin k → P.Y) (t : Fin l → P.Y) :
    ∫ ω, winGiven P ω s t ∂(P.users : Measure P.Ω) = 1 - meanLose P s t := by
  simp_rw [winGiven_eq]
  rw [integral_sub (integrable_const _) (integrable_lose P s t)]
  simp [meanLose]

theorem winProb_eq (π : Policy P.Y k) (σ : Policy P.Y l) :
    winProb P π σ = 1 - ∑ s, ∑ t, (π s).toReal * (σ t).toReal * meanLose P s t := by
  simp_rw [winProb, integral_winGiven, mul_sub, Finset.sum_sub_distrib, mul_one,
    ← Finset.mul_sum, sum_toReal, mul_one, sum_toReal]

omit [NeZero k] in
/-- Draw the rival's utilities first. -/
theorem lose_eq (ω : P.Ω) (s : Fin k → P.Y) (t : Fin l → P.Y) :
    lose P ω s t = ∫⁻ z, ∏ i, P.utility (s i) ω (Iio (top z))
      ∂Measure.pi fun j ↦ P.utility (t j) ω :=
  pi_loseSet _

/-- The probability distributions on a finite set, as functions. -/
def Mixed (A : Type) [Fintype A] : Set (A → ℝ) := {x | (∀ a, 0 ≤ x a) ∧ ∑ a, x a = 1}

theorem convex_mixed (A : Type) [Fintype A] : Convex ℝ (Mixed A) := by
  intro x hx y hy a b ha hb hab
  refine ⟨fun i ↦ add_nonneg (mul_nonneg ha (hx.1 i)) (mul_nonneg hb (hy.1 i)), ?_⟩
  simp [Finset.sum_add_distrib, ← Finset.mul_sum, hx.2, hy.2, hab]

theorem isCompact_mixed (A : Type) [Fintype A] : IsCompact (Mixed A) := by
  refine (isCompact_univ_pi fun _ : A ↦ isCompact_Icc (a := (0 : ℝ)) (b := 1)).of_isClosed_subset
    ?_ fun x hx a _ ↦ ⟨hx.1 a, ?_⟩
  · convert (isClosed_iInter fun a : A ↦ isClosed_le
      (continuous_const (y := (0 : ℝ))) (continuous_apply a)).inter
      (isClosed_eq (continuous_finsetSum Finset.univ fun a _ ↦ continuous_apply a)
        (continuous_const (y := (1 : ℝ))))
    ext
    simp [Mixed]
  · exact hx.2 ▸ Finset.single_le_sum (fun a _ ↦ hx.1 a) (Finset.mem_univ a)

/-- A mixed strategy as a policy. -/
noncomputable def toPMF {A : Type} [Fintype A] (x : A → ℝ) (hx : x ∈ Mixed A) : PMF A :=
  PMF.ofFintype (fun a ↦ ENNReal.ofReal (x a)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg fun a _ ↦ hx.1 a, hx.2, ENNReal.ofReal_one])

theorem toPMF_toReal {A : Type} [Fintype A] (x : A → ℝ) (hx : x ∈ Mixed A) (a : A) :
    (toPMF x hx a).toReal = x a := by
  simp [toPMF, hx.1 a]

theorem toReal_mem {A : Type} [Fintype A] (p : PMF A) :
    (fun a ↦ (p a).toReal) ∈ Mixed A := ⟨fun _ ↦ ENNReal.toReal_nonneg, sum_toReal p⟩

/-- Minimax: if every strategy of the rival has a good reply, some strategy is good against all. -/
theorem exists_good {A B : Type} [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]
    (f : (A → ℝ) → (B → ℝ) → ℝ) (c : ℝ)
    (hx : ∀ y ∈ Mixed B, ConvexOn ℝ (Mixed A) fun x ↦ f x y)
    (hx' : ∀ y, Continuous fun x ↦ f x y)
    (hy : ∀ x ∈ Mixed A, ConcaveOn ℝ (Mixed B) (f x))
    (hy' : ∀ x, Continuous (f x))
    (h : ∀ y ∈ Mixed B, ∃ x ∈ Mixed A, f x y ≤ c) :
    ∃ x ∈ Mixed A, ∀ y ∈ Mixed B, f x y ≤ c := by
  have neA : (Mixed A).Nonempty := ⟨_, toReal_mem (PMF.pure (Classical.arbitrary A))⟩
  have neB : (Mixed B).Nonempty := ⟨_, toReal_mem (PMF.pure (Classical.arbitrary B))⟩
  obtain ⟨a, ha, b, hb, hab⟩ := Sion.exists_isSaddlePointOn (f := f) neA (convex_mixed A)
    (isCompact_mixed A) (fun y _ ↦ (hx' y).lowerSemicontinuous.lowerSemicontinuousOn _)
    (fun y hyB ↦ (hx y hyB).quasiconvexOn) (convex_mixed B) neB (isCompact_mixed B)
    (fun x _ ↦ (hy' x).upperSemicontinuous.upperSemicontinuousOn _)
    (fun x hxA ↦ (hy x hxA).quasiconcaveOn)
  obtain ⟨x, hxA, hxc⟩ := h b hb
  exact ⟨a, ha, fun y hyB ↦ (hab x hxA y hyB).trans hxc⟩

end AnswerRates
