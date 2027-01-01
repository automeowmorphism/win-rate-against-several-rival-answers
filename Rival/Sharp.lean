module

public import Rival.Shuffle

/-!
# Theorem D: strict rankings and Plackett–Luce preferences approach both rates
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set

namespace AnswerRates

variable {k l N : ℕ} [NeZero k] [NeZero l] [NeZero N]

/-- Every injective score is realised by a ranking. -/
theorem exists_ranking {Y : Type} [Fintype Y] (f : Y → ℕ) (hf : Function.Injective f) :
    ∃ ρ : Y ≃ Fin (Fintype.card Y), ∀ x y, f x < f y → ρ x < ρ y := by
  let _ : LinearOrder Y := LinearOrder.lift' f hf
  exact ⟨(Fintype.orderIsoFinOfCardEq Y rfl).symm.toEquiv,
    fun x y h ↦ (Fintype.orderIsoFinOfCardEq Y rfl).symm.lt_iff_lt.2 h⟩

omit [NeZero k] [NeZero l] in
/-- With fixed utilities, the side with the largest one wins. -/
theorem lose_dirac {P : Population.{0}} {ω : P.Ω} {f : P.Y → ℕ}
    (h : ∀ y, P.utility y ω = Measure.dirac (f y : ℝ)) (s : Fin k → P.Y) (t : Fin l → P.Y)
    (hb : Beaten f s t) : lose P ω s t = 1 := by
  refine le_antisymm (lose_le_one P ω s t) ?_
  have : Measure.pi (laws P ω s t) {fun i ↦ (f (Sum.elim s t i) : ℝ)} = 1 := by
    rw [Measure.pi_singleton]
    simp [laws, h]
  rw [← this]
  refine measure_mono (singleton_subset_iff.2 ?_)
  obtain ⟨j, hj⟩ := hb
  exact ⟨j, fun a ↦ by simpa using hj a⟩

theorem integral_users {I : Type} [Fintype I] (p : PMF I) (F : I → ℝ) :
    ∫ i, F i ∂(@PMF.toMeasure _ ⊤ p) = ∑ i, (p i).toReal * F i :=
  @PMF.integral_eq_sum I ⊤ (@MeasurableSingletonClass.mk I ⊤ fun _ ↦ trivial) _ _ _ _ _ p F

theorem CanHoldTo.mono {P : Population.{0}} {ours rivals : PolicyClass} {f g : ℝ}
    (h : CanHoldTo P k l ours rivals f) (hfg : f ≤ g) : CanHoldTo P k l ours rivals g :=
  fun π hπ ↦ let ⟨σ, hσ, h⟩ := h π hπ; ⟨σ, hσ, h.trans hfg⟩

/-- The rival shows the same random position of every group. -/
noncomputable def groupRival (l N : ℕ) [NeZero N] : Policy (Grouped l N) l :=
  draw fun (b : Fin N) (j : Fin l) ↦ (j, b)

omit [NeZero k] in
open scoped Classical in
theorem cost_le_groupRival (M : (Fin k → Grouped l N) → (Fin l → Grouped l N) → ℝ) (e : ℝ)
    (h : ∀ s t, (1 / (Fintype.card (Fin l × Rankings l N) : ℝ)) * (∑ u : Fin l × Rankings l N,
      if Beaten (score u) s t then 1 else 0) - e ≤ M s t) (s : Fin k → Grouped l N) :
    cost Prod.fst s - (k / N + e) ≤ ∑ t, (groupRival l N t).toReal * M s t := by
  have hN : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  rw [groupRival, sum_draw, Fintype.card_fin]
  have h1 : (1 / (N : ℝ)) * ∑ b : Fin N,
      ((1 / (Fintype.card (Fin l × Rankings l N) : ℝ)) * (∑ u : Fin l × Rankings l N,
        if Beaten (score u) s (fun j ↦ (j, b)) then 1 else 0) - e) ≤
      (1 / (N : ℝ)) * ∑ b : Fin N, M s (fun j ↦ (j, b)) := by
    gcongr with b
    exact h s _
  refine le_trans ?_ h1
  have h2 := cost_le_beaten s
  rw [Finset.sum_sub_distrib, mul_sub]
  have h3 : (1 / (N : ℝ)) * ∑ _b : Fin N, e = e := by simp [hN.ne']
  rw [h3]
  linarith

/-- The ranking of a user. -/
noncomputable def userRanking (u : Fin l × Rankings l N) : Rankings l N :=
  (exists_ranking (score u) (score_injective u)).choose

omit [NeZero k] [NeZero l] [NeZero N] in
theorem beaten_userRanking {u : Fin l × Rankings l N} {s : Fin k → Grouped l N}
    {t : Fin l → Grouped l N} (h : Beaten (score u) s t) :
    Beaten (fun y ↦ (userRanking u y : ℕ)) s t := by
  obtain ⟨j, hj⟩ := h
  exact ⟨j, fun a ↦ (exists_ranking (score u) (score_injective u)).choose_spec _ _ (hj a)⟩

omit [NeZero k] in
open scoped Classical in
theorem ranking_meanLose (s : Fin k → Grouped l N) (t : Fin l → Grouped l N) :
    (1 / (Fintype.card (Fin l × Rankings l N) : ℝ)) * (∑ u : Fin l × Rankings l N,
      if Beaten (score u) s t then 1 else 0) - 0 ≤
      meanLose (rankingPopulation (draw (userRanking (l := l) (N := N)))) s t := by
  have h1 : meanLose (rankingPopulation (draw (userRanking (l := l) (N := N)))) s t =
      ∑ ρ, (draw (userRanking (l := l) (N := N)) ρ).toReal *
        (lose (rankingPopulation (draw (userRanking (l := l) (N := N)))) ρ s t).toReal :=
    integral_users (I := Rankings l N) _ _
  rw [h1, sum_draw, sub_zero]
  gcongr with u
  split_ifs with h
  · have := lose_dirac (P := rankingPopulation (draw (userRanking (l := l) (N := N))))
      (ω := userRanking u) (f := fun y ↦ (userRanking u y : ℕ)) (fun _ ↦ rfl) s t
      (beaten_userRanking h)
    exact (congrArg ENNReal.toReal this).ge
  · exact ENNReal.toReal_nonneg

/-- Theorem D. Populations of strict rankings approach both rates. -/
theorem rankings_sharp (k l : ℕ) [NeZero k] [NeZero l] :
    ApproximatelySharp (fun P ↦
      ∃ (Y : Type) (_ : Fintype Y) (_ : Nonempty Y)
          (p : PMF (Y ≃ Fin (Fintype.card Y))),
        P = rankingPopulation p) k l := by
  intro ε hε
  obtain ⟨n, hn⟩ := exists_nat_gt ((k : ℝ) / ε)
  have hN : (k : ℝ) / (n + 1 : ℕ) ≤ ε := by
    rw [div_lt_iff₀ hε] at hn
    rw [div_le_iff₀ (by positivity)]
    push_cast
    nlinarith
  obtain ⟨h1, h2⟩ := canHoldTo_of_cost (k := k)
    (rankingPopulation (draw (userRanking (l := l) (N := n + 1)))) Prod.fst (groupRival l (n + 1)) _
    (cost_le_groupRival _ 0 ranking_meanLose)
  exact ⟨_, ⟨_, _, _, _, rfl⟩, h1.mono (by linarith), h2.mono (by linarith)⟩

/-- With rewards R times a score, the side with the largest score wins almost surely. -/
theorem winGiven_scaled {Y I : Type} [Fintype Y] [Nonempty Y] [Fintype I] (p : PMF I)
    (f : I → Y → ℕ) {R : ℝ} (hR : 0 ≤ R) (i : I) (s : Fin k → Y) (t : Fin l → Y)
    (h : Beaten (f i) s t) :
    winGiven (plackettLucePopulation p fun i y ↦ R * f i y) i s t ≤ k * Real.exp (-R) := by
  rw [plackettLuce_winGiven]
  obtain ⟨j, hj⟩ := h
  have hB : Real.exp (R * f i (t j)) ≤ ∑ b, Real.exp (R * f i (t b)) :=
    Finset.single_le_sum (f := fun b ↦ Real.exp (R * f i (t b)))
      (fun _ _ ↦ (Real.exp_pos _).le) (Finset.mem_univ j)
  have hA0 : 0 ≤ ∑ a, Real.exp (R * f i (s a)) := Finset.sum_nonneg fun _ _ ↦ (Real.exp_pos _).le
  have hB0 := Real.exp_pos (R * f i (t j))
  have hA : ∑ a, Real.exp (R * f i (s a)) ≤ k * (Real.exp (-R) * Real.exp (R * f i (t j))) := by
    calc _ ≤ ∑ _a : Fin k, Real.exp (-R) * Real.exp (R * f i (t j)) := by
          gcongr with a
          rw [← Real.exp_add]
          gcongr
          have : (f i (s a) : ℝ) + 1 ≤ f i (t j) := by exact_mod_cast hj a
          nlinarith
      _ = _ := by simp
  rw [div_le_iff₀ (by linarith)]
  refine hA.trans ?_
  rw [mul_assoc]
  gcongr
  linarith

open scoped Classical in
theorem plackettLuce_meanLose {R : ℝ} (hR : 0 ≤ R) (s : Fin k → Grouped l N)
    (t : Fin l → Grouped l N) :
    (1 / (Fintype.card (Fin l × Rankings l N) : ℝ)) * (∑ u : Fin l × Rankings l N,
      if Beaten (score u) s t then 1 else 0) - k * Real.exp (-R) ≤
      meanLose (plackettLucePopulation (draw (id : Fin l × Rankings l N → _))
        fun u y ↦ R * score u y) s t := by
  set P := plackettLucePopulation (draw (id : Fin l × Rankings l N → _)) fun u y ↦ R * score u y
    with hP
  have hC : (0 : ℝ) < Fintype.card (Fin l × Rankings l N) := by exact_mod_cast Fintype.card_pos
  have h1 : meanLose P s t = ∑ u : Fin l × Rankings l N,
      (draw (id : Fin l × Rankings l N → _) u).toReal * (lose P u s t).toReal :=
    integral_users (I := Fin l × Rankings l N) _ _
  have h2 : (k : ℝ) * Real.exp (-R) = (1 / (Fintype.card (Fin l × Rankings l N) : ℝ)) *
      ∑ _u : Fin l × Rankings l N, k * Real.exp (-R) := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp
  rw [h1, sum_draw, h2, ← mul_sub, ← Finset.sum_sub_distrib]
  gcongr with u
  split_ifs with h
  · have := winGiven_scaled (draw (id : Fin l × Rankings l N → _)) score hR u s t h
    have h3 := winGiven_eq P u s t
    simp only [id]
    linarith
  · have : 0 ≤ k * Real.exp (-R) := by positivity
    have h3 : 0 ≤ (lose P u s t).toReal := ENNReal.toReal_nonneg
    simp only [id]
    linarith

/-- Theorem D. Mixtures of Plackett–Luce preferences approach both rates. -/
theorem plackettLuce_sharp (k l : ℕ) [NeZero k] [NeZero l] :
    ApproximatelySharp (fun P ↦
      ∃ (Y : Type) (_ : Fintype Y) (_ : Nonempty Y)
          (I : Type) (_ : Fintype I) (p : PMF I) (r : I → Y → ℝ),
        P = plackettLucePopulation p r) k l := by
  intro ε hε
  have hk : (0 : ℝ) < k := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne k)
  obtain ⟨n, hn⟩ := exists_nat_gt ((k : ℝ) / (ε / 2))
  have hn0 : (0 : ℝ) < n := lt_of_le_of_lt (by positivity) hn
  rw [div_lt_iff₀ (by positivity)] at hn
  have hN : (k : ℝ) / (n + 1 : ℕ) ≤ ε / 2 := by
    rw [div_le_iff₀ (by positivity)]
    push_cast
    nlinarith
  have hR : (k : ℝ) * Real.exp (-n) ≤ ε / 2 := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
    nlinarith [Real.add_one_le_exp (n : ℝ)]
  obtain ⟨h1, h2⟩ := canHoldTo_of_cost (k := k)
    (plackettLucePopulation (draw (id : Fin l × Rankings l (n + 1) → _))
      fun u y ↦ (n : ℝ) * score u y) Prod.fst (groupRival l (n + 1)) _
    (cost_le_groupRival _ _ (plackettLuce_meanLose hn0.le))
  exact ⟨_, ⟨_, _, _, _, _, _, _, rfl⟩, h1.mono (by linarith), h2.mono (by linarith)⟩

end AnswerRates
