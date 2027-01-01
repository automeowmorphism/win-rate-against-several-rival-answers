module

public import Rival.Dominate

/-!
# General preferences: the rate for natural ones
-/

@[expose] public section

namespace AnswerRates

section Independent

variable {Y : Type} [Fintype Y] {k : ℕ} {p : PMF Y} {π : Policy Y k}

/-- The probability that two given draws are both z. -/
theorem IsIndependentDraws.sum_two [DecidableEq Y] (h : IsIndependentDraws p π) {i j : Fin k}
    (hij : i ≠ j) (z : Y) :
    ∑ s, (π s).toReal * (if s i = z ∧ s j = z then 1 else 0) =
      (p z).toReal * (p z).toReal := by
  have key (s : Fin k → Y) : (π s).toReal * (if s i = z ∧ s j = z then 1 else 0) =
      ∏ m, (p (s m)).toReal * (if (m = i ∨ m = j) ∧ s m ≠ z then 0 else 1) := by
    rw [h.toReal, Finset.prod_mul_distrib]
    congr 1
    split_ifs with hs
    · refine (Finset.prod_eq_one fun m _ ↦ ?_).symm
      rw [ite_eq_right]
      rintro ⟨rfl | rfl, hm⟩
      exacts [hm hs.1, hm hs.2]
    · rw [not_and_or] at hs
      rcases hs with hs | hs
      · exact (Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hs])).symm
      · exact (Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hs])).symm
  simp_rw [key]
  rw [← Fintype.prod_sum (fun m y ↦ (p y).toReal * (if (m = i ∨ m = j) ∧ y ≠ z then 0 else 1)),
    ← Finset.prod_subset (Finset.subset_univ {i, j}) fun m _ hm ↦ ?_, Finset.prod_pair hij]
  · simp
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    simp [hm, sum_toReal]

/-- Independent draws rarely repeat an answer that is rare. -/
theorem IsIndependentDraws.sum_repeat_le [DecidableEq Y] (h : IsIndependentDraws p π) {δ : ℝ}
    (hδ : 0 ≤ δ) :
    ∑ s, (π s).toReal * (if ∃ i j, i ≠ j ∧ s i = s j ∧ (p (s i)).toReal < δ then 1 else 0) ≤
      k * k * δ := by
  calc _ ≤ ∑ s, (π s).toReal * ∑ i, ∑ j, ∑ z, (if i ≠ j ∧ (p z).toReal < δ then
          (if s i = z ∧ s j = z then 1 else 0) else 0) := by
        gcongr with s
        have h0 : ∀ i j z, (0 : ℝ) ≤ (if i ≠ j ∧ (p z).toReal < δ then
          (if s i = z ∧ s j = z then 1 else 0) else 0) := by
            intro i j z; split_ifs <;> norm_num
        split_ifs with hs
        · obtain ⟨i, j, hij, hs, hp⟩ := hs
          calc (1 : ℝ) = if i ≠ j ∧ (p (s i)).toReal < δ then
                (if s i = s i ∧ s j = s i then 1 else 0) else 0 := by simp [hij, hs, hs ▸ hp]
            _ ≤ _ := Finset.single_le_sum (f := fun z ↦ if i ≠ j ∧ (p z).toReal < δ then
                (if s i = z ∧ s j = z then (1 : ℝ) else 0) else 0)
                (fun z _ ↦ h0 i j z) (Finset.mem_univ (s i))
            _ ≤ _ := Finset.single_le_sum (f := fun j ↦ ∑ z, if i ≠ j ∧ (p z).toReal < δ then
                (if s i = z ∧ s j = z then (1 : ℝ) else 0) else 0)
                (fun j _ ↦ Finset.sum_nonneg fun z _ ↦ h0 i j z) (Finset.mem_univ j)
            _ ≤ _ := Finset.single_le_sum (f := fun i ↦ ∑ j, ∑ z, if i ≠ j ∧ (p z).toReal < δ then
                (if s i = z ∧ s j = z then (1 : ℝ) else 0) else 0)
                (fun i _ ↦ Finset.sum_nonneg fun j _ ↦ Finset.sum_nonneg fun z _ ↦ h0 i j z)
                (Finset.mem_univ i)
        · exact Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
            Finset.sum_nonneg fun z _ ↦ h0 i j z
    _ = ∑ i, ∑ j, ∑ z, if i ≠ j ∧ (p z).toReal < δ then (p z).toReal * (p z).toReal else 0 := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun z _ ↦ ?_
        split_ifs with hc
        · exact h.sum_two hc.1 z
        · simp
    _ ≤ ∑ i : Fin k, ∑ j : Fin k, ∑ z, δ * (p z).toReal := by
        gcongr with i _ j _ z _
        split_ifs with hc
        · gcongr
          exact hc.2.le
        · positivity
    _ = k * k * δ := by
        simp_rw [← Finset.mul_sum, sum_toReal]
        simp
        ring

end Independent

/-- The natural preference on tagged answers. -/
noncomputable abbrev tagPreference (h k : ℕ) : Preference where
  Y := Tagged h
  nonempty := ⟨(0, ⟨∅, by simp⟩)⟩
  strict S T := beats k S T
  weak S T := 1 - beats k T S
  strict_mem _ _ := beats_mem _ _ _
  weak_mem S T := by
    have := beats_mem k T S
    exact ⟨by linarith [this.2], by linarith [this.1]⟩

theorem card_likely_le {Y : Type} [Fintype Y] (p : PMF Y) {h : ℕ} (hh : 0 < h) :
    (Finset.univ.filter fun z ↦ 1 / (h : ℝ) ≤ (p z).toReal).card ≤ h := by
  have h0 : (0 : ℝ) < h := by exact_mod_cast hh
  have : ((Finset.univ.filter fun z ↦ 1 / (h : ℝ) ≤ (p z).toReal).card : ℝ) * (1 / h) ≤ 1 := by
    rw [← nsmul_eq_mul, ← sum_toReal p]
    refine (Finset.card_nsmul_le_sum _ (fun z ↦ (p z).toReal) _ fun z hz ↦
      (Finset.mem_filter.1 hz).2).trans ?_
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦ by positivity
  rw [mul_one_div, div_le_one h0] at this
  exact_mod_cast this

/-- Theorem F. For natural preferences with (1)–(3), independent answers do not guarantee
more than the rate of the source. -/
theorem naturalPreferences_sharp (k l : ℕ) [NeZero k] [NeZero l] :
    ∀ ε : ℝ, 0 < ε → ∃ P : Preference, P.Property1 ∧ P.Natural ∧
      ∀ π ∈ IndependentPolicy P.Y k, ∃ σ : Policy P.Y l,
        policyProb P.weak π σ ≤ generalRate k l + ε := by
  intro ε hε
  obtain ⟨h, hh⟩ := exists_nat_gt ((k : ℝ) * k / ε)
  have h0 : (0 : ℝ) < h := lt_of_le_of_lt (by positivity) hh
  have h0' : 0 < h := by exact_mod_cast h0
  refine ⟨tagPreference h k, ⟨fun S T ↦ sub_add_cancel _ _, fun p m π σ hm _ _ ↦ ?_,
    fun S₁ S₂ S ↦ beats_add _ _ _ _⟩, ⟨fun S T ↦ ?_, fun T ↦ beats_mono_left _ _,
    fun S ↦ beats_anti_right _ _⟩, ?_⟩
  · refine le_average _ _ _ _ fun s t ↦ ?_
    change _ ≤ 1 - beats k (List.ofFn t : Multiset (Tagged h)) (List.ofFn s : Multiset (Tagged h))
    have := beats_singleton k (t 0) (T := (List.ofFn s : Multiset (Tagged h))) (by
      rw [← Multiset.card_pos, Multiset.coe_card, List.length_ofFn]; exact hm)
    rw [Multiset.coe_card, List.length_ofFn] at this
    have ht : (List.ofFn t : Multiset (Tagged h)) = {t 0} := by simp [List.ofFn_succ]
    rw [ht]
    linarith
  · change beats k S T ≤ 1 - beats k T S
    linarith [beats_comm_le k S T]
  · rintro π ⟨p, hp⟩
    obtain ⟨y, hy⟩ := exists_dominates _ (card_likely_le p h0')
    refine ⟨PMF.pure fun _ ↦ y, ?_⟩
    change ∑ s, ∑ t, (π s).toReal * ((PMF.pure fun _ : Fin l ↦ y) t).toReal *
      (1 - beats k (List.ofFn t : Multiset (Tagged h)) (List.ofFn s : Multiset (Tagged h))) ≤ _
    calc _ = ∑ s, (π s).toReal * (1 - beats k (List.ofFn fun _ : Fin l ↦ y : Multiset (Tagged h))
          (List.ofFn s : Multiset (Tagged h))) := by
          refine Finset.sum_congr rfl fun s _ ↦ ?_
          rw [Finset.sum_eq_single fun _ ↦ y]
          · simp
          · intro t _ ht
            simp [PMF.pure_apply, ht]
          · simp
      _ ≤ ∑ s, (π s).toReal * (generalRate k l + if ∃ i j, i ≠ j ∧ s i = s j ∧
          (p (s i)).toReal < 1 / h then 1 else 0) := by
          gcongr with s
          have hr : 0 ≤ generalRate k l := le_max_left _ _
          split_ifs with hs
          · linarith [(beats_mem k (List.ofFn fun _ : Fin l ↦ y : Multiset (Tagged h))
              (List.ofFn s : Multiset (Tagged h))).1]
          · push Not at hs
            have hc : (List.ofFn s : Multiset (Tagged h)).card = k := by simp
            rw [add_zero, ← one_sub_copies, copies_of_pos (NeZero.ne k), beats_of_le (by
              rw [← Multiset.card_pos, hc]; exact Nat.pos_of_ne_zero (NeZero.ne k)) hc.le]
            gcongr
            have : l = Multiset.count y (List.ofFn fun _ : Fin l ↦ y : Multiset (Tagged h)) := by
              simp
            conv_lhs => rw [this]
            refine count_le_best fun z hz ↦ hy z ?_
            rw [Finset.mem_filter]
            refine ⟨Finset.mem_univ _, ?_⟩
            rw [Multiset.coe_count, ← List.duplicate_iff_two_le_count,
              List.duplicate_iff_exists_distinct_get] at hz
            obtain ⟨i, j, hij, hi, hj⟩ := hz
            rw [List.get_ofFn] at hi hj
            have := hs _ _ (by
              intro he
              exact hij.ne (by simpa using he)) (hi.symm.trans hj)
            rwa [← hi] at this
      _ = generalRate k l + ∑ s, (π s).toReal * (if ∃ i j, i ≠ j ∧ s i = s j ∧
          (p (s i)).toReal < 1 / h then 1 else 0) := by
          simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, sum_toReal, one_mul]
      _ ≤ generalRate k l + k * k * (1 / h) := by
          gcongr
          exact hp.sum_repeat_le (by positivity)
      _ ≤ _ := by
          gcongr
          rw [mul_one_div, div_le_iff₀ h0]
          rw [div_lt_iff₀ hε] at hh
          linarith

end AnswerRates
