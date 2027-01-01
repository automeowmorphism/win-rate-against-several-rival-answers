module

public import Rival.General

/-!
# General preferences: natural ones

A finite set of answers with an asymmetric relation in which any h answers are dominated by one.
-/

@[expose] public section

namespace AnswerRates

/-- An answer is a number together with a set of at most h numbers. -/
abbrev Tagged (h : ℕ) := Fin (h * h + 1) × {A : Finset (Fin (h * h + 1)) // A.card ≤ h}

/-- The set of y contains the number of z, and the set of z does not contain the number of y. -/
def Dominates {h : ℕ} (y z : Tagged h) : Prop := z.1 ∈ y.2.1 ∧ y.1 ∉ z.2.1

instance {h : ℕ} (y z : Tagged h) : Decidable (Dominates y z) := by
  unfold Dominates; infer_instance

theorem Dominates.asymm {h : ℕ} {y z : Tagged h} (hy : Dominates y z) : ¬ Dominates z y :=
  fun hz ↦ hz.2 hy.1

theorem exists_dominates {h : ℕ} (H : Finset (Tagged h)) (hH : H.card ≤ h) :
    ∃ y : Tagged h, ∀ z ∈ H, Dominates y z := by
  have hU : (H.biUnion fun z ↦ z.2.1).card < (Finset.univ : Finset (Fin (h * h + 1))).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    calc _ ≤ H.card * h := Finset.card_biUnion_le_card_mul _ _ _ fun z _ ↦ z.2.2
      _ ≤ h * h := Nat.mul_le_mul_right _ hH
      _ < _ := Nat.lt_succ_self _
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_notMem_of_card_lt_card hU
  refine ⟨(i, ⟨H.image Prod.fst, Finset.card_image_le.trans hH⟩), fun z hz ↦
    ⟨Finset.mem_image_of_mem _ hz, fun h ↦ hi (Finset.mem_biUnion.2 ⟨z, hz, h⟩)⟩⟩

variable {h : ℕ}

/-- The largest multiplicity in S of an answer that dominates every repeated answer of T. -/
def best (S T : Multiset (Tagged h)) : ℕ :=
  (Finset.univ.filter fun y ↦ ∀ z, 2 ≤ T.count z → Dominates y z).sup S.count

theorem count_le_best {S T : Multiset (Tagged h)} {y : Tagged h}
    (hy : ∀ z, 2 ≤ T.count z → Dominates y z) : S.count y ≤ best S T :=
  Finset.le_sup (f := S.count) (by simpa using hy)

theorem best_le {S T : Multiset (Tagged h)} {m : ℕ}
    (hm : ∀ y, (∀ z, 2 ≤ T.count z → Dominates y z) → S.count y ≤ m) : best S T ≤ m :=
  Finset.sup_le fun y hy ↦ hm y (by simpa using hy)

theorem exists_best {S T : Multiset (Tagged h)} (hb : 0 < best S T) :
    ∃ y, (∀ z, 2 ≤ T.count z → Dominates y z) ∧ S.count y = best S T := by
  by_contra hc
  push Not at hc
  have : best S T ≤ best S T - 1 := best_le fun y hy ↦ by
    have := lt_of_le_of_ne (count_le_best (S := S) hy) (hc y hy)
    omega
  omega

theorem best_le_card (S T : Multiset (Tagged h)) : best S T ≤ S.card :=
  best_le fun _ _ ↦ Multiset.count_le_card _ _

/-- The probability that S strictly beats T. -/
noncomputable def beats (k : ℕ) (S T : Multiset (Tagged h)) : ℝ :=
  if T = 0 then if S = 0 then 0 else 1
  else if k < T.card then 0 else min 1 ((best S T : ℝ) / (k + 1))

theorem beats_mem (k : ℕ) (S T : Multiset (Tagged h)) : beats k S T ∈ Set.Icc (0 : ℝ) 1 := by
  unfold beats
  split_ifs
  · simp
  · simp
  · simp
  · exact ⟨by positivity, min_le_left _ _⟩

theorem beats_of_le {k : ℕ} {S T : Multiset (Tagged h)} (hT : T ≠ 0) (hk : T.card ≤ k) :
    beats k S T = min 1 ((best S T : ℝ) / (k + 1)) := by
  simp [beats, hT, hk.not_gt]

theorem beats_zero_left (k : ℕ) (T : Multiset (Tagged h)) : beats k 0 T = 0 := by
  have : best 0 T = 0 := Nat.le_zero.1 (best_le_card 0 T)
  simp [beats, this]

theorem beats_add (k : ℕ) (S S' T : Multiset (Tagged h)) :
    beats k (S + S') T ≤ beats k S T + beats k S' T := by
  rcases eq_or_ne T 0 with rfl | hT
  · by_cases h1 : S = 0 <;> by_cases h2 : S' = 0 <;> simp [beats, h1, h2]
  rcases lt_or_ge k T.card with hk | hk
  · simp [beats, hT, hk]
  rw [beats_of_le hT hk, beats_of_le hT hk, beats_of_le hT hk]
  refine le_trans ?_ (min_one_add (by positivity) (by positivity))
  rw [← add_div]
  gcongr
  exact_mod_cast best_le fun y hy ↦ by
    rw [Multiset.count_add]
    exact add_le_add (count_le_best hy) (count_le_best hy)

theorem beats_mono_left (k : ℕ) (T : Multiset (Tagged h)) : Monotone fun S ↦ beats k S T := by
  intro S S' hS
  change beats k S T ≤ beats k S' T
  rcases eq_or_ne T 0 with rfl | hT
  · by_cases h2 : S' = 0
    · have : S = 0 := by simpa [h2] using hS
      simp [this, h2]
    · simpa [beats, h2] using (beats_mem k S 0).2
  rcases lt_or_ge k T.card with hk | hk
  · simp [beats, hT, hk]
  rw [beats_of_le hT hk, beats_of_le hT hk]
  gcongr
  exact best_le fun y hy ↦ (Multiset.count_le_of_le _ hS).trans (count_le_best hy)

theorem beats_anti_right (k : ℕ) (S : Multiset (Tagged h)) : Antitone (beats k S) := by
  intro T T' hT
  rcases eq_or_ne S 0 with rfl | hS
  · rw [beats_zero_left]
    exact (beats_mem _ _ _).1
  rcases eq_or_ne T 0 with rfl | hT0
  · have : beats k S 0 = 1 := by simp [beats, hS]
    rw [this]
    exact (beats_mem _ _ _).2
  have hT0' : T' ≠ 0 := by
    rintro rfl
    exact hT0 (by simpa using hT)
  rcases lt_or_ge k T'.card with hk | hk
  · simpa [beats, hT0', hk] using (beats_mem k S T).1
  rw [beats_of_le hT0' hk, beats_of_le hT0 ((Multiset.card_le_card hT).trans hk)]
  gcongr
  exact best_le fun y hy ↦ count_le_best fun z hz ↦ hy z (hz.trans (Multiset.count_le_of_le _ hT))

theorem beats_singleton (k : ℕ) (y : Tagged h) {T : Multiset (Tagged h)} (hT : T ≠ 0) :
    beats k {y} T ≤ 1 / ((T.card : ℝ) + 1) := by
  rcases lt_or_ge k T.card with hk | hk
  · simp only [beats, hT, hk, ite_true, ite_false]
    positivity
  rw [beats_of_le hT hk]
  refine (min_le_right _ _).trans ?_
  have : best {y} T ≤ 1 := by simpa using best_le_card {y} T
  gcongr
  exact_mod_cast this

theorem beats_comm_le (k : ℕ) (S T : Multiset (Tagged h)) : beats k S T + beats k T S ≤ 1 := by
  rcases eq_or_ne S 0 with rfl | hS
  · rw [beats_zero_left, zero_add]
    exact (beats_mem _ _ _).2
  rcases eq_or_ne T 0 with rfl | hT
  · rw [beats_zero_left, add_zero]
    exact (beats_mem _ _ _).2
  rcases lt_or_ge k T.card with hk | hk
  · have : beats k S T = 0 := by simp [beats, hT, hk]
    rw [this, zero_add]
    exact (beats_mem _ _ _).2
  rcases lt_or_ge k S.card with hk' | hk'
  · have : beats k T S = 0 := by simp [beats, hS, hk']
    rw [this, add_zero]
    exact (beats_mem _ _ _).2
  have h1 := (best_le_card S T).trans hk'
  have h2 := (best_le_card T S).trans hk
  have key : best S T + best T S ≤ k + 1 := by
    by_contra hc
    obtain ⟨y, hy, hy'⟩ := exists_best (S := S) (T := T) (by omega)
    obtain ⟨z, hz, hz'⟩ := exists_best (S := T) (T := S) (by omega)
    exact (hy z (by omega)).asymm (hz y (by omega))
  rw [beats_of_le hT hk, beats_of_le hS hk']
  calc _ ≤ (best S T : ℝ) / (k + 1) + (best T S : ℝ) / (k + 1) :=
        add_le_add (min_le_right _ _) (min_le_right _ _)
    _ = ((best S T + best T S : ℕ) : ℝ) / (k + 1) := by push_cast; ring
    _ ≤ 1 := by
        rw [div_le_one (by positivity)]
        exact_mod_cast key

end AnswerRates
