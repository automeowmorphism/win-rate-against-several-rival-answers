module

public import Rival.Average

/-!
# General preferences: one answer
-/

@[expose] public section

namespace AnswerRates

/-- With one answer: the probability that a copies strictly beat b copies. -/
noncomputable def copies (a b : ℕ) : ℝ :=
  if b = 0 then if a = 0 then 0 else 1 else min 1 (a / (b + 1))

theorem copies_mem (a b : ℕ) : copies a b ∈ Set.Icc (0 : ℝ) 1 := by
  unfold copies
  split_ifs
  · simp
  · simp
  · exact ⟨by positivity, min_le_left _ _⟩

theorem copies_of_pos {b : ℕ} (hb : b ≠ 0) (a : ℕ) : copies a b = min 1 ((a : ℝ) / (b + 1)) := by
  simp [copies, hb]

theorem min_one_add {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    min 1 (x + y) ≤ min 1 x + min 1 y := by
  rcases min_cases (1 : ℝ) x with h1 | h1 <;>
  rcases min_cases (1 : ℝ) y with h2 | h2 <;>
  rw [h1.1, h2.1]
  · exact (min_le_left _ _).trans (by norm_num)
  · exact (min_le_left _ _).trans (by linarith)
  · exact (min_le_left _ _).trans (by linarith)
  · exact min_le_right _ _

theorem copies_add (a a' b : ℕ) : copies (a + a') b ≤ copies a b + copies a' b := by
  rcases eq_or_ne b 0 with rfl | hb
  · unfold copies
    split_ifs <;> first | omega | norm_num
  · simp only [copies_of_pos hb]
    push_cast
    rw [add_div]
    exact min_one_add (by positivity) (by positivity)

theorem copies_one (b : ℕ) : copies 1 b = 1 / ((b : ℝ) + 1) := by
  rcases eq_or_ne b 0 with rfl | hb
  · simp [copies]
  · rw [copies_of_pos hb, Nat.cast_one, min_eq_right]
    rw [div_le_one (by positivity)]
    linarith [(Nat.cast_nonneg b : (0 : ℝ) ≤ b)]

theorem copies_one_sub (b : ℕ) :
    copies 1 b - copies 1 (b + 1) = 1 / (((b : ℝ) + 1) * (b + 1 + 1)) := by
  rw [copies_one, copies_one]
  push_cast
  field_simp
  ring

theorem one_sub_copies (k l : ℕ) [NeZero k] : 1 - copies l k = generalRate k l := by
  rw [copies_of_pos (NeZero.ne k), generalRate, sub_div, div_self (by positivity),
    ← sub_self (1 : ℝ), ← max_sub_sub_left]

/-- The preference with one answer. -/
noncomputable abbrev onePreference : Preference where
  Y := Unit
  strict S T := copies S.card T.card
  weak S T := 1 - copies T.card S.card
  strict_mem _ _ := copies_mem _ _
  weak_mem S T := by
    have := copies_mem T.card S.card
    exact ⟨by linarith [this.2], by linarith [this.1]⟩

/-- Theorem E. For some preference with all of Property 1, no policy at all does better than
the rate of the source. In our example a strict win can be more likely than a weak one, which
Property 1 allows. Theorem F avoids this. -/
theorem generalPreferences_sharp (k l : ℕ) [NeZero k] [NeZero l] :
    ∃ P : Preference, P.Property1 ∧ P.Submodular ∧
      ∀ π : Policy P.Y k, ∃ σ : Policy P.Y l,
        policyProb P.weak π σ ≤ generalRate k l := by
  refine ⟨onePreference, ⟨fun S T ↦ sub_add_cancel _ _, fun p m π σ _ _ _ ↦ ?_,
    fun S₁ S₂ S ↦ ?_⟩, ⟨fun y ↦ ?_, fun y S T h ↦ ?_, fun y S T h z ↦ ?_⟩,
    fun π ↦ ⟨PMF.pure fun _ ↦ (), average_le _ _ _ _ fun s t ↦ ?_⟩⟩
  · refine le_average _ _ _ _ fun s t ↦ ?_
    change _ ≤ 1 - copies (List.ofFn t).length (List.ofFn s).length
    rw [List.length_ofFn, List.length_ofFn, copies_one]
  · change copies (S₁ + S₂).card S.card ≤ _
    rw [Multiset.card_add]
    exact copies_add _ _ _
  · change 1 - copies 1 0 = 0
    simp [copies]
  · have : (S.card : ℝ) ≤ T.card := by exact_mod_cast Multiset.card_le_card h
    change 1 - copies 1 S.card ≤ 1 - copies 1 T.card
    rw [copies_one, copies_one]
    gcongr
  · have : (S.card : ℝ) ≤ T.card := by exact_mod_cast Multiset.card_le_card h
    change 1 - copies 1 (T + {z}).card - (1 - copies 1 T.card) ≤
      1 - copies 1 (S + {z}).card - (1 - copies 1 S.card)
    rw [Multiset.card_add, Multiset.card_add, Multiset.card_singleton,
      sub_sub_sub_cancel_left, sub_sub_sub_cancel_left, copies_one_sub, copies_one_sub]
    gcongr
  · change 1 - copies (List.ofFn t).length (List.ofFn s).length ≤ _
    rw [List.length_ofFn, List.length_ofFn, one_sub_copies]

end AnswerRates
