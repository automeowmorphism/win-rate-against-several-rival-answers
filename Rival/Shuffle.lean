module

public import Rival.IndependentRival

/-!
# Random rankings

Each user likes one of l groups best and orders all answers inside it at random. The rival shows
one random answer of every group.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set

namespace AnswerRates

open scoped Classical in
theorem draw_mem {A B : Type} [Fintype A] [Fintype B] [Nonempty B] (h : B → A) :
    (fun a ↦ (1 / (Fintype.card B : ℝ)) * ∑ b, if h b = a then 1 else 0) ∈ Mixed A := by
  refine ⟨fun a ↦ by positivity, ?_⟩
  have (b : B) : ∑ a, (if h b = a then (1 : ℝ) else 0) = 1 := by
    rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ _)]
  rw [← Finset.mul_sum, Finset.sum_comm]
  simp_rw [this]
  simp

/-- The image of a uniformly random element. -/
noncomputable def draw {A B : Type} [Fintype A] [Fintype B] [Nonempty B] (h : B → A) : PMF A :=
  toPMF _ (draw_mem h)

theorem sum_draw {A B : Type} [Fintype A] [Fintype B] [Nonempty B] (h : B → A) (F : A → ℝ) :
    ∑ a, (draw h a).toReal * F a = (1 / (Fintype.card B : ℝ)) * ∑ b, F (h b) := by
  classical
  simp_rw [draw, toPMF_toReal, mul_assoc, ← Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp

variable {k l N : ℕ} [NeZero k] [NeZero l] [NeZero N]

/-- N answers in each of l groups. -/
abbrev Grouped (l N : ℕ) := Fin l × Fin N

/-- All rankings of the answers. -/
abbrev Rankings (l N : ℕ) := Grouped l N ≃ Fin (Fintype.card (Grouped l N))

instance : Nonempty (Rankings l N) := ⟨Fintype.equivFin _⟩

/-- User (i, τ) puts group i on top and follows τ otherwise. -/
def score (u : Fin l × Rankings l N) (y : Grouped l N) : ℕ :=
  (u.2 y : ℕ) + if y.1 = u.1 then Fintype.card (Grouped l N) else 0

omit [NeZero l] [NeZero N] in
theorem score_injective (u : Fin l × Rankings l N) : Function.Injective (score u) := by
  intro x y h
  have hx := (u.2 x).isLt
  have hy := (u.2 y).isLt
  unfold score at h
  have : u.2 x = u.2 y := Fin.ext (by split_ifs at h <;> omega)
  exact u.2.injective this

omit [NeZero l] [NeZero N] in
/-- Every member of a set is on top equally often. -/
theorem top_count (T : Finset (Grouped l N)) (y : Grouped l N) (hy : y ∈ T) :
    (Fintype.card (Rankings l N) : ℝ) ≤
      T.card * ∑ τ : Rankings l N, if ∀ x ∈ T, τ x ≤ τ y then (1 : ℝ) else 0 := by
  have hsame (z : Grouped l N) (hz : z ∈ T) :
      ∑ τ : Rankings l N, (if ∀ x ∈ T, τ x ≤ τ z then (1 : ℝ) else 0) =
        ∑ τ : Rankings l N, if ∀ x ∈ T, τ x ≤ τ y then (1 : ℝ) else 0 := by
    refine Fintype.sum_equiv ((Equiv.swap y z).equivCongr (Equiv.refl _)) _ _ fun τ ↦ ?_
    have hT (x : Grouped l N) (hx : x ∈ T) : Equiv.swap y z x ∈ T := by
      rw [Equiv.swap_apply_def]
      split_ifs <;> assumption
    congr 1
    simp only [Equiv.equivCongr_apply_apply, Equiv.symm_swap, Equiv.swap_apply_left,
      Equiv.refl_apply, eq_iff_iff]
    exact ⟨fun h x hx ↦ h _ (hT x hx), fun h x hx ↦ by simpa using h _ (hT x hx)⟩
  calc (Fintype.card (Rankings l N) : ℝ) = ∑ τ : Rankings l N, (1 : ℝ) := by simp
    _ ≤ ∑ τ : Rankings l N, ∑ z ∈ T, if ∀ x ∈ T, τ x ≤ τ z then (1 : ℝ) else 0 := by
        gcongr with τ
        obtain ⟨z, hz, h⟩ := T.exists_max_image τ ⟨y, hy⟩
        rw [← Finset.sum_erase_add _ _ hz, ite_eq_left h]
        exact le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ ↦ by positivity)
    _ = _ := by
        rw [Finset.sum_comm, Finset.sum_congr rfl hsame, Finset.sum_const, nsmul_eq_mul]

/-- The rival's best answer is above all of ours. -/
def Beaten {Y : Type} (f : Y → ℕ) (s : Fin k → Y) (t : Fin l → Y) : Prop :=
  ∃ j, ∀ a, f (s a) < f (t j)

omit [NeZero k] [NeZero l] [NeZero N] in
open scoped Classical in
/-- One user group: unless we also show the rival's answer, we lose with chance at least
1 / (n + 1), where n counts our answers in the group. -/
theorem group_count (s : Fin k → Grouped l N) (i : Fin l) (b : Fin N) :
    1 / ((inGroup Prod.fst s i : ℝ) + 1) - (if ∃ a, s a = (i, b) then 1 else 0) ≤
      (1 / (Fintype.card (Rankings l N) : ℝ)) *
        ∑ τ : Rankings l N, if Beaten (score (i, τ)) s (fun j ↦ (j, b)) then 1 else 0 := by
  have hn : (0 : ℝ) < (inGroup Prod.fst s i : ℝ) + 1 := by positivity
  split_ifs with h
  · refine le_trans ?_ (by positivity : (0 : ℝ) ≤ _)
    rw [sub_nonpos, div_le_one hn]
    linarith [(Nat.cast_nonneg (inGroup Prod.fst s i) : (0 : ℝ) ≤ _)]
  let T := insert (i, b) ((Finset.univ.filter fun a ↦ (s a).1 = i).image s)
  have hT : (T.card : ℝ) ≤ (inGroup Prod.fst s i : ℝ) + 1 := by
    have : T.card ≤ inGroup Prod.fst s i + 1 :=
      (Finset.card_insert_le _ _).trans (Nat.add_le_add_right Finset.card_image_le 1)
    exact_mod_cast this
  have hC : (0 : ℝ) < Fintype.card (Rankings l N) := by exact_mod_cast Fintype.card_pos
  rw [sub_zero, div_mul_eq_mul_div, one_mul, div_le_div_iff₀ hn hC, one_mul]
  refine (top_count T (i, b) (Finset.mem_insert_self _ _)).trans ?_
  rw [mul_comm]
  gcongr with τ
  split_ifs with h1 h2 h2
  · exact le_rfl
  · refine absurd ⟨i, fun a ↦ ?_⟩ h2
    have hne : (τ (s a) : ℕ) ≠ τ (i, b) := fun e ↦ h ⟨a, τ.injective (Fin.ext e)⟩
    have hlt := (τ (s a)).isLt
    by_cases ha : (s a).1 = i
    · have := h1 (s a) (Finset.mem_insert_of_mem
        (Finset.mem_image_of_mem s (Finset.mem_filter.2 ⟨Finset.mem_univ a, ha⟩)))
      rw [Fin.le_def] at this
      simp only [score, ha, ite_true]
      omega
    · simp only [score, ha, ite_true, ite_false]
      omega
  · exact zero_le_one
  · exact le_rfl

omit [NeZero k] in
open scoped Classical in
/-- Averaged over users and rivals we lose at least as often as in the exact example, up to an
error k / N. -/
theorem cost_le_beaten (s : Fin k → Grouped l N) :
    cost Prod.fst s - (k : ℝ) / N ≤ (1 / (N : ℝ)) * ∑ b : Fin N,
      (1 / (Fintype.card (Fin l × Rankings l N) : ℝ)) * ∑ u : Fin l × Rankings l N,
        if Beaten (score u) s (fun j ↦ (j, b)) then 1 else 0 := by
  have hl : (0 : ℝ) < l := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne l)
  have hN : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have hC : (0 : ℝ) < Fintype.card (Rankings l N) := by exact_mod_cast Fintype.card_pos
  have hB (i : Fin l) : ∑ b : Fin N, (if ∃ a, s a = (i, b) then (1 : ℝ) else 0) ≤ k := by
    rw [Finset.sum_boole]
    have : (Finset.univ.filter fun b ↦ ∃ a, s a = (i, b)) ⊆
        Finset.univ.image fun a ↦ (s a).2 := fun b hb ↦ by
      obtain ⟨a, ha⟩ := (Finset.mem_filter.1 hb).2
      exact Finset.mem_image.2 ⟨a, Finset.mem_univ a, by rw [ha]⟩
    exact_mod_cast (Finset.card_le_card this).trans (Finset.card_image_le.trans (by simp))
  have hi (i : Fin l) : 1 / ((inGroup Prod.fst s i : ℝ) + 1) - k / N ≤
      (1 / (N : ℝ)) * ∑ b : Fin N, (1 / (Fintype.card (Rankings l N) : ℝ)) *
        ∑ τ : Rankings l N, if Beaten (score (i, τ)) s (fun j ↦ (j, b)) then 1 else 0 := by
    calc _ ≤ (1 / (N : ℝ)) * ∑ b : Fin N, (1 / ((inGroup Prod.fst s i : ℝ) + 1) -
          (if ∃ a, s a = (i, b) then 1 else 0)) := by
          rw [Finset.sum_sub_distrib, mul_sub]
          gcongr
          · simp [hN.ne']
          · rw [div_eq_mul_one_div (k : ℝ), mul_comm (k : ℝ)]
            exact mul_le_mul_of_nonneg_left (hB i) (by positivity)
      _ ≤ _ := by
          gcongr with b
          exact group_count s i b
  calc _ = (1 / (l : ℝ)) * ∑ i, (1 / ((inGroup Prod.fst s i : ℝ) + 1) - k / N) := by
        rw [Finset.sum_sub_distrib, mul_sub, cost]
        simp [hl.ne']
    _ ≤ _ := by
        refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hi i)
          (by positivity)).trans (le_of_eq ?_)
        simp_rw [Fintype.sum_prod_type, Fintype.card_prod, Fintype.card_fin, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun i _ ↦
          Finset.sum_congr rfl fun τ _ ↦ ?_
        push_cast
        field_simp

end AnswerRates
