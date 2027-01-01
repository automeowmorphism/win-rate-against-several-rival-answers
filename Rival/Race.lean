module

public import Rival.Average

/-!
# Races between independent draws

Two groups of independent real numbers; the second group wins if its largest number is larger than
every number of the first group.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set

namespace AnswerRates

variable {ι κ : Type} [Fintype ι] [Fintype κ]

/-- Some number of the second group is larger than all of the first group. -/
def loseSet (ι κ : Type) : Set (ι ⊕ κ → ℝ) :=
  {v | ∃ j, ∀ i, v (Sum.inl i) < v (Sum.inr j)}

theorem measurableSet_loseSet : MeasurableSet (loseSet ι κ) := by
  have : loseSet ι κ = ⋃ j, ⋂ i, {v | v (Sum.inl i) < v (Sum.inr j)} := by
    ext v; simp [loseSet]
  rw [this]
  exact .iUnion fun j ↦ .iInter fun i ↦
    measurableSet_lt (measurable_pi_apply _) (measurable_pi_apply _)

/-- The largest of finitely many numbers. -/
noncomputable def top [Nonempty κ] (z : κ → ℝ) : ℝ := Finset.univ.sup' Finset.univ_nonempty z

omit [Fintype ι] in
theorem mem_loseSet [Nonempty κ] {v : ι ⊕ κ → ℝ} :
    v ∈ loseSet ι κ ↔ ∀ i, v (Sum.inl i) < top fun j ↦ v (Sum.inr j) := by
  constructor
  · rintro ⟨j, hj⟩ i
    exact (hj i).trans_le (Finset.le_sup' (fun j ↦ v (Sum.inr j)) (Finset.mem_univ j))
  · intro h
    obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty fun j ↦ v (Sum.inr j)
    exact ⟨j, fun i ↦ hj ▸ h i⟩

theorem measurable_top [Nonempty κ] : Measurable (top : (κ → ℝ) → ℝ) := by
  have := Finset.measurable_sup' (s := (Finset.univ : Finset κ)) Finset.univ_nonempty
    (f := fun j (z : κ → ℝ) ↦ z j) fun j _ ↦ measurable_pi_apply j
  convert this using 1
  ext z
  simp [top, Finset.sup'_apply]

/-- The second group wins with probability equal to the average of the chance that all of the
first group stay below its largest number. -/
theorem pi_loseSet [Nonempty κ] (μ : ι ⊕ κ → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)] :
    Measure.pi μ (loseSet ι κ) =
      ∫⁻ z, ∏ i, μ (Sum.inl i) (Iio (top z)) ∂Measure.pi fun j ↦ μ (Sum.inr j) := by
  have h := (measurePreserving_sumPiEquivProdPi_symm μ)
  rw [← h.measure_preimage measurableSet_loseSet.nullMeasurableSet,
    Measure.prod_apply_symm (h.measurable measurableSet_loseSet)]
  refine lintegral_congr fun z ↦ ?_
  rw [← Measure.pi_pi]
  congr 1
  ext x
  simp [mem_loseSet, MeasurableEquiv.sumPiEquivProdPi, Equiv.sumPiEquivProdPi]

/-- If all draws have the same law, the second group wins at most in proportion to its size. -/
theorem iid_loseSet_le (k l : ℕ) [NeZero l] (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    Measure.pi (fun _ : Fin k ⊕ Fin l ↦ ν) (loseSet (Fin k) (Fin l)) ≤
      ENNReal.ofReal ((l : ℝ) / (k + l)) := by
  have hl : 0 < l := Nat.pos_of_ne_zero (NeZero.ne l)
  have : NeZero (k + l) := ⟨by omega⟩
  let σ (c : Fin (k + l)) : Fin k ⊕ Fin l ≃ Fin k ⊕ Fin l :=
    (finSumFinEquiv.trans (Equiv.addRight c)).trans finSumFinEquiv.symm
  let P := Measure.pi fun _ : Fin k ⊕ Fin l ↦ ν
  have hσ (c : Fin (k + l)) : MeasurePreserving (fun v : Fin k ⊕ Fin l → ℝ ↦ v ∘ σ c) P P := by
    simpa using! (measurePreserving_piCongrLeft (fun _ ↦ ν) (σ c)).symm
  have hsum : ∑ c, P ((fun v ↦ v ∘ σ c) ⁻¹' loseSet (Fin k) (Fin l)) =
      (k + l : ℕ) * P (loseSet (Fin k) (Fin l)) := by
    simp_rw [(hσ _).measure_preimage measurableSet_loseSet.nullMeasurableSet]
    simp
  have hle : ∑ c, P ((fun v ↦ v ∘ σ c) ⁻¹' loseSet (Fin k) (Fin l)) ≤ l := by
    classical
    calc _ = ∫⁻ v, ∑ c, ((fun v ↦ v ∘ σ c) ⁻¹' loseSet (Fin k) (Fin l)).indicator 1 v ∂P := by
          rw [lintegral_finsetSum _ fun c _ ↦
            measurable_one.indicator ((hσ c).measurable measurableSet_loseSet)]
          simp_rw [lintegral_indicator_one ((hσ _).measurable measurableSet_loseSet)]
      _ ≤ ∫⁻ _, l ∂P := by
          refine lintegral_mono fun v ↦ ?_
          have : Nonempty (Fin k ⊕ Fin l) := ⟨Sum.inr ⟨0, hl⟩⟩
          obtain ⟨m, hm⟩ := Finite.exists_max v
          have key : ∀ c, ((fun v ↦ v ∘ σ c) ⁻¹' loseSet (Fin k) (Fin l)).indicator 1 v ≤
              if ∃ j, σ c (Sum.inr j) = m then (1 : ENNReal) else 0 := by
            intro c
            by_cases hv : v ∈ (fun v ↦ v ∘ σ c) ⁻¹' loseSet (Fin k) (Fin l)
            swap
            · rw [Set.indicator_of_notMem hv]
              exact bot_le
            rw [Set.indicator_of_mem hv]
            obtain ⟨j, hj⟩ := hv
            rcases hs : (σ c).symm m with i | j'
            · exact absurd (hj i) (not_lt.2 (by
                have := hm (σ c (Sum.inr j))
                rwa [← (σ c).apply_symm_apply m, hs] at this))
            · rw [ite_eq_left ⟨j', by rw [← hs, Equiv.apply_symm_apply]⟩]
              rfl
          refine (Finset.sum_le_sum fun c _ ↦ key c).trans ?_
          rw [Finset.sum_boole]
          norm_cast
          calc _ ≤ (Finset.univ.image fun j : Fin l ↦
                finSumFinEquiv m - finSumFinEquiv (Sum.inr j : Fin k ⊕ Fin l)).card := by
                refine Finset.card_le_card fun c hc ↦ ?_
                obtain ⟨j, hj⟩ := (Finset.mem_filter.1 hc).2
                refine Finset.mem_image.2 ⟨j, Finset.mem_univ _, ?_⟩
                rw [← hj]
                simp [σ]
            _ ≤ l := Finset.card_image_le.trans (by simp)
      _ = l := by simp
  rw [hsum] at hle
  have h0 : (0 : ℝ) < k + l := by positivity
  rw [ENNReal.ofReal_div_of_pos h0, ENNReal.ofReal_natCast,
    ENNReal.le_div_iff_mul_le (by simp [h0]) (by simp), mul_comm]
  convert hle using 2
  push_cast
  rw [ENNReal.ofReal_add (by positivity) (by positivity)]
  simp

/-- The chance that n further draws all stay below a random draw. -/
theorem lintegral_pow_le (n : ℕ) (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    ∫⁻ m, ν (Iio m) ^ n ∂ν ≤ ENNReal.ofReal (1 / ((n : ℝ) + 1)) := by
  have h := iid_loseSet_le n 1 ν
  rw [pi_loseSet] at h
  have h2 := (measurePreserving_funUnique ν (Fin 1)).lintegral_comp
    (f := fun m ↦ ν (Iio m) ^ n) (by
      exact (Monotone.measurable fun a b hab ↦ measure_mono (Iio_subset_Iio hab)).pow_const n)
  rw [← h2]
  convert h using 1
  · refine lintegral_congr fun z ↦ ?_
    simp [top]
  · simp

end AnswerRates
