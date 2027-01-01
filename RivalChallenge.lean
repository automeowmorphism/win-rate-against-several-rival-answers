module

public import Mathlib

/-!
# Win rate against several rival answers

We show `k` answers and a rival shows `l` answers. How often can we guarantee that a random user
finds one of our answers at least as good as all of the rival's? Ties count for us.

The question is from Cai and Zheng, "Asymptotic Universal Alignment", arXiv 2601.08777,
Section 5.1, called "the source" below.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace AnswerRates

universe u

/-- A finite nonempty answer set, a distribution of users, and the utility
distribution of each answer conditional on the user. -/
structure Population where
  Y : Type
  [answers : Fintype Y]
  [nonempty : Nonempty Y]
  Ω : Type u
  [meas : MeasurableSpace Ω]
  users : ProbabilityMeasure Ω
  utility : Y → Kernel Ω ℝ
  markov : ∀ y, IsMarkovKernel (utility y)

attribute [instance] Population.answers Population.nonempty
  Population.meas Population.markov

/-- A policy is a probability distribution on lists of answers. -/
abbrev Policy (Y : Type) (k : ℕ) :=
  PMF (Fin k → Y)

/-- A class of policies specifies the allowed distributions for each
answer set and list length. -/
abbrev PolicyClass :=
  (Y : Type) → (k : ℕ) → Set (Policy Y k)

/-- All distributions on lists are allowed. -/
def AnyPolicy : PolicyClass :=
  fun _ _ ↦ Set.univ

/-- The k answers of the policy are independent draws from p. -/
def IsIndependentDraws {Y : Type} {k : ℕ} (p : PMF Y) (π : Policy Y k) : Prop :=
  ∀ s : Fin k → Y, π s = ∏ i : Fin k, p (s i)

/-- The entries are independent draws from a common distribution on answers. -/
def IndependentPolicy : PolicyClass :=
  fun Y _ ↦ {π | ∃ p : PMF Y, IsIndependentDraws p π}

/-- Given the user and both lists, draw a fresh independent utility at
every position. We win if one of ours is at least every rival utility. -/
noncomputable def winGiven (P : Population.{u})
    {k l : ℕ} [NeZero k] [NeZero l]
    (ω : P.Ω) (s : Fin k → P.Y) (t : Fin l → P.Y) : ℝ :=
  let μ : (Fin k ⊕ Fin l) → Measure ℝ :=
    fun i ↦ P.utility (Sum.elim s t i) ω
  (Measure.pi μ
    {v : (Fin k ⊕ Fin l) → ℝ |
      ∃ i : Fin k, ∀ j : Fin l, v (Sum.inr j) ≤ v (Sum.inl i)}).toReal

/-- The win probability, averaging over the two independently sampled
lists and the common user. -/
noncomputable def winProb (P : Population.{u})
    {k l : ℕ} [NeZero k] [NeZero l]
    (π : Policy P.Y k) (σ : Policy P.Y l) : ℝ :=
  ∑ s, ∑ t, (π s).toReal * (σ t).toReal *
    (∫ ω, winGiven P ω s t ∂(P.users : Measure P.Ω))

/-- In this population, every allowed policy can be held to at most f
by some allowed rival. -/
def CanHoldTo (P : Population.{u})
    (k l : ℕ) [NeZero k] [NeZero l]
    (ours rivals : PolicyClass) (f : ℝ) : Prop :=
  ∀ π ∈ ours P.Y k, ∃ σ ∈ rivals P.Y l,
    winProb P π σ ≤ f

/-- Every population admits one policy guaranteeing f against every rival,
and some population admits no policy guaranteeing more than f. -/
def IsOptimalRate (k l : ℕ) [NeZero k] [NeZero l]
    (ours rivals : PolicyClass) (f : ℝ) : Prop :=
  (∀ P : Population.{u},
    ∃ π ∈ ours P.Y k, ∀ σ ∈ rivals P.Y l,
      f ≤ winProb P π σ) ∧
  ∃ P : Population.{0}, CanHoldTo P k l ours rivals f

/-- The rate for arbitrary policies: `q / (q + 1) + r / (l (q + 1) (q + 2))`, where `q` is the
quotient and `r` the remainder of `k` by `l`. -/
noncomputable def anyRate (k l : ℕ) : ℝ :=
  let q : ℝ := (k / l : ℕ)
  let r : ℝ := (k % l : ℕ)
  q / (q + 1) + r / ((l : ℝ) * (q + 1) * (q + 2))

/-- The rate for independent answers: `1 - l (1 - (1 - 1 / l) ^ (k + 1)) / (k + 1)`. -/
noncomputable def independentRate (k l : ℕ) : ℝ :=
  1 - (l : ℝ) * (1 - (1 - 1 / (l : ℝ)) ^ (k + 1)) /
    ((k : ℝ) + 1)

/-- Theorem A. Arbitrary policies against arbitrary rivals. -/
theorem anyPolicy_rate (k l : ℕ) [NeZero k] [NeZero l] :
    IsOptimalRate.{u} k l AnyPolicy AnyPolicy (anyRate k l) := by
  sorry

/-- Theorem B. Independent policies against arbitrary rivals. -/
theorem independentPolicy_rate (k l : ℕ) [NeZero k] [NeZero l] :
    IsOptimalRate.{u} k l IndependentPolicy AnyPolicy (independentRate k l) := by
  sorry

/-- Theorem C. Against independent rivals, both policy classes have
the same rate. -/
theorem independentRival_rate (k l : ℕ) [NeZero k] [NeZero l] :
    IsOptimalRate.{u} k l AnyPolicy IndependentPolicy
      ((k : ℝ) / ((k : ℝ) + (l : ℝ))) ∧
    IsOptimalRate.{u} k l IndependentPolicy IndependentPolicy
      ((k : ℝ) / ((k : ℝ) + (l : ℝ))) := by
  sorry

/-- Each user is a strict ranking. Every copy of an answer has its
position as utility, with higher positions preferred. -/
noncomputable def rankingPopulation {Y : Type} [Fintype Y] [Nonempty Y]
    (p : PMF (Y ≃ Fin (Fintype.card Y))) : Population.{0} where
  Y := Y
  Ω := Y ≃ Fin (Fintype.card Y)
  meas := ⊤
  users := ⟨@PMF.toMeasure _ ⊤ p, @PMF.toMeasure.isProbabilityMeasure _ ⊤ p⟩
  utility y := @Kernel.mk _ _ ⊤ _ (fun ρ ↦ Measure.dirac ((ρ y).val : ℝ)) measurable_from_top
  markov _ := ⟨fun _ ↦ Measure.dirac.isProbabilityMeasure⟩

/-- The standard Gumbel law is the law of `-log (-log U)` for U
uniform on (0, 1). -/
noncomputable def standardGumbel : Measure ℝ :=
  (volume.restrict (Set.Ioo (0 : ℝ) 1)).map
    (fun u ↦ -Real.log (-Real.log u))

instance : IsProbabilityMeasure standardGumbel := by
  have : IsProbabilityMeasure (volume.restrict (Set.Ioo (0 : ℝ) 1)) := ⟨by simp⟩
  exact (Measure.isProbabilityMeasure_map_iff (by fun_prop)).2 inferInstance

/-- Given the user type, each copy has its reward plus fresh
standard Gumbel noise. -/
noncomputable def plackettLucePopulation
    {Y I : Type} [Fintype Y] [Nonempty Y] [Fintype I]
    (p : PMF I) (r : I → Y → ℝ) : Population.{0} where
  Y := Y
  Ω := I
  meas := ⊤
  users := ⟨@PMF.toMeasure _ ⊤ p, @PMF.toMeasure.isProbabilityMeasure _ ⊤ p⟩
  utility y := @Kernel.mk _ _ ⊤ _ (fun i ↦ standardGumbel.map (fun x ↦ r i y + x)) measurable_from_top
  markov _ := ⟨fun _ ↦ (Measure.isProbabilityMeasure_map_iff (by fun_prop)).2 inferInstance⟩

/-- Given the user type, each list wins in proportion to the sum
of its exponentiated rewards, counting every copy. -/
theorem plackettLuce_winGiven
    {Y I : Type} [Fintype Y] [Nonempty Y] [Fintype I]
    (p : PMF I) (r : I → Y → ℝ)
    {k l : ℕ} [NeZero k] [NeZero l]
    (i : I) (s : Fin k → Y) (t : Fin l → Y) :
    winGiven (plackettLucePopulation p r) i s t =
      (∑ a : Fin k, Real.exp (r i (s a))) /
        ((∑ a : Fin k, Real.exp (r i (s a))) +
          (∑ b : Fin l, Real.exp (r i (t b)))) := by
  sorry

/-- For every positive error, one population of the specified kind
witnesses both upper bounds to within that error. -/
def ApproximatelySharp (kind : Population.{0} → Prop)
    (k l : ℕ) [NeZero k] [NeZero l] : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∃ P : Population.{0}, kind P ∧
      CanHoldTo P k l AnyPolicy AnyPolicy (anyRate k l + ε) ∧
      CanHoldTo P k l IndependentPolicy AnyPolicy (independentRate k l + ε)

/-- Theorem D. Populations of strict rankings approach both rates. -/
theorem rankings_sharp (k l : ℕ) [NeZero k] [NeZero l] :
    ApproximatelySharp (fun P ↦
      ∃ (Y : Type) (_ : Fintype Y) (_ : Nonempty Y)
          (p : PMF (Y ≃ Fin (Fintype.card Y))),
        P = rankingPopulation p) k l := by
  sorry

/-- Theorem D. Mixtures of Plackett–Luce preferences approach both rates. -/
theorem plackettLuce_sharp (k l : ℕ) [NeZero k] [NeZero l] :
    ApproximatelySharp (fun P ↦
      ∃ (Y : Type) (_ : Fintype Y) (_ : Nonempty Y)
          (I : Type) (_ : Fintype I) (p : PMF I) (r : I → Y → ℝ),
        P = plackettLucePopulation p r) k l := by
  sorry

section GeneralPreferences

/-- A preference gives the probabilities of strictly beating and
being at least as good as another multiset of answers. -/
structure Preference where
  Y : Type
  [answers : Fintype Y]
  [nonempty : Nonempty Y]
  strict : Multiset Y → Multiset Y → ℝ
  weak : Multiset Y → Multiset Y → ℝ
  strict_mem : ∀ S T, strict S T ∈ Set.Icc (0 : ℝ) 1
  weak_mem : ∀ S T, weak S T ∈ Set.Icc (0 : ℝ) 1

attribute [instance] Preference.answers Preference.nonempty

/-- Average a comparison over independent draws from the two policies,
forgetting the order of each list. -/
noncomputable def policyProb {Y : Type} [Fintype Y]
    (f : Multiset Y → Multiset Y → ℝ)
    {k l : ℕ} (π : Policy Y k) (σ : Policy Y l) : ℝ :=
  ∑ s, ∑ t, (π s).toReal * (σ t).toReal *
    f (List.ofFn s : Multiset Y) (List.ofFn t : Multiset Y)

/-- Conditions (1)–(3) of Property 1 in the source. Averaging `antisymmetry` gives the
same identity for any two policies. -/
structure Preference.Property1 (P : Preference) : Prop where
  antisymmetry : ∀ S T, P.weak S T + P.strict T S = 1
  many_against_one : ∀ (p : PMF P.Y) (k : ℕ) (π : Policy P.Y k) (σ : Policy P.Y 1), 1 ≤ k →
    IsIndependentDraws p π → IsIndependentDraws p σ →
      1 - 1 / ((k : ℝ) + 1) ≤ policyProb P.weak π σ
  subadditivity : ∀ S₁ S₂ S,
    P.strict (S₁ + S₂) S ≤ P.strict S₁ S + P.strict S₂ S

/-- Condition (4) of Property 1 in the source: against one fixed answer, no answers never win,
more answers help, and each further answer helps less. -/
structure Preference.Submodular (P : Preference) : Prop where
  empty : ∀ y : P.Y, P.weak 0 {y} = 0
  monotone : ∀ y : P.Y, Monotone (fun S ↦ P.weak S {y})
  decreasing_increments :
    ∀ (y : P.Y) (S T : Multiset P.Y), S ≤ T → ∀ z : P.Y,
      P.weak (T + {z}) {y} - P.weak T {y} ≤
        P.weak (S + {z}) {y} - P.weak S {y}

/-- Strict wins are no more likely than weak wins. Adding answers
helps our side and hurts the rival's side. -/
def Preference.Natural (P : Preference) : Prop :=
  (∀ S T, P.strict S T ≤ P.weak S T) ∧
  (∀ T, Monotone (fun S ↦ P.strict S T)) ∧
  ∀ S, Antitone (P.strict S)

/-- The rate `max 0 ((k + 1 - l) / (k + 1))` of the source for general preferences. -/
noncomputable def generalRate (k l : ℕ) : ℝ :=
  max 0 (((k : ℝ) + 1 - (l : ℝ)) / ((k : ℝ) + 1))

/-- Theorem E. For some preference with all of Property 1, no policy at all does better than
the rate of the source. In our example a strict win can be more likely than a weak one, which
Property 1 allows. Theorem F avoids this. -/
theorem generalPreferences_sharp (k l : ℕ) [NeZero k] [NeZero l] :
    ∃ P : Preference, P.Property1 ∧ P.Submodular ∧
      ∀ π : Policy P.Y k, ∃ σ : Policy P.Y l,
        policyProb P.weak π σ ≤ generalRate k l := by
  sorry

/-- Theorem F. For natural preferences with (1)–(3), independent answers do not guarantee
more than the rate of the source. -/
theorem naturalPreferences_sharp (k l : ℕ) [NeZero k] [NeZero l] :
    ∀ ε : ℝ, 0 < ε → ∃ P : Preference, P.Property1 ∧ P.Natural ∧
      ∀ π ∈ IndependentPolicy P.Y k, ∃ σ : Policy P.Y l,
        policyProb P.weak π σ ≤ generalRate k l + ε := by
  sorry

end GeneralPreferences

end AnswerRates
