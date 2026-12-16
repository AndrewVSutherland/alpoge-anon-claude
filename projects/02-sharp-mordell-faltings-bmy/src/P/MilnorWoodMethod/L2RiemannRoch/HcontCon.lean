import P.MilnorWoodMethod.L2RiemannRoch.SaturationPointCount

noncomputable section

namespace Arithmetic.MilnorWood.CountImpl

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal
open Hyperbolic (Space detIdentity)

namespace hcontCon

theorem polynomialIdentity_2 (l : ModelCondition) (sc : TopologicalSpaceSpaceCondition_13) (pc : TopologicalSpaceDimCondition) {X : Type} [TopologicalSpace X]
    (C : SpaceMvPolynomialIsCoveringMapOnData X 1) (B : X → ℝ) (m : ℕ) (hC : C.MvPolynomialEvalCondition) (hB : C.LinearIndependentCondition B) (hm : 1 ≤ m) :
    dim (C.countableLeIntermediateField (B + ((m + 1 : ℕ) : ℝ) • C.α)) = dim (C.countableLeIntermediateField (B + (m : ℝ) • C.α)) + C.asIdealEqP := by
  have h1 := sc 0 X C B m hC hB hm
  have h2 := (l.slice 0 X C hC).1
  obtain ⟨a, ha1Impl, ha2Impl⟩ := (h1.and h2).exists
  obtain ⟨hs, hd, -⟩ := (l.slice 0 X C hC).2 a ha2Impl
  rw [ha1Impl, pc X _ _ hs, hd]

theorem supportEqHeight {k : ℕ} (β : Fin k → Option ℂ) (e : Fin k → ℕ) (a : Fin k → ℤ) :
    ∑ i, (2 * (a i - elimInProof_54 (β i) (e i)) + e i - 1) =
      2 * ∑ i, a i - ∑ i, elimInProof_54 (β i) (e i) + 2 * ∑ i with β i = none, (e i : ℤ) := by
  have key : ∀ i, 2 * (a i - elimInProof_54 (β i) (e i)) + e i - 1 =
      2 * a i - elimInProof_54 (β i) (e i) + 2 * if β i = none then (e i : ℤ) else 0 := by
    intro i
    cases β i <;> simp [elimInProof_54] <;> ring
  simp only [key, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_filter]

end hcontCon

theorem hcontCon : ModelConditionCondition_88 := by
  intro l sc pc om lc X _ C k β e σ r B m hC hE hB hm
  obtain ⟨-, -, -, -, -, hValuationIdentity_21, -, -, primeFactorsInProof_6⟩ := l.detIdentityZeroLeOne 1 X C hC
  obtain ⟨-, -, hordImpl, -, hdegImpl, hsum, -⟩ := l.sliceInProof_2 X C k β e σ r hC hE
  have hInt : C.IsCoveringMapOnCondition B := ⟨B, 0, hB, hValuationIdentity_21, by simp⟩
  choose a ha using fun i => hordImpl B i hInt
  have hcont : ContinuousOn B C.Ω := (primeFactorsInProof_6 B (Submodule.subset_span hB)).1
  have hNatDegreeEqNatDegreeMulLe : C.transcendentalEqFinrank B = -∑ i, (a i : ℝ) :=
    (l.degree X C hC).1 _ _ (hdegImpl B (fun i => (a i : ℝ)) hcont ha)
  have hnone : ∑ i with β i = none, e i = C.asIdealEqP := hsum none (by simp)
  have hHcontIdentity_2 := (om X C k β e σ r B hC hE hcont).2 a
  have expInProof_151 := lc X C k β e σ r (fun i => a i - elimInProof_54 (β i) (e i)) hC hE
  have logHeightLeFinrank : ∀ᶠ M : ℕ in atTop, 2 * (dim (C.countableLeIntermediateField (B + (M : ℝ) • C.α)) : ℤ) =
      2 * M * C.asIdealEqP - 2 * ∑ i, a i + ∑ i, elimInProof_54 (β i) (e i) := by
    filter_upwards [expInProof_151] with M hM
    rw [hHcontIdentity_2 M ha, hM, hcontCon.supportEqHeight]
    have : (∑ i with β i = none, (e i : ℤ)) = C.asIdealEqP := by exact_mod_cast hnone
    rw [this]
    ring
  set g : ℕ → ℤ := fun j => 2 * (dim (C.countableLeIntermediateField (B + (j : ℝ) • C.α)) : ℤ) - 2 * j * C.asIdealEqP with hg
  have hstepImpl : ∀ j, g (m + j) = g m := by
    intro j
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [← ih, ← add_assoc]
      simp only [hg]
      rw [hcontCon.polynomialIdentity_2 l sc pc C B (m + j) hC hB (by omega)]
      push_cast
      ring
  obtain ⟨M, hM, monicInProof_38⟩ := (logHeightLeFinrank.and (eventually_ge_atTop m)).exists
  have hGLeM : g M = g m := by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le monicInProof_38
    exact hstepImpl j
  have hZImpl : 2 * (dim (C.countableLeIntermediateField (B + (m : ℝ) • C.α)) : ℤ) =
      2 * m * C.asIdealEqP - 2 * ∑ i, a i + ∑ i, elimInProof_54 (β i) (e i) := by
    simp only [hg] at hGLeM
    linarith
  have hR := congrArg (fun z : ℤ => (z : ℝ)) hZImpl
  push_cast at hR
  rw [hNatDegreeEqNatDegreeMulLe]
  linarith

end Arithmetic.MilnorWood.CountImpl
