module
public import P.Framework.GaussianModelRealization.PartitionPaths.NegMulLogHright

@[expose] public section

open scoped BigOperators

noncomputable section

namespace ArtinLSeries.Filter.SpaceMvPolynomialIsCoveringMapOnData

theorem cardBound_227 {Ω α : Type*} [Fintype Ω] [Nonempty Ω] (Y : Ω → α) (s : Finset α)
    (hs : ∀ ω, Y ω ∈ s) (Φ : α → ℝ) :
    ArithmeticProofFramework.ContinuousDifferentiableCondition.H Y ≤ (∑ ω, Φ (Y ω)) / Fintype.card Ω + Real.log (∑ a ∈ s, Real.exp (-Φ a)) := by
  classical
  set N : ℝ := (Fintype.card Ω : ℝ) with hN
  have hNpos : 0 < N := by rw [hN]; exact_mod_cast Fintype.card_pos
  set I := Finset.univ.image Y with hI
  set Z : ℝ := ∑ a ∈ s, Real.exp (-Φ a) with hZImpl
  have hIs : I ⊆ s := by
    intro a ha
    obtain ⟨ω, -, rfl⟩ := Finset.mem_image.mp ha
    exact hs ω
  obtain ⟨dimInProof_29⟩ := (inferInstance : Nonempty Ω)
  have hAlgebraMapEqBy_3 : 0 < Z := Finset.sum_pos (fun a _ => Real.exp_pos _) ⟨Y dimInProof_29, hs dimInProof_29⟩
  have hpr : ∀ a, ArithmeticProofFramework.ContinuousDifferentiableCondition.degreeOfEqMinpoly (fun ω => Y ω = a) = ((Finset.univ.filter fun ω => Y ω = a).card : ℝ) / N := by
    intro a
    unfold ArithmeticProofFramework.ContinuousDifferentiableCondition.degreeOfEqMinpoly
    congr 3
  have hPPos : ∀ a ∈ I, 0 < ArithmeticProofFramework.ContinuousDifferentiableCondition.degreeOfEqMinpoly (fun ω => Y ω = a) := by
    intro a ha
    obtain ⟨ω, -, rfl⟩ := Finset.mem_image.mp ha
    rw [hpr]
    apply div_pos _ hNpos
    exact_mod_cast Finset.card_pos.mpr ⟨ω, by simp⟩
  have spanUniv_33 : (∑ ω, Φ (Y ω)) / N = ∑ a ∈ I, ArithmeticProofFramework.ContinuousDifferentiableCondition.degreeOfEqMinpoly (fun ω => Y ω = a) * Φ a := by
    rw [Finset.sum_comp, Finset.sum_div]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [hpr, nsmul_eq_mul]
    field_simp
  have honeImpl : ∑ a ∈ I, ArithmeticProofFramework.ContinuousDifferentiableCondition.degreeOfEqMinpoly (fun ω => Y ω = a) = 1 := by
    have h := Finset.card_eq_sum_card_image Y (Finset.univ : Finset Ω)
    simp_rw [hpr, ← Finset.sum_div]
    rw [div_eq_one_iff_eq hNpos.ne', hN, Finset.card_univ.symm.trans h]
    push_cast
    rfl
  have hptImpl : ∀ a ∈ I, Real.negMulLog (ArithmeticProofFramework.ContinuousDifferentiableCondition.degreeOfEqMinpoly (fun ω => Y ω = a)) ≤
      ArithmeticProofFramework.ContinuousDifferentiableCondition.degreeOfEqMinpoly (fun ω => Y ω = a) * Φ a + ArithmeticProofFramework.ContinuousDifferentiableCondition.degreeOfEqMinpoly (fun ω => Y ω = a) * Real.log Z
        + (Real.exp (-Φ a) / Z - ArithmeticProofFramework.ContinuousDifferentiableCondition.degreeOfEqMinpoly (fun ω => Y ω = a)) := by
    intro a ha
    set p := ArithmeticProofFramework.ContinuousDifferentiableCondition.degreeOfEqMinpoly (fun ω => Y ω = a)
    have hp : 0 < p := hPPos a ha
    have hp' : p ≠ 0 := hp.ne'
    have hx : 0 < Real.exp (-Φ a) / (Z * p) := div_pos (Real.exp_pos _) (mul_pos hAlgebraMapEqBy_3 hp)
    have differentiableOnEqExp := Real.log_le_sub_one_of_pos hx
    rw [Real.log_div (Real.exp_pos _).ne' (mul_pos hAlgebraMapEqBy_3 hp).ne', Real.log_exp,
      Real.log_mul hAlgebraMapEqBy_3.ne' hp.ne'] at differentiableOnEqExp
    have h2 := mul_le_mul_of_nonneg_left differentiableOnEqExp hp.le
    have h3 : p * (Real.exp (-Φ a) / (Z * p) - 1) = Real.exp (-Φ a) / Z - p := by
      field_simp
    rw [h3] at h2
    rw [Real.negMulLog]
    nlinarith [h2]
  have hExpIdentity_60 : ∑ a ∈ I, Real.exp (-Φ a) ≤ Z :=
    Finset.sum_le_sum_of_subset_of_nonneg hIs (fun a _ _ => (Real.exp_pos _).le)
  have hH : ArithmeticProofFramework.ContinuousDifferentiableCondition.H Y = ∑ a ∈ I, Real.negMulLog (ArithmeticProofFramework.ContinuousDifferentiableCondition.degreeOfEqMinpoly (fun ω => Y ω = a)) := by
    unfold ArithmeticProofFramework.ContinuousDifferentiableCondition.H
    rfl
  rw [hH, spanUniv_33]
  calc ∑ a ∈ I, Real.negMulLog (ArithmeticProofFramework.ContinuousDifferentiableCondition.degreeOfEqMinpoly (fun ω => Y ω = a))
      ≤ ∑ a ∈ I, (ArithmeticProofFramework.ContinuousDifferentiableCondition.degreeOfEqMinpoly (fun ω => Y ω = a) * Φ a + ArithmeticProofFramework.ContinuousDifferentiableCondition.degreeOfEqMinpoly (fun ω => Y ω = a) * Real.log Z
        + (Real.exp (-Φ a) / Z - ArithmeticProofFramework.ContinuousDifferentiableCondition.degreeOfEqMinpoly (fun ω => Y ω = a))) := Finset.sum_le_sum hptImpl
    _ = ∑ a ∈ I, ArithmeticProofFramework.ContinuousDifferentiableCondition.degreeOfEqMinpoly (fun ω => Y ω = a) * Φ a + Real.log Z
        + ((∑ a ∈ I, Real.exp (-Φ a)) / Z - 1) := by
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
        honeImpl, ← Finset.sum_div, one_mul]
    _ ≤ ∑ a ∈ I, ArithmeticProofFramework.ContinuousDifferentiableCondition.degreeOfEqMinpoly (fun ω => Y ω = a) * Φ a + Real.log Z := by
      have : (∑ a ∈ I, Real.exp (-Φ a)) / Z ≤ 1 := (div_le_one hAlgebraMapEqBy_3).mpr hExpIdentity_60
      linarith

end ArtinLSeries.Filter.SpaceMvPolynomialIsCoveringMapOnData
