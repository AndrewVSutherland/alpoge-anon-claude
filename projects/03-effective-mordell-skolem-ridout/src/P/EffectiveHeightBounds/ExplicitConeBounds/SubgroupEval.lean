module

public import P.EffectiveHeightBounds.ExplicitConeBounds.ConeConditionCondition
import P.EffectiveHeightBounds.ExplicitConeBounds.ArithmeticAbelianHeights2
import Mathlib.RingTheory.WittVector.DiscreteValuationRing

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

open MvPolynomial ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials

private theorem arithmeticBound_31 (x y : ℤ) : Arithmetic.intLogHeight (x * y) ≤ Arithmetic.intLogHeight x + Arithmetic.intLogHeight y := by
  unfold Arithmetic.intLogHeight
  have h1 : (1 : ℝ) ≤ max 1 |(x : ℝ)| := le_max_left _ _
  have h2 : (1 : ℝ) ≤ max 1 |(y : ℝ)| := le_max_left _ _
  have h3 : |(x : ℝ)| ≤ max 1 |(x : ℝ)| := le_max_right _ _
  have h4 : |(y : ℝ)| ≤ max 1 |(y : ℝ)| := le_max_right _ _
  rw [← Real.log_mul (by positivity) (by positivity)]
  apply Real.log_le_log (by positivity)
  push_cast
  rw [abs_mul]
  exact max_le (by nlinarith) (mul_le_mul h3 h4 (abs_nonneg _) (by linarith))

private theorem arithmeticAbelianHeights_348 {ι : Type} [Fintype ι] [DecidableEq ι]
    {V : DependentEqnMvPolynomialDependent ι} {s s' : ℕ} (h : V.CardEqnCondition s) (hs : s ≤ s') : V.CardEqnCondition s' := by
  have hz : (s : ℤ) ≤ s' := by exact_mod_cast hs
  exact ⟨h.1.trans hs, fun i => ⟨(h.2.1 i).1.trans hs, fun a => ((h.2.1 i).2 a).trans hz⟩,
    h.2.2.1.trans hs, fun a => (h.2.2.2 a).trans hz⟩

theorem subgroupEval : SubgroupCondition_9 := by
  intro subgroupInProof_15 J₀ hT hL ι κ _ _ _ ρ D N k n hρ hNatDegreeIdentity_6 hsuccInProof_2 hk hkN J z τ u γ M hJImpl hz hNormIdentity_2 hzu hγ hM
    hclosedInProof_2 hNormBound_4 H
  have hDz : eval z D ≠ 0 := by
    intro h0
    rw [h0, zero_dvd_iff] at hclosedInProof_2
    exact hM hclosedInProof_2
  obtain ⟨V, hVs, hVeqImpl, hSliceNeNe, hWittVector_33⟩ := hT ι κ ρ D N hρ hNatDegreeIdentity_6 hsuccInProof_2 z hNormIdentity_2 hDz
  set s := subgroupInProof_15 N with hs
  have hAddIdentity_337 : V.CardEqnCondition (s + N + 1) := arithmeticAbelianHeights_348 hVs (by omega)
  have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg _
  have hFieldTermLeMul : (subgroupInProof_53 subgroupInProof_15 J₀ N n : ℝ) = J₀ (s + N + 1) n + 8 * ((s : ℝ) + 1) ^ 2 := by
    simp [subgroupInProof_53, hs]
  have hAddEqCastNonneg : (0 : ℝ) ≤ J₀ (s + N + 1) n := Nat.cast_nonneg _
  have hJ₀ : (J₀ (s + N + 1) n : ℝ) ≤ J := by
    have : (0 : ℝ) ≤ 8 * ((s : ℝ) + 1) ^ 2 := by positivity
    linarith
  have hPowEqLeSelfPow_3 : 8 * ((s : ℝ) + 1) ^ 2 ≤ J := by linarith
  have hJ0Impl : 0 ≤ J := le_trans (by positivity) hPowEqLeSelfPow_3
  have hzJ : ∀ l, Arithmetic.intLogHeight (z l) ≤ J / 8 := fun l => by
    have := mul_le_mul_of_nonneg_right (hz l).2.2 hJ0Impl
    linarith [(hz l).1]
  have hArithmeticLeAdd : Arithmetic.intLogHeight (eval z V.Δ) ≤ s * J := by
    have h := MemVarsIffMemSupportAbsProdTheory.arithmeticLeTotalDegree V.Δ z (J / 8) (by linarith) hzJ
    have differentiableOnEqExp := MemVarsIffMemSupportAbsProdTheory.logLeAdd_2 V.Δ s hVs.1 hVs.2.2.1 hVs.2.2.2
    have hdegImpl : (V.Δ.totalDegree : ℝ) ≤ s := by exact_mod_cast hVs.2.2.1
    have e1 : (V.Δ.totalDegree : ℝ) * (J / 8) ≤ s * (J / 8) :=
      mul_le_mul_of_nonneg_right hdegImpl (by linarith)
    have e2 : (s : ℝ) * (s + 1) ≤ s * (J / 8) := by
      apply mul_le_mul_of_nonneg_left _ hs0
      nlinarith
    nlinarith
  set k' := k + s with hk'
  set M' := M * eval z V.Δ with hM'
  have hHkIdentity : (k' : ℝ) = k + s := by rw [hk']; push_cast; ring
  have hNormEqBy_4 : Arithmetic.intLogHeight M' ≤ (k' : ℝ) * J := by
    have := arithmeticBound_31 M (eval z V.Δ)
    rw [hHkIdentity]
    nlinarith
  have hτ : ∀ l, Arithmetic.intLogHeight (z l) ≤ τ l * J ∧ 0 ≤ τ l ∧ τ l ≤ 1 / 4 := fun l =>
    ⟨(hz l).1, (hz l).2.1, (hz l).2.2.trans (by norm_num)⟩
  refine hL ι V (s + N + 1) k' n hAddIdentity_337 (by omega) (by omega) J z τ u γ M' hJ₀ hτ hVeqImpl hzu hγ
    (mul_ne_zero hM hSliceNeNe) (dvd_mul_left _ _) hNormEqBy_4 ?_
  intro p _ hp hSlashAction
  have hkp : k < p := lt_of_le_of_lt (by omega) hp
  have hPDvdM : ¬ (p : ℤ) ∣ M := fun h => hSlashAction (Dvd.dvd.mul_right h _)
  obtain ⟨P, R, hP1, hR1, hPMemSubmoduleDep, hPz, hPR⟩ := H p hkp hPDvdM
  have hkkImpl : (k : ℝ) ≤ k' := by exact_mod_cast (show k ≤ k' by omega)
  refine ⟨P, R, MemVarsIffMemSupportAbsProdTheory.depBound hkkImpl hP1, MemVarsIffMemSupportAbsProdTheory.depBound hkkImpl hR1, hPMemSubmoduleDep, hPz,
    ?_⟩
  intro S _ _ x hx
  have : CharP S p := charP_of_injective_algebraMap (algebraMap (ResidueGeometry.PrimeFieldClosure p) S).injective p
  obtain ⟨hXEqDivMulCancel, hxu⟩ := hx
  have hIsUnitEqWittVector : IsUnit (aeval x V.Δ) := WittVector.isUnit_of_coeff_zero_ne_zero _ hxu.ne_zero
  obtain ⟨aevalInProof_83, hDx⟩ := hWittVector_33 (WittVector p S) x hXEqDivMulCancel hIsUnitEqWittVector
  exact hPR S x aevalInProof_83 (hDx.map (WittVector.constantCoeff (p := p) (R := S)))

end Arithmetic.AbelianHeights
