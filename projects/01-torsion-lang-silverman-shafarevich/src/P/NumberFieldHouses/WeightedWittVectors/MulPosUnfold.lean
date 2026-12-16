import P.NumberFieldHouses.WeightedWittVectors.PrimeGrpOverCondition
import P.AbcPolynomialMethod.AbcNullCertificates.SubfieldGrpOver

noncomputable section
namespace Arithmetic.AllDegreesForm.BinaryForms.WittVectorWeights
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial Arithmetic.modularFormCard Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.BinaryForms
open Arithmetic.BinaryForms (submoduleMaxBeta submoduleMaxBeta_2 cardInProof submoduleMaxBeta_3 submoduleMaxBeta_5 submoduleMaxBeta_4 inlInProof_4)
open Arithmetic.BinaryForms.WittVectorWeights (PrimeWittVectorCondition_2)

theorem mulPosUnfold (hIso : PrimeWittVectorCondition_2) (mulPos_21 : PrimeCharPCondition_22) (mulPos_20 : PrimeCharPCondition_37) (inverseInProof_4 : PrimeCharPCondition_15)
    (hOne : PrimeCharPCondition_44) (mulPos_22 : PrimeLocalResolutionDataCondition) (leOfDvd_2 : MvPolynomialIsHomogeneousCondition_29) (stepsInProof : CardPrimeCondition_9)
    (lKCondition : PrimeGrpOverCondition_2) : PrimeIsUnitCondition := by
  intro q s l m κ r k hC hq hr hl hk p _ hp g₀ θ s₀ n₀ M hg hθ hs hn hM τ hτ
  have hX : 0 < 100 * 1 * q * r ^ 4 :=
    Nat.mul_pos (Nat.mul_pos (by norm_num) (by omega)) (by positivity)
  have hY : 0 < submoduleMaxBeta_2 q m + submoduleMaxBeta_4 s l m + submoduleMaxBeta q s l m + submoduleMaxBeta_3 1 q s l m κ (1 + 1) := by
    unfold submoduleMaxBeta_3 submoduleMaxBeta_5; positivity
  have hSB : cardInProof 1 q r s l m κ =
      100 * 1 * q * r ^ 4 * (submoduleMaxBeta_2 q m + submoduleMaxBeta_4 s l m + submoduleMaxBeta q s l m + submoduleMaxBeta_3 1 q s l m κ (1 + 1)) := rfl
  have hr2Impl : r ^ 2 < p := by
    have h1 : r ^ 2 ≤ r ^ 4 := Nat.pow_le_pow_right (by omega) (by omega)
    have h2 : r ^ 4 ≤ 100 * 1 * q * r ^ 4 := Nat.le_mul_of_pos_left _ (by
      exact Nat.mul_pos (Nat.mul_pos (by norm_num) (by omega)) (by omega))
    have h3 := Nat.le_mul_of_pos_right (100 * 1 * q * r ^ 4) hY
    omega
  have hκ : κ < p := by
    have h1 : κ ≤ submoduleMaxBeta_3 1 q s l m κ (1 + 1) := by
      unfold submoduleMaxBeta_3 submoduleMaxBeta_5
      have : 1 ≤ (8 * 1) ^ (1 + 1) := Nat.one_le_pow _ _ (by omega)
      nlinarith
    have h3 := Nat.le_mul_of_pos_left (submoduleMaxBeta_2 q m + submoduleMaxBeta_4 s l m + submoduleMaxBeta q s l m + submoduleMaxBeta_3 1 q s l m κ (1 + 1)) hX
    omega
  obtain ⟨h, δ, listHeightLog, hhom, hδ, hmem⟩ := hC p (ResidueGeometry.PrimeFieldClosure p) θ (r ^ 2) hθ hr2Impl hκ
  refine ⟨submoduleMaxBeta q s l m + δ, ?_⟩
  have hkkImpl : 2 * (cardInProof 1 q r s l m κ / 2) ≤ k := by omega
  have h0 := mulPos_22 hIso mulPos_21 mulPos_20 inverseInProof_4 hOne q s l m κ r k hq hr hl hk p hp g₀ θ s₀ n₀ M hg hθ hs hn hM h δ hhom hδ
    hmem τ hτ
  have h1 := stepsInProof inverseInProof_4 leOfDvd_2 q s l m κ r k hq hr hk p hp g₀ θ s₀ n₀ M hM h δ listHeightLog hhom hδ
  obtain ⟨h2, h3⟩ := lKCondition q s l m κ r hq hr p (ResidueGeometry.PrimeFieldClosure p) δ hδ τ hτ
  have key := Arithmetic.A.arithmeticMembership (p := p) (K := ResidueGeometry.PrimeFieldClosure p) (n := m + 1) (k := k) (φ := Unit)
    (rr := fun i => eval₂ (WittVector.map C) (aevalIdentity p (fun _ : IhCases r => m + 1) (ResidueGeometry.PrimeFieldClosure p))
      (mvPolynomialInProof_33 r (submoduleMaxBeta_2 q m) (mvPolynomialInProof_67 g₀ θ) s₀ n₀ M i)) (τ := τ)
    (γ := inlInProof_4 1 q r s l m κ (τ ∘ elimInl r))
    (U := fun j _ => grpOver p _ _ (X (inlInProof_19 r j)) ^ submoduleInProof_151 q s l m κ j)
    (F := fun j => if j = 0 then
      grpOver p (arithmeticInProof_2 r m) (ResidueGeometry.PrimeFieldClosure p) (X IhCases.polynomialMvPolynomial_4 ^ submoduleMaxBeta q s l m * aeval ![X IhCases.polynomialMvPolynomial_4, X IhCases.valuationEqSubring] h)
      else grpOver p (arithmeticInProof_2 r m) (ResidueGeometry.PrimeFieldClosure p) (X IhCases.polynomialMvPolynomial_4 ^ (submoduleMaxBeta q s l m + δ)))
    (d := 1) le_rfl hkkImpl ?_ ?_ ?_
  · exact key
  · exact h0
  · intro j hj f
    obtain rfl : j = 0 := by omega
    exact h1
  · intro j hj1 hj2
    obtain rfl : j = 1 := by omega
    exact ⟨Arithmetic.A.submoduleDepBound_4 (by exact_mod_cast hk) h2, h3⟩

end Arithmetic.AllDegreesForm.BinaryForms.WittVectorWeights
