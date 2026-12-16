import P.NumberFieldHouses.WeightedWittVectors.PrimeGrpOverCondition
import P.NumberFieldHouses.WeightedWittVectors.SubmoduleSpan

noncomputable section
namespace Arithmetic.AllDegreesForm.BinaryForms.WittVectorWeights
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial Arithmetic.modularFormCard Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.BinaryForms
open Arithmetic.BinaryForms (submoduleInProof_143 submoduleMaxBeta submoduleInProof_99 totalDegreeNatDegree submoduleInProof_77 submoduleMaxBeta_2 cardInProof inlInProof_4)
open Arithmetic.BinaryForms.WittVectorWeights (cardInProof_10)
open Arithmetic.BinaryForms.WittVectorWeights.ArithmeticConditionCondition_3 (qMemDep xMemMul depBound depMembership_4 xMemArithmetic finrankBound_10)

private theorem betaIdentity (q r s l m κ : ℕ) (τ : IhCases r → ℝ) :
    inlInProof_4 1 q r s l m κ (τ ∘ elimInl r) 0 =
      (submoduleMaxBeta q s l m + totalDegreeNatDegree s l m) * maxBeta q r τ - submoduleInProof_99 r s l m * τ IhCases.beta := by
  simp only [inlInProof_4, Arithmetic.BinaryForms.maxBeta, maxBeta, Function.comp_apply, Nat.cast_one, one_mul]
  rfl

theorem finrankBoundLeRfl : PrimeLocalResolutionDataCondition := by
  intro hIso mulPos_21 mulPos_20 inverseInProof_4 hOne q s l m κ r k hq hr hl hk p _ _ g₀ θ s₀ n₀ M hg₀ hθ hs₀ hn₀ hM h δ hh hδ hEqInProof_34 τ hτ
  obtain ⟨-, hS2, -⟩ := finrankBound_10 (d := 1) (s := s) (l := l) (m := m) (κ := κ) le_rfl hq hr
  obtain ⟨n, Pt, A, h1, h2⟩ := hOne hIso mulPos_21 mulPos_20 inverseInProof_4 q s l m κ r k hq hr hl hk p (ResidueGeometry.PrimeFieldClosure p) g₀ θ s₀ n₀ M
    hg₀ hθ hs₀ hn₀ hM h δ hh hδ hEqInProof_34
  have hc : 16 * cardInProof_10 q r s l m κ ≤ cardInProof 1 q r s l m κ := by unfold cardInProof_10; omega
  have hTotalDegreeLePow : (4 * cardInProof_10 q r s l m κ : ℝ) ≤ k := by exact_mod_cast (show 4 * cardInProof_10 q r s l m κ ≤ k by omega)
  have hN : (2 * cardInProof_10 q r s l m κ : ℝ) + submoduleInProof_99 r s l m + κ ≤ ((cardInProof 1 q r s l m κ / 2 : ℕ) : ℝ) := by
    exact_mod_cast (show 2 * cardInProof_10 q r s l m κ + submoduleInProof_99 r s l m + κ ≤ cardInProof 1 q r s l m κ / 2 by omega)
  have hEvalGtElim : ∀ j, Pt j ∈ submoduleSubfield_12 p q s l m κ r k g₀ θ s₀ n₀ M τ 1 := fun j => by
    obtain ⟨-, hd, valuationInProof_91, hlead⟩ := h2 j
    refine xMemArithmetic (j := 0) (γ := inlInProof_4 1 q r s l m κ (τ ∘ elimInl r))
      (qMemDep hd (by linarith)) ?_ fun _ => xMemMul le_sup_left (depBound hTotalDegreeLePow) hlead
    rw [betaIdentity]
    exact valuationInProof_91 τ hτ
  have hy : grpOver p (arithmeticInProof_2 r m) (ResidueGeometry.PrimeFieldClosure p) (X IhCases.polynomialMvPolynomial_4 ^ submoduleMaxBeta q s l m *
        aeval ![X IhCases.polynomialMvPolynomial_4, X IhCases.valuationEqSubring] h) =
      grpOver_2 p (ResidueGeometry.PrimeFieldClosure p) r m IhCases.polynomialMvPolynomial_4 ^ submoduleMaxBeta q s l m *
        grpOver p (arithmeticInProof_2 r m) (ResidueGeometry.PrimeFieldClosure p) (aeval ![X IhCases.polynomialMvPolynomial_4, X IhCases.valuationEqSubring] h) := by
    rw [map_mul, map_pow]; rfl
  rw [hy, ← sub_add_cancel (_ * _)
    (∑ j, grpOver_2 p (ResidueGeometry.PrimeFieldClosure p) r m IhCases.beta ^ submoduleInProof_99 r s l m * Pt j * A j)]
  refine add_mem (xMemMul le_sup_right (depBound (by linarith)) h1) (Submodule.sum_mem _ fun j _ => ?_)
  rw [show grpOver_2 p (ResidueGeometry.PrimeFieldClosure p) r m IhCases.beta ^ submoduleInProof_99 r s l m * Pt j * A j =
    Pt j * (grpOver_2 p (ResidueGeometry.PrimeFieldClosure p) r m IhCases.beta ^ submoduleInProof_99 r s l m * A j) by ring]
  refine Submodule.mul_mem_mul (Submodule.mem_sup_left (hEvalGtElim j))
    (qMemDep (mulMemDep (powMemDep (depMembership_4 m IhCases.beta) _) (h2 j).1) ?_)
  simp only [mul_one]
  linarith

end Arithmetic.AllDegreesForm.BinaryForms.WittVectorWeights
