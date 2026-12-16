import P.PadicFrobeniusMethod.FrobeniusEigenvalues.SubgroupZModModelCondition
import P.PadicFrobeniusMethod.EffectiveSizeLevels.AnalyticAtFderivCondition
import P.PadicFrobeniusMethod.EffectiveSizeLevels.MatrixSubringCondition
import P.PadicFrobeniusMethod.FrobeniusEigenvalues.PrimeMatrixCondition
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PureShimuraBounds.EffectiveWitnesses.MvPolynomialCarrier_2]
set_option autoImplicit false
noncomputable section
namespace PureShimura.SpecialPointFrobenius
open Matrix Polynomial Dt
open SubgroupZModCondition (MatrixSubmoduleArithmeticAction isAlgebraicIff Eqv subringInProof natDegreeBound)
open MulFinTwoEtaFinTwoTheory (ValuationCondition subringInProof_5)
open ToMonoidHomUnderTheory (affineHeightIdeal)
open Top (dualNumber)
open PadicFrobenius (DetTopCondition_2 DetTopCondition)
variable (D : Dt)
variable {D}
section
variable {C : D.BaseBaseIsAlgebraicYData} {p : ℕ} [Fact p.Prime] (e : PadicFrobenius.padicAlgCl D C p)
end
def MvPolynomialTopCondition_56 : Prop := PadicFrobenius.SubgroupTopCondition (naturalInProof_36 := (PureShimuraBounds.Y.mvPolynomialInProof_3 1)) (Sₜ := PureShimuraBounds.Y.EncArrTopEncData.top) fun e _ => ∀ M, ∀ a ∈ e.𝒜 M, ∀ (x : a.R →+* e.w.V) (f : Fin e.s.m → a.R),
  IsUnit (x (Matrix.of fun i j => a.d i (f j)).det) → (∀ j, x (f j) ∈ e.ι.range) → ∃ ξ : a.R →+* e.W, e.ι.comp ξ = x
def TopMatrixCondition_2 (S : EvenAevalIdentityValuationData) : Prop := ∀ D, Top.CastAddCondition D → PureShimuraBounds.Y.matrixInProof_7 ((PureShimuraBounds.EffectiveWitnesses.IsOpenIsConnectedCondition S D).depGt (PureShimuraBounds.Y.subringInProof_5 D)) (PureShimuraBounds.Y.mvPolynomialInProof_3 2) PureShimuraBounds.Y.subringInProof_5 fun (k : dualNumber) => FiniteDimensional ℚ k ∧ ∀ 𝔱 x δ₀, DetTopCondition_2 D 𝔱 x → SubmoduleLiftCondition D 𝔱 δ₀ → ∃ N, 0 < N ∧
  ∀ q (w : MatrixSubmoduleArithmeticAction q) u, ¬ q ∣ N → One w (k ⊔ IntermediateField.adjoin ℚ (rtImpl δ₀)) → (S.C D).SrcTgtCoreConditionToRData w.σ x x u → ∃ ψ, DetTopCondition D 𝔱 ψ ∧
    (∀ M, 0 < M → M.Coprime q → Eqv q M ψ (isAlgebraicIff (u M))) ∧ ∀ (z : MatrixMvPolynomialCondition D.n ℂ) (k : ℤ) (a : ℂ), z ≠ 0 →
      ad D.L ℂ (Complex.I • comapIdentity x) *ᵥ z = (k : ℂ) • z → matrixInProof_3.idealEqFinrank ψ *ᵥ z = a • z → w.ν a = w.ν q ^ k
def SubgroupZModModelCondition_5 : Prop := CoreConditionSpanInsertCondition → PolynomialNatDegreeCondition → DetMatrixCondition_2 → SubMembershipValuationCondition → CanonicalHeightsSubgroupZMod → ∀ S, PadicFrobenius.TopMatrixCondition S → TopMatrixCondition_2 S
def SubgroupZModModelCondition_8 : Prop := AdelicGaloisAction.modelInProof_2 → AdelicGaloisAction.ArithmeticActionSpanBoundCondition → CoreConditionSpanInsertCondition → PolynomialNatDegreeCondition → DetMatrixCondition_2 → MvPolynomialEvalCondition_4 → SubMembershipValuationCondition → MinpolySeparableCondition → ∀ S, TopMatrixCondition_2 S → PadicFrobenius.TopMatrixCondition_3 S
def PrimeSubalgebraCondition_2 : Prop := DetMatrixCondition_2 → MatrixSubringCondition_33 → PrimeMatrixCondition_13 → PadicFrobenius.MatrixSubringCondition_27
variable (C : D.BaseBaseIsAlgebraicYData) (l : ℕ) [Fact l.Prime]
end PureShimura.SpecialPointFrobenius
