import P.PadicFrobeniusMethod.LocalFrobeniusData.SubalgebraForAllDataCondition
import P.PadicFrobeniusMethod.EffectiveSizeLevels.AnalyticAtFderivCondition
import P.PadicFrobeniusMethod.FrobeniusEigenvalues.PostCarrier
import P.PadicFrobeniusMethod.EffectiveSizeLevels.SubringIsAdicComplete
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PureShimuraBounds.EffectiveWitnesses.MvPolynomialCarrier_2]
set_option autoImplicit false
noncomputable section
namespace PureShimura.ToMonoidHomUnderTheory
open Matrix Complex Dt NumberField
open SubgroupZModCondition (MatrixSubmoduleArithmeticAction TrdegOverCondition_2 natDegreeBound SingleSubmoduleSpanCoprimeData)
open MulFinTwoEtaFinTwoTheory (ValuationCondition SubmoduleParSubalgebraMatrixBindData subringInProof_5 CoeffEvalCondition)
def TopPrimeCondition_4 (S : EvenAevalIdentityValuationData) : Prop := ∀ D, Top.CastAddCondition D → ∀ (r₀ : ℕ) [Fact r₀.Prime], 2 < r₀ → PureShimuraBounds.Y.matrixInProof_7 ((PureShimuraBounds.EffectiveWitnesses.IsOpenIsConnectedCondition S D).depGt ((PureShimuraBounds.Y.subringInProof_5 D).depGt (PureShimuraBounds.Y.subringInProof_5 r₀))) (PureShimuraBounds.Y.mvPolynomialInProof_3 37) PureShimuraBounds.Y.subringInProof_5 fun (c : ℕ) => PureShimuraBounds.Y.matrixInProof_7 ((PureShimuraBounds.EffectiveWitnesses.IsOpenIsConnectedCondition S D).depGt ((PureShimuraBounds.Y.subringInProof_5 D).depGt (PureShimuraBounds.Y.subringInProof_5 r₀))) (PureShimuraBounds.Y.mvPolynomialInProof_3 37) PureShimuraBounds.Y.subringInProof_5 fun (c' : ℕ) => PureShimuraBounds.Y.matrixInProof_7 ((PureShimuraBounds.EffectiveWitnesses.IsOpenIsConnectedCondition S D).depGt ((PureShimuraBounds.Y.subringInProof_5 D).depGt (PureShimuraBounds.Y.subringInProof_5 r₀))) (PureShimuraBounds.Y.mvPolynomialInProof_3 37) PureShimuraBounds.Y.subringInProof_5 fun (ζ : ℂ) => 0 < c ∧
  IsAlgebraic ℚ ζ ∧ ∀ p (v : MatrixSubmoduleArithmeticAction p) y γ, affineHeightIdeal v → subringInProof_5 D r₀ y → expSym r₀ (γ r₀) 1 → c' < p → v.σ ζ = ζ → ValuationCondition (S.C D) v y →
    (S.C D).SrcTgtCoreConditionToRData v.σ y y γ →
    ∃ E e x w 𝔱 δ₀ δ, SubmoduleParSubalgebraMatrixBindData (S.C D) v r₀ y γ c E e x w 𝔱 δ₀ δ ∧ e ∣ natDegreeBound c p ∧ PureShimuraBounds.EffectiveWitnesses.AdjoinIsIntegralCondition p (p ^ c') δ
variable {n l : ℕ} (H : SingleSubmoduleSpanCoprimeData n l) (Λ : ChevalleyGroups.LtImpl l) {R : Type} [CommRing R] (A : Subring R) (ϖ : Rˣ)
def SubalgebraMvPolynomialCondition_5 : Prop := ChevalleyGroups.StdMatrixCondition (naturalInProof_36 := (PureShimuraBounds.Y.mvPolynomialInProof_3 1)) (Sₜ := PureShimuraBounds.Y.EncArrTopEncData.top) fun H c Λ => ∀ (F : Type) [Field F] (O : ValuationSubring F) ϖ, ChevalleyGroups.IsNoetherianRingMaximalIdeal O ϖ → ChevalleyGroups.SubringLamCondition c O.toSubring →
  ∀ μ ν b, (∀ i, |H.wt i ⬝ᵥ μ| ≤ 1) → AddMonoidAlgebraCondition H Λ O.toSubring ϖ μ b →
    AddMonoidAlgebraCondition H Λ O.toSubring ϖ μ (H.finrankEqSubmodule (-ν) ϖ * b * H.finrankEqSubmodule ν ϖ) → ∃ μ' k₀ k k',
      (∃ w ∈ ChevalleyGroups.G H Λ O.toSubring, ∀ u, w * H.finrankEqSubmodule μ u = H.finrankEqSubmodule μ' u * w) ∧ intermediateFieldInProof_12 H Λ O.toSubring ϖ ν k₀ ∧
      intermediateFieldInProof_12 H Λ O.toSubring ϖ (ν + μ') k ∧ intermediateFieldInProof_12 H Λ O.toSubring ϖ ν k' ∧ b = k₀ * k * H.finrankEqSubmodule μ' ϖ * k'
def SubalgebraMvPolynomialCondition_6 : Prop := ChevalleyGroups.StdMatrixCondition (naturalInProof_36 := (PureShimuraBounds.Y.mvPolynomialInProof_3 1)) (Sₜ := PureShimuraBounds.Y.EncArrTopEncData.top) fun H c Λ => ∀ (F : Type) [Field F] (O : ValuationSubring F) (ϖ : Fˣ), ϖ.1 ∈ O →
  ChevalleyGroups.SubringLamCondition c O.toSubring → ∀ ν k, intermediateFieldInProof_12 H Λ O.toSubring ϖ ν k → ∃ B : FlipCondition _ (Polynomial F),
    (∀ i j, (B i j).natDegree ≤ c) ∧ B.map (Polynomial.eval 0) = k ∧ B.map (Polynomial.eval 1) ∈ ChevalleyGroups.T H O.toSubring ∧
    intermediateFieldInProof_12 H Λ (Polynomial.mapRingHom O.subtype).range (Units.map (Polynomial.C : F →+* Polynomial F).toMonoidHom ϖ) ν B
end PureShimura.ToMonoidHomUnderTheory
