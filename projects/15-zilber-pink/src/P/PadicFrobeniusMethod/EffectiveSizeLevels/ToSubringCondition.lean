import P.PadicFrobeniusMethod.ChevalleyCartanDecomposition.ToSubringCondition
import P.PadicFrobeniusMethod.EffectiveSizeLevels.AnalyticAtFderivCondition
import P.PadicFrobeniusMethod.EffectiveSizeLevels.XM
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PureShimuraBounds.EffectiveWitnesses.MvPolynomialCarrier_2]
set_option autoImplicit false
noncomputable section
namespace PureShimura.PadicFrobenius
open Matrix IsLocalRing
open SubgroupZModCondition (SingleSubmoduleSpanCoprimeData)
variable {p : ℕ} (e : Loc p)
def SubalgebraMvPolynomialCondition_4 : Prop := ChevalleyGroups.StdMatrixCondition (naturalInProof_36 := (PureShimuraBounds.Y.mvPolynomialInProof_3 2)) (Sₜ := PureShimuraBounds.Y.EncArrTopEncData.top) fun H c Λ => ∀ (K F : Type) [Field K] [Field F] (ι : K →+* F), ChevalleyGroups.SubringLamCondition c (⊤ : Subring K) →
  ∀ g : FlipCondition _ K, g.map ι ∈ ChevalleyGroups.G H Λ ⊤ → g ∈ ChevalleyGroups.G H Λ ⊤
def SubmoduleMatrixCondition_19 : Prop := ∀ s : submoduleInProof_7, PureShimuraBounds.Y.matrixInProof_7 (PureShimuraBounds.Y.subringInProof_5 s) (PureShimuraBounds.Y.mvPolynomialInProof_3 2) PureShimuraBounds.Y.subringInProof_5 fun ε => PureShimuraBounds.Y.matrixInProof_7 (PureShimuraBounds.Y.subringInProof_5 s) (PureShimuraBounds.Y.mvPolynomialInProof_3 2) PureShimuraBounds.Y.subringInProof_5 fun c => 0 < ε ∧ ∀ p (e : Loc p), e.tosubmoduleInProof_7 = s → c < p → ∀ (F : Subfield ℂ) (T : matrixInProof_24 p ε e.K F), e.SrcCompatAevalIffTgtData T →
  ∀ Λ ϱ (B : ℕ), e.DimFinrankCondition Λ ϱ → (∀ i j, e.v.ν (ϱ i j) ≤ p ^ B) → ∃ t ∈ ChevalleyGroups.T e.H ⊤, ∃ realInProof_38 ∈ ChevalleyGroups.G e.H Λ (⊤ : Subring F),
    realInProof_38.map F.subtype = ϱ * t ∧ (∀ i j, (p : F) ^ (c * B) * realInProof_38 i j ∈ T.O) ∧
      ∀ g ∈ ({T.s, T.τ} : Set (F ≃+* F)), realInProof_38⁻¹ * realInProof_38.map g ∈ ChevalleyGroups.N e.H Λ T.O.toSubring
def SubalgebraMvPolynomialCondition_3 : Prop := ChevalleyGroups.StdMatrixCondition (naturalInProof_36 := (PureShimuraBounds.Y.mvPolynomialInProof_3 2)) (Sₜ := PureShimuraBounds.Y.EncArrTopEncData.top) fun H c Λ => ∀ μ, (∀ i, |H.wt i ⬝ᵥ μ| ≤ 1) → ∀ (F : Type) [Field F] (O : ValuationSubring F) (v : Fˣ),
  ChevalleyGroups.IsNoetherianRingMaximalIdeal O v → ChevalleyGroups.SubringLamCondition c O.toSubring → ∀ k ∈ ChevalleyGroups.G H Λ O.toSubring, (∀ i j, H.wt i ⬝ᵥ μ < H.wt j ⬝ᵥ μ → k i j / v ∈ O) →
    ∃ Z : MatrixMvPolynomialCondition _ F, SubmoduleCondition H μ Λ Z ∧ (∀ i, Z i / v ∈ O) ∧ AddSubgroupMonoEqZeroOfNegEqZeroOf H μ (k * ex H Z)
def SubalgebraMvPolynomialCondition_7 : Prop := ChevalleyGroups.StdMatrixCondition (naturalInProof_36 := (PureShimuraBounds.Y.mvPolynomialInProof_3 2)) (Sₜ := PureShimuraBounds.Y.EncArrTopEncData.top) fun {n _} H c Λ => ∀ p ε (K F : Type) [Field K] [Field F] (T : matrixInProof_24 p ε K F) μ b ϱ, c + 2 * ε < p →
  (∀ i, |H.wt i ⬝ᵥ μ| ≤ 1) → ToMonoidHomUnderTheory.AddMonoidAlgebraCondition H Λ T.W.toSubring T.ϖ μ b → b.map T.σ = b → ϱ ∈ ChevalleyGroups.G H Λ ⊤ →
  ϱ⁻¹ * b.map T.ι * ϱ ∈ ChevalleyGroups.T H ⊤ → (∀ g ∈ ({T.s, T.τ} : Set (F ≃+* F)), ϱ⁻¹ * ϱ.map g ∈ ChevalleyGroups.N H Λ T.O.toSubring) →
  ∃ h ∈ ChevalleyGroups.G H Λ (⊤ : Subring K), (∃ k ∈ ChevalleyGroups.G H Λ T.W.toSubring, h⁻¹ * b * h.map T.σ = k * H.finrankEqSubmodule μ T.ϖ) ∧
    (∀ i j, (p : F) * (ϱ⁻¹ * h.map T.ι) i j ∈ T.O) ∧
    (∀ j ∈ ChevalleyGroups.G H Λ (⊤ : Subring K), colIdentityMemValuationSubring T.O T.v (ϱ⁻¹ * j.map T.ι * ϱ) → h⁻¹ * j * h ∈ ChevalleyGroups.G H Λ T.W.toSubring) ∧
    h⁻¹ * h.map (T.σ ^ (n.factorial * ε.factorial * (p ^ (n.factorial * ε.factorial) - 1)) : K ≃+* K) ∈ ChevalleyGroups.G H Λ T.W.toSubring ∧
    ∃ w ∈ ChevalleyGroups.N H Λ (⊤ : Subring F), ∃ k ∈ ChevalleyGroups.G H Λ T.O.toSubring, colIdentityMemValuationSubring T.O T.v k ∧ AddSubgroupMonoEqZeroOfNegEqZeroOf H μ ((ϱ * w)⁻¹ * h.map T.ι * k)
def SubalgebraCondition_8 : Prop := ChevalleyGroups.MvPolynomialTopCondition_36 → ChevalleyGroups.MvPolynomialTopCondition_167 → SubalgebraMvPolynomialCondition_7
def ToSubringCondition : Prop := LocSubfieldCondition → SubalgebraMvPolynomialCondition_4 → SubmoduleMatrixCondition_19 → SubalgebraMvPolynomialCondition_3 → SubalgebraMvPolynomialCondition_7 → MvPolynomialTopCondition_114
end PureShimura.PadicFrobenius
