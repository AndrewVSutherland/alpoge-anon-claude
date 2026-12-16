import P.PadicFrobeniusMethod.EffectiveSizeLevels.AnalyticAtFderivCondition
import P.PadicFrobeniusMethod.FrobeniusProofAssembly.SubalgebraSubmodule

set_option autoImplicit false
namespace PureShimuraBounds.EffectiveWitnesses
open PureShimura PureShimura.PadicFrobenius PureShimuraBounds.Y
theorem subgroupTop [MvPolynomialCarrier_2] {S : EncArrTopEncData} {j k : ℕ} {X : Prop} {P : ∀ {D : Dt} {C : D.BaseBaseIsAlgebraicYData} {p : ℕ} [Fact p.Prime], padicAlgCl D C p → ℕ → Prop} {e : X = SubgroupTopCondition_2 P}
    (o : X) (h : subalgebraInProof_2.SubgroupTopCondition_3 (subalgebraInProof_2.submoduleInProof_12 · j) X e) [Le 3 k] (a : j ≤ 16384 := by decide) : ∀ (D : Dt) (C : D.BaseBaseIsAlgebraicYData) (g : subgroupInProof_12 D C), Top.CastAddCondition D →
    matrixInProof_7 ((subringInProof_5 D).depGt ((subringInProof_5 C).depGt ((subringInProof_5 g).depGt S))) k subringInProof_5 fun c => 0 < c ∧ ∀ (p : ℕ) [Fact p.Prime] (e : padicAlgCl D C p), e.tosubgroupInProof_12 = g → c < p → P e c :=
  fun D C g s => natDegreeNeEval_2 1 ((e ▸ o) D C g s) fun R b t => (h D C g s R ⟨b, t.2.2.1.1, t.2.2.1.2.1, t.2.2.1.2.2.1⟩).imp fun _ h =>
    ⟨h.1.trans (AckLeAckLtAckRightTheory.powBoundUnfold b a), h.2⟩
end PureShimuraBounds.EffectiveWitnesses
