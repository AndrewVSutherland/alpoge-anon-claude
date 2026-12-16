module
public import P.Framework.PointHyperplaneModels.SpectralRepresentations.FinrankBoundEqSetoid
public import P.Framework.PointHyperplaneModels.ModelAxioms.MatrixBound
@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry.ZeroNeOneOnePointTheory
open RadialMetricAction IsCompleteCAT0 PointHyperplaneModel
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {M : FiniteMassSubmoduleSystem.{0} K} {a : Action (eventuallyFixingGL p) M}
  {X Y Z : PointHyperplaneModel a}

theorem zModNeOnePoint : ((0 : ZMod p) : OnePoint (ZMod p)) ≠ OnePoint.infty :=
  OnePoint.coe_ne_infty _
theorem zero_ne_one' : ((0 : ZMod p) : OnePoint (ZMod p)) ≠ (1 : ZMod p) :=
  fun h => zero_ne_one (OnePoint.coe_injective h)
theorem onePointNeZMod : OnePoint.infty ≠ ((1 : ZMod p) : OnePoint (ZMod p)) :=
  (OnePoint.coe_ne_infty _).symm
theorem zModIdentity_16 : pointVector ((0 : ZMod p) : OnePoint (ZMod p)) = e p 0 := by simp [pointVector]
theorem zModEqAdd_3 : pointVector ((1 : ZMod p) : OnePoint (ZMod p)) = e p 0 + e p 1 := by simp [pointVector]
theorem zModEqSub : pointCovector ((1 : ZMod p) : OnePoint (ZMod p)) = coordFunctional p 0 - coordFunctional p 1 := by
  simp [pointCovector]
theorem zModIdentity_59 (X : PointHyperplaneModel a) :
    X.H (pointCovector ((0 : ZMod p) : OnePoint (ZMod p))) = X.h 1 := by
  simpa [pointCovector] using X.H_smul (-1) (coordFunctional p 1) (neg_ne_zero.2 one_ne_zero)
theorem setoidIdentity_10 {s t u s' t' u' : OnePoint (ZMod p)} (h₁ : s ≠ t) (h₂ : s ≠ u)
    (h₃ : t ≠ u) (h₁' : s' ≠ t') (h₂' : s' ≠ u') (h₃' : t' ≠ u') : ∃ g : eventuallyFixingGL p, ∀ X : PointHyperplaneModel a,
      a.smul g (X.pointFiltration s) = X.pointFiltration s' ∧ a.smul g (X.pointFiltration t) = X.pointFiltration t' ∧
        a.smul g (X.pointFiltration u) = X.pointFiltration u' := by
  obtain ⟨g, -, π, hs, ht, hu, -, -, hg⟩ := eventuallyFixingGL.finsuppLapplyIdentity_6 h₁ h₂ h₃ h₁' h₂' h₃'
  have mv : ∀ (X : PointHyperplaneModel a) c, a.smul g (X.pointFiltration c) = X.pointFiltration (π c) := fun X c => by
    obtain ⟨⟨r, hr, hvImpl⟩, r', hr', hφ⟩ := hg c
    rw [X.setoidIdentity_6, hvImpl, hφ, X.F_smul r _ hr, X.H_smul r' _ hr', pointFiltration]
  exact ⟨g, fun X => ⟨by rw [mv, hs], by rw [mv, ht], by rw [mv, hu]⟩⟩
theorem continuousContinuousEq (g : eventuallyFixingGL p) (x y : M.F) : a.smul g (x ⊞₂ y) = a.smul g x ⊞₂ a.smul g y :=
  coneIdentity _ _ x y
theorem matrixIdentity_145 (g : eventuallyFixingGL p) (x y : M.F) : conePairing (a.smul g x) (a.smul g y) = conePairing x y := matrixIdentity_20 _ _ x y

theorem matrixIdentity_161 (h : Compatible X Y) {s t} (hst : s ≠ t) : conePairing (X.pointFiltration s) (Y.pointFiltration t) = -pairing X Y / 2 := by
  classical
  simp [h.matrixIdentity_87, hst]
theorem setoidInProof_6 (h : Compatible X Y) {s t} (hst : s ≠ t) : IdealIndRenameBindData (Y.pointFiltration s) (Y.pointFiltration t) (X.pointFiltration s) :=
  (Y.setoidInProof_4 hst).iffStepAddComm.1 (h.setoidInProof_9 hst).1
theorem setoidInProof_10 (h : Compatible X Y) {s t} (hst : s ≠ t) : IdealIndRenameBindData (Y.pointFiltration s) (Y.pointFiltration t) (X.pointFiltration t) :=
  (Y.setoidInProof_4 hst).iffStepAddComm.1 (h.setoidInProof_9 hst).2
theorem setoidIdentity_22 (h : Compatible Z X) {s t} (hst : s ≠ t) :
    Z.pointFiltration s ⊞₂ X.pointFiltration t ⊞₂ X.pointFiltration s = Z.pointFiltration s :=
  IdealIndRenameBindData.equivEqZero (X.setoidInProof_4 hst.symm) (setoidInProof_10 h hst.symm)
theorem matrixEqSub_6 (h : Compatible Z X) {s t} (hst : s ≠ t) :
    conePairing (Z.pointFiltration s ⊞₂ X.pointFiltration t) (X.pointFiltration s) = (pairing Z X - pairing X X) / 2 := by
  rw [matrixIdentity, IdealIndRenameBindData.matrixBound (X.setoidInProof_4 hst.symm) (setoidInProof_10 h hst.symm)
    (matrixIdentitySmul (X.setoidInProof_4 hst)).symm, matrixIdentity (X.pointFiltration s) (Z.pointFiltration s), h.matrixIdentity_115,
    matrixIdentity_161 X.topConstSmul hst]
  ring
def SetoidCondition_3 (Z X : PointHyperplaneModel a) : Prop :=
  ∀ s t u, s ≠ t → s ≠ u → Z.pointFiltration s ⊞₂ X.pointFiltration t = Z.pointFiltration s ⊞₂ X.pointFiltration u
theorem setoidIdentity_14 (h : Compatible Z X) {s t u} (hst : s ≠ t) (hsuImpl : s ≠ u)
    (hN : -conePairing (X.pointFiltration u) (Z.pointFiltration s ⊞₂ X.pointFiltration t) ≤ (pairing Z X - pairing X X) / 2) :
    Z.pointFiltration s ⊞₂ X.pointFiltration t = Z.pointFiltration s ⊞₂ X.pointFiltration u := by
  have hp : IdealIndRenameBindData (X.pointFiltration s) (X.pointFiltration u) (Z.pointFiltration s ⊞₂ X.pointFiltration t) := show _ + _ = 0 by
    linarith [matrixNonpos_2 (X.setoidInProof_4 hsuImpl) (Z.pointFiltration s ⊞₂ X.pointFiltration t), matrixEqSub_6 h hst,
      matrixIdentity (X.pointFiltration u) (Z.pointFiltration s ⊞₂ X.pointFiltration t)]
  rw [← IdealIndRenameBindData.equivEqZero (X.setoidInProof_4 hsuImpl) hp, setoidIdentity_22 h hst]
theorem SetoidCondition_3.evalIdentity_3 (h : SetoidCondition_3 Z X) : SetoidCondition_3 Z.evalIdentity_3 X.evalIdentity_3 := fun s t u hst hsuImpl => by
  obtain ⟨γ, hγ⟩ := evalIdentityEqSetoid (K := K) (p := p)
  simpa only [hγ] using h _ _ _ ((MulAction.injective γ).ne hst) ((MulAction.injective γ).ne hsuImpl)
end ArithmeticProofFramework.ResidueGeometry.ZeroNeOneOnePointTheory
