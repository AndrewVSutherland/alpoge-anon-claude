module

public import P.GaloisReductionEstimates.RationalBoxSums.IInfCongrConeEq

namespace ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.FamElimInrDepNilData
export _root_.ArithmeticProofFramework.ResidueGeometry.FamElimInrDepNilData (Is subalgebraMvPolynomial top)
end ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.FamElimInrDepNilData
namespace ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.FamElimInrDepNilData.Is
export _root_.ArithmeticProofFramework.ResidueGeometry.FamElimInrDepNilData.Is (top)
end ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.FamElimInrDepNilData.Is
namespace ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.IsFixedByStabilizer
export _root_.ArithmeticProofFramework.ResidueGeometry.IsFixedByStabilizer (existsMvPolynomialAeval on)
end ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.IsFixedByStabilizer
namespace ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.Indep
export _root_.ArithmeticProofFramework.ResidueGeometry.Indep (symm)
end ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.Indep
namespace ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry
export _root_.ArithmeticProofFramework.ResidueGeometry (matrixCondition_30 distIdentity_21 matrixEqZero_8 adjoinEqTop projectionToBase_congr)
end ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry
namespace ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.IsUniformLocal
export _root_.ArithmeticProofFramework.ResidueGeometry.IsUniformLocal (rangeIdentity)
end ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.IsUniformLocal
namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

noncomputable section

namespace ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.IsDenseEqvTheory_2
open _root_.ArithmeticProofFramework _root_.ArithmeticProofFramework.ResidueGeometry

open RadialMetricAction IsCompleteCAT0

variable {K : Type} [Field K] {W : GaussianGeometry K} [W.IsDense]
  {Γ : Type} [Fintype Γ] [AddCommGroup Γ]

private theorem matrixIdentity_850 {Δ Θ : Type} {Z : MixedSampleSpace → Δ} {Z' : MixedSampleSpace → Θ} (h : Indep Z Z') {y : W.M.F}
    (hy : IsFixedByStabilizer Z y) :
    conePairing y (entropyFiltration W (pairVariables Z Z')) = conePairing y (entropyFiltration W Z) := by
  rw [(entropyFiltration_pair_and_orthogonal_of_indep h).1, RadialMetricAction.boxMidIdentityEq, RadialMetricAction.matrixIdentity,
    matrixIdentity_167 h.symm (matrixCondition h.2.1) (submoduleMatrix_3 h.2.1) (submoduleMatrix_3 h.1) hy, RadialMetricAction.matrixIdentity]

theorem lamEqFinrankIdentity {a c : (MixedSampleSpace → Γ) → W.M.F} (ha : IsCenteredEquivariant a) (hc : IsCenteredEquivariant c) (flat : Le c c)
    (compl : ∀ E, IsUniformLocal E → a E ⊞₂ c E = entropyFiltration W E) {E E' : MixedSampleSpace → Γ} (hE : IsUniformLocal (pairVariables E E')) :
    ∃ a', a E' ⊞₂ a' = 0 ∧ (∀ v, IsFixedByStabilizer E v → RadialMetricAction.IdealIndRenameBindData (a E') a' v) ∧
      (∀ x, IsFixedByStabilizer E' x → IsPolarToInvariants x → conePairing x (entropyFiltration W E') ≤ conePairing x (a E') + conePairing x (c E') → RadialMetricAction.IdealIndRenameBindData (a E') a' x) ∧
      ∀ b, IsFixedByStabilizer (fun ω => E ω + E' ω) b → IsPolarToInvariants b →
        conePairing b (entropyFiltration W fun ω => E ω + E' ω) ≤ conePairing b (c fun ω => E ω + E' ω) → RadialMetricAction.IdealIndRenameBindData (a E') a' b := by
  have u1 := submoduleSubmoduleHA hE
  have primrecGtUnpair := submoduleHASubmodule hE
  have ind := indepInProof_6 hE
  have artinLSeriesLocalResolutionData_8 := (indepInProof_6 (addGt_12 hE)).symm
  have hIndepIdentity_104 := indepInProof_6 (addGt_2 hE)
  obtain ⟨B, hB, -⟩ := IsUniformLocal.rangeIdentity hE (Z := fun _ : MixedSampleSpace => ()) (by
    obtain ⟨I, hI⟩ := hE.1
    exact indepInProof (I' := ∅) hI (fun _ _ _ => rfl) (Finset.disjoint_empty_right I))
  obtain ⟨B₁, hB₁, hTopIdentity_4⟩ := IsUniformLocal.rangeIdentity u1 ind
  obtain ⟨B₂, hB₂, hCanonicalHeightsFinrankBound⟩ := IsUniformLocal.rangeIdentity primrecGtUnpair (Indep.symm ind)
  obtain ⟨B₃, hEncardLePow, hPowApply_3⟩ := IsUniformLocal.rangeIdentity primrecGtUnpair (Indep.symm artinLSeriesLocalResolutionData_8)
  obtain ⟨B₄, hHW_6, hRangeIdentity_65⟩ := IsUniformLocal.rangeIdentity u1 hIndepIdentity_104
  have submoduleZMod_2 := submoduleMatrix_3 (W := W) u1.1
  have hLamEqLamSubmodule := matrixCondition (W := W) u1.1
  have hSubringIdentity_21 : ∀ {y : W.M.F} {Δ : Type} {Z : MixedSampleSpace → Δ}, IsFixedByStabilizer Z y → IsDeterminedBy Z (pairVariables E E') → B.subringInProof_3 y :=
    fun hy hZImpl => IsFixedByStabilizer.on (IsFixedByStabilizer.mono hy hZImpl) hB.ge
  have fst : IsDeterminedBy E (pairVariables E E') := fun _ _ => congrArg Prod.fst
  have snd : IsDeterminedBy E' (pairVariables E E') := fun _ _ => congrArg Prod.snd
  have zero : ∀ {B' : FamElimInrDepNilData} {Δ : Type} {Z : MixedSampleSpace → Δ} {x y : W.M.F}, B'.Is Z → IsPolarToInvariants x → IsFixedByStabilizer Z x →
      FamElimInrDepNilData.subalgebraMvPolynomial W B' y → RadialMetricAction.conePairing y x = 0 := fun hZImpl hx fx hy =>
    (RadialMetricAction.matrixIdentity _ _).trans (matrixEqZero_8 hx (IsFixedByStabilizer.on fx hZImpl.ge) hy)
  set pointSubmodule := RadialMetricAction.box (entropyFiltration W E) (c E') with hxc
  have top : RadialMetricAction.box (a E') pointSubmodule = FamElimInrDepNilData.top W B := by
    have h₁ := (distIdentity_21 hLamEqLamSubmodule (IsFixedByStabilizer.on submoduleZMod_2 hB₁.ge)
      (IsFixedByStabilizer.existsMvPolynomialAeval (hc.eqv.aevalEqU primrecGtUnpair) hTopIdentity_4) (IsFixedByStabilizer.existsMvPolynomialAeval (ha.eqv.aevalEqU primrecGtUnpair) hTopIdentity_4)).2
    rw [FamElimInrDepNilData.Is.top hB, (entropyFiltration_pair_and_orthogonal_of_indep ind).1, ← compl E' primrecGtUnpair, hxc,
      RadialMetricAction.boxMidIdentityEq, ← h₁, RadialMetricAction.boxMidIdentityEq (c E')]
  have cm := aevalIdentity_5 ⟨ha.isCentered E' primrecGtUnpair, hSubringIdentity_21 (ha.eqv.aevalEqU primrecGtUnpair) snd⟩
    ⟨matrixCondition_30 hLamEqLamSubmodule (IsFixedByStabilizer.on submoduleZMod_2 hB₁.ge) (IsFixedByStabilizer.existsMvPolynomialAeval (hc.eqv.aevalEqU primrecGtUnpair) hTopIdentity_4)
      (hc.isCentered E' primrecGtUnpair), (subringIsClosed B).1.box _ (hSubringIdentity_21 submoduleZMod_2 fst) _ (hSubringIdentity_21 (hc.eqv.aevalEqU primrecGtUnpair) snd)⟩ top
  refine ⟨_, cm.1, fun v hvImpl => ?_, fun x hx casesZero hle => ?_, fun b hb nb hle => ?_⟩
  · rw [← cm.1.iffStepAddComm, cm.2.2.2 v (hSubringIdentity_21 hvImpl fst), FamElimInrDepNilData.Is.top hB, matrixIdentity_850 ind hvImpl]
    linarith [zero hB₂ (ha.isCentered E' primrecGtUnpair) (ha.eqv.aevalEqU primrecGtUnpair) (IsFixedByStabilizer.existsMvPolynomialAeval hvImpl hCanonicalHeightsFinrankBound),
      zero hB₂ (hc.isCentered E' primrecGtUnpair) (hc.eqv.aevalEqU primrecGtUnpair) (IsFixedByStabilizer.existsMvPolynomialAeval hvImpl hCanonicalHeightsFinrankBound), RadialMetricAction.matrixBound v (entropyFiltration W E) (c E')]
  · rw [← cm.1.iffStepAddComm, cm.2.2.2 x (hSubringIdentity_21 hx snd), FamElimInrDepNilData.Is.top hB,
      leAntisymmSetoidBoundEq (Z' := pairVariables E' E) (fun _ _ e => by simp_all) (fun _ _ e => by simp_all),
      matrixIdentity_850 ind.symm hx]
    linarith [zero hB₁ hLamEqLamSubmodule submoduleZMod_2 (IsFixedByStabilizer.existsMvPolynomialAeval hx hTopIdentity_4), RadialMetricAction.matrixBound x (entropyFiltration W E) (c E')]
  · have hu := hSubringIdentity_21 hb fun _ _ => congrArg fun z : Γ × Γ => z.1 + z.2
    have assoc := (distIdentity_21 (hc.isCentered E' primrecGtUnpair) (IsFixedByStabilizer.on (hc.eqv.aevalEqU primrecGtUnpair) hB₂.ge)
      (IsFixedByStabilizer.existsMvPolynomialAeval (hc.eqv.aevalEqU u1) hCanonicalHeightsFinrankBound) (IsFixedByStabilizer.existsMvPolynomialAeval (ha.eqv.aevalEqU u1) hCanonicalHeightsFinrankBound)).2
    have split : pointSubmodule = RadialMetricAction.box (a E) (RadialMetricAction.box (c fun ω => E ω + E' ω) (c E')) := by
      rw [flat E E' hE, hxc, ← compl E u1, RadialMetricAction.boxMidIdentityEq (a E),
        RadialMetricAction.boxMidIdentityEq (RadialMetricAction.box (c E) (a E)), RadialMetricAction.boxMidIdentityEq (a E), RadialMetricAction.boxMidIdentityEq (c E) (c E'),
        assoc]
    rw [← cm.1.iffStepAddComm, cm.2.2.2 b hu, FamElimInrDepNilData.Is.top hB,
      leAntisymmSetoidBoundEq (Z' := pairVariables (fun ω => E ω + E' ω) E')
        (fun _ _ e => by
          simp only [pairVariables, Prod.mk.injEq] at e ⊢
          exact ⟨by rw [e.2] at e; exact add_right_cancel e.1, e.2⟩)
        (fun _ _ e => by simp_all [pairVariables]),
      matrixIdentity_850 artinLSeriesLocalResolutionData_8 hb, ← hxc, split]
    linarith [zero hEncardLePow (ha.isCentered E' primrecGtUnpair) (ha.eqv.aevalEqU primrecGtUnpair) (IsFixedByStabilizer.existsMvPolynomialAeval hb hPowApply_3),
      zero hEncardLePow (hc.isCentered E' primrecGtUnpair) (hc.eqv.aevalEqU primrecGtUnpair) (IsFixedByStabilizer.existsMvPolynomialAeval hb hPowApply_3),
      zero hHW_6 (ha.isCentered E u1) (ha.eqv.aevalEqU u1) (IsFixedByStabilizer.existsMvPolynomialAeval hb hRangeIdentity_65),
      RadialMetricAction.matrixBound b (a E) (RadialMetricAction.box (c fun ω => E ω + E' ω) (c E')),
      RadialMetricAction.matrixBound b (c fun ω => E ω + E' ω) (c E')]

theorem addIdentity_56 {a c x b : (MixedSampleSpace → Γ) → W.M.F} (ha : IsCenteredEquivariant a) (hc : IsCenteredEquivariant c) (hx : IsCenteredEquivariant x) (hb : IsCenteredEquivariant b)
    (hxb : IsCenteredEquivariant fun E => x E ⊞₂ b E) (flat : Le c c) (eqvInProof_58 : Le x x) (le : Le x fun E => x E ⊞₂ b E)
    (neg : ∀ E, IsUniformLocal E → x (fun ω => -E ω) = x E) (compl : ∀ E, IsUniformLocal E → a E ⊞₂ c E = entropyFiltration W E)
    (add : ∀ E, IsUniformLocal E → conePairing (x E) (entropyFiltration W E) ≤ conePairing (x E) (a E) + conePairing (x E) (c E))
    (disjointSpan : ∀ E, IsUniformLocal E → conePairing (b E) (entropyFiltration W E) ≤ conePairing (b E) (c E)) (ϱ : ℝ≥0) {E E' : MixedSampleSpace → Γ}
    (hE : IsUniformLocal (pairVariables E E')) :
    projFixedByStabilizer E ((x E' ⊞₂ ϱ • a E') ⊞₂ ((x fun ω => E ω + E' ω) ⊞₂ b fun ω => E ω + E' ω)) = x E := by
  obtain ⟨a', topInProof, p₁, p₂, p₃⟩ := lamEqFinrankIdentity ha hc flat compl hE
  have v₁ := submoduleSubmoduleHA hE
  have v₂ := submoduleHASubmodule hE
  have v₃ := submoduleHASubmodule (addGt_2 hE)
  have i₁ := indepInProof_6 (addGt_2 hE)
  have i₂ := indepInProof_6 (addGt_12 hE)
  set T : MixedSampleSpace → Γ := fun ω => E ω + E' ω with hT
  have fa := (submoduleMatrixIsClosed (X := W.M.F) E').1.smul ϱ _ (ha.eqv.aevalEqU v₂)
  have re : (x E' ⊞₂ ϱ • a E') ⊞₂ (x T ⊞₂ b T) = (x E' ⊞₂ (x T ⊞₂ b T)) ⊞₂ ϱ • a E' := by
    rw [boxMidIdentityEq, (distIdentity_3 i₂.symm (hxb.isCentered _ v₃) (hxb.eqv.aevalEqU v₃) (hx.eqv.aevalEqU v₂) fa).2,
      boxMidIdentityEq _ (x E')]
  have mulIdentity_5 : RadialMetricAction.IdealIndRenameBindData (a E') a' (x E' ⊞₂ (x T ⊞₂ b T)) := by
    rw [(distIdentity_3 i₂ (hx.isCentered _ v₂) (hx.eqv.aevalEqU v₂) (hx.eqv.aevalEqU v₃) (hb.eqv.aevalEqU v₃)).2,
      boxMidIdentityEq (x E'), eqvInProof_58 E E' hE]
    exact RadialMetricAction.IdealIndRenameBindData.box topInProof (RadialMetricAction.IdealIndRenameBindData.box topInProof (p₁ _ (hx.eqv.aevalEqU v₁))
      (p₂ _ (hx.eqv.aevalEqU v₂) (hx.isCentered _ v₂) (add _ v₂)))
      (p₃ _ (hb.eqv.aevalEqU v₃) (hb.isCentered _ v₃) (disjointSpan _ v₃))
  have sh : x E' ⊞₂ (x T ⊞₂ b T) = x E ⊞₂ (x T ⊞₂ b T) := by
    simpa only [hT, neg_add_cancel_left, neg E v₁] using
      le (fun ω => -E ω) T (submoduleIndep (addGt_2 hE) ((Equiv.neg Γ).prodCongr (Equiv.refl Γ)))
  have K := submoduleMatrixIsClosed (X := W.M.F) E
  rw [projFixedByStabilizer, projectionToBase_congr K.1 K.2 (z' := x E) fun v hvImpl => ?_]
  · exact projEqX (K.1.projIdentitySmul K.2) (hx.eqv.aevalEqU v₁)
  rw [re, matrixIdentity, RadialMetricAction.IdealIndRenameBindData.matrixBound (valueEqZero_12 topInProof ϱ) (mulIdentity_5.stepCondition ϱ) ((p₁ v hvImpl).stepCondition ϱ), sh,
    matrixIdentity v, matrixIdentity v, matrixEqZero_3 (indepInProof_6 hE).symm ((ha.isCentered _ v₂).smul ϱ) fa hvImpl, add_zero,
    boxMidIdentityEq, matrixIdentity_167 i₁.symm (hxb.isCentered _ v₃) (hxb.eqv.aevalEqU v₃) (hx.eqv.aevalEqU v₁) hvImpl]

end ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.IsDenseEqvTheory_2
