module

public import P.Framework.PointHyperplaneModels.SpectralRepresentations.SpectralRepresentation
public import P.Framework.PointHyperplaneModels.ModelConstruction.TEqZero

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry.PerfectRingSigTheory
open RadialMetricAction IsCompleteCAT0 PointHyperplaneModel PerfectRingInfiniteTheory
theorem xEqY {E : Type*} [MetricSpace E] [RadialMetricAction E] {x y : E} (h : radius x ^ 2 ≤ radius y ^ 2)
    (h' : radius y ^ 2 ≤ conePairing x y) : x = y := by
  rw [conePairing] at h'
  exact dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm (by linarith) (sq_nonneg _)))

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {M N : FiniteMassSubmoduleSystem.{0} K} {a : Action (eventuallyFixingGL p) M}
  {b : Action (eventuallyFixingGL p) N}
section IntermediateFieldAlgebraicClosure
variable {X Y A A' C D T : PointHyperplaneModel a}
private theorem eqOrNeExacts_3 (X : PointHyperplaneModel a) (i : ℕ) : L2Filtration.IsOpposite (X.f i) (X.h i) :=
  X.valueEqZero_32 (eventuallyGtAtTopMono i) (by simp)
theorem eqOrNeExacts (h : Compatible X Y) (i j : ℕ) : Y.IsBalancedAt i (X.f j) :=
  h.impTopSmulEq (eventuallyGtAtTopMono i) (by simp) (valueNeZero_3 j) <| by
    rcases eq_or_ne i j with rfl | hij; exacts [.inr ⟨1, (one_smul _ _).symm⟩, .inl (by simp [hij])]
theorem eqOrNeExacts_2 (h : Compatible X Y) (i j : ℕ) : Y.IsBalancedAt i (X.h j) :=
  h.impTopLeftNeZeroOfSmul (eventuallyGtAtTopMono i) (by simp) (eventuallyGtAtTopMono j) <| by
    rcases eq_or_ne i j with rfl | hij
    exacts [.inr ⟨1, (one_smul _ _).symm⟩, .inl (by simp [hij.symm])]
theorem valueEqZero_199 (h : Compatible X Y) {i j : ℕ} (hij : i ≠ j) : conePairing (X.h i) (Y.f j) = 0 := by
  rw [matrixIdentity, h.symm.matrixEqIntegral_2 (eventuallyGtAtTopMono i) (valueNeZero_3 j)]; simp [hij]
theorem valueEqZero_155 (h : Compatible X Y) {i j : ℕ} (hij : i ≠ j) : conePairing (X.f i) (Y.f j) = 0 := by
  simpa [h.matrixEqIntegral_2 (eventuallyGtAtTopMono j) (valueNeZero_3 i), hij.symm] using
    ((eqOrNeExacts_3 Y j).sEqStep _).1 (eqOrNeExacts h j i)
theorem theorEq (hC : IsBoxSum A D C) (hT : IsBoxSum A' D T) (i : ℕ) :
    C.f i ⊞₂ T.h i = A.f i ⊞₂ A'.h i := by
  have o := eqOrNeExacts_3 D i
  rw [show C.f i = _ from hC.F (valueNeZero_3 i), show T.h i = _ from hT.H (eventuallyGtAtTopMono i)]
  have hx := eqOrNeExacts hC.1 i i
  have hy := eqOrNeExacts_2 hT.1 i i
  rw [← o.symm.elimShiftEq (o.stepInProof hx o.constSmul).symm hy.symm, boxMidIdentityEq (A.f i ⊞₂ D.f i),
    ← o.elimShiftEq hy hx, o.xIdentity_4 (o.stepInProof hy hx), boxMidIdentityEq]
theorem boxCondition_10 (h : IsBoxSum X Y C) (i : SubAppZModLeComapData a b) : IsBoxSum (X.topNullCondition i) (Y.topNullCondition i) (C.topNullCondition i) :=
  ⟨(iffSetoidMatrix i).2 h.1, (congrArg i.linearMapIff h.2.1).trans (coneIdentity i.hom (i.logLeNatAbs Unit) _ _),
    (congrArg i.linearMapIff h.2.2).trans (coneIdentity i.hom (i.logLeNatAbs Unit) _ _)⟩
theorem nullConditionEq_4 (X : PointHyperplaneModel a) (i : SubAppZModLeComapData a b) :
    (X.topNullCondition i).V = i.linearMapIff X.V ∧ (X.topNullCondition i).V' = i.linearMapIff X.V' :=
  ⟨(coneIdentity i.hom (i.logLeNatAbs Unit) _ _).symm, (coneIdentity i.hom (i.logLeNatAbs Unit) _ _).symm⟩
theorem tsubTsubEqMinEq {d : ZModSubAppLeComapData a b} {X' : PointHyperplaneModel b} (h : d.NullCondition X X') :
    d.linearMapIff X.V = X'.V ∧ d.linearMapIff X.V' = X'.V' := by
  have f₁ : X'.f 1 = d.linearMapIff (X.f 1) := h.F (valueNeZero_3 1)
  have h₁ : X'.h 1 = d.linearMapIff (X.h 1) := h.H (eventuallyGtAtTopMono 1)
  exact ⟨(antisymmMatrixBoundEq d.toLaxHom ((congrArg₂ conePairing h.1 f₁).symm.trans
    (X'.conePairing_F_F_eq_zero.trans X.conePairing_F_F_eq_zero.symm)).le).trans (congrArg₂ (· ⊞₂ ·) h.1 f₁).symm,
    (antisymmMatrixBoundEq d.toLaxHom ((congrArg₂ conePairing h.2 h₁).symm.trans
    (X'.conePairing_H_H_eq_zero.trans X.conePairing_H_H_eq_zero.symm)).le).trans (congrArg₂ (· ⊞₂ ·) h.2 h₁).symm⟩

end IntermediateFieldAlgebraicClosure

variable [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] {X : PointHyperplaneModel a}
  (B : SpectralRepresentation X)
def NegZeroBoxCondition (i : ℕ) (u : M.F) : Prop := ∀ δ, (B.ofWeight δ).IsBalancedAt i u ∧ conePairing u ((B.ofWeight δ).f i) = 0
variable {B} {i j : ℕ} {u v : M.F}
theorem NegZeroBoxCondition.valueEqZero_594 (h : NegZeroBoxCondition B i u) (δ) : conePairing u ((B.ofWeight δ).h i) = 0 := by
  rw [(eqOrNeExacts_3 (B.ofWeight δ) i).matrixIdentity_61 (h δ).1, (h δ).2, neg_zero]
theorem NegZeroBoxCondition.box (h : NegZeroBoxCondition B i u) (h' : NegZeroBoxCondition B i v) : NegZeroBoxCondition B i (u ⊞₂ v) := fun δ => by
  have o := eqOrNeExacts_3 (B.ofWeight δ) i
  refine ⟨o.stepInProof (h δ).1 (h' δ).1, ?_⟩
  rw [matrixIdentity, o.matrixIdentity_15 (h δ).1 (h' δ).1, matrixIdentity, (h δ).2, matrixIdentity, (h' δ).2, add_zero]
theorem NegZeroBoxCondition.smul (h : NegZeroBoxCondition B i u) (t : ℝ≥0) : NegZeroBoxCondition B i (t • u) := fun δ =>
  ⟨(eqOrNeExacts_3 (B.ofWeight δ) i).smulStep (h δ).1 t, by rw [matrixIdentity_4, (h δ).2, mul_zero]⟩
theorem subMembershipBox_2 (B : SpectralRepresentation X) (γ) (h : j ≠ i) : NegZeroBoxCondition B i ((B.ofWeight γ).f j) := fun δ =>
  ⟨eqOrNeExacts (B.topBoxCondition γ δ) i j, valueEqZero_155 (B.topBoxCondition γ δ) h⟩
theorem subMembershipBox (B : SpectralRepresentation X) (γ) (h : j ≠ i) : NegZeroBoxCondition B i ((B.ofWeight γ).h j) := fun δ =>
  ⟨eqOrNeExacts_2 (B.topBoxCondition γ δ) i j, valueEqZero_199 (B.topBoxCondition γ δ) h⟩
theorem subMembership_13 (B : SpectralRepresentation X) (γ γ') (h : j ≠ i) : NegZeroBoxCondition B i (B.subMembership γ γ' j) :=
  (subMembershipBox_2 B γ h).box (subMembershipBox B γ' h)
theorem NegZeroBoxCondition.subMembership (h : NegZeroBoxCondition B i u) (γ γ') :
    L2Filtration.PairingsCancelOnSteps (B.subMembership γ γ' i) (B.subMembership γ' γ i) u ∧ conePairing u (B.subMembership γ γ' i) = 0 := by
  have o' := (eqOrNeExacts_3 (B.ofWeight γ') i).symm
  have k₁ := (eqOrNeExacts (B.topBoxCondition γ γ') i i).symm
  refine ⟨?_, ?_⟩
  · rw [SpectralRepresentation.subMembership, SpectralRepresentation.subMembership, boxMidIdentityEq ((B.ofWeight γ').f i)]
    exact o'.boxHz (eqOrNeExacts_3 _ i) k₁ (eqOrNeExacts_2 (B.topBoxCondition γ γ') i i).symm (h γ').1.symm (h γ).1
  · rw [SpectralRepresentation.subMembership, o'.matrixBound k₁ (h γ').1.symm, (h γ).2, h.valueEqZero_594, add_zero]
theorem icoSmul (B : SpectralRepresentation X) (γ : BoundedWeight (p := p)) (i : ℕ) :
    (B.ofWeight γ.primeLogbPrime).f i ⊞₂ (((p : ℝ≥0) + 1) / 2) • (B.ofWeight γ).h i = B.subMembership γ.logbPrimeSmul γ.smulLogbPrime i := by
  have hC := B.add γ.logbPrimeSmul (γ.primeLogbPrime.logbPrime γ.logbPrimeSmul) γ.primeLogbPrime fun _ =>
    (add_tsub_cancel_of_le tsub_le_self).symm
  have hT := B.add γ.smulLogbPrime (γ.primeLogbPrime.logbPrime γ.logbPrimeSmul) (γ.smul ((p + 1) / 2)) fun μ => by
    change _ = _ - _ + (_ - (_ - _))
    rw [tsub_tsub_eq_min, min_comm, tsub_add_min]
  rw [← smulEqEq, ← (B.smul _ γ (γ.smul _) fun _ => rfl).H (eventuallyGtAtTopMono i), theorEq hC hT i]
  rfl
theorem existsReflToRingEquiv (B : SpectralRepresentation X) (γ γ') :
    a.smul (subgroupZMod_5 p 0 1) (B.subMembership γ γ' 1) = B.subMembership γ γ' 0 := by
  have hf : a.smul (subgroupZMod_5 p 0 1) ((B.ofWeight γ).f 1) = (B.ofWeight γ).f 0 := by
    rw [(B.ofWeight γ).smul_F _ _ (valueNeZero_3 1), equivIdentity_5, Equiv.swap_apply_right]
  have hh : a.smul (subgroupZMod_5 p 0 1) ((B.ofWeight γ').h 1) = (B.ofWeight γ').h 0 :=
    ((B.ofWeight γ').smul_H _ _ (eventuallyGtAtTopMono 1)).trans
      (congrArg _ ((equivIdentity_15 0 1 1).trans (by rw [Equiv.swap_apply_right])))
  rw [SpectralRepresentation.subMembership, SpectralRepresentation.subMembership, coneIdentityActIdentityEq, hf, hh]

end ArithmeticProofFramework.ResidueGeometry.PerfectRingSigTheory
