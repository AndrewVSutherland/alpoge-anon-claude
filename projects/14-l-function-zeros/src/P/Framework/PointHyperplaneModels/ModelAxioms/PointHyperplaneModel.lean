module

public import P.Framework.PointHyperplaneModels.ModelAxioms.SuccAddIdentity
public import P.Framework.PointHyperplaneModels.ModelAxioms.FpSpace
import P.Framework.PointHyperplaneModels.ModelAxioms.Indep
import P.Framework.PointHyperplaneModels.ModelAxioms.TendstoGtAtTop
import P.Framework.PointHyperplaneModels.ModelAxioms.MatrixBound
import P.Framework.PointHyperplaneModels.ModelAxioms.HzBox
import P.Framework.PointHyperplaneModels.ModelAxioms.DistLeMeasure

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry
open RadialMetricAction IsCompleteCAT0

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {M N : FiniteMassSubmoduleSystem.{0} K}
structure PointHyperplaneModel (a : Action (eventuallyFixingGL p) M) where
  F : FpSpace p → M.F
  H : FpDual p → M.F
  smul_F : ∀ (g : eventuallyFixingGL p) d, d ≠ 0 → a.smul g (F d) = F (g.1 d)
  smul_H : ∀ (g : eventuallyFixingGL p) φ, IsNonzeroFinitelySupported p φ → a.smul g (H φ) = H (φ ∘ₗ g.1.symm.toLinearMap)
  F_smul : ∀ (c : ZMod p) d, c ≠ 0 → F (c • d) = F d
  H_smul : ∀ (c : ZMod p) φ, c ≠ 0 → H (c • φ) = H φ
  mean : (F (e p 0)).firstMoment = 0
  antipodal : L2Filtration.IsOpposite (F (e p 0)) (H (coordFunctional p 0))
  conePairing_F_F_eq_zero : conePairing (F (e p 0)) (F (e p 1)) = 0
  conePairing_F_H_eq_zero : conePairing (F (e p 0)) (H (coordFunctional p 1)) = 0
  conePairing_H_H_eq_zero : conePairing (H (coordFunctional p 0)) (H (coordFunctional p 1)) = 0
  box_F_add_self_left : F (e p 0 + e p 1) ⊞₂ F (e p 1) = F (e p 0) ⊞₂ F (e p 1)
  box_H_add_self_left : H (coordFunctional p 0 + coordFunctional p 1) ⊞₂ H (coordFunctional p 1) = H (coordFunctional p 0) ⊞₂ H (coordFunctional p 1)
structure SubDegLowFlagData (a : Action (eventuallyFixingGL p) M) where
  F : FpSpace p → M.F
  subgroupZMod_4 : ∀ (g : eventuallyFixingGL p) d, d ≠ 0 → a.smul g (F d) = F (g.1 d)
  smulEq : ∀ (c : ZMod p) d, c ≠ 0 → F (c • d) = F d
  mean : (F (e p 0)).firstMoment = 0
  hMatrixEqZero : conePairing (F (e p 0)) (F (e p 1)) = 0
  addIdentity_9 : F (e p 0 + e p 1) ⊞₂ F (e p 1) = F (e p 0) ⊞₂ F (e p 1)
variable {a : Action (eventuallyFixingGL p) M} {b : Action (eventuallyFixingGL p) N}
namespace PointHyperplaneModel
abbrev f (X : PointHyperplaneModel a) (i : ℕ) : M.F := X.F (e p i)
abbrev h (X : PointHyperplaneModel a) (i : ℕ) : M.F := X.H (coordFunctional p i)
abbrev IsBalancedAt (X : PointHyperplaneModel a) (i : ℕ) (z : M.F) : Prop := L2Filtration.PairingsCancelOnSteps (X.f i) (X.h i) z
def Eqv (X Y : PointHyperplaneModel a) : Prop := X.f 0 = Y.f 0 ∧ X.h 0 = Y.h 0
def Compatible (X Y : PointHyperplaneModel a) : Prop :=
  Y.IsBalancedAt 0 (X.f 0) ∧ Y.IsBalancedAt 0 (X.h 0) ∧ Y.IsBalancedAt 0 (X.f 1) ∧ Y.IsBalancedAt 0 (X.h 1)
def pointFiltration (X : PointHyperplaneModel a) (s : OnePoint (ZMod p)) : M.F := (1 / 2 : ℝ≥0) • (X.F (pointVector s) ⊞₂ X.H
    (pointCovector s))
abbrev pairing (X Y : PointHyperplaneModel a) : ℝ := conePairing (X.f 0) (Y.f 0)
def V (X : PointHyperplaneModel a) : M.F := X.f 0 ⊞₂ X.f 1
def V' (X : PointHyperplaneModel a) : M.F := X.h 0 ⊞₂ X.h 1
variable {X Y Z : PointHyperplaneModel a}

section PhaseMapZeroEvenPhaseData
open PairSmulSmulIffPairAddSmulAddSmulTheory
variable {u v : FpSpace p} {φ ψ : FpDual p}
private theorem subgroupZModFinsuppLapplyEq (X : PointHyperplaneModel a) (g : eventuallyFixingGL p) (i : ℕ) : a.smul g (X.f i) = X.F (g.1 (e p i)) :=
  X.smul_F g _ (valueNeZero_3 i)

private theorem finsuppLapplyIdentity_11 (X : PointHyperplaneModel a) (g : eventuallyFixingGL p) (i : ℕ) : a.smul g (X.h i) = X.H (toLinearMapOnePoint g (coordFunctional p
    i)) :=
  X.smul_H g _ (eventuallyGtAtTopMono i)

private structure MatrixAlgCondition (a : Action (eventuallyFixingGL p) M) (g : eventuallyFixingGL p) (u v : FpSpace p) (φ ψ : FpDual p) : Prop where
  f₀ : ∀ X : PointHyperplaneModel a, X.F u = a.smul g (X.f 0)
  f₁ : ∀ X : PointHyperplaneModel a, X.F v = a.smul g (X.f 1)
  h₀ : ∀ X : PointHyperplaneModel a, X.H φ = a.smul g (X.h 0)
  h₁ : ∀ X : PointHyperplaneModel a, X.H ψ = a.smul g (X.h 1)
private theorem relativeInequalityAtGtInl (a : Action (eventuallyFixingGL p) M) (h : frameInProof u v φ ψ) : ∃ g, MatrixAlgCondition a g u v φ ψ := by
  have h₁ := inv_ne_zero h.hValueNeZero_3
  have h₂ := inv_ne_zero h.hValueNeZero_6
  obtain ⟨g, g0Impl, g1, mInProof_2, subalgebraCoreCondition⟩ := frameInProof.existsDerivationIdentityForallFinTwo (u := u) (v := v) (φ := (φ u)⁻¹ • φ) (ψ := (ψ v)⁻¹ •
    ψ)
    ⟨h.hIntegrableOnGtRel_2.smul h₁, h.hIntegrableOnGtRel.smul h₂, by simp [h.hValueNeZero_3], by simp [h.hValueNeZero_6], by simp [h.eq₁], by simp
      [h.eq₂]⟩
    (by simp [h.hValueNeZero_3]) (by simp [h.hValueNeZero_6])
  exact ⟨g, ⟨fun X => by rw [subgroupZModFinsuppLapplyEq, g0Impl], fun X => by rw [subgroupZModFinsuppLapplyEq, g1],
    fun X => by rw [finsuppLapplyIdentity_11, mInProof_2, X.H_smul _ _ h₁], fun X => by rw [finsuppLapplyIdentity_11, subalgebraCoreCondition, X.H_smul _ _ h₂]⟩⟩

private theorem matrixIdentity_145 (g : eventuallyFixingGL p) (x y : M.F) : conePairing (a.smul g x) (a.smul g y) = conePairing x y :=
  matrixIdentity_20 _ _ x y

private theorem existsImp_3 (a : Action (eventuallyFixingGL p) M) (hu : u ≠ 0) : ∃ g, ∀ X : PointHyperplaneModel a, X.F u = a.smul g
    (X.f 0) := by
  obtain ⟨v, φ, ψ, fr⟩ := existsFrame_7 hu
  obtain ⟨g, hg⟩ := relativeInequalityAtGtInl a fr
  exact ⟨g, hg.f₀⟩

private theorem existsImp_4 (a : Action (eventuallyFixingGL p) M) (hφ : IsNonzeroFinitelySupported p φ) :
    ∃ g, ∀ X : PointHyperplaneModel a, X.H φ = a.smul g (X.h 0) := by
  obtain ⟨u, v, ψ, fr⟩ := existsFrame_8 hφ
  obtain ⟨g, hg⟩ := relativeInequalityAtGtInl a fr
  exact ⟨g, hg.h₀⟩

private theorem existsImp_5 (a : Action (eventuallyFixingGL p) M) (hφ : IsNonzeroFinitelySupported p φ) (h : φ u ≠ 0) :
    ∃ g, ∀ X : PointHyperplaneModel a, X.F u = a.smul g (X.f 0) ∧ X.H φ = a.smul g (X.h 0) := by
  obtain ⟨v, ψ, fr⟩ := existsFrame_4 hφ h
  obtain ⟨g, hg⟩ := relativeInequalityAtGtInl a fr
  exact ⟨g, fun X => ⟨hg.f₀ X, hg.h₀ X⟩⟩

end PhaseMapZeroEvenPhaseData
open PairSmulSmulIffPairAddSmulAddSmulTheory

theorem Eqv.F (h : Eqv X Y) {d} (hd : d ≠ 0) : X.F d = Y.F d := by
  obtain ⟨g, hg⟩ := existsImp_3 a hd
  rw [hg X, hg Y, h.1]

theorem Eqv.H (h : Eqv X Y) {φ} (hφ : IsNonzeroFinitelySupported p φ) : X.H φ = Y.H φ := by
  obtain ⟨g, hg⟩ := existsImp_4 a hφ
  rw [hg X, hg Y, h.2]

theorem valueEqZero_32 (X : PointHyperplaneModel a) {d φ} (hφ : IsNonzeroFinitelySupported p φ) (h : φ d ≠ 0) : L2Filtration.IsOpposite (X.F d) (X.H φ) := by
  obtain ⟨g, hg⟩ := existsImp_5 a hφ h
  rw [(hg X).1, (hg X).2]
  exact (coneInProof_5 _ _).mpr X.antipodal

theorem normIdentity (X : PointHyperplaneModel a) {d} (hd : d ≠ 0) : (X.F d).firstMoment = 0 := by
  obtain ⟨g, hg⟩ := existsImp_3 a hd
  rw [hg X]
  exact (coneIdentity_5 _ _ _).trans X.mean

theorem valueEqZero_89 (X : PointHyperplaneModel a) {φ} (hφ : IsNonzeroFinitelySupported p φ) : (X.H φ).firstMoment = 0 := by
  obtain ⟨g, hg⟩ := existsImp_4 a hφ
  rw [hg X]
  exact (coneIdentity_5 _ _ _).trans (by rw [X.antipodal.eNNRealLeBall, X.mean, neg_zero])

theorem powIdentity_12 (X : PointHyperplaneModel a) {d} (hd : d ≠ 0) : radius (X.F d) = radius (X.f 0) := by
  obtain ⟨g, hg⟩ := existsImp_3 a hd
  rw [hg X]
  exact coneIdentity_4 _ _ _

theorem matrixEqMatrixEq (X : PointHyperplaneModel a) {φ} (hφ : IsNonzeroFinitelySupported p φ) : radius (X.H φ) = radius (X.f 0) := by
  obtain ⟨g, hg⟩ := existsImp_4 a hφ
  rw [hg X]
  exact (coneIdentity_4 _ _ _).trans X.antipodal.addMonoidAlgebraEqSupport

private theorem finsuppLapplyNeZero (j : ℕ) : coordFunctional p j (e p j) ≠ 0 := (frameInProof_53 (Nat.succ_ne_self j).symm).hValueNeZero_3

private theorem swapApplyEqIff (X : PointHyperplaneModel a) (j : ℕ) : L2Filtration.IsOpposite (X.f j) (X.h j) := X.valueEqZero_32 (eventuallyGtAtTopMono j)
    (finsuppLapplyNeZero j)

private theorem matrixIdentity_1320 (X : PointHyperplaneModel a) {i j : ℕ} (h : i ≠ j) :
    conePairing (X.F (e p i)) (X.F (e p j)) = 0 ∧ conePairing (X.H (coordFunctional p i)) (X.H (coordFunctional p j)) = 0 := by
  obtain ⟨g, hg⟩ := relativeInequalityAtGtInl a (frameInProof_53 (p := p) h)
  rw [hg.f₀ X, hg.f₁ X, hg.h₀ X, hg.h₁ X, matrixIdentity_145, matrixIdentity_145]
  exact ⟨X.conePairing_F_F_eq_zero, X.conePairing_H_H_eq_zero⟩

private theorem matrixEqZero_96 (X : PointHyperplaneModel a) : conePairing (X.f 1) (X.h 0) = 0 := by
  obtain ⟨g, hg⟩ := relativeInequalityAtGtInl a (frameInProof_53 one_ne_zero)
  rw [f, h, hg.f₀ X, hg.h₁ X, matrixIdentity_145]
  exact X.conePairing_F_H_eq_zero

theorem topConstSmul (X : PointHyperplaneModel a) : Compatible X X :=
  ⟨X.antipodal.constSmul, X.antipodal.constSmulConst,
    (X.antipodal.sEqStep _).2 (by rw [matrixIdentity, X.conePairing_F_F_eq_zero, matrixEqZero_96, add_zero]),
    (X.antipodal.sEqStep _).2 (by rw [matrixIdentity, X.conePairing_F_H_eq_zero, matrixIdentity, X.conePairing_H_H_eq_zero, add_zero])⟩

private theorem Compatible.impTop (h : Compatible X Y) {u v φ ψ} (fr : frameInProof u v φ ψ) :
    L2Filtration.PairingsCancelOnSteps (Y.F u) (Y.H φ) (X.F u) ∧ L2Filtration.PairingsCancelOnSteps (Y.F u) (Y.H φ) (X.H φ) ∧
      L2Filtration.PairingsCancelOnSteps (Y.F u) (Y.H φ) (X.F v) ∧ L2Filtration.PairingsCancelOnSteps (Y.F u) (Y.H φ) (X.H ψ) := by
  obtain ⟨g, hg⟩ := relativeInequalityAtGtInl a fr
  rw [hg.f₀ X, hg.f₀ Y, hg.h₀ X, hg.h₀ Y, hg.f₁ X, hg.h₁ X]
  exact ⟨(coneInProof_4 _ _).2 h.1, (coneInProof_4 _ _).2 h.2.1, (coneInProof_4 _ _).2 h.2.2.1, (coneInProof_4
    _ _).2 h.2.2.2⟩

theorem Compatible.symm (h : Compatible X Y) : Compatible Y X := by
  have h' := h.impTop (frameInProof_53 (p := p) (one_ne_zero (α := ℕ)))
  have k := matrixNonposMatrixIdentity X.antipodal Y.antipodal h.1 h.2.1
  have k' := matrixNonposMatrixIdentity X.antipodal (swapApplyEqIff Y 1) h'.2.2.1 h'.2.2.2
  exact ⟨k.1, k.2, k'.1, k'.2⟩

theorem Compatible.congr {X' Y'} (h : Compatible X Y) (hX : Eqv X X') (hY : Eqv Y Y') : Compatible X' Y' := by
  have f1 : X'.f 1 = X.f 1 := (hX.F (valueNeZero_3 1)).symm
  have h1 : X'.h 1 = X.h 1 := (hX.H (eventuallyGtAtTopMono 1)).symm
  rw [Compatible, IsBalancedAt, IsBalancedAt, IsBalancedAt, IsBalancedAt, ← hX.1, ← hX.2, ← hY.1, ← hY.2, f1, h1]
  exact h

theorem Compatible.impTopSmulEq (h : Compatible X Y) {d φ v} (hφ : IsNonzeroFinitelySupported p φ) (hd : φ d ≠ 0) (hvImpl : v ≠ 0)
    (hf : φ v = 0 ∨ ∃ c : ZMod p, v = c • d) : L2Filtration.PairingsCancelOnSteps (Y.F d) (Y.H φ) (X.F v) := by
  rcases hf with hf | ⟨c, rfl⟩
  · obtain ⟨ψ, fr⟩ := existsFrame_3 hφ hd hvImpl hf
    exact (h.impTop fr).2.2.1
  · obtain ⟨w, ψ, fr⟩ := existsFrame_4 hφ hd
    rw [X.F_smul c d (by rintro rfl; exact hvImpl (zero_smul _ d))]
    exact (h.impTop fr).1

theorem Compatible.impTopLeftNeZeroOfSmul (h : Compatible X Y) {d φ ψ} (hφ : IsNonzeroFinitelySupported p φ) (hd : φ d ≠ 0) (hψ : IsNonzeroFinitelySupported p ψ)
    (hf : ψ d = 0 ∨ ∃ c : ZMod p, ψ = c • φ) : L2Filtration.PairingsCancelOnSteps (Y.F d) (Y.H φ) (X.H ψ) := by
  rcases hf with hf | ⟨c, rfl⟩
  · obtain ⟨v, fr⟩ := existsFrame_5 hφ hd hψ hf
    exact (h.impTop fr).2.2.2
  · obtain ⟨w, ψ, fr⟩ := existsFrame_4 hφ hd
    rw [X.H_smul c φ (by rintro rfl; exact hψ.1 (zero_smul _ φ))]
    exact (h.impTop fr).2.1

theorem powIdentity_44 (X : PointHyperplaneModel a) (ι : ℕ ↪ ℕ) (n) :
    radius (succAddIdentity (fun i => X.f (ι i)) n) ^ 2 = radius (X.f 0) ^ 2 * n ∧
      radius (succAddIdentity (fun i => X.h (ι i)) n) ^ 2 = radius (X.f 0) ^ 2 * n := by
  have hi : ∀ {i k : ℕ}, i < k → ι k ≠ ι i := fun h => ι.injective.ne h.ne'
  exact ⟨powIdentity_134 (x' := fun i => X.h (ι i)) (fun i => swapApplyEqIff X _) (fun i => X.powIdentity_12 (valueNeZero_3
    _))
      (fun i k hk => ⟨(swapApplyEqIff X _).evalIffAeval ((topConstSmul X).impTopSmulEq (eventuallyGtAtTopMono _) (finsuppLapplyNeZero _) (valueNeZero_3
        _)
        (.inl (frameInProof_53 (hi hk)).eq₁)), (matrixIdentity_1320 X (hi hk)).1⟩) n,
    powIdentity_134 (x' := fun i => X.f (ι i)) (fun i => (swapApplyEqIff X _).symm) (fun i => X.matrixEqMatrixEq
      (eventuallyGtAtTopMono _))
      (fun i k hk => ⟨(swapApplyEqIff X _).symm.evalIffAeval ((topConstSmul X).impTopLeftNeZeroOfSmul (eventuallyGtAtTopMono _) (finsuppLapplyNeZero _)
        (eventuallyGtAtTopMono _) (.inl (frameInProof_53 (hi hk).symm).eq₁)).symm, (matrixIdentity_1320 X (hi hk)).2⟩) n⟩

private theorem matrixBound_210 (X Y : PointHyperplaneModel a) : (conePairing (X.f 1) (Y.f 0) ≤ 0 ∧ conePairing (X.f 1) (Y.h 0) ≤ 0) ∧
    conePairing (X.h 1) (Y.f 0) ≤ 0 ∧ conePairing (X.h 1) (Y.h 0) ≤ 0 := by
  have mv := fun i : ℕ => relativeInequalityAtGtInl a (frameInProof_53 (p := p) (j := succSuccInjective i) (Nat.succ_ne_zero i).symm)
  have b := powIdentity_44 X succSuccInjective
  have go := fun (x : ℕ → M.F) ξ (hb : ∀ n : ℕ, radius (succAddIdentity x n) ^ 2 = radius (X.f 0) ^ 2 * n)
    (he : ∀ i, conePairing (x i) ξ = conePairing (x 0) ξ) => tNonpos (fun n => (hb n).le) (fun i => (he
      i).ge)
  refine ⟨⟨go (X.f ∘ succSuccInjective) _ (fun n => (b n).1) fun i => ?_, go (X.f ∘ succSuccInjective) _ (fun n => (b n).1) fun
    i => ?_⟩,
    go (X.h ∘ succSuccInjective) _ (fun n => (b n).2) fun i => ?_, go (X.h ∘ succSuccInjective) _ (fun n => (b n).2) fun i =>
      ?_⟩ <;>
    obtain ⟨g, hg⟩ := mv i
  exacts [(congrArg₂ conePairing (hg.f₁ X) (hg.f₀ Y)).trans (matrixIdentity_145 g _ _),
    (congrArg₂ conePairing (hg.f₁ X) (hg.h₀ Y)).trans (matrixIdentity_145 g _ _),
    (congrArg₂ conePairing (hg.h₁ X) (hg.f₀ Y)).trans (matrixIdentity_145 g _ _),
    (congrArg₂ conePairing (hg.h₁ X) (hg.h₀ Y)).trans (matrixIdentity_145 g _ _)]

private structure MatrixAddRightEmbeddingData (X Y : PointHyperplaneModel a) (u v : FpSpace p) (φ ψ : FpDual p) : Prop where
  hcoordEachInl : conePairing (X.F u) (Y.F u) = pairing X Y
  DifferentiableCondition : conePairing (X.F u) (Y.H φ) = -pairing X Y
  HF : conePairing (X.H φ) (Y.F u) = -pairing X Y
  HH : conePairing (X.H φ) (Y.H φ) = pairing X Y
  hMatrixEqZero_6 : conePairing (X.F v) (Y.F u) = 0
  hMatrixEqZero_7 : conePairing (X.F v) (Y.H φ) = 0
  hMatrixEqZero_4 : conePairing (X.H ψ) (Y.F u) = 0
  hMatrixEqZero_5 : conePairing (X.H ψ) (Y.H φ) = 0
private theorem Compatible.mvPolynomialEqAeval_3 (h : Compatible X Y) {u v φ ψ} (fr : frameInProof u v φ ψ) : MatrixAddRightEmbeddingData X Y u v φ ψ := by
  obtain ⟨g, hg⟩ := relativeInequalityAtGtInl a fr
  have k1Impl := (X.antipodal.sEqStep _).1 h.symm.1
  have k2Impl := (Y.antipodal.sEqStep _).1 h.1
  have k3 := (Y.antipodal.sEqStep _).1 h.2.1
  have k4 := (Y.antipodal.sEqStep _).1 h.2.2.1
  have k5 := (Y.antipodal.sEqStep _).1 h.2.2.2
  have n := matrixBound_210 X Y
  rw [matrixIdentity (Y.f 0), matrixIdentity (Y.f 0)] at k1Impl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [hg.f₀ X, hg.f₀ Y, hg.f₁ X, hg.h₀ X, hg.h₀ Y, hg.h₁ X, matrixIdentity_145, pairing] <;> linarith

theorem Compatible.matrixEqIntegral (h : Compatible X Y) {d} (hd : d ≠ 0) : conePairing (X.F d) (Y.F d) = pairing X Y := by
  obtain ⟨v, φ, ψ, fr⟩ := existsFrame_7 hd
  exact (h.mvPolynomialEqAeval_3 fr).hcoordEachInl

theorem Compatible.matrixEqIntegral_3 (h : Compatible X Y) {φ} (hφ : IsNonzeroFinitelySupported p φ) : conePairing (X.H φ) (Y.H φ) = pairing X Y := by
  obtain ⟨u, v, ψ, fr⟩ := existsFrame_8 hφ
  exact (h.mvPolynomialEqAeval_3 fr).HH

theorem Compatible.matrixEqIntegral_2 (h : Compatible X Y) {d φ} (hφ : IsNonzeroFinitelySupported p φ) (hd : d ≠ 0) :
    conePairing (X.F d) (Y.H φ) = if φ d = 0 then 0 else -pairing X Y := by
  split_ifs with h0
  · obtain ⟨u, ψ, fr⟩ := existsFrame_6 hφ hd h0
    exact (h.mvPolynomialEqAeval_3 fr).hMatrixEqZero_7
  · obtain ⟨v, ψ, fr⟩ := existsFrame_4 hφ h0
    exact (h.mvPolynomialEqAeval_3 fr).DifferentiableCondition

theorem Compatible.matrixEqZero_26 (h : Compatible X Y) {u v} (huv : LinearIndependent (ZMod p) ![u, v]) :
    conePairing (X.F u) (Y.F v) = 0 := by
  obtain ⟨φ, ψ, fr, -⟩ := frameIdentity_3 huv
  exact (h.mvPolynomialEqAeval_3 fr.symm).hMatrixEqZero_6

theorem Compatible.matrixEqZero_29 (h : Compatible X Y) {φ ψ} (hφ : IsNonzeroFinitelySupported p φ) (hψ : IsNonzeroFinitelySupported p ψ)
    (huv : LinearIndependent (ZMod p) ![φ, ψ]) : conePairing (X.H φ) (Y.H ψ) = 0 := by
  obtain ⟨u, v, fr, -⟩ := frameIdentity hφ hψ huv
  exact (h.mvPolynomialEqAeval_3 fr.symm).hMatrixEqZero_5

private theorem continuousContinuousEq (g : eventuallyFixingGL p) (x y : M.F) : a.smul g (x ⊞₂ y) = a.smul g x ⊞₂ a.smul g y :=
  coneIdentity _ _ x y

private theorem addIdentity_934 (X : PointHyperplaneModel a) {u v : FpSpace p} (h : LinearIndependent (ZMod p) ![u, v]) :
    X.F (u + v) ⊞₂ X.F v = X.F u ⊞₂ X.F v := by
  obtain ⟨φ, ψ, fr, h₁, h₂⟩ := frameIdentity_3 h
  obtain ⟨g, rfl, rfl, -⟩ := fr.existsDerivationIdentityForallFinTwo h₁ h₂
  rw [← map_add, ← X.smul_F g _ (by simpa [pointVector] using valueNeZero_5 ((1 : ZMod p) : OnePoint (ZMod
    p))), ← subgroupZModFinsuppLapplyEq, ← subgroupZModFinsuppLapplyEq,
    ← continuousContinuousEq, ← continuousContinuousEq, X.box_F_add_self_left]

private theorem addIdentity_1072 (X : PointHyperplaneModel a) {φ ψ : FpDual p} (hφ : IsNonzeroFinitelySupported p φ) (hψ : IsNonzeroFinitelySupported p ψ)
    (h : LinearIndependent (ZMod p) ![φ, ψ]) : X.H (φ + ψ) ⊞₂ X.H ψ = X.H φ ⊞₂ X.H ψ := by
  obtain ⟨u, v, fr, h₁, h₂⟩ := frameIdentity hφ hψ h
  obtain ⟨g, -, -, rfl, rfl⟩ := fr.existsDerivationIdentityForallFinTwo h₁ h₂
  rw [← LinearMap.add_comp, ← X.smul_H g _ (by simpa [pointCovector, add_comm] using
    (linearMapZeroApply ((-1 : ZMod p) : OnePoint           (ZMod p))).smul (neg_ne_zero.2 (one_ne_zero (α :=
      ZMod p)))),
    ← finsuppLapplyIdentity_11, ← finsuppLapplyIdentity_11, ← continuousContinuousEq, ← continuousContinuousEq, X.box_H_add_self_left]

theorem smulEqCongEq (X : PointHyperplaneModel a) {u v u' v'} (h : LinearIndependent (ZMod p) ![u, v])
    (hs : Submodule.span (ZMod p) {u, v} = Submodule.span (ZMod p) {u', v'}) :
    X.F u ⊞₂ X.F v = X.F u' ⊞₂ X.F v' :=
  spanIdentity_32 (P := ⊤) (B := fun u v => X.F u ⊞₂ X.F v) (fun _ _ => boxMidIdentityEq _ _)
    (fun c u v hc => by simp only [X.F_smul c u hc]) (fun _ _ _ _ h => X.addIdentity_934 h) trivial trivial
      h hs

theorem neZeroEq (X : PointHyperplaneModel a) {u v u' v'} (hu : IsNonzeroFinitelySupported p u) (hvImpl : IsNonzeroFinitelySupported p v)
    (h : LinearIndependent (ZMod p) ![u, v])
    (hs : Submodule.span (ZMod p) {u, v} = Submodule.span (ZMod p) {u', v'}) :
    X.H u ⊞₂ X.H v = X.H u' ⊞₂ X.H v' :=
  spanIdentity_32 (P := submoduleZMod_84 p) (B := fun u v => X.H u ⊞₂ X.H v) (fun _ _ => boxMidIdentityEq _ _)
    (fun c u v hc => by simp only [X.H_smul c u hc])
    (fun _ hu _ hvImpl h => X.addIdentity_1072 ⟨fun h0 => h.ne_zero 0 (by simpa using h0), hu⟩
      ⟨fun h0 => h.ne_zero 1 (by simpa using h0), hvImpl⟩ h) hu.2 hvImpl.2 h hs

private theorem impTopBoxMap (X : PointHyperplaneModel a) {u v φ ψ} (fr : frameInProof u v φ ψ) :
    L2Filtration.IsOpposite (X.F u ⊞₂ X.F v) (X.H φ ⊞₂ X.H ψ) ∧ ∀ z, L2Filtration.PairingsCancelOnSteps (X.F u) (X.H φ) z → L2Filtration.PairingsCancelOnSteps (X.F
      v) (X.H ψ) z →
      L2Filtration.PairingsCancelOnSteps (X.F u ⊞₂ X.F v) (X.H φ ⊞₂ X.H ψ) z := by
  have k := (topConstSmul X).impTop fr
  have o := X.valueEqZero_32 fr.hIntegrableOnGtRel_2 fr.hValueNeZero_3
  have o' := X.valueEqZero_32 fr.hIntegrableOnGtRel fr.hValueNeZero_6
  rw [boxMidIdentityEq (X.F u), boxMidIdentityEq (X.H φ)]
  exact ⟨o.box o' k.2.2.1 k.2.2.2, fun z hz hz' => o.boxHz o' k.2.2.1 k.2.2.2 hz hz'⟩

theorem zeroNeOneSub (X : PointHyperplaneModel a) : L2Filtration.IsOpposite X.V X.V' :=
  (impTopBoxMap X (frameInProof_53 zero_ne_one)).1

theorem matrixIdentity_184 (X : PointHyperplaneModel a) {χ : FpDual p} (hχ : χ = 0 ∨ IsNonzeroFinitelySupported p χ) {S : M.Sub Unit}
    (h : ∀ v ψ, χ v = 0 → IsNonzeroFinitelySupported p ψ → ψ v ≠ 0 → L2Filtration.PairingsCancelAt (X.F v) (X.H ψ) S) {v ψ} (hvImpl : χ v =
      0)
    (hψ : IsNonzeroFinitelySupported p ψ) (h' : ψ v ≠ 0) : conePairing (L2Filtration.ofLatticeElement S) (X.F v) = 0 ∧ conePairing (L2Filtration.ofLatticeElement S) (X.H ψ) = 0 :=
      by
  obtain ⟨N, hN⟩ := atTopIdentity hχ hψ h'
  have c : ∀ n ≥ N, conePairing (L2Filtration.ofLatticeElement S) (X.F (e p n)) = conePairing (L2Filtration.ofLatticeElement S) (X.F v) ∧
      conePairing (L2Filtration.ofLatticeElement S) (X.H (coordFunctional p n)) = -conePairing (L2Filtration.ofLatticeElement S) (X.F v) := by
    intro n hn
    obtain ⟨adjoinSimple_5, ψ', hψ', hv', hn'⟩ := hN n hn
    have k1Impl := h _ _ adjoinSimple_5 hψ' hn'
    have k2Impl := h _ _ hvImpl hψ' hv'
    have k3 := h _ _ adjoinSimple_5 (eventuallyGtAtTopMono n) (finsuppLapplyNeZero n)
    unfold L2Filtration.PairingsCancelAt at k1Impl k2Impl k3
    constructor <;> linarith
  let ι : ℕ ↪ ℕ := ⟨fun i => i + N, add_left_injective N⟩
  have b := powIdentity_44 X ι
  have l1 := tNonpos (x := X.f ∘ ι) (ξ := L2Filtration.ofLatticeElement S) (t := conePairing (L2Filtration.ofLatticeElement S) (X.F v))
    (fun k => (b k).1.le) fun i => by rw [matrixIdentity ((X.f ∘ ι) i)]; exact (c _ (Nat.le_add_left N
      i)).1.ge
  have l2Impl := tNonpos (x := X.h ∘ ι) (ξ := L2Filtration.ofLatticeElement S) (t := -conePairing (L2Filtration.ofLatticeElement S) (X.F v))
    (fun k => (b k).2.le) fun i => by rw [matrixIdentity ((X.h ∘ ι) i)]; exact (c _ (Nat.le_add_left N
      i)).2.ge
  have k := h v ψ hvImpl hψ h'
  unfold L2Filtration.PairingsCancelAt at k
  constructor <;> linarith

theorem setoidInProof_4 (X : PointHyperplaneModel a) {s t} (h : s ≠ t) : L2Filtration.IsOpposite (X.pointFiltration s) (X.pointFiltration t) := by
  have fr := frameInProof_56 h
  have k := (topConstSmul X).impTop fr
  have o := (X.valueEqZero_32 fr.hIntegrableOnGtRel_2 fr.hValueNeZero_3).box (X.valueEqZero_32 fr.hIntegrableOnGtRel fr.hValueNeZero_6).symm k.2.2.2 k.2.2.1
  rw [boxMidIdentityEq (X.H (pointCovector s))] at o
  exact o.smul _

private theorem Compatible.matrixIdentity_569 (h : Compatible X Y) {u v φ ψ} (fr : frameInProof u v φ ψ) :
    conePairing (X.F u ⊞₂ X.H ψ) (Y.F u ⊞₂ Y.H ψ) = 2 * pairing X Y ∧ conePairing (X.F u ⊞₂ X.H ψ) (Y.F v ⊞₂ Y.H φ) = -(2
      * pairing X Y) := by
  have P : ∀ {x y z : M.F}, L2Filtration.IsOpposite x y → L2Filtration.PairingsCancelOnSteps y x z → IdealIndRenameBindData x y z := fun o k => o.evalIffAeval k.symm
  have hImageMonoIdentity := (X.valueEqZero_32 fr.hIntegrableOnGtRel fr.hValueNeZero_6).symm
  have hRatFuncIdentity := (Y.valueEqZero_32 fr.hIntegrableOnGtRel fr.hValueNeZero_6).symm
  have hUpdateBoundIdentity := (Y.valueEqZero_32 fr.hIntegrableOnGtRel_2 fr.hValueNeZero_3).symm
  have a1 := (topConstSmul X).impTop fr.symm
  have a2 := h.symm.impTop fr.symm
  have a3 := h.impTop fr.symm
  have a4Impl := (topConstSmul Y).impTop fr.symm
  have b1Impl := h.impTop fr
  have b2Impl := (topConstSmul Y).impTop fr
  have t := h.mvPolynomialEqAeval_3 fr
  have t' := h.mvPolynomialEqAeval_3 fr.symm
  rw [IdealIndRenameBindData.matrixBound_24 hImageMonoIdentity hRatFuncIdentity (P hImageMonoIdentity a1.2.2.1) (P hImageMonoIdentity a2.2.2.1) (P hImageMonoIdentity a2.2.1) (P hRatFuncIdentity a3.2.2.1) (P hRatFuncIdentity
    a4Impl.2.2.1)
      (P hRatFuncIdentity a3.2.1),
    IdealIndRenameBindData.matrixBound_24 hImageMonoIdentity hUpdateBoundIdentity (P hImageMonoIdentity a1.2.2.1) (P hImageMonoIdentity a2.1) (P hImageMonoIdentity a2.2.2.2) (P hUpdateBoundIdentity b1Impl.1) (P hUpdateBoundIdentity b2Impl.2.2.1)
      (P hUpdateBoundIdentity b1Impl.2.2.2)]
  constructor <;> linarith [t.hcoordEachInl, t.hMatrixEqZero_4, t'.hMatrixEqZero_7, t'.HH, t'.hMatrixEqZero_6, t'.HF, t.DifferentiableCondition, t.hMatrixEqZero_5]

private theorem yIdentity_4 (s : OnePoint (ZMod p)) : ∃ t, s ≠ t ∧ ∀ X : PointHyperplaneModel a,
    X.V = X.F (pointVector s) ⊞₂ X.F (pointVector t) ∧ X.V' = X.H (pointCovector t) ⊞₂ X.H (pointCovector s) := by
  have i := (frameInProof_53 (p := p) zero_ne_one).pEqZero
  have i' := (frameInProof_53 (p := p) zero_ne_one).indep'
  induction s using OnePoint.rec with
  | infty => exact ⟨(0 : ZMod p), OnePoint.infty_ne_coe 0, fun X =>
      ⟨X.smulEqCongEq i ((submoduleIdentity_67 0).trans (by rw [Set.pair_comm])),
        (X.neZeroEq (eventuallyGtAtTopMono 0) (eventuallyGtAtTopMono 1) i' (submoduleIdentity_60 0)).trans (boxMidIdentityEq _ _)⟩⟩
  | coe c => exact ⟨OnePoint.infty, OnePoint.coe_ne_infty c, fun X =>
      ⟨X.smulEqCongEq i (submoduleIdentity_67 c), X.neZeroEq (eventuallyGtAtTopMono 0) (eventuallyGtAtTopMono 1) i' (submoduleIdentity_60 c)⟩⟩

theorem Compatible.matrixIdentity_87 (h : Compatible X Y) (s t) [Decidable (s = t)] :
    conePairing (X.pointFiltration s) (Y.pointFiltration t) = if s = t then pairing X Y / 2 else -pairing X Y / 2 := by
  rw [pointFiltration, pointFiltration, matrixIdentity_9]
  split_ifs with hst
  · subst hst
    obtain ⟨t', ht', -⟩ := yIdentity_4 (a := a) s
    rw [(h.matrixIdentity_569 (frameInProof_56 ht')).1]
    push_cast
    ring
  · rw [(h.matrixIdentity_569 (frameInProof_56 hst)).2]
    push_cast
    ring

theorem Compatible.setoidInProof_9 (h : Compatible X Y) {s t} (hst : s ≠ t) :
    L2Filtration.PairingsCancelOnSteps (Y.pointFiltration s) (Y.pointFiltration t) (X.pointFiltration s) ∧ L2Filtration.PairingsCancelOnSteps (Y.pointFiltration s) (Y.pointFiltration t) (X.pointFiltration t) := by
  classical
  have o := Y.setoidInProof_4 hst
  refine ⟨(o.sEqStep _).2 ?_, (o.sEqStep _).2 ?_⟩ <;> rw [h.matrixIdentity_87, h.matrixIdentity_87] <;>
    simp [hst, Ne.symm hst] <;> ring

theorem Compatible.setoidInProof_5 (h : Compatible X Y) (s) : L2Filtration.PairingsCancelOnSteps Y.V Y.V' (X.pointFiltration s) ∧
    L2Filtration.PairingsCancelOnSteps Y.V Y.V' (X.F (pointVector s)) ∧ L2Filtration.PairingsCancelOnSteps Y.V Y.V' (X.H (pointCovector s)) := by
  obtain ⟨t, hst, hV⟩ := yIdentity_4 (a := a) s
  have fr := frameInProof_56 hst
  have k := h.impTop fr
  have k' := h.impTop fr.symm
  obtain ⟨o, ok⟩ := impTopBoxMap Y fr
  rw [(hV Y).1, (hV Y).2]
  have instFintypeInProof := ok _ k.1 k'.2.2.1
  have traceEqMul := ok _ k.2.2.2 k'.2.1
  exact ⟨o.smulStep (o.stepInProof instFintypeInProof traceEqMul) _, instFintypeInProof, traceEqMul⟩

private theorem xIdentity_53 (x : M.F) : (1 / 2 : ℝ≥0) • (x ⊞₂ x) = x := by
  have e := addIdentity_5 (1 : ℝ≥0) 1 x
  rw [one_smul] at e
  rw [e, smul_smul]
  norm_num

theorem setoidIdentity_2 (X : PointHyperplaneModel a) (s) : X.pointFiltration s ⊞₂ (1 / 2 : ℝ≥0) • X.V = X.F (pointVector s) ∧
    X.pointFiltration s ⊞₂ (1 / 2 : ℝ≥0) • X.V' = X.H (pointCovector s) := by
  obtain ⟨t, hst, hV⟩ := yIdentity_4 (a := a) s
  have fr := frameInProof_56 hst
  have k := (topConstSmul X).impTop fr
  have k' := (topConstSmul X).impTop fr.symm
  have o := X.valueEqZero_32 fr.hIntegrableOnGtRel_2 fr.hValueNeZero_3
  have o' := (X.valueEqZero_32 fr.hIntegrableOnGtRel fr.hValueNeZero_6).symm
  rw [(hV X).1, (hV X).2, pointFiltration, ← boxIdentity, ← boxIdentity,
    IdealIndRenameBindData.hnEq o' (o'.evalIffAeval k'.2.2.1.symm) (o'.evalIffAeval k'.2.2.1.symm), boxMidIdentityEq (X.F _) (X.H _),
    boxMidIdentityEq (X.H (pointCovector t)), IdealIndRenameBindData.hnEq o (o.evalIffAeval k.2.2.2) (o.evalIffAeval k.2.2.2), xIdentity_53,
    xIdentity_53]
  exact ⟨rfl, rfl⟩

theorem Eqv.setoidInProof (h : Eqv X Y) (s) : X.pointFiltration s = Y.pointFiltration s := by
  rw [PointHyperplaneModel.pointFiltration, PointHyperplaneModel.pointFiltration, h.F (valueNeZero_5 s), h.H (linearMapZeroApply s)]

private theorem continuousContinuousEq_2 (g : eventuallyFixingGL p) (t : ℝ≥0) (x : M.F) : a.smul g (t • x) = t • a.smul g x :=
  coneIdentity_2 _ _ t x

private theorem setoidIdentity_28 (X : PointHyperplaneModel a) (m : ℕ) :
    a.smul (subgroupZMod_5 p 1 (m + 1)) (X.pointFiltration (0 : ZMod p)) = (1 / 2 : ℝ≥0) • (X.h (m + 1) ⊞₂ X.f 0) ∧
      a.smul (subgroupZMod_5 p 1 (m + 1)) (X.pointFiltration OnePoint.infty) = (1 / 2 : ℝ≥0) • (X.f (m + 1) ⊞₂ X.h 0) :=
        by
  have s0 : (subgroupZMod_5 p 1 (m + 1)).1 (e p 0) = e p 0 := by
    simp [subgroupZMod_5, subgroupZMod_18, e, Equiv.swap_apply_of_ne_of_ne zero_ne_one (Nat.succ_ne_zero m).symm]
  have s1 : (subgroupZMod_5 p 1 (m + 1)).1 (e p 1) = e p (m + 1) := by simp [subgroupZMod_5, subgroupZMod_18, e]
  have t0 : toLinearMapOnePoint (subgroupZMod_5 p 1 (m + 1)) (coordFunctional p 0) = coordFunctional p 0 := by
    ext v
    simp [subgroupZMod_5, subgroupZMod_18, coordFunctional, Finsupp.single_apply, Equiv.swap_apply_eq_iff,
      Equiv.swap_apply_of_ne_of_ne zero_ne_one (Nat.succ_ne_zero m).symm]
  have t1 : toLinearMapOnePoint (subgroupZMod_5 p 1 (m + 1)) (coordFunctional p 1) = coordFunctional p (m + 1) := by
    ext v
    simp [subgroupZMod_5, subgroupZMod_18, coordFunctional, Finsupp.single_apply, Equiv.swap_apply_eq_iff]
  have v0 : X.F (pointVector ((0 : ZMod p) : OnePoint (ZMod p))) = X.f 0 := by simp [pointVector]
  have pairIdentity : X.H (pointCovector ((0 : ZMod p) : OnePoint (ZMod p))) = X.h 1 := by
    rw [show pointCovector ((0 : ZMod p) : OnePoint (ZMod p)) = (-1 : ZMod p) • coordFunctional p 1 by simp [pointCovector]]
    exact X.H_smul _ _ (neg_ne_zero.mpr one_ne_zero)
  have idealInProof_6 : X.F (pointVector (OnePoint.infty : OnePoint (ZMod p))) = X.f 1 := rfl
  have singleMembership : X.H (pointCovector (OnePoint.infty : OnePoint (ZMod p))) = X.h 0 := rfl
  refine ⟨?_, ?_⟩
  · rw [pointFiltration, continuousContinuousEq_2, continuousContinuousEq, v0, pairIdentity, subgroupZModFinsuppLapplyEq, finsuppLapplyIdentity_11, s0, t1, boxMidIdentityEq]
  · rw [pointFiltration, continuousContinuousEq_2, continuousContinuousEq, idealInProof_6, singleMembership, subgroupZModFinsuppLapplyEq, finsuppLapplyIdentity_11, s1, t0]

theorem tendstoGtSetoid (X : PointHyperplaneModel a) (n : ℕ) :
    Tendsto (distLimUnder fun l => a.smul (subgroupZMod_5 p 1 (l + n + 1)) (X.pointFiltration (0 : ZMod p))) atTop
      (𝓝 ((1 / 2 : ℝ≥0) • X.f 0)) ∧
    Tendsto (distLimUnder fun l => a.smul (subgroupZMod_5 p 1 (l + n + 1)) (X.pointFiltration OnePoint.infty)) atTop
      (𝓝 ((1 / 2 : ℝ≥0) • X.h 0)) := by
  let ι : ℕ ↪ ℕ := ⟨fun l => l + n + 1, fun i j h => by simpa using h⟩
  have hNeInProof : ∀ l, ι l ≠ 0 := fun l => Nat.succ_ne_zero _
  simp only [setoidIdentity_28]
  have b := powIdentity_44 X ι
  exact ⟨tendstoGtAtTop_52 X.antipodal (fun i => X.antipodal.evalIffAeval ((topConstSmul X).impTopLeftNeZeroOfSmul (eventuallyGtAtTopMono 0)
    (finsuppLapplyNeZero 0)
      (eventuallyGtAtTopMono _) (.inl (frameInProof_53 (hNeInProof i)).eq₁))) (fun k => (b k).2) _,
    tendstoGtAtTop_52 X.antipodal.symm (fun i => X.antipodal.symm.evalIffAeval ((topConstSmul X).impTopSmulEq (eventuallyGtAtTopMono
      0)
      (finsuppLapplyNeZero 0) (valueNeZero_3 _) (.inl (frameInProof_53 (hNeInProof i).symm).eq₁)).symm) (fun k => (b k).1) _⟩

end PointHyperplaneModel

end ArithmeticProofFramework.ResidueGeometry
