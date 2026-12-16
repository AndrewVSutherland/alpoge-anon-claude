module

public import P.Framework.PointHyperplaneModels.ModelConstruction.LeAntisymmSqLeSq
public import P.Framework.PointHyperplaneModels.CellDecompositions.PderivEqAeval
import P.Framework.PointHyperplaneModels.CellDecompositions.AdjoinIdentity
import P.Framework.PointHyperplaneModels.CellDecompositions.AddIdentity
import P.Framework.PointHyperplaneModels.ModelConstruction.TEqZero

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry.PerfectRingPosTheory
open RadialMetricAction IsCompleteCAT0
open BinaryForms
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p]
  [Algebra (ZMod p) K]
variable {M N : FiniteMassSubmoduleSystem.{0} K} {a : Action (eventuallyFixingGL p) M} {b : Action (eventuallyFixingGL p) N}
open PointHyperplaneModel PerfectRingInftyTheory PerfectRingInfiniteTheory

section IntermediateFieldAlgebraicClosure
omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable {X G : PointHyperplaneModel a}
theorem topEqOrNe (X : PointHyperplaneModel a) : ComapBoundStepData (X.f 0) (X.h 0) (X.f 1) (X.h 1) :=
  ⟨X.antipodal, PerfectRingInfiniteTheory.eqOrNeElim X 1, PerfectRingInftyTheory.eqOrNeInr_2 X 1, PerfectRingInftyTheory.eqOrNeInr X 1⟩
theorem eqOrNeInl (h : Compatible G X) (i : ℕ) : X.IsBalancedAt 0 (G.f i) ∧ X.IsBalancedAt 0 (G.h i) := by
  rcases eq_or_ne i 0 with rfl | hi
  · exact ⟨h.1, h.2.1⟩
  exact ⟨h.impTopSmulEq (eventuallyGtAtTopMono 0) (by simp) (valueNeZero_3 i) (.inl (by simp; omega)),
    h.impTopLeftNeZeroOfSmul (eventuallyGtAtTopMono 0) (by simp) (eventuallyGtAtTopMono i) (.inl (by simp; omega))⟩
theorem topStep (h : Compatible G X) : X.IsBalancedAt 0 G.V ∧ X.IsBalancedAt 0 G.V' :=
  ⟨X.antipodal.stepInProof (eqOrNeInl h 0).1 (eqOrNeInl h 1).1,
    X.antipodal.stepInProof (eqOrNeInl h 0).2 (eqOrNeInl h 1).2⟩
theorem addBound_209 (G : PointHyperplaneModel a) (y : M.F) :
    polynomialMvPolynomial_2 (G.f 1) (G.h 1) y ≤ polynomialMvPolynomial_2 (G.f 0) (G.h 0) y + polynomialMvPolynomial_2 G.V G.V' y := by
  rw [polynomialMvPolynomial_2, polynomialMvPolynomial_2, polynomialMvPolynomial_2, PerfectRingInftyTheory.topTopBoxEq, PerfectRingInftyTheory.topTopBoxEq_2]
  linarith [matrixBound y (G.h 0) G.V, matrixBound y (G.f 0) G.V']
theorem posEq {d : ZModSubAppLeComapData a b} {X' : PointHyperplaneModel b} (h : d.NullCondition X X') :
    d.linearMapIff X.V = X'.V ∧ d.linearMapIff X.V' = X'.V' := by
  have hf i : d.toLaxHom.mapFiltration (X.f i) = X'.f i := (h.F (valueNeZero_3 i)).symm
  have hh i : d.toLaxHom.mapFiltration (X.h i) = X'.h i := (h.H (eventuallyGtAtTopMono i)).symm
  refine ⟨(antisymmMatrixBoundEq _ ?_).trans ?_, (antisymmMatrixBoundEq _ ?_).trans ?_⟩ <;>
    simp only [hf, hh, X.conePairing_F_F_eq_zero, X'.conePairing_F_F_eq_zero, X.conePairing_H_H_eq_zero, X'.conePairing_H_H_eq_zero, le_refl] <;> rfl

end IntermediateFieldAlgebraicClosure

theorem setoidInProof_12 (X : PointHyperplaneModel a) (t : OnePoint K) :
    L2Filtration.PairingsCancelOnSteps X.V X.V' ((univInvFun_2 X.pointFiltration).ringHomBound t) := by
  rw [matrixEq_4]
  exact onePointLab p (onePoint_7 p K) (onePoint_6 p X.pointFiltration) t X.zeroNeOneSub
    (memMapZModMem (P := fun v => L2Filtration.PairingsCancelOnSteps X.V X.V' (onePoint_6 p X.pointFiltration v)) fun s => by
      rw [leftInverseInvFunInjective]; exact (X.topConstSmul.setoidInProof_5 s).1)

variable {X G : PointHyperplaneModel a} {ε : ℝ} {Φ : ZModTailDistSigData X ε}
theorem subLeSubLeftMulLeMulOfNonnegRight {η η' : ℝ} {Z : M.F} (h : Φ.ElimInrCondition_2 η Z) (le : η ≤ η') : Φ.ElimInrCondition_2 η' Z := fun hZImpl =>
  (sub_le_sub_left (mul_le_mul_of_nonneg_right le (valueNonneg Z)) _).trans (h hZImpl)
theorem subLeSubLeftMulLeMulOfNonnegRight_2 {η η' : ℝ} (h : Φ.DerivationIntermediateFieldCondition η) (le : η ≤ η') : Φ.DerivationIntermediateFieldCondition η' :=
  fun N φ hφ n n' hn hk =>
    (sub_le_sub_left (mul_le_mul_of_nonneg_right le (valueNonneg n)) _).trans (h N φ hφ n n' hn hk)
theorem addBound_189 (Φ : ZModTailDistSigData X ε) : radius Φ.H₀ ≤ radius X.onePointInfty_3 + ε := by
  linarith [(abs_le.1 Φ.norm).2]
theorem distBoundValuationIdentityLe (Φ : ZModTailDistSigData X ε) : radius Φ.b ≤ radius Φ.H₀ := Φ.elimNeZero.leOfSqLeSqSqNonnegLe
theorem addBound_205 (Φ : ZModTailDistSigData X ε) : radius Φ.fromBlocksIdentity ≤ radius X.onePointInfty_3 + ε + (p + 1) / 2 * radius (X.f 0) := by
  have triImpl : radius Φ.fromBlocksIdentity ≤ radius Φ.b + radius ((((p : ℝ≥0) + 1) / 2) • X.h 0) := by
    simpa [radius, ZModTailDistSigData.fromBlocksIdentity] using distBound Φ.b ((((p : ℝ≥0) + 1) / 2) • X.h 0) 0 0
  rw [valuationIdentity_3, X.antipodal.addMonoidAlgebraEqSupport] at triImpl
  push_cast at triImpl
  linarith [distBoundValuationIdentityLe Φ, addBound_189 Φ]

section Pos
variable (hΦ : ∀ Z, Φ.ElimInrCondition_2 0 Z)
include hΦ
theorem valueNonpos_23 {n n' : M.F} (hn : L2Filtration.IsOpposite n n') (h : X.IsBalancedAt 0 n ∧ X.IsBalancedAt 0 n')
    (star : ∀ s, L2Filtration.PairingsCancelOnSteps n n' (X.F (pointVector s))) : polynomialMvPolynomial_2 n n' Φ.H₀ ≤ 0 := by
  have h₀ : ∑ s, (conePairing (X.F (pointVector s)) n + conePairing (X.F (pointVector s)) n') = 0 :=
    Finset.sum_eq_zero fun s _ => (hn.sEqStep _).1 (star s)
  rw [Finset.sum_add_distrib] at h₀
  rw [polynomialMvPolynomial_2]
  linarith [hΦ n h.1, hΦ n' h.2]
theorem valueNonpos_4 (hc : Compatible X G) : polynomialMvPolynomial_2 (G.f 2) (G.h 2) Φ.H₀ ≤ 0 :=
  valueNonpos_23 hΦ (PerfectRingInfiniteTheory.eqOrNeElim G 2) (eqOrNeInl hc.symm 2) fun s =>
    hc.impTopSmulEq (eventuallyGtAtTopMono 2) (by simp) (valueNeZero_5 s) (.inl (by cases s <;> simp [pointVector]))
theorem valueNonpos_12 (hc : Compatible X G) : polynomialMvPolynomial_2 G.V G.V' Φ.H₀ ≤ 0 :=
  valueNonpos_23 hΦ G.zeroNeOneSub (topStep hc.symm) fun s => (hc.setoidInProof_5 s).2.1

end Pos

theorem subgroupZMod_45 {Ψ : ZModTailDistSigData X.evalIdentity_3 ε} (hΨ : ∀ Z, Ψ.ElimInrCondition_2 0 Z) (hc : Compatible X G) :
    G.IsBalancedAt 0 (a.smul (subgroupZMod_5 p 0 1) Ψ.fromBlocksIdentity) := by
  have k := (Ψ.stepSmulStep hc.evalIdentity_3 (valueNonpos_4 hΨ hc.evalIdentity_3) 0).2
  simp only [PointHyperplaneModel.IsBalancedAt, zero_add, evalIdentityIdentity, evalIdentityIdentity_3] at k
  have k' := PerfectRingInfiniteTheory.actionInProof_3 a (subgroupZMod_5 p 0 1) k
  rw [PerfectRingInftyTheory.equivIdentity_3, PerfectRingInftyTheory.equivIdentity_2, Equiv.swap_apply_right] at k'
  exact k'.symm

end ArithmeticProofFramework.ResidueGeometry.PerfectRingPosTheory
