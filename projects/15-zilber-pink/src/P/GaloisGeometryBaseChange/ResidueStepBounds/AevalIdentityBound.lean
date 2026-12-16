module
public import P.GaloisGeometryBaseChange.ResidueStepBounds.AevalIdentity
public import P.GaloisGeometryBaseChange.ResidueStepBounds.MulLeMatrix
public import P.GaloisGeometryBaseChange.BaseChangeData.HSPrimesENNRealNe
public import P.GaloisGeometryBaseChange.MatrixMoveHeightBounds.LogCardLeAdd
public import P.IntegralSubmoduleSystems.IntegralModelReduction.ComapMatrixEq
public import P.Framework.ArakelovDegreeBounds.FiltrationHeights.BoundedDegree
public import P.Framework.SubmoduleSystems.FiniteMassSystems.ShiftIsCompl

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal ENNReal
namespace ZeroFreeHalfPlane.Field.RedResTheory
open ArithmeticProofFramework RadialMetricAction IsCompleteCAT0 ResidueGeometry

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : SubmoduleMaskElimMaskData L)

namespace SumUnionToRealMonoTheory

theorem grpOverBound_14 (ν : h.CharZeroInjectiveCondition) (p : valuationSubringInProof L) {S S' : h.W.M.Sub Unit} (hS : h.W.IsStepGenerated S) (hS' : h.W.IsStepGenerated S') :
    (h.surjectiveIffValuation p).T.limUnderAtTop_2 ((h.surjectiveIffValuation p).realize S) (ν.n p).pt.1 + (h.surjectiveIffValuation p).T.limUnderAtTop_2 ((h.surjectiveIffValuation p).realize S') (ν.n p).pt.1 -
        ((h.detEqFromCols p).relGrpOver_2 S S').toReal ≤
      (h.surjectiveIffValuation p).T.limUnderAtTop_2 ((h.surjectiveIffValuation p).realize (S ⊔ S')) (ν.n p).pt.1 +
        (h.surjectiveIffValuation p).T.limUnderAtTop_2 ((h.surjectiveIffValuation p).realize (S ⊓ S')) (ν.n p).pt.1 := by
  have hfin := IsoMapSumProdDistribTheory.hSPrimesENNRealNe h S S' hS hS' p
  have rangeInProof_117 : (h.surjectiveIffValuation p).realize (S ⊓ S') = (h.surjectiveIffValuation p).realize S ⊓ (h.surjectiveIffValuation p).realize S' := (h.detEqFromCols p).comapMatrixEq S S'
  rw [rangeInProof_117]
  exact ClosedSubmoduleSystem.relLeS ((h.detEqFromCols p).hGrpOverIdentity S).1 ((h.detEqFromCols p).hGrpOverIdentity S').1 ((h.detEqFromCols p).hGrpOverIdentity (S ⊔ S')).1
    (sup_le ((h.detEqFromCols p).grpOver.mono le_sup_left) ((h.detEqFromCols p).grpOver.mono le_sup_right)) hfin (ν.n p).pt.2

theorem resLeToReal (p : valuationSubringInProof L) {S S' : h.W.M.Sub Unit} (hS : h.W.IsStepGenerated S) (hS' : h.W.IsStepGenerated S') :
    val ((h.res p).red (S ⊔ S')) - val ((h.res p).red S ⊔ (h.res p).red S') ≤
      ((h.detEqFromCols p).relGrpOver_2 S S').toReal := by
  have hA1 : (h.res p).red S ⊔ (h.res p).red S' ≤ (h.res p).red (S ⊔ S') :=
    sup_le ((h.res p).red.mono le_sup_left) ((h.res p).red.mono le_sup_right)
  have hc := (h.res p).matrixSub_3 (toidealMvPowerSeries (Matrix.fromCols (1 : Matrix Unit Unit ℤ) 1)) (S.directSum S')
  rw [IsoMapSumProdDistribTheory.toFInProof, IsoMapSumProdDistribTheory.directSumSubmodulesIdentity_9, (h.res p).polynomialIdentityIdentity_3,
    IsoMapSumProdDistribTheory.matrixFromCols_4, IsoMapSumProdDistribTheory.directSumSubmodulesIdentity_9, ← IsoMapSumProdDistribTheory.matrixIdentity_194] at hc
  have ht := ENNReal.toReal_mono (IsoMapSumProdDistribTheory.hSPrimesENNRealNe h S S' hS hS' p) hc
  rw [FiniteMassSubmoduleSystem.relIdentity_4] at ht
  unfold RealValuedLattice.rel at ht
  rw [inf_eq_right.2 hA1] at ht
  exact ht

theorem matrixBound_104 (p : valuationSubringInProof L) (u : (h.A.res p.1.P).M.F) (lo : ℝ) (hlo : u.step lo = ⊤)
    (hhi : ∀ a, lo + 1 < a → u.step a = ⊥) {S S' : h.W.M.Sub Unit} (hS : h.W.IsStepGenerated S) (hS' : h.W.IsStepGenerated S') :
    conePairing (L2Filtration.ofLatticeElement ((h.res p).red S)) u + conePairing (L2Filtration.ofLatticeElement ((h.res p).red S')) u - ((h.detEqFromCols p).relGrpOver_2 S S').toReal ≤
      conePairing (L2Filtration.ofLatticeElement ((h.res p).red (S ⊔ S'))) u + conePairing (L2Filtration.ofLatticeElement ((h.res p).red (S ⊓ S'))) u := by
  have hA1 : (h.res p).red S ⊔ (h.res p).red S' ≤ (h.res p).red (S ⊔ S') :=
    sup_le ((h.res p).red.mono le_sup_left) ((h.res p).red.mono le_sup_right)
  have hA2 : (h.res p).red (S ⊓ S') ≤ (h.res p).red S ⊓ (h.res p).red S' :=
    le_inf ((h.res p).red.mono inf_le_left) ((h.res p).red.mono inf_le_right)
  obtain ⟨oneMemPow, -⟩ := mulLeMatrix_11 u (lo := lo) (hi := lo + 1) (by linarith) hlo hhi hA1
  obtain ⟨-, powBoundInProof⟩ := mulLeMatrix_11 u (lo := lo) (hi := lo + 1) (by linarith) hlo hhi hA2
  have smImpl := L2Filtration.matrixBound_20 u ((h.res p).red S) ((h.res p).red S')
  have m1 := RealValuedLattice.val_sup_add_val_inf ((h.res p).red S) ((h.res p).red S')
  have prodEqMul : val ((h.res p).red (S ⊔ S')) + val ((h.res p).red (S ⊓ S')) =
      val ((h.res p).red S) + val ((h.res p).red S') := by
    simp only [FiniteMassSubmoduleSystem.subCardEq, (h.res p).finrankBoundPolynomialIdentity]
    exact FiniteMassSubmoduleSystem.rank_sup_add_rank_inf S S'
  have hγ := resLeToReal h p hS hS'
  have hd : val ((h.res p).red S ⊓ (h.res p).red S') - val ((h.res p).red (S ⊓ S')) =
      val ((h.res p).red (S ⊔ S')) - val ((h.res p).red S ⊔ (h.res p).red S') := by linarith
  rw [hd] at powBoundInProof
  have e : (lo + 1) * (val ((h.res p).red (S ⊔ S')) - val ((h.res p).red S ⊔ (h.res p).red S')) =
      lo * (val ((h.res p).red (S ⊔ S')) - val ((h.res p).red S ⊔ (h.res p).red S')) +
        (val ((h.res p).red (S ⊔ S')) - val ((h.res p).red S ⊔ (h.res p).red S')) := by ring
  linarith

end SumUnionToRealMonoTheory

theorem aevalIdentityBound_5 (ν : h.CharZeroInjectiveCondition) (s : Finset (valuationSubringInProof L)) (u : ∀ p : valuationSubringInProof L, (h.A.res p.1.P).M.F)
    (hs : ∀ p ∈ s, ∀ q ∈ ν.supp, p.1.P ≠ q.1.P) (lo : valuationSubringInProof L → ℝ)
    (hlo : ∀ p, (u p).step (lo p) = ⊤) (hhi : ∀ p a, lo p + 1 < a → (u p).step a = ⊥)
    (spanUniv_33 : ∀ p, (u p).firstMoment = 0) {S S' : h.W.M.Sub Unit} (hS : h.W.IsStepGenerated S) (hS' : h.W.IsStepGenerated S') :
    aevalIdentity_3 h ν s u S + aevalIdentity_3 h ν s u S' - 4 ≤ aevalIdentity_3 h ν s u (S ⊔ S') + aevalIdentity_3 h ν s u (S ⊓ S') := by
  classical
  have hw : ∀ p : valuationSubringInProof L, 0 ≤ h.logCard p := fun p => by
    show 0 ≤ Real.log (p.1.P : ℕ) / Fintype.card h.D
    exact div_nonneg (Real.log_nonneg (by exact_mod_cast p.1.P.2.one_lt.le)) (Nat.cast_nonneg _)
  have hdisj : Disjoint ν.supp s := by
    rw [Finset.disjoint_left]
    intro p hp hps
    exact hs p hps p hp rfl
  have hdegImpl := SubmoduleMaskElimMaskData.logCardLeAdd h S S' hS hS' (ν.supp ∪ s)
  rw [Finset.sum_union hdisj] at hdegImpl
  simp only [Fintype.card_unit, Nat.cast_one, mul_one] at hdegImpl
  have h1 : ∑ p ∈ ν.supp, (h.logCard p * (h.surjectiveIffValuation p).T.limUnderAtTop_2 ((h.surjectiveIffValuation p).realize S) (ν.n p).pt.1 +
        h.logCard p * (h.surjectiveIffValuation p).T.limUnderAtTop_2 ((h.surjectiveIffValuation p).realize S') (ν.n p).pt.1) ≤
      ∑ p ∈ ν.supp, (h.logCard p * (h.surjectiveIffValuation p).T.limUnderAtTop_2 ((h.surjectiveIffValuation p).realize (S ⊔ S')) (ν.n p).pt.1 +
        h.logCard p * (h.surjectiveIffValuation p).T.limUnderAtTop_2 ((h.surjectiveIffValuation p).realize (S ⊓ S')) (ν.n p).pt.1 +
        h.logCard p * ((h.detEqFromCols p).relGrpOver_2 S S').toReal) := by
    refine Finset.sum_le_sum fun p _ => ?_
    have k := mul_le_mul_of_nonneg_left (SumUnionToRealMonoTheory.grpOverBound_14 h ν p hS hS') (hw p)
    simp only [mul_add, mul_sub] at k
    linarith
  have h2 : ∑ p ∈ s, (h.logCard p * conePairing (L2Filtration.ofLatticeElement ((h.res p).red S)) (u p) +
        h.logCard p * conePairing (L2Filtration.ofLatticeElement ((h.res p).red S')) (u p)) ≤
      ∑ p ∈ s, (h.logCard p * conePairing (L2Filtration.ofLatticeElement ((h.res p).red (S ⊔ S'))) (u p) +
        h.logCard p * conePairing (L2Filtration.ofLatticeElement ((h.res p).red (S ⊓ S'))) (u p) +
        h.logCard p * ((h.detEqFromCols p).relGrpOver_2 S S').toReal) := by
    refine Finset.sum_le_sum fun p _ => ?_
    have k := mul_le_mul_of_nonneg_left (SumUnionToRealMonoTheory.matrixBound_104 h p (u p) (lo p) (hlo p) (hhi p) hS hS') (hw p)
    simp only [mul_add, mul_sub] at k
    linarith
  simp only [Finset.sum_add_distrib] at h1 h2
  unfold aevalIdentity_3
  linarith

end ZeroFreeHalfPlane.Field.RedResTheory
