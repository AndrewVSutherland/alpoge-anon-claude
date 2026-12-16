module
public import P.GaloisPrimeEstimates.ResidueMeasureConditions.AttachDifNeg
public import P.GaloisPrimeEstimates.ResidueMeasureConditions.ValCastOfLtReal
public import P.GaloisPrimeEstimates.ResidueMeasureConditions.SubmoduleZModCondition
public import P.GaloisPrimeEstimates.ResidueVariableSplitting.DistGt

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : PairMemDomUpperData L) {sc : UltrafilterTendstoAtTopRepData}

theorem PairMemDomUpperData.coneLeMatrix (P : Nat.Primes) [Fact (P : ℕ).Prime] (hP : 7 ≤ (P : ℕ)) {n : ℕ}
    {a : ℕ → ℝ → ℝ≥0} (ha : MeasurableCondition n a) {E : MixedSampleSpace → ZMod ((P : ℕ) ^ n)} (hE : IsUniformLocal E) (B : FamElimInrDepNilData) :
    -ZeroFreeHalfPlane.Cone.eNNRealLeMetric P n a ≤ conePairing (w.derivationInProof.coneImpl P n a E) (B.existsCharZeroIsAlgClosed (w.A.res P)) :=
  w.derivationInProof.coneLeMatrix P hP ha hE B

theorem PairMemDomUpperData.AtTopMeasureCondition.distGt_3 {β : L ≃ₐ[ℚ] L} {q : ℕ} [NeZero q] {a : ℕ → ℝ → ℝ≥0}
    (J : w.AtTopMeasureCondition sc β q a) {X : MixedSampleSpace → expIdentity w.D q} (hX : IsUniformLocal X) (B : FamElimInrDepNilData) :
    sc.ω.EvalGtNcardCondition sc.e fun P => dist (w.polynomialIdentity P (J.Y X)) (w.polynomialIdentity P (B.existsCharZeroIsAlgClosed w.W)) ≤
      sc.e + √((radius (J.Y X) + sc.e) ^ 2 + radius (B.existsCharZeroIsAlgClosed w.W) ^ 2 + 2 * rangeIoi_2 sc.n a) := by
  have hN : sc.ω.EvalGtNcardCondition sc.e _ := J.names X hX
  refine TotalDegreeRegularCondition.EvalGtNcardCondition.mono _ hN le_rfl ?_
  intro P hP hQ
  haveI : Fact (P : ℕ).Prime := ⟨P.2⟩
  haveI : NeZero ((P : ℕ) ^ sc.n) := ⟨pow_ne_zero _ P.2.ne_zero⟩
  have hSp : P ∈ w.submoduleAddSubmonoid := J.subalgebraInProof_10 (Finset.mem_coe.2 hP)
  obtain ⟨E, hE0⟩ := w.zModLePow hSp (n := sc.n) (β := β) hX
  have hE : w.DigitsCondition P sc.n sc.τ E (fun o => lieLeNorm (w.linearIndependentMemSubmodule β) (X o)) := by
    refine DigitsCondition.mono hE0 ?_
    have hq : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
    have hPY : (P : ℝ) ≤ sc.Y := (sc.existsComputableEffectiveCase P hP).2
    have hP0 : (0 : ℝ) ≤ P := by positivity
    have hSumMemRange : ((P : ℝ) ^ sc.n) ≤ sc.Y ^ sc.n := pow_le_pow_left₀ hP0 hPY _
    have prodMulDistribHprod := J.hat
    have hd : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast w.oneLeCard
    have hY0Impl : 0 ≤ sc.Y ^ sc.n := le_trans (by positivity) hSumMemRange
    rw [div_le_iff₀ hq]
    push_cast
    nlinarith
  obtain ⟨c, hc⟩ : ∃ c : (w.A.res P).M.F, c = w.derivationInProof.coneImpl P sc.n a E := ⟨_, rfl⟩
  have h1 : dist (w.polynomialIdentity P (J.Y X)) c ≤ sc.e := by subst hc; exact hQ E hE
  have hred : w.polynomialIdentity P (B.existsCharZeroIsAlgClosed w.W) = B.existsCharZeroIsAlgClosed (w.A.res P) := by
    unfold FamElimInrDepNilData.existsCharZeroIsAlgClosed
    rw [w.polynomialIdentityIdentity_6 hSp, w.polynomialIdentityEqRes_3 hSp]
  have hnB : radius (B.existsCharZeroIsAlgClosed (w.A.res P)) = radius (B.existsCharZeroIsAlgClosed w.W) := by
    rw [← hred]; exact (w.polynomialIdentityIdentity_4 hSp _).2
  rw [hred]
  have h7 : 7 ≤ (P : ℕ) := sc.ω.naturalInProof P hP
  have hENNRealGt : ZeroFreeHalfPlane.Cone.eNNRealLeMetric P sc.n a = rangeIoi_2 sc.n a :=
    coneEqRangeIoi w.fueterPolyaConjectureStatement P J.of_applyInProof.1 J.supp (sc.existsComputableEffectiveCase P hP).1
  have hpos : -rangeIoi_2 sc.n a ≤ conePairing c (B.existsCharZeroIsAlgClosed (w.A.res P)) := by
    subst hc
    have h := w.coneLeMatrix P h7 J.of_applyInProof (DigitsCondition.valuationIdentity_2 hE) B
    rw [hENNRealGt] at h
    exact h
  have hnc : radius c ≤ radius (J.Y X) + sc.e := by
    have htriImpl := dist_triangle c (w.polynomialIdentity P (J.Y X)) 0
    have h1Impl : dist c (w.polynomialIdentity P (J.Y X)) ≤ sc.e := by rw [dist_comm]; exact h1
    have hc0 : radius c = dist c 0 := rfl
    have hr0 : radius (w.polynomialIdentity P (J.Y X)) = dist (w.polynomialIdentity P (J.Y X)) 0 := rfl
    have hr : radius (w.polynomialIdentity P (J.Y X)) = radius (J.Y X) := (w.polynomialIdentityIdentity_4 hSp _).2
    linarith
  have hdc : dist c (B.existsCharZeroIsAlgClosed (w.A.res P)) ≤
      √((radius (J.Y X) + sc.e) ^ 2 + radius (B.existsCharZeroIsAlgClosed w.W) ^ 2 + 2 * rangeIoi_2 sc.n a) := by
    apply Real.le_sqrt_of_sq_le
    rw [integrableOnEqIoi, hnB]
    have h0 := valueNonneg c
    nlinarith
  calc dist (w.polynomialIdentity P (J.Y X)) (B.existsCharZeroIsAlgClosed (w.A.res P))
      ≤ dist (w.polynomialIdentity P (J.Y X)) c + dist c (B.existsCharZeroIsAlgClosed (w.A.res P)) := dist_triangle _ _ _
    _ ≤ sc.e + √((radius (J.Y X) + sc.e) ^ 2 + radius (B.existsCharZeroIsAlgClosed w.W) ^ 2 + 2 * rangeIoi_2 sc.n a) :=
        add_le_add h1 hdc

end ZeroFreeHalfPlane.Field.QuantitativeImpl
