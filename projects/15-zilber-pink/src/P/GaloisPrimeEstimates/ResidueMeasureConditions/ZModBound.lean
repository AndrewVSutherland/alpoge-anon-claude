module
public import P.GaloisPrimeEstimates.ResidueMeasureConditions.SubmoduleZModCondition
public import P.GaloisPrimeEstimates.ResidueMeasureConditions.AttachDifNeg
public import P.GaloisPrimeEstimates.ResidueMeasureConditions.QBound
public import P.GaloisPrimeEstimates.ProfileRealization.LamMatrix
public import P.GaloisPrimeEstimates.ResidueVariableSplitting.ZModBound
public import P.GaloisReductionEstimates.EquivariantFamilies.YIdentity

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open MeasureTheory
open scoped NNReal ENNReal BigOperators NumberField
noncomputable section
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.RadialMetricAction ArithmeticProofFramework.ResidueGeometry.ExportDependsOnTheory ArithmeticProofFramework.ResidueGeometry.AbsSubLeExpectEqSumDivCardTheory ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem expIdentityLePow_4 (w : PairMemDomUpperData L) {β : L ≃ₐ[ℚ] L} {P : Nat.Primes} (hP : P ∈ w.submoduleAddSubmonoid) {n : ℕ}
    [NeZero ((P : ℕ) ^ n)] {q : ℕ} [NeZero q] {X : MixedSampleSpace → expIdentity w.D q} (hX : IsUniformLocal X) (hm : (P : ℕ) ^ n ≤ q) :
    ∃ (Θ : Type) (_ : Fintype Θ) (_ : DecidableEq Θ) (_ : Nonempty Θ) (E : MixedSampleSpace → ZMod ((P : ℕ) ^ n))
      (Q : MixedSampleSpace → Θ) (dec : ZMod ((P : ℕ) ^ n) × Θ → expIdentity w.D q),
      Function.Injective dec ∧ IsUniformLocal (pairVariables E Q) ∧
        w.DigitsCondition P n ((((P : ℕ) ^ n : ℕ) : ℝ) / q) E (w.submoduleInProof_5 β X) ∧
        eventProbability (fun o => X o ≠ dec (E o, Q o)) ≤ (((P : ℕ) ^ n : ℕ) : ℝ) / q := by
  let toFunFinsupp : ∀ Γ : Type, Γ ≃ (Unit → Γ) := fun Γ =>
    { toFun := fun x _ => x, invFun := fun g => g (), left_inv := fun _ => rfl,
      right_inv := fun g => funext fun u => by cases u; rfl }
  have hXLeExp : IsUniformLocal (fun o (_ : Unit) => X o) := submoduleIndep hX (toFunFinsupp _)
  obtain ⟨Θ, hF, hD, hN, E, Q, dec, hinj, hred, hU, -, hpr⟩ :=
    expIdentityLePow w (β := β) (σ := Unit) (q := fun _ => q) (X := fun _ => X) hXLeExp (locGtC ())
      (indepGt hXLeExp.1) hP (n := n) (fun _ => hm)
  have hUp : IsUniformLocal (pairVariables (E ()) (Q ())) := by
    exact submoduleIndep hU (Equiv.piUnique fun α : Unit => ZMod ((P : ℕ) ^ n) × Θ α)
  refine ⟨Θ (), hF (), hD (), hN (), E (), Q (), dec (), hinj (), hUp, ⟨submoduleSubmoduleHA hUp, le_trans (measureRealMonoSubmoduleLe ?_) (hpr ())⟩,
    hpr ()⟩
  intro o hNeInProof heq
  apply hNeInProof
  show E () o = w.fractionRingAlgebraMap P n (lieLeNorm (w.linearIndependentMemSubmodule β) (X o))
  rw [heq, hred]

theorem decIdentity {K : Type} [Field K] (W : GaussianGeometry K) {Γ Γ' Θ : Type} [Fintype Γ] [DecidableEq Γ]
    [Fintype Θ] [DecidableEq Θ] [Fintype Γ'] [DecidableEq Γ'] (dec : Γ × Θ → Γ') (hdec : Function.Injective dec)
    (E : MixedSampleSpace → Γ) (Q : MixedSampleSpace → Θ) :
    entropyFiltration W (fun o => dec (E o, Q o)) = entropyFiltration W (pairVariables E Q) := by
  refine leAntisymmSetoidBoundEq (fun o o' h => ?_) (fun o o' h => ?_)
  · have h' : (E o, Q o) = (E o', Q o') := h
    show dec (E o, Q o) = dec (E o', Q o')
    rw [h']
  · exact hdec h

theorem PairMemDomUpperData.matrixEqCone_3 (w : PairMemDomUpperData L) (P : Nat.Primes) [Fact (P : ℕ).Prime] (hP : 7 ≤ (P : ℕ)) {n : ℕ}
    {a : ℕ → ℝ → ℝ≥0} (ha : MeasurableCondition n a) {E : MixedSampleSpace → ZMod ((P : ℕ) ^ n)} (hE : IsUniformLocal E) {Δ : Type} {Z : MixedSampleSpace → Δ}
    (hEZ : Indep E Z) : conePairing (entropyFiltration (w.A.res P) (pairVariables E Z)) (w.derivationInProof.coneImpl P n a E) = ZeroFreeHalfPlane.Cone.eNNRealLeMetric P n a :=
  w.derivationInProof.matrixEqCone_3 P hP ha hE hEZ

theorem PairMemDomUpperData.AtTopMeasureCondition.zModBound_3 (w : PairMemDomUpperData L) {sc : UltrafilterTendstoAtTopRepData} {β : L ≃ₐ[ℚ] L} {q : ℕ} [NeZero q]
    {a : ℕ → ℝ → ℝ≥0} (J : w.AtTopMeasureCondition sc β q a) {X : MixedSampleSpace → expIdentity w.D q} (hX : IsUniformLocal X) {P : Nat.Primes}
    (hP : P ∈ sc.ω.S)
    (hQ : ∀ E : MixedSampleSpace → ZMod ((P : ℕ) ^ sc.n), w.DigitsCondition P sc.n sc.τ E (w.submoduleInProof_5 β X) →
      dist (w.polynomialIdentity P (J.Y X)) (w.derivationInProof.coneImpl P sc.n a E) ≤ sc.e) :
    ∃ E : MixedSampleSpace → ZMod ((P : ℕ) ^ sc.n), dist (w.polynomialIdentity P (J.Y X)) (w.derivationInProof.coneImpl P sc.n a E) ≤ sc.e ∧
      |conePairing (entropyFiltration (w.A.res P) X) (w.derivationInProof.coneImpl P sc.n a E) - rangeIoi_2 sc.n a| ≤
        (radius (J.Y X) + sc.e) * (4 * sc.e / sc.T) := by
  haveI : Fact (P : ℕ).Prime := ⟨P.2⟩
  have hSp : P ∈ w.submoduleAddSubmonoid := J.subalgebraInProof_10 hP
  have hT := sc.tEqLeSelfPowLe
  have he := sc.valuePos
  have he1 := sc.addLeLog
  have hT0Impl : 0 < sc.T := by linarith
  have hτ := sc.valuePos_2
  have hq : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hPY : (P : ℝ) ≤ sc.Y := (sc.existsComputableEffectiveCase P hP).2
  have hPropDecidable : sc.lo ≤ P := (sc.existsComputableEffectiveCase P hP).1
  have hP0 : (0 : ℝ) ≤ P := by positivity
  have hSumMemRange : ((P : ℕ) : ℝ) ^ sc.n ≤ sc.Y ^ sc.n := pow_le_pow_left₀ hP0 hPY _
  have hY0Impl : (0 : ℝ) ≤ sc.Y ^ sc.n := pow_nonneg (le_trans hP0 hPY) _
  have hd : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast w.oneLeCard
  have prodMulDistribHprod := J.hat
  have hSqrtBound_2 : sc.Y ^ sc.n ≤ sc.τ * q := by
    have h10Impl : sc.Y ^ sc.n ≤ 10 * (Fintype.card w.D : ℝ) * sc.Y ^ sc.n := by
      have : (1 : ℝ) ≤ 10 * (Fintype.card w.D : ℝ) := by linarith
      nlinarith
    linarith
  have hAddEqLeTrans := sc.hPowBound_2
  have hEBound : sc.e * sc.T ≤ 1 := by rwa [le_div_iff₀ hT0Impl] at he1
  have hτ1 : sc.τ ≤ 1 := by
    have h1 : sc.e / sc.T ≤ 1 := by rw [div_le_one hT0Impl]; nlinarith
    have h2 : (sc.e / sc.T) ^ 4 ≤ 1 := pow_le_one₀ (by positivity) h1
    linarith
  have hmqImpl : (P : ℕ) ^ sc.n ≤ q := by
    have : ((P : ℕ) : ℝ) ^ sc.n ≤ q := by nlinarith
    exact_mod_cast this
  obtain ⟨Θ, _, _, _, E, polynomialNode, dec, hinj, hGt_9, idealSpan_49, hFinrankBoundIdentity⟩ := expIdentityLePow_4 w (β := β) hSp hX hmqImpl
  have inlInProof_57 : (((P : ℕ) ^ sc.n : ℕ) : ℝ) / q ≤ sc.τ := by
    rw [div_le_iff₀ hq]; push_cast; nlinarith
  refine ⟨E, hQ E (⟨idealSpan_49.1, le_trans idealSpan_49.2 inlInProof_57⟩), ?_⟩
  have naturalInProof_35 : 7 ≤ (P : ℕ) := sc.ω.naturalInProof P hP
  have hIndepEqIndepIff_3 : Indep E polynomialNode := (indepIff.mp hGt_9).2.2
  have hResEqMatrixIdentity := w.matrixEqCone_3 P naturalInProof_35 J.of_applyInProof (submoduleSubmoduleHA hGt_9) hIndepEqIndepIff_3
  rw [coneEqRangeIoi w.fueterPolyaConjectureStatement P J.of_applyInProof.1 J.supp hPropDecidable, ← decIdentity (w.A.res P) dec hinj E polynomialNode] at hResEqMatrixIdentity
  have hLocEqDec : Loc (fun o => dec (E o, polynomialNode o)) := hGt_9.1.comp dec
  have hcard : Real.log (Fintype.card (expIdentity w.D q)) ≤ sc.T := by
    rw [w.cardIdentity_3]; push_cast; rw [Real.log_pow]; exact J.hCardBound
  have hDivLeIffIdentity : sc.e / sc.T ≤ 1 / 100 := by rw [div_le_iff₀ hT0Impl]; nlinarith
  have hr4 : (sc.e / sc.T) ^ 4 ≤ (1 / 100) ^ 4 := pow_le_pow_left₀ (by positivity) hDivLeIffIdentity 4
  have hPowEqBy_71 : (((P : ℕ) ^ sc.n : ℕ) : ℝ) / q ≤ 1 / 2 := by
    have : ((1 : ℝ) / 100) ^ 4 ≤ 1 / 2 := by norm_num
    linarith
  have hAnalyticOnNhdEqHdiff := distLeMul_3 (w.A.res P) hX.1 hLocEqDec hFinrankBoundIdentity hPowEqBy_71 hcard
  have hfsImpl := mulBoundInProof_23 hT he he1 (by positivity) (le_trans inlInProof_57 hAddEqLeTrans)
  obtain ⟨c, hc⟩ : ∃ c : (w.A.res P).M.F, c = w.derivationInProof.coneImpl P sc.n a E := ⟨_, rfl⟩
  rw [← hc]
  rw [← hc] at hResEqMatrixIdentity
  have hnc : radius (c) ≤ radius (J.Y X) + sc.e := by
    have htriImpl := dist_triangle (c) (w.polynomialIdentity P (J.Y X)) 0
    have h1Impl : dist (c) (w.polynomialIdentity P (J.Y X)) ≤ sc.e := by
      have h0 := hQ E ⟨idealSpan_49.1, le_trans idealSpan_49.2 inlInProof_57⟩
      rw [← hc] at h0
      exact (dist_comm _ _).le.trans h0
    have hr : radius (w.polynomialIdentity P (J.Y X)) = radius (J.Y X) := (w.polynomialIdentityIdentity_4 hSp (J.Y X)).2
    have hr' : dist (w.polynomialIdentity P (J.Y X)) 0 = radius (J.Y X) := hr
    calc radius (c) = dist (c) 0 := rfl
      _ ≤ dist (c) (w.polynomialIdentity P (J.Y X)) + dist (w.polynomialIdentity P (J.Y X)) 0 := htriImpl
      _ ≤ sc.e + radius (J.Y X) := add_le_add h1Impl hr'.le
      _ = radius (J.Y X) + sc.e := add_comm _ _
  have habs := ArithmeticProofFramework.RadialMetricAction.matrixLeDist_2 (c) (entropyFiltration (w.A.res P) X)
    (entropyFiltration (w.A.res P) fun o => dec (E o, polynomialNode o))
  rw [matrixIdentity (c), matrixIdentity (c), hResEqMatrixIdentity] at habs
  have hdist : dist (entropyFiltration (w.A.res P) X) (entropyFiltration (w.A.res P) fun o => dec (E o, polynomialNode o)) ≤ 4 * sc.e / sc.T := by
    have : 2 * binEntropyBound ((((P : ℕ) ^ sc.n : ℕ) : ℝ) / q) sc.T ≤ 2 * (2 * sc.e / sc.T) := by linarith
    calc _ ≤ _ := hAnalyticOnNhdEqHdiff
      _ ≤ 2 * (2 * sc.e / sc.T) := this
      _ = 4 * sc.e / sc.T := by ring
  have hMatrixNonneg : 0 ≤ radius (J.Y X) + sc.e := by have := valueNonneg (J.Y X); linarith
  calc _ ≤ radius (c) * dist (entropyFiltration (w.A.res P) X)
        (entropyFiltration (w.A.res P) fun o => dec (E o, polynomialNode o)) := habs
    _ ≤ (radius (J.Y X) + sc.e) * (4 * sc.e / sc.T) :=
      mul_le_mul hnc hdist dist_nonneg hMatrixNonneg

end ZeroFreeHalfPlane.Field.QuantitativeImpl
