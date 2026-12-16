import P.GaussianGeometryMethod.DependencyLiftSteps.BirationalData
import P.GaussianGeometryMethod.DependencyLiftSteps.MulBound

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.BoundedDegreeImpl
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction
open Arithmetic.E.RuleSystemTransfer (DepCondition_2)
open Arithmetic.G (FamElimInrDepNilData matrixInProof_2)

private theorem polynomialBound_10 {A : SubmoduleMaskElimMaskData} {c : ℝ} (hL : ModelCondition A c) {q : Nat.Primes} {p : A.X q}
    (hp : (A.natDegreeNeEval_2 q).integralIdentity p = 0) {T T' : A.M.Sub Unit} (hdegImpl : A.asIdealEqP T' = A.asIdealEqP T) :
    A.polynomialInProof_2 q p T - Real.log (q : ℕ) * (√(RealValuedLattice.rankDistance T T') * dist p L2Point.o) ≤ A.polynomialInProof_2 q p T' := by
  have h := (hL.twist.evalBoundInProof q p p hp hp).2.2 T T'
  have differentiableOnEqExp : 0 ≤ Real.log (q : ℕ) := Real.log_nonneg (Nat.one_le_cast.mpr q.2.one_lt.le)
  have hb := mul_le_mul_of_nonneg_left (abs_le.1 h).2 differentiableOnEqExp
  rw [mul_sub] at hb
  simp only [SubmoduleMaskElimMaskData.polynomialInProof_2, hdegImpl]
  linarith

private theorem logLeMul_7 {A : SubmoduleMaskElimMaskData} {n : ℕ} {K : RealDepData A n} (hN : K.LamLowDepData) {q : Nat.Primes}
    {δ r : ℝ} (hδ : δ ≤ 1 / (K.Q : ℝ) ^ 30) (hr0 : 0 ≤ r)
    (hr : Real.log (q : ℕ) * r ≤ (K.Q : ℝ) ^ 8 * K.lam * K.J) :
    Real.log (q : ℕ) * (√δ * r) ≤ K.erImpl 7 * K.J := by
  have hs : √δ ≤ 1 / (K.Q : ℝ) ^ 15 := by
    refine Real.sqrt_le_iff.2 ⟨by have := hN.powStrictBound_2 15; positivity, ?_⟩
    rw [div_pow, one_pow, ← pow_mul]
    exact hδ
  have differentiableOnEqExp : 0 ≤ Real.log (q : ℕ) := Real.log_nonneg (Nat.one_le_cast.mpr q.2.one_lt.le)
  have h8Impl : (K.Q : ℝ) ^ 15 = (K.Q : ℝ) ^ 8 * (K.Q : ℝ) ^ 7 := by rw [← pow_add]
  have hPowEqOnePow := (hN.powStrictBound_2 8).ne'
  have hMulLeMulOfNonnegLeftIdentity := (hN.powStrictBound_2 7).ne'
  calc Real.log (q : ℕ) * (√δ * r) = √δ * (Real.log (q : ℕ) * r) := by ring
    _ ≤ 1 / (K.Q : ℝ) ^ 15 * ((K.Q : ℝ) ^ 8 * K.lam * K.J) :=
        mul_le_mul hs hr (mul_nonneg differentiableOnEqExp hr0) (by have := hN.powStrictBound_2 15; positivity)
    _ = K.erImpl 7 * K.J := by
        rw [RealDepData.erImpl, RealDepData.lam, h8Impl]
        field_simp

private theorem powBoundInProof_258 (mapDomainEqDegree : DepSubCondition) {A : SubmoduleMaskElimMaskData} {n : ℕ} {ι : Type} [Fintype ι]
    [DecidableEq ι] {K : RealDepData A n} {dep : ι → ℕ} {τ : ι → ℝ≥0} (a : DepPrimesMatrixDepData K dep τ) (hN : K.LamLowDepData)
    (hS : DepTauCardDepData K dep τ) {T T' : A.M.Sub Unit} {U : matrixDep_5 K dep}
    (h : a.submoduleInProof_47 T U (1 / (K.Q : ℝ) ^ 32) 3) (h' : a.submoduleInProof_47 T' U (1 / (K.Q : ℝ) ^ 32) 3) :
    RealValuedLattice.rankDistance T T' ≤ 1 / (K.Q : ℝ) ^ 30 := by
  have hc : 3 + 3 ≤ K.Q ^ 9 := by
    have := hN.powBoundInProof_13 (i := 0) (j := 9) (by norm_num)
    rw [pow_zero, mul_one] at this
    omega
  have hd := (mapDomainEqDegree a hN hS).2 T T' U _ _ 3 3 h h' hc
  have relIndexInProof_2 : 1 / (K.Q : ℝ) ^ 60 ≤ 1 / (K.Q : ℝ) ^ 32 :=
    div_le_div_of_nonneg_left zero_le_one (hN.powStrictBound_2 32) (hN.relLe (by norm_num))
  have h31 : 100 * (1 / (K.Q : ℝ) ^ 32) ≤ 1 / (K.Q : ℝ) ^ 31 :=
    hN.powBoundInProof_20 zero_le_one (by norm_num)
  have hPowBound_74 : 1 / (K.Q : ℝ) ^ 31 ≤ 1 / (K.Q : ℝ) ^ 30 :=
    div_le_div_of_nonneg_left zero_le_one (hN.powStrictBound_2 30) (hN.relLe (by norm_num))
  have hpos : 0 ≤ 1 / (K.Q : ℝ) ^ 32 := (one_div_pos.2 (hN.powStrictBound_2 32)).le
  linarith

private theorem addLeMul_7 {A : SubmoduleMaskElimMaskData} {n : ℕ} {K : RealDepData A n} (hN : K.LamLowDepData) :
    K.erImpl 4 * K.J + K.erImpl 7 * K.J + K.erImpl 10 * K.J ≤ K.erImpl 2 * K.J := by
  have h1 := hN.powLePowOfLeOneInvPosLe (i := 4) (j := 7) (by norm_num)
  have h2 := hN.powLePowOfLeOneInvPosLe (i := 7) (j := 10) (by norm_num)
  have h3 := hN.mulBoundInProof_6 (i := 2) (j := 4) (by norm_num)
  have h4 := hN.valuePos_4 4
  have h := mul_le_mul_of_nonneg_right (show K.erImpl 4 + K.erImpl 7 + K.erImpl 10 ≤ K.erImpl 2 by linarith)
    hN.valuePos_3.le
  rw [add_mul, add_mul] at h
  exact h

theorem varArithmeticDep_5 : DepConditionLiouvilleCondition_3 := by
  intro _ mapDomainEqDegree fderivEqAdd A n ι _ _ K dep τ a hN hS V z x hz hx hcaseImpl
  obtain ⟨hxa, hW⟩ := hx
  have hb : ∀ β, x.s β ≤ 1 ∧ x.t β ≤ 1 := hW.1
  have hL := K.S.bGt
  set l := V.subMembership x.s x.t x.β
  set T₀ := (V.x x.s x.t).step l
  have depCondition_7 : -(K.erImpl 4 * K.J) ≤ A.polynomialInProof_2 a.q a.Λ T₀ := V.valuationPrimesMulVecLin _ _ _ hb
  have hadm : ∀ w, a.IntegralIdentityLogCondition w → ExpLogCondition K a.q a.PrimrecConstCondition 2 w := fun w hw l I => by
    have h1 := hw l I
    have hX : 0 ≤ ((a.q : ℕ) : ℝ) ^ a.PrimrecConstCondition l * Real.exp (K.J / (K.Q : ℝ) ^ 12) := by positivity
    push_cast at h1 ⊢
    linarith
  have hadm0 : a.IntegralIdentityLogCondition 0 := fun i I => by
    rw [Pi.zero_apply, Pi.zero_apply, Int.cast_zero, abs_zero]
    positivity
  obtain ⟨hv1, -⟩ := fderivEqAdd a hN hS V
  have honeImpl : ∀ T, A.cardPos_2 (a.mv 0) T = T := fun T => by
    rw [a.existsFilter]
    exact A.arithmeticActionImpl.one Unit T
  have injectiveWord : A.SubGenBotBotMemCases T₀ := by
    have := (hv1 (a.mv 0) 0 x.s x.t l hW (a.submoduleMatrixDep 0 (hadm 0 hadm0))).1.1
    rwa [honeImpl] at this
  have hinv : ∀ g : subgroupEquiv, A.polynomialInProof_2 a.q (g • a.Λ) (A.cardPos_2 g T₀) = A.polynomialInProof_2 a.q a.Λ T₀ :=
    fun g => (hL.twist.inv a.q g a.Λ).1 T₀ injectiveWord
  have hdegImpl : ∀ g : subgroupEquiv, A.asIdealEqP (A.cardPos_2 g T₀) = A.asIdealEqP T₀ := fun g => A.cardPosIdentity g injectiveWord
  have hvol : ∀ g : subgroupEquiv, (A.natDegreeNeEval_2 a.q).integralIdentity (g • a.Λ) = 0 :=
    fun g => (A.integralIdentityIdentity_3 a.q g a.Λ).1.trans a.integralIdentity
  have hsum := addLeMul_7 hN
  have hJImpl := hN.valuePos_3
  have hValueNonneg_56 := hN.valuePos_4 7
  have hMulLeMulOfNonnegLeftIdentity_6 := hN.valuePos_4 10
  have hMulPosIdentity_5 := mul_pos hMulLeMulOfNonnegLeftIdentity_6 hJImpl
  change -(K.erImpl 2 * K.J) ≤ A.polynomialInProof_2 a.q (a.mv z • a.Λ) (A.cardPos_2 (a.mv x.y) T₀)
  rcases hcaseImpl with hy | ⟨hy, hst⟩ | ⟨hz0Impl, hsmImpl⟩
  · rw [hy, hinv]
    nlinarith
  · rw [hy, honeImpl]
    have coefficientNormInProof := (hv1 (a.mv z) z x.s x.t l hW (a.submoduleMatrixDep z (hadm z hz))).2 hst
    have hT0Impl := (hv1 (a.mv 0) 0 x.s x.t l hW (a.submoduleMatrixDep 0 (hadm 0 hadm0))).2 hst
    rw [honeImpl] at hT0Impl
    have hd : RealValuedLattice.rankDistance (A.cardPos_2 (a.mv z) T₀) T₀ ≤ 1 / (K.Q : ℝ) ^ 30 :=
      powBoundInProof_258 mapDomainEqDegree a hN hS coefficientNormInProof hT0Impl
    have hc := polynomialBound_10 hL (hvol (a.mv z)) (T := A.cardPos_2 (a.mv z) T₀) (T' := T₀)
      (hdegImpl (a.mv z)).symm
    rw [hinv] at hc
    have hdist : dist (a.mv z • a.Λ) L2Point.o = dist a.Λ L2Point.o := by
      calc dist (a.mv z • a.Λ) L2Point.o = dist (a.mv z • a.Λ) (a.mv z • (L2Point.o : A.X a.q)) := by
            rw [(A.integralIdentityIdentity_3 a.q (a.mv z) L2Point.o).2]
        _ = dist a.Λ L2Point.o := dist_smul _ _ _
    have hlip : Real.log (a.q : ℕ) * dist (a.mv z • a.Λ) L2Point.o ≤
        (K.Q : ℝ) ^ 8 * K.lam * K.J := by
      rw [hdist]
      exact a.evalBoundInProof
    have hm : Real.log (a.q : ℕ) * (√(RealValuedLattice.rankDistance (A.cardPos_2 (a.mv z) T₀) T₀) *
        dist (a.mv z • a.Λ) L2Point.o) ≤ K.erImpl 7 * K.J := logLeMul_7 hN hd dist_nonneg hlip
    clear hv1 coefficientNormInProof hT0Impl hlip hdist hinv hdegImpl hvol honeImpl injectiveWord
    linarith
  · rw [hz0Impl, a.existsFilter, one_smul]
    obtain ⟨h, hNatDegreeEqPolynomial, hoff⟩ := a.small x.y hsmImpl
    have intermediateFieldInProof_131 := (hv1 h x.y x.s x.t l hW hoff).1
    have hExpIdentity_3 := (hv1 (a.mv x.y) x.y x.s x.t l hW (a.submoduleMatrixDep x.y (hadm _ hxa))).1
    have hd : RealValuedLattice.rankDistance (A.cardPos_2 h T₀) (A.cardPos_2 (a.mv x.y) T₀) ≤ 1 / (K.Q : ℝ) ^ 30 :=
      powBoundInProof_258 mapDomainEqDegree a hN hS intermediateFieldInProof_131 hExpIdentity_3
    have hc := polynomialBound_10 hL a.integralIdentity (T := A.cardPos_2 h T₀) (T' := A.cardPos_2 (a.mv x.y) T₀)
      ((hdegImpl (a.mv x.y)).trans (hdegImpl h).symm)
    have hm := logLeMul_7 hN hd dist_nonneg a.evalBoundInProof
    have homogeneousComponentMemMove := (hL.twist.evalBoundInProof a.q a.Λ (h • a.Λ) a.integralIdentity (hvol h)).1 (A.cardPos_2 h T₀)
    rw [hinv, dist_comm] at homogeneousComponentMemMove
    have algebraMapInProof_147 := (abs_le.1 homogeneousComponentMemMove).1
    clear hv1 intermediateFieldInProof_131 hExpIdentity_3 hoff hinv hdegImpl hvol honeImpl injectiveWord homogeneousComponentMemMove
    linarith

end Arithmetic.AllDegreesForm.GaussianGeometryMethod.BoundedDegreeImpl
