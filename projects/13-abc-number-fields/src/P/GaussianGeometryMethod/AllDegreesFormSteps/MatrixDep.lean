import P.GaussianGeometryMethod.DependencyLiftSteps.BirationalData
import P.GaussianGeometryMethod.DependencyLiftSteps.MulBound

section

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

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.BoundedDegreeImpl
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction NumberField modularFormCard

namespace DepStdCondition_2

theorem algebraMapEqMul_4 {A : SubmoduleMaskElimMaskData} {n : ℕ} (K : RealDepData A n) (k : ℤ) (f : K.C → ℤ) :
    K.val (fun I => k * f I) = (k : A.idealMvPowerSeries) * K.val f := by
  simp only [RealDepData.val, Int.cast_mul, Finset.mul_sum, mul_assoc]

theorem expBound_4 {A : SubmoduleMaskElimMaskData} {n : ℕ} {K : RealDepData A n} (hK : K.LamLowDepData) {Q' : ℕ} (hQ : K.Q ^ 13 ≤ Q')
    {q x : ℝ} (hq : 0 < q) (e : ℕ) (h : (Q' : ℝ) * (x - e * Real.log q) ≤ K.J) :
    Real.exp (K.J / (K.Q : ℝ) ^ 13 + x) ≤ q ^ e * Real.exp (K.J / (K.Q : ℝ) ^ 12) := by
  have hQR : (K.Q : ℝ) ^ 13 ≤ (Q' : ℝ) := by exact_mod_cast hQ
  have hPolynomialIdentity_5 : (0 : ℝ) < (Q' : ℝ) := (hK.powStrictBound_2 13).trans_le hQR
  have h13 : 0 ≤ K.J / (K.Q : ℝ) ^ 13 := (div_pos hK.valuePos_3 (hK.powStrictBound_2 13)).le
  have h1 : x - e * Real.log q ≤ K.J / (K.Q : ℝ) ^ 13 :=
    ((le_div_iff₀' hPolynomialIdentity_5).2 h).trans (div_le_div_of_nonneg_left hK.valuePos_3.le (hK.powStrictBound_2 13) hQR)
  have h2 : 100 * (K.J / (K.Q : ℝ) ^ 13) ≤ K.J / (K.Q : ℝ) ^ 12 :=
    hK.powBoundInProof_20 hK.valuePos_3.le (by norm_num)
  calc Real.exp (K.J / (K.Q : ℝ) ^ 13 + x) ≤ Real.exp (e * Real.log q + K.J / (K.Q : ℝ) ^ 12) :=
        Real.exp_le_exp.2 (by linarith)
    _ = q ^ e * Real.exp (K.J / (K.Q : ℝ) ^ 12) := by
        rw [Real.exp_add, Real.exp_nat_mul, Real.exp_log hq]

end DepStdCondition_2

theorem oneLtOnePos : DepConditionLiouvilleCondition_2 := by
  classical
  intro A T K a Q' M equivFinInProof_2 y e hK hQ hEquivFinIff hι hV
  have hN := hK.num
  have hq0Impl : (0 : ℝ) < ((a.q : ℕ) : ℝ) := by exact_mod_cast a.q.2.pos
  have differentiableOnEqExp : 0 < Real.log ((a.q : ℕ) : ℝ) := Real.log_pos (by exact_mod_cast a.q.2.one_lt)
  obtain ⟨m, c', hm0, hm, hc'⟩ :=
    hK.hCIdentity (Fin equivFinInProof_2.length × T.ι) (fun p => y (equivFinInProof_2.get p.1) p.2) (by
    rw [Fintype.card_prod, Fintype.card_fin, sq]
    exact Nat.mul_le_mul hEquivFinIff hι)
  let d : T.V → T.ι → K.C → ℤ := fun v l =>
    if h : v ∈ equivFinInProof_2 then c' ((List.mem_iff_get.1 h).choose, l) else 0
  have hd : ∀ v ∈ equivFinInProof_2, ∀ l, m * y v l = K.val (d v l) ∧ (y v l = 0 → d v l = 0) ∧
      ∀ I, |(d v l I : ℝ)| ≤ Real.exp (K.J / (K.Q : ℝ) ^ 13 + varLocalHeight (y v l)) := by
    intro v hvImpl l
    have hs := (List.mem_iff_get.1 hvImpl).choose_spec
    have := hc' ((List.mem_iff_get.1 hvImpl).choose, l)
    simp only [hs] at this
    simp only [d, hvImpl, ↓reduceDIte]
    exact this
  have hb : ∀ v l I,
      |(d v l I : ℝ)| ≤ ((a.q : ℕ) : ℝ) ^ e v l * Real.exp (K.J / (K.Q : ℝ) ^ 12) := by
    intro v l I
    have hx := DepStdCondition_2.expBound_4 hN hQ hq0Impl (e v l) (hV.adm v l).2
    by_cases hvImpl : v ∈ equivFinInProof_2
    · exact ((hd v hvImpl l).2.2 I).trans hx
    · simp only [d, hvImpl, ↓reduceDIte, Pi.zero_apply, Int.cast_zero, abs_zero]
      positivity
  have he : ∀ v l, e v l ≤ a.PrimrecConstCondition l := by
    intro v l
    have h1 := (hV.adm v l).1
    have h2 := (a.valuationBound l).1
    have hk : 0 ≤ 1 / (T.k : ℝ) * K.J := mul_nonneg (by positivity) hN.valuePos_3.le
    have h3 : (e v l : ℝ) * Real.log ((a.q : ℕ) : ℝ) ≤ (a.PrimrecConstCondition l : ℝ) * Real.log ((a.q : ℕ) : ℝ) := by
      nlinarith
    exact_mod_cast le_of_mul_le_mul_right h3 differentiableOnEqExp
  refine ⟨m, fun v l I => ((a.q : ℕ) : ℤ) ^ (a.PrimrecConstCondition l - e v l) * d v l I,
    ⟨⟨hm0, hm⟩, he, fun v l I => ?_, fun v l hy => ?_, fun v hvImpl => ?_, fun v hvImpl l => ?_⟩⟩
  ·
    show |(((((a.q : ℕ) : ℤ) ^ (a.PrimrecConstCondition l - e v l) * d v l I : ℤ)) : ℝ)| ≤
      ((1 : ℕ) : ℝ) * (((a.q : ℕ) : ℝ) ^ a.PrimrecConstCondition l * Real.exp (K.J / (K.Q : ℝ) ^ 12))
    push_cast
    rw [one_mul, abs_mul, abs_of_nonneg (pow_nonneg hq0Impl.le _)]
    calc ((a.q : ℕ) : ℝ) ^ (a.PrimrecConstCondition l - e v l) * |(d v l I : ℝ)|
        ≤ ((a.q : ℕ) : ℝ) ^ (a.PrimrecConstCondition l - e v l) *
            (((a.q : ℕ) : ℝ) ^ e v l * Real.exp (K.J / (K.Q : ℝ) ^ 12)) :=
          mul_le_mul_of_nonneg_left (hb v l I) (pow_nonneg hq0Impl.le _)
      _ = ((a.q : ℕ) : ℝ) ^ a.PrimrecConstCondition l * Real.exp (K.J / (K.Q : ℝ) ^ 12) := by
          rw [← mul_assoc, pow_sub_mul_pow _ (he v l)]
  ·
    have h0 : d v l = 0 := by
      by_cases hvImpl : v ∈ equivFinInProof_2
      · exact (hd v hvImpl l).2.1 hy
      · funext I
        simp only [d, hvImpl, ↓reduceDIte, Pi.zero_apply]
    funext I
    simp [h0]
  ·
    have hs : e v = 0 := hV.small v hvImpl
    refine ⟨d v, fun l I => ?_, ?_⟩
    · simpa [hs] using hb v l I
    · funext l I
      simp [hs, mul_comm]
  ·
    have h1 := (hd v hvImpl l).1
    rw [DepStdCondition_2.algebraMapEqMul_4, ← h1]
    push_cast
    ring

end Arithmetic.AllDegreesForm.GaussianGeometryMethod.BoundedDegreeImpl

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.BoundedDegreeImpl
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits
open Arithmetic.G (FamElimInrDepNilData matrixInProof_2)

namespace DepMatrixCondition_2

variable {ι : Type} {dep : ι → ℕ}

def matrixDep_11 {R : Type} [One R] (u : ι → R) : matrixInProof_2 dep → R
  | (_, false) => 1
  | (β, true) => u (G.FamElimInrDepNilData.submatrixIdentity β)

theorem isUnitMatrixDep {R : Type} [Monoid R] {u : ι → R} (hu : ∀ l, IsUnit (u l)) (α : matrixInProof_2 dep) :
    IsUnit (matrixDep_11 u α) := by
  rcases α with ⟨β, _ | _⟩
  · exact isUnit_one
  · exact hu _

theorem matrixGtMul {p : ℕ} [Fact p.Prime] [NeZero p] {B σ : Type} (w : Matrix σ B (WittVectorSubfieldCarrier p))
    (c : σ → WittVectorSubfieldCarrier p) (hc : ∀ α, IsUnit (c α)) (hw : OrthonormalCondition w) :
    OrthonormalCondition (Matrix.of fun α l => c α * w α l) := by
  let v : σ → (ResidueGeometry.PrimeFieldClosure p)ˣ := fun α => ((hc α).map WittVector.constantCoeff).unit
  have h := hw.units_smul v
  unfold OrthonormalCondition
  convert h using 1
  funext α l
  simp [v, WittVector.mul_coeff_zero, Units.smul_def]

end DepMatrixCondition_2

open DepMatrixCondition_2 in
theorem depZMod : DepConditionLiouvilleCondition_5 := by
  intro hR A n ι _ _ K dep P E u hP hE hu
  refine ⟨fun α l => matrixDep_11 u α * P.2 (K.mvPolynomialIffEval (matrixInProof_2 dep) α l),
    matrixGtMul _ _ (isUnitMatrixDep hu) (((hR K).1 (matrixInProof_2 dep)).frame P), fun z y s t b hy => ?_⟩
  have hfr : Matrix.of (G.finrankIdentity dep y fun α l => matrixDep_11 u α * P.2 (K.mvPolynomialIffEval (matrixInProof_2 dep) α l)) =
      Matrix.of fun α l => matrixDep_11 u α * P.2 (matrixDep_4 K dep z α l) := by
    funext α l
    rcases α with ⟨β, _ | _⟩
    · simp [G.finrankIdentity, matrixDep_4, matrixDep_11, ← hy]
      ring
    · rfl
  simp only [subInProof_29, specialisesElim, SubReadSurjReadData.mvPolynomialEqAeval, hfr]
  exact congrArg (fun x => x.step (b * K.sig))
    ((K.S.cont P hP).matrixNeZero.unit _ _ _ _ hE (((hR K).2 dep z z).2.2.2.2.1 P) (isUnitMatrixDep hu))

end Arithmetic.AllDegreesForm.GaussianGeometryMethod.BoundedDegreeImpl

end

end

noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.BoundedDegreeImpl

private theorem addBound_236 {n Q V U p r : ℕ} (hQ : 100 ≤ Q) (hV : 1 ≤ V) (hn : 0 < n)
    (hc : Q ^ 100 * V * ((p + 1) ^ n * (r + 1) ^ n) ≤ U) :
    10000 ≤ U ∧ V ≤ U ∧ Q ≤ U ∧ r + 1 ≤ U := by
  have hQ1Impl : 1 ≤ Q := by omega
  have hB : 0 < (p + 1) ^ n * (r + 1) ^ n := by positivity
  have hA : Q ^ 100 * V ≤ Q ^ 100 * V * ((p + 1) ^ n * (r + 1) ^ n) :=
    Nat.le_mul_of_pos_right _ hB
  have hmarkedImpl : 0 < Q ^ 100 := by positivity
  have hAlgebraMapMemA : V ≤ Q ^ 100 * V := Nat.le_mul_of_pos_left _ hmarkedImpl
  have hOneLeMul_3 : Q ^ 100 ≤ Q ^ 100 * V := Nat.le_mul_of_pos_right _ hV
  have hParIdentity_2 : Q ≤ Q ^ 100 := le_self_pow hQ1Impl (by norm_num)
  have h2 : 100 ^ 2 ≤ Q ^ 2 := Nat.pow_le_pow_left hQ 2
  have h2' : Q ^ 2 ≤ Q ^ 100 := Nat.pow_le_pow_right hQ1Impl (by norm_num)
  have hr : r + 1 ≤ (r + 1) ^ n := le_self_pow (by omega) hn.ne'
  have bInProof_3 : (r + 1) ^ n ≤ (p + 1) ^ n * (r + 1) ^ n := Nat.le_mul_of_pos_left _ (by positivity)
  have hAB : (p + 1) ^ n * (r + 1) ^ n ≤ Q ^ 100 * V * ((p + 1) ^ n * (r + 1) ^ n) :=
    Nat.le_mul_of_pos_left _ (by positivity)
  norm_num at h2
  exact ⟨by omega, by omega, by omega, by omega⟩

private theorem xLePow_21 {J u v x z : ℝ} (hu : 0 < u) (hvImpl : v ≤ u ^ 4) (hJImpl : 0 ≤ J)
    (hx : x ≤ z) (hz : z * u ^ 4 ≤ v * J) : x ≤ z ∧ z ≤ 2 * J ∧ z ≤ v * J / u ^ 4 := by
  have hPowIdentity_10 : 0 < u ^ 4 := by positivity
  have h1 : z ≤ v * J / u ^ 4 := (le_div_iff₀ hPowIdentity_10).2 hz
  have h2 : v * J / u ^ 4 ≤ J := by
    rw [div_le_iff₀ hPowIdentity_10, mul_comm J]
    exact mul_le_mul_of_nonneg_right hvImpl hJImpl
  exact ⟨hx, by linarith, h1⟩

private theorem xLePow_24 {W u x z z' : ℝ} {p : ℕ} (hx : 0 ≤ x) (hp₁ : 4 * u ^ 4 ≤ 2 ^ p)
    (hp₂ : 2 ^ p ≤ 8 * u ^ 4) (hPowLeZ : 8 * x * u ^ 4 ≤ z) (hzWImpl : z ≤ W)
    (hlo : z / 2 ^ p ≤ z') (hhi : z' ≤ z / 2 ^ p + 6 * x) :
    x ≤ z' ∧ z' * u ^ 4 ≤ W := by
  have h2p : (0 : ℝ) < 2 ^ p := by positivity
  have hap : z / 2 ^ p * 2 ^ p = z := div_mul_cancel₀ z h2p.ne'
  have hz0Impl : 0 ≤ z := le_trans (by positivity) hPowLeZ
  have ha0 : 0 ≤ z / 2 ^ p := div_nonneg hz0Impl h2p.le
  constructor
  · have h1 : x * 2 ^ p ≤ x * (8 * u ^ 4) := mul_le_mul_of_nonneg_left hp₂ hx
    have h2 : x * 2 ^ p ≤ z / 2 ^ p * 2 ^ p := by linarith
    have : x ≤ z / 2 ^ p := le_of_mul_le_mul_right h2 h2p
    linarith
  · have h1 : z / 2 ^ p * (4 * u ^ 4) ≤ z / 2 ^ p * 2 ^ p := mul_le_mul_of_nonneg_left hp₁ ha0
    have h2 : z' * u ^ 4 ≤ (z / 2 ^ p + 6 * x) * u ^ 4 :=
      mul_le_mul_of_nonneg_right hhi (by positivity)
    linarith

theorem depthSize_2 : ArithmeticAllDegreesFormCondition_19 := by
  intro hL F _ _ n Q V U p j₀ J t G hP
  obtain ⟨hQ, hn, hNLeQ, hV, hUt⟩ := hP.hLe_4
  obtain ⟨hp₁, hp₂, -⟩ := hP.depth
  obtain ⟨hJImpl, -, -, -⟩ := hP.size
  obtain ⟨-, hKW, -⟩ := hP.level
  obtain ⟨hU, hVU, mvPowerSeriesPderiv_2, hrUImpl⟩ := addBound_236 hQ (by omega) hn (hP.count G.r G.r_le)
  obtain ⟨hℓ, hMulBound_27⟩ := G.weight
  have hu : (10000 : ℝ) ≤ U := by exact_mod_cast hU
  have hu0 : (0 : ℝ) < U := by linarith
  have hu1 : (1 : ℝ) ≤ U := by linarith
  have hOneIdentity_15 : (V : ℝ) ≤ U := by exact_mod_cast hVU
  have hParIdentity : (8 : ℝ) ≤ V := by exact_mod_cast hV
  have hnuImpl : (n : ℝ) ≤ U := by exact_mod_cast hNLeQ.trans mvPowerSeriesPderiv_2
  have hruImpl : (G.r : ℝ) + 1 ≤ U := by exact_mod_cast hrUImpl
  have hP₁ : 4 * (U : ℝ) ^ 4 ≤ 2 ^ p := by exact_mod_cast hp₁
  have hP₂ : (2 : ℝ) ^ p ≤ 8 * (U : ℝ) ^ 4 := by exact_mod_cast hp₂
  have ht1Impl : (1 : ℝ) ≤ t := (one_le_pow₀ hu1).trans hUt
  have coefficientNormInProof : (1 : ℝ) ≤ t ^ 2 := one_le_pow₀ ht1Impl
  have hV4 : (V : ℝ) ≤ (U : ℝ) ^ 4 := hOneIdentity_15.trans (le_self_pow₀ hu1 (by norm_num))
  have hK : 4 ≤ E.WidthExponentTheory.maxInProof_5 n * 530 := by
    unfold E.WidthExponentTheory.maxInProof_5
    omega
  have extInProof_18 : t ^ 4 ≤ J := (pow_le_pow_right₀ ht1Impl hK).trans hKW
  have hMinGt_2 : 100 * (U : ℝ) ^ 5 ≤ t :=
    calc 100 * (U : ℝ) ^ 5 ≤ U * (U : ℝ) ^ 5 :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = (U : ℝ) ^ 6 := by ring
      _ ≤ (U : ℝ) ^ 60 := pow_le_pow_right₀ hu1 (by norm_num)
      _ ≤ t := hUt
  have httImpl : t ≤ t ^ 2 := le_self_pow₀ ht1Impl (by norm_num)
  have conjInProof_14 : 100 * (U : ℝ) ^ 5 * t ^ 2 ≤ J :=
    calc 100 * (U : ℝ) ^ 5 * t ^ 2 ≤ t ^ 2 * t ^ 2 :=
          mul_le_mul_of_nonneg_right (hMinGt_2.trans httImpl) (sq_nonneg t)
      _ = t ^ 4 := by ring
      _ ≤ J := extInProof_18
  have hJ0Impl : 0 ≤ J := le_trans (by positivity) conjInProof_14
  have hVJ : J ≤ V * J := le_mul_of_one_le_left hJ0Impl (by linarith)
  have hPowIdentity_152 : (U : ℝ) * t ^ 2 ≤ (U : ℝ) ^ 5 * t ^ 2 :=
    mul_le_mul_of_nonneg_right (le_self_pow₀ hu1 (by norm_num)) (sq_nonneg t)
  have hLogEqPowNonneg : (U : ℝ) ^ 4 * t ^ 2 ≤ (U : ℝ) ^ 5 * t ^ 2 :=
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hu1 (by norm_num)) (sq_nonneg t)
  have hPowIdentity_193 : 0 ≤ (U : ℝ) ^ 4 * t ^ 2 := by positivity
  have hW : 8 * t ^ 2 * (U : ℝ) ^ 4 ≤ V * J := by linarith
  have hstart : ∀ i ∈ Finset.range (G.r + 1),
      8 * t ^ 2 * (U : ℝ) ^ 4 ≤ V * J - (G.ℓ + 4 * t ^ 2) * i ∧
        V * J - (G.ℓ + 4 * t ^ 2) * i ≤ V * J := by
    intro i hi
    have hi' : (i : ℝ) ≤ G.r := by exact_mod_cast Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    have hc0 : 0 ≤ G.ℓ + 4 * t ^ 2 := by positivity
    have h1 : (G.ℓ + 4 * t ^ 2) * i ≤ (G.ℓ + 4 * t ^ 2) * G.r :=
      mul_le_mul_of_nonneg_left hi' hc0
    have h2 : t ^ 2 * G.r ≤ t ^ 2 * U := mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg t)
    have h3 : 0 ≤ (G.ℓ + 4 * t ^ 2) * i := by positivity
    constructor <;> nlinarith
  refine ⟨fun z hz => ?_, ?_⟩
  · simp only [insertRange, Finset.mem_insert, Finset.mem_biUnion] at hz
    rcases hz with rfl | rfl | ⟨i, hi, hz'⟩
    · exact xLePow_21 hu0 hV4 hJ0Impl le_rfl (by linarith)
    · exact xLePow_21 hu0 hV4 hJ0Impl (by linarith) (by linarith)
    · obtain ⟨hlo, hhi⟩ := (hL (t ^ 2) p _ coefficientNormInProof (by linarith [hstart i hi])).2 z hz'
      obtain ⟨h1, h2⟩ := xLePow_24 (sq_nonneg t) hP₁ hP₂ (hstart i hi).1
        (hstart i hi).2 hlo hhi
      exact xLePow_21 hu0 hV4 hJ0Impl h1 h2
  · have hcard : (insertRange p G.r (V * J) G.ℓ t).card ≤ 2 + U * (8 * U ^ 4) := by
      unfold insertRange
      refine (Finset.card_insert_le _ _).trans ?_
      refine (Nat.add_le_add_right (Finset.card_insert_le _ _) 1).trans ?_
      have hb := Finset.card_biUnion_le_card_mul (Finset.range (G.r + 1))
        (fun i : ℕ => LiftData.cardMembership (t ^ 2) p (V * J - (G.ℓ + 4 * t ^ 2) * i)) (2 ^ p)
        fun i hi =>
        (hL (t ^ 2) p _ coefficientNormInProof (by linarith [hstart i hi])).1
      rw [Finset.card_range] at hb
      have hm : (G.r + 1) * 2 ^ p ≤ U * (8 * U ^ 4) := Nat.mul_le_mul hrUImpl hp₂
      omega
    have hcardImpl : ((insertRange p G.r (V * J) G.ℓ t).card : ℝ) ≤ 2 + U * (8 * (U : ℝ) ^ 4) := by
      exact_mod_cast hcard
    have hprodImpl : 100 * (n : ℝ) * (insertRange p G.r (V * J) G.ℓ t).card ≤
        100 * U * (2 + U * (8 * (U : ℝ) ^ 4)) :=
      mul_le_mul (by linarith) hcardImpl (Nat.cast_nonneg _) (by positivity)
    have h6Impl : (U : ℝ) ≤ (U : ℝ) ^ 6 := le_self_pow₀ hu1 (by norm_num)
    have h7 : 1000 * (U : ℝ) ^ 6 ≤ (U : ℝ) ^ 7 :=
      calc 1000 * (U : ℝ) ^ 6 ≤ U * (U : ℝ) ^ 6 :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = (U : ℝ) ^ 7 := by ring
    have relIndexInProof_2 : (U : ℝ) ^ 7 ≤ (U : ℝ) ^ 60 := pow_le_pow_right₀ hu1 (by norm_num)
    have addBound_7 : t ≤ t ^ 3 := le_self_pow₀ ht1Impl (by norm_num)
    have e : 100 * (U : ℝ) * (2 + U * (8 * (U : ℝ) ^ 4)) = 200 * U + 800 * (U : ℝ) ^ 6 := by ring
    linarith

end Arithmetic.AllDegreesForm.GaussianGeometryMethod.BoundedDegreeImpl

end
