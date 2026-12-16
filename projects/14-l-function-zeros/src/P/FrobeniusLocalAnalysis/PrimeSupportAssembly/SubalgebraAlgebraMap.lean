module

public import P.RationalPointApproximation.PlaceApproximation.ValuePos
public import P.FrobeniusLocalAnalysis.PrimeSupportAssembly.MatrixLeSubmoduleSubfield
public import P.FrobeniusLocalAnalysis.PrimeSupportAssembly.SuppIntegralIdentity
public import P.FrobeniusLocalAnalysis.PrimeSupportAssembly.GamPrimitiveElementConstant8
public import P.FrobeniusLocalAnalysis.PrimeSupportAssembly.ExistsSubmoduleExpIdentity
public import P.FrobeniusLocalAnalysis.PrimeSupportAssembly.SubalgebraBound11
public import P.FrobeniusLocalAnalysis.PrimeSupportAssembly.ValDual2
public import P.FrobeniusLocalAnalysis.PrimeSupportAssembly.UniformMordellCountSharpEqRoot
public import P.FrobeniusLocalAnalysis.PrimeSupportAssembly.ExpIdentityMemSubalgebra3
public import P.FrobeniusLocalAnalysis.PrimeSupportAssembly.ExpIdentityMemSubalgebra2
public import P.FrobeniusLocalAnalysis.PrimeSupportAssembly.ExpIdentityMemSubmoduleZMod
public import P.FrobeniusLocalAnalysis.PrimeSupportAssembly.InlMemCone

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace ArtinLSeries

open ZeroFreeHalfPlane ZeroFreeHalfPlane.Field ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace IPosSumUnionTheory

set_option maxHeartbeats 800000 in
theorem subalgebraAlgebraMap {β₀ A a : ℝ} {c : ℕ} {B : ℝ} {K₀ Q cH gam_2 gamPrimitiveElementConstant_8 primitiveElementConstantImpl : ℕ}
    (subalgebraInProof : QuantitativeNeZeroStartScData L β₀ A a c B) (R : SubalgebraGamPrimitiveElementData subalgebraInProof K₀ Q cH gam_2 gamPrimitiveElementConstant_8 primitiveElementConstantImpl) (hOneBound_41 : 1 ≤ gamPrimitiveElementConstant_8)
    (hx : (99 + 18 * Real.log Q) ^ 2 ≤ subalgebraInProof.x)
    (hμ : (LamDenseIsDenseLamData.valuePos_84 (L := L)).choose * subalgebraInProof.w.algebraMapInProof * R.Z ^ 20 * Real.log (R.Z ^ 20 *
        (1 + aevalIdentity_4 R.valuationSubringSubalgebra R.supp + subalgebraInProof.a₀ * subalgebraInProof.x ^ 5 * Real.sqrt subalgebraInProof.I) /
          (subalgebraInProof.x * (1 + aevalIdentity_4 R.valuationSubringSubalgebra R.supp))⁻¹) ^ 2 + 10 ≤ subalgebraInProof.h)
    (hbEq : ∑ p ∈ R.natDegreeLtOfLeOfLt, subalgebraInProof.w.logCard p * subalgebraInProof.bMembership p ≤ subalgebraInProof.a₀ * subalgebraInProof.x ^ 2)
    (hSubalgebraEqLog : ∑ p ∈ R.valuationSubringInProof_42, subalgebraInProof.w.logCard p = Real.log Q)
    (hem : ∑ ν : Fin subalgebraInProof.N, rexpInProof (Real.log subalgebraInProof.x) (R.S (.inl ν)) = ∑ b, rexpInProof (Real.log subalgebraInProof.x) (subalgebraInProof.repEqZero b))
    (v : R.supp → Fin subalgebraInProof.I → LocalResolutionData.PrimesResLargeErrData L)
    (X : R.cardCharZero → MixedSampleSpace → expIdentity subalgebraInProof.w.D subalgebraInProof.q) (Xb : Fin subalgebraInProof.I → MixedSampleSpace → expIdentity subalgebraInProof.w.D R.q')
    (hgcImpl : ∀ p ∈ R.logLeFinrank,
      ∑ b, (((R.L' p).A : ℝ) * rangeIoi_6 subalgebraInProof.mvPolynomialInProof_5 ((R.L' p).coneAckMembershipNe (v p b)) + (R.L' p).CardZModCondition (R.localResolutionData_3 p.1 p.2 b)) -
          (subalgebraInProof.I + 1) * subalgebraInProof.bMembership p.1 * subalgebraInProof.x ^ (-8 : ℝ) ≤
        (R.valuationSubringSubalgebra p.1).b (R.submoduleZMod_17 X) ((R.valuationSubringSubalgebra p.1).isUnitIffEval (R.submoduleEqv p.1 p.2 (v p) X Xb)))
    (hgq : ∀ p ∈ R.suppInProof_2,
      ∑ ν : Fin subalgebraInProof.N, (R.r' * subalgebraInProof.a₀ * rexpInProof (Real.log subalgebraInProof.x) (R.S (.inl ν)) -
          subalgebraInProof.a₀ / 2 * ∑ τ, ∫ u in (0 : ℝ)..Real.log subalgebraInProof.x, R.S (.inl ν) τ u ^ 2 * Real.exp (-u)) -
          subalgebraInProof.I * subalgebraInProof.a₀ * subalgebraInProof.x ^ (-8 : ℝ) ≤
        (R.valuationSubringSubalgebra p.1).b (R.submoduleZMod_17 X) ((R.valuationSubringSubalgebra p.1).isUnitIffEval (R.subalgebraInProof_21 X Xb)))
    (hcc : ∀ p ∈ R.logLeFinrank,
      (R.valuationSubringSubalgebra p.1).b (R.submoduleZMod_17 X ⊞₂ R.subalgebraInProof_13 X Xb) ((R.valuationSubringSubalgebra p.1).isUnitIffEval (R.submoduleEqv p.1 p.2 (v p) X Xb)) ≤
          ∑ b, ((R.L' p).A : ℝ) * rangeIoi_6 subalgebraInProof.mvPolynomialInProof_5 ((R.L' p).coneAckMembershipNe (v p b)) + subalgebraInProof.bMembership p.1 * R.cardSubalgebra +
            (subalgebraInProof.I + 1) * subalgebraInProof.bMembership p.1 * subalgebraInProof.x ^ (-8 : ℝ) ∧
        subalgebraInProof.bMembership p.1 * R.cardSubalgebra - (subalgebraInProof.I + 1) * subalgebraInProof.bMembership p.1 * subalgebraInProof.x ^ (-8 : ℝ) ≤
          (R.valuationSubringSubalgebra p.1).b (R.subalgebraInProof_13 X Xb) ((R.valuationSubringSubalgebra p.1).isUnitIffEval (R.submoduleEqv p.1 p.2 (v p) X Xb)))
    (hcqImpl : ∀ p ∈ R.suppInProof_2, subalgebraInProof.spanInsert_2 * R.cardSubalgebra - subalgebraInProof.spanInsert_2 * subalgebraInProof.x ^ (-8 : ℝ) ≤
      (R.valuationSubringSubalgebra p.1).b (R.subalgebraInProof_13 X Xb) ((R.valuationSubringSubalgebra p.1).isUnitIffEval (R.subalgebraInProof_21 X Xb)))
    (submoduleZMod_126 : conePairing (R.submoduleZMod_17 X ⊞₂ R.subalgebraInProof_13 X Xb) (R.NumberFieldLamCondition X Xb) ≤ R.cardSubalgebra + subalgebraInProof.I * subalgebraInProof.x ^ (-9 : ℝ))
    (hm1 : (R.submoduleZMod_17 X).firstMoment = 0) (hm2Impl : (R.subalgebraInProof_13 X Xb).firstMoment = 0) (hMBound : (R.NumberFieldLamCondition X Xb).firstMoment = 0)
    (hltInProof_2 : ∀ p : R.supp, (R.submoduleEqv p.1 p.2 (v p) X Xb).firstMoment = 0)
    (hn1 : radius (R.submoduleZMod_17 X ⊞₂ R.subalgebraInProof_13 X Xb) ^ 2 ≤ subalgebraInProof.I * subalgebraInProof.x ^ 4)
    (hpts : ∑ p ∈ R.logLeFinrank, subalgebraInProof.w.logCard p.1 * radius (R.submoduleEqv p.1 p.2 (v p) X Xb) +
        ∑ p ∈ R.suppInProof_2, subalgebraInProof.w.logCard p.1 * radius (R.subalgebraInProof_21 X Xb) ≤ subalgebraInProof.a₀ * subalgebraInProof.x ^ 5 * Real.sqrt subalgebraInProof.I)
    (yp submoduleSubfield_4 y2 : subalgebraInProof.w.W.M.F)
    (hyp : subalgebraInProof.w.IsRat yp (R.Z ^ 20) (subalgebraInProof.D + subalgebraInProof.I * subalgebraInProof.h))
    (polynomialIff_13 : radius (polynomialIff yp) ≤ (subalgebraInProof.x * (1 + aevalIdentity_4 R.valuationSubringSubalgebra R.supp))⁻¹)
    (distSubmoduleZMod : dist yp (R.submoduleZMod_17 X) ≤ subalgebraInProof.x ^ (-11 : ℝ) * Real.sqrt (subalgebraInProof.x * subalgebraInProof.I) * Real.log subalgebraInProof.x)
    (hyA : subalgebraInProof.w.IsRat submoduleSubfield_4 (R.Z ^ 20) (subalgebraInProof.h / subalgebraInProof.x))
    (polynomialIffSubmoduleSubfield : radius (polynomialIff submoduleSubfield_4) ≤ (subalgebraInProof.x * (1 + aevalIdentity_4 R.valuationSubringSubalgebra R.supp))⁻¹)
    (distSubmoduleSubfield : dist submoduleSubfield_4 (R.subalgebraInProof_13 X Xb) ≤ (R.sc'.T)⁻¹)
    (hy2 : subalgebraInProof.w.IsRat y2 (R.Z ^ 20) (subalgebraInProof.h / subalgebraInProof.x))
    (polynomialIff_12 : radius (polynomialIff y2) ≤ (subalgebraInProof.x * (1 + aevalIdentity_4 R.valuationSubringSubalgebra R.supp))⁻¹)
    (distSubalgebra : dist y2 ((subalgebraInProof.x ^ 10).toNNReal • R.NumberFieldLamCondition X Xb) ≤ (R.sc'.T)⁻¹) :
    ∑ p ∈ R.logLeFinrank, subalgebraInProof.w.logCard p.1 * ∑ b, (R.L' p).CardZModCondition (R.localResolutionData_3 p.1 p.2 b) ≤
      subalgebraInProof.D - R.r' * Real.log Q * subalgebraInProof.a₀ * ∑ b, rexpInProof (Real.log subalgebraInProof.x) (subalgebraInProof.repEqZero b) +
        Real.log Q / 2 * subalgebraInProof.a₀ * (∑ ν : Fin subalgebraInProof.N, ∑ τ,
          ∫ u in (0 : ℝ)..Real.log subalgebraInProof.x, R.S (.inl ν) τ u ^ 2 * Real.exp (-u)) +
        subalgebraInProof.I * subalgebraInProof.a₀ / (3 * Real.sqrt subalgebraInProof.x) := by
  classical
  obtain ⟨-, prodMulDistribHprod⟩ := (LamDenseIsDenseLamData.valuePos_84 (L := L)).choose_spec
  have hPowEqOneLePow_5 : (5 : ℝ) ≤ Q := by exact_mod_cast R.hQBound_2
  have logInProof_156 : 0 < Real.log Q := Real.log_pos (by linarith)
  have hx1 : 1 ≤ subalgebraInProof.x := le_trans (by nlinarith) hx
  have hx0 : 0 < subalgebraInProof.x := by linarith
  have hI : (1 : ℝ) ≤ subalgebraInProof.I := by exact_mod_cast R.I_pos
  have hZ1 : 1 ≤ R.Z := le_trans (by norm_num) R.hZBound
  have hh : 1 ≤ subalgebraInProof.h := le_trans (one_le_pow₀ hZ1) R.hGamLeSubalgebra
  have ha₀ : subalgebraInProof.a₀ = subalgebraInProof.h * subalgebraInProof.x := rfl
  have hwt : ∀ p : valuationSubringInProof L, 0 ≤ subalgebraInProof.w.logCard p := fun p =>
    div_nonneg (Real.log_natCast_nonneg _) (Nat.cast_nonneg _)
  have hΘ : 0 ≤ aevalIdentity_4 R.valuationSubringSubalgebra R.supp :=
    Finset.sum_nonneg fun p _ => mul_nonneg (hwt p) (R.valuationSubringSubalgebra p).expNonneg
  have hT : subalgebraInProof.x ^ 6 ≤ R.sc'.T := by
    have hNeInProof : R.valuationSubringInProof_42.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro he
      rw [he, Finset.sum_empty] at hSubalgebraEqLog
      linarith
    obtain ⟨p, hp⟩ := hNeInProof
    have hok := (R.hZBound_2 p (Finset.mem_filter.1 hp).1).2.1
    have hTensorProductEqAlgebraMap : subalgebraInProof.x ^ 6 ≤ R.Z := by
      have h1 : subalgebraInProof.x ^ (6 : ℝ) ≤ subalgebraInProof.x ^ (4 * (a + 30)) :=
        Real.rpow_le_rpow_of_exponent_le hx1 (by linarith [R.hANonneg])
      rw [show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at h1
      have h2 : (1 : ℝ) ≤ (R.q₀ : ℝ) ^ (10 * Fintype.card (L ≃ₐ[ℚ] L)) :=
        one_le_pow₀ (by exact_mod_cast R.primeInProof_2.one_lt.le)
      have h4 : 0 ≤ subalgebraInProof.x ^ (4 * (a + 30)) := Real.rpow_nonneg hx0.le _
      nlinarith [R.hCardLeZ]
    calc subalgebraInProof.x ^ 6 ≤ R.Z := hTensorProductEqAlgebraMap
      _ = R.Z ^ 1 := (pow_one _).symm
      _ ≤ R.Z ^ gamPrimitiveElementConstant_8 := pow_le_pow_right₀ hZ1 hOneBound_41
      _ ≤ R.sc'.T := hok
  have hSubalgebraEqMulNonneg_2 : 0 ≤ subalgebraInProof.a₀ := by rw [ha₀]; exact mul_nonneg (by linarith) hx0.le
  have h0 : (0 : ℝ) ≤ subalgebraInProof.h := by linarith
  have hCardNePowNeZero : 0 ≤ (subalgebraInProof.I : ℝ) * subalgebraInProof.h := mul_nonneg (by linarith) h0
  set Θ := aevalIdentity_4 R.valuationSubringSubalgebra R.supp with hFinitePlace_23
  set W := subalgebraInProof.a₀ * subalgebraInProof.x ^ 5 * Real.sqrt subalgebraInProof.I with hWdef
  set δ₀ := (subalgebraInProof.x * (1 + Θ))⁻¹ with hAddIdentity_8
  have hOneStrictBound_2 : 0 < 1 + Θ := by linarith
  have hValueNonneg : 0 < δ₀ := inv_pos.2 (mul_pos hx0 hOneStrictBound_2)
  have hPolynomialGtAlgebraMap : 0 ≤ W := mul_nonneg (mul_nonneg hSubalgebraEqMulNonneg_2 (pow_nonneg hx0.le 5)) (Real.sqrt_nonneg _)
  have hU := R.valuationSubringEqSupp
  have hD := R.disjointValuationSubring
  have hMulIdentity_61 : aevalIdentity_4 R.valuationSubringSubalgebra (R.natDegreeLtOfLeOfLt ∪ R.valuationSubringInProof_42) = Θ := by rw [hU]
  have memComplSingletonIff : 20 * δ₀ * (1 + aevalIdentity_4 R.valuationSubringSubalgebra (R.natDegreeLtOfLeOfLt ∪ R.valuationSubringInProof_42)) ≤ 1 := by
    have e : δ₀ * (1 + Θ) = subalgebraInProof.x⁻¹ := by
      rw [hAddIdentity_8, mul_inv, mul_assoc, inv_mul_cancel₀ hOneStrictBound_2.ne', mul_one]
    rw [hMulIdentity_61, mul_assoc, e, ← div_eq_mul_inv, div_le_one hx0]
    nlinarith
  have hCastRingHomEqMvPolynomial : R.subalgebraInProof_21 X Xb = subalgebraInProof.spanInsert_2.toNNReal • R.NumberFieldLamCondition X Xb := rfl
  have hSubalgebraEqMulIdentity : (R.subalgebraInProof_21 X Xb).firstMoment = 0 := by rw [hCastRingHomEqMvPolynomial, ArithmeticProofFramework.L2Filtration.mulIdentity_2, hMBound, mul_zero]
  have hDistIdentity_31 : ∀ p ∈ R.logLeFinrank, dist ((R.valuationSubringSubalgebra p.1).isUnitIffEval (R.submoduleEqv p.1 p.2 (v p) X Xb)) L2Point.o =
      radius (R.submoduleEqv p.1 p.2 (v p) X Xb) := by
    intro p _
    have h0 := (R.valuationSubringSubalgebra p.1).surjectiveIffValuation.distIdentity_5 (R.submoduleEqv p.1 p.2 (v p) X Xb)
    rw [ZeroFreeHalfPlane.xIdentity_3 (hltInProof_2 p)] at h0
    exact h0
  have hMvPolynomialIdentity_8 : ∀ p : valuationSubringInProof L, dist ((R.valuationSubringSubalgebra p).isUnitIffEval (R.subalgebraInProof_21 X Xb)) L2Point.o = radius (R.subalgebraInProof_21 X Xb) := by
    intro p
    have h0 := (R.valuationSubringSubalgebra p).surjectiveIffValuation.distIdentity_5 (R.subalgebraInProof_21 X Xb)
    rw [ZeroFreeHalfPlane.xIdentity_3 hSubalgebraEqMulIdentity] at h0
    exact h0
  have hUnivIdentity_5 : ∑ p ∈ R.natDegreeLtOfLeOfLt ∪ R.valuationSubringInProof_42, subalgebraInProof.w.logCard p * dist ((R.suppIntegralIdentity_5 v X Xb).n p) L2Point.o ≤ W := by
    have e1 : ∑ p ∈ R.logLeFinrank, subalgebraInProof.w.logCard p.1 * dist ((R.suppIntegralIdentity_5 v X Xb).n p.1) L2Point.o =
        ∑ p ∈ R.natDegreeLtOfLeOfLt, subalgebraInProof.w.logCard p * dist ((R.suppIntegralIdentity_5 v X Xb).n p) L2Point.o :=
      R.sumEqN (fun p => subalgebraInProof.w.logCard p * dist ((R.suppIntegralIdentity_5 v X Xb).n p) L2Point.o)
    have e2 : ∑ p ∈ R.suppInProof_2, subalgebraInProof.w.logCard p.1 * dist ((R.suppIntegralIdentity_5 v X Xb).n p.1) L2Point.o =
        ∑ p ∈ R.valuationSubringInProof_42, subalgebraInProof.w.logCard p * dist ((R.suppIntegralIdentity_5 v X Xb).n p) L2Point.o :=
      R.suppEqValuationSubring (fun p => subalgebraInProof.w.logCard p * dist ((R.suppIntegralIdentity_5 v X Xb).n p) L2Point.o)
    have e3Impl : ∑ p ∈ R.logLeFinrank, subalgebraInProof.w.logCard p.1 * dist ((R.suppIntegralIdentity_5 v X Xb).n p.1) L2Point.o =
        ∑ p ∈ R.logLeFinrank, subalgebraInProof.w.logCard p.1 * radius (R.submoduleEqv p.1 p.2 (v p) X Xb) :=
      Finset.sum_congr rfl fun p hp => by
        rw [show (R.suppIntegralIdentity_5 v X Xb).n p.1 = (R.valuationSubringSubalgebra p.1).isUnitIffEval (R.submoduleEqv p.1 p.2 (v p) X Xb) from
          R.submoduleEqvIdentity_2 v X Xb p (R.memFilterLt hp), hDistIdentity_31 p hp]
    have e4 : ∑ p ∈ R.suppInProof_2, subalgebraInProof.w.logCard p.1 * dist ((R.suppIntegralIdentity_5 v X Xb).n p.1) L2Point.o =
        ∑ p ∈ R.suppInProof_2, subalgebraInProof.w.logCard p.1 * radius (R.subalgebraInProof_21 X Xb) :=
      Finset.sum_congr rfl fun p hp => by
        rw [show (R.suppIntegralIdentity_5 v X Xb).n p.1 = (R.valuationSubringSubalgebra p.1).isUnitIffEval (R.subalgebraInProof_21 X Xb) from
          R.subalgebraIdentity_17 v X Xb p (R.qIdentity_16 hp), hMvPolynomialIdentity_8 p.1]
    calc ∑ p ∈ R.natDegreeLtOfLeOfLt ∪ R.valuationSubringInProof_42, subalgebraInProof.w.logCard p * dist ((R.suppIntegralIdentity_5 v X Xb).n p) L2Point.o
        = ∑ p ∈ R.natDegreeLtOfLeOfLt, subalgebraInProof.w.logCard p * dist ((R.suppIntegralIdentity_5 v X Xb).n p) L2Point.o +
          ∑ p ∈ R.valuationSubringInProof_42, subalgebraInProof.w.logCard p * dist ((R.suppIntegralIdentity_5 v X Xb).n p) L2Point.o := Finset.sum_union hD
      _ = _ := congrArg₂ (· + ·) (e1.symm.trans e3Impl) (e2.symm.trans e4)
      _ ≤ W := hpts
  obtain ⟨p₁, p₂, -, hp₂, hD3EqAdd, distInProof_14, ha, hb, hc⟩ := prodMulDistribHprod subalgebraInProof.w.toSubmoduleMaskElimMaskData subalgebraInProof.w.algebraMapInProof subalgebraInProof.w.m0 subalgebraInProof.w.algebraMapInProof_5 R.cp R.valuationSubringSubalgebra
    (R.suppIntegralIdentity_5 v X Xb) (R.suppIntegralIdentity_3 v X Xb) R.natDegreeLtOfLeOfLt R.valuationSubringInProof_42 hD (by rw [hU]; rfl) (by rw [hU]; rfl)
    (fun p hp => R.memFilterIfNegEq v X Xb hp) (fun p hp => R.memFilterIfPosEq v X Xb hp)
    yp submoduleSubfield_4 y2 (R.Z ^ 20) (subalgebraInProof.D + subalgebraInProof.I * subalgebraInProof.h) (subalgebraInProof.h / subalgebraInProof.x) (subalgebraInProof.h / subalgebraInProof.x) δ₀ W
    (one_le_pow₀ hZ1) hyp hyA hy2 polynomialIff_13 polynomialIffSubmoduleSubfield polynomialIff_12 hValueNonneg memComplSingletonIff hPolynomialGtAlgebraMap hUnivIdentity_5
  rw [hMulIdentity_61] at hD3EqAdd distInProof_14 ha hc
  set μ := (LamDenseIsDenseLamData.valuePos_84 (L := L)).choose * subalgebraInProof.w.algebraMapInProof * R.Z ^ 20 *
    Real.log (R.Z ^ 20 * (1 + Θ + W) / δ₀) ^ 2 + 10 with fractionalIdeal_5
  set n := (R.suppIntegralIdentity_5 v X Xb).n with hn
  have hCombIdentity : ∑ p ∈ R.natDegreeLtOfLeOfLt, subalgebraInProof.w.logCard p * ((R.valuationSubringSubalgebra p).b yp (n p) + (R.valuationSubringSubalgebra p).b submoduleSubfield_4 (n p) -
        (R.valuationSubringSubalgebra p).b p₁ (n p)) +
      ∑ p ∈ R.valuationSubringInProof_42, subalgebraInProof.w.logCard p * ((R.valuationSubringSubalgebra p).b yp (n p) + (R.valuationSubringSubalgebra p).b submoduleSubfield_4 (n p) -
        ((R.valuationSubringSubalgebra p).b p₂ (n p) - (R.valuationSubringSubalgebra p).b y2 (n p))) ≤
      subalgebraInProof.D + subalgebraInProof.I * subalgebraInProof.h + subalgebraInProof.h / subalgebraInProof.x + subalgebraInProof.h / subalgebraInProof.x + 2 * μ := by
    rw [Finset.sum_union hD] at ha
    have e1 : ∑ p ∈ R.natDegreeLtOfLeOfLt, subalgebraInProof.w.logCard p * ((R.valuationSubringSubalgebra p).b yp (n p) + (R.valuationSubringSubalgebra p).b submoduleSubfield_4 (n p) -
          (R.valuationSubringSubalgebra p).b p₁ (n p)) =
        ∑ p ∈ R.natDegreeLtOfLeOfLt, subalgebraInProof.w.logCard p * ((R.valuationSubringSubalgebra p).b yp (n p) + (R.valuationSubringSubalgebra p).b submoduleSubfield_4 (n p)) -
          ∑ p ∈ R.natDegreeLtOfLeOfLt, subalgebraInProof.w.logCard p * (R.valuationSubringSubalgebra p).b p₁ (n p) := by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun p _ => by ring
    have e2 : ∑ p ∈ R.valuationSubringInProof_42, subalgebraInProof.w.logCard p * ((R.valuationSubringSubalgebra p).b yp (n p) + (R.valuationSubringSubalgebra p).b submoduleSubfield_4 (n p) -
          ((R.valuationSubringSubalgebra p).b p₂ (n p) - (R.valuationSubringSubalgebra p).b y2 (n p))) =
        ∑ p ∈ R.valuationSubringInProof_42, subalgebraInProof.w.logCard p * ((R.valuationSubringSubalgebra p).b yp (n p) + (R.valuationSubringSubalgebra p).b submoduleSubfield_4 (n p)) -
          ∑ p ∈ R.valuationSubringInProof_42, subalgebraInProof.w.logCard p * (R.valuationSubringSubalgebra p).b p₂ (n p) +
          ∑ p ∈ R.valuationSubringInProof_42, subalgebraInProof.w.logCard p * (R.valuationSubringSubalgebra p).b y2 (n p) := by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun p _ => by ring
    linarith only [ha, hb, hc, e1, e2]
  have hE0 : 0 ≤ 2 * dist yp (R.submoduleZMod_17 X) + 2 * dist submoduleSubfield_4 (R.subalgebraInProof_13 X Xb) + dist p₁ (yp ⊞₂ submoduleSubfield_4) + dist p₂ (p₁ ⊞₂ y2) +
      2 * dist y2 ((subalgebraInProof.x ^ 10).toNNReal • R.NumberFieldLamCondition X Xb) := by positivity
  set E := 2 * dist yp (R.submoduleZMod_17 X) + 2 * dist submoduleSubfield_4 (R.subalgebraInProof_13 X Xb) + dist p₁ (yp ⊞₂ submoduleSubfield_4) + dist p₂ (p₁ ⊞₂ y2) +
      2 * dist y2 ((subalgebraInProof.x ^ 10).toNNReal • R.NumberFieldLamCondition X Xb) with hBallIdentity_2
  have hSumMemSubalgebra : ∑ p ∈ R.logLeFinrank, subalgebraInProof.w.logCard p.1 * ∑ b, (R.L' p).CardZModCondition (R.localResolutionData_3 p.1 p.2 b) -
        3 * (subalgebraInProof.I + 1) * subalgebraInProof.x ^ (-8 : ℝ) * ∑ p ∈ R.natDegreeLtOfLeOfLt, subalgebraInProof.w.logCard p * subalgebraInProof.bMembership p -
        E * ∑ p ∈ R.logLeFinrank, subalgebraInProof.w.logCard p.1 * radius (R.submoduleEqv p.1 p.2 (v p) X Xb) ≤
      ∑ p ∈ R.natDegreeLtOfLeOfLt, subalgebraInProof.w.logCard p * ((R.valuationSubringSubalgebra p).b yp (n p) + (R.valuationSubringSubalgebra p).b submoduleSubfield_4 (n p) -
        (R.valuationSubringSubalgebra p).b p₁ (n p)) := by
    have eA : ∑ p ∈ R.logLeFinrank, subalgebraInProof.w.logCard p.1 * subalgebraInProof.bMembership p.1 = ∑ p ∈ R.natDegreeLtOfLeOfLt, subalgebraInProof.w.logCard p * subalgebraInProof.bMembership p :=
      R.sumEqN (fun p => subalgebraInProof.w.logCard p * subalgebraInProof.bMembership p)
    have eT : ∑ p ∈ R.logLeFinrank, subalgebraInProof.w.logCard p.1 * ((R.valuationSubringSubalgebra p.1).b yp (n p.1) + (R.valuationSubringSubalgebra p.1).b submoduleSubfield_4 (n p.1) -
          (R.valuationSubringSubalgebra p.1).b p₁ (n p.1)) =
        ∑ p ∈ R.natDegreeLtOfLeOfLt, subalgebraInProof.w.logCard p * ((R.valuationSubringSubalgebra p).b yp (n p) + (R.valuationSubringSubalgebra p).b submoduleSubfield_4 (n p) -
          (R.valuationSubringSubalgebra p).b p₁ (n p)) :=
      R.sumEqN (fun p => subalgebraInProof.w.logCard p * ((R.valuationSubringSubalgebra p).b yp (n p) + (R.valuationSubringSubalgebra p).b submoduleSubfield_4 (n p) - (R.valuationSubringSubalgebra p).b p₁ (n p)))
    have s1 : ∑ p ∈ R.logLeFinrank, (subalgebraInProof.w.logCard p.1 * ∑ b, (R.L' p).CardZModCondition (R.localResolutionData_3 p.1 p.2 b) -
          3 * (subalgebraInProof.I + 1) * subalgebraInProof.x ^ (-8 : ℝ) * (subalgebraInProof.w.logCard p.1 * subalgebraInProof.bMembership p.1) -
          E * (subalgebraInProof.w.logCard p.1 * radius (R.submoduleEqv p.1 p.2 (v p) X Xb))) =
        ∑ p ∈ R.logLeFinrank, subalgebraInProof.w.logCard p.1 * ∑ b, (R.L' p).CardZModCondition (R.localResolutionData_3 p.1 p.2 b) -
          3 * (subalgebraInProof.I + 1) * subalgebraInProof.x ^ (-8 : ℝ) * ∑ p ∈ R.natDegreeLtOfLeOfLt, subalgebraInProof.w.logCard p * subalgebraInProof.bMembership p -
          E * ∑ p ∈ R.logLeFinrank, subalgebraInProof.w.logCard p.1 * radius (R.submoduleEqv p.1 p.2 (v p) X Xb) := by
      rw [← eA]
      simp only [Finset.sum_sub_distrib, Finset.mul_sum]
    suffices hs : ∑ p ∈ R.logLeFinrank, (subalgebraInProof.w.logCard p.1 * ∑ b, (R.L' p).CardZModCondition (R.localResolutionData_3 p.1 p.2 b) -
          3 * (subalgebraInProof.I + 1) * subalgebraInProof.x ^ (-8 : ℝ) * (subalgebraInProof.w.logCard p.1 * subalgebraInProof.bMembership p.1) -
          E * (subalgebraInProof.w.logCard p.1 * radius (R.submoduleEqv p.1 p.2 (v p) X Xb))) ≤
        ∑ p ∈ R.logLeFinrank, subalgebraInProof.w.logCard p.1 * ((R.valuationSubringSubalgebra p.1).b yp (n p.1) + (R.valuationSubringSubalgebra p.1).b submoduleSubfield_4 (n p.1) -
          (R.valuationSubringSubalgebra p.1).b p₁ (n p.1)) by linarith only [hs, s1, eT]
    refine Finset.sum_le_sum fun p hp => ?_
    have hnp : n p.1 = (R.valuationSubringSubalgebra p.1).isUnitIffEval (R.submoduleEqv p.1 p.2 (v p) X Xb) := R.submoduleEqvIdentity_2 v X Xb p (R.memFilterLt hp)
    rw [hnp]
    have hvol : (R.valuationSubringSubalgebra p.1).integralIdentity ((R.valuationSubringSubalgebra p.1).isUnitIffEval (R.submoduleEqv p.1 p.2 (v p) X Xb)) = 0 :=
      ((R.valuationSubringSubalgebra p.1).surjectiveIffValuation.integralIdentityIdentity _ (R.subalgebraInProof_21 X Xb)).2.1
    have hpc := AbsNonposIffToExtTheory.distLeSubmoduleSubfield (R.valuationSubringSubalgebra p.1) (yp := yp) (yh := R.submoduleZMod_17 X) (submoduleSubfield_4 := submoduleSubfield_4) (fa := R.subalgebraInProof_13 X Xb)
      (p₁ := p₁) hvol
    rw [hDistIdentity_31 p hp] at hpc
    obtain ⟨hc1, hc2Impl⟩ := hcc p hp
    have hg := hgcImpl p hp
    rw [Finset.sum_add_distrib] at hg
    have hn0Impl := valueNonneg (R.submoduleEqv p.1 p.2 (v p) X Xb)
    have detFinThree_13 : (2 * dist yp (R.submoduleZMod_17 X) + 2 * dist submoduleSubfield_4 (R.subalgebraInProof_13 X Xb) + dist p₁ (yp ⊞₂ submoduleSubfield_4)) *
        radius (R.submoduleEqv p.1 p.2 (v p) X Xb) ≤ E * radius (R.submoduleEqv p.1 p.2 (v p) X Xb) := by
      refine mul_le_mul_of_nonneg_right ?_ hn0Impl
      rw [hBallIdentity_2]
      linarith only [dist_nonneg (x := p₂) (y := p₁ ⊞₂ y2), dist_nonneg (x := y2) (y := (subalgebraInProof.x ^ 10).toNNReal • R.NumberFieldLamCondition X Xb)]
    have inner : ∑ b, (R.L' p).CardZModCondition (R.localResolutionData_3 p.1 p.2 b) - 3 * (subalgebraInProof.I + 1) * subalgebraInProof.x ^ (-8 : ℝ) * subalgebraInProof.bMembership p.1 -
        E * radius (R.submoduleEqv p.1 p.2 (v p) X Xb) ≤
        (R.valuationSubringSubalgebra p.1).b yp ((R.valuationSubringSubalgebra p.1).isUnitIffEval (R.submoduleEqv p.1 p.2 (v p) X Xb)) +
          (R.valuationSubringSubalgebra p.1).b submoduleSubfield_4 ((R.valuationSubringSubalgebra p.1).isUnitIffEval (R.submoduleEqv p.1 p.2 (v p) X Xb)) -
          (R.valuationSubringSubalgebra p.1).b p₁ ((R.valuationSubringSubalgebra p.1).isUnitIffEval (R.submoduleEqv p.1 p.2 (v p) X Xb)) := by
      linarith only [hg, hc1, hc2Impl, hpc, detFinThree_13]
    linarith [mul_le_mul_of_nonneg_left inner (hwt p.1)]
  set G := ∑ ν : Fin subalgebraInProof.N, (R.r' * subalgebraInProof.a₀ * rexpInProof (Real.log subalgebraInProof.x) (R.S (.inl ν)) -
      subalgebraInProof.a₀ / 2 * ∑ τ, ∫ u in (0 : ℝ)..Real.log subalgebraInProof.x, R.S (.inl ν) τ u ^ 2 * Real.exp (-u)) with hGdef
  set scInProof_12 := subalgebraInProof.I * subalgebraInProof.a₀ * subalgebraInProof.x ^ (-8 : ℝ) + subalgebraInProof.spanInsert_2 * subalgebraInProof.x ^ (-8 : ℝ) + subalgebraInProof.spanInsert_2 * (subalgebraInProof.I * subalgebraInProof.x ^ (-9 : ℝ)) +
      subalgebraInProof.spanInsert_2 * (subalgebraInProof.I * subalgebraInProof.x ^ 4 * (subalgebraInProof.x ^ 10)⁻¹ / 2) with univErase_21
  have hSubalgebraEqUnfold_3 : 0 ≤ subalgebraInProof.spanInsert_2 := mul_nonneg (by positivity) hSubalgebraEqMulNonneg_2
  have ht : ((subalgebraInProof.spanInsert_2.toNNReal : ℝ≥0) : ℝ) = subalgebraInProof.spanInsert_2 := Real.coe_toNNReal _ hSubalgebraEqUnfold_3
  have hPowLeS_5 : 0 < subalgebraInProof.x ^ 10 := pow_pos hx0 10
  have continuousInProof_99 : (((subalgebraInProof.x ^ 10).toNNReal : ℝ≥0) : ℝ) = subalgebraInProof.x ^ 10 := Real.coe_toNNReal _ hPowLeS_5.le
  have hρ : 0 < (subalgebraInProof.x ^ 10).toNNReal := Real.toNNReal_pos.2 hPowLeS_5
  have hnq : radius (R.submoduleZMod_17 X ⊞₂ R.subalgebraInProof_13 X Xb) ^ 2 / (2 * subalgebraInProof.x ^ 10) ≤ subalgebraInProof.I * subalgebraInProof.x ^ 4 * (subalgebraInProof.x ^ 10)⁻¹ / 2 := by
    calc _ ≤ subalgebraInProof.I * subalgebraInProof.x ^ 4 / (2 * subalgebraInProof.x ^ 10) := div_le_div_of_nonneg_right hn1 (by positivity)
      _ = _ := by ring
  have hip : subalgebraInProof.spanInsert_2 * (conePairing (R.submoduleZMod_17 X ⊞₂ R.subalgebraInProof_13 X Xb) (R.NumberFieldLamCondition X Xb) + radius (R.submoduleZMod_17 X ⊞₂ R.subalgebraInProof_13 X Xb) ^ 2 / (2 * subalgebraInProof.x ^ 10)) ≤
      subalgebraInProof.spanInsert_2 * (R.cardSubalgebra + subalgebraInProof.I * subalgebraInProof.x ^ (-9 : ℝ) + subalgebraInProof.I * subalgebraInProof.x ^ 4 * (subalgebraInProof.x ^ 10)⁻¹ / 2) :=
    mul_le_mul_of_nonneg_left (by linarith only [submoduleZMod_126, hnq]) hSubalgebraEqUnfold_3
  have hNLeQ : radius (R.subalgebraInProof_21 X Xb) = subalgebraInProof.spanInsert_2 * radius (R.NumberFieldLamCondition X Xb) := by rw [hCastRingHomEqMvPolynomial, valuationIdentity_3, ht]
  have hLogBound_97 : Real.log Q * (G - scInProof_12) - E * ∑ p ∈ R.suppInProof_2, subalgebraInProof.w.logCard p.1 * radius (R.subalgebraInProof_21 X Xb) ≤
      ∑ p ∈ R.valuationSubringInProof_42, subalgebraInProof.w.logCard p * ((R.valuationSubringSubalgebra p).b yp (n p) + (R.valuationSubringSubalgebra p).b submoduleSubfield_4 (n p) -
        ((R.valuationSubringSubalgebra p).b p₂ (n p) - (R.valuationSubringSubalgebra p).b y2 (n p))) := by
    have eW : ∑ p ∈ R.suppInProof_2, subalgebraInProof.w.logCard p.1 = Real.log Q := (R.suppEqValuationSubring fun p => subalgebraInProof.w.logCard p).trans hSubalgebraEqLog
    have eT : ∑ p ∈ R.suppInProof_2, subalgebraInProof.w.logCard p.1 * ((R.valuationSubringSubalgebra p.1).b yp (n p.1) + (R.valuationSubringSubalgebra p.1).b submoduleSubfield_4 (n p.1) -
          ((R.valuationSubringSubalgebra p.1).b p₂ (n p.1) - (R.valuationSubringSubalgebra p.1).b y2 (n p.1))) =
        ∑ p ∈ R.valuationSubringInProof_42, subalgebraInProof.w.logCard p * ((R.valuationSubringSubalgebra p).b yp (n p) + (R.valuationSubringSubalgebra p).b submoduleSubfield_4 (n p) -
          ((R.valuationSubringSubalgebra p).b p₂ (n p) - (R.valuationSubringSubalgebra p).b y2 (n p))) :=
      R.suppEqValuationSubring (fun p => subalgebraInProof.w.logCard p * ((R.valuationSubringSubalgebra p).b yp (n p) + (R.valuationSubringSubalgebra p).b submoduleSubfield_4 (n p) -
        ((R.valuationSubringSubalgebra p).b p₂ (n p) - (R.valuationSubringSubalgebra p).b y2 (n p))))
    have s1 : ∑ p ∈ R.suppInProof_2, (subalgebraInProof.w.logCard p.1 * (G - scInProof_12) - E * (subalgebraInProof.w.logCard p.1 * radius (R.subalgebraInProof_21 X Xb))) =
        Real.log Q * (G - scInProof_12) - E * ∑ p ∈ R.suppInProof_2, subalgebraInProof.w.logCard p.1 * radius (R.subalgebraInProof_21 X Xb) := by
      rw [← eW]
      simp only [Finset.sum_sub_distrib, Finset.sum_mul, Finset.mul_sum]
    suffices hs : ∑ p ∈ R.suppInProof_2, (subalgebraInProof.w.logCard p.1 * (G - scInProof_12) - E * (subalgebraInProof.w.logCard p.1 * radius (R.subalgebraInProof_21 X Xb))) ≤
        ∑ p ∈ R.suppInProof_2, subalgebraInProof.w.logCard p.1 * ((R.valuationSubringSubalgebra p.1).b yp (n p.1) + (R.valuationSubringSubalgebra p.1).b submoduleSubfield_4 (n p.1) -
          ((R.valuationSubringSubalgebra p.1).b p₂ (n p.1) - (R.valuationSubringSubalgebra p.1).b y2 (n p.1))) by linarith only [hs, s1, eT]
    refine Finset.sum_le_sum fun p hp => ?_
    have hnp : n p.1 = (R.valuationSubringSubalgebra p.1).isUnitIffEval (R.subalgebraInProof_21 X Xb) := R.subalgebraIdentity_17 v X Xb p (R.qIdentity_16 hp)
    rw [hnp, hNLeQ]
    have hg := hgq p hp
    have hc := hcqImpl p hp
    have hpq := AbsNonposIffToExtTheory.matrixLeSubmoduleSubfield (R.valuationSubringSubalgebra p.1) (yp := yp) (yh := R.submoduleZMod_17 X) (submoduleSubfield_4 := submoduleSubfield_4) (fa := R.subalgebraInProof_13 X Xb)
      (F := R.NumberFieldLamCondition X Xb) (p₁ := p₁) (p₂ := p₂) (y₂ := y2) subalgebraInProof.spanInsert_2.toNNReal (subalgebraInProof.x ^ 10).toNNReal hρ hm1 hm2Impl hMBound hp₂
    rw [← hBallIdentity_2, ht, continuousInProof_99, ← hCastRingHomEqMvPolynomial] at hpq
    have inner : G - scInProof_12 - E * (subalgebraInProof.spanInsert_2 * radius (R.NumberFieldLamCondition X Xb)) ≤
        (R.valuationSubringSubalgebra p.1).b yp ((R.valuationSubringSubalgebra p.1).isUnitIffEval (R.subalgebraInProof_21 X Xb)) + (R.valuationSubringSubalgebra p.1).b submoduleSubfield_4 ((R.valuationSubringSubalgebra p.1).isUnitIffEval (R.subalgebraInProof_21 X Xb)) -
          ((R.valuationSubringSubalgebra p.1).b p₂ ((R.valuationSubringSubalgebra p.1).isUnitIffEval (R.subalgebraInProof_21 X Xb)) - (R.valuationSubringSubalgebra p.1).b y2 ((R.valuationSubringSubalgebra p.1).isUnitIffEval (R.subalgebraInProof_21 X Xb))) := by
      linarith only [hg, hc, hpq, hip, univErase_21]
    linarith [mul_le_mul_of_nonneg_left inner (hwt p.1)]
  have hSubalgebraEqPowNonneg : subalgebraInProof.x ^ (-8 : ℝ) = (subalgebraInProof.x ^ 8)⁻¹ := by
    rw [Real.rpow_neg hx0.le, show (8 : ℝ) = ((8 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hPowLeX : subalgebraInProof.x ^ (-9 : ℝ) = (subalgebraInProof.x ^ 9)⁻¹ := by
    rw [Real.rpow_neg hx0.le, show (9 : ℝ) = ((9 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hPowEqLeTrans_31 : subalgebraInProof.x ^ (-11 : ℝ) = (subalgebraInProof.x ^ 11)⁻¹ := by
    rw [Real.rpow_neg hx0.le, show (11 : ℝ) = ((11 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hSupp_10 := MulSelfSqrtDivEqDivIffTheory.powLeOne_8 hx1 (show 1 ≤ 8 by norm_num)
  have hSupp_11 := MulSelfSqrtDivEqDivIffTheory.powLeOne_8 hx1 (show 3 ≤ 8 by norm_num)
  have hSupp_13 := MulSelfSqrtDivEqDivIffTheory.powLeOne_8 hx1 (show 3 ≤ 9 by norm_num)
  have hSupp_12 := MulSelfSqrtDivEqDivIffTheory.powLeOne_8 hx1 (show 7 ≤ 10 by norm_num)
  have hSupp_5 := MulSelfSqrtDivEqDivIffTheory.powLeOne_8 hx1 (show 8 ≤ 11 by norm_num)
  have hSubalgebraEqMulLeMulOfNonnegRight : subalgebraInProof.h ≤ subalgebraInProof.I * subalgebraInProof.h := by linarith only [mul_le_mul_of_nonneg_right hI h0]
  have hSubalgebraBound_9 : 3 * (subalgebraInProof.I + 1) * subalgebraInProof.x ^ (-8 : ℝ) * ∑ p ∈ R.natDegreeLtOfLeOfLt, subalgebraInProof.w.logCard p * subalgebraInProof.bMembership p ≤
      6 * subalgebraInProof.I * subalgebraInProof.h := by
    rw [hSubalgebraEqPowNonneg]
    have hA : ∑ p ∈ R.natDegreeLtOfLeOfLt, subalgebraInProof.w.logCard p * subalgebraInProof.bMembership p ≤ subalgebraInProof.h * subalgebraInProof.x ^ 3 := by
      rw [ha₀] at hbEq; linarith only [hbEq]
    have h8Impl : 0 ≤ (subalgebraInProof.x ^ 8)⁻¹ := inv_nonneg.2 (pow_nonneg hx0.le 8)
    have hy : (subalgebraInProof.x ^ 8)⁻¹ * ∑ p ∈ R.natDegreeLtOfLeOfLt, subalgebraInProof.w.logCard p * subalgebraInProof.bMembership p ≤ subalgebraInProof.h := by
      linarith only [mul_le_mul_of_nonneg_left hA h8Impl, mul_le_mul_of_nonneg_left hSupp_11 h0]
    linarith only [mul_le_mul_of_nonneg_left hy (by linarith only [hI] : (0 : ℝ) ≤ 3 * (subalgebraInProof.I + 1)),
      mul_le_mul_of_nonneg_right hI h0]
  have hSubalgebraEqBy_3 : scInProof_12 ≤ 6 * subalgebraInProof.I * subalgebraInProof.h := by
    rw [univErase_21, hSubalgebraEqPowNonneg, hPowLeX]
    unfold QuantitativeNeZeroStartScData.spanInsert_2
    rw [ha₀]
    linarith only [hSubalgebraEqMulLeMulOfNonnegRight, mul_le_mul_of_nonneg_left hSupp_10 hCardNePowNeZero, mul_le_mul_of_nonneg_left hSupp_11 h0,
      mul_le_mul_of_nonneg_left hSupp_13 hCardNePowNeZero, mul_le_mul_of_nonneg_left hSupp_12 hCardNePowNeZero]
  have hsIImpl : Real.sqrt subalgebraInProof.I * Real.sqrt subalgebraInProof.I = subalgebraInProof.I := Real.mul_self_sqrt (by linarith)
  have hSqrtEqBy_26 : Real.sqrt subalgebraInProof.I ≤ subalgebraInProof.I := by
    have : 1 ≤ Real.sqrt subalgebraInProof.I := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hI
    nlinarith only [this, hsIImpl]
  have hSqrtEqBy_28 : Real.sqrt subalgebraInProof.x ≤ subalgebraInProof.x := by
    have : 1 ≤ Real.sqrt subalgebraInProof.x := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hx1
    nlinarith only [this, Real.mul_self_sqrt hx0.le]
  have hLogLeLx : Real.log subalgebraInProof.x ≤ subalgebraInProof.x := by linarith only [Real.log_le_sub_one_of_pos hx0]
  have hLogEqLogNonneg_20 : 0 ≤ Real.log subalgebraInProof.x := Real.log_nonneg hx1
  have hSubalgebraEqInvNonneg : 0 ≤ (subalgebraInProof.x ^ 11)⁻¹ := inv_nonneg.2 (pow_nonneg hx0.le 11)
  have hd1Impl : dist yp (R.submoduleZMod_17 X) * W ≤ subalgebraInProof.I * subalgebraInProof.h := by
    have e : dist yp (R.submoduleZMod_17 X) ≤ (subalgebraInProof.x ^ 11)⁻¹ * (subalgebraInProof.x * Real.sqrt subalgebraInProof.I) * subalgebraInProof.x := by
      refine distSubmoduleZMod.trans ?_
      rw [hPowEqLeTrans_31, Real.sqrt_mul hx0.le]
      exact mul_le_mul (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hSqrtEqBy_28 (Real.sqrt_nonneg _)) hSubalgebraEqInvNonneg)
        hLogLeLx hLogEqLogNonneg_20 (mul_nonneg hSubalgebraEqInvNonneg (mul_nonneg hx0.le (Real.sqrt_nonneg _)))
    calc dist yp (R.submoduleZMod_17 X) * W ≤ (subalgebraInProof.x ^ 11)⁻¹ * (subalgebraInProof.x * Real.sqrt subalgebraInProof.I) * subalgebraInProof.x * W :=
          mul_le_mul_of_nonneg_right e hPolynomialGtAlgebraMap
      _ = subalgebraInProof.h * (Real.sqrt subalgebraInProof.I * Real.sqrt subalgebraInProof.I) * (subalgebraInProof.x ^ 8 * (subalgebraInProof.x ^ 11)⁻¹) := by rw [hWdef, ha₀]; ring
      _ ≤ subalgebraInProof.h * subalgebraInProof.I * 1 := by rw [hsIImpl]; exact mul_le_mul_of_nonneg_left hSupp_5 (mul_nonneg h0 (by linarith only [hI]))
      _ = subalgebraInProof.I * subalgebraInProof.h := by ring
  have hTi : (R.sc'.T)⁻¹ ≤ (subalgebraInProof.x ^ 6)⁻¹ := inv_anti₀ (pow_pos hx0 6) hT
  have hDistEqBy_37 : (dist submoduleSubfield_4 (R.subalgebraInProof_13 X Xb) + dist y2 ((subalgebraInProof.x ^ 10).toNNReal • R.NumberFieldLamCondition X Xb)) * W ≤ 2 * (subalgebraInProof.I * subalgebraInProof.h) := by
    calc _ ≤ (2 * (subalgebraInProof.x ^ 6)⁻¹) * W := mul_le_mul_of_nonneg_right (by linarith only [distSubmoduleSubfield, distSubalgebra, hTi]) hPolynomialGtAlgebraMap
      _ = 2 * subalgebraInProof.h * Real.sqrt subalgebraInProof.I * (subalgebraInProof.x ^ 6 * (subalgebraInProof.x ^ 6)⁻¹) := by rw [hWdef, ha₀]; ring
      _ = 2 * subalgebraInProof.h * Real.sqrt subalgebraInProof.I := by rw [mul_inv_cancel₀ (pow_ne_zero 6 hx0.ne'), mul_one]
      _ ≤ 2 * (subalgebraInProof.I * subalgebraInProof.h) := by linarith only [mul_le_mul_of_nonneg_left hSqrtEqBy_26 h0]
  have hDistEqBy_45 : (dist p₁ (yp ⊞₂ submoduleSubfield_4) + dist p₂ (p₁ ⊞₂ y2)) * W ≤ 16 * (subalgebraInProof.I * subalgebraInProof.h) := by
    have hr : δ₀ / (1 + Θ + W) * W ≤ δ₀ := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith only [hOneStrictBound_2, hPolynomialGtAlgebraMap])]
      linarith only [mul_nonneg hValueNonneg.le hOneStrictBound_2.le]
    have hδ1 : δ₀ ≤ 1 := by
      rw [hAddIdentity_8]
      exact inv_le_one_of_one_le₀ (by linarith only [hx1, mul_nonneg hx0.le hΘ])
    calc _ ≤ (16 * (δ₀ / (1 + Θ + W))) * W := mul_le_mul_of_nonneg_right (by linarith only [hD3EqAdd, distInProof_14]) hPolynomialGtAlgebraMap
      _ ≤ 16 * 1 := by linarith only [hr, hδ1]
      _ ≤ 16 * (subalgebraInProof.I * subalgebraInProof.h) := by linarith only [mul_le_mul hI hh zero_le_one (by linarith only [hI] : (0 : ℝ) ≤ subalgebraInProof.I)]
  have hSumMemSubalgebra_2 : E * ∑ p ∈ R.logLeFinrank, subalgebraInProof.w.logCard p.1 * radius (R.submoduleEqv p.1 p.2 (v p) X Xb) +
      E * ∑ p ∈ R.suppInProof_2, subalgebraInProof.w.logCard p.1 * radius (R.subalgebraInProof_21 X Xb) ≤ 22 * subalgebraInProof.I * subalgebraInProof.h := by
    have hIndepGt_3 := mul_le_mul_of_nonneg_left hpts hE0
    have hMulEqDist : E * W = 2 * (dist yp (R.submoduleZMod_17 X) * W) +
        2 * ((dist submoduleSubfield_4 (R.subalgebraInProof_13 X Xb) + dist y2 ((subalgebraInProof.x ^ 10).toNNReal • R.NumberFieldLamCondition X Xb)) * W) +
        (dist p₁ (yp ⊞₂ submoduleSubfield_4) + dist p₂ (p₁ ⊞₂ y2)) * W := by rw [hBallIdentity_2]; ring
    linarith only [hIndepGt_3, hMulEqDist, hd1Impl, hDistEqBy_37, hDistEqBy_45]
  have hG : G = R.r' * subalgebraInProof.a₀ * ∑ b, rexpInProof (Real.log subalgebraInProof.x) (subalgebraInProof.repEqZero b) -
      subalgebraInProof.a₀ / 2 * ∑ ν : Fin subalgebraInProof.N, ∑ τ, ∫ u in (0 : ℝ)..Real.log subalgebraInProof.x, R.S (.inl ν) τ u ^ 2 * Real.exp (-u) := by
    simp only [hGdef, Finset.sum_sub_distrib, ← Finset.mul_sum, hem]
  have hfin := MulSelfSqrtDivEqDivIffTheory.valDual hh hI logInProof_156.le hx ha₀ hμ hCombIdentity hSumMemSubalgebra hLogBound_97 hSubalgebraBound_9 hSubalgebraEqBy_3 hSumMemSubalgebra_2
  rw [hG] at hfin
  linarith only [hfin]

end IPosSumUnionTheory

end ArtinLSeries
