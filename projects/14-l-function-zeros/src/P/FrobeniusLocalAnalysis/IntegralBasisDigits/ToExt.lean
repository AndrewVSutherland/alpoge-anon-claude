module

public import P.GaloisResidueFamilies.DepthFamilyConstruction.Depth
public import P.GaloisReductionEstimates.RationalPointHeights.ToExtLen
public import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.ExactModel
public import P.Framework.SubmoduleSystems.CAT0Geometry.TendstoLimUnderEqGe2
public import P.GaloisResidueFamilies.DepthFamilyDistances.ZModLePow
public import P.GaloisResidueFamilies.RationalApproximationBounds.DistLeCard2
public import P.ResidueConePoints.PrimewiseSpans.DistEqCone
public import P.RationalPointApproximation.StepIntegrals.PowLeDist
public import P.GaloisPrimeEstimates.ModulusChanges.DistLeSc

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinLSeries.QuantitativeNeZeroSubmoduleDepthData
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ZeroFreeHalfPlane ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : ZeroFreeHalfPlane.Field.QuantitativeImpl.PairMemDomUpperData L} {sc : UltrafilterTendstoAtTopRepData} {c : ℕ} {B : ℝ}
  (R : QuantitativeNeZeroSubmoduleDepthData w sc c B)

theorem powLeExp_46 {u : ℝ} (hu : 3 ≤ u) :
    u ^ 4 * (2 * (⌈u⌉₊ : ℝ) * u / u ^ 4) ^ ⌈u⌉₊ ≤ (Real.exp (-u) * u ^ 6) ^ 2 := by
  set k := ⌈u⌉₊ with hk
  have hu0 : 0 < u := by linarith
  have hku : u ≤ k := Nat.le_ceil u
  have hk1Impl : (k : ℝ) < u + 1 := Nat.ceil_lt_add_one hu0.le
  have he2Impl : Real.exp 2 ≤ 7.39 := by
    have h1 := Real.exp_one_lt_d9
    have h2 : Real.exp 2 = Real.exp 1 ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
    rw [h2]
    nlinarith [Real.exp_pos 1]
  have hE2Nonneg_2 := Real.exp_pos 2
  set v := 2 * (k : ℝ) * u / u ^ 4 * Real.exp 2 with hvImpl
  have hv0Impl : 0 ≤ v := by positivity
  have hvu : v * u ^ 2 = 2 * k * Real.exp 2 / u := by
    rw [hvImpl]
    field_simp
  have hPowEqPowPos_17 : v * u ^ 2 ≤ 20 := by
    rw [hvu, div_le_iff₀ hu0]
    nlinarith
  have hsplit : 2 * (k : ℝ) * u / u ^ 4 = v * Real.exp (-2) := by
    rw [hvImpl, mul_assoc (2 * (k : ℝ) * u / u ^ 4), ← Real.exp_add]
    norm_num
  have zMod_270 : v ^ k ≤ u ^ 8 := by
    by_cases memComplSingletonIff : 20 ≤ u ^ 2
    · have hv1 : v ≤ 1 := by nlinarith
      exact (pow_le_one₀ hv0Impl hv1).trans (one_le_pow₀ (by linarith))
    · push_neg at memComplSingletonIff
      have hPowEqLeSelfPow_12 : u ≤ 5 := by nlinarith
      have hMulEqMulLeMul : k ≤ 5 := Nat.ceil_le.2 (by exact_mod_cast hPowEqLeSelfPow_12)
      have h9Impl : 0 ≤ u ^ 2 - 9 := by nlinarith
      have hValuationIdentity_18 : v ≤ u := by nlinarith [mul_nonneg hv0Impl h9Impl]
      exact (pow_le_pow_left₀ hv0Impl hValuationIdentity_18 k).trans (pow_le_pow_right₀ (by linarith) (by omega))
  have hExpEqBy_13 : Real.exp (-2) ^ k ≤ Real.exp (-2 * u) := by
    rw [← Real.exp_nat_mul]
    exact Real.exp_le_exp.2 (by nlinarith)
  have hrhs : (Real.exp (-u) * u ^ 6) ^ 2 = Real.exp (-2 * u) * u ^ 12 := by
    rw [mul_pow, ← Real.exp_nat_mul]
    ring_nf
  rw [hsplit, mul_pow, hrhs]
  have hPowEqPowNonneg_14 : 0 ≤ v ^ k := pow_nonneg hv0Impl k
  have he0 : 0 ≤ Real.exp (-2) ^ k := pow_nonneg (Real.exp_pos _).le k
  have hPowIdentity_10 : 0 ≤ u ^ 4 := by positivity
  calc u ^ 4 * (v ^ k * Real.exp (-2) ^ k) ≤ u ^ 4 * (u ^ 8 * Real.exp (-2 * u)) := by gcongr
    _ = Real.exp (-2 * u) * u ^ 12 := by ring

theorem toExtExp {m q : ℕ} [NeZero q] {a : MeasurableBddAboveCarrier L} (hc : 1 ≤ c) (ha : lamInProof w sc c B m a) (hq : IntegralIdentityLogCondition w sc m q)
    {X : MixedSampleSpace → expIdentity w.D q} (hX : IsUniformLocal X) (hm : (Fintype.card w.D : ℝ) * m * Real.log sc.Y ≤ sc.T ^ (1 / 4 : ℝ))
    (hc2Impl : 2 ≤ c) :
    subringPadicAlgCl w.toExt (√sc.T) ((sc.e + Real.exp (-(sc.T ^ (1 / 4 : ℝ)))) * sc.T ^ 2) (R.fractionRingAlgebraMap a q X) := by
  classical
  have hT := sc.tEqLeSelfPowLe
  have hT0Impl : 0 < sc.T := by linarith
  have he0 := sc.valuePos
  set u : ℝ := sc.T ^ (1 / 4 : ℝ) with hu
  have hu0 : 0 ≤ u := Real.rpow_nonneg hT0Impl.le _
  have hPowIdentity_10 : u ^ 4 = sc.T := by
    rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul hT0Impl.le]
    norm_num
  have hu3 : 3 ≤ u := by
    by_contra hlt
    push_neg at hlt
    have h2 : u ^ 2 < 9 := by nlinarith
    have h4 : u ^ 4 < 81 := by nlinarith [sq_nonneg u]
    linarith
  obtain ⟨-, hIn, hn⟩ := ToListSingletonFoldrNilTheory.algebraMapMapRingHom ha
  obtain ⟨-, -, hDepGtIdentity⟩ := ToListSingletonFoldrNilTheory.depthGtSubmodule R ha hq hX
  obtain ⟨P, hP, hQ⟩ := TotalDegreeRegularCondition.EvalGtNcardCondition.exists _ hDepGtIdentity (by norm_num)
  rw [hn] at hQ
  have hSp : P ∈ w.submoduleAddSubmonoid := hIn hP
  have h7 : 7 ≤ (P : ℕ) := sc.ω.naturalInProof P hP
  obtain ⟨E, hE⟩ := ToListSingletonFoldrNilTheory.zModLePow_3 hc ha hq hX P hP
  have squarefreeInProof_10 : IsUniformLocal (fun o i => E i o) := by convert hE.1
  have hd : dist (w.polynomialIdentity P (R.fractionRingAlgebraMap a q X)) (w.derivationInProof.lNeCard P m (fun i : Unit × (L ≃ₐ[ℚ] L) => a i.2) E) ≤ sc.e :=
    hQ E (ZeroFreeHalfPlane.Field.QuantitativeImpl.ScHYTheory.scCondition w hE (show sc.τ / 4 ≤ sc.τ by linarith [sc.valuePos_2]))
  obtain ⟨-, -, g, -, -, hdiscInProof_2⟩ := id ha
  have hst : ∀ i : Unit × (L ≃ₐ[ℚ] L), MeasurableCondition m (a i.2) := fun i => (hdiscInProof_2 i.2).1
  have hnm := w.derivationInProof.sqrtBound_2 P h7 hst (ϱ := 1) (fun i μ _ => (hdiscInProof_2 i.2).2.2 0 μ) squarefreeInProof_10
  have hcard : (Fintype.card (Unit × (L ≃ₐ[ℚ] L)) : ℝ) ≤ Fintype.card w.D := by
    have h := HnnCastHomApplyTheory.imageLeCard (w := w)
    rw [Finset.card_univ] at h
    rw [Fintype.card_prod, Fintype.card_unit, one_mul]
    exact_mod_cast h
  have hP1 : (1 : ℝ) ≤ ((P : ℕ) : ℝ) := by exact_mod_cast P.prop.one_lt.le
  have hLogEqLogNonneg_15 : 0 ≤ Real.log ((P : ℕ) : ℝ) := Real.log_nonneg hP1
  have hLogLeS : Real.log ((P : ℕ) : ℝ) ≤ Real.log sc.Y := Real.log_le_log (by linarith) (sc.existsComputableEffectiveCase P hP).2
  have hsq : (Fintype.card (Unit × (L ≃ₐ[ℚ] L)) : ℝ) * m * Real.log ((P : ℕ) : ℝ) ≤ u :=
    le_trans (mul_le_mul (mul_le_mul_of_nonneg_right hcard (Nat.cast_nonneg m)) hLogLeS hLogEqLogNonneg_15 (by positivity)) hm
  have hσ : radius (w.derivationInProof.lNeCard P m (fun i : Unit × (L ≃ₐ[ℚ] L) => a i.2) E) ≤ √u := by
    refine hnm.trans ?_
    rw [NNReal.coe_one, one_mul]
    exact Real.sqrt_le_sqrt hsq
  have hsub : IntegrableDoubleFactorialCondition (w.derivationInProof.lNeCard P m (fun i : Unit × (L ≃ₐ[ℚ] L) => a i.2) E) := by
    rw [w.derivationInProof.coreIdentity_9 P h7]
    exact ZeroFreeHalfPlane.Field.QuantitativeImpl.isRatInProof_10 _ fun k => Cone.integrableLeDoubleFactorial (w.derivationInProof.sys P h7) hst squarefreeInProof_10 k
  set x := w.derivationInProof.lNeCard P m (fun i : Unit × (L ≃ₐ[ℚ] L) => a i.2) E with hx
  set a0 : ℝ≥0 := ⟨√sc.T, Real.sqrt_nonneg _⟩ with sqrtNonneg_2
  have completionEqZero : (a0 : ℝ) = √sc.T := rfl
  have ha0 : 0 < a0 := by
    rw [← NNReal.coe_pos, completionEqZero]
    exact Real.sqrt_pos.2 hT0Impl
  have hk1Impl : 1 ≤ ⌈u⌉₊ := Nat.lt_ceil.2 (by norm_num; linarith)
  have h1 := hsub.distIdentity_15 hσ ha0 hk1Impl
  rw [completionEqZero, Real.sq_sqrt hT0Impl.le, Real.sq_sqrt hu0, ← hPowIdentity_10] at h1
  have h2 := h1.trans (powLeExp_46 hu3)
  have hc0 : 0 ≤ Real.exp (-u) * u ^ 6 := by positivity
  have htail : dist x (x.truncate a0) ≤ Real.exp (-u) * u ^ 6 := by
    nlinarith [dist_nonneg (x := x) (y := x.truncate a0)]
  set y := R.fractionRingAlgebraMap a q X with hy
  have hPowEqMatrix : dist y (y.truncate a0) = dist (w.polynomialIdentity P y) ((w.polynomialIdentity P y).truncate a0) := by
    have h1 := L2Filtration.distEqMax a0 y
    have h2 := L2Filtration.distEqMax a0 (w.polynomialIdentity P y)
    rw [w.polynomialIdentityIdentity_23 hSp] at h2
    have hsq : dist y (y.truncate a0) ^ 2 = dist (w.polynomialIdentity P y) ((w.polynomialIdentity P y).truncate a0) ^ 2 := by rw [h1, h2]
    have d1 := dist_nonneg (x := y) (y := y.truncate a0)
    have d2 := dist_nonneg (x := w.polynomialIdentity P y) (y := (w.polynomialIdentity P y).truncate a0)
    apply le_antisymm <;> nlinarith
  have hl : dist (x.truncate a0) ((w.polynomialIdentity P y).truncate a0) ≤ sc.e := by
    have := (L2Filtration.lipschitzWithGtLam a0).dist_le_mul x (w.polynomialIdentity P y)
    rw [NNReal.coe_one, one_mul] at this
    exact this.trans ((dist_comm x (w.polynomialIdentity P y)).trans_le hd)
  have hSupIdentity : dist y (y.truncate a0) ≤ 2 * sc.e + Real.exp (-u) * u ^ 6 := by
    rw [hPowEqMatrix]
    calc dist (w.polynomialIdentity P y) ((w.polynomialIdentity P y).truncate a0)
        ≤ dist (w.polynomialIdentity P y) x + dist x (x.truncate a0) + dist (x.truncate a0) ((w.polynomialIdentity P y).truncate a0) :=
          dist_triangle4 _ _ _ _
      _ ≤ sc.e + Real.exp (-u) * u ^ 6 + sc.e := by gcongr
      _ = 2 * sc.e + Real.exp (-u) * u ^ 6 := by ring
  refine ⟨y.truncate a0, stepCondition_2 a0 y, hSupIdentity.trans ?_⟩
  rw [← hPowIdentity_10]
  have hx0 : 0 ≤ Real.exp (-u) := (Real.exp_pos _).le
  have hUBound_2 : 1 ≤ u ^ 6 := one_le_pow₀ (by linarith)
  have hu2 : 9 ≤ u ^ 2 := by nlinarith
  have hCardEqBy_14 : 9 * u ^ 6 ≤ u ^ 8 := by
    have h := mul_le_mul_of_nonneg_left hu2 (pow_nonneg hu0 6)
    linarith
  have h8Impl : sc.e * (9 * u ^ 6) ≤ sc.e * u ^ 8 := mul_le_mul_of_nonneg_left hCardEqBy_14 he0.le
  have h9Impl : sc.e * 1 ≤ sc.e * u ^ 6 := mul_le_mul_of_nonneg_left hUBound_2 he0.le
  have h10Impl : Real.exp (-u) * u ^ 6 ≤ Real.exp (-u) * u ^ 8 := mul_le_mul_of_nonneg_left (by linarith) hx0
  have hSqrt_2 : (u ^ 4) ^ 2 = u ^ 8 := by ring
  rw [hSqrt_2]
  linarith

theorem toExtInProof_18 {Δ : Type} [Fintype Δ] {Z : MixedSampleSpace → Δ} (hZImpl : Loc Z) (hH : H Z ≤ sc.T ^ (1 / 4 : ℝ))
    (he : Real.exp (-(sc.T ^ (1 / 4 : ℝ))) ≤ sc.e) :
    subringPadicAlgCl w.toExt (√sc.T) (sc.e * sc.T ^ 2) (entropyFiltration w.W Z) := by
  have hT := sc.tEqLeSelfPowLe
  have hT0Impl : 0 < sc.T := by linarith
  set u : ℝ := sc.T ^ (1 / 4 : ℝ) with hu
  have hu0 : 0 ≤ u := Real.rpow_nonneg hT0Impl.le _
  have hPowIdentity_10 : u ^ 4 = sc.T := by
    rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul hT0Impl.le]
    norm_num
  have hu3 : 3 ≤ u := by
    by_contra hlt
    push_neg at hlt
    have h2 : u ^ 2 < 9 := by nlinarith
    have h4 : u ^ 4 < 81 := by nlinarith [sq_nonneg u]
    linarith
  have hHn := radius_sq_entropyFiltration_eq_entropy (W := w.W) hZImpl
  have hσ : radius (entropyFiltration w.W Z) ≤ √u := by
    have h2 : radius (entropyFiltration w.W Z) ^ 2 ≤ u := by rw [hHn]; exact hH
    exact (le_abs_self _).trans (by rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt h2)
  set a : ℝ≥0 := ⟨√sc.T, Real.sqrt_nonneg _⟩ with ha
  have completionEqZero : (a : ℝ) = √sc.T := rfl
  have ha0 : 0 < a := by
    rw [← NNReal.coe_pos, completionEqZero]
    exact Real.sqrt_pos.2 hT0Impl
  have hk1Impl : 1 ≤ ⌈u⌉₊ := Nat.lt_ceil.2 (by norm_num; linarith)
  have h1 := (submoduleSizeSubmoduleCondition (W := w.W) hZImpl).distIdentity_15 hσ ha0 hk1Impl
  rw [completionEqZero, Real.sq_sqrt hT0Impl.le, Real.sq_sqrt hu0, ← hPowIdentity_10] at h1
  have h2 := h1.trans (powLeExp_46 hu3)
  have hd := dist_nonneg (x := entropyFiltration w.W Z) (y := (entropyFiltration w.W Z).truncate a)
  have hc0 : 0 ≤ Real.exp (-u) * u ^ 6 := by positivity
  have hfin : Real.exp (-u) * u ^ 6 ≤ sc.e * sc.T ^ 2 := by
    rw [← hPowIdentity_10]
    have hPowEqPowLePowLeft_4 : u ^ 6 ≤ u ^ 8 := pow_le_pow_right₀ (by linarith) (by norm_num)
    have h6Impl : Real.exp (-u) * u ^ 6 ≤ sc.e * u ^ 6 := mul_le_mul_of_nonneg_right he (by positivity)
    have h8Impl : sc.e * u ^ 6 ≤ sc.e * u ^ 8 := mul_le_mul_of_nonneg_left hPowEqPowLePowLeft_4 sc.valuePos.le
    have hsq : (u ^ 4) ^ 2 = u ^ 8 := by ring
    rw [hsq]
    linarith
  refine ⟨(entropyFiltration w.W Z).truncate a, stepCondition_2 a _, ?_⟩
  nlinarith

theorem toExtInProof_14 {ρ ρ' o o' : ℝ} {y z : w.W.M.F} (hy : subringPadicAlgCl w.toExt ρ o y) (hz : subringPadicAlgCl w.toExt ρ' o' z) :
    subringPadicAlgCl w.toExt (ρ + ρ') (o + o') (y ⊞₂ z) := by
  obtain ⟨y', hToExt_16, distInProof_13⟩ := hy
  obtain ⟨z', hMonoLeMaxLeft_2, distMvPolynomial⟩ := hz
  exact ⟨y' ⊞₂ z', hToExt_16.box hMonoLeMaxLeft_2, (distBound y z y' z').trans (add_le_add distInProof_13 distMvPolynomial)⟩

theorem toExtInProof_12 {ρ o : ℝ} {y : w.W.M.F} {κ : ℝ≥0} (hκ : κ ≤ 1) (hy : subringPadicAlgCl w.toExt ρ o y) :
    subringPadicAlgCl w.toExt ρ o (κ • y) := by
  obtain ⟨y', hToExt_16, distInProof_13⟩ := hy
  have hm1 : totalRank (w.W.M.Sub Unit) = 1 := w.W.mass
  have hρ : 0 ≤ ρ := hToExt_16.sizeLePow hm1
  refine ⟨κ • y', (hToExt_16.smul κ).mono ?_, ?_⟩
  · have hκ' : (κ : ℝ) ≤ 1 := by exact_mod_cast hκ
    nlinarith [κ.coe_nonneg]
  · rw [RadialMetricAction.distIdentity]
    have hκ' : (κ : ℝ) ≤ 1 := by exact_mod_cast hκ
    have hd := dist_nonneg (x := y) (y := y')
    nlinarith [κ.coe_nonneg]

end ArtinLSeries.QuantitativeNeZeroSubmoduleDepthData
