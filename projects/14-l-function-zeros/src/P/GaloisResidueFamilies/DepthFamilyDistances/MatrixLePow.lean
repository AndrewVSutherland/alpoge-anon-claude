module

public import P.GaloisResidueFamilies.DepthFamilyDistances.ZModLePow
public import P.GaloisResidueFamilies.DepthFamilyDistances.DistLePow
public import P.GaloisResidueFamilies.DepthFamilyDistances.ExpIdentityLeCard
public import P.GaloisResidueFamilies.DepthFamilyDistances.MatrixEqCone
public import P.GaloisResidueFamilies.DepthFamilyDistances.MatrixEqZero
public import P.GaloisResidueFamilies.DepthFamilyDistances.ZModGt
public import P.GaloisPrimeEstimates.ResidueMeasureConditions.PowLeMatrix
public import P.GaloisPrimeEstimates.ModulusChanges.DistLeSc

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinLSeries.QuantitativeNeZeroSubmoduleDepthData.MulSelfLtMulSelfPropDecidableTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ZeroFreeHalfPlane ZeroFreeHalfPlane.Field ArtinLSeries.QuantitativeNeZeroSubmoduleDepthData ZeroFreeHalfPlane.Field.QuantitativeImpl ArithmeticProofFramework.RadialMetricAction ArithmeticProofFramework.ResidueGeometry.ExportDependsOnTheory
  ArithmeticProofFramework.ResidueGeometry.AbsSubLeExpectEqSumDivCardTheory

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : ZeroFreeHalfPlane.Field.QuantitativeImpl.PairMemDomUpperData L} {sc : UltrafilterTendstoAtTopRepData} {c : ℕ} {B : ℝ}
  (R : QuantitativeNeZeroSubmoduleDepthData w sc c B)

theorem expLePow {m Q : ℕ} [NeZero Q] {a : MeasurableBddAboveCarrier L} (hc : 1 ≤ c) (ha : lamInProof w sc c B m a) (hq : IntegralIdentityLogCondition w sc m Q) (P : Nat.Primes)
    (hP : P ∈ sc.ω.S) :
    (Fintype.card w.D : ℝ) * (((P : ℕ) ^ m : ℕ) : ℝ) / Q ≤ sc.τ / 4 ∧ (P : ℕ) ^ m ≤ Q := by
  obtain ⟨hcTImpl, hIn, -⟩ := ToListSingletonFoldrNilTheory.algebraMapMapRingHom ha
  obtain ⟨-, -, g, ⟨⟨⟨-, hArithmeticActionMemSubmodule⟩, ⟨-, -, hPowBound_72, hlo, -⟩⟩, -, -, hAlgebraMapLeT⟩, -, -⟩ := ha
  have hPY : (P : ℝ) ≤ sc.Y := (sc.existsComputableEffectiveCase P hP).2
  have hP0 : (0 : ℝ) ≤ P := Nat.cast_nonneg _
  have hT := sc.tEqLeSelfPowLe
  have hτ := sc.valuePos_2
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := by linarith
  have hAddBound_15 : (1 : ℝ) ≤ g.β := (one_le_pow₀ coefficientNormInProof).trans hPowBound_72
  have logInProof_149 : (1 : ℝ) ≤ g.β * sc.T := one_le_mul_of_one_le_of_one_le hAddBound_15 coefficientNormInProof
  have hMulEqLeSelfPow : g.β * sc.T ≤ sc.lo := (le_self_pow₀ logInProof_149 (by omega)).trans hlo
  have hLoNonneg_2 : 0 < sc.lo := by linarith
  have hY0Impl : 0 ≤ sc.Y := hP0.trans hPY
  have hSubringGtMvPolynomial : (P : ℝ) ^ m ≤ sc.Y ^ m := pow_le_pow_left₀ hP0 hPY m
  have realInProof_31 : ((P : ℕ) ^ m : ℕ) ≤ Q := by
    have h1 : (P : ℝ) ^ m ≤ Q := by
      have : sc.Y ^ m ≤ sc.Y ^ m * sc.lo := by
        have hOneLeLo : 1 ≤ sc.lo := by linarith
        nlinarith [pow_nonneg hY0Impl m]
      linarith [hq.1]
    exact_mod_cast h1
  refine ⟨?_, realInProof_31⟩
  have hd1Impl : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast w.oneLeCard
  have hdc : (Fintype.card w.D : ℝ) ≤ w.algebraMapInProof := w.cardLeAlgebraMap
  have hCardEqBy_9 : 4 * (Fintype.card w.D : ℝ) ≤ sc.T := by
    rcases le_or_gt w.algebraMapInProof 25 with h | h
    · linarith
    · have h2 : w.algebraMapInProof ^ 2 ≤ w.algebraMapInProof ^ 10 := pow_le_pow_right₀ (by linarith) (by norm_num)
      nlinarith
  have hq0Impl : (0 : ℝ) < Q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Q)
  have hMulEqLeCeil_2 : sc.Y ^ m * sc.lo ≤ Q := hq.1
  push_cast
  rw [div_le_iff₀ hq0Impl]
  have hSubfieldMembership : 1 ≤ sc.τ * g.β := by
    have := mul_le_mul_of_nonneg_right hArithmeticActionMemSubmodule (by linarith : (0 : ℝ) ≤ g.β)
    rwa [inv_mul_cancel₀ (by linarith)] at this
  have hkeyImpl : 4 * (Fintype.card w.D : ℝ) ≤ sc.τ * sc.lo := by
    have : sc.T ≤ sc.τ * (g.β * sc.T) := by nlinarith
    nlinarith
  have hPowEqLeTrans_37 : 0 ≤ sc.Y ^ m := pow_nonneg hY0Impl m
  calc (Fintype.card w.D : ℝ) * (P : ℝ) ^ m ≤ (Fintype.card w.D : ℝ) * sc.Y ^ m :=
        mul_le_mul_of_nonneg_left hSubringGtMvPolynomial (by linarith)
    _ ≤ sc.τ / 4 * (sc.Y ^ m * sc.lo) := by nlinarith
    _ ≤ sc.τ / 4 * Q := mul_le_mul_of_nonneg_left hMulEqLeCeil_2 (by linarith)

theorem matrixHsupp {m q : ℕ} [NeZero q] {a : MeasurableBddAboveCarrier L} (hc : 1 ≤ c) (hc2Impl : 2 ≤ c) (ha : lamInProof w sc c B m a)
    (hq : IntegralIdentityLogCondition w sc m q) {X : MixedSampleSpace → expIdentity w.D q} (hX : IsUniformLocal X) :
    |conePairing (R.fractionRingAlgebraMap a q X) (entropyFiltration w.W X) - rangeIoi_6 m a| ≤ sc.e * sc.T ^ 2 := by
  obtain ⟨hcTImpl, hIn, hn⟩ := ToListSingletonFoldrNilTheory.algebraMapMapRingHom ha
  obtain ⟨hIsSaturatedIdentity, hsupp, -⟩ := HstAbsDistSubLeTheory.oneLtCard hc2Impl ha
  have hCardEqBy_9 := HstAbsDistSubLeTheory.cardBound_175 ha
  have hDepth_2 := HstAbsDistSubLeTheory.powLeCard R hc hc2Impl ha hq hX
  obtain ⟨-, hInlInr_9, inlInr⟩ := ToListSingletonFoldrNilTheory.depthGtSubmodule R ha hq hX
  set x := R.fractionRingAlgebraMap a q X with hxdef
  have hInrEqEval : w.IsHomogeneousSubalgebraCondition x sc.G sc.G sc.e := hInlInr_9
  have hN : sc.ω.EvalGtNcardCondition (1 / 10) fun P => ∀ E : Unit × (L ≃ₐ[ℚ] L) → MixedSampleSpace → ZMod ((P : ℕ) ^ (UltrafilterTendstoAtTopRepData.depth sc m).n),
      w.ScCondition P (UltrafilterTendstoAtTopRepData.depth sc m).n sc.τ E (fun _ => w.submoduleInProof_5 1 X) →
        dist (w.polynomialIdentity P x) (w.derivationInProof.lNeCard P (UltrafilterTendstoAtTopRepData.depth sc m).n (fun i => a i.2) E) ≤ sc.e := inlInr
  have hA : ∀ i : Unit × (L ≃ₐ[ℚ] L), MeasurableCondition (UltrafilterTendstoAtTopRepData.depth sc m).n (a i.2) := fun i => by
    rw [hn]; exact hIsSaturatedIdentity i.2
  have hPrime : ∀ P ∈ sc.ω.S, ∀ [Fact (P : ℕ).Prime],
      ∑ i : Unit × (L ≃ₐ[ℚ] L), ZeroFreeHalfPlane.Cone.eNNRealLeMetric (P : ℕ) (UltrafilterTendstoAtTopRepData.depth sc m).n (a i.2) = rangeIoi_6 m a := by
    intro P hP _
    rw [HstAbsDistSubLeTheory.sumIdentity_294 (fun τ => ZeroFreeHalfPlane.Cone.eNNRealLeMetric (P : ℕ) (UltrafilterTendstoAtTopRepData.depth sc m).n (a τ))]
    unfold rangeIoi_6
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [hn]
    exact coneEqRangeIoi w.fueterPolyaConjectureStatement P (hIsSaturatedIdentity τ).1 (hsupp τ) (sc.existsComputableEffectiveCase P hP).1
  have hT := sc.tEqLeSelfPowLe
  have hIndepGt := sc.maxBound
  have he := sc.valuePos
  have he1 := sc.addLeLog
  have hT0Impl : 0 < sc.T := by linarith
  have hEBound : sc.e * sc.T ≤ 1 := by rwa [le_div_iff₀ hT0Impl] at he1
  have hLeTransIdentity_11 : sc.e ≤ 1 / 100 := le_trans he1 (by rw [div_le_div_iff₀ hT0Impl (by norm_num)]; linarith)
  have hE1Bound : sc.e ≤ 1 := by linarith
  have hτ := sc.valuePos_2
  have hAddEqLeTrans := sc.hPowBound_2
  have hDivLeIffIdentity : sc.e / sc.T ≤ 1 / 100 := by rw [div_le_iff₀ hT0Impl]; linarith
  have hr4 : (sc.e / sc.T) ^ 4 ≤ (1 / 100) ^ 4 := pow_le_pow_left₀ (by positivity) hDivLeIffIdentity 4
  have logInProof_150 : (Fintype.card w.D : ℝ) * Real.log q ≤ sc.T := hq.2
  have hcard : Real.log (Fintype.card (expIdentity w.D q)) ≤ sc.T := by
    rw [w.cardIdentity_3]; push_cast; rw [Real.log_pow]; exact logInProof_150
  have hSubmoduleZMod_9 : ∀ P ∈ sc.ω.S, (∀ E : Unit × (L ≃ₐ[ℚ] L) → MixedSampleSpace → ZMod ((P : ℕ) ^ (UltrafilterTendstoAtTopRepData.depth sc m).n),
      w.ScCondition P (UltrafilterTendstoAtTopRepData.depth sc m).n sc.τ E (fun _ => w.submoduleInProof_5 1 X) →
        dist (w.polynomialIdentity P x) (w.derivationInProof.lNeCard P (UltrafilterTendstoAtTopRepData.depth sc m).n (fun i => a i.2) E) ≤ sc.e) →
      ∃ E : Unit × (L ≃ₐ[ℚ] L) → MixedSampleSpace → ZMod ((P : ℕ) ^ (UltrafilterTendstoAtTopRepData.depth sc m).n),
        dist (w.polynomialIdentity P x) (w.derivationInProof.lNeCard P (UltrafilterTendstoAtTopRepData.depth sc m).n (fun i => a i.2) E) ≤ sc.e ∧
        |conePairing (entropyFiltration (w.A.res P) X) (w.derivationInProof.lNeCard P (UltrafilterTendstoAtTopRepData.depth sc m).n (fun i => a i.2) E) - rangeIoi_6 m a| ≤
          (radius x + sc.e) * (4 * sc.e / sc.T) := by
    intro P hP hQ
    haveI : Fact (P : ℕ).Prime := ⟨P.2⟩
    haveI : NeZero ((P : ℕ) ^ (UltrafilterTendstoAtTopRepData.depth sc m).n) := ⟨pow_ne_zero _ P.2.ne_zero⟩
    have hSp : P ∈ w.submoduleAddSubmonoid := hIn hP
    have hsh := expLePow hc ha hq P hP
    have hm' : (P : ℕ) ^ (UltrafilterTendstoAtTopRepData.depth sc m).n ≤ q := by rw [hn]; exact hsh.2
    have hε : (Fintype.card w.D : ℝ) * (((P : ℕ) ^ (UltrafilterTendstoAtTopRepData.depth sc m).n : ℕ) : ℝ) / q ≤ sc.τ / 4 := by
      rw [hn]; exact hsh.1
    obtain ⟨Θ, _, _, E, polynomialNode, dec, hinj, hGt_9, idealSpan_49, hFinrankBoundIdentity⟩ := EquivFunApplyEquivFunSymmApplyTheory.expIdentityLeCard_10 w hSp hX hm'
    have h1 := hQ E (ZeroFreeHalfPlane.Field.QuantitativeImpl.ScHYTheory.scCondition w idealSpan_49 (hε.trans (by linarith)))
    refine ⟨E, h1, ?_⟩
    classical
    have hResEqMatrixIdentity := SumMapToListSysTheory.matrixEqCone_11 w P (sc.ω.naturalInProof P hP) hA hGt_9
    rw [hPrime P hP, ← decIdentity (w.A.res P) dec hinj (fun o i => E i o) polynomialNode] at hResEqMatrixIdentity
    have hLocEqDec : Loc (fun o => dec ((fun i => E i o), polynomialNode o)) := hGt_9.1.comp dec
    have hε0 : 0 ≤ (Fintype.card w.D : ℝ) * (((P : ℕ) ^ (UltrafilterTendstoAtTopRepData.depth sc m).n : ℕ) : ℝ) / q := by positivity
    have hCardEqBy_64 : (Fintype.card w.D : ℝ) * (((P : ℕ) ^ (UltrafilterTendstoAtTopRepData.depth sc m).n : ℕ) : ℝ) / q ≤ (sc.e / sc.T) ^ 4 := by
      linarith
    have hε2 : (Fintype.card w.D : ℝ) * (((P : ℕ) ^ (UltrafilterTendstoAtTopRepData.depth sc m).n : ℕ) : ℝ) / q ≤ 1 / 2 := by
      have : ((1 : ℝ) / 100) ^ 4 ≤ 1 / 2 := by norm_num
      linarith
    have hAnalyticOnNhdEqHdiff := distLeMul_3 (w.A.res P) hX.1 hLocEqDec hFinrankBoundIdentity hε2 hcard
    have hfsImpl := mulBoundInProof_23 hT he he1 hε0 hCardEqBy_64
    obtain ⟨cc, hcc⟩ : ∃ cc : (w.A.res P).M.F, cc = w.derivationInProof.lNeCard P (UltrafilterTendstoAtTopRepData.depth sc m).n (fun i => a i.2) E :=
      ⟨_, rfl⟩
    rw [← hcc]
    rw [← hcc] at hResEqMatrixIdentity h1
    have hnc : radius cc ≤ radius x + sc.e := by
      have htriImpl := dist_triangle cc (w.polynomialIdentity P x) 0
      have h1Impl : dist cc (w.polynomialIdentity P x) ≤ sc.e := (dist_comm _ _).le.trans h1
      have hr : dist (w.polynomialIdentity P x) 0 = radius x := (w.polynomialIdentityIdentity_4 hSp x).2
      calc radius cc = dist cc 0 := rfl
        _ ≤ dist cc (w.polynomialIdentity P x) + dist (w.polynomialIdentity P x) 0 := htriImpl
        _ ≤ sc.e + radius x := add_le_add h1Impl hr.le
        _ = radius x + sc.e := add_comm _ _
    have habs := ArithmeticProofFramework.RadialMetricAction.matrixLeDist_2 cc (entropyFiltration (w.A.res P) X) (entropyFiltration (w.A.res P) fun o => dec ((fun i => E i o), polynomialNode o))
    rw [matrixIdentity cc, matrixIdentity cc, hResEqMatrixIdentity] at habs
    have hdist : dist (entropyFiltration (w.A.res P) X) (entropyFiltration (w.A.res P) fun o => dec ((fun i => E i o), polynomialNode o)) ≤
        4 * sc.e / sc.T := by
      calc _ ≤ _ := hAnalyticOnNhdEqHdiff
        _ ≤ 2 * (2 * sc.e / sc.T) := by linarith
        _ = 4 * sc.e / sc.T := by ring
    have hMatrixNonneg : 0 ≤ radius x + sc.e := by have := valueNonneg x; linarith
    calc _ ≤ radius cc * dist (entropyFiltration (w.A.res P) X) (entropyFiltration (w.A.res P) fun o => dec ((fun i => E i o), polynomialNode o)) := habs
      _ ≤ (radius x + sc.e) * (4 * sc.e / sc.T) := mul_le_mul hnc hdist dist_nonneg hMatrixNonneg
  have hsq : √sc.T ^ 2 = sc.T := Real.sq_sqrt hT0Impl.le
  have hValueNeZero_23 : 10 ≤ √sc.T := by
    rw [show (10 : ℝ) = √100 by rw [show (100 : ℝ) = 10 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt hT
  have hsTImpl : 1 ≤ √sc.T := by linarith
  have hHcone : √sc.T ≤ sc.T / 10 := by nlinarith only [hsq, hValueNeZero_23]
  have hH : H X = (Fintype.card w.D : ℝ) * Real.log q := by
    rw [IsUniformLocal.H hX, w.cardIdentity_3, Nat.cast_pow, Real.log_pow]
  have hMap_2 : radius (entropyFiltration w.W X) ^ 2 = (Fintype.card w.D : ℝ) * Real.log q := by rw [radius_sq_entropyFiltration_eq_entropy hX.1, hH]
  have hLogEqLogNonneg_4 : 0 ≤ (Fintype.card w.D : ℝ) * Real.log q := by rw [← hMap_2]; positivity
  have hA0Impl : 0 ≤ radius x := valueNonneg _
  have hA : radius x ≤ sc.T := by
    by_contra hlt
    push_neg at hlt
    nlinarith only [hDepth_2, mul_le_mul_of_nonneg_right hCardEqBy_9 hT0Impl.le, mul_self_lt_mul_self hT0Impl.le hlt]
  have hM0Impl : 0 ≤ rangeIoi_6 m a := by
    unfold rangeIoi_6 rangeIoi_2
    refine Finset.sum_nonneg fun τ _ => Finset.sum_nonneg fun k _ =>
      MeasureTheory.setIntegral_nonneg measurableSet_Ioi fun μ hμ => ?_
    have : (0 : ℝ) < μ := hμ
    positivity
  have hMatrixLePow_4 : (radius x + sc.e) * (4 * sc.e / sc.T) ≤ 5 * sc.e := by
    have h1 : (radius x + sc.e) * (4 * sc.e / sc.T) ≤ (sc.T + 1) * (4 * sc.e / sc.T) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have h2 : (sc.T + 1) * (4 * sc.e / sc.T) ≤ 5 * sc.e := by
      rw [mul_div_assoc', div_le_iff₀ hT0Impl]; nlinarith only [he, hT]
    linarith
  obtain ⟨P, hP, hQ⟩ := TotalDegreeRegularCondition.EvalGtNcardCondition.exists _ hN (by norm_num)
  have hSp : P ∈ w.submoduleAddSubmonoid := hIn hP
  obtain ⟨E, h1, hE⟩ := hSubmoduleZMod_9 P hP hQ
  have hResEqCard_2 : radius (entropyFiltration (w.A.res P) X) ^ 2 = (Fintype.card w.D : ℝ) * Real.log q := by rw [radius_sq_entropyFiltration_eq_entropy hX.1, hH]
  have hResIdentity_4 : radius (entropyFiltration (w.A.res P) X) ≤ √sc.T :=
    le_trans (le_abs_self _) (Real.abs_le_sqrt (by rw [hResEqCard_2]; exact logInProof_150))
  have hred : conePairing x (entropyFiltration w.W X) ≤ conePairing (w.polynomialIdentity P x) (w.polynomialIdentity P (entropyFiltration w.W X)) := by
    rw [w.polynomialIdentityIffValuation hSp, w.polynomialIdentityIffValuation hSp]; exact ZeroFreeHalfPlane.Field.DepSubalgebraEndDegreeDepData.matrixBound_4 _ _ _
  rw [w.polynomialIdentityEqRes_2 hSp hX.1, matrixIdentity (w.polynomialIdentity P x)] at hred
  have homogeneousComponentMemMove := ArithmeticProofFramework.RadialMetricAction.matrixLeDist (entropyFiltration (w.A.res P) X) (w.polynomialIdentity P x)
    (w.derivationInProof.lNeCard P (UltrafilterTendstoAtTopRepData.depth sc m).n (fun i => a i.2) E)
  have hprodImpl : radius (entropyFiltration (w.A.res P) X) * dist (w.polynomialIdentity P x) (w.derivationInProof.lNeCard P (UltrafilterTendstoAtTopRepData.depth sc m).n (fun i => a i.2) E) ≤
      √sc.T * sc.e := mul_le_mul hResIdentity_4 h1 dist_nonneg (by positivity)
  have hAbsLeIdentity_5 := abs_le.mp hE
  have hBernoulliEqBernoulli'EqZeroOfOdd : √sc.T * sc.e ≤ sc.T / 10 * sc.e := mul_le_mul_of_nonneg_right hHcone he.le
  have hTT : 40 * sc.T ≤ sc.T ^ 2 := by nlinarith only [hT]
  have hfin : 40 * sc.e * sc.T ≤ sc.e * sc.T ^ 2 := by
    have := mul_le_mul_of_nonneg_left hTT he.le
    linarith
  have hVAddEqB : sc.e ≤ sc.e * sc.T := by nlinarith only [he, hT]
  have hLogBound_50 : conePairing x (entropyFiltration w.W X) ≤ rangeIoi_6 m a + sc.e * sc.T ^ 2 := by
    linarith only [hred, homogeneousComponentMemMove, hprodImpl, hAbsLeIdentity_5.2, hMatrixLePow_4, hBernoulliEqBernoulli'EqZeroOfOdd, hVAddEqB, hfin, he]
  have hcone : ∀ P ∈ sc.ω.S, (∀ E : Unit × (L ≃ₐ[ℚ] L) → MixedSampleSpace → ZMod ((P : ℕ) ^ (UltrafilterTendstoAtTopRepData.depth sc m).n),
      w.ScCondition P (UltrafilterTendstoAtTopRepData.depth sc m).n sc.τ E (fun _ => w.submoduleInProof_5 1 X) →
        dist (w.polynomialIdentity P x) (w.derivationInProof.lNeCard P (UltrafilterTendstoAtTopRepData.depth sc m).n (fun i => a i.2) E) ≤ sc.e) →
      dist (w.polynomialIdentity P x) (w.polynomialIdentity P (entropyFiltration w.W X)) ≤ sc.e +
        √((radius x + sc.e) ^ 2 + (Fintype.card w.D : ℝ) * Real.log q - 2 * rangeIoi_6 m a +
          2 * ((radius x + sc.e) * (4 * sc.e / sc.T))) ∧
      0 ≤ (radius x + sc.e) ^ 2 + (Fintype.card w.D : ℝ) * Real.log q - 2 * rangeIoi_6 m a +
          2 * ((radius x + sc.e) * (4 * sc.e / sc.T)) := by
    intro P hP hQ
    have hSp : P ∈ w.submoduleAddSubmonoid := hIn hP
    obtain ⟨E, h1, hE⟩ := hSubmoduleZMod_9 P hP hQ
    rw [w.polynomialIdentityEqRes_2 hSp hX.1]
    set cc := w.derivationInProof.lNeCard P (UltrafilterTendstoAtTopRepData.depth sc m).n (fun i => a i.2) E with hcc
    have hResEqCard : radius (entropyFiltration (w.A.res P) X) ^ 2 = (Fintype.card w.D : ℝ) * Real.log q := by rw [radius_sq_entropyFiltration_eq_entropy hX.1, hH]
    have hnc : radius cc ≤ radius x + sc.e := by
      have htriImpl := dist_triangle cc (w.polynomialIdentity P x) 0
      have hr : radius (w.polynomialIdentity P x) = radius x := (w.polynomialIdentityIdentity_4 hSp x).2
      have h2 : dist cc (w.polynomialIdentity P x) + dist (w.polynomialIdentity P x) 0 ≤ sc.e + radius x :=
        add_le_add ((dist_comm _ _).trans_le h1) hr.le
      have h3 : radius cc ≤ sc.e + radius x := htriImpl.trans h2
      linarith
    have hc0 := valueNonneg cc
    have hAbsLeIdentity_5 := abs_le.mp hE
    have hcomm : conePairing cc (entropyFiltration (w.A.res P) X) = conePairing (entropyFiltration (w.A.res P) X) cc := matrixIdentity _ _
    have hDLtQ : dist cc (entropyFiltration (w.A.res P) X) ^ 2 = radius cc ^ 2 + radius (entropyFiltration (w.A.res P) X) ^ 2 -
        2 * conePairing cc (entropyFiltration (w.A.res P) X) := integrableOnEqIoi _ _
    have hDistLeLam : dist cc (entropyFiltration (w.A.res P) X) ^ 2 ≤ (radius x + sc.e) ^ 2 + (Fintype.card w.D : ℝ) * Real.log q -
        2 * rangeIoi_6 m a + 2 * ((radius x + sc.e) * (4 * sc.e / sc.T)) := by
      rw [hDLtQ, hResEqCard, hcomm]
      have := pow_le_pow_left₀ hc0 hnc 2
      linarith [hAbsLeIdentity_5.1]
    refine ⟨?_, le_trans (sq_nonneg _) hDistLeLam⟩
    calc dist (w.polynomialIdentity P x) (entropyFiltration (w.A.res P) X)
        ≤ dist (w.polynomialIdentity P x) cc + dist cc (entropyFiltration (w.A.res P) X) := dist_triangle _ _ _
      _ ≤ _ := add_le_add h1 (Real.le_sqrt_of_sq_le hDistLeLam)
  have hM := TotalDegreeRegularCondition.EvalGtNcardCondition.mono _ hN le_rfl fun P hP hQ => (hcone P hP hQ).1
  have hR0Impl := (hcone P hP hQ).2
  have hH2 : H X ≤ √sc.T ^ 2 := by rw [hsq, hH]; exact logInProof_150
  have hFa := algebraMapInProof_9 w hX.1 hsTImpl he hE1Bound hH2
  rw [hsq] at hFa
  have hMapInjectiveDistinct : 0 ≤ 10 * sc.T / sc.e := by positivity
  have hPowBound_92 : 10 * sc.T / sc.e ≤ 10 * sc.T ^ 2 / sc.e := by
    apply div_le_div_of_nonneg_right _ he.le; nlinarith only [hT]
  have hdT : (Fintype.card w.D : ℝ) ≤ sc.T := le_trans w.cardLeAlgebraMap hcTImpl
  have hd0Impl : (0 : ℝ) ≤ Fintype.card w.D := Nat.cast_nonneg _
  have hc0 : (0 : ℝ) ≤ w.algebraMapInProof := le_trans hd0Impl w.cardLeAlgebraMap
  have hSmoothHypersurfacesEqIdx := ZeroFreeHalfPlane.Field.QuantitativeImpl.HcsSetIntegralNonnegTheory.addLtOne (S := sc.G + 10 * sc.T / sc.e + 2)
    (K := sc.e ^ 2 / (8 * (sc.G + 10 * sc.T / sc.e + 2))) (N := √sc.T) hT hIndepGt he he1 sc.hPowBound hMapInjectiveDistinct hPowBound_92
    (Real.sqrt_nonneg _) (by linarith only [hHcone, hT]) hc0 hcTImpl hd0Impl hdT rfl rfl
  have hS1 : sc.G + 2 * sc.e ≤ sc.G + 10 * sc.T / sc.e + 2 := by linarith only [hMapInjectiveDistinct, hE1Bound]
  have hS2 : 10 * sc.T / sc.e + 2 * sc.e ≤ sc.G + 10 * sc.T / sc.e + 2 := by linarith only [hE1Bound, hIndepGt, hT]
  have hSPos : 0 < sc.G + 10 * sc.T / sc.e + 2 := by linarith only [hMapInjectiveDistinct, hIndepGt, hT]
  have hK0 : 0 < sc.e ^ 2 / (8 * (sc.G + 10 * sc.T / sc.e + 2)) := by positivity
  have key := w.powLeMatrix_2 hInrEqEval hFa he hS1 hS2 hK0 sc.ω hIn hM hSmoothHypersurfacesEqIdx
  have h8Impl : √(8 * (sc.G + 10 * sc.T / sc.e + 2) * (sc.e ^ 2 / (8 * (sc.G + 10 * sc.T / sc.e + 2)))) = sc.e := by
    have frameInProof_11 : 8 * (sc.G + 10 * sc.T / sc.e + 2) ≠ 0 := by positivity
    rw [show 8 * (sc.G + 10 * sc.T / sc.e + 2) * (sc.e ^ 2 / (8 * (sc.G + 10 * sc.T / sc.e + 2))) = sc.e ^ 2 by
      rw [← mul_div_assoc, mul_div_cancel_left₀ _ frameInProof_11]]
    exact Real.sqrt_sq he.le
  rw [h8Impl, hMap_2] at key
  set ρ := (radius x + sc.e) ^ 2 + (Fintype.card w.D : ℝ) * Real.log q - 2 * rangeIoi_6 m a +
    2 * ((radius x + sc.e) * (4 * sc.e / sc.T)) with hρ
  have hs2Impl := Real.sq_sqrt hR0Impl
  have hs0 := Real.sqrt_nonneg ρ
  have hPowEqPowLePowLeft : (radius x + sc.e) ^ 2 ≤ (sc.T + 1) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
  have h9Impl : ρ ≤ (2 * sc.T) ^ 2 := by
    rw [hρ]; nlinarith only [hPowEqPowLePowLeft, logInProof_150, hM0Impl, hMatrixLePow_4, hE1Bound, hT]
  have hEquivIdentity : √ρ ≤ 2 * sc.T := by
    rw [show 2 * sc.T = √((2 * sc.T) ^ 2) from (Real.sqrt_sq (by positivity)).symm]
    exact Real.sqrt_le_sqrt h9Impl
  have hexpImpl : (sc.e + √ρ + 2 * (sc.e + sc.e + 4 * sc.e) + sc.e) ^ 2 =
      √ρ ^ 2 + 28 * (√ρ * sc.e) + 196 * (sc.e * sc.e) := by ring
  have hs2' : √ρ ^ 2 = radius x ^ 2 + 2 * (radius x * sc.e) + sc.e * sc.e + (Fintype.card w.D : ℝ) * Real.log q -
      2 * rangeIoi_6 m a + 2 * ((radius x + sc.e) * (4 * sc.e / sc.T)) := by rw [hs2Impl, hρ]; ring
  have hb1 : radius x * sc.e ≤ sc.T * sc.e := mul_le_mul_of_nonneg_right hA he.le
  have hb2 : √ρ * sc.e ≤ 2 * sc.T * sc.e := mul_le_mul_of_nonneg_right hEquivIdentity he.le
  have realInProof_35 : sc.e * sc.e ≤ 1 / 100 * sc.e := mul_le_mul_of_nonneg_right hLeTransIdentity_11 he.le
  have hlowerImpl : rangeIoi_6 m a - sc.e * sc.T ^ 2 ≤ conePairing x (entropyFiltration w.W X) := by
    linarith only [key, hexpImpl, hs2', hb1, hb2, realInProof_35, hMatrixLePow_4, hfin, hVAddEqB, he]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem matrixLePow_22 {m q : ℕ} [NeZero q] {a : MeasurableBddAboveCarrier L} (hc : 1 ≤ c) (ha : lamInProof w sc c B m a) (hq : IntegralIdentityLogCondition w sc m q)
    {X : MixedSampleSpace → expIdentity w.D q} (hX : IsUniformLocal X) {Ω v : ℕ} (hQEqMul : q = Ω * v) (mvPowerSeriesPderiv : IntegralIdentityLogCondition w sc m Ω) :
    conePairing (R.fractionRingAlgebraMap a q X) (entropyFiltration w.W fun o => elimInProof_10 Ω (X o)) ≤ sc.e * sc.T ^ 2 := by
  subst hQEqMul
  haveI : NeZero Ω := ⟨left_ne_zero_of_mul (NeZero.ne (Ω * v))⟩
  haveI : NeZero v := ⟨right_ne_zero_of_mul (NeZero.ne (Ω * v))⟩
  obtain ⟨hcTImpl, hIn, hn⟩ := ToListSingletonFoldrNilTheory.algebraMapMapRingHom ha
  have hIsSaturatedIdentity : ∀ τ, MeasurableCondition m (a τ) := by
    obtain ⟨-, -, g, -, -, hdiscInProof_2⟩ := ha
    exact fun τ => (hdiscInProof_2 τ).1
  have hx := ToListSingletonFoldrNilTheory.depthGtSubmodule R ha hq hX
  obtain ⟨-, -, hM⟩ := hx
  have hT := sc.tEqLeSelfPowLe
  have he := sc.valuePos
  have hT0Impl : 0 < sc.T := by linarith
  obtain ⟨P, hP, hQ⟩ := TotalDegreeRegularCondition.EvalGtNcardCondition.exists _ hM (by norm_num)
  have hSp : P ∈ w.submoduleAddSubmonoid := hIn hP
  have naturalInProof_35 : 7 ≤ (P : ℕ) := sc.ω.naturalInProof P hP
  haveI : NeZero ((P : ℕ) ^ (UltrafilterTendstoAtTopRepData.depth sc m).n) := ⟨pow_ne_zero _ P.2.ne_zero⟩
  have hsh := expLePow hc ha mvPowerSeriesPderiv P hP
  obtain ⟨E, hE, hEV⟩ := PropDecidableAddRightTheory.zModGt_54 w hSp (n := (UltrafilterTendstoAtTopRepData.depth sc m).n) hX
    (by rw [hn]; exact hsh.2)
  have hPeriodicIdentity : w.ScCondition P (UltrafilterTendstoAtTopRepData.depth sc m).n (UltrafilterTendstoAtTopRepData.depth sc m).τ E (fun _ => w.submoduleInProof_5 1 X) :=
    ZeroFreeHalfPlane.Field.QuantitativeImpl.ScHYTheory.scCondition w hE (by
      show _ ≤ sc.τ
      rw [hn]
      linarith [hsh.1, sc.valuePos_2])
  have h1 : dist (w.polynomialIdentity P (R.fractionRingAlgebraMap a (Ω * v) X)) (w.derivationInProof.lNeCard P (UltrafilterTendstoAtTopRepData.depth sc m).n
      (fun p : Unit × (L ≃ₐ[ℚ] L) => a p.2) E) ≤ sc.e := hQ E hPeriodicIdentity
  have hA : ∀ i : Unit × (L ≃ₐ[ℚ] L), MeasurableCondition (UltrafilterTendstoAtTopRepData.depth sc m).n (a i.2) := fun i => by
    rw [hn]; exact hIsSaturatedIdentity i.2
  letI : DecidableEq Unit := fun a b => Classical.propDecidable (a = b)
  letI : DecidableEq (L ≃ₐ[ℚ] L) := fun a b => Classical.propDecidable (a = b)
  have hzeroImpl := SysCoreTheory_3.matrixEqZero_94 w P naturalInProof_35 hA hE.1 hEV
  have hcongrImpl : entropyFiltration w.W (fun o => elimInProof_10 Ω (X o)) =
      entropyFiltration w.W (fun ω => (zMod_63 w.D Ω v (X ω)).2) :=
    leAntisymmSetoidBoundEq (fun ω ω' h => funext fun j => by
        rw [← zModEqElim, ← zModEqElim, h])
      (fun ω ω' h => funext fun j => Fin.ext (by
        rw [zModEqElim, zModEqElim]; exact congrFun h j))
  rw [hcongrImpl]
  obtain ⟨-, hV, hUV⟩ := zModGt_15 hX
  have hLoc : Loc fun ω => (zMod_63 w.D Ω v (X ω)).2 := hUV.2.1
  have hMap_2 : radius (entropyFiltration (w.A.res P) fun ω => (zMod_63 w.D Ω v (X ω)).2) ^ 2 =
      (Fintype.card w.D : ℝ) * Real.log v := by
    rw [radius_sq_entropyFiltration_eq_entropy hLoc, IsUniformLocal.H hV, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Real.log_pow]
  have hLogEqLogNatCastNonneg : (Fintype.card w.D : ℝ) * Real.log v ≤ sc.T := by
    have hv1 : (1 : ℝ) ≤ Ω := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne Ω)
    have hv0Impl : (0 : ℝ) < v := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne v)
    have polynomialAeval_26 : (v : ℝ) ≤ ((Ω * v : ℕ) : ℝ) := by push_cast; nlinarith
    exact le_trans (mul_le_mul_of_nonneg_left (Real.log_le_log hv0Impl polynomialAeval_26) (Nat.cast_nonneg _)) hq.2
  have hIntermediateFieldIdentity_3 : radius (entropyFiltration (w.A.res P) fun ω => (zMod_63 w.D Ω v (X ω)).2) ≤ √sc.T :=
    le_trans (le_abs_self _) (Real.abs_le_sqrt (by rw [hMap_2]; exact hLogEqLogNatCastNonneg))
  have hsTImpl : √sc.T ≤ sc.T := by
    have hsq : √sc.T ^ 2 = sc.T := Real.sq_sqrt hT0Impl.le
    have : 1 ≤ √sc.T := by rw [Real.one_le_sqrt]; linarith
    nlinarith
  have homogeneousComponentMemMove := ArithmeticProofFramework.RadialMetricAction.matrixLeDist (entropyFiltration (w.A.res P) fun ω => (zMod_63 w.D Ω v (X ω)).2)
    (w.polynomialIdentity P (R.fractionRingAlgebraMap a (Ω * v) X)) (w.derivationInProof.lNeCard P (UltrafilterTendstoAtTopRepData.depth sc m).n (fun p : Unit × (L ≃ₐ[ℚ] L) => a p.2) E)
  have hred : conePairing (R.fractionRingAlgebraMap a (Ω * v) X) (entropyFiltration w.W fun ω => (zMod_63 w.D Ω v (X ω)).2) ≤
      conePairing (w.polynomialIdentity P (R.fractionRingAlgebraMap a (Ω * v) X)) (w.polynomialIdentity P (entropyFiltration w.W fun ω => (zMod_63 w.D Ω v (X ω)).2)) := by
    rw [w.polynomialIdentityIffValuation hSp, w.polynomialIdentityIffValuation hSp]
    exact ZeroFreeHalfPlane.Field.DepSubalgebraEndDegreeDepData.matrixBound_4 _ _ _
  rw [w.polynomialIdentityEqRes_2 hSp hLoc, matrixIdentity (w.polynomialIdentity P (R.fractionRingAlgebraMap a (Ω * v) X))] at hred
  have hd0Impl := dist_nonneg (x := w.polynomialIdentity P (R.fractionRingAlgebraMap a (Ω * v) X))
    (y := w.derivationInProof.lNeCard P (UltrafilterTendstoAtTopRepData.depth sc m).n (fun p : Unit × (L ≃ₐ[ℚ] L) => a p.2) E)
  have hprodImpl : radius (entropyFiltration (w.A.res P) fun ω => (zMod_63 w.D Ω v (X ω)).2) *
      dist (w.polynomialIdentity P (R.fractionRingAlgebraMap a (Ω * v) X)) (w.derivationInProof.lNeCard P (UltrafilterTendstoAtTopRepData.depth sc m).n (fun p : Unit × (L ≃ₐ[ℚ] L) => a p.2) E) ≤
        √sc.T * sc.e := mul_le_mul hIntermediateFieldIdentity_3 h1 hd0Impl (by positivity)
  have hTT : sc.T ≤ sc.T ^ 2 := by nlinarith
  have hfin : √sc.T * sc.e ≤ sc.e * sc.T ^ 2 := by nlinarith
  linarith

end ArtinLSeries.QuantitativeNeZeroSubmoduleDepthData.MulSelfLtMulSelfPropDecidableTheory
