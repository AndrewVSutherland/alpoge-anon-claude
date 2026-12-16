import P.InvariantKernelsAndNorms.RootOfUnityAverages.DifferentiableOnBallCondition
import P.InvariantKernelsAndNorms.PolynomialGrowthBounds.InstHAddHAdd
import P.InvariantKernelsAndNorms.PolynomialGrowthBounds.CoeNoIndex
import P.InvariantKernelsAndNorms.InvariantDistanceBounds.RepeatDec
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [PureShimuraBounds.SizeBounds.Sc]
set_option autoImplicit false
noncomputable section
namespace PureShimura.FixedLocusForms.V
open Matrix PureShimura.L PureShimura.InvariantKernel PureShimura.AutomorphicForms.P PureShimura.FixedLocusForms.Bc SiegelModularVarieties.IntegralClosureBounds
open W (matrixInProof_6 aevalIff_2 IsStarProjectionCondition PrimeMatrixCondition DenMatrixCondition SecNilIsNilpotentSecData submoduleAddSubmonoid subgroupRingAut idealEqLog subgroupInProof_4 submoduleResidueField AnalyticOnNhdSubringCondition MatrixSubringCondition_19)
open AutomorphicForms (adjoinEqA cardEqT BasisAevalIdentityCondition StarCastGtCondition)
def MvPolynomialTopCondition_186 : Prop := MatrixSubringCondition_21 (naturalInProof_36 := (PureShimuraBounds.SizeBounds.mvPolynomialInProof_3 16)) (Sₜ := PureShimuraBounds.SizeBounds.EncArrTopEncData.top) fun c D => ∀ t z y k f (r ε : ℝ) (m : ℕ), InvariantKernel.IsAlgebraicInlIdentityCondition D t z → y ∈ subgroupRingAut D t → D.OpensDifferentiableAtToMulData f → (∀ x ∈ subgroupRingAut D t, idealEqLog D k f x ≤ 1) →
  c * derivLogDeriv D z y ≤ 1 → 0 < r → r ≤ 1 → (∀ x ∈ subgroupRingAut D t, submoduleResidueField D r x z → idealEqLog D k f x ≤ ε) →
    idealEqLog D k f y ≤ 2 * (2 ^ (c * k) * ε) / r ^ m + 2 ^ (c * k) / 2 ^ m
theorem MvPolynomialTopCondition_186.toLexIdentity : MvPolynomialTopCondition_186  → DifferentiableOnBallCondition_2  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine PureShimuraBounds.SizeBounds.matrixInProof_7.sumMemMulCommMem fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance MvPolynomialTopCondition_186.coe : Coe (MvPolynomialTopCondition_186 ) (DifferentiableOnBallCondition_2 ) := ⟨MvPolynomialTopCondition_186.toLexIdentity⟩
theorem uniformPointsValueNonneg (kroneckerMapEqTrace : ModelClosedConditionCondition) (nm : MvPolynomialTopCondition_10) (uniformPoints_6 : MvPolynomialTopCondition_46) (triImpl : NormedAddCommGroupNormedSpace_16) : MvPolynomialTopCondition_186 := fun n => by
  obtain ⟨⟨c₀, -, h0⟩, c₁, c1, h1⟩ := nm n, uniformPoints_6 n
  refine ⟨16 * c₁ + c₀, by omega, fun D hn t z y k f r ε m lieLeNorm hy hf b hc tendstoGtAtTop r1 hε => ?_⟩
  obtain ⟨d, -, -, β, χ, ch⟩ := h1 D hn t z lieLeNorm
  have z1Impl := lieLeNorm.2.2.2
  have d0 : 0 ≤ derivLogDeriv D z y := valueNonneg_24 z1Impl _
  have d1 : c₁ * derivLogDeriv D z y ≤ (1 / 4) ^ 2 := by push_cast at hc; nlinarith [mul_nonneg c₀.cast_nonneg d0]
  obtain ⟨a, a1, rfl⟩ := ch.gEqInl.2 y hy (by linarith)
  have p0 := (ch.pt 0 (Metric.mem_ball_self one_pos)).2.2
  simp only [ch.gEqInl.1, zero_sub, norm_neg] at p0
  have a2 : ‖a‖ ≤ 1 / 4 := (le_abs_self _).trans (abs_le_of_sq_le_sq ((p0 a a1).1.trans d1) (by norm_num))
  have s1 : ∀ s : ℂ, ‖(4 * s) • a‖ ≤ ‖s‖ := fun s => by
    rw [norm_smul, norm_mul, Complex.norm_ofNat]; nlinarith [norm_nonneg s]
  have s2 : ∀ s ∈ Metric.ball (0 : ℂ) 1, (4 * s) • a ∈ Metric.ball (0 : Fin d → ℂ) 1 := fun s h =>
    mem_ball_zero_iff.2 ((s1 s).trans_lt (mem_ball_zero_iff.1 h))
  have s3Impl : ∀ ρ ≤ 1, ∀ s ∈ Metric.ball (0 : ℂ) ρ, derivLogDeriv D z (χ ((4 * s) • a)) ≤ ρ ^ 2 := fun ρ h s o =>
    (p0 _ (s2 s (Metric.ball_subset_ball h o))).2.trans (pow_le_pow_left₀ (norm_nonneg _) ((s1 s).trans (mem_ball_zero_iff.1 o).le) 2)
  have differentiableAtGtTop : ∀ g, D.OpensDifferentiableAtToMulData g → DifferentiableOn ℂ (fun s : ℂ => g (χ ((4 * s) • a))) (Metric.ball 0 1) := fun g h => by
    obtain ⟨φ, mvPolynomialAeval_74, mvPolynomialInProof_1022⟩ := ((kroneckerMapEqTrace D z z1Impl).1 g).1 h
    exact (mvPolynomialAeval_74.comp (f := fun s : ℂ => β ((4 * s) • a)) (by fun_prop) fun s o => ⟨_, (ch.pt _ (s2 s o)).1.1, (ch.pt _ (s2 s o)).2.1⟩).congr
      fun s o => (mvPolynomialInProof_1022 _ (ch.pt _ (s2 s o)).1.1).trans (congrArg φ (ch.pt _ (s2 s o)).2.1)
  have q : ∀ s ∈ Metric.ball (0 : ℂ) 1, idealEqLog D k f (χ ((4 * s) • a)) ≤ ‖comapIffValuation D k f z (χ ((4 * s) • a))‖ ∧
      ‖comapIffValuation D k f z (χ ((4 * s) • a))‖ ≤ 2 ^ ((16 * c₁ + c₀) * k) * idealEqLog D k f (χ ((4 * s) • a)) := fun s o => by
    have x1 := (ch.pt _ (s2 s o)).1.1
    have x2Impl := s3Impl 1 le_rfl s o
    generalize χ ((4 * s) • a) = x at *
    have powBoundInProof_2 : 0 ≤ derivLogDeriv D z x := valueNonneg_24 z1Impl _
    obtain ⟨n1, n2Impl, toNNRealSubmodule, -⟩ := h0 D hn x x1 z z1Impl
    have powBoundInProof_3 : matrixZMod D x z ^ k ≤ 1 := pow_le_one₀ n1.le ((le_mul_of_one_le_right n1.le (le_add_of_nonneg_right (by positivity))).trans n2Impl)
    have addLePow : 1 ≤ 2 ^ (16 * c₁ + c₀) * matrixZMod D x z := toNNRealSubmodule.trans ((mul_comm _ _).trans_le (mul_le_mul_of_nonneg_right
      ((pow_le_pow_left₀ (by positivity) (by linarith) _).trans (pow_le_pow_right₀ one_le_two (by omega))) n1.le))
    have mulLePow_4 := one_le_pow₀ (n := k) addLePow
    have coreInProof_4 : matrixZMod D x z ^ k ≤ √(matrixZMod D x z ^ k) := (Real.le_sqrt' (pow_pos n1 k)).2 (by nlinarith [pow_pos n1 k])
    rw [mul_pow, ← pow_mul] at mulLePow_4
    rw [castGtIdentity_5 D k f x z ((kroneckerMapEqTrace D z z1Impl).2.2.1 x x1).2.1 (norm_pos_iff.2 ((kroneckerMapEqTrace D z z1Impl).2.2.1 z z1Impl).2.1), mul_left_comm]
    exact ⟨mul_le_of_le_one_right (norm_nonneg _) (Real.sqrt_le_one.2 powBoundInProof_3), le_mul_of_one_le_right (norm_nonneg _) (mulLePow_4.trans (by gcongr))⟩
  have := (q (1 / 4) (by norm_num)).1.trans (triImpl m (fun s => comapIffValuation D k f z (χ ((4 * s) • a))) r _ _
    (((differentiableAtGtTop f hf).mul ((differentiableAtGtTop _ (castGtGt D (AutomorphicForms.kroneckerMapEqTrace D z))).pow k)).div_const _) tendstoGtAtTop r1
    (fun s o => (q s o).2.trans (mul_le_of_le_one_right (by positivity) (b _ (ch.pt _ (s2 s o)).1)))
    (fun s o => (q s (Metric.ball_subset_ball r1 o)).2.trans (mul_le_mul_of_nonneg_left (hε _ (ch.pt _ (s2 s (Metric.ball_subset_ball r1 o))).1
      ⟨(ch.pt _ (s2 s (Metric.ball_subset_ball r1 o))).1.1, s3Impl r r1 s o⟩) (by positivity))) (1 / 4) (by norm_num))
  rwa [mul_one_div_cancel (by norm_num : (4 : ℂ) ≠ 0), one_smul] at this
set_option synthInstance.maxHeartbeats 1000000 in
set_option maxHeartbeats 1000000 in
theorem countablePolynomialAlgebraMap (cn : BasisAevalIdentityCondition) (kroneckerMapEqTrace : ModelClosedConditionCondition) (nm : MvPolynomialTopCondition_10) (uniformPoints_6 : MvPolynomialTopCondition_46) (triImpl : NormedAddCommGroupNormedSpace_16) (addBoundMinpolyIdentity_2 : MvPolynomialTopCondition_13) (logLeFinrank : MvPolynomialTopCondition_30) (dec : MvPolynomialTopCondition_40) (evalBoundInProof : MatrixSubringCondition_19) (mulIdentity_5 : MvPolynomialTopCondition_47)
    (mulIdentityPolynomialIdentity : MvPolynomialTopCondition_117) (mapMapEvalEq : MvPolynomialTopCondition_25) : MvPolynomialTopCondition_69 := fun D₀ y₀ t₀ C₀ n => by
  classical
  obtain ⟨⟨cBImpl, _, -, hB⟩, ⟨cN, _, -, hN⟩, ⟨continuousGtFderiv, hD⟩, ⟨mvPolynomialBound, hC⟩, ⟨countablePolynomial, hP⟩, ⟨algebraMapInProof, hL⟩, ⟨isAdicCompleteSpan, -, hO⟩, cUImpl, -, hU⟩ :=
    mapMapEvalEq D₀ y₀ t₀ C₀ n, mulIdentityPolynomialIdentity D₀ y₀ t₀ C₀ n, dec n, logLeFinrank n, mulIdentityConst mulIdentity_5 n, evalBoundInProof n, uniformPointsValueNonneg kroneckerMapEqTrace nm uniformPoints_6 triImpl n, nm n
  obtain ⟨c₁, p1⟩ : PureShimuraBounds.SizeBounds.PbImpl fun W => (W + (W ^ cN * 2 ^ cUImpl + W ^ cBImpl)) ^ countablePolynomial + W := .subringLinearMap <| show PbImpl _ from by
    repeat first | exact PbImpl.const _ | exact PbImpl.idImpl | apply PbImpl.add | apply PbImpl.mul | apply PbImpl.pow
  obtain ⟨a, p2⟩ : PureShimuraBounds.SizeBounds.PbImpl fun W => (algebraMapInProof * W + 1) * ((W + 1 + (W ^ cBImpl + W ^ cN + isAdicCompleteSpan + 1)) ^ mvPolynomialBound + 3) ^ countablePolynomial + (W + (W + 1 + W ^ cBImpl) ^ continuousGtFderiv) := .subringLinearMap <| show PbImpl _ from by
    repeat first | exact PbImpl.const _ | exact PbImpl.idImpl | apply PbImpl.add | apply PbImpl.mul | apply PbImpl.pow
  obtain ⟨c₂, p3Impl⟩ : PureShimuraBounds.SizeBounds.PbImpl fun M => (3 * M * a + 1) * (isAdicCompleteSpan * M + 3 * M * a * (cN * M) + 2 + 1) := .subringLinearMap <| show PbImpl _ from by
    repeat first | exact PbImpl.const _ | exact PbImpl.idImpl | apply PbImpl.add | apply PbImpl.mul | apply PbImpl.pow
  refine ⟨c₁ + c₂, (), trivial, fun D ι X t s hn b E B k₀ hk => ?_⟩
  have hX := b.2.2.2.2.1
  replace hk := (p1 _ (by omega)).trans ((Nat.pow_le_pow_right (by omega) (Nat.le_add_right _ _)).trans hk)
  dsimp only at hk
  obtain ⟨-, b0Impl, -, b1Impl⟩ := hB D ι X t s hn b E
  obtain ⟨B', eB⟩ : ∃ B', B' = (X + B + 2) ^ cBImpl + (X + 2) ^ cN + isAdicCompleteSpan + 1 := ⟨_, rfl⟩
  obtain ⟨S, s1, s2⟩ := hC D X hn s hX _ 1 B' (maxIdentity D)
  obtain ⟨u, u1, primrecGtUnpair, wittVector⟩ := hP D X hn s hX ((X + 2) ^ cN * 2 ^ cUImpl + (X + 2) ^ cBImpl) k₀ ((insert (aevalIff_2 ι y₀) (S.image (·.2))).filter
    (SecNilIsNilpotentSecData D _)) (fun y m => (Finset.mem_filter.1 m).2) ((Nat.pow_le_pow_left (by omega) _).trans ((Nat.le_add_right _ _).trans hk))
  have s3Impl := (Finset.card_filter_le (insert (aevalIff_2 ι y₀) (S.image (·.2))) (SecNilIsNilpotentSecData D ((X + 2) ^ cN * 2 ^ cUImpl + (X + 2) ^ cBImpl))).trans
    ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ (Finset.card_image_le.trans s1)))
  simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_image] at wittVector
  generalize Finset.card _ = N at wittVector s3Impl
  refine ⟨u, ⟨u1, _, b0Impl.1, mvPolynomialNeZero_2 (wittVector _ ⟨.inl rfl, mulLeMulOfNonnegRightCastLe b0Impl (by omega)⟩)⟩, primrecGtUnpair, fun Γ Y k f C i l L natDegreeEqQ h => ?_⟩
  obtain ⟨i1Impl, i2Impl, i3Impl⟩ := (b1Impl i).2.2.2.2 B l natDegreeEqQ
  refine ⟨valuationLePow cn kroneckerMapEqTrace nm addBoundMinpolyIdentity_2 logLeFinrank dec s L i1Impl i3Impl h (by omega) u1 primrecGtUnpair, fun mvPolynomialInProof hC => ?_⟩
  rcases le_or_gt C 0 with C0 | C0
  · obtain ⟨_, y, m, -⟩ := hC.nonempty
    exact ⟨y, m, C0.trans (mul_nonneg (Real.exp_pos _).le (valueNonneg_87 _ _ _ _))⟩
  obtain ⟨g1, x, x1, x2Impl⟩ := ltIsLUBIffHalfLtSelfMem hC C0
  have g := smulApplySmulEqMul h ((C⁻¹ : ℝ) : ℂ)
  have polynomialMvPolynomial := of_not_not fun n => ((hD D X hn s hX Γ Y l _ k 1 _ L i1Impl i2Impl i3Impl mvPolynomialInProof g g1 x x1 n).trans mulMemOfReal).not_gt x2Impl
  obtain ⟨y, y1Impl, y2, hRLeY⟩ := hN D ι X t s hn b E B _ k _ mvPolynomialInProof g.1.1 i l natDegreeEqQ x x1 g1 polynomialMvPolynomial
  obtain ⟨γ, gcdInProof_2, p, q1Impl, q2Impl, q3Impl, q4Impl⟩ := s2 l y i1Impl (impDenIdentity i3Impl (by omega)) y1Impl.2 (mulLeMulOfNonnegRightCastLe y2 (by omega))
  have gcdInProof_3 := (D.subMembership 3).inv_mem gcdInProof_2
  have z1Impl := locSubtypeEq gcdInProof_3 (mulIdentity_510 q2Impl) ⟨q4Impl.1, q3Impl⟩
  have z2Impl : isAdicCompleteSpan * derivLogDeriv D (arithmeticAction γ⁻¹ p.2) y ≤ 1 := by
    rw [((kroneckerMapEqTrace D _ z1Impl.1).2.2.1 y y1Impl.1).2.2.1, ← arithmeticActionIdentity_37 gcdInProof_2, ← AutomorphicForms.P.arithmeticActionIdentity, mul_inv_cancel, AutomorphicForms.P.arithmeticActionEqEval]
    refine (mul_le_mul_of_nonneg_left q4Impl.2 isAdicCompleteSpan.cast_nonneg).trans ?_
    rw [_root_.one_div_pow, mul_one_div]
    exact div_le_one_of_le₀ (by exact_mod_cast (show isAdicCompleteSpan ≤ B' by omega).trans (Nat.le_self_pow two_ne_zero _)) (by positivity)
  have powMemAddSubmonoid := wittVector p.2 ⟨.inr ⟨p, q1Impl, rfl⟩, mulLeMulOfNonnegRightCastLe (T := (X + 2) ^ cN * 2 ^ cUImpl) ⟨q4Impl.1, fun v o => ((arithmeticActionDistinct gcdInProof_2 y2).2 v o).trans (by
    have w := (hU D hn _ (arithmeticActionMembership (subgroupEquiv_2 gcdInProof_2) y1Impl.1) _ q4Impl.1).2.2.2.1 (isAdicCompleteIdeal (zeroLocusGt v))
    have w1Impl := powZeroTransLeMem q4Impl
    have w2Impl := valueNonneg_24 q4Impl.1 (isAdicCompleteIdeal (zeroLocusGt v))
    rw [((kroneckerMapEqTrace D _ q4Impl.1).2.2.1 _ (arithmeticActionMembership (subgroupEquiv_2 gcdInProof_2) y1Impl.1)).2.2.1] at w
    rw [Nat.cast_mul, mul_assoc]
    refine mul_le_mul_of_nonneg_left (w.trans (mul_le_mul_of_nonneg_right ?_ w2Impl)) (Nat.cast_nonneg _)
    push_cast
    gcongr)⟩ (by omega)⟩
  rw [← arithmeticActionIdentity_17 cn gcdInProof_3 q4Impl.1 (arithmeticActionEqCastGt u1 gcdInProof_3 q4Impl.1)] at powMemAddSubmonoid
  generalize arithmeticAction γ⁻¹ p.2 = z at z1Impl z2Impl powMemAddSubmonoid
  obtain ⟨M, m1, prodEqMul, maxLeMaxRightMap, modelInProof⟩ := zMembership_2 X Y B k k₀ (by omega)
  have hW := (p2 _ (by omega)).trans (Nat.pow_le_pow_left modelInProof a)
  have hM := p3Impl M m1
  rw [← pow_mul] at hW
  dsimp only at hW hM
  generalize 3 * M * a = J at hW hM
  have r1 := Nat.pow_le_pow_left (show X + B + 2 ≤ X + Y + B + k + k₀ + 2 by omega) cBImpl
  have r2 := Nat.pow_le_pow_left (show X + 2 ≤ X + Y + B + k + k₀ + 2 by omega) cN
  have addBound : (algebraMapInProof * k₀ + 1) * (N + 2) ^ countablePolynomial ≤ 2 ^ J := le_trans (Nat.mul_le_mul (by gcongr; omega) (Nat.pow_le_pow_left
    (Nat.add_le_add_right (s3Impl.trans (Nat.succ_le_succ (Nat.pow_le_pow_left (by omega) _))) 2) _)) ((Nat.le_add_right _ _).trans hW)
  have zMod_4 : X + 2 + (X + Y + (X + B + 2) ^ cBImpl + k + 1 + 2) ^ continuousGtFderiv ≤ 2 ^ J :=
    le_trans (Nat.add_le_add (by omega) (Nat.pow_le_pow_left (by omega) _)) ((Nat.le_add_left _ _).trans hW)
  generalize (X + Y + (X + B + 2) ^ cBImpl + k + 1 + 2) ^ continuousGtFderiv = Z at zMod_4 hRLeY
  generalize (N + 2) ^ countablePolynomial = H at addBound powMemAddSubmonoid
  obtain ⟨m, em⟩ : ∃ m, m = isAdicCompleteSpan * k + J * (cN * k) + 2 := ⟨_, rfl⟩
  have hboundaryEq : (2 : ℝ) ^ ((J + 1) * (m + 1)) ≤ Real.exp ((k₀ + k + Real.log (B + Y + 2) + 2) ^ (c₁ + c₂)) := by
    refine (pow_le_pow_left₀ two_pos.le (by linarith [Real.add_one_le_exp 1]) _).trans ((Real.exp_one_pow _).trans_le
      (Real.exp_le_exp.2 (le_trans ?_ (pow_le_pow_left₀ M.cast_nonneg maxLeMaxRightMap _))))
    exact_mod_cast le_trans (by rw [em]; gcongr) (hM.trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_left _ _)))
  have LatticeSubmoduleCondition : (0 : ℝ) < 2 ^ J := by positivity
  by_contra! H
  have := hO D hn _ z y k _ (1 / 2 ^ J) (1 / (2 * 2 ^ m * (2 ^ J) ^ m)) m ⟨aevalMemSubmodule i1Impl, matrixEqOne_38 i2Impl, z1Impl.2, z1Impl.1⟩ y1Impl g.1.1 g1 z2Impl (by positivity)
    ((div_le_one LatticeSubmoduleCondition).2 (one_le_pow₀ one_le_two)) fun x x1 x2Impl => by
      have v1 := (abs_le.1 (hL D hn _ _ _ _ (aevalMemSubmodule i1Impl) (matrixEqOne_38 i2Impl) u1.1.1 (by omega) (by positivity) (fun y m => primrecGtUnpair y m.1) x x1 z z1Impl x2Impl)).1
      have v2 := (mul_le_mul_of_nonneg_right hboundaryEq (valueNonneg_87 _ _ _ _)).trans_lt (H x x1)
      have v3 : ((algebraMapInProof : ℝ) * k₀ + 1) * 1 ≤ 2 ^ J * idealEqLog D k₀ u z := (mul_le_mul_of_nonneg_left powMemAddSubmonoid (by positivity)).trans
        ((mul_assoc _ _ _).symm.trans_le (mul_le_mul_of_nonneg_right (by exact_mod_cast addBound) (valueNonneg_87 _ _ _ _)))
      have gLePow := mul_le_mul_of_nonneg_left v1 LatticeSubmoduleCondition.le
      rw [mul_neg, mul_one_div, mul_div_cancel₀ _ LatticeSubmoduleCondition.ne', mul_sub] at gLePow
      have isDedekindDomainHeightOneSpectrum := mul_le_mul_of_nonneg_right (show 1 ≤ 2 ^ J * idealEqLog D k₀ u x by linarith) (valueNonneg_87 D k f x)
      rw [normRealNormOfNonnegEq C0, div_le_div_iff₀ C0 (by positivity), one_mul]
      refine le_trans ?_ v2.le
      rw [addEqMul_15, show ∀ a b : ℝ, 2 ^ ((J + 1) * (m + 1)) * (a * b) = 2 ^ J * a * b * (2 * 2 ^ m * (2 ^ J) ^ m) from fun a b => by ring]
      gcongr
      linarith
  have e : (2 : ℝ) ^ m = 2 ^ (isAdicCompleteSpan * k) * (2 ^ J) ^ (cN * k) * 4 := by rw [em]; ring
  refine (x2Impl.trans_le (hRLeY.trans (mul_le_mul (pow_le_pow_left₀ (by positivity) (b := 2 ^ J) ?_ _) this (valueNonneg_87 _ _ _ _)
    (by positivity)))).ne' ?_
  · exact_mod_cast le_trans (by omega) zMod_4
  · rw [e, _root_.one_div_pow]
    field_simp
    norm_num
end PureShimura.FixedLocusForms.V
