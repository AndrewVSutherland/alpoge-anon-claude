import P.SpecialClosureComplexity.AdicGaloisRepresentations.PowIdentity

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace PureShimura.GaloisRepresentations.subgroupInProof_6
open Matrix PureShimura.L PureShimura.E.IsRegularIsAdicCompleteCondition Module Filter NumberField
open SubgroupZModCondition (MatrixSubmoduleArithmeticAction isAlgebraicIff MvPolynomialIsHomogeneousCondition_2 subringInProof)
open E (snocLast canonicalHeights_3 CoreConditionGeneralPosition EqvSymCondition)
open SpecialClosureComplexity hiding valuationSubringInProof GeneralPositionImpl InjInjectivePadicValNatData
open AdicIndexBounds (valuationSubringInProof subringInProof_5)
open InvariantKernel (matrixInProof_8)
open A (normIff normBoundInProof_3 adjugateMatrixIffNorm adjoinLeSubmodule normalizerIffMul iffAndCongrLeftMulVecMulVec submatrixIdentity_3 addLeMax_4)
open B (matrixIff_2 existsNumberFieldFinrank)
variable {n l : ℕ} [Fact l.Prime] {D : Dt} {C : D.BaseBaseIsAlgebraicYData} {k : snocLast} {y : MatrixMvPolynomialCondition D.n ℝ} {R : PrimeMatrixLimTopData C k y} {σ : matrixInProof_61 k}

theorem uniformPoints_5 {g : FlipCondition n ℚ_[l]} (h : ‖g - 1‖ ≤ ‖(l : ℚ_[l])‖) (j : ℕ) : ‖g ^ l ^ j - 1‖ ≤ ‖(l : ℚ_[l])‖ ^ (j + 1) := by
  induction j with
  | zero => simpa using h
  | succ j ih =>
    have p := ih.trans (pow_le_of_le_one tendstoGtAtTop.le residueIffSub.le j.succ_ne_zero)
    obtain ⟨c, d, e⟩ := powLeExp_5 (p.trans residueIffSub.le) l
    rw [add_sub_cancel] at e
    rw [pow_succ l, pow_mul, e, add_assoc, add_sub_cancel_left, pow_succ', ← Nat.cast_smul_eq_nsmul ℚ_[l]]
    exact addLeMax_4 ((norm_smul _ _).trans_le (mul_le_mul_of_nonneg_left ih tendstoGtAtTop.le))
      ((norm_mul_le _ _).trans (mul_le_mul (d.trans p) ih (norm_nonneg _) tendstoGtAtTop.le))
theorem powGt_20 {P N j : ℕ} (h : σ ∈ B.K R P) (o : 0 < N) (d : N ∣ P ^ j) : σ ^ N ∈ B.K R N := fun l _ => by
  obtain ⟨i, m, a, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd o.ne' l (Fact.out : l.Prime).ne_one
  rw [map_one, Nat.cast_mul, norm_mul, valuationEqOne_17 a, mul_one, Nat.cast_pow, norm_pow, normIff (by positivity)]
  rcases i with _ | i
  · exact submatrixIdentity_3 (normBoundInProof_8 (B.isNonarchimedeanFactorial R l _)).1 matrixEqN
  · have := (uniformPoints_5 (((normIff (norm_nonneg _)).1 (map_one (R.ϱ l) ▸ h l)).trans (normBoundInProof_102 ((Fact.out : l.Prime).dvd_of_dvd_pow
      (((dvd_pow_self l i.succ_ne_zero).mul_right _).trans d)))) (i + 1)).trans (pow_le_pow_of_le_one tendstoGtAtTop.le residueIffSub.le (Nat.le_succ _))
    rw [map_pow, pow_mul]
    exact (normBoundInProof_31 (this.trans (pow_le_one₀ tendstoGtAtTop.le residueIffSub.le)) m).trans this
theorem limsupENNRealIdentity {u} {g : FlipCondition D.n ℚ_[l]} (m : C.SrcTgtCoreConditionToRData σ.1 y y u) (h : subfieldInProof_3 u g) : g = R.ϱ l σ :=
  tendsto_nhds_unique h (tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _) (fun j => by
    rw [norm_sub_rev, show (u (l ^ j)).map Int.cast = canonicalHeights_3 (isAlgebraicIff (u (l ^ j))) from (flipConditionEq _).symm]
    exact ((normIff (norm_nonneg _)).1 ((R.lim σ u m l).2 _ (pow_pos (Fact.out : l.Prime).pos j))).trans (normBoundInProof_9 dvd_rfl)) rtImpl))
theorem mulEqSubring {V : adjoinFiniteDimensional n ℚ_[l]} {A : FlipCondition n ℚ_[l]} (s : ∀ x ∈ V, A *ᵥ x ∈ V) (h : ∀ x ∈ V, A *ᵥ A *ᵥ x = 0 → A *ᵥ x = 0) :
    ∃ b, 1 ≤ b ∧ ∀ x ∈ V, ∃ z ∈ V, ‖z‖ ≤ b * ‖x‖ ∧ A *ᵥ (x - A *ᵥ z) = 0 := by
  have le : V.map A.mulVecLin ≤ V := Submodule.map_le_iff_le_comap.2 s
  obtain ⟨E, hE⟩ : ∃ E : V.map A.mulVecLin ≃ₗ[ℚ_[l]] V.map A.mulVecLin, ∀ x, (E x).1 = A *ᵥ x.1 := ⟨.ofInjectiveEndo
    (A.mulVecLin.restrict fun x m => ⟨x, le m, rfl⟩) ((injective_iff_map_eq_zero _).2 (by
      rintro ⟨_, x, m, rfl⟩ e; exact Subtype.ext (h x m (congrArg Subtype.val e)))), fun _ => rfl⟩
  let Z := (E.symm.toLinearMap ∘ₗ E.symm.toLinearMap ∘ₗ A.mulVecLin.restrict (p := V) fun x m => ⟨x, m, rfl⟩).toContinuousLinearMap
  refine ⟨max 1 ‖Z‖, le_max_left _ _, fun x m => ⟨Z ⟨x, m⟩, le (Subtype.mem _), (Z.le_opNorm ⟨x, m⟩).trans
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)), ?_⟩⟩
  rw [mulVec_sub, ← hE, ← hE, sub_eq_zero]
  exact (congrArg Subtype.val ((congrArg E (E.apply_symm_apply _)).trans (E.apply_symm_apply ⟨_, x, m, rfl⟩))).symm
variable (R) in
def EvalBallCondition (U : CoeffConstantZeroCondition D.n) (t : MatrixMvPolynomialCondition D.n ℤ) (e : FlipCondition D.n ℂ) (K : snocLast) (𝔰 : adjoinFiniteDimensional D.n ℂ) (N : ℕ) (s : matrixInProof_61 k) (ω : FlipCondition D.n ℂ) : Prop :=
  ∀ p (v : MatrixSubmoduleArithmeticAction p) (σ : matrixInProof_61 k) E x w 𝔱 δ₀ M, v.σ = σ → s⁻¹ * σ ∈ B.K R N → SubAevalIdentityCondition C y U t v E x w 𝔱 δ₀ → subringInProof p M → N ∣ M →
    IsUnitSubmonoidCondition D.L e (matrixInProof_8 (isAlgebraicIff (w M).1))⁻¹ ∧ ∃ τ ∈ matrixInProof_61 K, ∃ g ∈ submonoidInProof_4 D.L e, MulVecLinMatrixCondition D.L e 𝔰 (etaleLam e 𝔱) τ ω ((matrixInProof_8 (isAlgebraicIff (w M).1))⁻¹ * g * 1)
theorem ackMembership (mapDomainEqDegree : RangeFilterFiniteDimensional) (ap : SubmoduleCardCondition_2) (hComputableGt_7 : LieSubCondition_2) (oneLtValuation : NumberFieldMvPolynomialCondition_2) (prodEqZero : MatrixPrimeCondition) (genIdentity : SubfieldSubringCondition) (st : ValuationConditionLieCondition) (ta : subalgebraExpSym) (sl : MvPolynomialSubgroupCondition) {U t B₀ e 𝔰 ω} {K K' : snocLast}
    (rk : ∀ (l : ℕ) [Fact l.Prime], ∀ x ∈ U, submoduleMatrixProjectiveVarieties x ∈ lieSub l C k y) (G : subgroupInProof_4 D y U t B₀) (matrixInProof_6 : CoreConditionGeneralPosition D (aevalIdentity_2 D U)) (F : MatrixOverCondition D U e) (caImpl : TwoNegPosLieSubalgebraData D.L e 𝔰)
    (m : ω ∈ rangeFilter D.L e 𝔰) (fd : FiniteDimensional ℚ K') (kkImpl : K ≤ K') (eK : ∀ i j, e i j ∈ K') (submoduleMatrix_6 : ∀ ν ∈ sNeMass D.L e 𝔰, ∀ i, ν i ∈ K') {r : ℕ}
    (submoduleSubsetSpan : 0 < r) : ∃ l, l.Prime ∧ ¬ l ∣ r ∧ ∀ G₀ : Subgroup (matrixInProof_61 k), G₀.index ≠ 0 → ∃ j, ∃ s ∈ G₀, EvalBallCondition R U t e K 𝔰 (l ^ j) s ω := by
  obtain ⟨smImpl, -, -, sc, coeffIffRange, -⟩ := (st D U y G.evalInProof_2.1.1).2.2 e F
  obtain ⟨l, _, ν, τ, a₀, caInProof, mulMemToSubmodule, normLeR, supportEqUpdate, m₀, z₀, g₀, i₀, t₀⟩ := (mapDomainEqDegree D.n).choose_spec D.L e 𝔰 (detNeZero D.mem) smImpl caImpl ω m K' r fd submoduleSubsetSpan eK submoduleMatrix_6
  obtain ⟨a, sumLeMul, m₁, z₁⟩ : ∃ a : MatrixMvPolynomialCondition D.n ℚ_[l], ‖a‖ ≤ 1 ∧ ν.κ ∘ a ∈ caInProof ∧ ∀ b, e *ᵥ b = b → ad D.L ℂ (ν.κ ∘ a) *ᵥ b = 0 → b ∈ caInProof := by
    obtain ⟨j, hj⟩ := (evalEqZero_8 (l := l) ‖a₀‖ one_pos).exists
    refine ⟨(l : ℚ_[l]) ^ j • a₀, by rw [norm_smul, norm_pow]; exact hj.le, mapMulKeyHconnEq (κ := ν.κ) _ a₀ ▸ caInProof.smul_mem _ m₀, fun b p q => z₀ b p ?_⟩
    rw [mapMulKeyHconnEq, matrixMapSmulEq, smul_mulVec] at q
    exact (smul_eq_zero.1 q).resolve_left ((map_ne_zero _).2 (pow_ne_zero _ analyticAtInProof))
  choose e' he using fun i j => normLeR _ (eK i j)
  obtain rfl : e = (of e').map ν.κ := Matrix.ext fun i j => (he i j).symm
  generalize of e' = π at *
  obtain ⟨V, rangeIff_2⟩ : ∃ V : adjoinFiniteDimensional D.n ℚ_[l], ∀ b, b ∈ V ↔ π.map ν.κ *ᵥ (ν.κ ∘ b) = ν.κ ∘ b := ⟨LinearMap.eqLocus π.mulVecLin .id, fun b => by
    rw [← mapMulVecEq]; exact ν.κ.injective.comp_left.eq_iff.symm⟩
  have pV : ∀ b, π *ᵥ b ∈ V := fun b => by rw [rangeIff_2, mapMulVecEq, mulVec_mulVec, smImpl.1]
  have sV : Lie.Sub D.L V := fun a p b q => by
    rw [rangeIff_2, Lie.colIdentity, piEqSumUnivSumMemEq, mulVec_mulVec, ← smImpl.2.2.1 _ ((rangeIff_2 a).1 p), ← mulVec_mulVec, (rangeIff_2 b).1 q]
  have A₀ := submonoidClosureInduction_2 i₀
  obtain ⟨s₀, p₀, e₀⟩ := t₀.1.ge m₁
  have zMod_34 : a ∈ V := by rw [rangeIff_2, ← e₀]; exact mulVecMulVecIsUnitEq A₀ ((caImpl.1 _).1 p₀).1
  have hRangeIffIdentity : ∀ b ∈ V ⊓ kroneckerMapEqTrace D.L a, ν.κ ∘ b ∈ caInProof := fun b q => z₁ _ ((rangeIff_2 b).1 q.1) ((piEqSumUnivSumMemEq _ _).symm.trans (mvPolynomialInProof.2 q.2))
  obtain ⟨β, b1Impl, hβ⟩ := mulEqSubring (sV a zMod_34) fun x p q => by
    have i := coeUnitsInvUnits A₀
    have j : g₀⁻¹ *ᵥ (ν.κ ∘ a) = s₀ := by rw [← e₀, mulVecLin_apply, mulVec_mulVec, (lamGt A₀.1).2, one_mulVec]
    have u : ∀ x ∈ V, (ad D.L ℂ s₀ * π.map ν.κ) *ᵥ g₀⁻¹ *ᵥ (ν.κ ∘ x) = g₀⁻¹ *ᵥ (ν.κ ∘ (ad D.L ℚ_[l] a *ᵥ x)) := fun x p => by
      rw [← mulVec_mulVec, mulVecMulVecIsUnitEq i ((rangeIff_2 x).1 p), piEqSumUnivSumMemEq, mulVecMulVecEq i ((rangeIff_2 a).1 zMod_34) ((rangeIff_2 x).1 p), j]
    have := valueEqZero_233 (caImpl.2 s₀ p₀) (x := g₀⁻¹ *ᵥ (ν.κ ∘ x)) (by rw [u x p, u (ad D.L ℚ_[l] a *ᵥ x) (sV a zMod_34 x p), mvPolynomialInProof.2 q, mulVec_zero])
    exact mvPolynomialInProof.1 (eq_zero_of_mulVec_eq_zero ((isUnit_iff_isUnit_det _).1 i.1).ne_zero ((u x p).symm.trans this))
  obtain ⟨x₀, valuationBound, ex⟩ : a ∈ (Submodule.span ℚ_[l] {a | ∃ g, submoduleInProof_23 D.L (R.ϱ l g) a}).map π.mulVecLin := by
    letI := ν.κ.toAlgebra
    refine E7.xMemV (B := ℂ) (etaleLamLeS (U := U) (fun b q => ?_) (coeffIffRange.ge ⟨_, (rangeIff_2 a).1 zMod_34⟩))
    rw [← matrixInProof_58 (κ := ν.κ)]
    refine (Submodule.mem_comap (f := (π.map ν.κ).mulVecLin)).1 (sMembership_18 _ ?_ (rk l b q))
    rintro _ ⟨o, p, u, g, c, ⟨ρ, f, mk⟩, lm, hSupportMonomialIdentity_2, rfl⟩
    obtain ⟨z, hz⟩ := sc o p
    rw [Submodule.mem_comap, mulVecLin_apply, mapMulVecEq, B.canonicalHeightsEqMatrix, mulVec_mulVec, hz, smul_mulVec, ← mapMulVecEq]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, ⟨c, Submodule.subset_span ⟨⟨ρ, matrixIff_2.2 f⟩,
      limsupENNRealIdentity (R := R) (σ := ⟨ρ, matrixIff_2.2 f⟩) mk lm ▸ hSupportMonomialIdentity_2⟩, rfl⟩, rfl⟩)
  refine ⟨l, Fact.out, mulMemToSubmodule, fun G₀ ixImpl => ?_⟩
  have := tendstoGtAtTop (l := l)
  obtain ⟨s, ms, δ, d0, hs⟩ := ap _ D.L l ⟨_, D.mem⟩ _ (R.ϱ l) G₀ (B.isNonarchimedeanFactorial R l) ixImpl x₀ valuationBound (‖(l : ℚ_[l])‖ ^ 3 / (β ^ 4 * (‖π‖ + 1))) (by positivity)
  obtain ⟨j, j1Impl, j2Impl⟩ := ((evalEqZero_8 (l := l) 1 d0).and (eventually_ge_atTop 2)).exists
  refine ⟨j, s, ms, fun p v σ E x w 𝔱 δ₀ M mvPolynomialInProof_9 cn h lv matrixInProof_35 => ?_⟩
  obtain ⟨W, -, w2Impl, -, submoduleInProof_20, hValuationEqMax⟩ := detLog prodEqZero st genIdentity R G matrixInProof_6 F mvPolynomialInProof_9 h (fun q : l = p => (Fact.out : l.Prime).ne_one ((Nat.coprime_self l).1
    (Nat.Coprime.coprime_dvd_left ((dvd_pow_self l (by omega)).trans matrixInProof_35) (q ▸ lv.2.2)))) ν.κ
  obtain ⟨le, _, z, f, d, -, T⟩ := (tor ta D).choose_spec h
  obtain ⟨-, ca', -⟩ := sl D U y _ 𝔱 _ z f d G.evalInProof_2.1.1 F T le
  obtain ⟨a', c, hSupportMonomialIdentity_2, c0, ofRealHomInProof_4⟩ := hs _ (B.isNonarchimedeanFactorial R l σ) fun i i' => ((B.mulIff_12.2 cn l i i').trans (normBoundInProof_9 dvd_rfl)).trans (by linarith)
  obtain ⟨g, g1, g2⟩ := hComputableGt_7 _ D.L l ⟨_, D.mem⟩ V β a zMod_34 _ (pV a') sV b1Impl sumLeMul (fun b q b' q' => mvPolynomialInProof.1 (by
    obtain ⟨u, u1, primrecGtUnpair⟩ := t₀.1.ge (hRangeIffIdentity b q)
    obtain ⟨u', wittVector, u4⟩ := t₀.1.ge (hRangeIffIdentity b' q')
    refine (piEqSumUnivSumMemEq (κ := ν.κ) _ _).trans ?_
    rw [← primrecGtUnpair, ← u4]
    exact (mulVecMulVecEq A₀ ((caImpl.1 _).1 u1).1 ((caImpl.1 _).1 wittVector).1).symm.trans (by rw [((caImpl.1 _).1 wittVector).2 _ u1, mulVec_zero]))) hβ (by
    rw [← ex, mulVecLin_apply, ← mulVec_sub]
    rw [lt_div_iff₀ (by positivity)] at ofRealHomInProof_4
    nlinarith [mul_le_mul_of_nonneg_left (A.normBoundInProof_12 π (a' - x₀)) (by positivity : 0 ≤ β ^ 4), mul_nonneg (norm_nonneg (a' - x₀))
      (by positivity : 0 ≤ β ^ 4)])
  have inrLeValuation := fun g (g1 : ValuationSubringRelativeInequality D.L V g) => addMemSubgroup (κ := ν.κ) g1 fun b q => show Commute (ν.κ.mapMatrix _) _ from
    algebraMapIdentity_2 ν.κ b ▸ smImpl.2.2.1 _ ((rangeIff_2 b).1 q)
  obtain ⟨x1, x2Impl⟩ := hValuationEqMax M lv
  have subtypeRange := lamGt w2Impl.1.1.1
  rw [← B.canonicalHeightsEqMatrix ν.κ]
  refine ⟨coeUnitsInvUnits x1.decreasingByInProof, τ, matrixIff_2.2 fun b q => let ⟨c, u⟩ := normLeR b (kkImpl q); u ▸ supportEqUpdate c, _, mul_mem (mul_mem (x1.withLpEqStar oneLtValuation w2Impl (norm_sub_rev W _ ▸
    x2Impl ((pow_dvd_pow _ j2Impl).trans matrixInProof_35))) ((inrLeValuation g g1).withLpEqStar oneLtValuation (inrLeValuation 1 A.normIffNoncommRing) (A.normBoundInProof_23 g1))) i₀, ?_⟩
  convert decreasingByMapMul supportEqUpdate caImpl ca' A₀ t₀ (w2Impl.fderivIdentity.mul (inrLeValuation g g1)) (etaleLamLeS fun b q => ?_) using 1
  · rw [← evalIff_3 x1.1.1.1, mul_one, inv_one, mul_one, ← mul_assoc, ← Matrix.map_mul, ← Matrix.map_mul, ← mul_assoc, ← mul_assoc,
      (lamGt x1.1.1.1).2, one_mul]
  obtain ⟨a'', rfl⟩ : ∃ b, a' = W *ᵥ b := ⟨W⁻¹ *ᵥ a', by rw [mulVec_mulVec, subtypeRange.1, one_mulVec]⟩
  have u1 : a'' ∈ flipCondition l 𝔱 := (leAntisymmKerEq T).le (iffAndCongrLeftMulVecMulVec.2 (by
    have := valueEqZero_136 hSupportMonomialIdentity_2 (submoduleInProof_20 _ ((T.ker _).1.2 (valueEqZero_5 _)))
    rw [matrixMapSmulEq, smul_mulVec, smul_eq_zero_iff_right c0, ← MvPolynomialIsHomogeneousCondition.colIdentity w2Impl.1.1.2] at this
    rw [mulVecDotProductEq, eq_zero_of_mulVec_eq_zero ((isUnit_iff_isUnit_det _).1 w2Impl.1.1.1).ne_zero this, neg_zero]))
  have primrecGtUnpair : ∀ b, ν.κ ∘ (π *ᵥ W *ᵥ b) = W.map ν.κ *ᵥ π.map ν.κ *ᵥ (ν.κ ∘ b) := fun b => by
    rw [mapMulVecEq, mapMulVecEq, mulVec_mulVec, mulVec_mulVec, w2Impl.decreasingByInProof.2.1]
  have wittVector := fun b (q : b ∈ flipCondition l 𝔱) => (ca'.1 _).1 ⟨_, integralBoundMembership_7 (κ := ν.κ) q, rfl⟩
  obtain ⟨c', i, j'⟩ := g2.ge ⟨pV (W *ᵥ submoduleMatrixProjectiveVarieties b), mvPolynomialInProof.1 ((piEqSumUnivSumMemEq (κ := ν.κ) _ _).trans (by
    rw [primrecGtUnpair, primrecGtUnpair]
    exact (mulVecMulVecEq w2Impl.decreasingByInProof (wittVector _ u1).1 (wittVector _ (submoduleSubsetSpanMem_2 q)).1).symm.trans ((congrArg _ ((wittVector _ (submoduleSubsetSpanMem_2 q)).2 _ ⟨_, integralBoundMembership_7 u1, rfl⟩)).trans
      (mulVec_zero _))))⟩
  refine ⟨_, hRangeIffIdentity c' i, ?_⟩
  rw [mulVecLin_apply, ← mapMulVecEq, ← mulVec_mulVec, show g *ᵥ c' = _ from j', mapMulVecEq, primrecGtUnpair, mulVec_mulVec, evalIff_3 w2Impl.1.1.1, (lamGt w2Impl.decreasingByInProof.1).2,
    one_mulVec, matrixInProof_58]

theorem uniformBoundsArtinLSeries (mapDomainEqDegree : EqvSymCondition → RangeFilterFiniteDimensional) (ap : SubmoduleCardCondition_2) (hComputableGt_7 : LieSubCondition_2) (oneLtValuation : NumberFieldMvPolynomialCondition_2) (jd : RangeFilterMatrixCondition) (wf : ArithmeticBoundConditionCondition) (prodEqZero : MatrixPrimeCondition) (genIdentity : SubfieldSubringCondition) (st : ValuationConditionLieCondition) (ta : subalgebraExpSym) (sl : MvPolynomialSubgroupCondition)
    (S : EvenAevalIdentityValuationData) : ArtinLSeriesCondition_6 S := by
  refine fun ch rk ty D => ⟨0, fun k y R U t B₀ ikImpl G e K G₀ F fd ixImpl => ?_⟩
  by_cases h : ∃ p, ∃ v : MatrixSubmoduleArithmeticAction p, ∃ E x w 𝔱 δ₀, SubAevalIdentityCondition (S.C D) y U t v E x w 𝔱 δ₀
  swap
  · exact ⟨1, 1, one_mem _, one_pos, fun p v _ E x w 𝔱 δ₀ _ _ _ q => (h ⟨p, v, E, x, w, 𝔱, δ₀, q⟩).elim⟩
  obtain ⟨_, _, _, _, _, 𝔱, _, h⟩ := h
  obtain ⟨le, _, z, f, d, -, T⟩ := (tor ta D).choose_spec h
  obtain ⟨-, caImpl, -, -, iooCarrier, sF⟩ := sl D U y e 𝔱 _ z f d G.evalInProof_2.1.1 F T le
  have smImpl := ((st D U y G.evalInProof_2.1.1).2.2 e F).1
  obtain ⟨⟨Ω, -, oneMemPow, evalEqFderiv⟩, -⟩ := (wf D.n).choose_spec D.L e _ (detNeZero D.mem) smImpl caImpl
  haveI := (detIdentity_2 T).1
  have key : ∀ r > 0, ∃ P > 0, P.Coprime r ∧ ∀ G₀ : Subgroup (matrixInProof_61 k), G₀.index ≠ 0 → ∃ N j, N ∣ P ^ j ∧ ∃ s ∈ G₀,
      ∀ ω ∈ Ω, EvalBallCondition R U t e K (etaleLam e 𝔱) N s ω := by
    clear evalEqFderiv
    induction Ω using Finset.cons_induction with
    | empty => exact fun r _ => ⟨1, one_pos, by simp, fun G₀ _ => ⟨1, 0, dvd_rfl, 1, one_mem _, by simp⟩⟩
    | cons ω Ω _ ih =>
      intro r tendstoGtAtTop
      obtain ⟨l, lp, mulMemToSubmodule, a⟩ := ackMembership (R := R) (mapDomainEqDegree ch) ap hComputableGt_7 oneLtValuation prodEqZero genIdentity st ta sl (rk D y k U ikImpl G.evalInProof_2.1) G (ty D U y G.evalInProof_2.1).1 F caImpl (oneMemPow (Finset.mem_cons_self _ _))
        inferInstance (le_sup_right : K ≤ _ ⊔ K) (fun i j => le_sup_left (b := K) (iooCarrier i j)) (fun ν m i => le_sup_left (b := K) (sF ν m i)) tendstoGtAtTop
      obtain ⟨P, P0, cp, b⟩ := ih (fun _ m => oneMemPow (Finset.mem_cons_of_mem m)) (r * l) (Nat.mul_pos tendstoGtAtTop lp.pos)
      have LatticeSubmoduleCondition := Nat.mul_pos lp.pos P0
      refine ⟨l * P, LatticeSubmoduleCondition, (lp.coprime_iff_not_dvd.2 mulMemToSubmodule).mul_left cp.coprime_mul_right_right, fun G₀ ixImpl => ?_⟩
      obtain ⟨j, g, lamBinEntropy, hg⟩ := a _ (Subgroup.index_inf_ne_zero ixImpl (B.indexDistinct R LatticeSubmoduleCondition).1)
      obtain ⟨N, i, sumSubDistribSubEqAddNegGt, s, ms, hs⟩ := b _ (Subgroup.index_inf_ne_zero ixImpl (B.indexDistinct R (pow_pos lp.pos j)).1)
      obtain ⟨u, v, e⟩ := Nat.isCoprime_iff_coprime.2 ((cp.coprime_mul_left_right.pow i j).coprime_dvd_left sumSubDistribSubEqAddNegGt)
      have p1 := zpow_mem (powGt_20 lamBinEntropy.2 (Nat.pos_of_dvd_of_pos sumSubDistribSubEqAddNegGt (pow_pos P0 i)) (sumSubDistribSubEqAddNegGt.trans (pow_dvd_pow_of_dvd (dvd_mul_left P l) i))) u
      have p2 := zpow_mem (powGt_20 lamBinEntropy.2 (pow_pos lp.pos j) (pow_dvd_pow_of_dvd (dvd_mul_right l P) j)) v
      have p3Impl : g = (g ^ N) ^ u * (g ^ l ^ j) ^ v := by
        rw [← zpow_natCast, ← zpow_natCast, ← _root_.zpow_mul, ← _root_.zpow_mul, ← _root_.zpow_add, mul_comm _ u, mul_comm _ v, e, zpow_one]
      refine ⟨l ^ j * N, j + i, pow_add (l * P) j i ▸ mul_dvd_mul (pow_dvd_pow_of_dvd (dvd_mul_right l P) j) (sumSubDistribSubEqAddNegGt.trans
        (pow_dvd_pow_of_dvd (dvd_mul_left P l) i)), s * (g ^ N) ^ u, G₀.mul_mem ms.1 (zpow_mem (G₀.pow_mem lamBinEntropy.1 N) u), fun ω' m p v σ E x w 𝔱 δ₀ M q c h lv matrixInProof_35 => ?_⟩
      generalize (g ^ N) ^ u = a₁ at *
      rcases Finset.mem_cons.1 m with rfl | m
      · refine hg p v σ E x w 𝔱 δ₀ M q ?_ h lv ((dvd_mul_right _ _).trans matrixInProof_35)
        rw [p3Impl]
        simpa [mul_assoc] using mul_mem (mul_mem (inv_mem p2) ((inferInstance : (B.K R _).Normal).conj_mem' _ ms.2 a₁)) (B.monotoneLe_2 (dvd_mul_right _ _) c)
      · exact hs ω' m p v σ E x w 𝔱 δ₀ M q (by simpa [mul_assoc] using mul_mem p1 (B.monotoneLe_2 (dvd_mul_left _ _) c)) h lv ((dvd_mul_left _ _).trans matrixInProof_35)
  obtain ⟨P, P0, -, a⟩ := key 1 one_pos
  obtain ⟨N, j, sumSubDistribSubEqAddNegGt, s, ms, hs⟩ := a G₀ ixImpl
  exact ⟨N, s, ms, Nat.pos_of_dvd_of_pos sumSubDistribSubEqAddNegGt (pow_pos P0 j), fun p v σ E x w divisorsInProof_3 δ₀ q n c h => fin jd smImpl caImpl evalEqFderiv fun ω m =>
    ⟨decreasingByEqOne, hs ω m p v σ E x w divisorsInProof_3 δ₀ _ q (B.mulIff_12.1 c) h (subringInProof_30 v.hp.1 h.1 n) (dvd_mul_left _ _)⟩⟩

end PureShimura.GaloisRepresentations.subgroupInProof_6
