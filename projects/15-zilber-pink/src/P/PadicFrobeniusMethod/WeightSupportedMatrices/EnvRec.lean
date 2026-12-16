import P.PadicFrobeniusMethod.WeightSupportedMatrices.IntegralIdentityIdentity
import P.PadicFrobeniusMethod.EffectiveSizeLevels.AnalyticAtFderivCondition
import P.PadicFrobeniusMethod.WeightSupportedMatrices.EnvRec2
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PureShimuraBounds.EffectiveWitnesses.MvPolynomialCarrier_2]
set_option autoImplicit false
noncomputable section
namespace PureShimura.PadicFrobenius
open Matrix Dt
open SubgroupZModCondition (MatrixSubmoduleArithmeticAction subringInProof Eqv isAlgebraicIff MvPolynomialIsHomogeneousCondition_2 natDegreeBound)
theorem matrixSubring_36 (isAdicCompleteIdeal_2 hCoeffIdentity_6 c₀ : ℕ) : PureShimuraBounds.Y.matrixInProof_7 ((PureShimuraBounds.Y.subringInProof_5 isAdicCompleteIdeal_2).depGt ((PureShimuraBounds.Y.subringInProof_5 hCoeffIdentity_6).depGt (PureShimuraBounds.Y.subringInProof_5 c₀))) (PureShimuraBounds.Y.mvPolynomialInProof_3 1) PureShimuraBounds.Y.subringInProof_5 fun d => ∀ (X : ℝ) (r N B : ℕ), 2 ≤ X → ((B + 2 : ℕ) : ℝ) ≤ X → 0 < r → 0 < N → 0 < c₀ →
    Real.log r ≤ X ^ isAdicCompleteIdeal_2 → N ≤ (B + 2) ^ hCoeffIdentity_6 → Le X (Real.log (r * N * c₀ : ℕ)) d :=
  ⟨_, fun X r N B hX hB tendstoGtAtTop n0 c0 hr hN => ((Le.add (i := isAdicCompleteIdeal_2) ⟨hX, Real.log_natCast_nonneg r, hr⟩
    ((Le.valuationIdentity_7 (i := 1) ⟨hX, Nat.cast_nonneg _, by rwa [pow_one]⟩ hCoeffIdentity_6).nonnegativeInProof hN)).add (Le.c hX c₀)).subringLinearMap (Real.log_natCast_nonneg _) (by
      rw [Nat.cast_mul, Nat.cast_mul, Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity)]
      linarith [Real.log_le_self (N.cast_nonneg (α := ℝ)), Real.log_le_self (c₀.cast_nonneg (α := ℝ))])⟩
theorem matrixSubring_30 (r₀ hCoeffIdentity_6 dvdRflMk ofNatCond_2 cS : ℕ) : PureShimuraBounds.Y.matrixInProof_7 ((PureShimuraBounds.Y.subringInProof_5 r₀).depGt ((PureShimuraBounds.Y.subringInProof_5 hCoeffIdentity_6).depGt ((PureShimuraBounds.Y.subringInProof_5 dvdRflMk).depGt ((PureShimuraBounds.Y.subringInProof_5 ofNatCond_2).depGt (PureShimuraBounds.Y.subringInProof_5 cS))))) (PureShimuraBounds.Y.mvPolynomialInProof_3 1) PureShimuraBounds.Y.subringInProof_5 fun d => ∀ (Z : ℝ) (p B N m N' : ℕ), Le Z p 1 → Le Z (B + 2 : ℕ) 1 → N ≤ (B + 2) ^ hCoeffIdentity_6 →
    m ≤ p ^ ofNatCond_2 → (N' : ℝ) ≤ (N * p + Real.log (((r₀ * N) ^ (r₀ * N * p) ^ dvdRflMk) ^ m : ℕ)) ^ cS → Le Z N' d :=
  ⟨_, fun Z p B N m N' hp hB hN hm h =>
    have n := (hB.valuationIdentity_7 hCoeffIdentity_6).nonnegativeInProof hN
    have a := (Le.c hp.1 r₀).dNotMemAdjoin n
    (((n.mul hp).add (((((a.dNotMemAdjoin hp).valuationIdentity_7 dvdRflMk).dNotMemAdjoin ((hp.valuationIdentity_7 ofNatCond_2).nonnegativeInProof hm)).dNotMemAdjoin a).subringLinearMap (Real.log_natCast_nonneg _)
      (by rw [← pow_mul]; exact logBound_111 _ _))).pow cS).subringLinearMap N'.cast_nonneg h⟩
theorem fLePow_3 (d₀ hCoeffIdentity_6 cN countablePolynomial cH ratFunc_6 isAdicCompleteSpan continuousGtFderiv c matrixInProof_11 cBImpl : ℕ) : PureShimuraBounds.Y.matrixInProof_7 ((PureShimuraBounds.Y.subringInProof_5 d₀).depGt ((PureShimuraBounds.Y.subringInProof_5 hCoeffIdentity_6).depGt ((PureShimuraBounds.Y.subringInProof_5 cN).depGt ((PureShimuraBounds.Y.subringInProof_5 countablePolynomial).depGt ((PureShimuraBounds.Y.subringInProof_5 cH).depGt ((PureShimuraBounds.Y.subringInProof_5 ratFunc_6).depGt ((PureShimuraBounds.Y.subringInProof_5 isAdicCompleteSpan).depGt ((PureShimuraBounds.Y.subringInProof_5 continuousGtFderiv).depGt ((PureShimuraBounds.Y.subringInProof_5 c).depGt ((PureShimuraBounds.Y.subringInProof_5 matrixInProof_11).depGt (PureShimuraBounds.Y.subringInProof_5 cBImpl))))))))))) (PureShimuraBounds.Y.mvPolynomialInProof_3 1) PureShimuraBounds.Y.subringInProof_5 fun d => ∀ (Z : ℝ) (p B N N' b f : ℕ), 1 < p → Le Z p 1 → Le Z (B + 2 : ℕ) 1 →
    N ≤ (B + 2) ^ hCoeffIdentity_6 → Le Z N' d₀ → p ^ b ≤ (N' * p) ^ cN → f ≤ p ^ countablePolynomial → ∀ n, n = countablePolynomial * (b + 1) → ∀ N₀,
    N₀ = p ^ (2 * n) * N' * p ^ (2 * n) → Le Z ((ratFunc_6 * countablePolynomial * ((2 * n * p + 2) ^ cH + 1) * p ^ (n + 1)) ^ isAdicCompleteSpan + N₀ +
      (N₀ + 2) ^ continuousGtFderiv * p ^ c + ((N₀ + 2) ^ continuousGtFderiv + (c + 1) * (f * matrixInProof_11)) + (N * p) ^ cBImpl : ℕ) d :=
  ⟨_, fun Z p B N N' b f h1 hp hB hN h' hb hf n e N₀ e' =>
    have k := Le.c hp.1
    have existsIsUnitFactorial_2 : Le Z (p ^ n : ℕ) _ := (((((h'.dNotMemAdjoin hp).valuationIdentity_7 cN).nonnegativeInProof hb).dNotMemAdjoin hp).valuationIdentity_7 countablePolynomial).nonnegativeInProof (by rw [e, ← pow_succ, ← pow_mul, mul_comm])
    have p2 : Le Z (p ^ (2 * n) : ℕ) _ := (existsIsUnitFactorial_2.valuationIdentity_7 2).nonnegativeInProof (by rw [← pow_mul, mul_comm])
    have n0 : Le Z N₀ _ := ((p2.dNotMemAdjoin h').dNotMemAdjoin p2).nonnegativeInProof e'.le
    have d := (n0.sumLeMul (k 2)).valuationIdentity_7 continuousGtFderiv
    ((((((((k ratFunc_6).dNotMemAdjoin (k countablePolynomial)).dNotMemAdjoin ((((((k 2).dNotMemAdjoin (existsIsUnitFactorial_2.nonnegativeInProof (Nat.lt_pow_self h1).le)).dNotMemAdjoin hp).sumLeMul (k 2)).valuationIdentity_7 cH).sumLeMul (k 1))).dNotMemAdjoin
      ((existsIsUnitFactorial_2.dNotMemAdjoin hp).nonnegativeInProof (pow_succ p n).le)).valuationIdentity_7 isAdicCompleteSpan).sumLeMul n0).sumLeMul (d.dNotMemAdjoin (hp.valuationIdentity_7 c))).sumLeMul
      (d.sumLeMul ((k (c + 1)).dNotMemAdjoin (((hp.valuationIdentity_7 countablePolynomial).nonnegativeInProof hf).dNotMemAdjoin (k matrixInProof_11))))).sumLeMul ((((hB.valuationIdentity_7 hCoeffIdentity_6).nonnegativeInProof hN).dNotMemAdjoin hp).valuationIdentity_7 cBImpl)⟩
theorem envRec : TopConditionCondition_6 := by
  rintro S ⟨env, rec, root, depGtSubring, grp, red, withLpEqStar, base, rat, selPara, oneBound, tor, pass, mvPolynomialEqAeval_2, theta, -, den, ord, -, evalEqSum⟩ subgroupCondition hb addBoundSel tendstoGtCoeff small
    isOpenMemTarget selGrpGrp valuationSubringValuation D selImpl hcAnd r₀ hr h2
  obtain ⟨g, c1, ζ, z1Impl, env⟩ := env D selImpl
  obtain ⟨matrixInProof_11, ζ', hR, z2Impl, rec⟩ := rec D selImpl
  obtain ⟨gam_2, hT, root⟩ := root D (3 * r₀) (by omega)
  obtain ⟨z, powMemAddSubmonoid, finCasesExacts⟩ := matrixSubring_15 z1Impl z2Impl
  obtain ⟨ratFunc_6, hY, depGtSubring⟩ := depGtSubring D _ g selImpl
  obtain ⟨c2, -, grp⟩ := grp D _ g selImpl
  obtain ⟨c3Impl, h3, withLpEqStar⟩ := withLpEqStar D _ g selImpl
  obtain ⟨ofNatCond, -, base⟩ := base D _ g selImpl
  obtain ⟨ofNatCond_2, -, rat⟩ := rat D _ g selImpl
  obtain ⟨dvdRflAlg, -, selPara⟩ := selPara D _ g selImpl
  obtain ⟨dvdRflMk, -, oneBound⟩ := oneBound D _ g selImpl
  obtain ⟨htFinrankBound, -, tor⟩ := tor g.tosubmoduleInProof_7
  obtain ⟨countablePolynomial, hP, pass⟩ := pass D _ g selImpl
  obtain ⟨mkHu, -, mvPolynomialEqAeval_2⟩ := mvPolynomialEqAeval_2 D _ g selImpl
  obtain ⟨isAdicCompleteSpan, -, ord⟩ := ord D _ g selImpl
  obtain ⟨valuePosOneNeZero, -, red⟩ := red D _ g selImpl
  obtain ⟨arithmeticConstantTuple_3, -, addBoundSel⟩ := addBoundSel D _ g selImpl
  obtain ⟨hAddCommIdentity, -, tendstoGtCoeff⟩ := tendstoGtCoeff D _ g selImpl
  obtain ⟨cS, -, small⟩ := small valuationSubringValuation D _ g selImpl
  obtain ⟨cN, -, isOpenMemTarget⟩ := isOpenMemTarget D _ g selImpl
  obtain ⟨cBImpl, -, selGrpGrp⟩ := selGrpGrp D _ g selImpl
  obtain ⟨isAdicCompleteIdeal_2, subgroupCondition⟩ := subgroupCondition D selImpl hcAnd g z powMemAddSubmonoid
  obtain ⟨cH, hb⟩ := hb D selImpl hcAnd
  obtain ⟨hCoeffIdentity_6, theta⟩ := theta D
  obtain ⟨continuousGtFderiv, den⟩ := den D
  obtain ⟨c0, hc0⟩ : ∃ c0, c0 = c1 + matrixInProof_11 + ratFunc_6 + c2 + c3Impl + ofNatCond + ofNatCond_2 + dvdRflAlg + dvdRflMk + htFinrankBound + countablePolynomial + mkHu + isAdicCompleteSpan + valuePosOneNeZero + arithmeticConstantTuple_3 + hAddCommIdentity + cS + cN + cBImpl +
    cH + r₀ := ⟨_, rfl⟩
  have := PureShimuraBounds.Y.RelativeInequalityAt.differentiableOnGtEval hc0.le
  obtain ⟨d1, b1Impl⟩ := matrixSubring_36 isAdicCompleteIdeal_2 hCoeffIdentity_6 c0.factorial
  obtain ⟨d2, b2Impl⟩ := matrixSubring_30 r₀ hCoeffIdentity_6 dvdRflMk ofNatCond_2 cS
  obtain ⟨d3, b3Impl⟩ := fLePow_3 d2 hCoeffIdentity_6 cN countablePolynomial cH ratFunc_6 isAdicCompleteSpan continuousGtFderiv (gam_2 * (countablePolynomial * matrixInProof_11)) matrixInProof_11 cBImpl
  refine ⟨gam_2 * (countablePolynomial * matrixInProof_11), d1 + isAdicCompleteIdeal_2 + d3, by positivity, fun y k hη U t B smImpl ikImpl ho gen logDetGt hB => ?_⟩
  intro X
  have hX : ((B + 2 : ℕ) : ℝ) ≤ X := by
    push_cast
    linarith [ho.1, (Module.finrank ℚ k).cast_nonneg (α := ℝ)]
  have hX2 : 2 ≤ X := le_trans (by exact_mod_cast Nat.le_add_left 2 B) hX
  have isSymmOneUnivIdentity := mulIdentity_32 gen.1.2.2 fun a h => valueEqZero_166 (gen.2.2.1 a h)
  obtain ⟨θ, N, hN, polynomialMvPolynomial⟩ := theta y gen.1.1 t B hB isSymmOneUnivIdentity
  obtain ⟨r, k₁, existsNumberFieldFinrank, tendstoGtAtTop, aevalIdentity_14, mulMemToSubmodule, fr, comapInProof, subgroupCondition⟩ := subgroupCondition y k hη U t B ikImpl ho gen logDetGt hB
  refine ⟨r * N * c0.factorial, k₁, existsNumberFieldFinrank, Nat.mul_pos (Nat.mul_pos tendstoGtAtTop polynomialMvPolynomial.1.1) c0.factorial_pos,
    (b1Impl X r N B hX2 hX tendstoGtAtTop polynomialMvPolynomial.1.1 c0.factorial_pos mulMemToSubmodule hN).up (by omega), fr.trans (Nat.mul_le_mul_right _ (by omega)),
    fun q a b => ((comapInProof q a b).mul_right _).mul_right _, fun p v u cp nd fkImpl mk cg coeffIffRange => ?_⟩
  haveI := Fact.mk v.hp.1
  have hc : c0 < p := not_le.1 fun h => nd ((Nat.dvd_factorial v.hp.1.pos h).mul_left _)
  have hCoprimeEqCoprimeIffNotDvd : N.Coprime p := (v.hp.1.coprime_iff_not_dvd.2 fun h => nd ((h.mul_left _).mul_right _)).symm
  obtain ⟨e, rfl, eg⟩ := env p v (by omega) cp (finCasesExacts _ (fkImpl z aevalIdentity_14)).1
  replace grp := grp p e eg (by omega)
  replace withLpEqStar := (withLpEqStar p e eg (by omega)).2
  replace mvPolynomialEqAeval_2 := mvPolynomialEqAeval_2 p e eg (by omega)
  replace red := red p e eg (by omega)
  replace tendstoGtCoeff := fun γ => tendstoGtCoeff p e eg (by omega) r₀ U t y u γ θ N
  have G : matrixSubmoduleZMod e := fun a h => ⟨(withLpEqStar a (grp.2.1 h)).1, ((grp.1 _ (.inl (.inr rfl))).2 a h).2⟩
  have R : unpairPair e (3 * r₀) matrixInProof_11 gam_2 := ⟨fun x 𝔱 f u => rec p e.v x 𝔱 f u (by omega) (finCasesExacts _ (fkImpl z aevalIdentity_14)).2, root p⟩
  obtain ⟨Y, depGtSubring⟩ := depGtSubring p e eg (by omega)
  replace pass := pass p e eg (by omega) _ Y depGtSubring
  obtain ⟨good, subgroupCondition⟩ := subgroupCondition p e eg (fun h => nd ((h.mul_right _).mul_right _)) fkImpl
  obtain ⟨E₀, b₀, γ, lieSubalgebraLieSpan, bs₀⟩ := base p e eg (by omega) y u good mk
  obtain ⟨E, b, Λ, bs, ap⟩ := subgroupCondition _ b₀ γ rfl bs₀
  have hγ := kMembership_2 (e := e) bs.2.2.2.1
  obtain ⟨-, rat, matrixEqQ⟩ := rat p e eg (by omega) _ b γ bs
  have ssImpl := selPara p e eg (by omega) _ b γ bs
  have cm : ∀ {η j η' j'}, mvPolynomialInProof_2 _ η j → mvPolynomialInProof_2 _ η' j' → η * η' = η' * η → j * j' = j' * j := fun a a' h =>
    ((rat _ _ ((rat _ _ a).1 _ _ a').1).1 _ _ ((rat _ _ a').1 _ _ a).1).2.1 h
  have hCommuteEqOut := matrixIdentity_138 polynomialMvPolynomial.2.1 (G γ hγ).1 (matrixNormNonnegEq e.v.hp.1 (by omega) lieSubalgebraLieSpan (evalEqSum D _ _ y u mk t isSymmOneUnivIdentity))
  have θy : matrixInProof_3.algebraicIndependentEqZero θ y = y := matIdentity gen.1.2.2 fun a h => pow_one θ ▸ ((polynomialMvPolynomial.2.2 1 one_pos).2 a).2 (gen.2.2.1 a h)
  have mapNegY : matrixInProof_10 p θ ∈ subgroupZMod D p := ⟨N, θ, 1, polynomialMvPolynomial.1, (Matrix.mul_one _).symm, fun M _ _ => ⟨1, one_mem _, normIff_2.2 fun q => by
    rw [show algebraMapIffMul (1 : memPts D.n) = 1 from Matrix.map_one _ Int.cast_zero Int.cast_one, matrixIdentity_22]; exact haPowZero (norm_nonneg _)⟩⟩
  have r1 : KillingFormToSubmoduleCondition (⟨y, 1, E⟩ : Pt e) ⟨y, 1, E⟩ := by
    obtain ⟨_, -, -, -, -, _, _, a, -⟩ := bs.2.1
    exact (red.1 _ a.2.1).1
  have hMatrixIdentity_17 : ∀ i : ℕ, KillingFormToSubmoduleCondition (⟨y, 1, E⟩ : Pt e) ⟨y, 1 * matrixInProof_10 p θ ^ i, E⟩ := fun i => by
    obtain ⟨-, -, β, -, e1, -⟩ := id polynomialMvPolynomial.1
    induction i with
    | zero => rwa [pow_zero, Matrix.mul_one]
    | succ i ih => exact (((red.2.1 _ _).2 ih).2.1 ⟨y, _, E * matrixInProof_3.idealEqFinrank β⟩ (.inr ⟨N, hCoprimeEqCoprimeIffNotDvd, θ, polynomialMvPolynomial.1, θy.symm, by simp [pow_succ'],
        by rw [Matrix.mul_assoc, ← castEqMatrix, e1, singleIdentity_4, Matrix.mul_one]⟩)).fieldIdentity E
  obtain ⟨vecInProof, mulRightInProof_2⟩ := matrixEqQ _ (withLpEqStar _ mapNegY).2 (hMatrixIdentity_17 c3Impl)
  obtain ⟨-, -, -, hMvPolynomialIsHomogeneous, hMulEqBy_22, -, filterUpwardsInProof_5⟩ := (rat _ _ mulRightInProof_2).2 (Commute.pow_left hCommuteEqOut.symm c3Impl)
  rw [← pow_mul] at filterUpwardsInProof_5
  obtain ⟨η, hOneBound_26, hNormEqBy, hMulEqLeMulOfOneLeLeft_3, hLtInProof, hSubringPowOne, hPowIdentity_135, i, hOneBoundOut⟩ := (oneBound p e eg (by omega) ⟨⟨r₀, hr.out⟩, (by omega : r₀ ≠ p)⟩ _ b γ u h2 bs mk lieSubalgebraLieSpan smImpl
    cg).2 t θ N hCoprimeEqCoprimeIffNotDvd polynomialMvPolynomial isSymmOneUnivIdentity coeffIffRange
  obtain ⟨j, sj⟩ := matrixEqQ η hOneBound_26 hNormEqBy
  obtain ⟨-, -, -, m, hm, hm', pp⟩ := (rat η j sj).2 hMulEqLeMulOfOneLeLeft_3
  have ηθ : η ^ m * matrixInProof_10 p θ ^ (c3Impl * hMvPolynomialIsHomogeneous) = _ * _ := Commute.pow_pow (matrixIdentity_138 polynomialMvPolynomial.2.1 (G η hOneBound_26).1 hSubringPowOne) _ _
  have u0 := (rat _ _ pp.1).2 pp.2.1
  have hRatIdentity := (rat _ _ filterUpwardsInProof_5.1).2 filterUpwardsInProof_5.2.1
  classical
  obtain ⟨ϱ, t1, t2, t3Impl⟩ := tor p e.toLoc (congrArg subgroupInProof_12.tosubmoduleInProof_7 eg) (by omega) b {j ^ m, vecInProof ^ hMvPolynomialIsHomogeneous} (bMemSubalgebra bs.2.2.2.2.2).1 ssImpl.1
    bs.2.2.1 (by
      simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
      exact ⟨⟨u0.1, ssImpl.2 _ _ pp, u0.2.1, u0.2.2.1, ⟨trivial, cm pp.1 filterUpwardsInProof_5.1 ηθ⟩, pp.2.2⟩,
        hRatIdentity.1, ssImpl.2 _ _ filterUpwardsInProof_5, hRatIdentity.2.1, hRatIdentity.2.2.1, ⟨cm filterUpwardsInProof_5.1 pp.1 ηθ.symm, trivial⟩, filterUpwardsInProof_5.2.2⟩)
  have univPiFinset := t3Impl _ (Finset.mem_insert_self _ _)
  have ltOfLeOfNeSubAddCancel := t3Impl _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  obtain ⟨B₀, hB₀⟩ := existsLinearMapMkContinuous (p := p) e.v.ν ϱ
  obtain ⟨f, h₁, Q, Z, Δ, psImpl⟩ := pass ⊤ _ b γ ϱ B₀ bs (bMemSubalgebra bs.2.2.2.2.2).2 t1 t2 hB₀
  obtain ⟨c, x, h, a1, a2⟩ := psImpl.unit
  have zzImpl := (G.fderivIdentity (kMembership_2 psImpl.on.1)).1
  obtain ⟨𝔱, δ₀, d₀, mt, i0, c₀, mvPolynomialInProof, e0, -, pairIdentity, -, ta, hMvPolynomialPairIdentity⟩ := mvPolynomialEqAeval_2 Z c x h _ _ _ a1 a2 pp.1.1 pp.1.2.1
    (psImpl.fix _ _ pp univPiFinset) (hLtInProof.pow hm)
  obtain ⟨δ', i', -, e'⟩ := psImpl.isIntegralEqPow R (by omega) mt
  obtain ⟨θ', hIcoMembership⟩ := matrixEqMul_12 (psImpl.fix _ _ filterUpwardsInProof_5 ltOfLeOfNeSubAddCancel) zzImpl (ta _ filterUpwardsInProof_5.1.1 ηθ.symm)
  obtain ⟨tg, -, submoduleInProof_36⟩ := tendstoGtCoeff γ Z.a 𝔱 Z.y δ' _ hr.out h2 (by omega) gen mk lieSubalgebraLieSpan cg coeffIffRange polynomialMvPolynomial psImpl.on.1 mt (ta γ hγ pp.2.1.symm)
    (Nat.mul_pos psImpl.frob.1 hR) i' e' ⟨_, θ', Nat.mul_pos h3 hMulEqBy_22, hIcoMembership⟩
  have n0 := (hPowIdentity_135.pow m).1
  obtain ⟨η₁, j₁, q, N', p1, a₁, n1, s1, g1, sp⟩ := small p e eg (by omega) _ b γ θ N Z.a 𝔱 δ₀ _ (i * m) bs hCoprimeEqCoprimeIffNotDvd polynomialMvPolynomial.1 θy hCommuteEqOut.symm tg i0
    pairIdentity n0 (bMemO zzImpl (existsSingleNormNonneg psImpl.on.1) c₀ (rightNeZeroOfMulDet mvPolynomialInProof) e0 (hPowIdentity_135.pow m)) (by
      obtain ⟨l, hl⟩ : ((r₀ * N) ^ i) ^ m ∣ (((r₀ * N) ^ (r₀ * N * p) ^ dvdRflMk) ^ m) ^ (i * m) := by
        rw [← pow_mul]
        exact pow_dvd_pow_of_dvd ((dvd_pow_self _ (pow_pos (Nat.mul_pos (Nat.mul_pos hr.out.pos polynomialMvPolynomial.1.1) e.v.hp.1.pos) _).ne').trans
          (dvd_pow_self _ hm.ne')) _
      have := MvPolynomialIsHomogeneousCondition_2.mul (matrixInProof_242 zzImpl (existsSingleNormNonneg psImpl.on.1) c₀ (rightNeZeroOfMulDet mvPolynomialInProof) e0 (hOneBoundOut.pow m)) (k := l)
        (Nat.pos_of_mul_pos_left (hl ▸ pow_pos n0 _))
      rwa [mul_comm, ← hl] at this)
  have u1 := (rat _ _ p1.1).2 p1.2.1
  have powBoundInProof_10 := (hMvPolynomialPairIdentity ϱ t1 univPiFinset).2 j₁ p1.1.2.1 u1.2.1 (cm p1.1 pp.1 ((tg.2.2 _ p1.1.1).2 _ pp.1.1 a₁ (ta _ pp.1.1 rfl)))
  obtain ⟨differentiableAtInProof_34, δ₁, d₁, m1, i1Impl, c₁, k1Impl, e1, e2, -, -, -, hPass⟩ := mvPolynomialEqAeval_2 Z c x h _ _ q a1 a2 p1.1.1 p1.1.2.1
    (psImpl.fix _ _ p1 powBoundInProof_10) g1
  obtain ⟨wn, realInProof_38, submoduleIffSubalgebra, t8⟩ := addBoundSel p e eg (by omega) U t Λ _ b γ η₁ j₁ ϱ gen ap bs p1 (submoduleInProof_36 _ p1.1.1 a₁).1 (submoduleInProof_36 _ p1.1.1 a₁).2 t1 t2 powBoundInProof_10
    (hPass ϱ t1 powBoundInProof_10).1
  obtain ⟨hPowBound_165, B₁, t9, t10, hB₁, hB₂⟩ := isOpenMemTarget p e eg (by omega) Λ realInProof_38 j₁ u1.1 Z.E δ₁ Z.y N' submoduleIffSubalgebra (t8 _ powBoundInProof_10)
    (hPass realInProof_38 (leTopLeRfl submoduleIffSubalgebra) (t8 _ powBoundInProof_10)).1 (by
      rw [Matrix.rank, LinearMap.range_eq_top.2 (a1.surjectiveMvPolynomial a2.1), finrank_top, Module.finrank_fin_fun]) e2 m1.1.1
    (existsCoprime k1Impl (matrixInProof_242 zzImpl (existsSingleNormNonneg psImpl.on.1) c₁ (rightNeZeroOfMulDet k1Impl) e1 n1)) (matIdentity m1.1.2.2 i1Impl.2.2)
  have hEMembership_2 : matrixInProof_10 p θ ^ (c3Impl * hMvPolynomialIsHomogeneous) * η₁ = _ * _ := Commute.pow_left ((tg.2.2 _ p1.1.1).1.2 a₁).2.symm _
  clear hPass e2 e1 k1Impl c₁ i1Impl m1 submoduleInProof_36 tg hIcoMembership e' i' hMvPolynomialPairIdentity ta pairIdentity e0 mvPolynomialInProof c₀ i0 mt zzImpl a1 a2 a₁ psImpl
  obtain ⟨f, h₁, Q, Z, Δ, psImpl⟩ := pass Λ _ b γ hPowBound_165 B₁ bs (bMemSubalgebra wn).2 t9 (t10 _ (t8 _ t2)) hB₂
  obtain ⟨c, x, h, a1, a2⟩ := psImpl.unit
  have zzImpl := (G.fderivIdentity (kMembership_2 psImpl.on.1)).1
  obtain ⟨𝔱, δ₂, d₂, mt, i2Impl, c₂, k2Impl, e0, -, -, rk, ta, -⟩ := mvPolynomialEqAeval_2 Z c x h _ _ q a1 a2 p1.1.1 p1.1.2.1
    (psImpl.fix _ _ p1 (t10 _ (t8 _ powBoundInProof_10))) g1
  obtain ⟨θ', hSubalgebraIdentity_8, hConeEquiv⟩ := matrixEqMul_12 (psImpl.fix _ _ filterUpwardsInProof_5 (t10 _ (t8 _ ltOfLeOfNeSubAddCancel))) zzImpl (ta _ filterUpwardsInProof_5.1.1 hEMembership_2)
  obtain ⟨x, hx, w, w', E', kw, lw, mv, st⟩ := ord p e eg (by omega) _ _ Y U t Λ _ b γ hPowBound_165 _ f h₁ Q Z Δ _ hY hP depGtSubring gen ap bs wn psImpl
    (hb p e.v _ (by omega))
  obtain ⟨α, β, a, b', e3Impl, e4, dα, singleIdentity, e5, powBoundInProof_12, mt', hLamEqHa, δ, g2, continuousLinearMapInProof, subgroupInProof_2, decayLog⟩ := psImpl.mulEqPow_2 R G (by omega) hR bs.2.2.2.1 mt
    (ta γ hγ p1.2.1.symm) mv (countablePolynomial * matrixInProof_11)
  have tr : ∀ {z η}, matrixInProof_10 p z * Z.a = Z.a * η → matrixInProof_10 p (β * z * α) * w'⁻¹ = w'⁻¹ * η := fun h => by
    rw [matrixIdentity_17, matrixIdentity_17, Matrix.mul_assoc, ← singleIdentity, Matrix.mul_assoc, h, singleIdentity, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← matrixIdentity_17, e3Impl,
      matrixIdentity_22, Matrix.one_mul]
  have e6 : w'⁻¹⁻¹ = w' := inv_eq_right_inv e5
  have tγ := (hLamEqHa γ).1 (ta γ hγ p1.2.1.symm)
  have i0 := i2Impl.map a b' e3Impl e4
  have n0 := MvPolynomialIsHomogeneousCondition_2.detIdentity_13 (MvPolynomialIsHomogeneousCondition_2.detIdentity_13 (MvPolynomialIsHomogeneousCondition_2.fderivIdentity dα e3Impl) (matrixInProof_242 zzImpl (existsSingleNormNonneg psImpl.on.1) c₂ (rightNeZeroOfMulDet k2Impl) e0 n1)) dα
  have hEqInProof_40 : D.n ≤ (minpoly ℚ (β * δ₂ * α)).natDegree - 1 + Module.finrank ℚ (𝔱.map β.mulVecLin) := by
    have h4 := minpolyBound_3 e5 (tr e0) q
    have h5 := Submodule.finrank_map_le α.mulVecLin (𝔱.map β.mulVecLin)
    rw [← Submodule.map_comp, ← mulVecLin_mul, e4, mulVecLin_one, Submodule.map_id] at h5
    exact rk.trans (Nat.add_le_add (sp.trans (Nat.sub_le_sub_right h4 1)) h5)
  have totalDegreeIffEval := fun δ N' i => den _ x _ δ _ N' mt' i0 i n0 hEqInProof_40
  have hF := Nat.mul_pos psImpl.frob.1 hR
  obtain ⟨tg, nInProof_4, -⟩ := tendstoGtCoeff γ w'⁻¹ _ x (δ ^ (f * matrixInProof_11)) (gam_2 * (countablePolynomial * matrixInProof_11) * (f * matrixInProof_11)) hr.out h2 (by omega) gen mk lieSubalgebraLieSpan cg coeffIffRange polynomialMvPolynomial
    ((grp.1 _ (.inr ⟨3, rfl⟩)).2 _ kw).2.1 mt' (fun z h => by rw [e6, ← mulVec_mulVec, tγ z h, mulVec_mulVec, e5, one_mulVec])
    (by positivity) (g2.pow _) (by
      rw [← Matrix.one_mul (matrixInProof_10 p _), ← e5, Matrix.mul_assoc _ w', subgroupInProof_2, Matrix.mul_assoc, Matrix.mul_assoc, mul_eq_one_comm.1 e5,
        Matrix.mul_one]) ⟨_, _, Nat.mul_pos h3 hMulEqBy_22, hSubalgebraIdentity_8.map a b' e3Impl e4, tr hConeEquiv⟩
  rw [e6] at nInProof_4
  obtain ⟨⟨s1', cardGt⟩, s2⟩ := selGrpGrp p e eg (by omega) _ b γ u t θ N w w' _ U x bs mk lieSubalgebraLieSpan hCoprimeEqCoprimeIffNotDvd polynomialMvPolynomial isSymmOneUnivIdentity lw tg hx nInProof_4 fun M l => (st M l).1.2
  have hZImpl : 2 ≤ X + p := le_add_of_le_of_nonneg hX2 p.cast_nonneg
  have lp : Le (X + p) p 1 := ⟨hZImpl, p.cast_nonneg, by rw [pow_one]; linarith⟩
  have linearIndependentInProof_56 : Le (X + p) (B + 2 : ℕ) 1 := ⟨hZImpl, Nat.cast_nonneg _, by rw [pow_one]; exact le_add_of_le_of_nonneg hX p.cast_nonneg⟩
  refine ⟨_, _, x, w, _, _, δ, primeOut_2
    ⟨by omega, dvd_mul_right _ _, Nat.Coprime.mul_left ((Nat.coprime_primes Nat.prime_three e.v.hp.1).2 (by omega))
      ((Nat.coprime_primes hr.out e.v.hp.1).2 (by omega))⟩ lieSubalgebraLieSpan lw (G.fderivIdentity hγ).1 (fun q => (existsSingleNormNonneg bs.2.2.2.1 q).2) e5 powBoundInProof_12 mt' tγ i0 n0
    (totalDegreeIffEval _ 1 i0).2.1 ⟨(totalDegreeIffEval _ 1 i0).1, hEqInProof_40⟩ (fun δ N' i => (totalDegreeIffEval δ N' i).2.2) g2 continuousLinearMapInProof hF subgroupInProof_2 decayLog
    (fun M l => ⟨(st M l).1.1, (st M l).2 _ ?_⟩) ?_ ?_ ?_, ?_,
    (b3Impl _ p B N N' B₁ f e.v.hp.1.one_lt lp linearIndependentInProof_56 hN (b2Impl _ p B N m N' lp linearIndependentInProof_56 hN hm' s1) hB₁ psImpl.frob.2.1 _ rfl _ rfl).up (by omega),
    ⟨s1', fun N g a b c d f => (cardGt N g a b c d f).trans (Nat.cast_le.2 (Nat.le_add_left _ _))⟩, s2⟩
  iterate 4 omega
  rw [mul_comm gam_2]
  exact ((mul_dvd_mul_right psImpl.frob.2.2.1 matrixInProof_11).trans (mulDivisibility hR)).trans ((dvd_mul_right _ _).trans (mulDivisibility hT))
end PureShimura.PadicFrobenius
