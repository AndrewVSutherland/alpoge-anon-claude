import P.SpecialClosureComplexity.AdicGaloisRepresentations.NormMulLeOfLeMemCons

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace PureShimura.GaloisRepresentations.MonoCondition
open Matrix PureShimura.L PureShimura.E.IsRegularIsAdicCompleteCondition Finset
open SubgroupZModCondition (isAlgebraicIff MvPolynomialIsHomogeneousCondition_2 subringInProof)
open E (canonicalHeights_3)
open SpecialClosureComplexity (MvPolynomialCardCondition_2 adjugateMatrix submoduleMatrixProjectiveVarieties aevalIdentity_2)
open AdicIndexBounds (PrImpl subalgebraInProof_2 SubsemiringDepSubringCondition existsCastSubmatrix existsIsUnitFactorial)
open AdicIndexBounds.Ab (subgroupSubalgebra)
open A (normIff normBoundInProof_3 addLeMax_4 submatrixIdentity_3 tailGt adjugateMatrixIffNorm)
open subgroupInProof_6 (instMaxInProof_2 normBoundInProof_9 normBoundInProof_8 lamGt)

theorem fixedFieldMemIcc (ta : subalgebraExpSym) (logBound_4 : logBound_19) (rangeLeStar : DetDiagonalFMembershipCondition) (prodEqZero : MatrixPrimeCondition) (genIdentity : SubfieldSubringCondition) (st : ValuationConditionLieCondition) (S : EvenAevalIdentityValuationData) : IsProbabilityMeasureCondition S := fun mulBoundInProof ty D => by
  classical
  obtain ⟨c₁, ta⟩ := subgroupInProof_6.tor ta D
  obtain ⟨c₂, logBound_4⟩ := logBound_4 D
  obtain ⟨c₀, hc⟩ : ∃ c₀, c₀ = (2 * D.n + 3).factorial * (isKillingDistinct D.L ℤ).det.natAbs := ⟨_, rfl⟩
  refine ⟨c₁ + (c₁ + 2) * c₂ + 1 + c₀ + 2 * D.n, fun k y R U t B _ G p v σ E x w 𝔱 δ₀ sumLeIsNonarchimedean h => ?_⟩
  obtain ⟨-, N₀, z, f, d₁, n0, ta⟩ := ta h
  have nm := (subgroupInProof_6.powIdentity_19 st G h).2 _ ((ta.ker _).1.2 (valueEqZero_5 _))
  obtain ⟨p3Impl, r₀, γ, c, e', δ, mk, hAppIdentity_4, injectiveIdentity⟩ := h
  rw [sumLeIsNonarchimedean] at mk
  obtain ⟨d₂, d2, d3, logBound_4⟩ := logBound_4 𝔱 x _ z f d₁ hAppIdentity_4.tor.1 ta
  obtain ⟨N₁, n1, totalDegreeIffEval⟩ := G.evalInProof_2.2
  obtain ⟨tg, ce, -⟩ := st D U y G.evalInProof_2.1.1
  have expIdentity_19 : ∀ M, subringInProof p M → existsIsUnitFactorial (w M) ∈ subgroupSubalgebra D := fun M q => ((canonicalHeights D 3).2 _ (((canonicalHeights D 3).1 _).1 (hAppIdentity_4.zModIdentity M q).1).1).2.2
  have h1 : ∀ M, subringInProof p M → ∀ a ∈ aevalIdentity_2 D U, isAlgebraicIff (w M).1 *ᵥ a ∈ aevalIdentity_2 D U := fun M q => by
    rw [← ((genIdentity D).choose_spec y U t B G (ty D U y G.evalInProof_2.1).1).2.2.1]
    refine (Submodule.span_le (p := (D.aevalEqPolynomial _).comap (isAlgebraicIff (w M).1).mulVecLin)).2 ?_
    rintro _ ⟨a, i, b, j, rfl⟩
    exact Submodule.subset_span ⟨_, (injectiveIdentity.2.2.1 M q).2 a i, _, (injectiveIdentity.2.2.1 M q).2 b j, MvPolynomialIsHomogeneousCondition.colIdentity (expIdentity_19 M q).1 a b⟩
  obtain ⟨𝒢, hG⟩ : ∃ 𝒢 : Submonoid (subalgebraInProof_2 D.n), ∀ g, g ∈ 𝒢 ↔ g ∈ subgroupSubalgebra D ∧ g.1 *ᵥ zeroLocusGt t = zeroLocusGt t :=
    ⟨⟨⟨{g | g ∈ subgroupSubalgebra D ∧ g.1 *ᵥ zeroLocusGt t = zeroLocusGt t}, fun a b => ⟨mul_mem a.1 b.1, by rw [Units.val_mul, ← mulVec_mulVec, b.2, a.2]⟩⟩,
      one_mem _, one_mulVec _⟩, fun _ => Iff.rfl⟩
  obtain ⟨𝔅, hB⟩ : ∃ 𝔅 : Set PrImpl, ∀ l, l ∈ 𝔅 ↔ ¬ l.1 ∣ d₁ * d₂ * N₁ * c₀ * p ∧ ∃ W, expAevalIdentity p w W ∧
    ¬ subalgebraInProof_9 (2 * D.n) (flipCondition l (aevalIdentity_2 D U)) ((flipCondition l 𝔱).map W.mulVecLin) (R.ϱ l σ) := ⟨_, fun _ => Iff.rfl⟩
  have factorialBound : ∀ l ∈ 𝔅, 2 * D.n + 3 < l.1 ∧ l.1 ≠ p := fun l m => ⟨not_le.1 fun a => ((hB l).1 m).1
    (((hc ▸ (l.2.dvd_factorial.2 a).mul_right _ : l.1 ∣ c₀).mul_left _).mul_right _), fun a => ((hB l).1 m).1 (a ▸ dvd_mul_left _ _)⟩
  have key : ∀ l ∈ 𝔅, ∀ M : ℕ, 0 < M → M.Coprime l → ∃ u : SubsemiringDepSubringCondition D.n l, (IntermediateFieldUnfoldInlCondition u ∧ ∀ M : ℕ, 0 < M → M.Coprime l → ∃ α ∈ 𝒢, u⁻¹ * existsCastSubmatrix l α ∈ intermediateFieldInProof_13 D.n l ∧
        ∀ l' : PrImpl, l' ≠ l → existsCastSubmatrix l' α ∈ intermediateFieldInProof_13 D.n l' ∧ ‖(existsCastSubmatrix l' α).1 - 1‖ ≤ ‖(M : ℚ_[l'])‖) ∧
      (∃ s ∈ subgroupSubalgebra D, ∃ (q : ℕ) (A : _), (∀ b ∈ 𝔱, s.1 *ᵥ b = b) ∧ q.Coprime (l * M) ∧ MvPolynomialIsHomogeneousCondition_2 q s.1 ∧ (q : ℚ) • (s.1 - 1) = (M : ℚ) • isAlgebraicIff A ∧
        ¬ ‖(u⁻¹ * existsCastSubmatrix l s * u).1‖ ≤ 1) ∧ ∀ N, subringInProof p N → l.1 ^ (2 * D.n) ∣ N →
      ‖u⁻¹.1 * ((existsCastSubmatrix l (existsIsUnitFactorial (w N)))⁻¹.1 * canonicalHeights_3 (isAlgebraicIff (γ N)) * (existsCastSubmatrix l (existsIsUnitFactorial (w N))).1) * u.1‖ ≤ 1 := fun l m M M0 countableMvPolynomial => by
    obtain ⟨nd, W, w1Impl, pderivGt⟩ := (hB l).1 m
    obtain ⟨W', hSuccIdentity, w2Impl, -, -, submoduleExpSym⟩ := prodEqZero D _ _ y R σ p v r₀ γ c E e' x w 𝔱 δ₀ δ p3Impl mk hAppIdentity_4 l (factorialBound l m).2
    obtain rfl := matrixEqRowCoordinates w1Impl hSuccIdentity v.hp.1 p3Impl (factorialBound l m).2
    have submoduleInProof_20 := subgroupInProof_6.isFractionRingIsAlgebraicIffMem_3 w1Impl v.hp.1 p3Impl (factorialBound l m).2 _ fun M q => subgroupInProof_6.canonicalHeightsMembership (h1 M q)
    simp only [hc, l.2.dvd_mul, not_or] at nd
    obtain ⟨s, q, A, s1, s2, s3Impl, s4Impl, cardGt, synthInstanceCheckSynthOrder⟩ := logBound_4 l M nd.1.1.1.2 M0 countableMvPolynomial
    obtain ⟨s, rfl⟩ := (isUnit_iff_isUnit_det s).2 s4Impl.2.1.isUnit
    have valuationSubringMembership := kkImpl.1 (intermediateFieldMembership_2 s4Impl (l.2.coprime_iff_not_dvd.1 (s3Impl.of_dvd_right (dvd_mul_right _ _)).symm))
    obtain ⟨π, pj⟩ := subgroupInProof_6.inlGtInr (l := l) tg.1.2.1 totalDegreeIffEval nd.1.1.2
    obtain ⟨r1, r2⟩ := R.lim σ γ mk l
    obtain ⟨Z, z1Impl, z2Impl, powMemAddSubmonoid⟩ := rangeLeStar _ D.L l ⟨_, D.mem⟩ (by have := (factorialBound l m).1; omega) (by
        rw [← mapMatrixIdentity_6 (Int.castRingHom ℚ_[l]), ← RingHom.map_det, eq_intCast]
        exact (Padic.norm_int_le_one _).antisymm (not_lt.1 fun a => nd.1.2.2 (Int.natCast_dvd.1 (Padic.norm_intCast_lt_one_iff.1 a))))
      _ π _ (W⁻¹ * R.ϱ l σ * W) (existsCastSubmatrix l s).1 (subgroupInProof_6.submoduleInProof_36 ta nd.1.1.1.1) pj (subgroupInProof_6.addGtSubMem nm) (subgroupInProof_6.mulMemExistsSingle (subgroupInProof_6.mulMemExistsSingle (subgroupInProof_6.existsSingleMembership w2Impl) r1) w2Impl)
      (adjugateMatrixIffNorm.2 ⟨mapMatrixInProof_3 (Rat.castHom ℚ_[l]) s1.1, valuationSubringMembership.1, _, (existsCastSubmatrix l s).mul_inv, valuationSubringMembership.2⟩)
      (subgroupInProof_6.leAntisymmKerEq (l := l) ta ▸ subgroupInProof_6.powBoundInProof_125 (S := LinearMap.eqLocus (mulVecLin _) .id ⊓ LinearMap.eqLocus (mulVecLin _) .id) fun b a =>
        ⟨show (W⁻¹ * R.ϱ l σ * W) *ᵥ submoduleMatrixProjectiveVarieties b = submoduleMatrixProjectiveVarieties b by rw [← mulVec_mulVec, ← mulVec_mulVec, submoduleExpSym b a, mulVec_mulVec, (lamGt w2Impl.1.1).2, one_mulVec],
          (subgroupInProof_6.canonicalHeightsIdentity _ b).trans (congrArg submoduleMatrixProjectiveVarieties (s2 b a))⟩) (subgroupInProof_6.leAntisymmKerEq (l := l) ta ▸ synthInstanceCheckSynthOrder) fun a => pderivGt fun b q => by
        obtain ⟨⟨b, q'⟩, e⟩ := LinearMap.injective_iff_surjective.1 (show Function.Injective (W.mulVecLin.restrict submoduleInProof_20) from fun _ _ e =>
          Subtype.ext (mulVec_injective_iff_isUnit.2 w2Impl.1.1 (congrArg Subtype.val e))) ⟨b, q⟩
        obtain rfl : W *ᵥ b = _ := congrArg Subtype.val e
        obtain ⟨b₀, b1Impl, b2Impl⟩ := a b q'
        refine ⟨W *ᵥ b₀, ⟨submoduleInProof_20 _ b1Impl.1, _, subgroupInProof_6.leAntisymmKerEq (l := l) ta ▸ b1Impl.2, rfl⟩, ?_⟩
        rw [← mulVec_sub]
        refine (normBoundInProof_3 (normBoundInProof_8 w2Impl).1 _).trans (b2Impl.trans (mul_le_mul_of_nonneg_left (le_trans (le_of_eq ?_) (normBoundInProof_3 (normBoundInProof_8 w2Impl).2 _)) (by positivity)))
        rw [mulVec_sub, mulVec_mulVec, mulVec_mulVec, mulVec_mulVec, (lamGt w2Impl.1.1).2, one_mulVec]
    obtain ⟨u, hu⟩ := z2Impl.isUnit_exp
    simp only [← hu, ← coe_units_inv, normIff zero_le_one, normIff (pow_nonneg l.1.cast_nonneg D.n)] at powMemAddSubmonoid
    refine ⟨u, ⟨⟨powMemAddSubmonoid.1, powMemAddSubmonoid.2.1⟩, fun M M0 countableMvPolynomial => ?_⟩, ⟨s, s1, q, A, s2, s3Impl, s4Impl, cardGt, powMemAddSubmonoid.2.2.2⟩, fun N lv natDegreeBound => ?_⟩
    · have analyticAtInProof : (0 : ℝ) < l.1 ^ D.n := pow_pos (Nat.cast_pos.2 l.2.pos) _
      obtain ⟨α, ⟨a1, ⟨j, a2⟩, i, A', a3⟩, a4Impl, -, ackBound_2⟩ := mulBoundInProof D _ y l M Z tg M0 countableMvPolynomial z1Impl z2Impl _ (inv_pos.2 analyticAtInProof)
      obtain ⟨α, rfl⟩ := (isUnit_iff_isUnit_det α).2 a2.2.1.isUnit
      have nd : ∀ l' : PrImpl, l' ≠ l → ∀ j, ¬ l'.1 ∣ l.1 ^ j := fun l' a j b =>
        a (Subtype.ext ((Nat.prime_dvd_prime_iff_eq l'.2 l.2).1 (l'.2.dvd_of_dvd_pow b)))
      refine ⟨α, (hG α).2 ⟨a1, a4Impl _ (ce ▸ G.fullEqSingle.1.1)⟩, isOpenMemTarget ?_, fun l' a => ⟨intermediateFieldMembership_2 a2 (nd l' a j), instValuationSubringMax (by rwa [Nat.cast_pow]) (nd l' a i)⟩⟩
      rw [Units.val_mul, ← u.inv_mul, ← mul_sub, hu]
      exact (norm_mul_le_of_le powMemAddSubmonoid.2.1 le_rfl).trans_lt ((lt_inv_mul_iff₀ analyticAtInProof).1 (by rw [mul_one]; exact (normIff_3 (inv_pos.2 analyticAtInProof)).2 ackBound_2))
    · obtain ⟨ω, o⟩ : ∃ ω, ω = existsCastSubmatrix l (existsIsUnitFactorial (w N)) := ⟨_, rfl⟩
      have oneMemPow : ‖ω.1‖ ≤ 1 ∧ ‖ω⁻¹.1‖ ≤ 1 ∧ ‖W - ω.1‖ ≤ ‖(N : ℚ_[l])‖ := o ▸ ⟨instMaxInProof_2 _, instMaxInProof_2 _, (normIff (norm_nonneg _)).1 (w1Impl N lv)⟩
      rw [← o, show ω⁻¹.1 * canonicalHeights_3 (isAlgebraicIff (γ N)) * ω.1 = W⁻¹ * R.ϱ l σ * W + ω⁻¹.1 * ((W - ω.1) * W⁻¹ * R.ϱ l σ * W - (R.ϱ l σ * (W - ω.1) +
        (R.ϱ l σ - canonicalHeights_3 (isAlgebraicIff (γ N))) * ω.1)) by
          simp only [sub_mul, mul_sub, mul_add, (lamGt w2Impl.1.1).1, ← mul_assoc, Units.inv_mul, one_mul]; abel, mul_add, add_mul]
      exact addLeMax_4 powMemAddSubmonoid.2.2.1 (normLeR_4 ⟨powMemAddSubmonoid.1, powMemAddSubmonoid.2.1⟩ (((nlImpl oneMemPow.2.1 _).trans (submatrixIdentity_3 ((finrankEqProd (normBoundInProof_8 w2Impl).1 _).trans ((finrankEqProd (normBoundInProof_8 r1).1 _).trans
        ((finrankEqProd (normBoundInProof_8 w2Impl).2 _).trans oneMemPow.2.2))) (addLeMax_4 ((nlImpl (normBoundInProof_8 r1).1 _).trans oneMemPow.2.2) ((finrankEqProd oneMemPow.1 _).trans
          ((normIff (norm_nonneg _)).1 (r2 N lv.1)))))).trans ((normBoundInProof_9 natDegreeBound).trans_eq (mul_one _).symm)))
  have logLeFinrank : ∀ T : Finset PrImpl, ↑T ⊆ 𝔅 → 2 ^ T.card ≤ E := fun T hT => by
    choose! u u1 primrecGtUnpair wittVector using fun l (m : l ∈ T) => key l (hT m) (3 * ∏ a ∈ T.erase l, a.1 ^ (2 * D.n + 1))
      (Nat.mul_pos three_pos (prod_pos fun a _ => pow_pos a.2.pos _)) (((Nat.coprime_primes Nat.prime_three l.2).2 (by
        have := (factorialBound l (hT m)).1; omega)).mul_left (isRelPrimeBind (notMem_erase l T) _))
    clear key
    obtain ⟨N, hN⟩ : ∃ N, N = 3 * ∏ a ∈ T, a.1 ^ D.n := ⟨_, rfl⟩
    have lv : subringInProof p N := hN ▸ subgroupInProof_6.subringInProof_30 v.hp.1 p3Impl (v.hp.1.coprime_iff_not_dvd.1 (isRelPrimeBind (l := ⟨p, v.hp.1⟩) (fun a => (factorialBound _ (hT a)).2 rfl) _).symm)
    have hSubringEqPowPos : subringInProof p (N ^ 2) := ⟨pow_pos lv.1 _, lv.2.1.pow two_ne_zero, lv.2.2.pow_left _⟩
    have sumSubDistribSubEqAddNegGt : ∀ l ∈ T, l.1 ^ D.n ∣ N := fun l m => hN ▸ (dvd_prod_of_mem (fun a : PrImpl => a.1 ^ D.n) m).mul_left _
    obtain ⟨g, g1, g2⟩ := linearIndependentIdentity 𝒢 u T u1
    obtain ⟨𝒮, hS⟩ : ∃ 𝒮 : Submonoid (subalgebraInProof_2 D.n), ∀ s, s ∈ 𝒮 ↔ s ∈ subgroupSubalgebra D ∧ (∀ b ∈ 𝔱, s.1 *ᵥ b = b) ∧ ∃ d : ℕ, d.Coprime N ∧ MvPolynomialIsHomogeneousCondition_2 d s.1 :=
      ⟨⟨⟨{s | s ∈ subgroupSubalgebra D ∧ (∀ b ∈ 𝔱, s.1 *ᵥ b = b) ∧ ∃ d : ℕ, d.Coprime N ∧ MvPolynomialIsHomogeneousCondition_2 d s.1}, fun ⟨a, b, _, c, d⟩ ⟨a', b', _, c', d'⟩ =>
        ⟨mul_mem a a', fun x m => by rw [Units.val_mul, ← mulVec_mulVec, b' x m, b x m], _, c.mul_left c', derivationInProof_15 d d'⟩⟩,
        one_mem _, fun _ _ => one_mulVec _, 1, N.coprime_one_left, one_pos, by simp, 1, 1, by simp [isAlgebraicIff], by simp [isAlgebraicIff]⟩, fun _ => Iff.rfl⟩
    have aevalEqZero := lNeCard 𝒮 u T fun l m => by
      obtain ⟨s, s1, q, A, s2, s3Impl, s4Impl, cardGt, synthInstanceCheckSynthOrder⟩ := primrecGtUnpair l m
      have natDegreeBound : ∀ a ∈ T, a ≠ l → a.1 ^ (2 * D.n + 1) ∣ _ := fun a b c =>
        (dvd_prod_of_mem (fun a : PrImpl => a.1 ^ (2 * D.n + 1)) (mem_erase.2 ⟨c, b⟩)).mul_left 3
      have isAdicCompleteIdeal : ∀ a ∈ T, q.Coprime a := fun a b => s3Impl.of_dvd_right ((eq_or_ne a l).elim (fun e => e ▸ dvd_mul_right _ _) fun c =>
        ((dvd_pow_self _ (by omega)).trans (natDegreeBound a b c)).mul_left _)
      exact ⟨s, (hS s).2 ⟨s1, s2, q, hN ▸ (s3Impl.of_dvd_right ((dvd_mul_right _ _).mul_left _)).mul_right
        (Nat.Coprime.prod_right fun a b => (isAdicCompleteIdeal a b).pow_right _), s4Impl⟩, synthInstanceCheckSynthOrder, fun a b c =>
          mulMemIntermediateField (u1 a b).1 (natDegreeBound a b c) (instValuationSubringMax cardGt (a.2.coprime_iff_not_dvd.1 (isAdicCompleteIdeal a b).symm))⟩
    clear primrecGtUnpair hB prodEqZero logBound_4 ta genIdentity st rangeLeStar
    obtain ⟨ω, o⟩ : ∃ ω, ω = existsIsUnitFactorial (w (N ^ 2)) := ⟨_, rfl⟩
    have oneMemPow : ∀ l : PrImpl, existsCastSubmatrix l ω ∈ intermediateFieldInProof_13 D.n l := fun l => o ▸ kkImpl.2 ⟨instMaxInProof_2 _, instMaxInProof_2 _⟩
    have continuousLinearMapInProof := (hG _).1 (mul_mem ((hG ω).2 (o ▸ ⟨expIdentity_19 _ hSubringEqPowPos, (funext fun i => ((Int.castRingHom ℚ).map_mulVec _ t i).symm).trans
      (congrArg zeroLocusGt (injectiveIdentity.2.2.1 _ hSubringEqPowPos).1)⟩)) g1)
    have subgroupInProof_2 : ∀ l : PrImpl, ‖(N : ℚ_[l])‖ * ‖(existsCastSubmatrix l (ω * g)).1‖ ≤ 1 ∧ ‖(N : ℚ_[l])‖ * ‖(existsCastSubmatrix l (ω * g))⁻¹.1‖ ≤ 1 := fun l => by
      rw [map_mul]
      by_cases m : l ∈ T
      · have k : ∀ r : ℝ, 0 ≤ r → r ≤ l.1 ^ D.n → ‖(N : ℚ_[l])‖ * r ≤ 1 := fun r a b => (mul_le_mul (normBoundInProof_9 (sumSubDistribSubEqAddNegGt l m)) b a (by positivity)).trans_eq (by
          rw [Padic.norm_p, ← mul_pow, inv_mul_cancel₀ (Nat.cast_ne_zero.2 l.2.ne_zero), one_pow])
        exact ⟨k _ (norm_nonneg _) (algebraMapMemV (inv_mem (oneMemPow l)) (normLeR (inv_mem ((g2 l).1 m)) (by simpa using (u1 l m).1.1))),
          k _ (norm_nonneg _) (normLeR (oneMemPow l) (algebraMapMemV ((g2 l).1 m) (by simpa only [_root_.mul_inv_rev, inv_mul_cancel_right, mul_inv_cancel_right] using (u1 l m).1.2)))⟩
      · exact (kkImpl.1 (mul_mem (oneMemPow l) ((g2 l).2 m))).imp (mul_le_one₀ (AdicIndexBounds.NormNatCastEqOneIffPadicTheory.logBound_23 N) (norm_nonneg _)) (mul_le_one₀ (AdicIndexBounds.NormNatCastEqOneIffPadicTheory.logBound_23 N) (norm_nonneg _))
    obtain ⟨A₁, e1⟩ := xIdentity_58 fun l => (canonicalHeightsIdentity_7 N (ω * g).1).trans_le (subgroupInProof_2 l).1
    obtain ⟨A₂, e2⟩ := xIdentity_58 fun l => (canonicalHeightsIdentity_7 N (ω * g)⁻¹.1).trans_le (subgroupInProof_2 l).2
    obtain ⟨A₃, e3Impl⟩ := xIdentity_58 (X := (ω * g)⁻¹.1 * isAlgebraicIff (γ (N ^ 2)) * (ω * g).1) fun l => by
      rw [canonicalHeightsIdentity_6, map_mul]
      by_cases m : l ∈ T
      · have := (finrankEqProd (kkImpl.1 ((g2 l).1 m)).1 _).trans ((nlImpl (kkImpl.1 ((g2 l).1 m)).2 _).trans (wittVector l m _ hSubringEqPowPos (pow_mul' l.1 _ _ ▸ pow_dvd_pow_of_dvd (sumSubDistribSubEqAddNegGt l m) 2)))
        simpa only [← o, _root_.mul_inv_rev, inv_inv, Units.val_mul, mul_assoc, Units.mul_inv_cancel_left] using this
      · have := kkImpl.1 (mul_mem (oneMemPow l) ((g2 l).2 m))
        exact (finrankEqProd this.1 _).trans ((nlImpl this.2 _).trans (instMaxInProof_2 _))
    have := injectiveIdentity.2.2.2 N _ lv continuousLinearMapInProof.1 continuousLinearMapInProof.2 ⟨lv.1, (ω * g).det_ne_zero, A₁, A₂, e1, coe_units_inv (ω * g) ▸ e2⟩
      ⟨A₃, by rw [e3Impl, ← mul_assoc, Units.mul_inv_cancel_left]⟩
    rw [← card_powerset, ← Nat.cast_le (α := ℕ∞), ← Set.encard_coe_eq_coe_finsetCard]
    refine le_trans (Set.encard_le_encard fun J m => ?_) ((Set.encard_image_le
      (fun Λ : Set (FlipCondition D.n ℚ) => T.filter fun l => ¬ ∀ B ∈ Λ, ‖(u l)⁻¹.1 * canonicalHeights_3 B‖ ≤ 1) _).trans this)
    obtain ⟨s, s1, s2⟩ := aevalEqZero J (mem_powerset.1 m)
    obtain ⟨s3Impl, s4Impl, d, cardGt, synthInstanceCheckSynthOrder⟩ := (hS s).1 s1
    have e4 : s.1 * isAlgebraicIff (w (N ^ 2))⁻¹.1 * (ω * g).1 = (s * g).1 := congrArg Units.val (show s * (existsIsUnitFactorial (w (N ^ 2)))⁻¹ * (ω * g) = s * g by
      rw [← o, mul_assoc, inv_mul_cancel_left])
    have e5 : ∀ l, (u l)⁻¹.1 * canonicalHeights_3 (s * g).1 = ((u l)⁻¹ * existsCastSubmatrix l s * u l * ((u l)⁻¹ * existsCastSubmatrix l g)).1 := fun l =>
      congrArg Units.val (show (u l)⁻¹ * existsCastSubmatrix l (s * g) = _ by simp [mul_assoc])
    refine ⟨_, ⟨s.1, d, s3Impl, s4Impl, cardGt, synthInstanceCheckSynthOrder, rfl⟩, Finset.ext fun l => mem_filter.trans ⟨fun a => by_contra fun b => a.2 ?_, fun a =>
      ⟨mem_powerset.1 m a, fun b => (s2 l (mem_powerset.1 m a)).2 a (normLeR ((g2 l).1 (mem_powerset.1 m a)) (e5 l ▸ b _
        ⟨1, 1, N.coprime_one_left, by rw [e4]; simp [isAlgebraicIff]⟩))⟩⟩⟩
    rintro X ⟨d', A, c, e⟩
    obtain n0 | n0 := D.n.eq_zero_or_pos
    · exact (normLeHouse zero_le_one).2 fun i => (n0 ▸ i).elim0
    have := (finrankEqProd (instMaxInProof_2 A) _).trans (kkImpl.1 (mul_mem ((s2 l a.1).1 b) ((g2 l).1 a.1))).1
    rwa [← e5, mul_assoc, show canonicalHeights_3 _ * canonicalHeights_3 _ = _ from (map_mul (idealEqFinrank ℚ_[l]) _ _).symm, ← e4, ← e, Nat.cast_smul_eq_nsmul, map_nsmul, mul_smul_comm,
      ← Nat.cast_smul_eq_nsmul ℚ_[l], norm_smul, subgroupInProof_6.valuationEqOne_17 (l.2.coprime_iff_not_dvd.1
        (c.of_dvd_right ((dvd_pow_self _ n0.ne').trans (sumSubDistribSubEqAddNegGt l a.1))).symm), one_mul] at this
  have fin : 𝔅.Finite := by_contra fun i => let ⟨T, a, b⟩ := Set.Infinite.exists_subset_card_eq i E
    (logLeFinrank T a).not_gt (b ▸ Nat.lt_two_pow_self)
  obtain ⟨Y, hY⟩ : ∃ Y, Y = B + E + 2 := ⟨_, rfl⟩
  have y1Impl : N₀ ≤ Y ^ c₁ := n0.trans (Nat.pow_le_pow_left (by omega) _)
  have y2 : N₀ + 2 ≤ Y ^ (c₁ + 2) := by
    have := Nat.mul_le_mul_left (Y ^ c₁) (Nat.pow_le_pow_left (show 2 ≤ Y by omega) 2)
    have := Nat.pow_pos (n := c₁) (show 0 < Y by omega)
    rw [pow_add]; omega
  refine ⟨d₁ * d₂ * N₁ * c₀, fin.toFinset.image (·.1), Nat.mul_pos (Nat.mul_pos (Nat.mul_pos ta.valuationBound_5.1 d2) totalDegreeIffEval.1) (hc ▸ Nat.mul_pos
    (Nat.factorial_pos _) (Int.natAbs_pos.2 fun z => detNeZero (R := ℚ) D.mem ((Int.cast_det (isKillingDistinct D.L ℤ)).symm.trans (by rw [z, Int.cast_zero])))), ?_,
    (Nat.pow_le_pow_right two_pos card_image_le).trans (logLeFinrank _ fin.coe_toFinset.le), fun l _ W a b c x m => ?_⟩
  · rw [← hY, pow_add, pow_add, pow_add, pow_add, pow_mul, pow_one]
    exact (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (ta.valuationBound_5.2.1.trans y1Impl) (d3.trans (Nat.pow_le_pow_left y2 _))) (by omega))
      (Nat.lt_pow_self (by omega)).le).trans (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by omega)))
  · obtain ⟨x₀, p, q⟩ := not_not.1 (fun k => b (mem_image.2 ⟨⟨l, Fact.out⟩, fin.mem_toFinset.2 ((hB _).2 ⟨a, W, c, k⟩), rfl⟩)) x m
    exact ⟨x₀, p, q.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (Nat.one_le_cast.2 (Fact.out : l.Prime).pos) (by omega)) (norm_nonneg _))⟩
end PureShimura.GaloisRepresentations.MonoCondition
