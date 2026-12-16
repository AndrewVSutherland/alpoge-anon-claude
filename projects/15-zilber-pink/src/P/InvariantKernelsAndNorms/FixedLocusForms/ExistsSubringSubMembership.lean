import P.InvariantKernelsAndNorms.FixedLocusForms.RedDvdMulLeft
import P.InvariantKernelsAndNorms.FixedLocusForms.AdjugateCast

set_option autoImplicit false
noncomputable section
namespace PureShimura.FixedLocusForms.SignMulSelfEqNatAbsSubsetConnectedTheory
open Matrix PureShimura.L PureShimura.GaloisActionOnPoints.TraceZeroMulVecInjectiveTheory PureShimura.InvariantKernel PureShimura.InvariantKernel.A PureShimura.FixedLocusForms.Bc
open W (TrdegOverCondition_2 matrixInProof_6 aevalIff_2 IsStarProjectionCondition PrimeMatrixCondition DenMatrixCondition)
theorem subMembershipEqMul (D D' : Dt) (p : Matrix (Fin D.n) (Fin D'.n) ℚ) (N : ℕ) (s : IsStarProjectionCondition D) (s' : IsStarProjectionCondition D') (b : PrimeMatrixCondition D' D p N N)
    (k' : |(isKillingDistinct D'.L ℤ).det| ≤ N) :
    ∃ q, 0 < q ∧ q ≤ (N + 2) ^ 5 ∧ ∀ M, ∀ γ' ∈ D'.subMembership (M * q), ∃ γ ∈ D.subMembership (3 * M), isAlgebraicIff γ * p = p * isAlgebraicIff γ' := by
  obtain ⟨q, q0, q1Impl, hq⟩ := denIffCastRingHom.1 b.1
  choose P ePImpl using fun i j => Subring.mem_bot.1 (hq i j)
  have d0 : ∀ D : Dt, (isKillingDistinct D.L ℤ).det ≠ 0 := fun D z => detNeZero (R := ℚ) D.mem (((Int.castRingHom ℚ).map_det (isKillingDistinct D.L ℤ)).symm.trans (by rw [z, map_zero]))
  obtain ⟨d, mvPolynomialInProof_20⟩ : ∃ d, d = (isKillingDistinct D.L ℤ).det * (isKillingDistinct D'.L ℤ).det * q ^ 2 := ⟨_, rfl⟩
  refine ⟨3 * d.natAbs, mul_pos three_pos (Int.natAbs_pos.2 (mvPolynomialInProof_20 ▸ mul_ne_zero (mul_ne_zero (d0 D) (d0 D')) (by positivity))), ?_, fun M => ?_⟩
  · have a : ∀ x : ℤ, |x| ≤ N → x.natAbs ≤ N + 2 := fun x h => by rw [Int.abs_eq_natAbs] at h; omega
    rw [mvPolynomialInProof_20, Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast, show (N + 2) ^ 5 = (N + 2) * ((N + 2) * (N + 2) * (N + 2) ^ 2) by ring]
    exact Nat.mul_le_mul (by omega) (Nat.mul_le_mul (Nat.mul_le_mul (a _ b.2.2.2.2.1) (a _ k')) (Nat.pow_le_pow_left (by omega) 2))
  have mvPolynomialInProof_5 : ∀ {n} (A B : FlipCondition n ℤ), AdelicGaloisAction.isAlgebraicIff (A * B) = AdelicGaloisAction.isAlgebraicIff A * AdelicGaloisAction.isAlgebraicIff B := fun A B => Matrix.map_mul (f := Int.castRingHom ℚ)
  have q1Impl : ∀ {n}, AdelicGaloisAction.isAlgebraicIff (1 : FlipCondition n ℤ) = 1 := map_one (Int.castRingHom ℚ).mapMatrix
  have az : ∀ {n} (t : ℤ) (A : FlipCondition n ℤ), AdelicGaloisAction.isAlgebraicIff (1 + t • A) = 1 + t • AdelicGaloisAction.isAlgebraicIff A := fun t A =>
    (map_add (Int.castRingHom ℚ).mapMatrix _ _).trans (by rw [map_one, map_zsmul]; rfl)
  have A : ∀ γ' ∈ D'.subMembership (M * (3 * d.natAbs)), ∃ G, expSym (3 * M) G 1 ∧ AdelicGaloisAction.isAlgebraicIff G * p = p * isAlgebraicIff γ' ∧ ∀ ω ∈ TrdegOverCondition_2 D, ω * AdelicGaloisAction.isAlgebraicIff G = AdelicGaloisAction.isAlgebraicIff G * ω := fun γ' h => by
    choose Z z using (((canonicalHeights D' _).1 γ').1 h).2
    have e : isAlgebraicIff γ' = 1 + ((M * (3 * d.natAbs) : ℕ) : ℤ) • AdelicGaloisAction.isAlgebraicIff (of Z) :=
      (congrArg AdelicGaloisAction.isAlgebraicIff (eq_add_of_sub_eq' (Matrix.ext z))).trans (az _ _)
    by_cases M0 : M * (3 * d.natAbs) = 0
    · exact ⟨1, AdelicGaloisAction.expSym_3, by simp [e, M0], by simp⟩
    obtain ⟨_, c⟩ := ext s' (s := AdelicGaloisAction.isAlgebraicIff (of Z)) fun ω w => (AdelicGaloisAction.overEqLift (Nat.pos_of_ne_zero M0)).1 (by
      have := mulIdentity_85 ((dvd_mul_right 3 _).mul_left M) h ω w
      rwa [e, mul_add, add_mul, mul_one, one_mul, add_right_inj, mul_smul_comm, smul_mul_assoc, natCast_zsmul, natCast_zsmul,
        ← Nat.cast_smul_eq_nsmul ℚ, ← Nat.cast_smul_eq_nsmul ℚ] at this)
    obtain ⟨T, t1, t2, -⟩ := c D p N N b
    obtain ⟨B, eB⟩ := den s s' b (P := of P) (q := q) (Matrix.ext fun i j => by
      simpa [matrixInProof_4] using congrArg (Rat.cast : ℚ → ℝ) (ePImpl i j)) t1 t2
    have g : AdelicGaloisAction.isAlgebraicIff (1 + (3 * M * d.sign : ℤ) • B) = 1 + ((M * (3 * d.natAbs) : ℕ) : ℤ) • T := by
      rw [az, eB, ← mvPolynomialInProof_20, smul_smul, mul_assoc, Int.sign_mul_self_eq_natAbs, mul_comm 3, mul_assoc, Nat.cast_mul, Nat.cast_mul]
      rfl
    exact ⟨1 + (3 * M * d.sign : ℤ) • B, fun i j => ⟨d.sign * B i j, by simp [mul_assoc, -zsmul_eq_mul]⟩, by
      rw [g, e, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, t1, Matrix.one_mul, Matrix.mul_one],
      fun ω w => by rw [g, mul_add, add_mul, mul_one, one_mul, mul_smul_comm, smul_mul_assoc, t2 ω w]⟩
  intro γ' h
  obtain ⟨G, g1, g2, continuousLinearMapInProof⟩ := A γ' h
  obtain ⟨G', -, f2, f3Impl⟩ := A _ (inv_mem h)
  have auImpl := (((canonicalHeights D' _).1 γ').1 h).1
  have existsEqNegOfNatSmul := Matrix.map_injective (m := Fin D.n) (n := Fin D.n) (f := (Int.cast : ℤ → ℚ)) Int.cast_injective
  have i : G * G' = 1 := existsEqNegOfNatSmul ((mvPolynomialInProof_5 ..).trans ((toPIdentity b (fun ω w => by rw [← mul_assoc, continuousLinearMapInProof ω w, mul_assoc, f3Impl ω w, mul_assoc]) (by simp) (by
    rw [Matrix.mul_assoc, f2, ← Matrix.mul_assoc, g2, Matrix.mul_assoc, show isAlgebraicIff γ' * isAlgebraicIff γ'⁻¹ = 1 from (idealIdentityIdentity γ').1, Matrix.mul_one,
      Matrix.one_mul])).trans q1Impl.symm))
  let γ : memPts D.n := ⟨G, G', i, mul_eq_one_comm.1 i⟩
  have hm : L.MvPolynomialIsHomogeneousCondition D.L (AdelicGaloisAction.isAlgebraicIff G) := gen b (P := LinearMap.eqLocus (LinearMap.mulLeft ℚ (AdelicGaloisAction.isAlgebraicIff G) ∘ₗ matrixInProof_14 D.L ℚ)
      (LinearMap.mulRight ℚ (AdelicGaloisAction.isAlgebraicIff G) ∘ₗ matrixInProof_14 D.L ℚ ∘ₗ (AdelicGaloisAction.isAlgebraicIff G).mulVecLin)) fun ω w x => by
    change AdelicGaloisAction.isAlgebraicIff G * ad D.L ℚ _ = ad D.L ℚ (AdelicGaloisAction.isAlgebraicIff G *ᵥ _) * AdelicGaloisAction.isAlgebraicIff G
    rw [mulVec_mulVec _ _ ω, ← continuousLinearMapInProof ω w, ← mulVec_mulVec, (ofRealIdentity_6 w).ad, (ofRealIdentity_6 w).ad, ← mul_assoc, ← continuousLinearMapInProof ω w, mul_assoc, mul_assoc, mulVec_mulVec, g2, ← mulVec_mulVec]
    refine congrArg _ (toPIdentity b (fun ω w => by rw [← mul_assoc, continuousLinearMapInProof ω w, mul_assoc, w, mul_assoc])
      (fun ω w => by rw [← mul_assoc, w, mul_assoc, continuousLinearMapInProof ω w, mul_assoc]) ?_)
    rw [Matrix.mul_assoc, ← b.2.2.1, ← Matrix.mul_assoc, g2, Matrix.mul_assoc, show isAlgebraicIff γ' * _ = _ from idealIdentityIdentity_3 auImpl x, Matrix.mul_assoc, g2,
      ← Matrix.mul_assoc, ← Matrix.mul_assoc, b.2.2.1]
    rfl
  have hz : L.MvPolynomialIsHomogeneousCondition D.L G := fun x => existsEqNegOfNatSmul ((mvPolynomialInProof_5 ..).trans (Eq.trans (by
    rw [show AdelicGaloisAction.isAlgebraicIff (ad D.L ℤ x) = ad D.L ℚ (zeroLocusGt x) from AdelicGaloisAction.mapMatrixIdentity_8 D.L (Int.castRingHom ℚ) x, hm, ← AdelicGaloisAction.castInProof]
    exact congrArg (· * _) (AdelicGaloisAction.mapMatrixIdentity_8 D.L (Int.castRingHom ℚ) _).symm) (mvPolynomialInProof_5 ..).symm))
  have y0Impl : D'.y₀ ∈ D'.X := mem_connectedComponentIn D'.mem
  have mv : ∀ (g : memPts D.n) (g' : memPts D'.n), L.MvPolynomialIsHomogeneousCondition D.L g.1 → isAlgebraicIff g * p = p * isAlgebraicIff g' → g' ∈ D'.subMembership (M * (3 * d.natAbs)) → arithmeticAction g '' D.X ⊆ D.X := fun g g' a e m => by
    have r : ∀ {n} (g : memPts n), matrixInProof_4 (isAlgebraicIff g) = idealIdentity ℝ g := fun g => Matrix.ext fun _ _ => Rat.cast_intCast _
    have u : arithmeticAction g (aevalIff_2 p D'.y₀) = aevalIff_2 p (arithmeticAction g' D'.y₀) := (mulVec_mulVec ..).trans (Eq.trans (congrArg (· *ᵥ _) (show idealIdentity ℝ g * matrixInProof_4 p = matrixInProof_4 p * idealIdentity ℝ g' by
      simpa only [mulIdentity_4, r] using congrArg matrixInProof_4 e)) (mulVec_mulVec ..).symm)
    refine ((isPreconnected_connectedComponentIn.image (idealIdentity ℝ g *ᵥ ·) (by fun_prop)).subset_connectedComponentIn
      ⟨_, b.2.2.2.1 _ y0Impl, u⟩ (Set.forall_mem_image.2 fun _ c => L.MvPolynomialIsHomogeneousCondition.pts (fun x => ?_) (idealIdentityIdentity g).1 (yMemPts c))).trans_eq
        (connectedComponentIn_eq (b.2.2.2.1 _ ((((canonicalHeights D' _).1 g').1 m).1.2.le ⟨_, y0Impl, rfl⟩))).symm
    rw [matrixIdentity_13, matrixIdentity_13, pi_eq_sum_univ' x]
    simp only [map_sum, map_smul, mulVec_sum, mulVec_smul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
    refine Finset.sum_congr rfl fun i _ => congrArg _ ?_
    have := congrArg AdelicGaloisAction.CastAddHomCompLeftTheory.cardIdentity_2 (a (Pi.single i 1))
    rw [map_mul, map_mul, AdelicGaloisAction.CastAddHomCompLeftTheory.cardIdentityIdentity, AdelicGaloisAction.CastAddHomCompLeftTheory.cardIdentityIdentity, AdelicGaloisAction.CastAddHomCompLeftTheory.mulIdentity_7, show isAdicCompleteIdeal (zeroLocusGt (Pi.single i 1)) = Pi.single i 1 from
      funext fun k => by simp [isAdicCompleteIdeal, zeroLocusGt, Pi.single_apply, apply_ite (Rat.cast : ℚ → ℝ)]] at this
    exact this
  exact ⟨γ, Subgroup.subset_closure ⟨⟨hz, (mv γ γ' hz g2 h).antisymm (by
    conv_lhs => rw [← arithmeticActionEqEval D.X, ← mul_inv_cancel γ, arithmeticActionIdentity]
    exact Set.image_mono (mv γ⁻¹ _ (hz.fderivIdentity i) f2 (inv_mem h)))⟩, g1⟩, g2⟩
end PureShimura.FixedLocusForms.SignMulSelfEqNatAbsSubsetConnectedTheory
namespace PureShimura.FixedLocusForms.MatrixPosDefCondition
open Matrix Complex PureShimura.L PureShimura.InvariantKernel PureShimura.InvariantKernel.A
open W (subgroupInProof_4 IsStarProjectionCondition PrimeMatrixCondition aevalIff_2 RankMatrixCondition Int)
open AutomorphicForms (BasisAevalIdentityCondition adjoinEqA SubmoduleCondition)
open AutomorphicForms.P (mvPolynomialEqSum)
open N (IsUnitCondition ComapIdentitySubmoduleCondition)
open Z.submonoidCondition (idealIdentity_7 ofRealInProof ofRealInProof_2)
theorem existsSubringSubMembership (cn : BasisAevalIdentityCondition) (k : ModelClosedConditionCondition) (withLpEqStar : SubsemiringDepCoprimeCondition) (red : SubmoduleIsHomogeneousCondition) (submoduleInProof_37 : F.RelBoundSubmoduleSubmoduleCondition) (subringInProof_501 : AutomorphicForms.SubalgebraCastGtCondition) (bp : AutomorphicForms.SubmoduleSubmoduleSubringCondition) (sl : AutomorphicForms.MinpolyIdentitySliceCondition) (matrixInProof_30 : AutomorphicForms.IsCompactIsOpenCondition)
    (fg : SubringCondition_3) (existsInjectiveIdealSpan : DetSubMembershipCondition) (D H : Dt) (φ : Matrix (Fin D.n) (Fin H.n) ℚ) (N X : ℕ) (s : IsStarProjectionCondition D) (s' : IsStarProjectionCondition H) (b : PrimeMatrixCondition H D φ N X) :
    ∃ j : MatrixMvPolynomialCondition H.n ℝ → ℂ, (∀ y ∈ H.X, j y ≠ 0) ∧ (∀ M w f, 3 ∣ M → D.subringInProof_4 M w f → ∀ γ ∈ D.subMembership M, ∀ M', ∀ γ' ∈ H.subMembership M',
      isAlgebraicIff γ * φ = φ * isAlgebraicIff γ' → ∀ y ∈ H.X, j (arithmeticAction γ' y) ^ w * f (matrixInProof_4 φ *ᵥ arithmeticAction γ' y) =
        H.castGt (adjoinEqA H γ') y ^ (D.n / H.n * w) * (j y ^ w * f (matrixInProof_4 φ *ᵥ y))) ∧ (∀ M M' w f, 3 ∣ M → (∀ γ' ∈ H.subMembership M', ∃ γ ∈ D.subMembership M, isAlgebraicIff γ * φ = φ * isAlgebraicIff γ') →
      D.subringInProof_4 M w f → H.subringInProof_4 M' (D.n / H.n * w) fun y => j y ^ w * f (aevalIff_2 φ y)) ∧ ∀ M w r (z : MatrixMvPolynomialCondition D.n ℝ → Fin r → ℂ) Δ M' k f,
        RankMatrixCondition D M w z Δ → 0 < M' → H.subringInProof_4 M' (D.n / H.n * w * k) f → Int H.X Set.univ k f fun y => j y ^ w • z (aevalIff_2 φ y) := by
  obtain ⟨h, e0, -⟩ := aEqZero_8 s' s b
  obtain ⟨u, u1, ⟨-, LinearIndependentEvalCondition, isUnitComap, primrecGtUnpair⟩, wittVector⟩ := sMemEval s' s b cn k withLpEqStar
  generalize D.n / H.n = e at *
  have lm : ∀ {M M' γ}, M ∣ M' → γ ∈ D.subMembership M' → γ ∈ D.subMembership M := fun d => by
    apply Subgroup.closure_mono fun γ h => ?_
    exact ⟨h.1, fun i j => (Int.natCast_dvd_natCast.2 d).trans (h.2 i j)⟩
  have law : ∀ M w f, 3 ∣ M → D.subringInProof_4 M w f → ∀ γ ∈ D.subMembership M, ∀ M', ∀ γ' ∈ H.subMembership M', isAlgebraicIff γ * φ = φ * isAlgebraicIff γ' → ∀ y ∈ H.X,
      u (arithmeticAction γ' y) ^ w * f (matrixInProof_4 φ *ᵥ arithmeticAction γ' y) = H.castGt (adjoinEqA H γ') y ^ (e * w) * (u y ^ w * f (matrixInProof_4 φ *ᵥ y)) := fun M w f d a γ g M' γ' g' t y m => by
    obtain ⟨p, r⟩ := (wittVector y m).2.1 γ (lm d g) γ' (((canonicalHeights H M').1 _).1 g').1 t
    rw [← p, a.2 γ g (matrixInProof_4 φ *ᵥ y) (b.2.2.2.1 y m), pow_mul, ← mul_assoc, ← mul_assoc, ← mul_pow, ← mul_pow, ← r]; rfl
  have isHomogeneousIdentity : ∀ M M' w f, 3 ∣ M → (∀ γ' ∈ H.subMembership M', ∃ γ ∈ D.subMembership M, isAlgebraicIff γ * φ = φ * isAlgebraicIff γ') → D.subringInProof_4 M w f →
      H.subringInProof_4 M' (e * w) fun y => u y ^ w * f (aevalIff_2 φ y) := fun M M' w f d l a => ⟨AutomorphicForms.P.powGtMem ((AutomorphicForms.P.subalgebraInProof_6 H).mul_mem (pow_mem u1 w)
        (h.castGtDet k a.1)) fun y _ => by simp [aevalIff_2, matrixInProof_4], fun γ' g' y m => let ⟨γ, g, t⟩ := l γ' g'; law M w f d a γ g M' γ' g' t y m⟩
  refine ⟨u, fun y m => (wittVector y m).1, law, isHomogeneousIdentity, fun M w r z Δ M' k f E M0 F => ?_⟩
  obtain ⟨-, M1Impl, M3Impl, finsuppStrictBound, -⟩ := E.pos
  obtain ⟨c, existsInjectiveIdealSpan⟩ := existsInjectiveIdealSpan D.n
  obtain ⟨q, q0, -, existsInjectiveIdealSpan⟩ := existsInjectiveIdealSpan D H φ (N + X + (isKillingDistinct H.L ℤ).det.natAbs) le_rfl s s' ⟨Bc.impDenIdentity b.1 (by omega), b.2.1, b.2.2.1,
    b.2.2.2.1, b.2.2.2.2.1.trans (by omega), b.2.2.2.2.2⟩ (by rw [Int.abs_eq_natAbs]; omega)
  refine (fg H _ _ (e * w) _ _ s' (onePoint_31.maxIdentity (mul_pos M1Impl q0) (M3Impl.mul_right q)) (mul_pos e0 finsuppStrictBound) (fun i => ModCastBetaReduceTheory.arithmeticActionIff.2 (isHomogeneousIdentity M _ w _ M3Impl
    (fun γ' g => (existsInjectiveIdealSpan M γ' g).imp fun _ p => ⟨lm (dvd_mul_left _ _) p.1, p.2⟩) (E.isHomogeneousIdentity i))) fun k f F => ?_).2 _ _ k f
      (onePoint_31.maxIdentity (mul_pos three_pos M0) (dvd_mul_right _ _)) (ModCastBetaReduceTheory.arithmeticActionIff.2 (AlgebraicCoordinates.K.subringInProof_38 F (dvd_mul_left _ _)))
  obtain ⟨K, K0, hK⟩ := mulIdentity_44 s' b.2.1 b.2.2.1
  obtain ⟨n, ws⟩ := matrixIdentity_28 s' s b
  obtain ⟨𝒞, f1, f2, f3Impl⟩ := AutomorphicForms.Y.submoduleSubmoduleLtSubring red submoduleInProof_37 cn subringInProof_501 bp D (M * K) _ _ (mul_pos M1Impl K0) n
  rw [ws] at f2 f3Impl
  have key : ∀ a ∈ 𝒞, ∃ C : ℝ, ∀ y ∈ H.X, matrixInProof_4 φ *ᵥ y ∈ a.set → ‖f y‖ ≤ C * ‖u y ^ w • z (matrixInProof_4 φ *ᵥ y)‖ ^ k := fun a ha => by
    obtain ⟨a1, a2, k₀, G, mvPolynomialInProof, submonoidInProof, ε, ε0, G2⟩ := f3Impl a ha
    obtain ⟨a', ζ, p⟩ := pull s' s b sl a a2
    have c1 : IsCompact ((matrixInProof_4 φ).mulVec ⁻¹' a.K) := (LinearMap.isClosedEmbedding_of_injective (f := (matrixInProof_4 φ).mulVecLin)
      (LinearMap.ker_eq_bot.2 h.inj)).isCompact_preimage a.existsValuationSubringAlgebraMap.1
    have c2 : (matrixInProof_4 φ).mulVec ⁻¹' a.K ⊆ H.X := fun x m => let ⟨y, t, r⟩ := a1 m; h.inj r ▸ t
    obtain ⟨η, hValuePos_3, O, -, IdealMvPolynomialCondition_5, -, OfFunCondition⟩ := matrixInProof_30 H 3 a' _ three_pos c1 c2
    obtain ⟨Θ, t1, t2, -⟩ := OfFunCondition _ f F
    obtain ⟨T, hT⟩ := ((isCompact_closedBall 0 1).prod (c1.image_of_continuousOn (((continuousContinuous H).1 _ mvPolynomialEqSum).1.mono
      c2))).exists_bound_of_continuousOn (t1.continuousOn.mono (Set.prod_mono (Metric.closedBall_subset_ball
        (Real.one_lt_exp_iff.2 (by positivity))) IdealMvPolynomialCondition_5))
    obtain ⟨R, hR⟩ := c1.isBounded.exists_norm_le
    obtain ⟨C, hC⟩ := mulBoundInProof_21 (E.int _ k₀ _ (mul_pos M1Impl K0) (AlgebraicCoordinates.K.subringGtPow submonoidInProof w))
    refine ⟨|T| * ((|LinearIndependentEvalCondition| * (1 + |R|) ^ isUnitComap) ^ w * (1 + |C| / ε ^ w)) ^ k, fun y m ⟨t, t0, x, x1, tr⟩ => ?_⟩
    obtain ⟨x, x2Impl, rfl⟩ := a1 x1
    have i0 : ∀ j, 0 ≤ (I * t j).im := fun j => by simpa using t0 j
    obtain ⟨p1, p2⟩ := p fun j => I * t j
    have lamGt_3 := (singleEqProdIdentity s' s b m).1 (p1 ▸ tr :)
    have b1Impl := G2 _ x1 _ _ i0 tr
    have b2Impl := congrArg norm ((div_eq_iff (wittVector x x2Impl).1).2 ((wittVector x x2Impl).2.2 a a' _ _ y p1 (p2 i0) lamGt_3))
    have b3Impl : ‖(u x)⁻¹‖ ≤ |LinearIndependentEvalCondition| * (1 + |R|) ^ isUnitComap := (primrecGtUnpair x x2Impl).trans (by
      gcongr
      exacts [le_abs_self _, (hR x x1).trans (le_abs_self R)])
    have b4Impl := hC _ tr.1
    rw [← t2 x x2Impl (IdealMvPolynomialCondition_5 ⟨x, x1, rfl⟩) _ y (fun j => (neg_lt_zero.2 hValuePos_3).trans_le (p2 i0 j)) lamGt_3, norm_mul, pow_mul, pow_mul, norm_pow,
      norm_pow, ← b2Impl, div_eq_mul_inv, norm_mul, norm_mul, mul_assoc |T|, ← mul_pow, norm_smul, norm_pow]
    have J0Impl := norm_nonneg (D.castGt (D.e2 (a.subringExt fun j => I * t j)) (matrixInProof_4 φ *ᵥ x))
    generalize ‖D.castGt _ _‖ = J at b1Impl J0Impl ⊢
    have pointSubmoduleLePow : J ^ w ≤ (1 + |C| / ε ^ w) * ‖z (matrixInProof_4 φ *ᵥ y)‖ := le_of_pow_le_pow_left₀ mvPolynomialInProof.ne' (by positivity) (by
      rw [mul_pow, pow_right_comm]
      refine le_trans ?_ (mul_le_mul_of_nonneg_right ((le_add_of_nonneg_left zero_le_one).trans (le_self_pow₀
        (le_add_of_nonneg_right (by positivity)) mvPolynomialInProof.ne')) (by positivity))
      rw [div_mul_eq_mul_div, le_div_iff₀' (by positivity), ← mul_pow]
      exact (pow_le_pow_left₀ (by positivity) b1Impl w).trans ((norm_pow _ _).ge.trans (b4Impl.trans (by gcongr; exact le_abs_self C))))
    refine mul_le_mul ((hT _ ⟨mem_closedBall_zero_iff.2 ((pi_norm_le_iff_of_nonneg zero_le_one).2 fun j => ?_), x, x1, rfl⟩).trans
      (le_abs_self T)) (pow_le_pow_left₀ (by positivity) ?_ k) (by positivity) (abs_nonneg T)
    · dsimp only
      rw [SiegelModularVarieties.ex, norm_exp, Real.exp_le_one_iff, show (2 * (3 : ℕ) : ℂ) = (6 : ℝ) by norm_num]
      simpa using mul_nonneg Real.two_pi_pos.le (div_nonneg (p2 i0 j) (by norm_num : (0 : ℝ) ≤ 6))
    · rw [mul_pow, mul_pow]
      exact (mul_le_mul (mul_le_mul_of_nonneg_left pointSubmoduleLePow (by positivity)) (pow_le_pow_left₀ (norm_nonneg _) b3Impl w) (by positivity)
        (by positivity)).trans_eq (by ring)
  choose! C hC using key
  obtain ⟨B, hB⟩ := (f1.image C).bddAbove
  refine ⟨B, fun y m => ?_⟩
  obtain ⟨γ, g, st, a, ha, t⟩ := f2 _ ⟨y, m, rfl⟩
  obtain ⟨γ', g', l⟩ := hK γ (lm (dvd_mul_left _ _) g) st
  have i := (((canonicalHeights H 3).1 _).1 g').1
  have := (hC a ha _ (AutomorphicForms.Y.arithmeticActionMembership_3 i m) (((wittVector y m).2.1 γ (lm (M3Impl.mul_right K) g) γ' i l).1 ▸ t)).trans
    (mul_le_mul_of_nonneg_right (hB ⟨a, ha, rfl⟩) (by positivity))
  rw [F.2 γ' g' y m, show u _ ^ w • z _ = H.castGt (adjoinEqA H γ') y ^ (e * w) • u y ^ w • z (matrixInProof_4 φ *ᵥ y) from funext fun j =>
    law M w _ M3Impl (E.isHomogeneousIdentity j) γ (lm (dvd_mul_right _ _) g) 3 γ' g' l y m, norm_smul, mul_pow, mul_left_comm, norm_mul, pow_mul,
    norm_pow] at this
  exact le_of_mul_le_mul_left this (pow_pos (norm_pos_iff.2 (pow_ne_zero _ (AutomorphicForms.P.valuationSubringValuation cn i m).1)) k)
end PureShimura.FixedLocusForms.MatrixPosDefCondition
