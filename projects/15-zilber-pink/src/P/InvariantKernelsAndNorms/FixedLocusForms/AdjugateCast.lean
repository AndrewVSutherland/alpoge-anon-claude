import P.InvariantKernelsAndNorms.FixedLocusForms.DetSubMembershipCondition
import P.InvariantKernelsAndNorms.TraceFormEmbeddings.MulVecMulVecTraceSum
import P.PureShimuraVarieties.HermitianSymmetricDomains.EvalIff
import P.PureShimuraVarieties.AdelicGaloisAction.NsmulApplyAddMonoidHom
import P.PureShimuraVarieties.ShimuraDatumOperations.MulLeToMatrix

set_option autoImplicit false
noncomputable section
namespace PureShimura.FixedLocusForms.SignMulSelfEqNatAbsSubsetConnectedTheory
open Matrix PureShimura.L PureShimura.GaloisActionOnPoints.TraceZeroMulVecInjectiveTheory PureShimura.InvariantKernel PureShimura.InvariantKernel.A PureShimura.FixedLocusForms.Bc
open W (TrdegOverCondition_2 matrixInProof_6 aevalIff_2 IsStarProjectionCondition PrimeMatrixCondition DenMatrixCondition)

theorem traceIdentity_4 {n : ℕ} {A : FlipCondition n ℝ} (h : IsIntegral ℤ A) : IsIntegral ℤ A.trace := by
  have k := map_isIntegral_int (algebraMap ℝ ℂ).mapMatrix h
  rw [← isIntegral_algebraMap_iff (B := ℂ), show algebraMap ℝ ℂ A.trace = ((algebraMap ℝ ℂ).mapMatrix A).trace from by simp [trace],
    trace_eq_sum_roots_charpoly]
  refine (integralClosure ℤ ℂ).multiset_sum_mem fun μ m => ?_
  obtain ⟨P, a, b⟩ := k
  have := spectrum.subset_polynomial_aeval _ (P.map (algebraMap ℤ ℂ)) ⟨μ, mem_spectrum_iff_isRoot_charpoly.2 (Polynomial.isRoot_of_mem_roots m), rfl⟩
  rw [Polynomial.aeval_map_algebraMap, show Polynomial.aeval ((algebraMap ℝ ℂ).mapMatrix A) P = 0 from b] at this
  exact ⟨P, a, by_contra fun z => spectrum.mem_iff.1 this (by
    rw [sub_zero]; exact (Ne.isUnit ((Polynomial.eval_map _ μ).trans_ne z)).map _)⟩
theorem isIntegralInProof_120 {R : Type} [Ring R] {e A : R} (i : e * e = e) (c : Commute e A) (h : IsIntegral ℤ A) : IsIntegral ℤ (e * A) := by
  obtain ⟨P, a, b⟩ := h
  have k : ∀ P : Polynomial ℤ, e * Polynomial.aeval (e * A) P = e * Polynomial.aeval A P := fun P => by
    simp only [Polynomial.aeval_eq_sum_range, Finset.mul_sum, mul_smul_comm, c.mul_pow, ← mul_assoc, ← pow_succ', IsIdempotentElem.pow_succ_eq _ i]
  refine ⟨Polynomial.X * P, Polynomial.monic_X.mul a, (map_mul (Polynomial.aeval (e * A)) _ _).trans ?_⟩
  rw [Polynomial.aeval_X, congrArg (· * _) c.eq, mul_assoc, k, show Polynomial.aeval A P = 0 from b, mul_zero, mul_zero]
def ColDetAbsoluteValueColData {l m : Type} (A : Matrix l m ℝ) : Prop := ∀ i j, A i j ∈ integralClosure ℤ ℝ
theorem ColDetAbsoluteValueColData.mul {l m o : Type} [Fintype m] {A : Matrix l m ℝ} {B : Matrix m o ℝ} (h : ColDetAbsoluteValueColData A) (k : ColDetAbsoluteValueColData B) : ColDetAbsoluteValueColData (A * B) :=
  fun i j => sum_mem fun a _ => mul_mem (h i a) (k a j)
theorem castInProof_12 {l m : Type} (A : Matrix l m ℤ) : ColDetAbsoluteValueColData (A.map (Int.cast : ℤ → ℝ)) := fun _ _ => intCast_mem _ _
variable {D D' : Dt} {p : Matrix (Fin D.n) (Fin D'.n) ℚ} {N X M : ℕ} {e : FlipCondition D.n ℝ}
theorem intCastMemDet (a : matrixInProof_40 D e) : ColDetAbsoluteValueColData (isKillingDistinct D.L ℝ * e) := fun i j => by
  have z : ∀ i, ad D.L ℝ (Pi.single i 1) = (D.L.c i).map (Int.castRingHom ℝ) := fun i => by simp [ad, Pi.single_apply]
  rw [show (isKillingDistinct D.L ℝ * e) i j = Pi.single i 1 ⬝ᵥ isKillingDistinct D.L ℝ *ᵥ e *ᵥ Pi.single j 1 by simp [mul_apply, mulVec, dotProduct, Pi.single_apply],
    traceIdentity, a.1.ad, ← mul_assoc, a.1, mul_assoc]
  refine traceIdentity_4 (isIntegralInProof_120 a.2.1 (Commute.mul_right (a.1 _).symm (a.1 _).symm) ?_)
  rw [z, z, ← Matrix.map_mul]
  exact map_isIntegral_int (Int.castRingHom ℝ).mapMatrix (Matrix.isIntegral _)
theorem countableLeIntermediateField (D : Dt) : (isKillingDistinct D.L ℤ).adjugate.map (Int.cast : ℤ → ℝ) * isKillingDistinct D.L ℝ = ((isKillingDistinct D.L ℤ).det : ℝ) • 1 := by
  have := congrArg (Int.castRingHom ℝ).mapMatrix (adjugate_mul (isKillingDistinct D.L ℤ))
  rw [map_mul, map_zsmul, map_one, ← Int.cast_smul_eq_zsmul ℝ] at this
  exact this
theorem mulIdentity_1543 {π s} (a : matrixInProof_40 D e) (S : Sc D' D π e s) : isKillingDistinct D'.L ℝ * s = πᵀ * isKillingDistinct D.L ℝ := by
  have k : isKillingDistinct D'.L ℝ * (s * π) = πᵀ * isKillingDistinct D.L ℝ * π := mvPolynomialIdentity_4 fun u v => by
    rw [← mulVec_mulVec, ← mulVec_mulVec v (_ * isKillingDistinct D.L ℝ), ← mulVec_mulVec _ πᵀ, dotProduct_mulVec u πᵀ, vecMul_transpose, traceIdentity, traceIdentity, S.ad, S.ad,
      S.pm.1.ad, ← Matrix.mul_assoc _ _ s, trace_mul_comm _ s]
    simp only [← Matrix.mul_assoc]
    rw [← S.pm.1 u, Matrix.mul_assoc _ s π, Matrix.mul_assoc _ s π, mul_assoc _ (s * π) (s * π), S.pm.2.1]
  rw [← S.starIdentity_2, ← S.psImpl, ← Matrix.mul_assoc s, ← Matrix.mul_assoc, k, Matrix.mul_assoc, S.psImpl, Matrix.mul_assoc, ← a.1.isKillingDistinct, ← Matrix.mul_assoc,
    ← transpose_mul, S.epImpl]
theorem den (s : IsStarProjectionCondition D) (s' : IsStarProjectionCondition D') (b : PrimeMatrixCondition D' D p N X) {q : ℕ} {P : Matrix _ _ ℤ} (ePImpl : P.map (Int.cast : ℤ → ℝ) = (q : ℝ) • matrixInProof_4 p) {T : FlipCondition D.n ℚ} {Z : FlipCondition D'.n ℤ}
    (h : T * p = p * AdelicGaloisAction.isAlgebraicIff Z) (c : ∀ ω ∈ TrdegOverCondition_2 D, ω * T = T * ω) : ∃ B, AdelicGaloisAction.isAlgebraicIff B = ((isKillingDistinct D.L ℤ).det * (isKillingDistinct D'.L ℤ).det * q ^ 2 : ℤ) • T := by
  obtain ⟨r, e, σ, a, e1, -, S, -⟩ := cardIdentity s' s b
  have h' : matrixInProof_4 T * matrixInProof_4 p = matrixInProof_4 p * Z.map (Int.cast : ℤ → ℝ) := by
    rw [← mulIdentity_4, h, mulIdentity_4]; exact congrArg _ (Matrix.ext fun _ _ => Rat.cast_intCast _)
  have k : (((isKillingDistinct D.L ℤ).det : ℝ) * (isKillingDistinct D'.L ℤ).det * q ^ 2) • matrixInProof_4 T = ∑ i, (isKillingDistinct D.L ℤ).adjugate.map (Int.cast : ℤ → ℝ) * (isKillingDistinct D.L ℝ * e i) *
      P.map (Int.cast : ℤ → ℝ) * Z.map (Int.cast : ℤ → ℝ) * (isKillingDistinct D'.L ℤ).adjugate.map (Int.cast : ℤ → ℝ) * (P.map (Int.cast : ℤ → ℝ))ᵀ * (isKillingDistinct D.L ℝ * e i) := by
    rw [← mul_one (matrixInProof_4 T), ← e1, Finset.mul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← mul_assoc (map _ _) (isKillingDistinct D.L ℝ), countableLeIntermediateField, ePImpl, transpose_smul, Matrix.mul_assoc _ _ (isKillingDistinct D.L ℝ * e i), Matrix.smul_mul _ (matrixInProof_4 p)ᵀ, ← (a i).1.isKillingDistinct,
      ← Matrix.mul_assoc (matrixInProof_4 p)ᵀ, ← transpose_mul, ← mulIdentity_1543 (a i) (S i)]
    simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc, one_mul]
    rw [← Matrix.mul_assoc _ (isKillingDistinct D'.L ℝ), countableLeIntermediateField, ← Matrix.mul_assoc (matrixInProof_4 p), ← h', Matrix.mul_assoc, ← Matrix.mul_assoc (e i), commuteSpanInsert c (a i).1]
    simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.one_mul, smul_smul, Matrix.mul_assoc (matrixInProof_4 T), ← Matrix.mul_assoc (e i), (S i).psImpl]
    exact congrArg (· • _) (by ring)
  choose B hB using fun i j => IsIntegrallyClosed.isIntegral_iff.1 ((isIntegral_algebraMap_iff (R := ℤ) (B := ℝ)
    (x := (((isKillingDistinct D.L ℤ).det * (isKillingDistinct D'.L ℤ).det * q ^ 2 : ℤ) • T) i j)).1 (by
      have := sum_mem (t := Finset.univ) fun l _ => ((((((castInProof_12 (isKillingDistinct D.L ℤ).adjugate).mul (intCastMemDet (a l))).mul (castInProof_12 P)).mul (castInProof_12 Z)).mul
        (castInProof_12 (isKillingDistinct D'.L ℤ).adjugate)).mul (castInProof_12 Pᵀ)).mul (intCastMemDet (a l)) i j
      rw [← Matrix.sum_apply, transpose_map, ← k] at this
      convert (mem_integralClosure_iff ..).1 this using 1
      simp [matrixInProof_4, -zsmul_eq_mul]; simp))
  exact ⟨of B, Matrix.ext hB⟩
open AdelicGaloisAction.CastAddHomCompLeftTheory in
theorem mulIdentity_85 {γ : memPts D.n} (d : 3 ∣ M) (h : γ ∈ D.subMembership M) : ∀ ω ∈ TrdegOverCondition_2 D, ω * isAlgebraicIff γ = isAlgebraicIff γ * ω := fun ω w => by
  obtain ⟨a, b⟩ := ((canonicalHeights D M).1 γ).1 h
  obtain ⟨t, z, -, t0, ez, -⟩ := AdelicGaloisAction.existsElimInl_2 ω ω
  have mvPolynomialInProof_5 : ∀ A B : FlipCondition D.n ℤ, AdelicGaloisAction.isAlgebraicIff (A * B) = AdelicGaloisAction.isAlgebraicIff A * AdelicGaloisAction.isAlgebraicIff B := fun A B => Matrix.map_mul (f := Int.castRingHom ℚ)
  have k : ∀ z, ElimZeroCondition (fun _ => γ.1) z (γ.1 * z * γ⁻¹.1) := fun z N _ => by rw [← map_mul, ← map_mul, mul_assoc _ _ γ.1, γ.inv_mul, mul_one]
  have := intermediateFieldAdjoinSimpleLeIffEq AdelicGaloisAction.f3Impl (matrixPosDef D.mem) (u' := fun _ => γ⁻¹.1) (fun _ _ _ _ => AdelicGaloisAction.expSym_3) (fun _ _ => γ.mul_inv ▸ AdelicGaloisAction.expSym_3) (AdelicGaloisAction.expSym_4 d b)
    {z | ∀ x, z * ad D.L ℤ x = ad D.L ℤ x * z} (fun z c => ⟨matrixIdentity_191 (cardIdentityIdentity_5 c) _, _, fun x => ?_, k z⟩) z (fun x =>
      Matrix.map_injective (f := (Int.cast : ℤ → ℚ)) Int.cast_injective ((mvPolynomialInProof_5 ..).trans (Eq.trans ?_ (mvPolynomialInProof_5 ..).symm))) _ (k z)
  · refine (AdelicGaloisAction.overEqLift t0).1 ?_
    rw [← smul_mul_assoc, ← mul_smul_comm, ← ez]
    refine (mvPolynomialInProof_5 z γ.1).symm.trans (Eq.trans (congrArg _ ?_) (mvPolynomialInProof_5 γ.1 z))
    conv_lhs => rw [← this, mul_assoc, γ.inv_mul, mul_one]
  · rw [mul_assoc, L.MvPolynomialIsHomogeneousCondition.fderivIdentity a.1 γ.mul_inv x, ← mul_assoc, mul_assoc _ z, c, ← mul_assoc, a.1, mulVec_mulVec, γ.mul_inv, one_mulVec,
      mul_assoc _ _ z, mul_assoc]
  · rw [ez, show AdelicGaloisAction.isAlgebraicIff (ad D.L ℤ x) = _ from AdelicGaloisAction.mapMatrixIdentity_8 D.L (Int.castRingHom ℚ) x, smul_mul_assoc, mul_smul_comm, w]

theorem existsInjectiveIdealSpan : DetSubMembershipCondition := fun n => ⟨5, fun D D' p N _ s s' b k' => by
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
    exact Set.image_mono (mv γ⁻¹ _ (hz.fderivIdentity i) f2 (inv_mem h)))⟩, g1⟩, g2⟩⟩

end PureShimura.FixedLocusForms.SignMulSelfEqNatAbsSubsetConnectedTheory
