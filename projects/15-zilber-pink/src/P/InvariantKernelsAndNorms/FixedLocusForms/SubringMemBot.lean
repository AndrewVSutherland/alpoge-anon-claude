import P.InvariantKernelsAndNorms.FixedLocusForms.AdjugateCast
import P.InvariantKernelsAndNorms.PolynomialGrowthBounds.CoeNoIndex
import P.InvariantKernelsAndNorms.FixedLocusForms.ForallImpSynthInstance
import P.InvariantKernelsAndNorms.TraceFormEmbeddings.MemDetGcongr
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [PureShimuraBounds.SizeBounds.Sc]
set_option autoImplicit false
noncomputable section
namespace PureShimura.FixedLocusForms.SignMulSelfEqNatAbsSubsetConnectedTheory
open Matrix PureShimura.L PureShimura.GaloisActionOnPoints.TraceZeroMulVecInjectiveTheory PureShimura.InvariantKernel PureShimura.InvariantKernel.A PureShimura.FixedLocusForms.Bc
open W (TrdegOverCondition_2 matrixInProof_6 aevalIff_2 IsStarProjectionCondition PrimeMatrixCondition DenMatrixCondition)
variable {D D' : Dt} {p : Matrix (Fin D.n) (Fin D'.n) ℚ} {N X M : ℕ} {e : FlipCondition D.n ℝ}
theorem subringMemBot : MatrixSubringCondition_29 := fun n => ⟨5, fun D D' p N _ s s' b k' => by
  obtain ⟨q, q0, q1Impl, hq⟩ := denIffCastRingHom.1 b.1
  choose P ePImpl using fun i j => Subring.mem_bot.1 (hq i j)
  have d0 : ∀ D : Dt, (isKillingDistinct D.L ℤ).det ≠ 0 := fun D z => detNeZero (R := ℚ) D.mem (((Int.castRingHom ℚ).map_det (isKillingDistinct D.L ℤ)).symm.trans (by rw [z, map_zero]))
  obtain ⟨d, mvPolynomialInProof_20⟩ : ∃ d, d = (isKillingDistinct D.L ℤ).det * (isKillingDistinct D'.L ℤ).det * q ^ 2 := ⟨_, rfl⟩
  try have hRelativeInequalityAtIdentity := PureShimuraBounds.SizeBounds.RelativeInequalityAt.eq mvPolynomialInProof_20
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
    obtain ⟨_, c⟩ := matrixEqPow_8 s' (s := AdelicGaloisAction.isAlgebraicIff (of Z)) fun ω w => (AdelicGaloisAction.overEqLift (Nat.pos_of_ne_zero M0)).1 (by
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
