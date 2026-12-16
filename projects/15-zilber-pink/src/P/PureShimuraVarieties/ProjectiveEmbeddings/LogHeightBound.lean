import P.PureShimuraVarieties.ProjectiveEmbeddings.ReplicateColNormSumLeOfForallLeOfNonneg

set_option autoImplicit false
noncomputable section
namespace PureShimura.AdicGaloisImages
open Matrix PureShimura.L PureShimura.AdelicGaloisAction

theorem logHeightBound : GeneralPositionBoundedDegree := fun ap cl S grImpl la D ℓ _ y m s c => by
  classical
  obtain ⟨g1, g2, -⟩ := grImpl D ℓ y m
  obtain ⟨s', f⟩ := g2 _ (mvPolynomialPolynomial (ℓ := ℓ) c)
  obtain ⟨𝒟, d1, d2⟩ := cl D.n (isKillingDistinct D.L ℤ).det
  choose! N n0 n1 using la D y m (s ∪ s')
  obtain ⟨B, hB⟩ := (d1.image fun p => ‖((N p.1 p.2 : ℚ_[ℓ]))⁻¹‖).bddAbove
  refine ⟨B, fun g a t x w => ?_⟩
  obtain ⟨L', J, j, e, A, A', α, i, k, a1, a2, a3, a4Impl⟩ := ap ℓ D g a
  obtain ⟨q, q1Impl, j', κ, i'⟩ := d2 L' J j k
  have u := (isUnit_iff_isUnit_det _).1 a.1
  have valuationEqOne_8 := isUnitIdentity i.1
  obtain ⟨b, r⟩ := n1 _ _ j' (ℓ ^ e) (κ.1 * A) (A' * κ⁻¹.1) (algebraMapIffMul κ * α) (mvPolynomialPolynomial e) ⟨(rank_mul_eq_left_of_isUnit_det _ _ valuationEqOne_8).trans i'.1, rfl,
    fun z => by rw [mul_assoc, i.2.2.1, ← mul_assoc, i'.2.2.1, mulVec_mulVec, mul_assoc], fun z o => (congrArg (· ∈ _)
      ((mulVec_mulVec _ _ _).trans (congrArg (· *ᵥ z) (mulIdentity_4 _ _).symm))).mp (i'.2.2.2 _ (i.2.2.2 z o))⟩
    ((mulIdentity_7 _ _).trans ((congrArg _ a1).trans (by rw [mul_smul_comm, Nat.cast_pow]; rfl)))
    ((mulIdentity_7 _ _).trans ((congrArg (· * _) a2).trans (by
      rw [smul_mul_assoc, Nat.cast_pow, Matrix.mul_inv_rev, inv_eq_right_inv (A := algebraMapIffMul κ) (idealIdentityIdentity κ).1]))) (fun σ o => by
    obtain ⟨v, v1, v2⟩ := f σ fun z w => o z (Finset.mem_union_right _ w)
    obtain ⟨h, h1, -⟩ := (g1 σ v v1).1
    refine ⟨v, v1, ?_⟩
    rw [← pow_mul, mul_assoc κ.1, mul_assoc κ.1, ← mul_assoc _ A', ← mul_zero κ.1, ← zero_mul κ⁻¹.1]
    refine expSym_5 expSym_3 (expSym_5 (subringMonomialMembership.2 ?_) expSym_3)
    have := ((((a3.smul e).mul (t h ⟨σ, v, fun z w => o z (Finset.mem_union_left _ w), v1, h1⟩ (subfieldTendstoSubAddSubCancel h1 v2))).mul (a4Impl.smul e)).mono
      (b := (e * 2 : ℕ)) (by omega)).add ((((padicNormIntLeOne A).mul (subfieldTendsto h1 (e * 2))).mul (padicNormIntLeOne A')).mono (by omega)).existsCharZeroIsAlgClosed
    refine (congrArg (Dv ℓ _) ?_).mp this
    rw [← smul_mul_assoc, ← mul_smul_comm]
    simp only [mul_assoc, nonsing_inv_mul_cancel_left _ _ u, Matrix.map_mul, Matrix.map_zero _ (map_zero _)]
    rw [show (ℓ : ℚ_[ℓ]) ^ (e : ℤ) • α.map Rat.cast = isHomogeneousDvdCastRingHom ℓ A from (castHomIdentity_6 a1).symm,
      show (ℓ : ℚ_[ℓ]) ^ (e : ℤ) • α⁻¹.map Rat.cast = isHomogeneousDvdCastRingHom ℓ A' from (castHomIdentity_6 a2).symm]
    noncomm_ring) x w
  have inlInr_2 : (N q.1 q.2 : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (n0 _ _ j').ne'
  have z : zeroLocusGt x = (N q.1 q.2 : ℚ)⁻¹ • α⁻¹ *ᵥ zeroLocusGt (κ⁻¹.1 *ᵥ b) := by
    rw [castInProof, ← r, mulVec_smul, mulVec_smul, inv_smul_smul₀ inlInr_2, mulVec_mulVec, mulVec_mulVec, mul_assoc, ← mul_assoc (isAlgebraicIff _),
      show isAlgebraicIff κ⁻¹.1 * algebraMapIffMul κ = 1 from (idealIdentityIdentity κ).2, one_mul, nonsing_inv_mul _ valuationEqOne_8, one_mulVec]
  rw [show (fun i => (x i : ℚ_[ℓ])) = (N q.1 q.2 : ℚ_[ℓ])⁻¹ • α⁻¹.map Rat.cast *ᵥ fun i => (((κ⁻¹.1 *ᵥ b) i : ℤ) : ℚ_[ℓ]) from
    funext fun i => by
      generalize κ⁻¹.1 *ᵥ b = b' at z
      simpa [zeroLocusGt, mulVec, dotProduct] using congrArg (Rat.cast : ℚ → ℚ_[ℓ]) (congrFun z i), mulVec_smul, mulVec_mulVec, norm_smul]
  exact (mul_le_of_le_one_right (norm_nonneg _) ((a4Impl.inlIdentity _).trans (by
    simpa using (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => Padic.norm_int_le_one _))).trans (hB ⟨q, q1Impl, rfl⟩)

end PureShimura.AdicGaloisImages
