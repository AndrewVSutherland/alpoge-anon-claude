import P.SpecialClosureComplexity.AdicRootDecompositions.Submonoid

set_option autoImplicit false
noncomputable section
namespace PureShimura.AdicIndexBounds.NormNatCastEqOneIffPadicTheory
open Matrix L
open SubgroupZModCondition (MvPolynomialIsHomogeneousCondition_2 isAlgebraicIff)
open W (aevalIff_2 IsStarProjectionCondition)
theorem set : SubalgebraLogCondition := fun D D₁ F ε q b _ Γ M n R X hn lv hR x2Impl mvPolynomialGt_2 gMemIdeal matrixZModIdentity_4 => by
  obtain ⟨s, q0, ⟨⟨d, d0, d1, d2⟩, b2Impl, b3Impl, b4Impl, pointSubmoduleLePow, phiInProof⟩, -, ce⟩ := b.toAffinePoint
  refine ⟨s, hn, lv, x2Impl, gMemIdeal, ?_, _, q, ⟨⟨d, d0, d1.trans q0, d2⟩, b2Impl, b3Impl, b4Impl, pointSubmoduleLePow, phiInProof⟩, mvPolynomialGt_2, fun α h => ?_⟩
  · obtain e | e := (b.algebraicIndependentEqZero R).card.eq_zero_or_pos
    · rw [e, Nat.cast_zero, Real.log_zero]; exact zero_le_two.trans x2Impl
    · exact (Real.log_le_log (Nat.cast_pos.2 e) (Nat.cast_le.2 Finset.card_image_le)).trans matrixZModIdentity_4
  obtain ⟨a, h', rfl⟩ := Finset.mem_image.1 h
  obtain ⟨a1, m, -, A, B, p, p'⟩ := hR a h'
  obtain ⟨u, v⟩ := iffSubmoduleMemIInf.1 (inv_mem a1).1
  have totalDegreeIffEval : ∀ i j, ((a⁻¹.1 * idealEqTop ℚ b.ι) i j).den ∣ M := fun i j => by
    have : (a⁻¹.1 * idealEqTop ℚ b.ι) i j = Rat.divInt ((B * b.ι) i j) M := by
      have := congrFun₂ ((Matrix.map_mul (f := Int.castRingHom ℚ)).trans ((congrArg (· * idealEqTop ℚ b.ι) p').trans (Matrix.smul_mul _ _ _))) i j
      rw [Rat.divInt_eq_div, eq_div_iff (by positivity), coe_units_inv, mul_comm]
      exact this.symm
    exact_mod_cast this ▸ Rat.den_dvd _ _
  refine ⟨⟨⟨M, m, le_rfl, totalDegreeIffEval⟩, (rank_mul_eq_right_of_isUnit_det _ _ ((isUnit_iff_isUnit_det _).1 a⁻¹.isUnit)).trans b2Impl, fun x => ?_,
    fun y c => aevalIffIdentity _ _ y ▸ aevalIffMembership_2 (inv_mem a1) (b4Impl y c), pointSubmoduleLePow, fun x _ => ?_⟩, totalDegreeIffEval, fun ω c => ?_, fun x => ?_⟩
  · rw [Matrix.mul_assoc, b3Impl, ← Matrix.mul_assoc, u, Matrix.mul_assoc, mulVec_mulVec]
  · rw [← one_mulVec x, ← a.inv_mul, ← mulVec_mulVec]
    refine Submodule.mem_comap (f := a⁻¹.1.mulVecLin).1 (Submodule.span_le.2 ?_ (phiInProof trivial))
    rintro _ ⟨ω, y, c, rfl⟩
    exact Submodule.subset_span ⟨ω, y, c, by
      rw [mulVecLin_apply, mulVec_mulVec _ _ ω, ← v ω c, ← mulVec_mulVec, mulVec_mulVec _ a⁻¹.1]⟩
  · obtain ⟨ω', c', e⟩ := ce ω c
    exact ⟨ω', c', by rw [Matrix.mul_assoc, e, ← Matrix.mul_assoc, ← v ω' c', Matrix.mul_assoc], e⟩
  · have z : ∀ {k k'} (A : Matrix (Fin k) (Fin k') ℤ) x, zeroLocusGt (A *ᵥ x) = idealEqTop ℚ A *ᵥ zeroLocusGt x := mapMatrixIdentity_10 (Int.castRingHom ℚ)
    have : (M : ℚ) • zeroLocusGt x = a⁻¹.1 *ᵥ zeroLocusGt ((∑ i, b.O i * b.ι * b.X i) *ᵥ A *ᵥ x) := by
      rw [b.one.1, one_mulVec, z, show idealEqTop ℚ A = _ from p, smul_mulVec, mulVec_smul, mulVec_mulVec, a.inv_mul, one_mulVec]
    rw [this, sum_mulVec, show ∀ f : Fin b.m → MatrixMvPolynomialCondition D₁.n ℤ, zeroLocusGt (∑ i, f i) = ∑ i, zeroLocusGt (f i) from
      fun f => funext fun j => by simp [zeroLocusGt], mulVec_sum]
    refine sum_mem fun i _ => Submodule.subset_span ⟨b.O i, b.X i *ᵥ A *ᵥ x, b.one.2 i, ?_⟩
    have c : idealEqTop ℚ (b.O i) ∈ cenImpl D₁.L ℚ := sumGt_5 (Int.castRingHom ℚ) fun x => mvPolynomialIdentity_4 fun u y => by
      rw [← mulVec_mulVec, ← mulVec_mulVec, (b.one.2 i x trivial).2 y trivial]
    rw [← mulVec_mulVec _ _ (b.X i), ← mulVec_mulVec _ (b.O i), z, z, mulVec_mulVec _ a⁻¹.1, ← v _ c, ← mulVec_mulVec _ _ a⁻¹.1,
      mulVec_mulVec _ a⁻¹.1]
    rfl
end PureShimura.AdicIndexBounds.NormNatCastEqOneIffPadicTheory
