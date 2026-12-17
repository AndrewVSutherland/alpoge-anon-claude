import P.IntegralShimuraModels.AutomorphicGradedModel.SMemEval

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace PureShimura.AdelicGaloisAction.ShimuraDatumOperations
open Matrix Module PureShimura.L PureShimura.Dt
variable {D : Dt}

theorem mulIdentity_7 {m n k : ℕ} (A : PrimrecConstCondition m n ℤ) (B : PrimrecConstCondition n k ℤ) : isAlgebraicIff (A * B) = isAlgebraicIff A * isAlgebraicIff B := Matrix.map_mul (f := Int.castRingHom ℚ)
theorem injectiveInProof_5 {m n : ℕ} {A B : PrimrecConstCondition m n ℤ} (h : isAlgebraicIff A = isAlgebraicIff B) : A = B := Matrix.map_injective Int.cast_injective h
theorem castRingHomEq_3 (x : MatrixMvPolynomialCondition D.n ℤ) : isAlgebraicIff (ad D.L ℤ x) = ad D.L ℚ (zeroLocusGt x) := mapMatrixIdentity_8 D.L (Int.castRingHom ℚ) x

theorem specIdentity_2 : SubsemiringDepMatrixCondition_4 := fun D D' β h => by
  have im : (matrixInProof_4 β).mulVec '' D.X = D'.X := (Set.image_subset_iff.2 h.2.2.2).antisymm (bijectiveSubsetMatrix h).2
  refine ⟨im, fun M p => ?_⟩
  obtain ⟨β', i, i'⟩ := subsemiringDepEqMul h.1 h.2.1
  obtain ⟨d, A, -, q, a, -⟩ := existsElimInl_2 β β
  obtain ⟨d', B, -, q', b, -⟩ := existsElimInl_2 β' β'
  have o : ∀ {n : ℕ} (c : ℕ) (Z : FlipCondition n ℤ), isAlgebraicIff (1 + (c : ℤ) • Z) = 1 + (c : ℚ) • isAlgebraicIff Z := fun c Z => by
    ext i j; simp [one_apply, -zsmul_eq_mul, -natCast_zsmul]
  have k : ∀ γ ∈ D.subMembership (M * (d * d')), ∃ G : FlipCondition D'.n ℤ, expSym M G 1 ∧ isAlgebraicIff G = β * algebraMapIffMul γ * β' := fun γ g => by
    choose Z z using (((canonicalHeights D _).1 γ).1 g).2
    refine ⟨1 + (M : ℤ) • (A * of Z * B), fun i j => by rw [add_sub_cancel_left]; exact Dvd.intro _ rfl, ?_⟩
    have : algebraMapIffMul γ = isAlgebraicIff (1 + ((M * (d * d') : ℕ) : ℤ) • of Z) := congrArg isAlgebraicIff (eq_add_of_sub_eq' (Matrix.ext z))
    rw [this, o, o, mulIdentity_7, mulIdentity_7, a, b]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, i, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Nat.cast_mul,
      mul_comm (d : ℚ)]
  refine ⟨_, Nat.mul_pos p (Nat.mul_pos q q'), Dvd.intro _ rfl, fun γ g => ?_⟩
  obtain ⟨G, c, f⟩ := k γ g
  obtain ⟨G', -, f'⟩ := k _ (inv_mem g)
  have s : isAlgebraicIff G * β = β * algebraMapIffMul γ := by rw [f, Matrix.mul_assoc, i', Matrix.mul_one]
  have gg : G * G' = 1 := injectiveInProof_5 (by
    rw [mulIdentity_7, f', ← Matrix.mul_assoc, ← Matrix.mul_assoc, s, Matrix.mul_assoc β, show algebraMapIffMul γ * algebraMapIffMul γ⁻¹ = 1 from (idealIdentityIdentity γ).1,
      Matrix.mul_one, i]
    exact (Matrix.map_one _ Int.cast_zero Int.cast_one).symm)
  have auImpl := (((canonicalHeights D _).1 γ).1 g).1
  refine ⟨⟨G, G', gg, mul_eq_one_comm.1 gg⟩, ((canonicalHeights D' M).1 _).2 ⟨⟨fun x => injectiveInProof_5 ?_, ?_⟩, c⟩, s⟩
  · rw [mulIdentity_7, mulIdentity_7, castRingHomEq_3, castRingHomEq_3, castInProof, f]
    exact mulLeAdd_4 (mulVecMulVecOneMulVec h.2.2.1 i i') (mulLeAdd_4 ((canonicalHeights D M).2 γ auImpl).2.2.1 h.2.2.1) _
  · refine (congrArg _ im.symm).trans (.trans ?_ ((congrArg _ auImpl.2).trans im))
    rw [Set.image_image, Set.image_image, ← TorCondition.matrixEqArithmeticAction, ← TorCondition.matrixEqArithmeticAction]
    refine Set.image_congr fun x _ => ?_
    rw [mulVec_mulVec, mulVec_mulVec, ← mulIdentity_4, ← mulIdentity_4, ← s]; rfl

end PureShimura.AdelicGaloisAction.ShimuraDatumOperations
