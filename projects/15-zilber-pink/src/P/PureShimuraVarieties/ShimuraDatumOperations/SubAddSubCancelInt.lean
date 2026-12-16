import P.SpecialClosureComplexity.HilbertFunctionBounds.TopCondition
import P.PureShimuraVarieties.DerivativeEstimates.HasDerivAtHasDerivAtPi
import P.PureShimuraVarieties.ShimuraDatumOperations.MulIdentityAndCongrRight
import P.PureShimuraVarieties.ShimuraDatumOperations.Coord
import P.PureShimuraVarieties.GaloisActionOnPoints.EvalEqProdRootsGrw

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace PureShimura.SpecialClosureComplexity.PrimrecPredEncCondition
open Matrix Metric Polynomial PureShimura.L
open PureShimura.SubgroupZModCondition (isAlgebraicIff MvPolynomialIsHomogeneousCondition_2)
open PureShimura.InvariantKernel (matrixInProof_8)
variable {D : Dt} {V : CoeffConstantZeroCondition D.n} {y : MatrixMvPolynomialCondition D.n ℝ} {N N' : ℕ} {α α' : FlipCondition D.n ℚ}

theorem mulIdentity_7 {n : ℕ} (A B : FlipCondition n ℤ) : isAlgebraicIff (A * B) = isAlgebraicIff A * isAlgebraicIff B := Matrix.map_mul (f := Int.castRingHom ℚ)
theorem ofRealIdentity_7 (α β : FlipCondition D.n ℚ) : matrixInProof_8 (α * β) = matrixInProof_8 α * matrixInProof_8 β := Matrix.map_mul (f := Rat.castHom ℂ)
variable (D) in
structure IsAlgebraicCondition_2 (N : ℕ) (α : FlipCondition D.n ℚ) : Prop where
  hom : D.Hom D α
  det : α.det ≠ 0
  int : 0 < N ∧ ∃ A, isAlgebraicIff A = (N : ℚ) • α
theorem IsAlgebraicCondition_2.mul (h : IsAlgebraicCondition_2 D N α) (h' : IsAlgebraicCondition_2 D N' α') : IsAlgebraicCondition_2 D (N * N') (α * α') := by
  obtain ⟨a, A, e⟩ := h.int
  obtain ⟨a', A', e'⟩ := h'.int
  refine ⟨⟨MvPolynomialIsHomogeneousCondition.mul h.hom.1 h'.hom.1, fun y hy => ?_⟩, (det_mul _ _).trans_ne (mul_ne_zero h.det h'.det), mul_pos a a', A * A', ?_⟩
  · show matrixInProof_4 (α * α') *ᵥ y ∈ D.X
    rw [mulIdentity_4, ← mulVec_mulVec]
    exact h.hom.2 _ (h'.hom.2 y hy)
  · rw [mulIdentity_7, e, e', smul_mul_smul_comm, Nat.cast_mul]
theorem IsAlgebraicCondition_2.algebraMapIffMul {γ : memPts D.n} (h : ArithmeticActionCondition_2 D.L D.y₀ γ) : IsAlgebraicCondition_2 D 1 (algebraMapIffMul γ) :=
  ⟨⟨idealIdentityIdentity_3 h, fun y hy => (congrFun (TorCondition.matrixEqArithmeticAction γ) y).symm ▸ TorCondition.aevalMemO h hy⟩, (isUnit_det_of_right_inverse (idealIdentityIdentity (R := ℚ) γ).1).ne_zero,
    one_pos, γ.1, by rw [Nat.cast_one, one_smul]; rfl⟩
theorem IsAlgebraicCondition_2.totalDegreeIffEval (h : IsAlgebraicCondition_2 D N α) : MvPolynomialIsHomogeneousCondition_2 ((isKillingDistinct D.L ℤ).det.natAbs ^ 2 * N) α := by
  obtain ⟨a, A, e⟩ := h.int
  have mvPolynomialInProof : ((isKillingDistinct D.L ℤ).det : ℚ) ≠ 0 := (Int.cast_det _).trans_ne (detNeZero (R := ℚ) D.mem)
  have logDetEqMax : ∀ (k : ℤ) (M : FlipCondition D.n ℤ), isAlgebraicIff (k • M) = (k : ℚ) • isAlgebraicIff M := fun k M => Matrix.ext fun i j => Int.cast_mul _ _
  have u := mul_nonsing_inv α h.det.isUnit
  have k1Impl : αᵀ * isAlgebraicIff (isKillingDistinct D.L ℤ) = isAlgebraicIff (isKillingDistinct D.L ℤ) * α⁻¹ := by
    have : αᵀ * isAlgebraicIff (isKillingDistinct D.L ℤ) * α = isAlgebraicIff (isKillingDistinct D.L ℤ) := MvPolynomialIsHomogeneousCondition.isKillingDistinct h.hom.1 u
    rw [← mul_one (αᵀ * _), ← u, ← mul_assoc, this]
  have k2Impl : isAlgebraicIff (isKillingDistinct D.L ℤ).adjugate * isAlgebraicIff (isKillingDistinct D.L ℤ) = ((isKillingDistinct D.L ℤ).det : ℚ) • 1 := by
    rw [← mulIdentity_7, adjugate_mul, logDetEqMax]; exact congrArg _ (Matrix.map_one _ Int.cast_zero Int.cast_one)
  have k3 : isAlgebraicIff Aᵀ = (N : ℚ) • αᵀ := congrArg transpose e
  have c : (((isKillingDistinct D.L ℤ).det.natAbs ^ 2 * N : ℕ) : ℚ) = (isKillingDistinct D.L ℤ).det * ((isKillingDistinct D.L ℤ).det * N) := by
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_natAbs, Int.cast_abs, sq_abs, sq, mul_assoc]
  refine ⟨mul_pos (pow_pos (Int.natAbs_pos.2 (Int.cast_ne_zero.1 mvPolynomialInProof)) 2) a, h.det, (isKillingDistinct D.L ℤ).det • (isKillingDistinct D.L ℤ).det • A,
    (isKillingDistinct D.L ℤ).det • ((isKillingDistinct D.L ℤ).adjugate * (Aᵀ * isKillingDistinct D.L ℤ)), ?_, ?_⟩
  · rw [logDetEqMax, logDetEqMax, e, c, mul_smul, mul_smul]
  · rw [logDetEqMax, mulIdentity_7, mulIdentity_7, k3, smul_mul_assoc, k1Impl, mul_smul_comm, ← mul_assoc, k2Impl, smul_mul_assoc, one_mul, c, mul_smul, mul_smul,
      smul_comm (N : ℚ)]

theorem mvPolynomialIffMatrix (o : D.SubSubmoduleCondition V y) {a : MatrixMvPolynomialCondition D.n ℚ} (ha : a ∈ V) (h : α ∈ Algebra.adjoin ℚ {ad D.L ℚ a})
    (f : ∀ b, ad D.L ℚ a *ᵥ b = 0 → α *ᵥ b = b) {x : MatrixMvPolynomialCondition D.n ℝ} (hx : x - y ∈ submoduleInProof_2 V) : matrixInProof_4 α *ᵥ x - y ∈ submoduleInProof_2 V := by
  rcases eq_or_ne a 0 with rfl | a0
  · rw [show α = 1 from ext_iff_mulVec.2 fun b => (f b (by rw [valueEqZero, zero_mulVec])).trans (one_mulVec b).symm, matrixEqOne, one_mulVec]
    exact hx
  have st : ∀ v ∈ submoduleInProof_2 V, matrixInProof_4 (ad D.L ℚ a) *ᵥ v ∈ submoduleInProof_2 V := fun v hvImpl => by rw [← matrixIdentity_12]; exact lieSub_2 o.2.1 _ (submoduleMembership ha) v hvImpl
  have s0 : matrixInProof_4 (ad D.L ℚ a) *ᵥ x ∈ submoduleInProof_2 V := by
    rw [← sub_add_cancel x y, mulVec_add]
    refine add_mem (st _ hx) ?_
    rw [← matrixIdentity_12, mulVecDotProductEq]
    exact neg_mem (o.2.2 a ha)
  have k : ∃ c : ℚ, α *ᵥ a = c • a ∧ matrixInProof_4 α *ᵥ x - (c : ℝ) • x ∈ submoduleInProof_2 V ∧ ∀ v ∈ submoduleInProof_2 V, matrixInProof_4 α *ᵥ v ∈ submoduleInProof_2 V := by
    clear f
    induction h using Algebra.adjoin_induction with
    | mem β m =>
      obtain rfl := Set.mem_singleton_iff.1 m
      exact ⟨0, (valueEqZero_5 a).trans (zero_smul _ _).symm, by rwa [Rat.cast_zero, zero_smul, sub_zero], st⟩
    | algebraMap r =>
      have e : ∀ v : MatrixMvPolynomialCondition D.n ℝ, matrixInProof_4 (algebraMap ℚ (FlipCondition D.n ℚ) r) *ᵥ v = (r : ℝ) • v := fun v => by
        rw [algebraMap_eq_diagonal, matrixInProof_4, diagonal_map Rat.cast_zero]
        exact funext fun i => mulVec_diagonal _ _ _
      exact ⟨r, by rw [Algebra.algebraMap_eq_smul_one, smul_mulVec, one_mulVec], by rw [e, sub_self]; exact zero_mem _,
        fun v hvImpl => by rw [e]; exact Submodule.smul_mem _ _ hvImpl⟩
    | add β β' _ _ i i' =>
      obtain ⟨c, c1, c2, c3Impl⟩ := i
      obtain ⟨d, d1, d2, d3⟩ := i'
      have e : matrixInProof_4 (β + β') = matrixInProof_4 β + matrixInProof_4 β' := Matrix.ext fun _ _ => Rat.cast_add _ _
      refine ⟨c + d, by rw [add_mulVec, c1, d1, add_smul], ?_, fun v hvImpl => by rw [e, add_mulVec]; exact add_mem (c3Impl v hvImpl) (d3 v hvImpl)⟩
      rw [e, add_mulVec, Rat.cast_add, add_smul, add_sub_add_comm]
      exact add_mem c2 d2
    | mul β β' _ _ i i' =>
      obtain ⟨c, c1, c2, c3Impl⟩ := i
      obtain ⟨d, d1, d2, d3⟩ := i'
      refine ⟨d * c, by rw [← mulVec_mulVec, d1, mulVec_smul, c1, mul_smul], ?_,
        fun v hvImpl => by rw [mulIdentity_4, ← mulVec_mulVec]; exact c3Impl _ (d3 v hvImpl)⟩
      have := add_mem (c3Impl _ d2) (Submodule.smul_mem _ (d : ℝ) c2)
      rwa [mulVec_sub, mulVec_smul, smul_sub, sub_add_sub_cancel, mulVec_mulVec, ← mulIdentity_4, smul_smul, ← Rat.cast_mul] at this
  obtain ⟨c, c1, c2, -⟩ := k
  obtain rfl : 1 = c := smul_left_injective ℚ a0 ((one_smul _ _).trans ((f a (valueEqZero_5 a)).symm.trans c1))
  rw [Rat.cast_one, one_smul] at c2
  rw [← sub_add_sub_cancel _ x]
  exact add_mem c2 hx

end PureShimura.SpecialClosureComplexity.PrimrecPredEncCondition
