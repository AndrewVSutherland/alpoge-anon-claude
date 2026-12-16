import Mathlib
import P.SiegelModularVarieties.UniformizingMaps.Matrix
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace OptimalSubvarieties.UniformizingMaps
open Matrix Complex Filter Topology Metric SiegelModularVarieties SiegelModularVarieties.SequenceOfBlowupsCondition
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

section
variable {k m n : Type} [Fintype m] (l : ℝ →ₗ[ℚ] ℚ)
theorem mulIdentity_632 (q : ℚ) (x : ℝ) : l (q * x) = q * l x := by rw [← Rat.smul_def, map_smul, smul_eq_mul]
theorem matrixEqMul_96 (A : Matrix k m ℚ) (y : Matrix m n ℝ) : (matrixInProof_4 A * y).map l = A * y.map l := by
  ext i j
  simp only [map_apply, Matrix.mul_apply, map_sum, matrixInProof_4, mulIdentity_632]
theorem matrixEqMul_68 (y : Matrix k m ℝ) (A : Matrix m n ℚ) : (y * matrixInProof_4 A).map l = y.map l * A := by
  ext i j
  simp only [map_apply, Matrix.mul_apply, map_sum, matrixInProof_4, mul_comm (y _ _), mulIdentity_632, mul_comm (l _)]
theorem mulIdentity_4 (A : Matrix k m ℚ) (B : Matrix m n ℚ) : matrixInProof_4 (A * B) = matrixInProof_4 A * matrixInProof_4 B :=
  Matrix.map_mul (f := Rat.castHom ℝ)
theorem matrixIdentity_603 [Fintype n] (μ : Matrix m n ℝ) (A : Matrix m n ℚ) :
    ((matrixInProof_4 (μ.map l))ᵀ * matrixInProof_4 A).trace = l (μᵀ * matrixInProof_4 A).trace := by
  have h1 : ∀ Z : Matrix n n ℚ, (matrixInProof_4 Z).trace = (Z.trace : ℚ) := fun Z => by simp [trace, matrixInProof_4]
  have h2 : ∀ Z : Matrix n n ℝ, l Z.trace = (Z.map l).trace := fun Z => by simp [trace]
  rw [h2, matrixEqMul_68, ← h1, mulIdentity_4]
  rfl
theorem matrixIdentity_1088 [Fintype n] (ν : Matrix m n ℚ →ₗ[ℚ] ℚ) : ∃ ν' : Matrix m n ℝ →ₗ[ℝ] ℝ, ∀ x, ν' (matrixInProof_4 x) = ν x := by
  classical
  refine ⟨∑ i, ∑ j, (ν (single i j 1) : ℝ) • entryLinearMap ℝ ℝ i j, fun x => ?_⟩
  conv_rhs => rw [matrix_eq_sum_single x]
  simp only [map_sum, LinearMap.sum_apply, LinearMap.smul_apply, Rat.cast_sum, smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [show single i j (x i j) = x i j • single i j (1 : ℚ) by rw [smul_single, smul_eq_mul, mul_one], map_smul,
    smul_eq_mul, Rat.cast_mul, mul_comm]
  rfl
end
theorem matrixIdentity_1339 (l : ℝ →ₗ[ℚ] ℚ) (b : subringInProof_9 g r ℚ) (y : subringInProof_9 g r ℝ) : (bkImpl (matrixInProof_4 b) y).map l = bkImpl b (y.map l) := by
  have hJImpl : Matrix.J (Fin g) ℝ = matrixInProof_4 (Matrix.J (Fin g) ℚ) := by
    ext (i | i) (j | j) <;> simp [matrixInProof_4, Matrix.J, one_apply, apply_ite (Rat.cast : ℚ → ℝ)]
  rw [bkImpl, Matrix.map_sub _ (map_sub l), hJImpl, matrixEqMul_68, matrixEqMul_68, show (matrixInProof_4 b)ᵀ = matrixInProof_4 bᵀ from rfl, ← mulIdentity_4, matrixEqMul_96]
  rfl
theorem isSymmInProof_2 {R : Type} [Field R] (x y : subringInProof_9 g r R) : (bkImpl x y)ᵀ = bkImpl x y := by
  simp only [bkImpl, transpose_sub, transpose_mul, transpose_transpose, J_transpose, Matrix.neg_mul, Matrix.mul_neg,
    Matrix.mul_assoc]
  abel

theorem meanSpanBound : SubringSubalgebraCondition_10 := by
  intro mean spanBound_4 aevalIff_2 grpOver_6 differentiableAtGtTop G g r d e _ _ h S Γ hc hconn X B y W 𝔫 hn
  obtain ⟨p0, hp0⟩ := hconn.nonempty
  have hb := fun γ => matrixMemSubmoduleMatrix (W.mem γ)
  let N : Submodule ℝ (subalgebraInProof_3 r ℝ) := Submodule.span ℝ {A | (∃ x ∈ submoduleMatrix_6 ℝ B, ∃ x' ∈ submoduleMatrix_6 ℝ B, A = bkImpl x x') ∨
    ∃ p ∈ S, ∃ q ∈ S, A = X.s₂ p.2.1 - X.s₂ q.2.1 ∨
      A = X.s₁ p.2.1 - X.s₁ q.2.1 + (2 : ℝ)⁻¹ • bkImpl (X.v p.2.1 - X.v q.2.1) y}
  have n1 : ∀ x ∈ submoduleMatrix_6 ℝ B, ∀ x' ∈ submoduleMatrix_6 ℝ B, bkImpl x x' ∈ N := fun x hx x' hx' =>
    Submodule.subset_span (.inl ⟨x, hx, x', hx', rfl⟩)
  have n2Impl : ∀ p ∈ S, ∀ q ∈ S, X.s₂ p.2.1 - X.s₂ q.2.1 ∈ N ∧
      X.s₁ p.2.1 - X.s₁ q.2.1 + (2 : ℝ)⁻¹ • bkImpl (X.v p.2.1 - X.v q.2.1) y ∈ N := fun p hp q hq =>
    ⟨Submodule.subset_span (.inr ⟨p, hp, q, hq, .inl rfl⟩), Submodule.subset_span (.inr ⟨p, hp, q, hq, .inr rfl⟩)⟩
  have hRan : ∀ A ∈ N, Aᵀ = A := fun A hA => by
    refine Submodule.span_le (p := LinearMap.eqLocus (transposeLinearEquiv _ _ ℝ ℝ).toLinearMap LinearMap.id)
      |>.2 ?_ hA
    rintro A (⟨x, -, x', -, rfl⟩ | ⟨p, hp, q, hq, rfl | rfl⟩)
    · exact isSymmInProof_2 x x'
    · exact (X.ran p hp).2.2.2.2.sub (X.ran q hq).2.2.2.2
    · exact ((X.ran p hp).2.2.2.1.sub (X.ran q hq).2.2.2.1).add (IsSymm.smul (isSymmInProof_2 _ _) _)
  have toNNRealSubmodule : ∀ γ, matrixInProof_4 (X.c γ) + bkImpl (matrixInProof_4 (X.b γ)) y ∈ N := fun γ => by
    obtain ⟨h1, -, h2⟩ := X.law γ p0 hp0
    have h3 : X.s₁ (submoduleInProof_13 γ.1 p0.2.1) - _ + (2 : ℝ)⁻¹ • bkImpl (X.v (submoduleInProof_13 γ.1 p0.2.1) - _) y ∈ N :=
      (n2Impl _ (hc.intermediateFieldAlgebraicNumbers γ.1 γ.2 p0 hp0) p0 hp0).2
    have h4 := castMatrixMemSubmoduleMatrix W.adjoinLeSubmodule γ _ (W.pt p0 hp0).1
    have h5 : bkImpl (castMatrix ℝ (X.π γ) * X.v p0.2.1) y = bkImpl (X.v p0.2.1) y := by
      conv_lhs => rw [← W.inv γ, invEqLeftInvMapMulEq]
    rw [Matrix.mul_sub, W.inv] at h4
    refine Set.mem_of_eq_of_mem ?_ (N.sub_mem h3 (N.smul_mem (2 : ℝ)⁻¹ (n1 _ (hb γ) _ h4)))
    rw [h1, h2]
    simp only [reindexIdentity, map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply] at h5 ⊢
    rw [h5]
    module
  have key : ∀ (l : subalgebraInProof_3 r ℝ →ₗ[ℝ] ℝ) (μ : subringInProof_9 g r ℚ →ₗ[ℚ] ℚ), (∀ x ∈ B, ∀ x' ∈ B, l (matrixInProof_4 (bkImpl x x')) = 0) →
      (∀ γ, l (matrixInProof_4 (X.c γ)) = μ (X.b γ)) → ∀ A ∈ N, l A = 0 := fun l μ h1 h2 A hA => by
    obtain ⟨μ', hμ⟩ := matrixIdentity_1088 μ
    have h3 : ∀ x ∈ submoduleMatrix_6 ℝ B, ∀ x' ∈ submoduleMatrix_6 ℝ B, l (bkImpl x x') = 0 := fun x hx =>
      nMembership ⊥ (l ∘ₗ subringSubalgebra ℝ x) fun x' hx' => nMembership ⊥ (l ∘ₗ (subringSubalgebra ℝ).flip (matrixInProof_4 x'))
        (fun z hz => (congrArg l (matrixIdentity_221 z x')).symm.trans (h1 z hz x' hx')) x hx
    obtain ⟨-, h4⟩ := differentiableAtGtTop G g r d e h S Γ hc hconn X B y W l (μ' + l ∘ₗ (subringSubalgebra ℝ).flip y) h3 fun γ => by
      rw [map_add, h2, ← hμ]
      rfl
    refine Submodule.span_le (p := LinearMap.ker l) |>.2 ?_ hA
    rintro A (⟨x, hx, x', hx', rfl⟩ | ⟨p, hp, q, hq, rfl | rfl⟩)
    exacts [h3 x hx x' hx', (h4 p hp q hq).1, (h4 p hp q hq).2]
  obtain ⟨L, hL⟩ := (aevalIff_2 _ _).2 N fun μ hμ l => key (traceLinearMap _ ℝ ℝ ∘ₗ mulLeftLinearMap _ ℝ (matrixInProof_4 (μ.map l))ᵀ)
    (-(l ∘ₗ (traceLinearMap _ ℝ ℝ ∘ₗ mulLeftLinearMap _ ℝ μᵀ ∘ₗ (subringSubalgebra ℝ).flip y).restrictScalars ℚ ∘ₗ matrixInProof_275 _ _))
    (fun x hx x' hx' => (matrixIdentity_603 l μ _).trans (by
      rw [matrixIdentity_221, hμ _ (n1 _ (matrixMemSubmoduleMatrix hx) _ (matrixMemSubmoduleMatrix hx')), map_zero, Rat.cast_zero]))
    fun γ => (matrixIdentity_603 l μ _).trans (congrArg _ (by
      have := hμ _ (toNNRealSubmodule γ)
      rw [Matrix.mul_add, trace_add] at this
      rw [eq_neg_of_add_eq_zero_left this, map_neg]
      rfl))
  obtain ⟨analyticAtInProof, hAlgebraMapNeZero⟩ : ∃ l : ℝ →ₗ[ℚ] ℚ, l 1 = 1 := Module.Projective.exists_dual_eq_one ℚ (one_ne_zero (α := ℝ))
  have hq0Impl : ∀ A : subalgebraInProof_3 r ℚ, (matrixInProof_4 A).map analyticAtInProof = A := fun A => by
    ext i j
    have := mulIdentity_632 analyticAtInProof (A i j) 1
    rwa [mul_one, hAlgebraMapNeZero, mul_one] at this
  have hmem : ∀ A ∈ N, A.map analyticAtInProof ∈ L := fun A hA => ((aevalIff_2 _ _).1 L A).1 (hL ▸ hA) analyticAtInProof
  have hspImpl : ∀ γ : submoduleAddSubmonoid g, matrixInProof_4 (castMatrix ℚ γ) = castMatrix ℝ γ := fun γ => by
    ext i j
    simp [matrixInProof_4, castMatrix]
  have hvImpl : ∀ γ, castMatrix ℚ (X.π γ) * y.map analyticAtInProof = y.map analyticAtInProof := fun γ => by rw [← matrixEqMul_96, hspImpl, W.inv]
  have powBoundInProof_3 : ∀ γ, X.c γ + bkImpl (X.b γ) (y.map analyticAtInProof) ∈ L := fun γ => by
    have := hmem _ (toNNRealSubmodule γ)
    rwa [Matrix.map_add _ (map_add analyticAtInProof), hq0Impl, matrixIdentity_1339] at this
  generalize y.map analyticAtInProof = v₁ at hvImpl powBoundInProof_3
  have addLePow : ∀ x ∈ submoduleMatrix_6 ℝ B, bkImpl x (y - matrixInProof_4 v₁) ∈ N := fun x hx => vMemL N _ fun l hl =>
    valueEqZero_781 W.subalgebraEvalGt (l ∘ₗ (subringSubalgebra ℝ).flip (y - matrixInProof_4 v₁)) 0 0 (fun γ => by
      have h1 := hl _ (N.sub_mem (toNNRealSubmodule γ) (hL ▸ matrixMemSubmoduleMatrix (powBoundInProof_3 γ)))
      rw [matrixIdentity_101, matrixIdentity_221, add_sub_add_left_eq_sub, reindexIdentity, reindexIdentity, ← map_sub] at h1
      exact h1.trans (sub_zero 0).symm) x hx
  obtain ⟨Y, t1, t2, t3Impl⟩ := grpOver_6 G g r d e h S Γ hc hconn X v₁
  have hMapRingHomIdentity_2 : Y.π = X.π := congrArg PderivGtCondition.π t1
  have epImpl : Y.pr = X.pr := congrArg PderivGtCondition.pr t1
  have evalIdentity : Y.b = X.b := funext fun γ => by rw [(t3Impl γ).1, hvImpl, add_sub_cancel_right]
  have polynomialEqMvPolynomial : ∀ γ, Y.c γ = X.c γ + bkImpl (X.b γ) v₁ := fun γ => by
    have h1 : bkImpl v₁ (X.b γ + v₁) = -bkImpl (X.b γ) v₁ := by
      rw [reindexIdentity, map_add, ← reindexIdentity, ← reindexIdentity, negSubSubringEq v₁ (X.b γ), show bkImpl v₁ v₁ = 0 from sub_self _, add_zero]
    rw [(t3Impl γ).2, hvImpl, h1]
    module
  have hRangeNotMem : ∀ p ∈ S, ∀ q ∈ S, X.v p.2.1 - X.v q.2.1 ∈ submoduleMatrix_6 ℝ B := fun p hp q hq => by
    have := (submoduleMatrix_6 ℝ B).sub_mem (W.pt p hp).1 (W.pt q hq).1
    rwa [sub_sub_sub_cancel_right] at this
  have hs2Impl := (spanBound_4 G d e h S Γ hc hconn g X.toPderivGtCondition).2 𝔫 hn
  refine ⟨v₁, Y, L, ⟨t1, t2, t3Impl⟩, ⟨by rw [hMapRingHomIdentity_2, epImpl]; exact hn, ⟨hn.sp, fun A hA => ?_, fun a ha x hx => ?_,
    fun x hx x' hx' => ?_⟩, ⟨Y.castGtDistinct, mean G d e h S Γ hc hconn g Y.toPderivGtCondition, hMapRingHomIdentity_2 ▸ W.adjoinLeSubmodule,
    fun γ => ⟨evalIdentity ▸ W.mem γ, polynomialEqMvPolynomial γ ▸ powBoundInProof_3 γ⟩, by rw [hMapRingHomIdentity_2, evalIdentity]; exact W.subalgebraEvalGt, fun l μ h1 h2 A hA => ?_⟩,
    fun p hp q hq => ?_, fun p hp => ⟨fun x hx => ⟨epImpl ▸ (W.pt p hp).2 _ (matrixMemSubmoduleMatrix hx), ?_⟩, fun a ha => ?_⟩⟩, hvImpl⟩
  · have := congrArg (fun Z => Z.map analyticAtInProof) (hRan _ (hL ▸ matrixMemSubmoduleMatrix hA))
    exact (hq0Impl Aᵀ).symm.trans (this.trans (hq0Impl A))
  · obtain ⟨s, t, rfl, -⟩ := hs2Impl a ha
    rw [Matrix.sum_mul]
    refine B.sum_mem fun γ _ => ?_
    rw [Matrix.smul_mul, Matrix.sub_mul, Matrix.one_mul]
    exact B.smul_mem _ (B.sub_mem (W.adjoinLeSubmodule γ x hx) hx)
  · have := hmem _ (n1 _ (matrixMemSubmoduleMatrix hx) _ (matrixMemSubmoduleMatrix hx'))
    rwa [← matrixIdentity_221, hq0Impl] at this
  · obtain ⟨l', hl'⟩ := matrixIdentity_1088 l
    have := key l' (-μ - l ∘ₗ (subringSubalgebra ℚ).flip v₁) (fun x hx x' hx' => by rw [hl', h1 x hx x' hx', Rat.cast_zero])
      (fun γ => by
        have h3 := h2 γ
        rw [polynomialEqMvPolynomial, evalIdentity, map_add] at h3
        rw [hl']
        refine congrArg _ (show _ = -μ _ - l (bkImpl _ _) by linarith)) _ (hL ▸ matrixMemSubmoduleMatrix hA)
    rwa [hl', Rat.cast_eq_zero] at this
  · rw [hL, (t2 _).1, (t2 _).1, (t2 _).2.1, (t2 _).2.1, (t2 _).2.2, (t2 _).2.2, sub_sub_sub_cancel_right]
    refine ⟨hRangeNotMem p hp q hq, Set.mem_of_eq_of_mem ?_ (N.sub_mem (n2Impl p hp q hq).2
      (N.smul_mem (2 : ℝ)⁻¹ (addLePow _ (hRangeNotMem p hp q hq)))), (n2Impl p hp q hq).1⟩
    rw [negSubSubringEq (matrixInProof_4 v₁), negSubSubringEq (matrixInProof_4 v₁)]
    simp only [reindexIdentity, map_sub, LinearMap.sub_apply]
    module
  · rw [hL, (t2 _).1, negSubSubringEq, ← sub_add_sub_cancel _ y, reindexIdentity, map_add]
    exact N.neg_mem (N.add_mem (n1 _ (matrixMemSubmoduleMatrix hx) _ (W.pt p hp).1) (addLePow _ (matrixMemSubmoduleMatrix hx)))
  · obtain ⟨s, t, rfl, -⟩ := hs2Impl a ha
    rw [(t2 _).1, show toR _ = matrixInProof_275 _ _ _ from rfl, map_sum, Matrix.sum_mul]
    refine Submodule.sum_mem _ fun γ _ => ?_
    have h1 := (submoduleMatrix_6 ℝ B).sub_mem (castMatrixMemSubmoduleMatrix W.adjoinLeSubmodule γ _ (W.pt p hp).1) (W.pt p hp).1
    rw [Matrix.mul_sub, W.inv, sub_sub_sub_cancel_right] at h1
    rw [show matrixInProof_275 _ _ _ = matrixInProof_4 _ from rfl, matrixIdentity_93, matrixIdentity_172, ← castMatrixEqOne_5 ℚ, hspImpl, hspImpl, castMatrixEqOne_5, Matrix.smul_mul,
      Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, ← matrixEqCastMatrix_2, hvImpl, sub_sub_sub_cancel_right]
    exact Submodule.smul_mem _ _ h1

end OptimalSubvarieties.UniformizingMaps
