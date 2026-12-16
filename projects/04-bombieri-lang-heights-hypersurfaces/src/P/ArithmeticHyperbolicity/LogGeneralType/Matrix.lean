import P.ArithmeticHyperbolicity.PlurisubharmonicWeights.ConeConditionPtsConditionCondition

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex Matrix
open scoped ContDiff ComplexOrder

namespace Arithmetic.Hyperbolic.StepProofs.ConeConditionCondition.MatrixVecMulVecConjTransposeTheory

variable {N M k : ℕ}

def matrixInProof_437 (F : Fin k → Space N) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of (fun i a => F a i) * ((Matrix.of fun i a => F a i)ᴴ * Matrix.of (fun i a => F a i))⁻¹ *
    (Matrix.of fun i a => F a i)ᴴ

private def detNeZero_2 (F : Fin k → Space N) : Matrix (Fin N) (Fin k) ℂ := Matrix.of fun i a => F a i

private lemma matrixEqMul_97 (F : Fin k → Space N) :
    matrixInProof_437 F = detNeZero_2 F * ((detNeZero_2 F)ᴴ * detNeZero_2 F)⁻¹ * (detNeZero_2 F)ᴴ := rfl

private lemma sumIdentity_655 (F : Fin k → Space N) (c : Fin k → ℂ) : detNeZero_2 F *ᵥ c = ∑ a, c a • F a := by
  ext i
  simp [detNeZero_2, mulVec, dotProduct, Finset.sum_apply, mul_comm]

private lemma submoduleMembership_141 (F : Fin k → Space N) (c : Fin k → ℂ) :
    detNeZero_2 F *ᵥ c ∈ Submodule.span ℂ (Set.range F) := by
  rw [sumIdentity_655]
  exact Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)

private lemma detNeZero_33 {F : Fin k → Space N} (hF : LinearIndependent ℂ F) :
    ((detNeZero_2 F)ᴴ * detNeZero_2 F).det ≠ 0 := by
  intro h
  obtain ⟨v, hvImpl, hv0Impl⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h
  have h1 : star (detNeZero_2 F *ᵥ v) ⬝ᵥ (detNeZero_2 F *ᵥ v) = 0 := by
    rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, hv0Impl, dotProduct_zero]
  have h2 : detNeZero_2 F *ᵥ v = 0 := dotProduct_star_self_eq_zero.mp h1
  rw [sumIdentity_655] at h2
  exact hvImpl (funext (Fintype.linearIndependent_iff.mp hF v h2))

theorem matrixMemSubmodule_4 (F : Fin k → Space N) (V : Space N) :
    matrixInProof_437 F *ᵥ V ∈ Submodule.span ℂ (Set.range F) := by
  rw [matrixEqMul_97, ← mulVec_mulVec, ← mulVec_mulVec]
  exact submoduleMembership_141 _ _

theorem matrixEqW_2 {F : Fin k → Space N} (hF : LinearIndependent ℂ F) {W : Space N}
    (hW : W ∈ Submodule.span ℂ (Set.range F)) : matrixInProof_437 F *ᵥ W = W := by
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hW
  rw [← sumIdentity_655, mulVec_mulVec, matrixEqMul_97,
    show detNeZero_2 F * ((detNeZero_2 F)ᴴ * detNeZero_2 F)⁻¹ * (detNeZero_2 F)ᴴ * detNeZero_2 F =
      detNeZero_2 F * (((detNeZero_2 F)ᴴ * detNeZero_2 F)⁻¹ * ((detNeZero_2 F)ᴴ * detNeZero_2 F)) by simp only [Matrix.mul_assoc],
    nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (detNeZero_33 hF)), Matrix.mul_one]

private lemma matrixIdentity_1265 {F F' : Fin k → Space N} (hF' : LinearIndependent ℂ F')
    (h : ∀ a, F a ∈ Submodule.span ℂ (Set.range F')) : matrixInProof_437 F' * detNeZero_2 F = detNeZero_2 F := by
  ext i a
  have := congrFun (matrixEqW_2 hF' (h a)) i
  simpa [detNeZero_2, mul_apply, mulVec, dotProduct] using this

private lemma matrixIdentity_1167 (F : Fin k → Space N) : (matrixInProof_437 F)ᴴ = matrixInProof_437 F := by
  simp [matrixEqMul_97, conjTranspose_mul, conjTranspose_nonsing_inv, Matrix.mul_assoc]

private lemma matrixIdentity_972 {F F' : Fin k → Space N} (hF' : LinearIndependent ℂ F')
    (h : Submodule.span ℂ (Set.range F) ≤ Submodule.span ℂ (Set.range F')) :
    matrixInProof_437 F' * matrixInProof_437 F = matrixInProof_437 F := by
  rw [matrixEqMul_97 F, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    matrixIdentity_1265 hF' fun a => h (Submodule.subset_span ⟨a, rfl⟩)]

theorem matrixIdentity_505 {F F' : Fin k → Space N} (hF : LinearIndependent ℂ F) (hF' : LinearIndependent ℂ F')
    (h : Submodule.span ℂ (Set.range F) = Submodule.span ℂ (Set.range F')) : matrixInProof_437 F = matrixInProof_437 F' := by
  calc matrixInProof_437 F = (matrixInProof_437 F' * matrixInProof_437 F)ᴴ := by
        rw [matrixIdentity_972 hF' h.le, matrixIdentity_1167]
    _ = matrixInProof_437 F * matrixInProof_437 F' := by
        rw [conjTranspose_mul, matrixIdentity_1167, matrixIdentity_1167]
    _ = matrixInProof_437 F' := matrixIdentity_972 hF h.ge

theorem continuousAtGtMatrix {X : Type} [TopologicalSpace X] {F : X → Fin k → Space N} {x : X}
    (hc : ContinuousAt F x) (hF : LinearIndependent ℂ (F x)) : ContinuousAt (fun x => matrixInProof_437 (F x)) x := by
  have hcols : Continuous fun F : Fin k → Space N => detNeZero_2 F :=
    continuous_matrix fun i a => (continuous_apply i).comp (continuous_apply a)
  have hG : Continuous fun F : Fin k → Space N => (detNeZero_2 F)ᴴ * detNeZero_2 F :=
    hcols.matrix_conjTranspose.matrix_mul hcols
  have hinv : ContinuousAt (fun F : Fin k → Space N => ((detNeZero_2 F)ᴴ * detNeZero_2 F)⁻¹) (F x) := by
    refine (continuousAt_matrix_inv _ ?_).comp hG.continuousAt
    rw [Ring.inverse_eq_inv']
    exact continuousAt_inv₀ (detNeZero_33 hF)
  have hΦ : Continuous fun p : Matrix (Fin N) (Fin k) ℂ × Matrix (Fin k) (Fin k) ℂ => p.1 * p.2 * p.1ᴴ :=
    (continuous_fst.matrix_mul continuous_snd).matrix_mul continuous_fst.matrix_conjTranspose
  have pairInProof_27 : ContinuousAt (fun F : Fin k → Space N => (detNeZero_2 F, ((detNeZero_2 F)ᴴ * detNeZero_2 F)⁻¹)) (F x) :=
    hcols.continuousAt.prodMk hinv
  have hP : ContinuousAt (fun F : Fin k → Space N => matrixInProof_437 F) (F x) :=
    ContinuousAt.comp (g := fun p : Matrix (Fin N) (Fin k) ℂ × Matrix (Fin k) (Fin k) ℂ => p.1 * p.2 * p.1ᴴ)
      (f := fun F : Fin k → Space N => (detNeZero_2 F, ((detNeZero_2 F)ᴴ * detNeZero_2 F)⁻¹)) hΦ.continuousAt pairInProof_27
  exact ContinuousAt.comp (g := fun F : Fin k → Space N => matrixInProof_437 F) hP hc

def matrixInProof_504 (y : Space M) : Matrix (Fin M) (Fin M) ℂ :=
  ((detIdentity y : ℂ))⁻¹ • (1 : Matrix (Fin M) (Fin M) ℂ) - ((detIdentity y : ℂ) ^ 2)⁻¹ • vecMulVec y (star y)

private lemma starEqDetIdentity (w : Space M) : star w ⬝ᵥ w = (detIdentity w : ℂ) := by
  simp [dotProduct, detIdentity, Complex.conj_mul']

theorem starIdentity_19 (y w : Space M) : star w ⬝ᵥ matrixInProof_504 y *ᵥ w = (measurableEqCons y w : ℂ) := by
  have h1 : star w ⬝ᵥ y = star (star y ⬝ᵥ w) := star_dotProduct w y
  simp only [matrixInProof_504, sub_mulVec, smul_mulVec, one_mulVec, vecMulVec_mulVec, op_smul_eq_smul,
    dotProduct_sub, dotProduct_smul, smul_eq_mul, starEqDetIdentity, h1]
  rw [Complex.star_def, Complex.mul_conj', measurableEqCons]
  by_cases hy : detIdentity y = 0
  · simp [hy]
  · push_cast
    field_simp

theorem matrixPosSemidef (hG : DepLamAllDepData) {y : Space M} (hy : y ≠ 0) : (matrixInProof_504 y).PosSemidef := by
  refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x => ?_
  · simp [IsHermitian, matrixInProof_504, conjTranspose_sub, conjTranspose_smul]
  · rw [starIdentity_19]
    exact_mod_cast (((hG M 0).2 y hy).2 x).2.1

private lemma detIdentityNeZero {y : Space M} (hy : y ≠ 0) : detIdentity y ≠ 0 := by
  intro h
  apply hy
  funext i
  have := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => by positivity)).mp h i (Finset.mem_univ i)
  simpa using this

theorem continuousAtMatrix {y : Space M} (hy : y ≠ 0) : ContinuousAt matrixInProof_504 y := by
  have hc : Continuous fun y : Space M => (detIdentity y : ℂ) := by
    unfold detIdentity
    fun_prop
  have hNeInProof : (detIdentity y : ℂ) ≠ 0 := by exact_mod_cast detIdentityNeZero hy
  change ContinuousAt (fun y : Space M => ((detIdentity y : ℂ))⁻¹ • (1 : Matrix (Fin M) (Fin M) ℂ) -
    ((detIdentity y : ℂ) ^ 2)⁻¹ • vecMulVec y (star y)) y
  exact ((hc.continuousAt.inv₀ hNeInProof).smul continuousAt_const).sub
    (((hc.continuousAt.pow 2).inv₀ (pow_ne_zero 2 hNeInProof)).smul
      (continuous_id.matrix_vecMulVec continuous_star).continuousAt)

theorem aEqB_44 {A B : Matrix (Fin M) (Fin M) ℂ}
    (h : ∀ V, star V ⬝ᵥ A *ᵥ V = star V ⬝ᵥ B *ᵥ V) : A = B := by
  rw [← sub_eq_zero]
  set D := A - B
  have hq : ∀ V, star V ⬝ᵥ D *ᵥ V = 0 := fun V => by simp [D, sub_mulVec, dotProduct_sub, h V]
  have hb : ∀ u v : Space M, star u ⬝ᵥ D *ᵥ v = 0 := by
    intro u v
    have e1 := hq (u + v)
    have e2 := hq (u + I • v)
    simp only [star_add, star_smul, mulVec_add, mulVec_smul, add_dotProduct, dotProduct_add, smul_dotProduct,
      dotProduct_smul, hq u, hq v, smul_eq_mul, Complex.star_def, Complex.conj_I, mul_zero, add_zero,
      zero_add] at e1 e2
    linear_combination (e1 - I * e2) / 2 +
      (star u ⬝ᵥ D *ᵥ v - star v ⬝ᵥ D *ᵥ u) / 2 * Complex.I_sq
  ext i j
  have := hb (Pi.single i 1) (Pi.single j 1)
  simpa [mulVec_single, single_dotProduct] using this

theorem starIdentity_20 (A : Matrix (Fin M) (Fin N) ℂ) (Q : Matrix (Fin M) (Fin M) ℂ)
    (V : Space N) : star V ⬝ᵥ (Aᴴ * Q * A) *ᵥ V = star (A *ᵥ V) ⬝ᵥ Q *ᵥ (A *ᵥ V) := by
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, ← star_mulVec]

end Arithmetic.Hyperbolic.StepProofs.ConeConditionCondition.MatrixVecMulVecConjTransposeTheory
