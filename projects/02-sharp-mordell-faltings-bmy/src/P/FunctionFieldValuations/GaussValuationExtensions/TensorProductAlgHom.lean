import P.FunctionFieldValuations.GaussValuationExtensions.IsHomogeneousEvalCondition

noncomputable section
namespace Arithmetic.FunctionFieldValuations.AevalAevalYSubringTheory
open TensorProduct

variable {K L : Type} [Field K] [Field L] [Algebra K L]

section
variable (R R' : Subring K) [Algebra R R'] (hR : ∀ a : R, (algebraMap R R' a : K) = a)
include hR

omit hR in
theorem genEqX {s t : Set L} (hst : gen R s ≤ gen R t) (x : gen R s) : (genInProof_3 hst x : L) = x := by
  show ((Subring.inclusion hst x : gen R t) : L) = x
  simp

theorem mapMatrixIdentity_16 {s t : Set L} (hst : gen R s ≤ gen R t) (x : R' ⊗[R] gen R s) :
    evalGtIdentity R R' hR t (Algebra.TensorProduct.map (AlgHom.id R R') (genInProof_3 (R := R) hst) x) = evalGtIdentity R R' hR s x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul a y =>
    rw [Algebra.TensorProduct.map_tmul, algebraMapIdentity_44, algebraMapIdentity_44, AlgHom.id_apply, genEqX]
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]

theorem tensorProductAlgHom {s t : Set L} (hst : gen R s ≤ gen R t) (h : IsHomogeneousEvalCondition_4 R R' hR s) {g : L} (hg : g ∈ gen R s)
    (hg0 : g ≠ 0) (hinv : g⁻¹ ∈ gen R t) (hl : ∀ y ∈ gen R t, ∃ n : ℕ, g ^ n * y ∈ gen R s) :
    IsHomogeneousEvalCondition_4 R R' hR t := by
  let ι := Algebra.TensorProduct.map (AlgHom.id R R') (genInProof_3 (R := R) hst)
  have hι : ∀ x, evalGtIdentity R R' hR t (ι x) = evalGtIdentity R R' hR s x := mapMatrixIdentity_16 R R' hR hst
  let G : gen R s := ⟨g, hg⟩
  let u := Algebra.TensorProduct.includeRight (R := R) (A := R') (genInProof_3 (R := R) hst G)
  have hu : ι (Algebra.TensorProduct.includeRight G) = u := by
    simp only [ι, u, Algebra.TensorProduct.includeRight_apply, Algebra.TensorProduct.map_tmul, map_one]
  have key : ∀ x, ∃ (n : ℕ) (y : R' ⊗[R] gen R s), u ^ n * x = ι y := by
    intro x
    induction x using TensorProduct.induction_on with
    | zero => exact ⟨0, 0, by simp⟩
    | tmul a y =>
      obtain ⟨n, hn⟩ := hl y y.2
      refine ⟨n, a ⊗ₜ ⟨_, hn⟩, ?_⟩
      simp only [u, ι, Algebra.TensorProduct.includeRight_apply, Algebra.TensorProduct.tmul_pow, one_pow,
        Algebra.TensorProduct.tmul_mul_tmul, one_mul, Algebra.TensorProduct.map_tmul, AlgHom.id_apply]
      congr 1
    | add x y hx hy =>
      obtain ⟨n₁, y₁, e₁⟩ := hx; obtain ⟨n₂, y₂, e₂⟩ := hy
      refine ⟨n₁ + n₂, (Algebra.TensorProduct.includeRight G) ^ n₂ * y₁ +
        (Algebra.TensorProduct.includeRight G) ^ n₁ * y₂, ?_⟩
      rw [map_add, map_mul, map_mul, map_pow, map_pow, hu, ← e₁, ← e₂, pow_add, mul_add]
      congr 1 <;> ac_rfl
  refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
  obtain ⟨n, y, e⟩ := key x
  have hy : y = 0 := by
    refine (injective_iff_map_eq_zero _).1 h y ?_
    rw [← hι, ← e, map_mul, hx, mul_zero]
  rw [hy, map_zero] at e
  have mvPolynomialEqDet : IsUnit u := by
    refine IsUnit.of_mul_eq_one (Algebra.TensorProduct.includeRight (R := R) (A := R') ⟨g⁻¹, hinv⟩) ?_
    rw [← map_mul, ← map_one (Algebra.TensorProduct.includeRight (R := R) (A := R'))]
    congr 1
    exact Subtype.ext (by simp only [Subring.coe_mul, genEqX, Subring.coe_one]; exact mul_inv_cancel₀ hg0)
  exact (mvPolynomialEqDet.pow n).mul_right_eq_zero.1 e

end
end Arithmetic.FunctionFieldValuations.AevalAevalYSubringTheory
