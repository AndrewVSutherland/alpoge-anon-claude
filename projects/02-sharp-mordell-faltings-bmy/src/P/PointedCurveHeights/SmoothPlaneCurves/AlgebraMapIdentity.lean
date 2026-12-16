import P.PointedCurveHeights.SmoothPlaneCurves.PointedCech

noncomputable section

open MvPolynomial Matrix
open scoped LaurentSeries

namespace Arithmetic.MilnorWood.PlaneCurves.SingleZeroMulEqSmulAdjoinEqTheory

variable {R : Type} [CommRing R]

private lemma algebraMapIdentity_7 (r : R) (f : R⸨X⸩) : r • f = algebraMap R R⸨X⸩ r * f := by
  rw [show algebraMap R R⸨X⸩ r = HahnSeries.single 0 r by simp [HahnSeries.algebraMap_apply'],
    HahnSeries.single_zero_mul_eq_smul]

private def mvPolynomialInProof_60 (l : Fin 3 → R) : SubfieldWittVectorCondition R := ∑ i, C (l i) * MvPolynomial.X i

private lemma mvPolynomialIsHomogeneous_36 (l : Fin 3 → R) : (mvPolynomialInProof_60 l).IsHomogeneous 1 :=
  IsHomogeneous.sum _ _ _ fun i _ => isHomogeneous_C_mul_X (l i) i

private lemma mvPolynomialEqAeval_10 (X : Fin 3 → R⸨X⸩) (l : Fin 3 → R) :
    aeval X (mvPolynomialInProof_60 l) = ∑ i, l i • X i := by
  simp only [mvPolynomialInProof_60, map_sum, map_mul, aeval_C, aeval_X, algebraMapIdentity_7]

private def subalgebraInProof_52 (X : Fin 3 → R⸨X⸩) : Subalgebra R R⸨X⸩ where
  carrier := {y | RelIndexCondition X y}
  algebraMap_mem' r := fun l _ => ⟨0, C r, isHomogeneous_C _ _, by simp⟩
  add_mem' := by
    intro a b ha hb l hl
    obtain ⟨n₁, H₁, hH₁, e₁⟩ := ha l hl
    obtain ⟨n₂, H₂, hH₂, e₂⟩ := hb l hl
    refine ⟨n₁ + n₂, H₁ * mvPolynomialInProof_60 l ^ n₂ + H₂ * mvPolynomialInProof_60 l ^ n₁, ?_, ?_⟩
    · refine IsHomogeneous.add ?_ ?_
      · simpa using hH₁.mul ((mvPolynomialIsHomogeneous_36 l).pow n₂)
      · simpa [add_comm] using hH₂.mul ((mvPolynomialIsHomogeneous_36 l).pow n₁)
    · simp only [map_add, map_mul, map_pow, mvPolynomialEqAeval_10, ← e₁, ← e₂]
      ring
  mul_mem' := by
    intro a b ha hb l hl
    obtain ⟨n₁, H₁, hH₁, e₁⟩ := ha l hl
    obtain ⟨n₂, H₂, hH₂, e₂⟩ := hb l hl
    refine ⟨n₁ + n₂, H₁ * H₂, hH₁.mul hH₂, ?_⟩
    simp only [map_mul, ← e₁, ← e₂]
    ring

theorem iffSubalgebraAdjoinEq (X : Fin 3 → R⸨X⸩) (y : R⸨X⸩) : y ∈ funcGtCardIdentity X ↔ RelIndexCondition X y := by
  have : funcGtCardIdentity X = subalgebraInProof_52 X := Algebra.adjoin_eq (subalgebraInProof_52 X)
  rw [this]
  rfl

private lemma mapMulMapPowGt_2 {X : Fin 3 → R⸨X⸩} {z : R⸨X⸩} (ψ : R⸨X⸩ →ₐ[R] R⸨X⸩)
    (hc : ∀ l : Fin 3 → R, ∑ i, l i * (ψ (X i)).coeff 0 = 0 → ∑ i, l i * (X i).coeff 0 = 0)
    (hz : RelIndexCondition X z) : RelIndexCondition (fun i => ψ (X i)) (ψ z) := by
  intro l hl
  obtain ⟨n, H, hH, e⟩ := hz l (hc l hl)
  refine ⟨n, H, hH, ?_⟩
  have h1 := congrArg ψ e
  simp only [algebraMapIdentity_7, map_mul, map_pow, map_sum, AlgHom.commutes, comp_aeval_apply] at h1 ⊢
  exact h1

theorem subalgebraMemMapEq (X : Fin 3 → R⸨X⸩) (Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩)
    (h : ∀ i, (Φ (X i)).coeff 0 = (X i).coeff 0) :
    (funcGtCardIdentity X).map (Φ : R⸨X⸩ →ₐ[R] R⸨X⸩) = funcGtCardIdentity (Φ ∘ X) := by
  ext y
  rw [Subalgebra.mem_map, iffSubalgebraAdjoinEq]
  constructor
  · rintro ⟨z, hz, rfl⟩
    rw [iffSubalgebraAdjoinEq] at hz
    exact mapMulMapPowGt_2 (Φ : R⸨X⸩ →ₐ[R] R⸨X⸩) (fun l hl => by simpa [h] using hl) hz
  · intro hy
    refine ⟨Φ.symm y, ?_, by simp⟩
    rw [iffSubalgebraAdjoinEq]
    have := mapMulMapPowGt_2 (Φ.symm : R⸨X⸩ →ₐ[R] R⸨X⸩) (X := Φ ∘ X)
      (fun l hl => by simpa [h] using hl) hy
    simpa using this

private lemma aevalEqAlgebraMap_3 {n : ℕ} {H : SubfieldWittVectorCondition R} (hH : H.IsHomogeneous n)
    (X : Fin 3 → R⸨X⸩) (u : R⸨X⸩) : aeval (fun i => u * X i) H = u ^ n * aeval X H := by
  conv_lhs => rw [H.as_sum]
  conv_rhs => rw [H.as_sum]
  simp only [map_sum, Finset.mul_sum, aeval_monomial]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hdegImpl := hH (mem_support_iff.mp hd)
  simp only [Finsupp.prod, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  rw [← hdegImpl, Finsupp.weight_apply]
  simp only [Pi.one_apply, smul_eq_mul, mul_one, Finsupp.sum]
  ring

theorem mulIdentity_546 (X : Fin 3 → R⸨X⸩) (u : R⸨X⸩) (hu : IsUnit u)
    (h : ∀ i, (u * X i).coeff 0 = (X i).coeff 0) : funcGtCardIdentity (fun i => u * X i) = funcGtCardIdentity X := by
  ext y
  rw [iffSubalgebraAdjoinEq, iffSubalgebraAdjoinEq]
  have hs : ∀ l : Fin 3 → R, ∑ i, l i • (u * X i) = u * ∑ i, l i • X i := fun l => by
    simp only [algebraMapIdentity_7, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  constructor
  · intro hy l hl
    obtain ⟨n, H, hH, e⟩ := hy l (by simpa [h] using hl)
    refine ⟨n, H, hH, ?_⟩
    rw [hs, mul_pow, aevalEqAlgebraMap_3 hH, mul_left_comm] at e
    exact (hu.pow n).mul_left_cancel e
  · intro hy l hl
    obtain ⟨n, H, hH, e⟩ := hy l (by simpa [h] using hl)
    refine ⟨n, H, hH, ?_⟩
    rw [hs, mul_pow, aevalEqAlgebraMap_3 hH, mul_left_comm, e]

private lemma algebraMapEqCoeff (A : Matrix (Fin 3) (Fin 3) R) (X : Fin 3 → R⸨X⸩) (i : Fin 3) :
    ((A.map (algebraMap R R⸨X⸩) *ᵥ X) i).coeff 0 = ∑ j, A i j * (X j).coeff 0 := by
  simp only [mulVec, dotProduct, Matrix.map_apply, HahnSeries.coeff_sum, ← algebraMapIdentity_7, HahnSeries.coeff_smul,
    smul_eq_mul]

private lemma algebraMapInProof_38 {X : Fin 3 → R⸨X⸩} {y : R⸨X⸩} (A B : Matrix (Fin 3) (Fin 3) R)
    (hBA : B * A = 1) (hy : RelIndexCondition X y) : RelIndexCondition (A.map (algebraMap R R⸨X⸩) *ᵥ X) y := by
  intro l hl
  have hl' : ∑ j, (Aᵀ *ᵥ l) j * (X j).coeff 0 = 0 := by
    rw [← hl]
    simp only [algebraMapEqCoeff]
    simp only [mulVec, dotProduct, transpose_apply, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  obtain ⟨n, H, hH, e⟩ := hy _ hl'
  refine ⟨n, aeval (B.map C *ᵥ MvPolynomial.X) H, ?_, ?_⟩
  · have hg : ∀ i, ((B.map C *ᵥ MvPolynomial.X) i : SubfieldWittVectorCondition R).IsHomogeneous 1 := fun i => by
      simp only [mulVec, dotProduct, Matrix.map_apply]
      exact IsHomogeneous.sum _ _ _ fun j _ => isHomogeneous_C_mul_X (B i j) j
    have := hH.aeval _ hg
    rwa [one_mul] at this
  · have hlinImpl : ∑ i, l i • (A.map (algebraMap R R⸨X⸩) *ᵥ X) i = ∑ j, (Aᵀ *ᵥ l) j • X j := by
      simp only [mulVec, dotProduct, transpose_apply, Matrix.map_apply, algebraMapIdentity_7, map_sum,
        map_mul, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [hlinImpl, e, comp_aeval_apply]
    refine congrArg (fun g : Fin 3 → R⸨X⸩ => aeval g H) (funext fun i => ?_)
    have hAlgebraMapIdentity_245 : (B.map (algebraMap R R⸨X⸩) *ᵥ (A.map (algebraMap R R⸨X⸩) *ᵥ X)) = X := by
      rw [mulVec_mulVec, ← Matrix.map_mul, hBA, Matrix.map_one _ (map_zero _) (map_one _),
        one_mulVec]
    have hi : aeval (A.map (algebraMap R R⸨X⸩) *ᵥ X) ((B.map C *ᵥ MvPolynomial.X) i) =
        (B.map (algebraMap R R⸨X⸩) *ᵥ (A.map (algebraMap R R⸨X⸩) *ᵥ X)) i := by
      simp only [mulVec, dotProduct, map_sum, map_mul, Matrix.map_apply, aeval_C, aeval_X]
    rw [hi, hAlgebraMapIdentity_245]

theorem algebraMapIdentity_280 (X : Fin 3 → R⸨X⸩) (M : GL (Fin 3) R) :
    funcGtCardIdentity (M.1.map (algebraMap R R⸨X⸩) *ᵥ X) = funcGtCardIdentity X := by
  ext y
  rw [iffSubalgebraAdjoinEq, iffSubalgebraAdjoinEq]
  constructor
  · intro hy
    have h := algebraMapInProof_38 (M⁻¹).1 M.1 (by simp) hy
    rwa [mulVec_mulVec, ← Matrix.map_mul, show (M⁻¹).1 * M.1 = 1 by simp,
      Matrix.map_one _ (map_zero _) (map_one _), one_mulVec] at h
  · exact algebraMapInProof_38 M.1 (M⁻¹).1 (by simp)

end Arithmetic.MilnorWood.PlaneCurves.SingleZeroMulEqSmulAdjoinEqTheory
