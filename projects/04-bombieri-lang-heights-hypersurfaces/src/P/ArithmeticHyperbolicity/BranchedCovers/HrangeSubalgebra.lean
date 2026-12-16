import P.ArithmeticHyperbolicity.BranchedCovers.Algebraic

namespace Arithmetic.MilnorWood.CoversAndRothBounds
open Hyperbolic

section
variable {k K : Type} [Field k] [Algebra k ℂ] [Field K] [Algebra k K] {R : Subalgebra k K}

private theorem arithmeticEq_23 (φ : MvPolynomialAevalCondition R) {a : K} (ha : a ∈ R) :
    φ.val a = (show R →ₐ[k] ℂ from φ) ⟨a, ha⟩ := by
  simp [MvPolynomialAevalCondition.val, ha]

private theorem mulIdentity_558 (φ : MvPolynomialAevalCondition R) {a b : K} (ha : a ∈ R) (hb : b ∈ R) :
    φ.val (a * b) = φ.val a * φ.val b := by
  rw [arithmeticEq_23 φ (R.mul_mem ha hb), arithmeticEq_23 φ ha, arithmeticEq_23 φ hb]
  exact map_mul (show R →ₐ[k] ℂ from φ) ⟨a, ha⟩ ⟨b, hb⟩

private theorem powIdentity_1070 (φ : MvPolynomialAevalCondition R) {a : K} (ha : a ∈ R) (e : ℕ) : φ.val (a ^ e) = φ.val a ^ e := by
  induction e with
  | zero =>
    rw [pow_zero, pow_zero, arithmeticEq_23 φ R.one_mem]
    exact map_one (show R →ₐ[k] ℂ from φ)
  | succ e ih => rw [pow_succ, mulIdentity_558 φ (R.pow_mem ha e) ha, ih, pow_succ]

private theorem valueNeZero_584 (φ : MvPolynomialAevalCondition R) {a : K} (ha : a ∈ R) (ha' : a⁻¹ ∈ R) (h0 : a ≠ 0) : φ.val a ≠ 0 := by
  intro h
  have h1 := mulIdentity_558 φ ha ha'
  rw [mul_inv_cancel₀ h0, h, zero_mul] at h1
  rw [arithmeticEq_23 φ R.one_mem] at h1
  exact one_ne_zero ((map_one (show R →ₐ[k] ℂ from φ)).symm.trans h1)

omit [Algebra k ℂ] in
private theorem dominatesGtMul {κ : Type} (g : κ → K) (f c : K) (h : DominatesImpl k g f) :
    DominatesImpl k (fun j => c * g j) (c * f) := by
  intro O hO
  obtain ⟨j, hj⟩ := h O hO
  exact ⟨j, by rw [map_mul, map_mul]; gcongr⟩

end

theorem hrangeSubalgebra : SubalgebraConditionCondition_7 := by
  intro hbdImpl hcp k K _ _ _ _ n ξ t Δ Z hZImpl ι _ g f hg hf hdom
  obtain ⟨-, hrange, hValueNonneg, hvalImpl, logHeightLeFinrank⟩ := hcp k K n ξ t Δ Z hZImpl
  set R := subalgebraInProof_43 ξ t Δ
  set δ := MvPolynomial.aeval ξ Δ
  have hδ : δ ∈ R := by
    have h1 : δ ∈ Algebra.adjoin k (Set.range ξ) := by
      rw [Algebra.adjoin_range_eq_range_aeval]
      exact ⟨Δ, rfl⟩
    exact Algebra.adjoin_mono ((Set.subset_insert _ _).trans (Set.subset_insert _ _)) h1
  have hLe_2 : δ⁻¹ ∈ R := Algebra.subset_adjoin (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
  have hallImpl : ∀ᶠ e : ℕ in Filter.atTop, (∃ S : Polynomial (MvPolynomial (Fin n) k), subalgebraMetric ξ t S = δ ^ e * f) ∧
      ∀ i, ∃ S : Polynomial (MvPolynomial (Fin n) k), subalgebraMetric ξ t S = δ ^ e * g i :=
    (logHeightLeFinrank f hf).and (Filter.eventually_all.2 fun i => logHeightLeFinrank (g i) (hg i))
  obtain ⟨e, ⟨F, hF⟩, hG⟩ := hallImpl.exists
  choose G hG using hG
  obtain ⟨B, hB⟩ := hbdImpl k K ι n ξ t Δ Z F G hZImpl (by
    simp only [hF, hG]
    exact dominatesGtMul g f _ hdom)
  refine ⟨B, fun φ => ?_⟩
  have hp : (φ.inlIdentity ξ, φ.val t) ∈ Z.pts := hrange ▸ ⟨φ, rfl⟩
  have hB' := hB _ hp
  have hEvalIdentity_3 : δ ^ e ∈ R := R.pow_mem hδ e
  rw [← (hvalImpl F).2 φ, hF, mulIdentity_558 φ hEvalIdentity_3 hf, powIdentity_1070 φ hδ] at hB'
  have hIsUnitEqBy_4 : (fun j => derivationInProof_2 (polynomialMvPolynomial_8 (G j)) (φ.inlIdentity ξ, φ.val t)) = fun j => φ.val δ ^ e * φ.val (g j) := by
    funext j
    rw [← (hvalImpl (G j)).2 φ, hG, mulIdentity_558 φ hEvalIdentity_3 (hg j), powIdentity_1070 φ hδ]
  rw [hIsUnitEqBy_4] at hB'
  have hNeInProof : 0 < ‖φ.val δ ^ e‖ ^ 2 := by
    have := valueNeZero_584 φ hδ hLe_2 hValueNonneg
    exact pow_pos (norm_pos_iff.2 (pow_ne_zero _ this)) 2
  have hContDiffEqContDiffId : detIdentity (fun j => φ.val δ ^ e * φ.val (g j)) = ‖φ.val δ ^ e‖ ^ 2 * detIdentity (φ.inlIdentity g) := by
    simp only [detIdentity, MvPolynomialAevalCondition.inlIdentity, norm_mul, mul_pow, Finset.mul_sum]
  rw [hContDiffEqContDiffId, norm_mul, mul_pow, mul_left_comm] at hB'
  exact le_of_mul_le_mul_left hB' hNeInProof

end Arithmetic.MilnorWood.CoversAndRothBounds
