import P.ShafarevichVarieties.ModuliHyperbolicity.Frames
set_option autoImplicit false

noncomputable section
open MvPolynomial

namespace SmoothHypersurfaces.Hodge
namespace submoduleMatrix
variable {n : ℕ}

theorem mvPolynomialNeAeval {R : Type} [Ring R] [Algebra ℂ R] (ψ : addSubmonoidInProof n →ₐ[ℂ] R) (B : R) (δ : Derivation ℂ (addSubmonoidInProof n) (addSubmonoidInProof n)) (h : ∀ j, B * ψ (X j) = ψ (X j) * B + ψ (δ (X j)))
    (p : addSubmonoidInProof n) : B * ψ p = ψ p * B + ψ (δ p) := by
  induction p using MvPolynomial.induction_on with
  | C a => rw [derivation_C, map_zero, add_zero, algHom_C, Algebra.commutes]
  | add p q a b => rw [map_add, map_add, map_add, mul_add, a, b, add_mul, add_add_add_comm]
  | mul_X p j a =>
    rw [δ.leibniz, smul_eq_mul, smul_eq_mul, mul_comm (X j), map_add, map_mul, map_mul, map_mul, ← mul_assoc, a, add_mul, mul_assoc, h, mul_add, mul_assoc, add_assoc]

def cardEqAlgebraMap (a : Fin n →₀ ℕ) : ℂ := ∏ i, ((a i).factorial : ℂ)
theorem valueNeZero_542 (a : Fin n →₀ ℕ) : cardEqAlgebraMap a ≠ 0 := Finset.prod_ne_zero_iff.2 fun _ _ => Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
theorem singleEqAdd_9 (a : Fin n →₀ ℕ) (i : Fin n) : cardEqAlgebraMap (a + .single i 1) = cardEqAlgebraMap a * (a i + 1) := by
  have : ∀ j, (((a + .single i 1 : Fin n →₀ ℕ) j).factorial : ℂ) = (a j).factorial * if i = j then (a j + 1 : ℂ) else 1 := fun j => by
    by_cases h : i = j
    · simp [h, Nat.factorial_succ, mul_comm]
    · simp [h]
  simp only [cardEqAlgebraMap, this, Finset.prod_mul_distrib, Finset.prod_ite_eq, Finset.mem_univ, if_true]

theorem arithmeticActionImpl {S : Type} [AddCommGroup S] [Module ℂ S] (φ : addSubmonoidInProof n →ₐ[ℂ] Module.End ℂ S) (T : addSubmonoidInProof n →ₗ[ℂ] S) (h : ∀ i p, φ (X i) (T p) = T (pderiv i p)) (g : addSubmonoidInProof n) :
    ∀ (p : addSubmonoidInProof n) (l : addSubmonoidInProof n →ₗ[ℂ] ℂ), (∀ a, cardEqAlgebraMap a * p.coeff a = l (monomial a 1)) → ∃ p' : addSubmonoidInProof n, (∀ a, cardEqAlgebraMap a * p'.coeff a = l (g * monomial a 1)) ∧ φ g (T p) = T p' := by
  induction g using MvPolynomial.induction_on with
  | C c =>
    refine fun p l e => ⟨c • p, fun a => ?_, by rw [algHom_C, Module.algebraMap_end_apply, map_smul]⟩
    rw [C_mul', map_smul, ← e, coeff_smul, smul_eq_mul, smul_eq_mul, mul_left_comm]
  | add g g' a b =>
    intro p l e
    obtain ⟨q, a1, a2⟩ := a p l e
    obtain ⟨q', b1Impl, b2Impl⟩ := b p l e
    exact ⟨q + q', fun a => by rw [show (q + q').coeff a = q.coeff a + q'.coeff a by simp, mul_add, a1, b1Impl, add_mul, map_add], by rw [map_add, LinearMap.add_apply, a2, b2Impl, map_add]⟩
  | mul_X g i a =>
    intro p l e
    obtain ⟨q, a1, a2⟩ := a (pderiv i p) (l ∘ₗ LinearMap.mulRight ℂ (X i)) fun b => by
      rw [coeff_pderiv, LinearMap.comp_apply, LinearMap.mulRight_apply, ← pow_one (X i : addSubmonoidInProof n), ← monomial_add_single, ← e, singleEqAdd_9]
      ring
    exact ⟨q, fun b => (a1 b).trans (congrArg l (mul_right_comm _ _ _)), by rw [map_mul, Module.End.mul_apply, h, a2]⟩

theorem aevalEqRange {d e : ℕ} {G : addSubmonoidInProof n} (h : G.IsHomogeneous e) (b : Fin n →₀ ℕ) :
    homogeneousComponent d (G * monomial b 1) = if d = e + b.degree then G * monomial b 1 else 0 :=
  homogeneousComponent_of_mem (h.mul (isHomogeneous_monomial 1 rfl))
theorem top {d : ℕ} {G : addSubmonoidInProof n} (h : G.IsHomogeneous d) (b : Fin n →₀ ℕ) : homogeneousComponent d (G * monomial b 1) = if 0 = b then G else 0 := by
  rw [aevalEqRange h]
  by_cases z : 0 = b
  · simp [← z]
  · rw [if_neg z, if_neg fun q => z ((Finsupp.degree_eq_zero_iff b).1 (by omega)).symm]

theorem ex (d : ℕ) (l : addSubmonoidInProof n →ₗ[ℂ] ℂ) : ∃ p : addSubmonoidInProof n, ∀ a, cardEqAlgebraMap a * p.coeff a = l (homogeneousComponent d (monomial a 1)) := by
  refine ⟨∑ a ∈ (Finsupp.finite_of_degree_le (σ := Fin n) d).toFinset, monomial a (l (homogeneousComponent d (monomial a 1)) / cardEqAlgebraMap a), fun a => ?_⟩
  simp only [coeff_sum, coeff_monomial, Finset.sum_ite_eq', Set.Finite.mem_toFinset]
  split_ifs with h
  · exact mul_div_cancel₀ _ (valueNeZero_542 a)
  · rw [homogeneousComponent_of_mem (isHomogeneous_monomial 1 rfl), if_neg fun q => h q.ge, map_zero, mul_zero]
end submoduleMatrix
open submoduleMatrix

theorem endInrMap : ModelCondition → CommuteMvPolynomialCondition → AddSubmonoidCoeffCondition → AddSubmonoidEndCondition := by
  intro _ cm _ n S _ _ M d F ξ φ d1 hφ hF hξ oneLtValuation
  obtain ⟨ψ, hψ⟩ := cm (Fin n) (Module.End ℂ S) (fun i => (1 / 2 : ℂ) • M.c' (.inr i)) fun i j => ((M.alg.comm' _ _).smul_left _).smul_right _
  obtain ⟨T, hT⟩ : ∃ T : addSubmonoidInProof n →ₗ[ℂ] S, ∀ p, T p = ψ p M.w := ⟨LinearMap.applyₗ M.w ∘ₗ ψ.toLinearMap, fun _ => rfl⟩
  have h1 : ∀ i p, φ (X i) (T p) = T (pderiv i p) := fun i p => by
    have := LinearMap.congr_fun (mvPolynomialNeAeval ψ (φ (X i)) (pderiv i) (fun j => by
      have c := sub_eq_iff_eq_add'.1 (M.alg.hMulIdentity_5 (.inr i) (.inr j))
      rw [hφ, hψ]
      by_cases e : i = j
      · simpa [smul_smul, e] using c
      · simpa [smul_smul, e, pderiv_X_of_ne (Ne.symm e)] using c) p) M.w
    rwa [LinearMap.add_apply, Module.End.mul_apply, Module.End.mul_apply, ← hT, ← hT, show φ (X i) M.w = 0 by rw [hφ, LinearMap.smul_apply, M.computableGt_43, smul_zero],
      map_zero, zero_add] at this
  have h2 : ∀ i p, M.e (.inr i) (T p) = 0 := fun i p => by
    have := LinearMap.congr_fun (mvPolynomialNeAeval ψ (M.e (.inr i)) 0 (fun j => by
      rw [hψ, Derivation.zero_apply, map_zero, add_zero]
      exact (M.polynomialEqMvPolynomial _ _).2.1.smul_right _) p) M.w
    rwa [Derivation.zero_apply, map_zero, add_zero, Module.End.mul_apply, Module.End.mul_apply, M.e_w, map_zero, ← hT] at this
  obtain ⟨l, l1, analyticAtInProof⟩ : ∃ l : addSubmonoidInProof n →ₗ[ℂ] ℂ, l ξ = 1 ∧ ∀ i j, l (X j * pderiv i F) = 0 := by
    obtain ⟨f, f1, pairIdentity⟩ := Submodule.exists_le_ker_of_notMem oneLtValuation
    exact ⟨(f ξ)⁻¹ • f, inv_mul_cancel₀ f1, fun i j => mul_eq_zero_of_right _ (pairIdentity (Submodule.subset_span ⟨(j, i), rfl⟩))⟩
  obtain ⟨p, hp⟩ := ex d l
  refine ⟨T p, fun i => ⟨h2 i p, ?_⟩, ?_⟩
  · obtain ⟨q, q1Impl, q2Impl⟩ := arithmeticActionImpl φ T h1 (pderiv i F) p (l ∘ₗ homogeneousComponent d) hp
    rw [q2Impl, show q = 0 from MvPolynomial.ext _ _ fun a => (mul_eq_zero.1 ((q1Impl a).trans ?_)).resolve_left (valueNeZero_542 a), map_zero]
    rw [LinearMap.comp_apply]
    by_cases z : a = 0
    · rw [aevalEqRange hF.pderiv, z, map_zero, if_neg (by omega), map_zero]
    obtain ⟨j, hj⟩ := Finsupp.ne_iff.1 z
    obtain ⟨b, rfl⟩ := exists_add_of_le (Finsupp.single_le_iff.2 (show 1 ≤ a j from Nat.pos_of_ne_zero hj))
    have g : (X j * pderiv i F).IsHomogeneous d := by
      have := (isHomogeneous_X ℂ j).mul (hF.pderiv (i := i))
      rwa [Nat.add_sub_cancel' d1] at this
    rw [monomial_single_add, pow_one, ← mul_assoc, mul_comm _ (X j), top g]
    split_ifs
    exacts [analyticAtInProof i j, map_zero l]
  · obtain ⟨q, q1Impl, q2Impl⟩ := arithmeticActionImpl φ T h1 ξ p (l ∘ₗ homogeneousComponent d) hp
    rw [q2Impl, show q = 1 from MvPolynomial.ext _ _ fun a => mul_left_cancel₀ (valueNeZero_542 a) ((q1Impl a).trans ?_), hT, map_one, Module.End.one_apply]
    rw [LinearMap.comp_apply, top hξ, coeff_one]
    split_ifs with z
    · simp [l1, ← z, cardEqAlgebraMap]
    · rw [map_zero, mul_zero]

end SmoothHypersurfaces.Hodge
