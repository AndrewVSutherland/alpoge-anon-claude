import P.PureShimuraBounds.ModelsAndOptimalHeights.RelIndexAnalyticAt
import P.PureShimuraBounds.ModelsAndOptimalHeights.ValuationLtOne
import P.PureShimuraVarieties.DerivativeEstimates.BijDifferentiableOn
import P.MixedShimuraVarieties.MixedShimuraData.ToBlocksFromBlocksN

set_option autoImplicit false
set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace PureShimuraBounds.SepSmulRightInjectiveTheory.hMap_11
open PureShimura PureShimura.Dt MvPolynomial K
open AutomorphicForms.P (valuationSubringValuation arithmeticActionMembership arithmeticActionIdentity mulIdentity_14 mvPolynomialEqSum)
variable {κ μ ι : Type} {N k j e b : ℕ}

theorem zMemRange {P : MvPolynomial ι ℂ} {x : ι → ℂ} {a : ℂ} (h : ∀ s : ℂ, s ≠ 0 → eval (s • x) P = s ^ e * a) :
    eval x (homogeneousComponent e P) = a := by
  have q := congrArg (·.coeff e) (Polynomial.eq_of_infinite_eval_eq
    (∑ i ∈ Finset.range (P.totalDegree + 1), Polynomial.monomial i (eval x (homogeneousComponent i P))) (Polynomial.monomial e a)
    ((Set.finite_singleton 0).infinite_compl.mono fun s s0 => by
      rw [Set.mem_setOf, Polynomial.eval_monomial, mul_comm, ← h s s0, Polynomial.eval_finset_sum]
      refine (Finset.sum_congr rfl fun i _ => ?_).trans ((map_sum _ _ _).symm.trans (congrArg _ (sum_homogeneousComponent P)))
      rw [Polynomial.eval_monomial, OptimalSubvarieties.mvPolynomialIdentity_2 (homogeneousComponent_isHomogeneous i P), mul_comm]))
  simp only [Polynomial.finset_sum_coeff, Polynomial.coeff_monomial, Finset.sum_ite_eq', if_true] at q
  split_ifs at q with m
  · exact q
  · rw [homogeneousComponent_eq_zero _ _ (by simpa using m), map_zero, q]
theorem toSubmoduleIdentity_8 (𝒯 : Finset (Finset κ)) (s : ℂ) (x : κ → ℂ) (v : μ → ℂ) : toSubmoduleInProof 𝒯 j (s • x) (s ^ j • v) = s ^ (j + 1) • toSubmoduleInProof 𝒯 j x v := by
  ext ⟨p, i | a⟩ <;> simp only [toSubmoduleInProof, Sum.elim_inl, Sum.elim_inr, Pi.smul_apply, smul_eq_mul] <;> ring
theorem evalIdentity_16 (Ψ : MvPolynomial (κ ⊕ Option μ) ℂ) (f : κ → ι) (T : MvPolynomial ι ℂ) (t : μ → ℂ) (z : ι → ℂ) :
    eval z (aeval (Sum.elim (fun i => X (f i)) fun o => o.elim T fun a => C (t a)) Ψ) = ev Ψ (z ∘ f) (eval z T) t := by
  unfold ev
  induction Ψ using MvPolynomial.induction_on with
  | C c => simp
  | add p q u v => simp only [map_add, u, v]
  | mul_X p i u => simp only [map_mul, u]; rcases i with i | _ | i <;> simp
section
variable {D : Dt} {u : MatrixMvPolynomialCondition D.n ℝ → Fin N → μ → ℂ} {α β : memPts D.n} {p q r : Fin N} (cn : AutomorphicForms.BasisAevalIdentityCondition) (a : ArithmeticActionCondition_2 D.L D.y₀ β)
include cn a
theorem mulIdentity_18 (h : SubgroupEquivSubmoduleCondition D k u α p q) (h' : SubgroupEquivSubmoduleCondition D k u β q r) : SubgroupEquivSubmoduleCondition D k u (α * β) p r := fun y m => by
  rw [arithmeticActionIdentity, h _ (arithmeticActionMembership a m), h' y m, mulIdentity_14, (valuationSubringValuation cn a m).2.1, smul_smul, mul_pow]
theorem qIdentity_15 (i : Function.Injective (u D.y₀)) (h : SubgroupEquivSubmoduleCondition D k u β p q) (h' : SubgroupEquivSubmoduleCondition D k u β p r) : q = r :=
  i (smul_right_injective _ (pow_ne_zero k (valuationSubringValuation cn a mvPolynomialEqSum).1) ((h _ mvPolynomialEqSum).symm.trans (h' _ mvPolynomialEqSum)))
theorem subringEqNorm (h : SubgroupEquivSubmoduleCondition D k u β⁻¹ p q) : SubgroupEquivSubmoduleCondition D k u β q p := fun y m => by
  have e := h _ (arithmeticActionMembership a m)
  rw [← arithmeticActionIdentity, inv_mul_cancel, AutomorphicForms.P.arithmeticActionEqEval] at e
  rw [e, smul_smul, ← mul_pow, mul_comm, ← (valuationSubringValuation cn a m).2.1, ← mulIdentity_14, inv_mul_cancel, show AutomorphicForms.adjoinEqA D 1 = 1 from Matrix.map_one _ Int.cast_zero Int.cast_one,
    AutomorphicForms.P.castGtEqOne cn m, one_pow, one_smul]
omit a in
theorem nIdentity_2 : SubgroupEquivSubmoduleCondition D k u 1 p p := fun y m => by
  rw [AutomorphicForms.P.arithmeticActionEqEval, show AutomorphicForms.adjoinEqA D 1 = 1 from Matrix.map_one _ Int.cast_zero Int.cast_one, AutomorphicForms.P.castGtEqOne cn m, one_pow, one_smul]
end
variable {r m : ℕ} (B : ContainsSpecialLinearImpl b) (l : r + j + N + m ≤ b) {Y : Set (Fin r → ℂ)} (d : ElimCardValuationSubringCondition b (· ∈ Y))
include B l d
theorem evalEqInl_3 (𝒯 : Finset (Finset (Fin r))) {Φ : MvPolynomial (Fin r ⊕ Option (Fin m)) ℂ} (h : matrixInProof_9 b Φ) :
    ElimCardValuationSubringCondition (A 1 b) fun z : {p // {p} ∈ 𝒯} × (Fin r ⊕ Fin m) → ℂ => ∃ (c : ℂ) (x : Fin r → ℂ) (v : Fin m → ℂ), c ≠ 0 ∧ x ∈ Y ∧
      (∀ w : Fin r ⊕ Option (Fin m) → ℂ, (∀ i, w (.inl i) = x i) → w (.inr none) = ∑ a, w (.inr (some a)) * v a → eval w Φ = 0) ∧
      ∀ p : {p // {p} ∈ 𝒯}, (∀ i, z (p, .inl i) = c * (x p ^ j * x i)) ∧ ∀ a, z (p, .inr a) = c * (x p * v a) := by
  have : mulIdentity (cardGt B) r 0 := ⟨by change _ ≤ b; omega⟩
  have : mulIdentity (cardGt B) m 0 := ⟨by change _ ≤ b; omega⟩
  have : mulIdentity (cardGt B) j 0 := ⟨by change _ ≤ b; omega⟩
  have := (logDet.subringLinearMap (s := cardGt B) d).comp
  have := valuationSubringInProof.aevalEqEval (s := cardGt B) h
  exact addSubmonoidImp B
theorem inlEqInr_10 : ElimCardValuationSubringCondition (A 1 b) fun c : subringInProof_17 (Fin r ⊕ Option (Fin m)) (N * (j + 1)) → ℂ => ∀ x : Fin r → ℂ, x ∈ Y → ∃ u : Fin N → Fin m → ℂ,
    (∀ p q, u p = u q → p = q) ∧ ∀ (s : ℂ) (w : Fin r ⊕ Option (Fin m) → ℂ), s ≠ 0 → (∀ i, w (.inl i) = s * x i) →
      eval w (valuationLtOne_3 c) = ∏ q, (w (.inr none) - ∑ a, w (.inr (some a)) * (s ^ j * u q a)) := by
  have : mulIdentity (cardGt B) r 0 := ⟨by change _ ≤ b; omega⟩
  have : mulIdentity (cardGt B) m 0 := ⟨by change _ ≤ b; omega⟩
  have : mulIdentity (cardGt B) j 0 := ⟨by change _ ≤ b; omega⟩
  have : mulIdentity (cardGt B) N 0 := ⟨by change _ ≤ b; omega⟩
  have := (logDet.subringLinearMap (s := cardGt B) d).comp
  exact addSubmonoidImp B
end PureShimuraBounds.SepSmulRightInjectiveTheory.hMap_11
