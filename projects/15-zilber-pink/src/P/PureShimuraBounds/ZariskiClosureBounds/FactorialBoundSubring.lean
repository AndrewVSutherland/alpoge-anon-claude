import P.PureShimuraBounds.ZariskiClosureBounds.FactorialBoundSubset
import P.PureShimuraBounds.ZariskiClosureBounds.AddLeftCommFract

set_option autoImplicit false
namespace PureShimuraBounds.K.CastNeZeroValInjectiveTheory
open Polynomial Module IntermediateField Matrix

theorem oneLtLog (denIsIntegral : IsIntegralFactorialCondition) {R : ℕ} (factorialBound : 4 ≤ R) : ∃ (M : ℕ) (c : ℂ → ℕ → ℤ), subringInProof R 143 M ∧ (∀ z, IsAlgebraicSubringCondition R z → ∀ m, |c z m| ≤ M) ∧
    ∀ (σ : Type) [Fintype σ] (l : σ → ℂ) (x : σ → ℚ), (∀ i, IsAlgebraicSubringCondition R (l i)) →
      (l ⬝ᵥ (fun i => (x i : ℂ)) = 0 ↔ ∀ m, ∑ i, c (l i) m * x i = 0) := by
  obtain ⟨-, -, _, ζ, M, Δ, m, existsEqNegOfNatSmul, top, -, -, D0Impl, -, -, co⟩ := sMemEval denIsIntegral factorialBound (polynomialBUnionRootsFinite R).toFinset fun z => (polynomialBUnionRootsFinite R).mem_toFinset.1
  choose! q q1Impl q2Impl c c1 c2 using fun z (h : IsAlgebraicSubringCondition R z) => co z ((polynomialBUnionRootsFinite R).mem_toFinset.2 h)
  refine ⟨M, c, m, c1, fun σ _ l x h => ?_⟩
  have e : aeval (ζ : ℂ) (∑ i, x i • q (l i)) = R.factorial * l ⬝ᵥ fun i => (x i : ℂ) := by
    rw [map_sum, dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_smul, q2Impl _ (h i), Rat.smul_def]; ring
  have f : ∀ m, ∑ i, c (l i) m * x i = Δ * (∑ i, x i • q (l i)).coeff m := fun m => by
    rw [finset_sum_coeff, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [← c2 _ (h i), coeff_smul, smul_eq_mul]; ring
  have g := mem_degreeLT.1 (Submodule.sum_mem _ (t := Finset.univ) fun i _ => Submodule.smul_mem _ (x i) (mem_degreeLT.2 (q1Impl _ (h i))))
  simp only [f]
  generalize ∑ i, x i • q (l i) = Q at e g
  refine ⟨fun z m => ?_, fun z => ?_⟩
  · rw [show Q = 0 from by_contra fun LatticeSubmoduleCondition => g.not_ge ?_, coeff_zero, mul_zero]
    rw [← (Field.primitive_element_iff_minpoly_natDegree_eq ℚ ζ).1 top, ← degree_eq_natDegree (minpoly.ne_zero existsEqNegOfNatSmul.tower_top)]
    exact minpoly.degree_le_of_ne_zero ℚ ζ LatticeSubmoduleCondition (Subtype.ext ((aeval_algHom_apply (IntermediateField.val _) ζ Q).symm.trans
      (e.trans (by rw [z, mul_zero]; rfl))))
  · rw [show Q = 0 from Polynomial.ext fun m => (mul_eq_zero.1 (z m)).resolve_left (Int.cast_ne_zero.2 D0Impl), map_zero] at e
    exact (mul_eq_zero.1 e.symm).resolve_left (Nat.cast_ne_zero.2 R.factorial_ne_zero)

theorem factorialBoundSubring (denIsIntegral : IsIntegralFactorialCondition) : ContainsSpecialLinearCardCondition_4 := by
  intro σ _ R 𝓛 factorialBound n h
  have factorialBound : 65536 ≤ R := factorialBound
  obtain ⟨M, c, m, c1, e⟩ := oneLtLog denIsIntegral (R := R) (by omega)
  have r : subringInProof R 0 R := ⟨by omega, le_rfl⟩
  have t : subringInProof R 0 2 := r.subringLinearMap (by omega)
  refine weierstrassPIdentity {v | ∃ l ∈ 𝓛, ∃ k, v = fun i => c (l i) k} (M := M) ?_ (by omega) n
    ((r.mul (r.mul (((t.mul (r.mul m)).add (t.subringLinearMap one_le_two)).pow (t.pow r)))).fin (by omega)) _ fun x =>
    ⟨?_, fun k l a => (e σ l x fun i => h l a (i, ())).2 fun j => k _ ⟨l, a, j, rfl⟩⟩
  · rintro _ ⟨l, a, k, rfl⟩ i
    exact c1 _ (h l a (i, ())) k
  · rintro k _ ⟨l, a, j, rfl⟩
    exact (e σ l x fun i => h l a (i, ())).1 (k l a) j

end PureShimuraBounds.K.CastNeZeroValInjectiveTheory
