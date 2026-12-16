import P.ShafarevichVarieties.HypersurfaceFiniteness.ExplicitBounds
import P.ShafarevichVarieties.HypersurfaceFiniteness.SmulMonomialMapMonomial
set_option autoImplicit false

namespace SmoothHypersurfaces
open Arithmetic.Hyperbolic

theorem domIndMap : MvPolynomialPolynomialCondition_3 → AlgOfSizeQuotOfSizeCondition := by
  intro dom k E _ _ _ _ p M m j r x ξ t Δ Z X S comapIffValuation hX ind hS
  obtain ⟨eD, ⟨P, ePImpl, -, ker⟩, -⟩ := id comapIffValuation
  choose T hT using fun i => hMap_98.mulEqSubring (Module.Basis.ofVectorSpace k ℂ) (S i)
  have finsuppAntidiagIffDegree : (polynomialMvPolynomial_8 P).Monic := ePImpl ▸ Z.monic
  have elimInr_13 : ∀ g : MvPolynomial (Fin p) k, subalgebraMetric ξ t (Polynomial.C g) = MvPolynomial.aeval ξ g := fun g => Polynomial.eval₂_C _ _
  have D0Impl : MvPolynomial.aeval ξ Δ ≠ 0 := fun z => by
    have d : polynomialMvPolynomial_8 P ∣ polynomialMvPolynomial_8 (Polynomial.C Δ) := Polynomial.map_dvd _ ((ker _).1 ((elimInr_13 Δ).trans z))
    rw [← ePImpl, show polynomialMvPolynomial_8 (Polynomial.C Δ) = Polynomial.C Z.metricStrictBound from (Polynomial.map_C _).trans (congrArg _ eD.symm)] at d
    have := Polynomial.natDegree_le_of_dvd d (Polynomial.C_ne_zero.2 Z.powNeZero_2)
    rw [Polynomial.natDegree_C] at this
    exact Z.degree_pos.not_ge this
  obtain ⟨f, li⟩ := hMap_98.uNeFinrank (K := ℂ) finsuppAntidiagIffDegree ξ t (fun U => (ker U).1) ind (fun i => (hS i).1.trans_eq (congrArg _ ePImpl)) (fun a : Σ i, (T i).support => T a.1 a.2) fun i => by
    rw [hT i]
    exact sum_mem fun a m => Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨i, a, m⟩, rfl⟩)
  refine ⟨_, li, fun a b O hO => ?_⟩
  show ∃ l, O.valuation (subalgebraMetric ξ t (T (f a).1 (f a).2) * x b ^ m) ≤ O.valuation ((Fin.cons 1 ξ : Fin (p + 1) → E) l ^ j)
  generalize f a = u
  obtain ⟨i, a⟩ := u
  obtain ⟨B, hB⟩ := (hS i).2
  obtain ⟨l, h⟩ := dom k E (Fin (p + 1)) (T i).support p ξ t Δ Z (fun a => Module.Basis.ofVectorSpace k ℂ a) (fun a => T i a * X b ^ m)
    (fun l => Polynomial.C (Δ ^ m * (Fin.cons 1 MvPolynomial.X : Fin (p + 1) → MvPolynomial (Fin p) k) l ^ j)) (|B| * (p + 1 : ℕ) ^ j) comapIffValuation
    ((Module.Basis.ofVectorSpace k ℂ).linearIndependent.comp _ Subtype.val_injective) (fun q hq => by
      have e1 : ∑ a : (T i).support, Module.Basis.ofVectorSpace k ℂ a * derivationInProof_2 (polynomialMvPolynomial_8 (T i a * X b ^ m)) q = derivationInProof_2 (S i) q * derivationInProof_2 (polynomialMvPolynomial_8 (X b)) q ^ m := by
        conv_rhs => rw [hT i, Finsupp.sum, ← Finset.sum_coe_sort, derivationInProof_2, Polynomial.eval₂_finsetSum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [hMap_98.smImpl]
        simp only [derivationInProof_2, polynomialMvPolynomial_8, Polynomial.map_mul, Polynomial.map_pow, Polynomial.eval₂_mul, Polynomial.eval₂_pow, Polynomial.eval₂_C, MvPolynomial.eval_C, mul_assoc]
      have e2 : ∀ g : MvPolynomial (Fin p) k, derivationInProof_2 (polynomialMvPolynomial_8 (Polynomial.C g : Polynomial (MvPolynomial (Fin p) k))) q = MvPolynomial.aeval q.1 g := fun g => by
        rw [derivationInProof_2, polynomialMvPolynomial_8, Polynomial.map_C, Polynomial.eval₂_C, MvPolynomial.eval_map]; rfl
      have e3Impl : MvPolynomial.aeval q.1 Δ = MvPolynomial.eval q.1 Z.metricStrictBound := by rw [eD, MvPolynomial.eval_map]; rfl
      beta_reduce
      rw [e1]
      refine (hMap_98.valuationLePow (x := fun b => derivationInProof_2 (polynomialMvPolynomial_8 (X b)) q) hq.2 (hB q hq) b).trans_eq (congrArg _ (Finset.sum_congr rfl fun l _ => ?_))
      beta_reduce
      rw [e2, map_mul, map_pow, map_pow, e3Impl, hMap_98.spanBound_5]) a O hO
  refine ⟨l, le_of_mul_le_mul_left ?_ (pow_pos (zero_lt_iff.2 ((map_ne_zero O.valuation).2 D0Impl)) m)⟩
  have e : subalgebraMetric ξ t (T i a * X b ^ m) = MvPolynomial.aeval ξ Δ ^ m * (subalgebraMetric ξ t (T i a) * x b ^ m) := by
    rw [mul_left_comm, ← mul_pow, ← hX b]
    exact (Polynomial.eval₂_mul _ _).trans (congrArg _ (Polynomial.eval₂_pow _ _ _))
  have h2 : O.valuation (subalgebraMetric ξ t (T i a * X b ^ m)) ≤ O.valuation (subalgebraMetric ξ t (Polynomial.C (Δ ^ m * (Fin.cons 1 MvPolynomial.X : Fin (p + 1) → MvPolynomial (Fin p) k) l ^ j))) := h
  rw [e, elimInr_13, map_mul (MvPolynomial.aeval (R := k) ξ), map_pow (MvPolynomial.aeval (R := k) ξ), map_pow (MvPolynomial.aeval (R := k) ξ), hMap_98.spanBound_5, map_mul O.valuation (_ ^ m), map_mul O.valuation (_ ^ m), map_pow O.valuation _ m] at h2
  exact h2

end SmoothHypersurfaces
