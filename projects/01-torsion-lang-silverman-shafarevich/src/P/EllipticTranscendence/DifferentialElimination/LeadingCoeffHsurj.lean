import Mathlib
import P.EllipticTranscendence.IsogenyEstimates.AddValuationWithTop
import P.EllipticTranscendence.DifferentialElimination.Bound
import P.EllipticTranscendence.DifferentialElimination.IsIntegralAdjoin

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace IsogenyEstimates.X.AddValuationMaxSynthPendingDepthTheory

open Polynomial

theorem coeffIdentity_310 {R : Type*} [CommRing R] (p : R[X]) (a : R) (n : ℕ) :
    (p.comp (C a * X)).coeff n = p.coeff n * a ^ n := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [add_comp, hp, hq, add_mul]
  | monomial k b =>
    rw [monomial_comp, mul_pow, ← C_pow, ← mul_assoc, ← C_mul, coeff_C_mul_X_pow, coeff_monomial]
    split_ifs with h1 h2 h2
    · subst h1; rfl
    · exact absurd h1.symm h2
    · exact absurd h2.symm h1
    · simp

open scoped IntermediateField.algebraAdjoinAdjoin in
theorem leadingCoeffHsurj {zilberPinkHeightsIdentity FractionRingMvPolynomialCarrier : Type} [Field zilberPinkHeightsIdentity] [CharZero zilberPinkHeightsIdentity] [Field FractionRingMvPolynomialCarrier]
    [Algebra zilberPinkHeightsIdentity FractionRingMvPolynomialCarrier] {σ : FractionRingMvPolynomialCarrier} (hK : FiniteDimensional (IntermediateField.adjoin zilberPinkHeightsIdentity {σ}) FractionRingMvPolynomialCarrier)
    (A : Subalgebra zilberPinkHeightsIdentity FractionRingMvPolynomialCarrier) (hA : A = Algebra.adjoin zilberPinkHeightsIdentity {σ})
    {ValuationSubringOverCondition : Type} [CommRing ValuationSubringOverCondition] [IsDomain ValuationSubringOverCondition] [UniqueFactorizationMonoid ValuationSubringOverCondition]
    (ι : ValuationSubringOverCondition →+* A) (hι : Function.Injective ι)
    (Z : Submonoid ValuationSubringOverCondition) (hZImpl : ∀ d ∈ Z, d ≠ 0 → IsUnit (ι d))
    (hlift : ∀ a : A, ∃ d ∈ Z, d ≠ 0 ∧ ∃ x : ValuationSubringOverCondition, ι x = ι d * a)
    (P : ValuationSubringOverCondition[X]) (hP : Irreducible P) (hdegImpl : 1 ≤ P.natDegree) (φ : FractionRingMvPolynomialCarrier)
    (hφ : aeval φ (P.map ι) = 0) (N : ValuationSubringOverCondition)
    (hN : ∀ (v : AddValuation FractionRingMvPolynomialCarrier (WithTop ℤ)) (π : FractionRingMvPolynomialCarrier), IsogenyEstimates.G.AlgebraMapCondition_10 (κ := zilberPinkHeightsIdentity) σ v π →
      0 < v ((ι N : A) : FractionRingMvPolynomialCarrier) → 0 ≤ v φ) :
    ∃ x y d : ValuationSubringOverCondition, d ∈ Z ∧ d ≠ 0 ∧ x * N + y * P.leadingCoeff = d := by
  classical
  have hsurj : Function.Surjective
      (aeval (⟨σ, hA ▸ Algebra.self_mem_adjoin_singleton zilberPinkHeightsIdentity σ⟩ : A) : zilberPinkHeightsIdentity[X] →ₐ[zilberPinkHeightsIdentity] A) := by
    rintro ⟨a, ha⟩
    have ha' : a ∈ Algebra.adjoin zilberPinkHeightsIdentity {σ} := hA ▸ ha
    rw [Algebra.adjoin_singleton_eq_range_aeval] at ha'
    obtain ⟨p, rfl⟩ := ha'
    exact ⟨p, Subtype.ext (by simp [Polynomial.aeval_subalgebra_coe])⟩
  have : IsPrincipalIdealRing A := IsPrincipalIdealRing.of_surjective _ hsurj
  have hAlgebraMapNeRoot : ∀ d : ValuationSubringOverCondition, d ≠ 0 → ι d ≠ 0 := fun d hd h => hd (hι (h.trans (map_zero ι).symm))
  have hMulDistinct_20 : ∀ f : A[X], ∃ d ∈ Z, d ≠ 0 ∧ ∃ F : ValuationSubringOverCondition[X], F.map ι = C (ι d) * f := by
    intro f
    induction f using Polynomial.induction_on' with
    | add f g hf hg =>
      obtain ⟨d1, hHcoordEach, hd1Impl, hcoordEach, hF1Impl⟩ := hf
      obtain ⟨d2, hAddValuation_21, hd2Impl, NumberFieldLamCondition, hMap_2⟩ := hg
      refine ⟨d1 * d2, Z.mul_mem hHcoordEach hAddValuation_21, mul_ne_zero hd1Impl hd2Impl, C d2 * hcoordEach + C d1 * NumberFieldLamCondition, ?_⟩
      simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, hF1Impl, hMap_2, map_mul]
      ring
    | monomial k a =>
      obtain ⟨d, cardinalInProof_2, hd, x, hx⟩ := hlift a
      exact ⟨d, cardinalInProof_2, hd, monomial k x, by rw [Polynomial.map_monomial, hx, C_mul_monomial]⟩
  have hb0Impl : P.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 hP.ne_zero
  have hMapNeZeroIffDistinct : ι P.leadingCoeff ≠ 0 := hAlgebraMapNeRoot _ hb0Impl
  have key : ∃ u w : A, u * ι N + w * ι P.leadingCoeff = 1 := by
    by_contra hnc
    have hI : Ideal.span {ι N, ι P.leadingCoeff} ≠ ⊤ := by
      intro h
      have h1 : (1 : A) ∈ Ideal.span {ι N, ι P.leadingCoeff} := h ▸ Submodule.mem_top
      obtain ⟨u, w, huw⟩ := Ideal.mem_span_pair.1 h1
      exact hnc ⟨u, w, huw⟩
    obtain ⟨𝔭, hWeightedHomogeneousComponent, hle⟩ := Ideal.exists_le_maximal _ hI
    have hAddValuation_16 : ∀ d ∈ Z, d ≠ 0 → ι d ∉ 𝔭 := fun d cardinalInProof_2 hd hmem =>
      hWeightedHomogeneousComponent.ne_top (Ideal.eq_top_of_isUnit_mem _ hmem (hZImpl d cardinalInProof_2 hd))
    have hIdealIdentity_66 : ι N ∈ 𝔭 := hle (Ideal.subset_span (by simp))
    have hLeadingCoeffEqIdeal : ι P.leadingCoeff ∈ 𝔭 := hle (Ideal.subset_span (by simp))
    obtain ⟨π, hspanImpl⟩ : ∃ π : A, Ideal.span {π} = 𝔭 :=
      ⟨Submodule.IsPrincipal.generator 𝔭, Ideal.span_singleton_generator 𝔭⟩
    have hAddValuation_18 : ∀ x : A, x ∈ 𝔭 ↔ π ∣ x := fun x => by
      rw [← hspanImpl, Ideal.mem_span_singleton]
    have hValueNeZero : π ≠ 0 := by
      rintro h0
      have := (hAddValuation_18 _).1 hLeadingCoeffEqIdeal
      rw [h0, zero_dvd_iff] at this
      exact hMapNeZeroIffDistinct this
    have hPrimeEqIdeal : Prime π := (Ideal.span_singleton_prime hValueNeZero).1 (hspanImpl ▸ hWeightedHomogeneousComponent.isPrime)
    have hDvdRflIdentity_4 : π ∈ 𝔭 := (hAddValuation_18 π).2 dvd_rfl
    have mulRingNorm : (P.map ι).natDegree = P.natDegree := natDegree_map_eq_of_injective hι P
    have hLeadingCoeffIdentity : (P.map ι).leadingCoeff = ι P.leadingCoeff := leadingCoeff_map_of_injective hι P
    have hIsIntegralEqBy_22 : IsIntegral A (((ι P.leadingCoeff : A) : FractionRingMvPolynomialCarrier) * φ) := by
      have := isIntegral_leadingCoeff_smul (P.map ι) φ hφ
      rwa [hLeadingCoeffIdentity, Algebra.smul_def] at this
    obtain ⟨j, c, hContinuousEqContinuousOnUniv, he⟩ := WfDvdMonoid.max_power_factor hMapNeZeroIffDistinct hPrimeEqIdeal.irreducible
    have hc0 : c ≠ 0 := by rintro rfl; exact hContinuousEqContinuousOnUniv (dvd_zero π)
    have hAddValuation_17 : c ∉ 𝔭 := fun h => hContinuousEqContinuousOnUniv ((hAddValuation_18 c).1 h)
    have hθ : IsIntegral A ((c : FractionRingMvPolynomialCarrier) * φ) := by
      have h := isIntegralAdjoin_33 hK (y := (c : FractionRingMvPolynomialCarrier) * φ) (by
        intro v π' hvImpl
        have hAn : ∀ x : A, 0 ≤ v (x : FractionRingMvPolynomialCarrier) := fun x =>
          IsogenyEstimates.G.ExistsLeastOfBddMapLtSumTheory.valueNonneg_272 v σ hvImpl.1 hvImpl.2.1 (hA ▸ x.2)
        by_cases hValuationEqZeroLtIff_4 : 0 < v (π : FractionRingMvPolynomialCarrier)
        · have hNMembership : 0 < v ((ι N : A) : FractionRingMvPolynomialCarrier) := by
            obtain ⟨a, ha⟩ := (hAddValuation_18 _).1 hIdealIdentity_66
            rw [ha, Subalgebra.coe_mul, AddValuation.map_mul]
            exact lt_of_lt_of_le hValuationEqZeroLtIff_4 (le_add_of_nonneg_right (hAn a))
          rw [AddValuation.map_mul]
          exact add_nonneg (hAn c) (hN v π' hvImpl hNMembership)
        · have hv0Impl : v (π : FractionRingMvPolynomialCarrier) = 0 := le_antisymm (not_lt.1 hValuationEqZeroLtIff_4) (hAn π)
          have h1 := IsogenyEstimates.G.ExistsLeastOfBddMapLtSumTheory.valueNonneg_111 v A (fun x hx => hAn ⟨x, hx⟩) hIsIntegralEqBy_22
          rw [he, Subalgebra.coe_mul, Subalgebra.coe_pow, mul_assoc, AddValuation.map_mul,
            AddValuation.map_pow, hv0Impl, smul_zero, zero_add] at h1
          exact h1)
      subst hA
      exact h
    have hstar : aeval ((c : FractionRingMvPolynomialCarrier) * φ) ((P.map ι).scaleRoots c) = 0 := by
      rw [aeval_def] at hφ ⊢
      exact scaleRoots_eval₂_eq_zero (algebraMap A FractionRingMvPolynomialCarrier) hφ
    obtain ⟨q, hq⟩ := minpoly.isIntegrallyClosed_dvd hθ hstar
    have hm0 : minpoly A ((c : FractionRingMvPolynomialCarrier) * φ) ≠ 0 := minpoly.ne_zero hθ
    have hMinpolyIdentity_6 : 0 < (minpoly A ((c : FractionRingMvPolynomialCarrier) * φ)).natDegree := minpoly.natDegree_pos hθ
    have hMinpolyIdentity_25 : (minpoly A ((c : FractionRingMvPolynomialCarrier) * φ)).Monic := minpoly.monic hθ
    have hq0Impl : q ≠ 0 := by
      rintro rfl
      rw [mul_zero] at hq
      have := natDegree_scaleRoots (P.map ι) c
      rw [hq, natDegree_zero, mulRingNorm] at this
      omega
    have hsum : (minpoly A ((c : FractionRingMvPolynomialCarrier) * φ)).natDegree + q.natDegree = P.natDegree := by
      rw [← natDegree_mul hm0 hq0Impl, ← hq, natDegree_scaleRoots, mulRingNorm]
    have hcomp : ((P.map ι).scaleRoots c).comp (C c * X) = C (c ^ P.natDegree) * P.map ι := by
      ext n
      rw [coeffIdentity_310, coeff_scaleRoots, coeff_C_mul, mulRingNorm]
      by_cases hn : n ≤ P.natDegree
      · rw [mul_assoc, ← pow_add, Nat.sub_add_cancel hn, mul_comm]
      · have : (P.map ι).coeff n = 0 := coeff_eq_zero_of_natDegree_lt (by rw [mulRingNorm]; omega)
        simp [this]
    have hfac : C (c ^ P.natDegree) * P.map ι =
        (minpoly A ((c : FractionRingMvPolynomialCarrier) * φ)).comp (C c * X) * q.comp (C c * X) := by
      rw [← hcomp, hq, mul_comp]
    have hNatDegreeEqNatDegreeCMulX : (C c * X : A[X]).natDegree = 1 := natDegree_C_mul_X c hc0
    obtain ⟨d1, hHcoordEach, hd1Impl, M, hM⟩ := hMulDistinct_20 ((minpoly A ((c : FractionRingMvPolynomialCarrier) * φ)).comp (C c * X))
    obtain ⟨d2, hAddValuation_21, hd2Impl, Q, hQ⟩ := hMulDistinct_20 (q.comp (C c * X))
    obtain ⟨d3, hHlift_21, hD3EqAdd, ch, hch⟩ := hlift c
    have heq : C (ch ^ P.natDegree * d1 * d2) * P = C (d3 ^ P.natDegree) * M * Q := by
      apply Polynomial.map_injective ι hι
      have e1 : (C (ch ^ P.natDegree * d1 * d2) * P).map ι =
          C (ι d3 ^ P.natDegree) * C (ι d1) * C (ι d2) * (C (c ^ P.natDegree) * P.map ι) := by
        rw [Polynomial.map_mul, Polynomial.map_C]
        simp only [map_mul, map_pow, hch, mul_pow, C_mul, C_pow]; ring
      have e2 : (C (d3 ^ P.natDegree) * M * Q).map ι = C (ι d3 ^ P.natDegree) *
          (C (ι d1) * (minpoly A ((c : FractionRingMvPolynomialCarrier) * φ)).comp (C c * X)) *
          (C (ι d2) * q.comp (C c * X)) := by
        rw [Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_C, map_pow, hM, hQ]
      rw [e1, e2, hfac]; ring
    have hPp : Prime P := hP.prime
    have hNatDegreeEqMinpoly : M.natDegree = (minpoly A ((c : FractionRingMvPolynomialCarrier) * φ)).natDegree := by
      rw [← natDegree_map_eq_of_injective hι M, hM, natDegree_C_mul (hAlgebraMapNeRoot d1 hd1Impl),
        natDegree_comp, hNatDegreeEqNatDegreeCMulX, mul_one]
    have hDegreeEqWithBot : Q.natDegree = q.natDegree := by
      rw [← natDegree_map_eq_of_injective hι Q, hQ, natDegree_C_mul (hAlgebraMapNeRoot d2 hd2Impl),
        natDegree_comp, hNatDegreeEqNatDegreeCMulX, mul_one]
    have hdvd : P ∣ C (d3 ^ P.natDegree) * M * Q := ⟨C (ch ^ P.natDegree * d1 * d2), by
      rw [← heq]; ring⟩
    have hPolynomialIntegral : q.natDegree = 0 := by
      rcases hPp.dvd_or_dvd hdvd with h | h
      · rcases hPp.dvd_or_dvd h with h' | h'
        · have := natDegree_le_of_dvd h' (C_ne_zero.2 (pow_ne_zero _ hD3EqAdd))
          rw [natDegree_C] at this; omega
        · have hM0Impl : M ≠ 0 := by
            rintro rfl; rw [natDegree_zero] at hNatDegreeEqMinpoly; omega
          have := natDegree_le_of_dvd h' hM0Impl
          omega
      · have hAevalGtElim : Q ≠ 0 := by
          intro h0
          have h5 := congrArg (fun f => (f.map ι).coeff q.natDegree) h0
          simp only [hQ, Polynomial.map_zero, coeff_zero, coeff_C_mul, coeffIdentity_310] at h5
          exact mul_ne_zero (hAlgebraMapNeRoot d2 hd2Impl)
            (mul_ne_zero (leadingCoeff_ne_zero.2 hq0Impl) (pow_ne_zero _ hc0)) h5
        have := natDegree_le_of_dvd h hAevalGtElim
        omega
    have hqCImpl : q.coeff 0 = ι P.leadingCoeff := by
      have hlc := congrArg leadingCoeff hq
      rw [leadingCoeff_scaleRoots, hLeadingCoeffIdentity, eq_C_of_natDegree_eq_zero hPolynomialIntegral, leadingCoeff_mul,
        hMinpolyIdentity_25.leadingCoeff, one_mul, leadingCoeff_C] at hlc
      exact hlc.symm
    have hIdealIdentity_26 : ∀ n, ι (P.coeff n) ∈ 𝔭 := by
      intro n
      have h1 := congrArg (fun f => f.coeff n) hq
      simp only [coeff_scaleRoots] at h1
      rw [eq_C_of_natDegree_eq_zero hPolynomialIntegral, coeff_mul_C, hqCImpl, coeff_map] at h1
      have h2 : ι (P.coeff n) * c ^ ((P.map ι).natDegree - n) ∈ 𝔭 := by
        rw [h1]; exact Ideal.mul_mem_left _ _ hLeadingCoeffEqIdeal
      rcases hWeightedHomogeneousComponent.isPrime.mem_or_mem h2 with h3 | h3
      · exact h3
      · exact absurd (hWeightedHomogeneousComponent.isPrime.mem_of_pow_mem _ h3) hAddValuation_17
    obtain ⟨mulLePow, hAckBoundHlift, distInProof_14, ackBound_4, kInProof⟩ := hlift π
    have hAckBoundEqMvPolynomial : ackBound_4 ≠ 0 := by
      rintro rfl
      rw [map_zero] at kInProof
      exact mul_ne_zero (hAlgebraMapNeRoot mulLePow distInProof_14) hValueNeZero kInProof.symm
    have hAckBoundEqIdeal : ι ackBound_4 ∈ 𝔭 := by rw [kInProof]; exact Ideal.mul_mem_left _ _ hDvdRflIdentity_4
    have hPrimeEqBy_3 : ∀ x : ValuationSubringOverCondition, x ≠ 0 → ι x ∈ 𝔭 → ∃ ρ : ValuationSubringOverCondition, Prime ρ ∧ ρ ∣ x ∧ ι ρ ∈ 𝔭 := by
      intro x
      induction x using UniqueFactorizationMonoid.induction_on_prime with
      | h₁ => intro h; exact absurd rfl h
      | h₂ x hx =>
        intro _ hmem
        exact absurd (Ideal.eq_top_of_isUnit_mem _ hmem (hx.map ι)) hWeightedHomogeneousComponent.ne_top
      | h₃ a p ha hp ih =>
        intro _ hmem
        rw [map_mul] at hmem
        rcases hWeightedHomogeneousComponent.isPrime.mem_or_mem hmem with h | h
        · exact ⟨p, hp, dvd_mul_right p a, h⟩
        · obtain ⟨ρ, hρ, hTsupportEqBallSubsetBall, hAddValuation_30⟩ := ih ha h
          exact ⟨ρ, hρ, dvd_mul_of_dvd_right hTsupportEqBallSubsetBall p, hAddValuation_30⟩
    obtain ⟨ρ, hρ, hAckBound_12, hAddValuation_30⟩ := hPrimeEqBy_3 ackBound_4 hAckBoundEqMvPolynomial hAckBoundEqIdeal
    have hCoeffEqBy_22 : ∀ n, ρ ∣ P.coeff n := by
      intro n
      obtain ⟨a, ha⟩ := (hAddValuation_18 _).1 (hIdealIdentity_26 n)
      obtain ⟨totalDegreeIffEval, hHlift_13, hdn, bddSigmaLe, hxn⟩ := hlift a
      have h1 : mulLePow * totalDegreeIffEval * P.coeff n = ackBound_4 * bddSigmaLe := by
        apply hι
        rw [map_mul, map_mul, map_mul, ha, kInProof, hxn]; ring
      have h2 : ρ ∣ (mulLePow * totalDegreeIffEval) * P.coeff n := h1 ▸ dvd_mul_of_dvd_left hAckBound_12 bddSigmaLe
      rcases hρ.dvd_or_dvd h2 with h3 | h3
      · exfalso
        obtain ⟨y, hy⟩ := h3
        apply hAddValuation_16 (mulLePow * totalDegreeIffEval) (Z.mul_mem hAckBoundHlift hHlift_13) (mul_ne_zero distInProof_14 hdn)
        rw [hy, map_mul]
        exact Ideal.mul_mem_right _ _ hAddValuation_30
      · exact h3
    obtain ⟨r, hr⟩ := (C_dvd_iff_dvd_coeff ρ P).2 hCoeffEqBy_22
    rcases hP.isUnit_or_isUnit hr with h | h
    · exact hρ.not_isUnit (Polynomial.isUnit_C.1 h)
    · have h1 := natDegree_eq_zero_of_isUnit h
      have h2 : P.natDegree = 0 := by
        rw [hr, natDegree_C_mul hρ.ne_zero, h1]
      omega
  obtain ⟨u, w, huw⟩ := key
  obtain ⟨du, hHlift_19, hdu, mulEqOneCommIsNilpotent, hxu⟩ := hlift u
  obtain ⟨mulIdentity_9, hMulIdentityCardSubmodule, hDistBound_9, cardSubmodule, hxw⟩ := hlift w
  refine ⟨mulEqOneCommIsNilpotent * mulIdentity_9, cardSubmodule * du, du * mulIdentity_9, Z.mul_mem hHlift_19 hMulIdentityCardSubmodule, mul_ne_zero hdu hDistBound_9, ?_⟩
  apply hι
  simp only [map_add, map_mul, hxu, hxw]
  linear_combination (ι du * ι mulIdentity_9) * huw

end IsogenyEstimates.X.AddValuationMaxSynthPendingDepthTheory
