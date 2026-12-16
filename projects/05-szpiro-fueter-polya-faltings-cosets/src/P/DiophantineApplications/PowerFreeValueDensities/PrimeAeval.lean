module
public import P.DiophantineApplications.PowerFreeValueDensities.CorollariesUpdateConditionCondition2

public section

noncomputable section

namespace Corollaries.PowerFreeValues

open Polynomial NumberField IsDedekindDomain Module IntermediateField

private theorem isMaximalBound {K : Type} [Field K] [NumberField K]
    {I : Ideal (𝓞 K)} {p : ℕ} (hp : p.Prime) (hI : Ideal.absNorm I ≠ 0)
    (hdvd : p ∣ Ideal.absNorm I) :
    ∃ M : Ideal (𝓞 K), M.IsMaximal ∧ I ≤ M ∧ (p : 𝓞 K) ∈ M := by
  by_contra hNeInProof
  push Not at hNeInProof
  have htop : I ⊔ Ideal.span {(p : 𝓞 K)} = ⊤ := by
    by_contra h
    obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal _ h
    exact hNeInProof M hM (le_sup_left.trans hle)
      (hle (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)))
  have h1 : (1 : 𝓞 K) ∈ I ⊔ Ideal.span {(p : 𝓞 K)} := by rw [htop]; exact Submodule.mem_top
  obtain ⟨i, hi, t, ht, hitImpl⟩ := Submodule.mem_sup.mp h1
  obtain ⟨s, rfl⟩ := Ideal.mem_span_singleton'.mp ht
  rw [Ideal.absNorm_apply, Submodule.cardQuot_apply] at hI hdvd
  have : Finite (𝓞 K ⧸ I) := Nat.finite_of_card_ne_zero hI
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨x, hx⟩ := exists_prime_addOrderOf_dvd_card' p hdvd
  have hpx : (p : 𝓞 K ⧸ I) * x = 0 := by
    rw [← nsmul_eq_mul, ← hx, addOrderOf_nsmul_eq_zero]
  have hunit : Ideal.Quotient.mk I s * (p : 𝓞 K ⧸ I) = 1 := by
    have hi0Impl : Ideal.Quotient.mk I i = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hi
    rw [← map_natCast (Ideal.Quotient.mk I), ← map_mul, ← map_one (Ideal.Quotient.mk I), ← hitImpl,
      map_add, hi0Impl, zero_add]
  have hx0 : x = 0 := by
    calc x = Ideal.Quotient.mk I s * (p : 𝓞 K ⧸ I) * x := by rw [hunit, one_mul]
      _ = 0 := by rw [mul_assoc, hpx, mul_zero]
  rw [hx0, addOrderOf_zero] at hx
  exact hp.one_lt.ne hx

private theorem asIdealNotMem {K : Type} [Field K] [NumberField K]
    (w : HeightOneSpectrum (𝓞 K)) {p : ℕ} (hp : p.Prime) (hAevalEqPow : (p : 𝓞 K) ∈ w.asIdeal) {c : ℤ}
    (hc : ¬ (p : ℤ) ∣ c) : (c : 𝓞 K) ∉ w.asIdeal := by
  intro algebraMapInProof_149
  obtain ⟨a, b, hab⟩ :=
    (Irreducible.coprime_iff_not_dvd (Nat.prime_iff_prime_int.mp hp).irreducible).mpr hc
  apply w.isPrime.ne_top
  rw [Ideal.eq_top_iff_one]
  have hmem : ((a * p + b * c : ℤ) : 𝓞 K) ∈ w.asIdeal := by
    push_cast
    exact w.asIdeal.add_mem (w.asIdeal.mul_mem_left _ hAevalEqPow) (w.asIdeal.mul_mem_left _ algebraMapInProof_149)
  rwa [hab, Int.cast_one] at hmem

private theorem padicValRatPos {p : ℕ} [Fact p.Prime] (s : Multiset ℚ)
    (hs : ∀ x ∈ s, x ≠ 0) (hpos : 0 < padicValRat p s.prod) :
    ∃ x ∈ s, 0 < padicValRat p x := by
  induction s using Multiset.induction_on with
  | empty => simp at hpos
  | cons a s ih =>
    have hs' : ∀ x ∈ s, x ≠ 0 := fun x hx => hs x (Multiset.mem_cons_of_mem hx)
    rw [Multiset.prod_cons, padicValRat.mul (hs a (by simp))
      (Multiset.prod_ne_zero fun h => hs' 0 h rfl)] at hpos
    by_cases ha : 0 < padicValRat p a
    · exact ⟨a, by simp, ha⟩
    · obtain ⟨x, hx, hx'⟩ := ih hs' (by omega)
      exact ⟨x, Multiset.mem_cons_of_mem hx, hx'⟩

private theorem monicNePadicValRat (f : ℤ[X]) (m : ℤ) (p : ℕ) (hp : p.Prime)
    (hlc : ¬ (p : ℤ) ∣ f.leadingCoeff) (hdvd : (p : ℤ) ∣ f.eval m) (hNeInProof : f.eval m ≠ 0) :
    ∃ g : ℚ[X], g.Monic ∧ Irreducible g ∧ g ∣ f.map (Int.castRingHom ℚ) ∧
      g.eval (m : ℚ) ≠ 0 ∧ 0 < padicValRat p (g.eval (m : ℚ)) := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  set F := f.map (Int.castRingHom ℚ) with hF
  have rEqZero : f ≠ 0 := by rintro rfl; simp at hNeInProof
  have hF0 : F ≠ 0 := (Polynomial.map_ne_zero_iff (RingHom.injective_int _)).mpr rEqZero
  have monicInProof_34 : F.eval (m : ℚ) = ((f.eval m : ℤ) : ℚ) := by
    rw [hF, eval_intCast_map]; rfl
  obtain ⟨u, hu⟩ := UniqueFactorizationMonoid.prod_normalizedFactors hF0
  set S := UniqueFactorizationMonoid.normalizedFactors F
  have hruImpl : (u : ℚ[X]) = C ((u : ℚ[X]).coeff 0) :=
    eq_C_of_natDegree_eq_zero (natDegree_eq_zero_of_isUnit u.isUnit)
  have hmonImpl : S.prod.Monic := by
    simpa using monic_multiset_prod_of_monic S id fun g (hg : g ∈ S) => by
      rw [id, ← UniqueFactorizationMonoid.normalize_normalized_factor g hg]
      exact monic_normalize (UniqueFactorizationMonoid.ne_zero_of_mem_normalizedFactors hg)
  have hCoeffEqLeadingCoeff : (u : ℚ[X]).coeff 0 = (f.leadingCoeff : ℚ) := by
    have h := congrArg leadingCoeff hu
    rw [hruImpl, leadingCoeff_mul, hmonImpl.leadingCoeff, one_mul, leadingCoeff_C, hF,
      leadingCoeff_map_of_injective (RingHom.injective_int _)] at h
    simpa using h
  have heval : ((f.eval m : ℤ) : ℚ) = (S.map (eval (m : ℚ))).prod * f.leadingCoeff := by
    rw [← monicInProof_34, ← hu, hruImpl, eval_mul, eval_C, eval_multiset_prod, hCoeffEqLeadingCoeff]
  have hLeadingCoeffNeLeadingCoeffNeZero : (f.leadingCoeff : ℚ) ≠ 0 := by
    exact_mod_cast leadingCoeff_ne_zero.mpr rEqZero
  have hGenNeMulNeZero : (S.map (eval (m : ℚ))).prod ≠ 0 := by
    intro h
    apply hNeInProof
    exact_mod_cast (show ((f.eval m : ℤ) : ℚ) = 0 by rw [heval, h, zero_mul])
  have hvf : 0 < padicValRat p ((f.eval m : ℤ) : ℚ) := by
    rw [padicValRat.of_int]
    have := (padicValInt_dvd_iff (p := p) 1 (f.eval m)).mp (by simpa using hdvd)
    rcases this with h | h
    · exact absurd h hNeInProof
    · exact_mod_cast h
  have hvc : padicValRat p (f.leadingCoeff : ℚ) = 0 := by
    rw [padicValRat.of_int, padicValInt.eq_zero_of_not_dvd hlc]; rfl
  rw [heval, padicValRat.mul hGenNeMulNeZero hLeadingCoeffNeLeadingCoeffNeZero, hvc, add_zero] at hvf
  obtain ⟨x, hx, hxpos⟩ := padicValRatPos _
    (fun x hx h => hGenNeMulNeZero (Multiset.prod_eq_zero (h ▸ hx))) hvf
  obtain ⟨g, hgSImpl, rfl⟩ := Multiset.mem_map.mp hx
  refine ⟨g, ?_, UniqueFactorizationMonoid.irreducible_of_normalized_factor g hgSImpl,
    UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hgSImpl,
    fun h => hGenNeMulNeZero (Multiset.prod_eq_zero (h ▸ hx)), hxpos⟩
  rw [← UniqueFactorizationMonoid.normalize_normalized_factor g hgSImpl]
  exact monic_normalize (UniqueFactorizationMonoid.ne_zero_of_mem_normalizedFactors hgSImpl)

private theorem normEqNatDegree {K : Type} [Field K] [NumberField K] (g : ℚ[X])
    (hg : g.Monic) (hirr : Irreducible g) (α : K) (hα : aeval α g = 0) (m : ℤ) :
    Algebra.norm ℚ (α - m) =
      ((-1) ^ g.natDegree * g.eval (m : ℚ)) ^ finrank ℚ⟮α - (m : K)⟯ K := by
  have hint : IsIntegral ℚ (α - m) := Algebra.IsIntegral.isIntegral _
  have hminImpl : minpoly ℚ α = g := (minpoly.eq_of_irreducible_of_monic hirr hα hg).symm
  have hsub : minpoly ℚ (α - m) = g.comp (X + C (m : ℚ)) := by
    rw [← hminImpl, ← minpoly.sub_algebraMap, map_intCast]
  rw [Algebra.norm_eq_norm_adjoin, ← adjoin.powerBasis_gen hint,
    Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly, adjoin.powerBasis_gen hint, minpoly_gen,
    adjoin.powerBasis_dim, hsub, coeff_zero_eq_eval_zero, eval_comp, natDegree_comp,
    natDegree_X_add_C, mul_one]
  simp

theorem primeAeval : PrimeLeadingCoeffCondition := by
  intro f m p hp hlc hdvd hNeInProof
  obtain ⟨g, hmonImpl, hirr, hgf, hg0, hGPos⟩ := monicNePadicValRat f m p hp hlc hdvd hNeInProof
  refine ⟨g, hmonImpl, hirr, hgf, fun K _ _ α hα => ?_⟩
  have : Fact p.Prime := ⟨hp⟩
  have hfα : aeval α f = 0 := by
    obtain ⟨h, hh⟩ := hgf
    have h0 : aeval α (f.map (Int.castRingHom ℚ)) = 0 := by rw [hh, map_mul, hα, zero_mul]
    rwa [← algebraMap_int_eq, aeval_map_algebraMap] at h0
  have hβ : IsIntegral ℤ ((f.leadingCoeff : K) * (α - m)) := by
    have h1 := isIntegral_leadingCoeff_smul f α hfα
    have h2 : IsIntegral ℤ (algebraMap ℤ K (f.leadingCoeff * m)) := isIntegral_algebraMap
    convert h1.sub h2 using 1
    simp [zsmul_eq_mul, mul_sub]
  set β : 𝓞 K := ⟨_, hβ⟩ with hAddIdentity_9
  set e := finrank ℚ⟮α - (m : K)⟯ K
  have he : 0 < e := finrank_pos
  have hnorm : (Algebra.norm ℤ β : ℚ) =
      (f.leadingCoeff : ℚ) ^ finrank ℚ K * ((-1) ^ g.natDegree * g.eval (m : ℚ)) ^ e := by
    rw [Algebra.coe_norm_int]
    change Algebra.norm ℚ ((f.leadingCoeff : K) * (α - m)) = _
    rw [      show (f.leadingCoeff : K) = algebraMap ℚ K (f.leadingCoeff : ℚ) by simp, map_mul,
      Algebra.norm_algebraMap, normEqNatDegree g hmonImpl hirr α hα m]
  have hLtInProof_10 : padicValRat p ((-1) ^ g.natDegree * g.eval (m : ℚ)) =
      padicValRat p (g.eval (m : ℚ)) := by
    rcases neg_one_pow_eq_or ℚ g.natDegree with h | h <;> simp [h, padicValRat.neg]
  have hLeadingCoeffNeLeadingCoeffNeZero : (f.leadingCoeff : ℚ) ≠ 0 := by
    have rEqZero : f ≠ 0 := by rintro rfl; simp at hNeInProof
    exact_mod_cast leadingCoeff_ne_zero.mpr rEqZero
  have hNatDegreeNeMulNeZero : (-1) ^ g.natDegree * g.eval (m : ℚ) ≠ 0 := mul_ne_zero (by simp) hg0
  have hvc : padicValRat p (f.leadingCoeff : ℚ) = 0 := by
    rw [padicValRat.of_int, padicValInt.eq_zero_of_not_dvd hlc]; rfl
  have hNMembership : 0 < padicValRat p (Algebra.norm ℤ β : ℚ) := by
    rw [hnorm, padicValRat.mul (pow_ne_zero _ hLeadingCoeffNeLeadingCoeffNeZero) (pow_ne_zero _ hNatDegreeNeMulNeZero), padicValRat.pow,
      padicValRat.pow, hvc, hLtInProof_10, mul_zero, zero_add]
    exact mul_pos (by exact_mod_cast he) hGPos
  have inlInr : Algebra.norm ℤ β ≠ 0 := by
    intro h; rw [h, Int.cast_zero, padicValRat.zero] at hNMembership; exact lt_irrefl _ hNMembership
  have coprimeCard : (p : ℤ) ∣ Algebra.norm ℤ β := by
    rw [padicValRat.of_int] at hNMembership
    have h := (padicValInt_dvd_iff (p := p) 1 (Algebra.norm ℤ β)).mpr (Or.inr (by omega))
    simpa using h
  obtain ⟨M, hM, hIntermediateFieldIdentity_8, hPDvdM⟩ := isMaximalBound (I := Ideal.span {β}) hp
    (by rw [Ideal.absNorm_span_singleton]; exact Int.natAbs_ne_zero.mpr inlInr)
    (by rw [Ideal.absNorm_span_singleton]; exact Int.natCast_dvd.mp coprimeCard)
  have hMNeBot : M ≠ ⊥ := by
    intro h
    rw [h, Ideal.mem_bot] at hPDvdM
    exact hp.ne_zero (by exact_mod_cast hPDvdM)
  let w : HeightOneSpectrum (𝓞 K) := ⟨M, hM.isPrime, hMNeBot⟩
  refine ⟨w, hPDvdM, ?_⟩
  have hcvImpl : w.valuation K (f.leadingCoeff : K) = 1 := by
    rw [← map_intCast (algebraMap (𝓞 K) K)]
    exact (w.valuation_eq_one_iff_notMem (K := K)).mpr
      (asIdealNotMem w hp hPDvdM hlc)
  have hWittVectorEqEval := (HeightOneSpectrum.valuation_lt_one_iff_mem w (K := K) β).mpr
    (hIntermediateFieldIdentity_8 (Ideal.mem_span_singleton_self β))
  change w.valuation K ((f.leadingCoeff : K) * (α - m)) < 1 at hWittVectorEqEval
  rw [map_mul, hcvImpl, one_mul] at hWittVectorEqEval
  exact hWittVectorEqEval

end Corollaries.PowerFreeValues
