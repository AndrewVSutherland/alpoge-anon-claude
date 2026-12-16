module
public import P.SerreUniformityBounds.NonarchimedeanTorsion.CorollariesCondition4

@[expose] public section

namespace Corollaries

open IsDedekindDomain PowerSeries

private theorem mvPolynomialIdentity_7 {σ A A' : Type} [CommRing A] [CommRing A'] [Algebra ℤ A]
    [Algebra ℤ A'] (f : A →+* A') (g : σ → A) (F : MvPolynomial σ ℤ) :
    f (MvPolynomial.aeval g F) = MvPolynomial.aeval (f ∘ g) F := by
  induction F using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

private theorem aevalMemIdeal_3 {σ A : Type} [CommRing A] [Algebra ℤ A] (I : Ideal A) (g g' : σ → A)
    (h : ∀ i, g i - g' i ∈ I) (F : MvPolynomial σ ℤ) :
    MvPolynomial.aeval g F - MvPolynomial.aeval g' F ∈ I := by
  rw [← Ideal.Quotient.eq, mvPolynomialIdentity_7, mvPolynomialIdentity_7]
  have hg : (Ideal.Quotient.mk I) ∘ g = (Ideal.Quotient.mk I) ∘ g' :=
    funext fun i => Ideal.Quotient.eq.mpr (h i)
  rw [hg]

private theorem mvPolynomialEqB {σ : Type} {B : MvPolynomial σ ℚ}
    (hB : ∀ m, ∃ z : ℤ, B.coeff m = z) :
    ∃ F : MvPolynomial σ ℤ, MvPolynomial.map (Int.castRingHom ℚ) F = B := by
  classical
  choose z hz using hB
  refine ⟨∑ m ∈ B.support, MvPolynomial.monomial m (z m), ?_⟩
  ext m
  simp only [MvPolynomial.coeff_map, MvPolynomial.coeff_sum]
  by_cases hm : m ∈ B.support
  · rw [Finset.sum_eq_single m (fun b _ hb => by simp [MvPolynomial.coeff_monomial, hb])
      (fun h => absurd hm h)]
    simp [hz]
  · rw [Finset.sum_eq_zero (fun b hb => by
      simp only [MvPolynomial.coeff_monomial]
      exact ite_eq_right_iff.mpr fun h => absurd (h ▸ hb) hm)]
    simp [MvPolynomial.notMem_support_iff.mp hm]

private theorem powerSeriesDvdG {A : Type} [CommRing A] (O : Subring A) (M : ℕ) (G : O⟦X⟧)
    (h : (PowerSeries.X : A⟦X⟧) ^ M ∣ PowerSeries.map O.subtype G) :
    (PowerSeries.X : O⟦X⟧) ^ M ∣ G := by
  rw [PowerSeries.X_pow_dvd_iff] at h ⊢
  intro m hm
  have := h m hm
  rw [PowerSeries.coeff_map] at this
  exact Subtype.val_injective (by simpa using this)

theorem impHcast : NumberFieldHeightOneSpectrum_63 := by
  intro L _ _ w B H M j₀ φ x y hB hdvd hφ hx hy
  obtain ⟨F, rfl⟩ := mvPolynomialEqB (fun m => (hB m).imp fun z hz => hz.1)
  have hcast : ∀ (A : Type) [CommRing A] [Algebra ℚ A] (g : Fin 2 → A),
      MvPolynomial.aeval g (MvPolynomial.map (Int.castRingHom ℚ) F) =
        MvPolynomial.aeval g F := by
    intro A _ _ g
    rw [← algebraMap_int_eq, MvPolynomial.aeval_map_algebraMap]
  rw [hcast] at hdvd ⊢
  set v := w.valuation L
  set O := v.integer
  set t := x - j₀
  have hOMembership_3 : t ∈ O := le_of_lt hx
  let evalAtomInProof : O := ⟨t, hOMembership_3⟩
  let powerSeriesCoeff_15 : O⟦X⟧ := PowerSeries.mk fun n => ⟨PowerSeries.coeff n φ, hφ n⟩
  have hPowerSeriesIdentity_5 : PowerSeries.map O.subtype powerSeriesCoeff_15 = φ := by
    ext n
    simp [powerSeriesCoeff_15]
  set P := PowerSeries.trunc M powerSeriesCoeff_15 with hP
  have hEvalGtElim : (PowerSeries.trunc M φ).eval t = O.subtype (P.eval evalAtomInProof) := by
    rw [← hPowerSeriesIdentity_5, PowerSeries.trunc_map, Polynomial.eval_map, ← hP]
    exact Polynomial.eval₂_at_apply O.subtype evalAtomInProof
  obtain ⟨c, hc1, hc⟩ : ∃ c : L, v c ≤ 1 ∧ y - j₀ - (PowerSeries.trunc M φ).eval t = t ^ M * c := by
    by_cases ht0Impl : t ^ M = 0
    · have h0 := hy M
      rw [← map_pow, ht0Impl, map_zero, le_zero_iff, _root_.map_eq_zero] at h0
      exact ⟨0, by simp, by simp [h0]⟩
    · refine ⟨(y - j₀ - (PowerSeries.trunc M φ).eval t) / t ^ M, ?_, by field_simp⟩
      have hpos : 0 < v t ^ M := by
        rw [← map_pow]
        exact (Valuation.pos_iff v).mpr ht0Impl
      rw [map_div₀, map_pow, div_le_one₀ hpos]
      exact hy M
  let isAdicCompleteSpan : O := ⟨c, hc1⟩
  let hOMembership_6 : O := (j₀ : O)
  let hXMemValuationSubring : O := hOMembership_6 + evalAtomInProof
  let derivationGtGt : O := hOMembership_6 + P.eval evalAtomInProof + evalAtomInProof ^ M * isAdicCompleteSpan
  have hxO : (hXMemValuationSubring : L) = x := by simp [hXMemValuationSubring, hOMembership_6, evalAtomInProof, t]
  have hyO : (derivationGtGt : L) = y := by
    have e1 : (derivationGtGt : L) = (j₀ : L) + O.subtype (P.eval evalAtomInProof) + t ^ M * c := by
      simp [derivationGtGt, hOMembership_6, isAdicCompleteSpan, evalAtomInProof]
    rw [e1, ← hEvalGtElim]
    linear_combination -hc
  have hvalImpl : MvPolynomial.aeval ![x, y] F = O.subtype (MvPolynomial.aeval ![hXMemValuationSubring, derivationGtGt] F) := by
    rw [mvPolynomialIdentity_7]
    congr 1
    ext i
    fin_cases i
    · simp [hxO]
    · simp [hyO]
  set I : Ideal O := Ideal.span {evalAtomInProof ^ M}
  have h1 : MvPolynomial.aeval ![hXMemValuationSubring, derivationGtGt] F - MvPolynomial.aeval ![hXMemValuationSubring, hOMembership_6 + P.eval evalAtomInProof] F ∈ I := by
    apply aevalMemIdeal_3
    intro i
    fin_cases i
    · change hXMemValuationSubring - hXMemValuationSubring ∈ I
      rw [sub_self]
      exact I.zero_mem
    · change derivationGtGt - (hOMembership_6 + P.eval evalAtomInProof) ∈ I
      rw [add_sub_cancel_left]
      exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)
  have h2 : MvPolynomial.aeval ![hXMemValuationSubring, hOMembership_6 + P.eval evalAtomInProof] F ∈ I := by
    let g : Fin 2 → Polynomial O := ![Polynomial.C hOMembership_6 + Polynomial.X, Polynomial.C hOMembership_6 + P]
    let powerSeries_61 : Fin 2 → O⟦X⟧ := ![PowerSeries.C hOMembership_6 + PowerSeries.X, PowerSeries.C hOMembership_6 + powerSeriesCoeff_15]
    have hG : (PowerSeries.X : O⟦X⟧) ^ M ∣ MvPolynomial.aeval powerSeries_61 F := by
      apply powerSeriesDvdG
      have hmapImpl : (PowerSeries.map O.subtype) ∘ powerSeries_61 =
          ![PowerSeries.C (j₀ : L) + PowerSeries.X, PowerSeries.C (j₀ : L) + φ] := by
        ext i : 1
        fin_cases i
        · simp [powerSeries_61, hOMembership_6]
        · simp [powerSeries_61, hOMembership_6, hPowerSeriesIdentity_5]
      rw [mvPolynomialIdentity_7 (PowerSeries.map O.subtype), hmapImpl]
      convert hdvd using 3 <;>
      exact Algebra.algebra_ext _ _ fun r => (eq_intCast _ r).trans (eq_intCast _ r).symm
    have hAevalIdentity_13 : (PowerSeries.X : O⟦X⟧) ^ M ∣ (P : O⟦X⟧) - powerSeriesCoeff_15 := by
      rw [PowerSeries.X_pow_dvd_iff]
      intro m hm
      rw [map_sub, PowerSeries.coeff_coe_trunc_of_lt hm, sub_self]
    have hsub := aevalMemIdeal_3 (Ideal.span {(PowerSeries.X : O⟦X⟧) ^ M})
      (Polynomial.coeToPowerSeries.ringHom ∘ g) powerSeries_61 (by
        intro i
        rw [Ideal.mem_span_singleton]
        fin_cases i
        · simp [g, powerSeries_61]
        · simpa [g, powerSeries_61] using hAevalIdentity_13) F
    rw [← mvPolynomialIdentity_7, Ideal.mem_span_singleton] at hsub
    have hR : (PowerSeries.X : O⟦X⟧) ^ M ∣ ((MvPolynomial.aeval g F : Polynomial O) : O⟦X⟧) := by
      have := dvd_add hsub hG
      rwa [sub_add_cancel, Polynomial.coeToPowerSeries.ringHom_apply] at this
    obtain ⟨R', hR'⟩ : (Polynomial.X : Polynomial O) ^ M ∣ MvPolynomial.aeval g F := by
      rw [Polynomial.X_pow_dvd_iff]
      intro d hd
      rw [PowerSeries.X_pow_dvd_iff] at hR
      simpa [Polynomial.coeff_coe] using hR d hd
    have logHeightLeFinrank : Polynomial.eval evalAtomInProof (MvPolynomial.aeval g F) =
        MvPolynomial.aeval ![hXMemValuationSubring, hOMembership_6 + P.eval evalAtomInProof] F := by
      rw [← Polynomial.coe_evalRingHom, mvPolynomialIdentity_7 (Polynomial.evalRingHom evalAtomInProof)]
      congr 1
      ext i : 1
      fin_cases i
      · simp [g, hXMemValuationSubring, add_comm]
      · simp [g]
    rw [← logHeightLeFinrank, hR', Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X]
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_singleton _))
  have h3 : MvPolynomial.aeval ![hXMemValuationSubring, derivationGtGt] F ∈ I := by
    simpa using I.add_mem h1 h2
  obtain ⟨d, hd⟩ := Ideal.mem_span_singleton'.mp h3
  rw [hvalImpl, ← hd, map_mul, map_mul, map_pow, map_pow]
  exact mul_le_of_le_one_left' (show v (d : L) ≤ 1 from d.2)

end Corollaries
