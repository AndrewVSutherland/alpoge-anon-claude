module
public import P.DiophantineApplications.PolynomialValueRadicals.QualitativeNaturalAbcCondition

@[expose] public section

noncomputable section

namespace Corollaries

open NumberField IsDedekindDomain Real Module Polynomial AbcStatement

private lemma derivativeEqRootMultiplicity {P Q : ℂ[X]} (hQ : Q.Separable)
    (hP : derivative P ≠ 0) {z : ℂ} (hz : (Q.comp P).IsRoot z) :
    (derivative P).rootMultiplicity z = (Q.comp P).rootMultiplicity z - 1 := by
  set α := P.eval z
  have hα : Q.IsRoot α := by simpa [IsRoot, eval_comp, α] using hz
  set g₁ := Q /ₘ (X - C α)
  have hValueEqZero_29 : (X - C α) * g₁ = Q := mul_divByMonic_eq_iff_isRoot.mpr hα
  have hg₁ : g₁.eval α ≠ 0 := by
    intro h
    obtain ⟨q, hq⟩ := dvd_iff_isRoot.mpr h
    have hsq : (X - C α) * (X - C α) ∣ Q := ⟨q, by rw [← hValueEqZero_29, hq]; ring⟩
    exact not_isUnit_X_sub_C α (hQ.squarefree _ hsq)
  have hPα : derivative (P - C α) = derivative P := by simp
  have hSubNeDerivativeZero : P - C α ≠ 0 := fun h ↦ hP (by rw [← hPα, h, derivative_zero])
  have hIsRootIdentity : ¬ (g₁.comp P).IsRoot z := by simpa [IsRoot, eval_comp] using hg₁
  have hIsRootDistinct : g₁.comp P ≠ 0 := fun h ↦ hIsRootIdentity (by rw [h]; simp [IsRoot])
  have hF : Q.comp P = (P - C α) * g₁.comp P := by
    rw [← hValueEqZero_29, mul_comp, sub_comp, X_comp, C_comp]
  have oneLeExpExp : (P - C α).IsRoot z := by simp [IsRoot, α]
  rw [← hPα, derivative_rootMultiplicity_of_root oneLeExpExp, hF,
    rootMultiplicity_mul (mul_ne_zero hSubNeDerivativeZero hIsRootDistinct), rootMultiplicity_eq_zero hIsRootIdentity, add_zero]

theorem hcritAlgebraMap : NatDegreeSeparableCondition := by
  intro p g hp hg hcrit
  set φ := algebraMap ℚ ℂ
  have hp' : derivative p ≠ 0 := by
    intro h
    have := congrArg natDegree (eq_C_of_derivative_eq_zero h)
    rw [natDegree_C] at this
    omega
  have hF0 : g.comp p ≠ 0 := by
    rw [Ne, comp_eq_zero_iff, not_or, not_and]
    refine ⟨hg.ne_zero, fun _ h ↦ ?_⟩
    have := congrArg natDegree h
    rw [natDegree_C] at this
    omega
  set P := p.map φ
  set Q := g.map φ
  have hFinrankBoundEqMvPolynomial : (g.comp p).map φ = Q.comp P := Polynomial.map_comp _ _ _
  have hUnitIdentity : (derivative p).map φ = derivative P := (derivative_map _ _).symm
  have hIsRootEqBy_5 : ∀ z, (derivative P).IsRoot z → (Q.comp P).IsRoot z := by
    intro z hz
    have := hcrit z (by rwa [aeval_def, eval₂_eq_eval_map, hUnitIdentity])
    simpa [IsRoot, eval_comp, P, Q, φ, eval_map_algebraMap] using this
  have hP' : derivative P ≠ 0 := by rw [← hUnitIdentity]; exact Polynomial.map_ne_zero hp'
  have hQ : Q.Separable := hg.map
  have hPolynomialDistinct_6 : Q.comp P ≠ 0 := by rw [← hFinrankBoundEqMvPolynomial]; exact Polynomial.map_ne_zero hF0
  have key := fun z hz ↦ derivativeEqRootMultiplicity hQ hP' (z := z) hz
  have hdvd : derivative P ∣ Q.comp P := by
    classical
    rw [IsAlgClosed.dvd_iff_roots_le_roots hP' hPolynomialDistinct_6, Multiset.le_iff_count]
    intro z
    simp only [count_roots]
    by_cases hz : (derivative P).IsRoot z
    · rw [key z (hIsRootEqBy_5 z hz)]
      omega
    · rw [rootMultiplicity_eq_zero hz]
      omega
  obtain ⟨G, hG⟩ := (map_dvd_map' φ (x := derivative p) (y := g.comp p)).mp
    (by rw [hUnitIdentity, hFinrankBoundEqMvPolynomial]; exact hdvd)
  have hFG : Q.comp P = derivative P * G.map φ := by rw [← hFinrankBoundEqMvPolynomial, hG, Polynomial.map_mul, hUnitIdentity]
  have hG0Impl : G.map φ ≠ 0 := fun h ↦ hPolynomialDistinct_6 (by rw [hFG, h, mul_zero])
  have hmult : ∀ z, (G.map φ).rootMultiplicity z = if (Q.comp P).IsRoot z then 1 else 0 := by
    intro z
    have hm := rootMultiplicity_mul (x := z) (hFG ▸ hPolynomialDistinct_6)
    rw [← hFG] at hm
    split_ifs with hz
    · have h1 := key z hz
      have h2 : 0 < (Q.comp P).rootMultiplicity z := (rootMultiplicity_pos hPolynomialDistinct_6).2 hz
      omega
    · rw [rootMultiplicity_eq_zero hz] at hm
      omega
  refine ⟨G, hG, ?_, (g.comp p).natDegree, ?_⟩
  · classical
    rw [← separable_map φ, ← nodup_roots_iff_of_splits hG0Impl (IsAlgClosed.splits _),
      Multiset.nodup_iff_count_le_one]
    intro z
    rw [count_roots, hmult]
    split_ifs <;> omega
  · classical
    rw [← map_dvd_map' φ, Polynomial.map_pow, hFinrankBoundEqMvPolynomial,
      IsAlgClosed.dvd_iff_roots_le_roots hPolynomialDistinct_6 (pow_ne_zero _ hG0Impl), Multiset.le_iff_count]
    intro z
    rw [roots_pow, Multiset.count_nsmul, count_roots (G.map φ), hmult]
    split_ifs with hz
    · calc _ ≤ Multiset.card (Q.comp P).roots := Multiset.count_le_card _ _
        _ ≤ (Q.comp P).natDegree := card_roots' _
        _ = _ := by rw [← hFinrankBoundEqMvPolynomial, natDegree_map, mul_one]
    · rw [count_roots, rootMultiplicity_eq_zero hz]
      simp

end Corollaries
