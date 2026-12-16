module
public import P.SzpiroConjecture.ConductorCounting.CorollariesConductorCountCondition

@[expose] public section

namespace Corollaries.ConductorCount

open WeierstrassCurve

private lemma iffIdealMemSpanSingleton_3 {R : Type*} [CommRing R] {q d a b : R} (hq : q ∣ d)
    (h : Ideal.Quotient.mk (Ideal.span {d}) a = Ideal.Quotient.mk (Ideal.span {d}) b) :
    q ∣ a ↔ q ∣ b := by
  have hab : q ∣ a - b := hq.trans (Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp h))
  exact ⟨fun ha => by simpa using dvd_sub ha hab, fun hb => by simpa using dvd_add hb hab⟩

private lemma powIff_75 {p : ℕ} [Fact p.Prime] {x y : ℤ_[p]} (hx : x ≠ 0)
    (hy : y ≠ 0) (h : x.valuation = y.valuation) (j : ℕ) :
    (p : ℤ_[p]) ^ j ∣ x ↔ (p : ℤ_[p]) ^ j ∣ y := by
  rw [← Ideal.mem_span_singleton, ← Ideal.mem_span_singleton,
    PadicInt.mem_span_pow_iff_le_valuation x hx, PadicInt.mem_span_pow_iff_le_valuation y hy, h]

theorem hstarIdeal : PrimeWeierstrassCurveCondition_18 := by
  intro p _ W W' κ T hT hstar h₁ h₂ h₃ h₄ h₆ hValueNeZero_15 hvImpl hΔ hW
  set f := Ideal.Quotient.mk (Ideal.span {(p : ℤ_[p]) ^ T})
  have hHahnSeriesIdentity_3 : f W'.a₄ = f W.a₄ := Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton.mpr h₄)
  have hHahnSeriesIdentity_4 : f W'.a₆ = f W.a₆ := Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton.mpr h₆)
  have hmapImpl : W'.map f = W.map f := by
    ext <;> simp [h₁, h₂, h₃, hHahnSeriesIdentity_3, hHahnSeriesIdentity_4]
  have hb₂ : W'.b₂ = W.b₂ := by simp [b₂, h₁, h₂]
  have hNormLtOne_2 : f W'.b₆ = f W.b₆ := by simpa using congrArg b₆ hmapImpl
  have hNormLtOne_3 : f W'.b₈ = f W.b₈ := by simpa using congrArg b₈ hmapImpl
  have hc₄ : f W'.c₄ = f W.c₄ := by simpa using congrArg c₄ hmapImpl
  have hdisc : f (cubicDisc W') = f (cubicDisc W) := by
    simp only [cubicDisc, map_sub, map_add, map_mul, map_pow, map_ofNat, h₂, hHahnSeriesIdentity_3, hHahnSeriesIdentity_4]
  have logbInProof_3 : f (W'.a₄ ^ 2 - 4 * W.a₂ * W'.a₆) = f (W.a₄ ^ 2 - 4 * W.a₂ * W.a₆) := by
    simp only [map_sub, map_mul, map_pow, map_ofNat, hHahnSeriesIdentity_3, hHahnSeriesIdentity_4]
  have tr := fun {a b : ℤ_[p]} (h : f a = f b) {q : ℤ_[p]} (hq : q ∣ (p : ℤ_[p]) ^ T) =>
    iffIdealMemSpanSingleton_3 hq h
  have hMvPolynomialDistinct_5 := powIff_75 hValueNeZero_15 hΔ hvImpl
  cases κ
  case typeIStar n =>
    have hn := hstar n rfl
    cases n <;>
      simp (disch := first | exact pow_dvd_pow _ (by omega) | exact dvd_pow_self _ (by omega))
        only [IsTateFormImpl, HasStarOrders, SatisfiesStarCondition, HasCoefficientOrders, h₁, h₂, h₃,
          tr hHahnSeriesIdentity_3, tr hHahnSeriesIdentity_4, tr hNormLtOne_2, tr logbInProof_3, tr hdisc] at hW ⊢ <;>
      exact hW
  all_goals
    simp (disch := first | exact pow_dvd_pow _ (by omega) | exact dvd_pow_self _ (by omega))
      only [IsTateFormImpl, HasCuspAtOrigin, HasCoefficientOrders, h₁, h₂, h₃, hb₂, hMvPolynomialDistinct_5,
        tr hHahnSeriesIdentity_3, tr hHahnSeriesIdentity_4, tr hNormLtOne_2, tr hNormLtOne_3, tr hc₄] at hW ⊢
    exact hW

end Corollaries.ConductorCount
