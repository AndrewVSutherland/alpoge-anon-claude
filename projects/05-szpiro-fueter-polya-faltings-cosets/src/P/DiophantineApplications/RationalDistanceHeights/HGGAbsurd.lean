module
public import P.DiophantineApplications.RationalDistanceHeights.LiftCondition

@[expose] public section

namespace Corollaries.EffectiveNumberFieldBounds

open AbcStatement Arithmetic.V.EffectiveForm HeightOneSpectrumIsDedekindDomainTheory

private theorem subIff_61 {a b c : ℝ} (hab : a ≠ 0 ∨ b ≠ 0) {O U : ℂ}
    (hO : O ∈ corollariesInProof_33 a b c) (hU : U ∈ corollariesInProof_33 a b c) (hOU : O ≠ U) (z : ℂ) :
    z ∈ corollariesInProof_33 a b c ↔ ((z - O) / (U - O)).im = 0 := by
  have hd : U - O ≠ 0 := sub_ne_zero.2 hOU.symm
  simp only [corollariesInProof_33, Set.mem_ofPred_eq] at hO hU ⊢
  rw [Complex.div_im, ← sub_div, div_eq_zero_iff, or_iff_left (Complex.normSq_pos.2 hd).ne']
  simp only [Complex.sub_re, Complex.sub_im]
  constructor
  · intro hz
    rcases hab with ha | hb
    · refine mul_left_cancel₀ ha ?_
      linear_combination (z.im - O.im) * (hU - hO) - (U.im - O.im) * (hz - hO)
    · refine mul_left_cancel₀ hb ?_
      linear_combination (U.re - O.re) * (hz - hO) - (z.re - O.re) * (hU - hO)
  · intro h
    have hreImpl : U.re - O.re ≠ 0 ∨ U.im - O.im ≠ 0 := by
      by_contra! h'
      exact hd (Complex.ext (by simpa using h'.1) (by simpa using h'.2))
    rcases hreImpl with hreImpl | himImpl
    · refine mul_left_cancel₀ hreImpl ?_
      linear_combination (z.re - O.re) * (hU - hO) + b * h + (U.re - O.re) * hO
    · refine mul_left_cancel₀ himImpl ?_
      linear_combination (z.im - O.im) * (hU - hO) - a * h + (U.im - O.im) * hO

private theorem distIdentity_154 (O U z w : ℂ) :
    dist ((z - O) / (U - O)) ((w - O) / (U - O)) = dist z w / dist U O := by
  rw [Complex.dist_eq, Complex.dist_eq, Complex.dist_eq, div_sub_div_same,
    sub_sub_sub_cancel_right, norm_div]

private theorem divSubDivSameSubSubSubCancelRight {S : Set ℂ} (hS : CorollariesCondition_6 S)
    {O U : ℂ} (hO : O ∈ S) (hU : U ∈ S) :
    CorollariesCondition_6 ((fun z ↦ (z - O) / (U - O)) '' S) := by
  rintro _ ⟨z, hz, rfl⟩ _ ⟨w, hw, rfl⟩
  obtain ⟨q, hq⟩ := hS z hz w hw
  obtain ⟨r, hr⟩ := hS U hU O hO
  exact ⟨q / r, by rw [div_sub_div_same, sub_sub_sub_cancel_right, norm_div, hq, hr, Rat.cast_div]⟩

private theorem distCondition_5 {g g' : ℕ} {O U z w : ℂ} (hzw : RationalDistHeightLE g z w)
    (hOU : RationalDistHeightLE g' O U) :
    RationalDistHeightLE (g * g') ((z - O) / (U - O)) ((w - O) / (U - O)) := by
  obtain ⟨s, hs, hs'⟩ := hzw
  obtain ⟨r, hr, hr'⟩ := hOU
  exact ⟨s / r, hs.evalLePow hr, by rw [distIdentity_154, hs', dist_comm, hr', Rat.cast_div]⟩

private theorem distCondition_6 {b g' : ℕ} {O U z w : ℂ} (hOU : O ≠ U)
    (h : RationalDistHeightLE b ((z - O) / (U - O)) ((w - O) / (U - O))) (hr : RationalDistHeightLE g' O U) :
    RationalDistHeightLE (g' * b) z w := by
  obtain ⟨s, hs, hs'⟩ := h
  obtain ⟨r, hr, hr'⟩ := hr
  have hr0 : (r : ℝ) ≠ 0 := hr' ▸ dist_ne_zero.2 hOU
  rw [distIdentity_154, dist_comm U O, hr'] at hs'
  refine ⟨r * s, hr.mul hs, ?_⟩
  rw [Rat.cast_mul, ← hs', mul_div_cancel₀ _ hr0]

theorem hGGAbsurd : LiftCondition_134 := by
  intro G G' hGG' liftCondition_217 g S hS a b c hab u w hu hw hwS hwu
  rintro z ⟨hCoeffMemS, hIntermediateFieldMembership⟩ i
  obtain ⟨hinj, hPMemS, hud⟩ := hu
  have hOU : u 0 ≠ u 1 := fun h ↦ absurd (hinj h) (by decide)
  have hd : u 1 - u 0 ≠ 0 := sub_ne_zero.2 hOU.symm
  set φ : ℂ → ℂ := fun z ↦ (z - u 0) / (u 1 - u 0) with hφ
  have hInjectiveEqHahnSeries : Function.Injective φ := fun z w h ↦ by
    simpa [hφ, div_left_inj' hd] using h
  have hL := subIff_61 hab (hPMemS 0).2 (hPMemS 1).2 hOU
  have hr : RationalDistHeightLE g (u 0) (u 1) := hud 0 1
  have h0 : φ (u 0) = 0 := by simp [hφ]
  have h1 : φ (u 1) = 1 := div_self hd
  have hwjImpl (j : Fin 5) (k : Fin 2) : RationalDistHeightLE (g * g) (φ (w j)) (φ (u k)) :=
    distCondition_5 (hwu _ ⟨j, rfl⟩ k) hr
  have key := liftCondition_217 (g * g) (φ '' S)
    (divSubDivSameSubSubSubCancelRight hS (hPMemS 0).1 (hPMemS 1).1) ⟨u 0, (hPMemS 0).1, h0⟩
    ⟨u 1, (hPMemS 1).1, h1⟩ (φ ∘ w) (hInjectiveEqHahnSeries.comp hw)
    (fun j ↦ ⟨⟨w j, (hwS j).1, rfl⟩, fun h ↦ (hwS j).2 ((hL _).2 h), h0 ▸ hwjImpl j 0, h1 ▸ hwjImpl j 1⟩)
    (φ z) ⟨z, hCoeffMemS, rfl⟩ ((hL z).1 hIntermediateFieldMembership)
  have hb : g * G (g * g) ≤ G' g := by
    have h := hGG'.1
    refine hGG'.le (i := 3) ?_ (by norm_num)
    exact h.mulLeMax (h.bLePow 2 g)
      (h.powBoundInProof_4 (h.up (h.mulLeMax (h.bLePow 0 g) (h.bLePow 0 g)) (by norm_num)))
  fin_cases i
  · exact (distCondition_6 hOU (h0 ▸ key.1 : RationalDistHeightLE _ (φ z) (φ (u 0))) hr).mono hb
  · exact (distCondition_6 hOU (h1 ▸ key.2 : RationalDistHeightLE _ (φ z) (φ (u 1))) hr).mono hb

end Corollaries.EffectiveNumberFieldBounds
