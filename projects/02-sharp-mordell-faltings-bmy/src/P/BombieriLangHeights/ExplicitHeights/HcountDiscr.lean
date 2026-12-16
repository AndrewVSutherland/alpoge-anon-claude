module
public import P.BombieriLangHeights.ExplicitHeights.Regular
public import P.EffectiveFunctionFields.DivisorialForms.IterateIterateSuccApply

@[expose] public section

noncomputable section
namespace Arithmetic.ExplicitHeights
open AbcStatement NumberField Height Module Arithmetic.V Arithmetic.V.EffectiveForm

private theorem oneIdentity_232 {P : Pair} {F : Type} [Field F] {y : Fin (P.M + 1) → F}
    (hy : Specialises P.x y) : y 0 = 1 := by
  have h := hy (MvPolynomial.X 0 - 1) (by simp [P.x_zero])
  simpa [sub_eq_zero] using h

private theorem exceptionalInProof {e e' : ℕ} (he : e ≤ e') {σ F : Type} [CommRing F]
    {t : σ → F} (h : Exceptional e t) : Exceptional e' t := by
  obtain ⟨H, hH, ⟨hdegImpl, hsum⟩, hz⟩ := h
  exact ⟨H, hH, ⟨hdegImpl.trans he, hsum.trans (Nat.pow_le_pow_right two_pos he)⟩, hz⟩

private theorem hLeAdd_3 {F : Type} [Field F] [NumberField F] {h t A : ℝ} {a E b : ℕ}
    (hb : finrank ℚ F ≤ b) (hΔ : |(discr F : ℝ)| ≤ b) (ht : A * t ≤ a * b)
    (hy : h / finrank ℚ F ≤ A * t + E * (1 + Real.log |(discr F : ℝ)|)) :
    h ≤ (b * (a * b + E * (1 + b)) : ℕ) := by
  have hpos : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have differentiableOnEqExp : Real.log |(discr F : ℝ)| ≤ b := (Real.log_le_self (abs_nonneg _)).trans hΔ
  have hd : (finrank ℚ F : ℝ) ≤ b := by exact_mod_cast hb
  rw [div_le_iff₀ hpos] at hy
  have hE : (E : ℝ) * (1 + Real.log |(discr F : ℝ)|) ≤ E * (1 + b) :=
    mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
  have hX : (0 : ℝ) ≤ a * b + E * (1 + b) := by positivity
  push_cast
  calc h ≤ (A * t + E * (1 + Real.log |(discr F : ℝ)|)) * finrank ℚ F := hy
    _ ≤ (a * b + E * (1 + b)) * finrank ℚ F := mul_le_mul_of_nonneg_right (by linarith) hpos.le
    _ ≤ (a * b + E * (1 + b)) * b := mul_le_mul_of_nonneg_left hd hX
    _ = _ := by ring

theorem hcountDiscr : LiftRegularConditionCondition := by
  intro G G' hL hcountImpl primeCondition_27 hbl g b P T m f hP hQ hind F _ _ hd hΔ
  have hG := hL.1
  have hValueNeZero_15 : |(discr F : ℝ)| ≤ b := by rw [← Int.cast_abs]; exact_mod_cast hΔ
  have hgcImpl : g ≤ g + b := Nat.le_add_right g b
  have hbc : b ≤ g + b := Nat.le_add_left b g
  have hb1 : b ≤ G^[1] (g + b) := hbc.trans (hG.bLePow 1 _)
  have hIfPosIdentity : 1 + b ≤ G^[1] (g + b) := by
    have := hG.addBound_4 (g + b)
    simp only [Function.iterate_one]
    omega
  have hsum : G g * b + G (g + b) * (1 + b) ≤ G^[3] (g + b) :=
    hG.add_memInProof (hG.mulLeMax (hG.1 hgcImpl) hb1) (hG.mulLeMax (le_refl (G (g + b))) hIfPosIdentity)
  have hH : b * (G g * b + G (g + b) * (1 + b)) ≤ G^[4] (g + b) :=
    hG.mulLeMax (hG.up hb1 (by norm_num)) hsum
  have hexc : G g ≤ G' g :=
    (hG.powLeSize (i := 1) (j := 99) (by norm_num) le_rfl).trans (hL.2 g)
  have hsub : {y : Fin (P.M + 1) → F |
      Specialises P.x y ∧ ¬ Exceptional (G' g) (y ∘ T) ∧ P.heightOneSpectrumValuation y ≤ b} ⊆
      {y : Fin (P.M + 1) → F | y 0 = 1 ∧ logHeight y ≤ (G^[4] (g + b) : ℕ)} := by
    rintro y ⟨hy, hex, hB⟩
    refine ⟨oneIdentity_232 hy, ?_⟩
    have hex' : ¬ Exceptional (G g) (y ∘ T) := fun h => hex (exceptionalInProof hexc h)
    have hE : G (g + finrank ℚ F) ≤ G (g + b) := hG.1 (by omega)
    have hle : logHeight y ≤ (b * (G g * b + G (g + finrank ℚ F) * (1 + b)) : ℕ) := by
      rcases hQ with hfr | hreg
      · refine hLeAdd_3 hd hValueNeZero_15 ?_
          ((primeCondition_27 g P T m f hP hfr hind F y hy).resolve_left hex')
        exact mul_le_mul_of_nonneg_left hB (Nat.cast_nonneg _)
      · refine hLeAdd_3 (A := ((0 : ℕ) : ℝ)) hd hValueNeZero_15 ?_
          ((hbl g P T m f hP hreg hind F y hy).resolve_left hex')
        simp only [Nat.cast_zero, zero_mul]
        positivity
    refine hle.trans (Nat.cast_le.mpr (hH.trans' ?_))
    gcongr
  have infinitePlaceInProof_45 : P.M + finrank ℚ F ≤ G^[4] (g + b) := by
    have := hP.1.1
    exact (show P.M + finrank ℚ F ≤ g + b by omega).trans (hG.bLePow 4 _)
  have hPowEqLeTrans_39 : G (G^[4] (g + b)) ≤ G' (g + b) :=
    (hG.powBoundInProof_4 le_rfl).trans
      ((hG.powLeSize (i := 4 + 1) (j := 99) (by norm_num) le_rfl).trans (hL.2 _))
  calc _ ≤ _ := Set.encard_le_encard hsub
    _ ≤ (G (G^[4] (g + b)) : ℕ∞) := hcountImpl _ P.M F infinitePlaceInProof_45
    _ ≤ G' (g + b) := by exact_mod_cast hPowEqLeTrans_39

end Arithmetic.ExplicitHeights
