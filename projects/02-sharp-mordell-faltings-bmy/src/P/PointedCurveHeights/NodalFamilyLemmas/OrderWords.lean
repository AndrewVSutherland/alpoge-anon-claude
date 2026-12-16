import P.PointedCurveHeights.NodalFamilyLemmas.RestrictAtlas

noncomputable section

namespace Arithmetic.SmoothCurve.NodalFamilyLemmas



open scoped LaurentSeries

namespace orderWords

lemma laurentSeriesEqCoeff_4 {F : Type} [Field F] (f : F⸨X⸩) (n : ℤ) :
    (LaurentSeries.derivative F f).coeff n = (n + 1) • f.coeff (n + 1) := by
  rw [LaurentSeries.derivative_apply, LaurentSeries.hasseDeriv_coeff, Ring.choose_one_right,
    Nat.cast_one]

lemma laurentSeriesNonneg {F : Type} [Field F] (f : F⸨X⸩) (hf : 0 ≤ f.order) :
    0 ≤ (LaurentSeries.derivative F f).order := by
  by_cases h : LaurentSeries.derivative F f = 0
  · simp [h]
  rw [HahnSeries.le_order_iff_forall h]
  intro n hn
  rw [laurentSeriesEqCoeff_4]
  rcases lt_or_eq_of_le (show n + 1 ≤ 0 by omega) with h1 | h1
  · rw [HahnSeries.coeff_eq_zero_of_lt_order (lt_of_lt_of_le h1 hf), smul_zero]
  · rw [h1, zero_smul]

lemma laurentSeriesDistinct {F : Type} [Field F] (f : F⸨X⸩) (hf : f.order = 1) :
    LaurentSeries.derivative F f ≠ 0 ∧ (LaurentSeries.derivative F f).order = 0 := by
  have hNeInProof : f ≠ 0 := by
    rintro rfl
    simp at hf
  have hc : (LaurentSeries.derivative F f).coeff 0 ≠ 0 := by
    rw [laurentSeriesEqCoeff_4, zero_add, one_smul, ← hf]
    exact fun h => hNeInProof (HahnSeries.coeff_order_eq_zero.1 h)
  have h0 : LaurentSeries.derivative F f ≠ 0 := HahnSeries.ne_zero_of_coeff_ne_zero hc
  exact ⟨h0, le_antisymm (HahnSeries.order_le_of_coeff_ne_zero hc)
    (laurentSeriesNonneg f (by rw [hf]; norm_num))⟩

end orderWords

theorem orderWords : ArithmeticSmoothCurveCondition_66 := by
  intro g F _ _ C x τ hτ
  obtain ⟨j, hj⟩ := (g.dimensionInProof_6 F C).1 x
  have hordImpl : (j τ).order = 1 := ((g.restrictInProof_87 F C x j hj).1 τ).1 hτ
  have hff := (g.words' F C).1
  have hmem : ∀ f, f ∈ localRing x.valuationLtOne_4 ↔ 0 ≤ (j f).order := fun f => (hj.2 f).symm
  have htrImpl : Transcendental F τ := by
    intro halg
    obtain ⟨c, hc⟩ := hff.2 τ halg
    have h0 : (j τ).order = 0 := by
      rw [← hc, AlgHom.commutes, HahnSeries.algebraMap_apply', PowerSeries.algebraMap_apply,
        Algebra.algebraMap_self, RingHom.id_apply, HahnSeries.ofPowerSeries_C]
      exact HahnSeries.order_C
    omega
  refine ⟨htrImpl, (hmem τ).2 (by rw [hordImpl]; norm_num), fun f hf => ?_⟩
  obtain ⟨s, hs⟩ :=
    ((g.arithmeticSmoothCurve_2 F C 1).2 τ htrImpl).1.2 (power F 1 (KaehlerDifferential.D F C.field f))
  have hD :
      KaehlerDifferential.D F C.field f = s • KaehlerDifferential.D F C.field τ := by
    have h := congrArg
      (PiTensorProduct.subsingletonEquiv (R := C.field) (s := fun _ : Fin 1 => Ω[C.field⁄F]) 0) hs
    simpa [power] using h.symm
  refine ⟨s, ?_, hD⟩
  have hch := g.chain F C.field hff j τ 1 ⟨τ, hordImpl⟩ htrImpl one_pos
  have hds := (hch.2 f s).1 hD
  obtain ⟨hd0Impl, hsMem⟩ := orderWords.laurentSeriesDistinct (j τ) hordImpl
  rw [hmem]
  by_cases hjs : j s = 0
  · rw [hjs]
    simp
  have hfd := orderWords.laurentSeriesNonneg (j f) ((hmem f).1 hf)
  rw [hds, HahnSeries.order_mul hjs hd0Impl, hsMem, add_zero] at hfd
  exact hfd

end Arithmetic.SmoothCurve.NodalFamilyLemmas
