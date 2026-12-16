import P.PointedCurveHeights.FamilyHeightBounds.BranchTop

noncomputable section

namespace Arithmetic.SmoothCurve



namespace submoduleOver

open scoped LaurentSeries

theorem coeffIffOrder {F : Type} [Field F] (f : F⸨X⸩) :
    (∀ n : ℤ, n < 0 → f.coeff n = 0) ↔ 0 ≤ f.order := by
  constructor
  · intro h
    by_contra hlt
    replace hlt := lt_of_not_ge hlt
    have h0 := h _ hlt
    rw [HahnSeries.coeff_order_eq_zero] at h0
    subst h0
    simp at hlt
  · intro h n hn
    exact HahnSeries.coeff_eq_zero_of_lt_order (lt_of_lt_of_le hn h)

theorem laurentSeriesEqCoeff {F : Type} [Field F] (f : F⸨X⸩) (n : ℤ) :
    (LaurentSeries.derivative F f).coeff n = (n + 1) • f.coeff (n + 1) := by
  rw [LaurentSeries.derivative_apply, LaurentSeries.hasseDeriv_coeff]
  simp

theorem laurentSeriesNonneg_2 {F : Type} [Field F] (f : F⸨X⸩) (hf : 0 ≤ f.order) :
    0 ≤ (LaurentSeries.derivative F f).order := by
  rw [← coeffIffOrder] at hf ⊢
  intro n hn
  rw [laurentSeriesEqCoeff]
  rcases lt_or_eq_of_le (show n + 1 ≤ 0 by omega) with h | h
  · rw [hf _ h, smul_zero]
  · rw [h, zero_smul]

theorem laurentSeriesDistinct_2 {F : Type} [Field F] [CharZero F] (f : F⸨X⸩)
    (hf : f.order = 1) : LaurentSeries.derivative F f ≠ 0 ∧
      (LaurentSeries.derivative F f).order = 0 := by
  have rEqZero : f ≠ 0 := by
    rintro rfl
    simp at hf
  have hc : (LaurentSeries.derivative F f).coeff 0 ≠ 0 := by
    rw [laurentSeriesEqCoeff]
    have h1 : f.coeff 1 ≠ 0 := by
      rw [← hf]
      exact mt HahnSeries.coeff_order_eq_zero.mp rEqZero
    simpa using h1
  refine ⟨HahnSeries.ne_zero_of_coeff_ne_zero hc, le_antisymm
    (HahnSeries.order_le_of_coeff_ne_zero hc) (laurentSeriesNonneg_2 f (by rw [hf]; norm_num))⟩

theorem orderIff_15 {F : Type} [Field F] (a b : F⸨X⸩) (hb : b ≠ 0)
    (hb0Impl : b.order = 0) : 0 ≤ (a * b).order ↔ 0 ≤ a.order := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp
  · rw [HahnSeries.order_mul ha hb, hb0Impl, add_zero]

end submoduleOver

theorem submoduleOver : ArithmeticSmoothCurveCondition_26 := by
  intro G submoduleInProof_12 HasDerivAtCondition SubMembershipMemPtsCondition F K _ _ _ _ logHeightInProof_9 j t m hz ht hm s
  have valuationAlgebraMap_6 : TranscendentalFiniteDimensional F K := logHeightInProof_9.1
  obtain ⟨P, hDimension, hP⟩ := (G.dimensionInProof_16 F K).2 j
  have hFieldIdentity : Over F P := hDimension.1
  obtain ⟨A, hA, setInProof_2⟩ : ∃ A : Subalgebra F K, SubalgebraFiniteTypeFiniteTypeQuot A ∧ (A : Set K) ⊆ P := by
    have evalEqFderiv := (G.dimensionInProof_4 F K valuationAlgebraMap_6 t ht).1
    rcases evalEqFderiv.2.2 P hFieldIdentity with h | h
    · exact ⟨_, evalEqFderiv.1, h⟩
    · exact ⟨_, evalEqFderiv.2.1, h⟩
  obtain ⟨z, hzAImpl, hOrder_19, hzWImpl⟩ := SubMembershipMemPtsCondition F K valuationAlgebraMap_6 A P hA setInProof_2
  have hbij := (G.dimensionInProof F K valuationAlgebraMap_6).2.2 z hOrder_19
  obtain ⟨π, hπ⟩ := hz
  obtain ⟨e, he⟩ := hbij.2 (KaehlerDifferential.D F K π)
  obtain ⟨d, hd⟩ := hbij.2 (KaehlerDifferential.D F K t)
  have hpowImpl : ∀ c : K, power F m (c • KaehlerDifferential.D F K z) =
      c ^ m • power F m (KaehlerDifferential.D F K z) := by
    intro c
    have := (submoduleInProof_12 F K valuationAlgebraMap_6 z m hOrder_19).2 (fun _ => c)
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at this
    exact this
  have hch := HasDerivAtCondition F K logHeightInProof_9 j z m ⟨π, hπ⟩ hOrder_19.1 hm
  have hAlgebraMapEqAeval_5 : π ∈ P := (hP π).1 (by rw [hπ]; norm_num)
  have heW : e ∈ P := by
    have hmem : power F m (KaehlerDifferential.D F K π) ∈ pluriformsOn F m (P : Set K) := by
      refine Submodule.subset_span ⟨1, P.one_mem, fun _ => π, fun _ => hAlgebraMapEqAeval_5, ?_⟩
      rw [one_smul]
      rfl
    rw [← he, hpowImpl, hzWImpl] at hmem
    have h1 := (hP _).2 hmem
    rw [map_pow, HahnSeries.order_pow, nsmul_eq_mul] at h1
    rw [← hP]
    by_contra hneg
    replace hneg := lt_of_not_ge hneg
    have hm' : (0 : ℤ) < m := by exact_mod_cast hm
    nlinarith
  obtain ⟨hValueNeZero, hValuationIdentityIdentity_5⟩ := submoduleOver.laurentSeriesDistinct_2 (j π) hπ
  have hTraceIdentity_5 := (hch.2 π e).1 he.symm
  have hz0Impl : (LaurentSeries.derivative F (j z)).order = 0 := by
    have hznImpl : 0 ≤ (LaurentSeries.derivative F (j z)).order :=
      submoduleOver.laurentSeriesNonneg_2 _ ((hP z).2 (setInProof_2 hzAImpl))
    have residueEqZero_2 : 0 ≤ (j e).order := (hP e).2 heW
    have hje : j e ≠ 0 := by
      intro h0
      rw [h0, zero_mul] at hTraceIdentity_5
      exact hValueNeZero hTraceIdentity_5
    rw [hTraceIdentity_5, HahnSeries.order_mul hje hch.1] at hValuationIdentityIdentity_5
    omega
  have htzImpl := (hch.2 t d).1 hd.symm
  have hsetImpl : {f : K | 0 ≤ (j f).order} = (P : Set K) := Set.ext hP
  have hform : s • power F m (KaehlerDifferential.D F K t) =
      (s * d ^ m) • power F m (KaehlerDifferential.D F K z) := by
    rw [← hd, hpowImpl, smul_smul]
  have matInProof_7 : j s * LaurentSeries.derivative F (j t) ^ m =
      j (s * d ^ m) * LaurentSeries.derivative F (j z) ^ m := by
    rw [htzImpl, map_mul, map_pow, mul_pow]
    ring
  rw [hsetImpl, hform, hzWImpl, submoduleOver.coeffIffOrder, matInProof_7,
    submoduleOver.orderIff_15 _ _ (pow_ne_zero _ hch.1)
      (by rw [HahnSeries.order_pow, hz0Impl, smul_zero]), hP]

end Arithmetic.SmoothCurve
