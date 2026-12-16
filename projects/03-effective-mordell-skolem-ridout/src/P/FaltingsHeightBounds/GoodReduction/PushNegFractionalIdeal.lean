module
public import P.FaltingsHeightBounds.GoodReduction.ValuationSubring
public import P.FaltingsHeightBounds.GoodReduction.AsIdealAlgebraMap

@[expose] public section

noncomputable section
namespace Arithmetic.AbelianHeights.Neron.ArithmeticAbelianHeightsCondition_12
open NumberField IsDedekindDomain FractionalIdeal
open scoped nonZeroDivisors

section Count
variable {L : Type} [Field L] [NumberField L] (w : HeightOneSpectrum (𝓞 L))

theorem countEqPlaceOrder {x : L} (hx : x ≠ 0) :
    count L w (spanSingleton (𝓞 L)⁰ x) = placeOrder w x := by
  obtain ⟨⟨n, d⟩, rfl⟩ := IsLocalization.mk'_surjective (𝓞 L)⁰ x
  have hd : (d : 𝓞 L) ≠ 0 := nonZeroDivisors.ne_zero d.2
  have hn : n ≠ 0 := by
    rintro rfl
    exact hx (by simp)
  have h : spanSingleton (𝓞 L)⁰ (IsLocalization.mk' L n d) =
      spanSingleton (𝓞 L)⁰ ((algebraMap (𝓞 L) L d)⁻¹) * ((Ideal.span {n} : Ideal (𝓞 L)) : FractionalIdeal (𝓞 L)⁰ L) := by
    rw [coeIdeal_span_singleton, spanSingleton_mul_spanSingleton, IsFractionRing.mk'_eq_div, div_eq_mul_inv,
      mul_comm]
  rw [count_well_defined L w (spanSingleton_ne_zero_iff.2 hx) h]
  unfold placeOrder
  rw [HeightOneSpectrum.valuation_of_mk', w.intValuation_if_neg hn, w.intValuation_if_neg hd,
    WithZero.log_div WithZero.exp_ne_zero WithZero.exp_ne_zero, WithZero.log_exp, WithZero.log_exp]
  ring

theorem countLePlaceOrder {I : FractionalIdeal (𝓞 L)⁰ L} {x : L} (hx : x ∈ I) (hx0 : x ≠ 0) :
    count L w I ≤ placeOrder w x := by
  rw [← countEqPlaceOrder w hx0]
  exact count_mono L w (spanSingleton_ne_zero_iff.2 hx0) (spanSingleton_le_iff_mem.2 hx)

end Count

section Regular
variable {L K : Type} [Field L] [NumberField L] [Field K] [Algebra L K] {g : ℕ} {O : Subalgebra (𝓞 L) K}

theorem regularOn_2 {ω₁ ω₂ : ⋀[K]^g Ω[K⁄L]} (h₁ : RegularOn L O ω₁) (h₂ : RegularOn L O ω₂) :
    RegularOn L O (ω₁ + ω₂) := by
  obtain ⟨n₁, a₁, f₁, hm₁, rfl⟩ := h₁
  obtain ⟨n₂, a₂, f₂, hm₂, rfl⟩ := h₂
  refine ⟨n₁ + n₂, Fin.append a₁ a₂, Fin.append f₁ f₂, fun j => ?_, ?_⟩
  · refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · simpa using hm₁ i
    · simpa using hm₂ i
  · rw [Fin.sum_univ_add]
    simp

theorem regularOn {x : K} {ω : ⋀[K]^g Ω[K⁄L]} (hx : x ∈ O) (h : RegularOn L O ω) :
    RegularOn L O (x • ω) := by
  obtain ⟨n, a, f, hm, rfl⟩ := h
  refine ⟨n, fun j => x * a j, f, fun j => ⟨mul_mem hx (hm j).1, (hm j).2⟩, ?_⟩
  rw [Finset.smul_sum]
  simp only [smul_smul]

end Regular

theorem pushNegFractionalIdeal : NumberFieldFractionalIdealCondition_7 := by
  intro L K _ _ _ _ g ω I hI0 fractionalIdeal_6 w
  classical
  by_contra hcon
  push_neg at hcon
  set W : FractionalIdeal (𝓞 L)⁰ L := (w.asIdeal : FractionalIdeal (𝓞 L)⁰ L)
  have hPolynomialGtAlgebraMap : W ≠ 0 := coeIdeal_ne_zero.2 w.ne_bot
  have hJ0Impl : I * W⁻¹ ≠ 0 := mul_ne_zero hI0 (inv_ne_zero hPolynomialGtAlgebraMap)
  have hCountIdentity_7 : count L w (I * W⁻¹) = count L w I - 1 := by
    rw [count_mul L w hI0 (inv_ne_zero hPolynomialGtAlgebraMap), count_inv, count_self]
    ring
  have hIJ : I ≤ I * W⁻¹ := by
    have h1 : (1 : FractionalIdeal (𝓞 L)⁰ L) ≤ W⁻¹ := by
      simpa using inv_anti_mono hPolynomialGtAlgebraMap one_ne_zero coeIdeal_le_one
    calc I = I * 1 := (mul_one I).symm
      _ ≤ I * W⁻¹ := mul_right_mono h1
  have hNeInProof : I * W⁻¹ ≠ I := fun h => by
    have := congrArg (count L w) h
    rw [hCountIdentity_7] at this
    omega
  obtain ⟨c', hExistsOfLtLtOfLeOfNe_3, hAddEqProd_2⟩ := SetLike.exists_of_lt (lt_of_le_of_ne hIJ hNeInProof.symm)
  apply hAddEqProd_2
  have hmem : c' ∈ (I : Set L) := by
    rw [fractionalIdeal_6]
    intro O hsmImpl hint
    by_cases hO : ∀ y ∈ W⁻¹, algebraMap L K y ∈ O
    · refine FractionalIdeal.mul_induction_on hExistsOfLtLtOfLeOfNe_3 ?_ ?_
      · intro x hx y hy
        have hxI : x ∈ smoothMultipliers L (𝓞 L) ω := by
          rw [← fractionalIdeal_6]
          exact hx
        rw [map_mul, mul_comm, mul_smul]
        exact regularOn (hO y hy) (hxI O hsmImpl hint)
      · intro a b ha hb
        rw [map_add, add_smul]
        exact regularOn_2 ha hb
    · push_neg at hO
      obtain ⟨y, hy, hyO⟩ := hO
      have isAbovePlace_4 : ∀ c : L, algebraMap L K c ∈ O ↔ w.valuation L c ≤ 1 := by
        have key := NumberFieldSubalgebraCondition_2.asIdealAlgebraMap L w ((valuationSubringInProof_16 O hsmImpl.1).comap (algebraMap L K))
          (fun r => hint r) (fun r hr x hx hrx => hyO ?_)
        · exact fun c => key c
        · have hyr := (mem_inv_iff hPolynomialGtAlgebraMap).1 hy (r : L) ((mem_coeIdeal _).2 ⟨r, hr, rfl⟩)
          obtain ⟨s, hs⟩ := (mem_one_iff _).1 hyr
          have : y = (y * r) * x := by rw [mul_assoc, hrx, mul_one]
          rw [this, map_mul, ← hs]
          exact mul_mem (hint s) hx
      obtain ⟨isAdicCompleteSpan, hFractionalIdeal_8, hreg, hlt⟩ := hcon O hsmImpl isAbovePlace_4
      have hValueNonneg_36 : c' ≠ 0 := fun h => hAddEqProd_2 (h ▸ zero_mem _)
      have hle := countLePlaceOrder w hExistsOfLtLtOfLeOfNe_3 hValueNonneg_36
      have hq : algebraMap L K (c' / isAdicCompleteSpan) ∈ O := (isAbovePlace_4 _).2 ((valuationIffNumberField w (div_ne_zero hValueNonneg_36 hFractionalIdeal_8)).2
        (by rw [div_eq_mul_inv, placeOrderIdentity _ hValueNonneg_36 (inv_ne_zero hFractionalIdeal_8), placeOrderIdentity_2]; omega))
      have heq : algebraMap L K c' • ω = algebraMap L K (c' / isAdicCompleteSpan) • (algebraMap L K isAdicCompleteSpan • ω) := by
        rw [smul_smul, ← map_mul, div_mul_cancel₀ _ hFractionalIdeal_8]
      rw [heq]
      exact regularOn hq hreg
  exact hmem

end Arithmetic.AbelianHeights.Neron.ArithmeticAbelianHeightsCondition_12
