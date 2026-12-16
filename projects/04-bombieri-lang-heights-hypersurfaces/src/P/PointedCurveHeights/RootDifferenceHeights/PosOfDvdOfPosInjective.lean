import P.PointedCurveHeights.RootDifferenceHeights.FinitePlaceDiscr

noncomputable section

namespace Arithmetic.MilnorWood.CurvesImpl

open NumberField Height Module Polynomial
open CoversAndRothBounds
open Arithmetic.MilnorWood.CoversAndRothBounds

theorem subIdentity_259 {E : Type} [Field E] [NumberField E] {d : ℕ}
    (α : Fin d → E) (b a : E) (ha : a ≠ 0) (v : FinitePlace E) :
    openImmersionRestriction (fun i => (α i - b) / a) v = openImmersionRestriction α v := by
  have hva : 0 < v a := FinitePlace.pos_iff.mpr ha
  have hc : 0 ≤ (v a)⁻¹ := inv_nonneg.mpr hva.le
  have hc0 : (v a)⁻¹ ≠ 0 := inv_ne_zero hva.ne'
  have key : ∀ i j, v ((α i - b) / a - (α j - b) / a) = v (α i - α j) * (v a)⁻¹ := by
    intro i j
    rw [show (α i - b) / a - (α j - b) / a = (α i - α j) / a by ring, map_div₀, div_eq_mul_inv]
  unfold openImmersionRestriction
  simp only [key]
  simp only [← Real.iSup_mul_of_nonneg hc, ← Real.iInf_mul_of_nonneg hc]
  exact mul_div_mul_right _ _ hc0

theorem posOfDvdOfPosInjective : ArithmeticCurvesCondition_4 := by
  intro polynomialInProof_117 errInProof_14 emptyInProof_10 hCB phiInProof_4 hOL hASImpl F E _ _ _ _ _ d m f α hd hmdImpl hinj hf
  have hm0 : 0 < m := Nat.pos_of_dvd_of_pos hmdImpl (by omega)
  have hInjectiveEqAlgebraMap_4 : Function.Injective (algebraMap F E) := (algebraMap F E).injective
  have hfm : f.Monic := Polynomial.monic_of_injective hInjectiveEqAlgebraMap_4 (by
    rw [hf]; exact monic_prod_of_monic _ _ fun i _ => monic_X_sub_C (α i))
  have rEqZero : f ≠ 0 := hfm.ne_zero
  have hroots : AlgebraMapLeadingCoeffCondition f α := by
    unfold AlgebraMapLeadingCoeffCondition; rw [hfm.leadingCoeff, map_one, C_1, one_mul]; exact hf
  have hP : ∀ β : Fin d → E, Function.Injective β →
      (∏ i, ∏ j ∈ Finset.Ioi i, (β i - β j) ^ 2) ≠ 0 :=
    fun β hβ => Finset.prod_ne_zero_iff.mpr fun i _ => Finset.prod_ne_zero_iff.mpr fun j hj =>
      pow_ne_zero _ (sub_ne_zero.mpr (hβ.ne (Finset.mem_Ioi.mp hj).ne))
  obtain ⟨hdegImpl, hdisc⟩ := polynomialInProof_117 F E f d α rEqZero hroots
  have hDiscrDistinct : f.discr ≠ 0 := by
    intro h
    rw [h, map_zero, hfm.leadingCoeff, map_one, one_pow, one_mul] at hdisc
    exact hP α hinj hdisc.symm
  obtain ⟨hCardinalIdentity, hgood⟩ := phiInProof_4 F m f hfm (hdegImpl ▸ hmdImpl) hDiscrDistinct
  obtain ⟨hFinrankIdentity_6, -⟩ := emptyInProof_10 F E d f α rEqZero hroots hinj
  have hLogHeight_2 := hCB E d α hd hinj
  have htrImpl := (errInProof_14.2.2.1 F E).2.2
  have hkeyImpl : ∀ w ∈ {w | ¬ MvPolynomialSubtypeCondition f w} \ {w | ¬ MvPolynomialAevalCondition_14 m f w}, ∃ t : F, t ≠ 0 ∧ w t < 1 ∧
      ∀ v ∈ aevalEqZero_3 E {w}, -Real.log (v (algebraMap F E t)) ≤ Real.log (openImmersionRestriction α v) / m := by
    rintro w ⟨hwA, hwB⟩
    simp only [Set.mem_ofPred_eq, not_not] at hwA hwB
    obtain ⟨a, b, t, g, ha, ht, hg, hcoefImpl, hFactorialIdentity_8⟩ := hgood w hwB
    set ι := algebraMap F E with hι
    have ha' : ι a ≠ 0 := (map_ne_zero ι).mpr ha
    have ht' : ι t ≠ 0 := (map_ne_zero ι).mpr ht
    set β : Fin d → E := fun i => (α i - ι b) / ι a with hβ
    have hIdealIdentity_27 : g.map ι = C (ι t ^ m) * ∏ i, (X - C (β i)) := by
      rw [hg, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_comp, hf, Polynomial.prod_comp,
        hdegImpl]
      simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X,
        sub_comp, X_comp, C_comp]
      have hfac : ∀ i, C (ι a) * X + C (ι b) - C (α i) = C (ι a) * (X - C (β i)) := by
        intro i
        have e : ι a * β i = α i - ι b := by simp only [hβ]; field_simp
        rw [mul_sub, ← C_mul, e, C_sub]; ring
      simp only [hfac, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin, ← C_pow, ← mul_assoc, ← C_mul]
      congr 2
      rw [map_div₀, map_pow, map_pow]; field_simp
    have hLeadingCoeffEqPow : (g.map ι).leadingCoeff = ι t ^ m := by
      rw [hIdealIdentity_27, leadingCoeff_mul, leadingCoeff_C,
        (monic_prod_of_monic _ _ fun i _ => monic_X_sub_C (β i)).leadingCoeff, mul_one]
    have hlc : g.leadingCoeff = t ^ m :=
      hInjectiveEqAlgebraMap_4 (by rw [← leadingCoeff_map_of_injective hInjectiveEqAlgebraMap_4, hLeadingCoeffEqPow, map_pow])
    have hg0 : g ≠ 0 := by
      intro h; rw [h, leadingCoeff_zero] at hlc; exact pow_ne_zero m ht hlc.symm
    have hClsEqOne : w t ≤ 1 := by
      have h1 := hcoefImpl g.natDegree
      rw [coeff_natDegree, hlc, map_pow] at h1
      exact (pow_le_one_iff_of_nonneg (FinitePlace.pos_iff.mpr ht).le hm0.ne').mp h1
    have hByIdentity_420 : AlgebraMapLeadingCoeffCondition g β := by
      unfold AlgebraMapLeadingCoeffCondition; rw [hlc, map_pow]; exact hIdealIdentity_27
    obtain ⟨-, torsionPoints⟩ := polynomialInProof_117 F E g d β hg0 hByIdentity_420
    rw [hlc, map_pow] at torsionPoints
    have hwt : w t < 1 := by
      refine lt_of_le_of_ne hClsEqOne fun h1 =>
        hwA ⟨a, b, (a ^ f.natDegree)⁻¹, C ((t ^ m)⁻¹) * g, ha, ?_, ?_, ?_, ?_⟩
      · rw [hg, ← mul_assoc, ← C_mul]; congr 2; field_simp
      · rw [Monic, leadingCoeff_mul, leadingCoeff_C, hlc, inv_mul_cancel₀ (pow_ne_zero m ht)]
      · intro i; rw [coeff_C_mul, map_mul, map_inv₀, map_pow, h1, one_pow, inv_one, one_mul]
        exact hcoefImpl i
      · have hg1 : (C ((t ^ m)⁻¹) * g).leadingCoeff = 1 := by
          rw [leadingCoeff_mul, leadingCoeff_C, hlc, inv_mul_cancel₀ (pow_ne_zero m ht)]
        have hr1 : AlgebraMapLeadingCoeffCondition (C ((t ^ m)⁻¹) * g) β := by
          unfold AlgebraMapLeadingCoeffCondition
          rw [hg1, map_one, C_1, one_mul, Polynomial.map_mul, Polynomial.map_C, hIdealIdentity_27, ← mul_assoc,
            ← C_mul, map_inv₀, map_pow, inv_mul_cancel₀ (pow_ne_zero m ht'), C_1, one_mul]
        have hNeInProof : C ((t ^ m)⁻¹) * g ≠ 0 := by
          intro h; rw [h, leadingCoeff_zero] at hg1; exact zero_ne_one hg1
        obtain ⟨-, hd1Impl⟩ := polynomialInProof_117 F E _ d β hNeInProof hr1
        rw [hg1, map_one, one_pow, one_mul] at hd1Impl
        have hrel : g.discr = (t ^ m) ^ (2 * d - 2) * (C ((t ^ m)⁻¹) * g).discr :=
          hInjectiveEqAlgebraMap_4 (by rw [map_mul, hd1Impl, torsionPoints, map_pow, map_pow])
        rw [hrel, map_mul, map_pow, map_pow, h1, one_pow, one_pow, one_mul] at hFactorialIdentity_8
        exact hFactorialIdentity_8
    refine ⟨t, ht, hwt, fun v hvImpl => ?_⟩
    have hcvImpl : ∀ i, v ((g.map ι).coeff i) ≤ 1 := fun i => by
      rw [coeff_map]; exact ((htrImpl w v hvImpl _).1).mpr (hcoefImpl i)
    have hAevalIdentity_20 : AlgebraMapLeadingCoeffCondition (g.map ι) β := by
      unfold AlgebraMapLeadingCoeffCondition
      rw [Algebra.algebraMap_self, Polynomial.map_id, hLeadingCoeffEqPow, RingHom.id_apply]; exact hIdealIdentity_27
    obtain ⟨-, hSubmoduleIdentity_3⟩ := polynomialInProof_117 E E (g.map ι) d β (Polynomial.map_ne_zero hg0) hAevalIdentity_20
    simp only [Algebra.algebraMap_self, RingHom.id_apply, hLeadingCoeffEqPow] at hSubmoduleIdentity_3
    have hRangeNotMem : v (g.map ι).discr = 1 := by
      rw [hSubmoduleIdentity_3, ← torsionPoints]; exact ((htrImpl w v hvImpl _).2).mpr hFactorialIdentity_8
    have hiso := hOL E d (g.map ι) β v hd (Polynomial.map_ne_zero hg0) hAevalIdentity_20 hcvImpl hRangeNotMem
    rw [hLeadingCoeffEqPow] at hiso
    have hαβ : openImmersionRestriction α v = openImmersionRestriction β v :=
      (subIdentity_259 α (ι b) (ι a) ha' v).symm
    have hm' : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm0.ne'
    rw [hαβ, hiso, map_pow, Real.log_inv, Real.log_pow]
    exact le_of_eq (by field_simp)
  have hPowEqHcast := hASImpl F E ({w | ¬ MvPolynomialSubtypeCondition f w} \ {w | ¬ MvPolynomialAevalCondition_14 m f w})
    (fun v => Real.log (openImmersionRestriction α v) / m) (hFinrankIdentity_6.subset Set.sdiff_subset)
    (fun v => div_nonneg (Real.log_nonneg (hLogHeight_2.1 v)) (Nat.cast_nonneg m))
    (hLogHeight_2.2.1.subset fun v hvImpl => by
      rw [Function.mem_support] at hvImpl
      simp only [Set.mem_ofPred_eq]
      intro h; apply hvImpl; rw [h, Real.log_one, zero_div]) hkeyImpl
  have hsum : (∑ᶠ v, Real.log (openImmersionRestriction α v) / (m : ℝ)) = stepBoundInProof_2 α / m := by
    simp only [stepBoundInProof_2, div_eq_mul_inv, finsum_mul]
  rw [hsum] at hPowEqHcast
  have hpos : (0 : ℝ) < finrank F E := Nat.cast_pos.mpr Module.finrank_pos
  have hS : primeSum ({w | ¬ MvPolynomialSubtypeCondition f w} \ {w | ¬ MvPolynomialAevalCondition_14 m f w}) ≤
      stepBoundInProof_2 α / m / finrank F E := by
    rw [le_div_iff₀ hpos]; linarith
  have hsplit : primeSum {w | ¬ MvPolynomialSubtypeCondition f w} =
      primeSum ({w | ¬ MvPolynomialSubtypeCondition f w} ∩ {w | ¬ MvPolynomialAevalCondition_14 m f w}) +
      primeSum ({w | ¬ MvPolynomialSubtypeCondition f w} \ {w | ¬ MvPolynomialAevalCondition_14 m f w}) := by
    unfold primeSum; exact (finsum_mem_inter_add_sdiff _ hFinrankIdentity_6).symm
  have hAB := (errInProof_14.1 F ({w | ¬ MvPolynomialSubtypeCondition f w} ∩ {w | ¬ MvPolynomialAevalCondition_14 m f w}) _).2 hCardinalIdentity
    Set.inter_subset_right
  linarith

end Arithmetic.MilnorWood.CurvesImpl
