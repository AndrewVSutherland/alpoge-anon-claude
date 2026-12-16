import P.PointedCurveHeights.CellHeightBounds.MaximalCells

noncomputable section

open NumberField Module
open scoped LaurentSeries

namespace Arithmetic.MilnorWood.GenusImpl.CellHeightBounds
open NormalForms Cone

private theorem arithmeticGenusEq_4 {R R' : Type} [CommRing R] [CommRing R'] {g : ℕ} (C : MvPolynomialPolynomialConstBallData R g) (ρ : R →+* R')
    {N : ℕ} (co : Fin N → ℕ × ℤ) : (C.map ρ).imLmEqReLm co = ρ ∘ C.imLmEqReLm co := rfl

private theorem isForm_2 (hAlgebraMapIdentity_8 : IsAdmissibleCoeffCondition) {R R' : Type} [CommRing R] [CommRing R'] {g : ℕ} {C : MvPolynomialPolynomialConstBallData R g}
    {S : Finset ℕ} (hC : C.IsFormImpl S) (ρ : R →+* R') : (C.map ρ).IsFormImpl S := by
  obtain ⟨-, -, -, -, -, hmapImpl, -⟩ := hAlgebraMapIdentity_8 R g C hC.1
  obtain ⟨hvImpl, -, hn, -⟩ := hmapImpl R' ρ
  refine ⟨hvImpl, fun j w hw => ?_, hn hC.2.2.1, hC.2.2.2⟩
  change ρ (C.c j w) = 0
  rw [hC.2.1 j w hw, map_zero]

private theorem aNeIsAdmissible_2 {g : ℕ} (hAlgebraMapIdentity_8 : IsAdmissibleCoeffCondition) {S₀ : Finset ℕ} {Q : System} {co : Fin Q.N → ℕ × ℤ}
    {cell : Fin Q.r → Finset ℕ} (hd : DenMinpolyCondition g S₀ Q co cell) {F E : Type} [Field F] [Field E] [CharZero E]
    [Algebra F E] {C : MvPolynomialPolynomialConstBallData F g} (hC : C.IsFormImpl S₀) (v : AbsoluteValue E ℝ) (a : E)
    (ha : Q.HermiteCondition (algebraMap F E ∘ C.imLmEqReLm co) v a) :
    a ≠ 0 ∧ ∃ (D : MvPolynomialPolynomialConstBallData E g) (Ψ : E⸨X⸩ ≃ₐ[E] E⸨X⸩), D.IsAdmissibleImpl ∧ D.SubMatrixLowRelEqCases ∧ (C.map (algebraMap F E)).subsemiringDep D 1 Ψ ∧
      ∀ p ∈ icc_3 g, v (D.c p.1 p.2) ≤ v a ^ p.2.toNat := by
  obtain ⟨ha0, z, hz, hPowerSeriesBound⟩ := ha
  refine ⟨ha0, ?_⟩
  have hCE := isForm_2 hAlgebraMapIdentity_8 hC (algebraMap F E)
  rw [← arithmeticGenusEq_4] at hz
  obtain ⟨b, D, aevalElim_16, hDz⟩ := (hd.formsImpl E (C.map (algebraMap F E)) hCE z).1 hz
  obtain ⟨⟨-, hDv, -, Φ', hiso, -⟩, hDn, -⟩ := aevalElim_16
  refine ⟨D, Φ', hDv, hDn, hiso, fun p hp => ?_⟩
  have hp' := hp
  simp only [icc_3, Finset.mem_product, Finset.mem_Icc] at hp'
  have hpc : p ∈ rangeIccInProof g := by
    simp only [rangeIccInProof, Finset.mem_product, Finset.mem_range, Finset.mem_Icc]
    omega
  have hpr : p ∈ Set.range co := by rw [hd.box.1]; exact Finset.mem_coe.mpr hpc
  obtain ⟨q, hq⟩ := hpr
  have hNatDegreeStrictBound : q ∈ Q.metricStrictBound := (hd.box.2.2 q).2 (hq ▸ hp)
  have hwt : Q.wt q = p.2 := by rw [hd.box.2.1 q, hq]
  have hle := hPowerSeriesBound q hNatDegreeStrictBound
  rw [← hDz, hwt] at hle
  have hD : D.imLmEqReLm co q = D.c p.1 p.2 := by simp only [MvPolynomialPolynomialConstBallData.imLmEqReLm, hq]
  rw [hD] at hle
  rw [← map_pow]
  have hpowImpl : a ^ p.2 = a ^ p.2.toNat := by
    rw [← zpow_natCast, Int.toNat_of_nonneg (by omega)]
  rwa [hpowImpl] at hle

private theorem isNonarchimedeanSmall (hdescInProof_4 : TopIntSmulSubData) {F E : Type} [Field F] [Field E] [CharZero E] [Algebra F E] {g : ℕ}
    (hg : 0 < g) {A : Subalgebra F F⸨X⸩} {C : MvPolynomialPolynomialConstBallData F g} {Φ : F⸨X⸩ ≃ₐ[F] F⸨X⸩} (hC : C.IsAdmissibleImpl) (hΦ : CoeffCondition_4 1 Φ)
    (hA : A.map (Φ : F⸨X⸩ →ₐ[F] F⸨X⸩) = C.ring) {D : MvPolynomialPolynomialConstBallData E g} {Ψ : E⸨X⸩ ≃ₐ[E] E⸨X⸩} (hD : D.IsAdmissibleImpl)
    (hDn : D.SubMatrixLowRelEqCases) (hCD : (C.map (algebraMap F E)).subsemiringDep D 1 Ψ) (v : AbsoluteValue E ℝ) {a : E} (ha : a ≠ 0)
    (prodMulDistribHprod : ∀ p ∈ icc_3 g, v (D.c p.1 p.2) ≤ v a ^ p.2.toNat) :
    ((∀ n : ℕ, v n = n) → ∃ ι : A →ₐ[F] E⸨X⸩, IsDisc g v ι (a * 2 ^ 2 ^ (4 * g + 4) ^ 2)⁻¹) ∧
      (IsNonarchimedean v → ∃ ι : A →ₐ[F] E⸨X⸩, IsDisc g v ι ((small g : E) ^ 2 * a⁻¹)) := by
  obtain ⟨-, -, -, -, hscImpl, -⟩ := hdescInProof_4.rootIff.genusInProof E g D hD
  obtain ⟨D', Θ, hValueEqZero_35, hDs, -, -, -, hBaseChangeIdentity_4, -⟩ := hscImpl (Units.mk0 a ha)⁻¹
  have hcoefImpl : ∀ (j w : ℕ), D.c j w = a ^ w * D'.c j w := by
    intro j w
    rw [hDs.2 j w, zpow_natCast, Units.val_pow_eq_pow_val, Units.val_inv_eq_inv_val, Units.val_mk0, inv_pow,
      ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ ha), one_mul]
  have hva : 0 < v a := v.pos ha
  have hCardEqHY : ∀ p ∈ icc_3 g, v (D'.c p.1 p.2) ≤ 1 := by
    intro p hp
    have h := prodMulDistribHprod p hp
    rcases p with ⟨j, w⟩
    have hw : 1 ≤ w := (Finset.mem_Icc.1 (Finset.mem_product.1 hp).2).1
    obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ w)
    simp only [Int.toNat_natCast] at h ⊢
    rw [hcoefImpl, map_mul, map_pow] at h
    have hpowImpl : 0 < v a ^ n := pow_pos hva _
    nlinarith
  have hch := hdescInProof_4.rootIff.extensionsInProof_7 E v g D' hg hValueEqZero_35 (hBaseChangeIdentity_4 hDn) hCardEqHY
  have hsmImpl : (small g : E) ≠ 0 := Nat.cast_ne_zero.2 (by unfold small; exact (Nat.factorial_pos _).ne')
  refine ⟨fun hvImpl => ?_, fun hvImpl => ?_⟩
  · have hK : (2 : E) ^ 2 ^ (4 * g + 4) ^ 2 ≠ 0 := pow_ne_zero _ two_ne_zero
    have hv2Impl : v (2 : E) = 2 := by simpa using hvImpl 2
    have hValueEqZero_23 : v ((2 : E) ^ 2 ^ (4 * g + 4) ^ 2) = (2 : ℝ) ^ 2 ^ (4 * g + 4) ^ 2 := by rw [map_pow, hv2Impl]
    refine hdescInProof_4.extensionsInProof_10 F E g A C Φ D Ψ _ v hC hΦ hA hD hCD (inv_ne_zero (mul_ne_zero ha hK)) ?_
    intro j hj w
    have hj' : j ∈ Set.Icc (2 * g) (4 * g + 1) := ⟨hj.1, by have := hj.2; omega⟩
    have hb := (hch j hj' w).1 fun n hn => by rw [hvImpl]; exact_mod_cast hn
    have heq : ((a * 2 ^ 2 ^ (4 * g + 4) ^ 2)⁻¹) ^ w * (a ^ w * D'.c j w) =
        (((2 : E) ^ 2 ^ (4 * g + 4) ^ 2) ^ w)⁻¹ * D'.c j w := by
      rw [inv_pow, mul_pow, mul_inv, ← mul_assoc, mul_comm ((a ^ w)⁻¹), mul_assoc _ ((a ^ w)⁻¹),
        inv_mul_cancel₀ (pow_ne_zero _ ha), mul_one]
    rw [hcoefImpl, heq, map_mul, map_inv₀, map_pow, hValueEqZero_23, inv_mul_le_iff₀ (by positivity), mul_one]
    exact hb
  · refine hdescInProof_4.extensionsInProof_10 F E g A C Φ D Ψ _ v hC hΦ hA hD hCD (mul_ne_zero (pow_ne_zero 2 hsmImpl) (inv_ne_zero ha)) ?_
    intro j hj w
    have hj' : j ∈ Set.Icc (2 * g) (4 * g + 1) := ⟨hj.1, by have := hj.2; omega⟩
    have hb := (hch j hj' w).2 hvImpl
    have heq : ((small g : E) ^ 2 * a⁻¹) ^ w * (a ^ w * D'.c j w) = (small g : E) ^ (2 * w) * D'.c j w := by
      rw [mul_pow, inv_pow, ← pow_mul, mul_assoc, ← mul_assoc ((a ^ w)⁻¹), inv_mul_cancel₀ (pow_ne_zero _ ha), one_mul]
    rw [hcoefImpl, heq, map_mul, map_pow, mul_comm]
    exact hb

private theorem nIdentity_6 {E : Type} [Field E] (v : InfinitePlace E) (n : ℕ) : v n = n := by
  rw [← v.norm_embedding_eq, map_natCast, Complex.norm_natCast]

private theorem supportEqFinrank_2 {E : Type} [Field E] [NumberField E] {n : ℕ} (hn : n ≠ 0) :
    (Function.support fun w : FinitePlace E => Real.log (w n)).Finite ∧
      ∑ᶠ w : FinitePlace E, Real.log (w n) = -(finrank ℚ E * Real.log n) := by
  have hx : (n : E) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have hfin : (Function.mulSupport fun w : FinitePlace E => w n).Finite := FinitePlace.hasFiniteMulSupport hx
  have hsub : (Function.support fun w : FinitePlace E => Real.log (w n)) ⊆ hfin.toFinset := by
    intro w hw
    simp only [Set.Finite.coe_toFinset, Function.mem_mulSupport, Function.mem_support] at hw ⊢
    intro h
    apply hw
    rw [h, Real.log_one]
  refine ⟨hfin.toFinset.finite_toSet.subset hsub, ?_⟩
  rw [finsum_eq_sum_of_support_subset _ hsub, ← Real.log_prod fun w _ => (FinitePlace.pos_iff.mpr hx).ne',
    ← finprod_eq_prod_of_mulSupport_subset _ (by simp), FinitePlace.prod_eq_inv_abs_norm hx]
  have hq : (n : E) = algebraMap ℚ E (n : ℚ) := by simp
  rw [hq, Algebra.norm_algebraMap]
  push_cast
  rw [Real.log_inv, abs_pow, Real.log_pow, Nat.abs_cast]

private theorem logLeSmall (g : ℕ) :
    Real.log ((2 : ℝ) ^ 2 ^ (4 * g + 4) ^ 2) + 2 * Real.log (small g) ≤ 2 ^ (4 * g + 4) ^ 2 + 2 * small g := by
  have h2 : Real.log 2 ≤ 1 := Real.log_two_lt_d9.le.trans (by norm_num)
  have hp : (0 : ℝ) ≤ 2 ^ (4 * g + 4) ^ 2 := by positivity
  have h1 : Real.log ((2 : ℝ) ^ 2 ^ (4 * g + 4) ^ 2) ≤ 2 ^ (4 * g + 4) ^ 2 := by
    rw [Real.log_pow]
    push_cast
    nlinarith
  have h3 : Real.log (small g) ≤ small g := Real.log_le_self (Nat.cast_nonneg _)
  linarith

theorem htableHgood : ArithmeticGeneratorsCondition_2 := by
  intro hdescInProof_4 _ hgood_9 hgood g r ε B hg hAevalIdentity_6 F _ _ hr A S hA hred
  obtain ⟨C, Φ, hcoverAdm, hCe, shortInProof_3, carrierInProof_16, hΦ, hAC, hmodImpl⟩ := hdescInProof_4.extensionsInProof_4 F g A hg hA
  obtain ⟨Q, co, cell, hdesc, hQ⟩ := hAevalIdentity_6 C.cardLeDistBound ⟨hcoverAdm.card, hcoverAdm.range⟩
  have hform : C.IsFormImpl C.cardLeDistBound := ⟨hcoverAdm, hCe, shortInProof_3, rfl⟩
  have hptImpl : Q.IsPointInProof (C.imLmEqReLm co) := ((hgood_9 g C.cardLeDistBound Q co cell hg hdesc F).1 C hform).1.2 carrierInProof_16
  have hoff : Q.AlgebraicNumbersFixedClassesPadic (C.imLmEqReLm co) (S : Set (FinitePlace F)) :=
    hgood g C.cardLeDistBound Q co cell hg hdesc F C S hform fun w hw => hmodImpl w (hred w hw)
  obtain ⟨E, _, _, _, a, b, ha, hb, hfin, hsum⟩ := hQ F hr (C.imLmEqReLm co) S hptImpl S.finite_toSet hoff
  have hinf : ∀ v : InfinitePlace E,
      ∃ ι : A →ₐ[F] E⸨X⸩, IsDisc g v.1 ι (a v * 2 ^ 2 ^ (4 * g + 4) ^ 2)⁻¹ := by
    intro v
    obtain ⟨ha0, D, Ψ, hD, hDn, hCD, prodMulDistribHprod⟩ := aNeIsAdmissible_2 hdescInProof_4.rootIff.genusInProof hdesc hform v.1 (a v) (ha v)
    exact (isNonarchimedeanSmall hdescInProof_4 hg hcoverAdm hΦ hAC hD hDn hCD v.1 ha0 prodMulDistribHprod).1 (nIdentity_6 v)
  have hProdEqEquiv : ∀ v : FinitePlace E, ∃ ι : A →ₐ[F] E⸨X⸩, IsDisc g v.1 ι ((small g : E) ^ 2 * (b v)⁻¹) := by
    intro v
    obtain ⟨ha0, D, Ψ, hD, hDn, hCD, prodMulDistribHprod⟩ := aNeIsAdmissible_2 hdescInProof_4.rootIff.genusInProof hdesc hform v.1 (b v) (hb v)
    exact (isNonarchimedeanSmall hdescInProof_4 hg hcoverAdm hΦ hAC hD hDn hCD v.1 ha0 prodMulDistribHprod).2 fun x y => FinitePlace.add_le v x y
  have hsmImpl : small g ≠ 0 := (Nat.factorial_pos _).ne'
  have hsmE : (small g : E) ≠ 0 := Nat.cast_ne_zero.2 hsmImpl
  obtain ⟨hsupp, hprodImpl⟩ := supportEqFinrank_2 (E := E) hsmImpl
  have ha0 : ∀ v : InfinitePlace E, 0 < v (a v) := fun v => (AbsoluteValue.pos_iff _).2 (ha v).1
  have hb0Impl : ∀ v : FinitePlace E, 0 < v (b v) := fun v => (FinitePlace.pos_iff).2 (hb v).1
  have hsm0 : ∀ v : FinitePlace E, 0 < v (small g : E) := fun v => (FinitePlace.pos_iff).2 hsmE
  set c : ℝ := Real.log ((2 : ℝ) ^ 2 ^ (4 * g + 4) ^ 2) + 2 * Real.log (small g) with hc
  have realInProof_80 : ∀ v : InfinitePlace E, Real.log (v ((a v * 2 ^ 2 ^ (4 * g + 4) ^ 2)⁻¹)) =
      -(Real.log (v (a v)) + Real.log ((2 : ℝ) ^ 2 ^ (4 * g + 4) ^ 2)) := by
    intro v
    have hv2Impl : v (2 : E) = 2 := by simpa using nIdentity_6 v 2
    rw [map_inv₀, map_mul, map_pow, hv2Impl, Real.log_inv, Real.log_mul (ha0 v).ne' (by positivity)]
  have logInProof_155 : ∀ v : FinitePlace E, Real.log (v ((small g : E) ^ 2 * (b v)⁻¹)) =
      2 * Real.log (v (small g : E)) - Real.log (v (b v)) := by
    intro v
    rw [map_mul, map_pow, map_inv₀, Real.log_mul (pow_pos (hsm0 v) 2).ne' (inv_pos.2 (hb0Impl v)).ne', Real.log_pow,
      Real.log_inv]
    push_cast
    ring
  have hFinitePlaceIdentity_7 : (Function.support fun v : FinitePlace E => Real.log (v (b v))).Finite := by
    refine hfin.subset fun v hvImpl => ?_
    simp only [Function.mem_support, Set.mem_ofPred_eq] at hvImpl ⊢
    intro h
    exact hvImpl (by rw [h, Real.log_one])
  have hInfinitePlaceEqFinrank : ∑ v : InfinitePlace E, (v.mult : ℝ) = finrank ℚ E := by
    exact_mod_cast InfinitePlace.sum_mult_eq
  have hInfinitePlaceMult : ∑ v : InfinitePlace E, v.mult * Real.log (v ((a v * 2 ^ 2 ^ (4 * g + 4) ^ 2)⁻¹)) =
      -(∑ v : InfinitePlace E, v.mult * Real.log (v (a v))) -
        finrank ℚ E * Real.log ((2 : ℝ) ^ 2 ^ (4 * g + 4) ^ 2) := by
    simp_rw [realInProof_80, mul_neg, mul_add, Finset.sum_neg_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, hInfinitePlaceEqFinrank]
    ring
  have hLogIdentity_21 : ∑ᶠ v : FinitePlace E, Real.log (v ((small g : E) ^ 2 * (b v)⁻¹)) =
      -(2 * (finrank ℚ E * Real.log (small g))) - ∑ᶠ v : FinitePlace E, Real.log (v (b v)) := by
    simp_rw [logInProof_155]
    rw [finsum_sub_distrib (hsupp.subset fun v hvImpl => right_ne_zero_of_mul hvImpl) hFinitePlaceIdentity_7, ← mul_finsum,
      hprodImpl]
    ring
  have hrank : (finrank ℚ E : ℝ) = finrank F E * finrank ℚ F := by
    rw [← Module.finrank_mul_finrank ℚ F E]
    push_cast
    ring
  have hc0 : 0 ≤ c := by
    have h1 : 0 ≤ Real.log ((2 : ℝ) ^ 2 ^ (4 * g + 4) ^ 2) := Real.log_nonneg (one_le_pow₀ (by norm_num))
    have h2 : 0 ≤ Real.log (small g) := Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.2 hsmImpl)
    positivity
  have hmul : (finrank ℚ F : ℝ) * c ≤ r * (2 ^ (4 * g + 4) ^ 2 + 2 * small g) :=
    mul_le_mul (by exact_mod_cast hr) (logLeSmall g) hc0 (Nat.cast_nonneg _)
  have hmul' := mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg (α := ℝ) (finrank F E))
  refine ⟨E, inferInstance, inferInstance, inferInstance, fun v => (a v * 2 ^ 2 ^ (4 * g + 4) ^ 2)⁻¹,
    fun v => (small g : E) ^ 2 * (b v)⁻¹, hinf, hProdEqEquiv, ?_, ?_⟩
  · refine (hfin.union (FinitePlace.hasFiniteMulSupport hsmE)).subset fun v hvImpl => ?_
    simp only [Set.mem_ofPred_eq, Set.mem_union, Function.mem_mulSupport] at hvImpl ⊢
    by_contra h
    rw [not_or, not_not, not_not] at h
    apply hvImpl
    rw [map_mul, map_pow, map_inv₀, h.1, h.2]
    norm_num
  · rw [hInfinitePlaceMult, hLogIdentity_21]
    have hsum' := hsum
    nlinarith [hsum', hmul', hrank]

end Arithmetic.MilnorWood.GenusImpl.CellHeightBounds
