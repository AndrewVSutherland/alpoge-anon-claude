import P.PointedCurveHeights.MarkedCurveCells.TableLinear

noncomputable section

open NumberField Module
open scoped LaurentSeries

namespace Arithmetic.MilnorWood.MarkedCurves.ProofTable
open GenusImpl NormalForms Cone

variable {g n : ℕ}

private theorem evalIdentityIdentity_4 {R R' : Type} [CommRing R] [CommRing R'] (M : CellData R g n) (ρ : R →+* R') :
    (M.map ρ).evalIdentity_2 = ρ ∘ M.evalIdentity_2 := by
  funext p
  rcases p with ⟨j, w⟩ | ⟨i, j⟩ <;> rfl

private theorem pMemRangeIcc (hg : 0 < g) {p : CardCarrier n} (hp : p ∈ icc_3 g n) : p ∈ rangeIccInProof g n := by
  rcases p with ⟨j, w⟩ | ⟨i, j⟩
  · simp only [icc_3, rangeIccInProof, Finset.inl_mem_disjSum, GenusImpl.icc_3, GenusImpl.rangeIccInProof, Finset.mem_product,
      Finset.mem_Icc, Finset.mem_range] at hp ⊢
    omega
  · simp only [icc_3, rangeIccInProof, Finset.inr_mem_disjSum, Finset.mem_product, Finset.mem_Icc, Finset.mem_univ,
      true_and] at hp ⊢
    omega

private theorem expBoundPos_3 (hg : 0 < g) {p : CardCarrier n} (hp : p ∈ icc_3 g n) : 0 < p.expBound := by
  rcases p with ⟨j, w⟩ | ⟨i, j⟩
  · simp only [icc_3, Finset.inl_mem_disjSum, GenusImpl.icc_3, Finset.mem_product, Finset.mem_Icc] at hp
    simp only [CardCarrier.expBound, Sum.elim_inl]
    omega
  · simp only [icc_3, Finset.inr_mem_disjSum, Finset.mem_product, Finset.mem_Icc, Finset.mem_univ, true_and] at hp
    simp only [CardCarrier.expBound, Sum.elim_inr]
    omega

private theorem isForm_2 (hAlgebraMapIdentity_8 : IsAdmissibleCoeffCondition) (hML : IsAdmissibleSubsemiringDepCondition) (hg : 0 < g) {R R' : Type} [CommRing R]
    [CommRing R'] {M : CellData R g n} {S : Finset ℕ} (hM : M.IsFormImpl S) (ρ : R →+* R') : (M.map ρ).IsFormImpl S := by
  obtain ⟨-, -, -, -, -, hmapImpl, -⟩ := hAlgebraMapIdentity_8 R g M.toMvPolynomialPolynomialConstBallData hM.1.1
  obtain ⟨hvImpl, -, hn, -⟩ := hmapImpl R' ρ
  refine ⟨⟨hvImpl, fun j w hw => ?_, hn hM.1.2.2.1, hM.1.2.2.2⟩, ((hML R g n M hg hM.2).2.2.2.2.2.2 R' ρ).1⟩
  change ρ (M.c j w) = 0
  rw [hM.1.2.1 j w hw, map_zero]

private theorem aNeIsAdmissible (hAlgebraMapIdentity_8 : IsAdmissibleCoeffCondition) (hML : IsAdmissibleSubsemiringDepCondition) (hg : 0 < g) {S₀ : Finset ℕ} {Q : System}
    {co : Fin Q.N → CardCarrier n} {cell : Fin Q.r → Finset ℕ} (hd : DenMinpolyCondition g n S₀ Q co cell) {F E : Type} [Field F]
    [Field E] [CharZero E] [Algebra F E] {M : CellData F g n} (hM : M.IsFormImpl S₀) (v : AbsoluteValue E ℝ) (a : E)
    (ha : Q.HermiteCondition (algebraMap F E ∘ M.evalIdentity_2 ∘ co) v a) :
    a ≠ 0 ∧ ∃ (D : CellData E g n) (Ψ : E⸨X⸩ ≃ₐ[E] E⸨X⸩), D.IsAdmissibleImpl ∧ D.SubMatrixLowRelEqCases ∧
      (M.map (algebraMap F E)).subsemiringDep D 1 Ψ ∧ ∀ p ∈ icc_3 g n, v (D.evalIdentity_2 p) ≤ v a ^ p.expBound.toNat := by
  obtain ⟨ha0, z, hz, hPowerSeriesBound⟩ := ha
  refine ⟨ha0, ?_⟩
  have coeApply := isForm_2 hAlgebraMapIdentity_8 hML hg hM (algebraMap F E)
  have hx : algebraMap F E ∘ M.evalIdentity_2 ∘ co = (M.map (algebraMap F E)).evalIdentity_2 ∘ co := by
    rw [evalIdentityIdentity_4]
    rfl
  rw [hx] at hz
  obtain ⟨b, D, aevalElim_16, hDz⟩ := (hd.formsImpl E (M.map (algebraMap F E)) coeApply z).1 hz
  obtain ⟨⟨-, hDn, -⟩, hDv, Ψ, hiso, -⟩ := aevalElim_16
  refine ⟨D, Ψ, hDv, hDn, hiso, fun p hp => ?_⟩
  have hpr : p ∈ Set.range co := by
    rw [hd.box.1]
    exact Finset.mem_coe.mpr (pMemRangeIcc hg hp)
  obtain ⟨q, rfl⟩ := hpr
  have hle := hPowerSeriesBound q ((hd.box.2.2 q).2 hp)
  rw [← hDz, hd.box.2.1 q] at hle
  rw [← map_pow, ← zpow_natCast, Int.toNat_of_nonneg (expBoundPos_3 hg hp).le]
  exact hle

private theorem isNonarchimedeanSmall_2 (hS : NormedAddCommGroupInnerProduct_4) (hg : 0 < g) {F E : Type} [Field F] [Field E]
    [CharZero E] [Algebra F E] {A : Subalgebra F F⸨X⸩} {χ : Fin n → A →ₐ[F] F} {M : CellData F g n}
    (hdisc : ∀ (D : CellData E g n) (Ψ : E⸨X⸩ ≃ₐ[E] E⸨X⸩) (μ : E) (v : AbsoluteValue E ℝ), D.IsAdmissibleImpl →
      (M.map (algebraMap F E)).subsemiringDep D 1 Ψ → μ ≠ 0 → (∀ j ∈ Set.Icc (2 * g) (4 * g),
        (∀ w : ℕ, v (μ ^ w * D.c j w) ≤ 1) ∧ ∀ i, v (μ ^ j * D.val i j) ≤ 1) →
          ∃ ι : A →ₐ[F] E⸨X⸩, IsMarkedDisc g χ v ι μ)
    {D : CellData E g n} {Ψ : E⸨X⸩ ≃ₐ[E] E⸨X⸩} (hD : D.IsAdmissibleImpl) (hDn : D.SubMatrixLowRelEqCases)
    (algebraMapInProof_159 : (M.map (algebraMap F E)).subsemiringDep D 1 Ψ) (v : AbsoluteValue E ℝ) {a : E} (ha : a ≠ 0)
    (prodMulDistribHprod : ∀ p ∈ icc_3 g n, v (D.evalIdentity_2 p) ≤ v a ^ p.expBound.toNat) :
    ((∀ m : ℕ, v m = m) → ∃ ι : A →ₐ[F] E⸨X⸩, IsMarkedDisc g χ v ι (a * 2 ^ 2 ^ (4 * g + 4) ^ 2)⁻¹) ∧
      (IsNonarchimedean v → ∃ ι : A →ₐ[F] E⸨X⸩, IsMarkedDisc g χ v ι ((small g : E) ^ 2 * a⁻¹)) := by
  obtain ⟨-, -, -, -, hscImpl, -⟩ := hS.genusInProof E g D.toMvPolynomialPolynomialConstBallData hD.1
  obtain ⟨D', Θ, hValueEqZero_35, hDs, -, -, -, hBaseChangeIdentity_4, -⟩ := hscImpl (Units.mk0 a ha)⁻¹
  have hcoefImpl : ∀ (j w : ℕ), D.c j w = a ^ w * D'.c j w := by
    intro j w
    rw [hDs.2 j w, zpow_natCast, Units.val_pow_eq_pow_val, Units.val_inv_eq_inv_val, Units.val_mk0, inv_pow,
      ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ ha), one_mul]
  have hva : 0 < v a := v.pos ha
  have hCardEqHY : ∀ p ∈ GenusImpl.icc_3 g, v (D'.c p.1 p.2) ≤ 1 := by
    intro p hp
    have h := prodMulDistribHprod (Sum.inl p) (Finset.inl_mem_disjSum.2 hp)
    change v (D.c p.1 p.2) ≤ v a ^ p.2.toNat at h
    rcases p with ⟨j, w⟩
    have hw : 1 ≤ w := (Finset.mem_Icc.1 (Finset.mem_product.1 hp).2).1
    obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ w)
    simp only [Int.toNat_natCast] at h ⊢
    rw [hcoefImpl, map_mul, map_pow] at h
    have hpowImpl : 0 < v a ^ m := pow_pos hva _
    nlinarith
  have hvalImpl : ∀ i, ∀ j ∈ Set.Icc (2 * g) (4 * g), v (D.val i j) ≤ v a ^ j := by
    intro i j hj
    have hmem : (Sum.inr (i, j) : CardCarrier n) ∈ icc_3 g n := by
      simp only [icc_3, Finset.inr_mem_disjSum, Finset.mem_product, Finset.mem_Icc, Finset.mem_univ, true_and]
      exact ⟨hj.1, by have := hj.2; omega⟩
    have h := prodMulDistribHprod _ hmem
    change v (D.val i j) ≤ v a ^ ((j : ℤ)).toNat at h
    rwa [Int.toNat_natCast] at h
  have hch := hS.extensionsInProof_7 E v g D' hg hValueEqZero_35 (hBaseChangeIdentity_4 hDn) hCardEqHY
  have hsmImpl : (small g : E) ≠ 0 := Nat.cast_ne_zero.2 (by unfold small; exact (Nat.factorial_pos _).ne')
  refine ⟨fun hvImpl => ?_, fun hvImpl => ?_⟩
  · have hK : (2 : E) ^ 2 ^ (4 * g + 4) ^ 2 ≠ 0 := pow_ne_zero _ two_ne_zero
    have hv2Impl : v (2 : E) = 2 := by simpa using hvImpl 2
    have hValueEqZero_23 : v ((2 : E) ^ 2 ^ (4 * g + 4) ^ 2) = (2 : ℝ) ^ 2 ^ (4 * g + 4) ^ 2 := by rw [map_pow, hv2Impl]
    have hK1 : (1 : ℝ) ≤ 2 ^ 2 ^ (4 * g + 4) ^ 2 := one_le_pow₀ (by norm_num)
    refine hdisc D Ψ _ v hD algebraMapInProof_159 (inv_ne_zero (mul_ne_zero ha hK)) fun j hj => ⟨fun w => ?_, fun i => ?_⟩
    · have hj' : j ∈ Set.Icc (2 * g) (4 * g + 1) := ⟨hj.1, by have := hj.2; omega⟩
      have hb := (hch j hj' w).1 fun m hm => by rw [hvImpl]; exact_mod_cast hm
      have heq : ((a * 2 ^ 2 ^ (4 * g + 4) ^ 2)⁻¹) ^ w * (a ^ w * D'.c j w) =
          (((2 : E) ^ 2 ^ (4 * g + 4) ^ 2) ^ w)⁻¹ * D'.c j w := by
        rw [inv_pow, mul_pow, mul_inv, ← mul_assoc, mul_comm ((a ^ w)⁻¹), mul_assoc _ ((a ^ w)⁻¹),
          inv_mul_cancel₀ (pow_ne_zero _ ha), mul_one]
      rw [hcoefImpl, heq, map_mul, map_inv₀, map_pow, hValueEqZero_23, inv_mul_le_iff₀ (by positivity), mul_one]
      exact hb
    · have h := hvalImpl i j hj
      rw [map_mul, map_pow, map_inv₀, map_mul, hValueEqZero_23, inv_pow, inv_mul_le_iff₀ (by positivity), mul_one, mul_pow]
      calc v (D.val i j) ≤ v a ^ j := h
        _ = v a ^ j * 1 := (mul_one _).symm
        _ ≤ v a ^ j * (2 ^ 2 ^ (4 * g + 4) ^ 2) ^ j :=
          mul_le_mul_of_nonneg_left (one_le_pow₀ hK1) (by positivity)
  · have hs1 : v (small g : E) ≤ 1 := IsNonarchimedean.apply_natCast_le_one (by simp) (by simp) hvImpl
    refine hdisc D Ψ _ v hD algebraMapInProof_159 (mul_ne_zero (pow_ne_zero 2 hsmImpl) (inv_ne_zero ha)) fun j hj =>
      ⟨fun w => ?_, fun i => ?_⟩
    · have hj' : j ∈ Set.Icc (2 * g) (4 * g + 1) := ⟨hj.1, by have := hj.2; omega⟩
      have hb := (hch j hj' w).2 hvImpl
      have heq : ((small g : E) ^ 2 * a⁻¹) ^ w * (a ^ w * D'.c j w) = (small g : E) ^ (2 * w) * D'.c j w := by
        rw [mul_pow, inv_pow, ← pow_mul, mul_assoc, ← mul_assoc ((a ^ w)⁻¹), inv_mul_cancel₀ (pow_ne_zero _ ha),
          one_mul]
      rw [hcoefImpl, heq, map_mul, map_pow, mul_comm]
      exact hb
    · have h := hvalImpl i j hj
      rw [map_mul, map_pow, map_mul, map_pow, map_inv₀, mul_pow, inv_pow, mul_assoc]
      have h1 : (v a ^ j)⁻¹ * v (D.val i j) ≤ 1 := by
        rw [inv_mul_le_iff₀ (by positivity), mul_one]
        exact h
      have h2 : (v (small g : E) ^ 2) ^ j ≤ 1 := pow_le_one₀ (by positivity) (pow_le_one₀ (v.nonneg _) hs1)
      exact (mul_le_mul h2 h1 (by positivity) zero_le_one).trans_eq (one_mul 1)

private theorem nIdentity_6 {E : Type} [Field E] (v : InfinitePlace E) (m : ℕ) : v m = m := by
  rw [← v.norm_embedding_eq, map_natCast, Complex.norm_natCast]

private theorem supportEqFinrank_2 {E : Type} [Field E] [NumberField E] {m : ℕ} (hm : m ≠ 0) :
    (Function.support fun w : FinitePlace E => Real.log (w m)).Finite ∧
      ∑ᶠ w : FinitePlace E, Real.log (w m) = -(finrank ℚ E * Real.log m) := by
  have hx : (m : E) ≠ 0 := Nat.cast_ne_zero.mpr hm
  have hfin : (Function.mulSupport fun w : FinitePlace E => w m).Finite := FinitePlace.hasFiniteMulSupport hx
  have hsub : (Function.support fun w : FinitePlace E => Real.log (w m)) ⊆ hfin.toFinset := by
    intro w hw
    simp only [Set.Finite.coe_toFinset, Function.mem_mulSupport, Function.mem_support] at hw ⊢
    intro h
    apply hw
    rw [h, Real.log_one]
  refine ⟨hfin.toFinset.finite_toSet.subset hsub, ?_⟩
  rw [finsum_eq_sum_of_support_subset _ hsub, ← Real.log_prod fun w _ => (FinitePlace.pos_iff.mpr hx).ne',
    ← finprod_eq_prod_of_mulSupport_subset _ (by simp), FinitePlace.prod_eq_inv_abs_norm hx]
  have hq : (m : E) = algebraMap ℚ E (m : ℚ) := by simp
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
  intro hE hML htable hgood algebraMapAdjoinRoot g n r ε B hg hAevalIdentity_6 F _ _ hr A χ S hA hχ hred
  obtain ⟨M, hMf, hMg, hmodImpl, hdisc⟩ := algebraMapAdjoinRoot F g n A χ hg hA hχ
  obtain ⟨Q, co, cell, hdesc, hQ⟩ := hAevalIdentity_6 M.cardLeDistBound ⟨hMf.1.1.card, hMf.1.1.range⟩
  have hptImpl : Q.IsPointInProof (M.evalIdentity_2 ∘ co) := ((htable g n M.cardLeDistBound Q co cell hg hdesc F).1 M hMf).1.2 hMg
  have hoff : Q.AlgebraicNumbersFixedClassesPadic (M.evalIdentity_2 ∘ co) (S : Set (FinitePlace F)) :=
    hgood g n M.cardLeDistBound Q co cell hg hdesc F M S hMf fun w hw => hmodImpl w (hred w hw)
  obtain ⟨E, _, _, _, a, b, ha, hb, hfin, hsum⟩ := hQ F hr (M.evalIdentity_2 ∘ co) S hptImpl S.finite_toSet hoff
  have hAlgebraMapIdentity_8 := hE.cells.rootIff.genusInProof
  have hinf : ∀ v : InfinitePlace E,
      ∃ ι : A →ₐ[F] E⸨X⸩, IsMarkedDisc g χ v.1 ι (a v * 2 ^ 2 ^ (4 * g + 4) ^ 2)⁻¹ := by
    intro v
    obtain ⟨ha0, D, Ψ, hD, hDn, algebraMapInProof_159, prodMulDistribHprod⟩ := aNeIsAdmissible hAlgebraMapIdentity_8 hML hg hdesc hMf v.1 (a v) (ha v)
    exact (isNonarchimedeanSmall_2 hE.cells.rootIff hg (hdisc E) hD hDn algebraMapInProof_159 v.1 ha0 prodMulDistribHprod).1
      (nIdentity_6 v)
  have hProdEqEquiv : ∀ v : FinitePlace E, ∃ ι : A →ₐ[F] E⸨X⸩, IsMarkedDisc g χ v.1 ι ((small g : E) ^ 2 * (b v)⁻¹) := by
    intro v
    obtain ⟨ha0, D, Ψ, hD, hDn, algebraMapInProof_159, prodMulDistribHprod⟩ := aNeIsAdmissible hAlgebraMapIdentity_8 hML hg hdesc hMf v.1 (b v) (hb v)
    exact (isNonarchimedeanSmall_2 hE.cells.rootIff hg (hdisc E) hD hDn algebraMapInProof_159 v.1 ha0 prodMulDistribHprod).2
      fun x y => FinitePlace.add_le v x y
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
    rw [finsum_sub_distrib (hsupp.subset fun v hvImpl => right_ne_zero_of_mul hvImpl) hFinitePlaceIdentity_7, ← mul_finsum, hprodImpl]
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

end Arithmetic.MilnorWood.MarkedCurves.ProofTable
