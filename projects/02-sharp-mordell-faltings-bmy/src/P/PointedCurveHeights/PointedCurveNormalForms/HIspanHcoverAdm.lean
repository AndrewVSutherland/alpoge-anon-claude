import P.PointedCurveHeights.PointedCurveNormalForms.ExtensionsNormalForm

noncomputable section

open scoped LaurentSeries
open IsLocalRing HahnSeries

namespace Arithmetic.MilnorWood.GenusImpl.NormalForms

variable {R R' R'' : Type} [CommRing R] [CommRing R'] [CommRing R''] {g : ℕ}

private theorem arithmeticGenusEq_6 (C : MvPolynomialPolynomialConstBallData R g) (ρ : R →+* R') (j : ℕ) (w : ℤ) :
    (C.map ρ).c j w = ρ (C.c j w) := rfl

private theorem arithmeticGenusEq_2 (C : MvPolynomialPolynomialConstBallData R g) (ρ : R →+* R') (σ : R' →+* R'') :
    (C.map ρ).map σ = C.map (σ.comp ρ) := rfl

private theorem cIdentity_18 {C₁ C₂ : MvPolynomialPolynomialConstBallData R g} (hg : C₁.cardLeDistBound = C₂.cardLeDistBound) (hc : ∀ j w, C₁.c j w = C₂.c j w) :
    C₁ = C₂ := by
  obtain ⟨S₁, f₁⟩ := C₁
  obtain ⟨S₂, f₂⟩ := C₂
  obtain rfl : S₁ = S₂ := hg
  congr
  funext j
  ext n
  have h := hc j (n + j)
  simpa [MvPolynomialPolynomialConstBallData.c] using h

private theorem singleIdentity_129 (ρ : R →+* R') : (single (1 : ℤ) (1 : R)).map ρ = single 1 1 := by
  ext n
  simp only [map_coeff, coeff_single]
  split_ifs <;> simp

private theorem coeffIdentity_43 (s : Finset ℕ) (a : ℕ → R) (f : ℕ → R⸨X⸩) (n : ℤ) :
    (∑ l ∈ s, a l • f l).coeff n = ∑ l ∈ s, a l * (f l).coeff n := by
  rw [coeff_sum]
  simp [coeff_smul]

private theorem coeffEqZero_45 (y : R⸨X⸩) : ∃ N : ℕ, ∀ l : ℕ, N ≤ l → y.coeff (-(l : ℤ)) = 0 :=
  ⟨(-y.order).toNat + 1, fun l hl => coeff_eq_zero_of_lt_order (by omega)⟩

private theorem yEqRange (hS : NormedAddCommGroupInnerProduct_4) {C : MvPolynomialPolynomialConstBallData R g} (hC : C.IsAdmissibleImpl) {y : R⸨X⸩} (hy : y ∈ C.ring)
    {N : ℕ} (hN : ∀ l : ℕ, N ≤ l → y.coeff (-(l : ℤ)) = 0) :
    y = ∑ l ∈ Finset.range N, y.coeff (-(l : ℤ)) • C.f l := by
  conv_lhs => rw [((hS.genusInProof R g C hC).1 y).1 hy]
  refine finsum_eq_sum_of_support_subset _ fun l hl => ?_
  rw [Finset.coe_range, Set.mem_Iio]
  by_contra h
  exact hl (by show y.coeff (-(l : ℤ)) • C.f l = 0; rw [hN l (not_lt.1 h), zero_smul])

private theorem zMembership_36 (hS : NormedAddCommGroupInnerProduct_4) {C : MvPolynomialPolynomialConstBallData R g} (hC : C.IsAdmissibleImpl) {φ : R →+* R'}
    (hφ : Function.Injective φ) {z : R⸨X⸩} (hz : z.map φ ∈ (C.map φ).ring) : z ∈ C.ring := by
  obtain ⟨N, hN⟩ := coeffEqZero_45 z
  have hWittVectorIdentity_10 := ((hS.genusInProof R g C hC).2.2.2.2.2.1 R' φ).1
  have hSumIdentity_37 := yEqRange hS hWittVectorIdentity_10 hz (N := N) fun l hl => by simp [hN l hl]
  have hw : ∑ l ∈ Finset.range N, z.coeff (-(l : ℤ)) • C.f l ∈ C.ring :=
    Subalgebra.sum_mem _ fun l _ => aMembership_4 _ _ (Algebra.subset_adjoin ⟨l, rfl⟩)
  convert hw
  ext n
  apply hφ
  have h := congrArg (fun y : R'⸨X⸩ => y.coeff n) hSumIdentity_37
  simp only [map_coeff, coeffIdentity_43] at h ⊢
  rw [h, map_sum]
  simp [MvPolynomialPolynomialConstBallData.map]

private theorem adjoinLeGenusLe (hS : NormedAddCommGroupInnerProduct_4) {C₁ C₂ : MvPolynomialPolynomialConstBallData R g} (h₂ : C₂.IsAdmissibleImpl) (h : C₁.ring ≤ C₂.ring)
    (ρ : R →+* R') : (C₁.map ρ).ring ≤ (C₂.map ρ).ring :=
  Algebra.adjoin_le (by
    rintro _ ⟨j, rfl⟩
    exact ((hS.genusInProof R g C₂ h₂).2.2.2.2.2.1 R' ρ).2.2.2.1 _ (h (Algebra.subset_adjoin ⟨j, rfl⟩)))

private theorem subsemiringDepC (hS : NormedAddCommGroupInnerProduct_4) {C₁ C₂ C₂' C₃ : MvPolynomialPolynomialConstBallData R g} {μ ν κ : Rˣ} {Φ Ψ : R⸨X⸩ ≃ₐ[R] R⸨X⸩}
    (h₁ : C₁.subsemiringDep C₂ μ Φ) (h₂ : C₂'.subsemiringDep C₃ ν Ψ) (hr : C₂.ring = C₂'.ring) (hκ : μ * ν = κ) :
    C₁.subsemiringDep C₃ κ (Φ.trans Ψ) := by
  refine ⟨hκ ▸ (((hS.genusInProof_2 R).2 μ).2 Φ h₁.1).2.1 ν Ψ h₂.1, ?_⟩
  have hc : ((Φ.trans Ψ : R⸨X⸩ ≃ₐ[R] R⸨X⸩) : R⸨X⸩ →ₐ[R] R⸨X⸩) = (Ψ : R⸨X⸩ →ₐ[R] R⸨X⸩).comp Φ := rfl
  rw [hc, ← Subalgebra.map_map, h₁.2, hr, h₂.2]

private theorem nEq (hS : NormedAddCommGroupInnerProduct_4) {C₁ C₂ : MvPolynomialPolynomialConstBallData R g} {μ : Rˣ} {Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩}
    (h : C₁.subsemiringDep C₂ μ Φ) : C₂.subsemiringDep C₁ μ⁻¹ Φ.symm := by
  refine ⟨(((hS.genusInProof_2 R).2 μ).2 Φ h.1).1, ?_⟩
  rw [← h.2, Subalgebra.map_map]
  convert Subalgebra.map_id C₁.ring
  ext y
  simp

private theorem existsSubsemiringDepUnits (hS : NormedAddCommGroupInnerProduct_4) {C₁ C₂ : MvPolynomialPolynomialConstBallData R g} {μ : Rˣ} {Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩}
    (h₁ : C₁.IsAdmissibleImpl) (h₂ : C₂.IsAdmissibleImpl) (h : C₁.subsemiringDep C₂ μ Φ) (ρ : R →+* R') :
    ∃ Φ' : R'⸨X⸩ ≃ₐ[R'] R'⸨X⸩, (C₁.map ρ).subsemiringDep (C₂.map ρ) (Units.map (ρ : R →* R') μ) Φ' ∧
      ∀ y : R⸨X⸩, Φ' (y.map ρ) = (Φ y).map ρ := by
  obtain ⟨Φ', latticeInProof_18, hy⟩ := (((hS.genusInProof_2 R).2 μ).2 Φ h.1).2.2.1 R' ρ
  exact ⟨Φ', ((hS.genusInProof R g C₁ h₁).2.2.2.2.2.1 R' ρ).2.2.2.2 C₂ μ Φ Φ' h₂ h latticeInProof_18 hy, hy⟩

private theorem coeffEqZero_99 (hS : NormedAddCommGroupInnerProduct_4) {C : MvPolynomialPolynomialConstBallData R g} (hC : C.IsAdmissibleImpl) (he : C.ValuationSubringMvPolynomial) {y : R⸨X⸩}
    (hy : y ∈ C.ring) {i : ℕ} (hi : i ∈ C.cardLeDistBound) (hlowImpl : ∀ n < -(i : ℤ), y.coeff n = 0) :
    y.coeff (-(i : ℤ)) = 0 := by
  have hN : ∀ l : ℕ, i + 1 ≤ l → y.coeff (-(l : ℤ)) = 0 := fun l hl => hlowImpl _ (by omega)
  rw [yEqRange hS hC hy hN, coeffIdentity_43]
  refine Finset.sum_eq_zero fun l hl => ?_
  rw [Finset.mem_range] at hl
  rcases Nat.lt_succ_iff_lt_or_eq.1 hl with hl | rfl
  · have h0 := he l ((l : ℤ) - i) (by omega)
    rw [MvPolynomialPolynomialConstBallData.c, show (l : ℤ) - i - l = -(i : ℤ) by ring] at h0
    rw [h0, mul_zero]
  · rw [hC.zero _ hi, HahnSeries.coeff_zero, mul_zero]

private theorem hCSubsetAdjoin {k : Type} [Field k] (hS : NormedAddCommGroupInnerProduct_4) {C₁ C₂ : MvPolynomialPolynomialConstBallData k g} {μ : kˣ}
    {Φ : k⸨X⸩ ≃ₐ[k] k⸨X⸩} (h₁ : C₁.IsAdmissibleImpl) (h₂ : C₂.IsAdmissibleImpl) (he : C₁.ValuationSubringMvPolynomial) (hOrderDistinct : C₂.cardLeDistBound = C₁.cardLeDistBound)
    (h : C₁.subsemiringDep C₂ μ Φ) : C₂.ValuationSubringMvPolynomial := by
  intro j w hw
  by_contra hNeInProof
  have hy0 : C₂.f j ≠ 0 := fun h0 => hNeInProof (by rw [MvPolynomialPolynomialConstBallData.c, h0, HahnSeries.coeff_zero])
  obtain ⟨i, hi⟩ : ∃ i : ℕ, (C₂.f j).order = -(i : ℤ) := by
    have hm : (C₂.f j).order ≤ w - j := order_le_of_coeff_ne_zero hNeInProof
    exact ⟨(-(C₂.f j).order).toNat, by omega⟩
  have hm : (C₂.f j).order ≤ w - j := order_le_of_coeff_ne_zero hNeInProof
  have hlead : (C₂.f j).coeff (-(i : ℤ)) ≠ 0 := hi ▸ (mt coeff_order_eq_zero.1 hy0)
  by_cases hig : i ∈ C₂.cardLeDistBound
  · have hyr : C₂.f j ∈ C₂.ring := Algebra.subset_adjoin ⟨j, rfl⟩
    rw [← h.2] at hyr
    obtain ⟨z, hz, hzy⟩ := Subalgebra.mem_map.1 hyr
    change Φ z = C₂.f j at hzy
    have hz0Impl : z ≠ 0 := by
      rintro rfl
      exact hy0 (by rw [← hzy, map_zero])
    have hc := h.1 z.order z fun n hn => coeff_eq_zero_of_lt_order hn
    rw [hzy] at hc
    have hne' : (C₂.f j).coeff z.order ≠ 0 := by
      rw [hc.2]
      exact mul_ne_zero (Units.ne_zero _) ((mt coeff_order_eq_zero.1 hz0Impl))
    have hle : (C₂.f j).order ≤ z.order := order_le_of_coeff_ne_zero hne'
    have hgeImpl : z.order ≤ (C₂.f j).order := by
      by_contra hlt
      exact (mt coeff_order_eq_zero.1 hy0) (hc.1 _ (not_le.1 hlt))
    have hzi : z.order = -(i : ℤ) := by omega
    refine (mt coeff_order_eq_zero.1 hz0Impl) ?_
    rw [hzi]
    exact coeffEqZero_99 hS h₁ he hz (hOrderDistinct ▸ hig) fun n hn => coeff_eq_zero_of_lt_order (hzi ▸ hn)
  · have hj : j ∉ C₂.cardLeDistBound := fun hOrderEqBy => hy0 (h₂.zero j hOrderEqBy)
    have h0 := h₂.mvPolynomialEqCoeff j hj i hig
    simp only [show i ≠ j by omega, ↓reduceIte] at h0
    exact hlead h0

private theorem existsBaseChangeToAffine {φ : R →+* R'} (hφ : Function.Injective φ) (y : R'⸨X⸩)
    (h : ∀ n, y.coeff n ∈ φ.range) : ∃ u : R⸨X⸩, u.map φ = y := by
  choose c hc using h
  refine ⟨⟨c, y.isPWO_support.mono fun n hn h0 => hn ?_⟩, ?_⟩
  · apply hφ
    rw [hc, h0, map_zero]
  · ext n
    exact hc n

private theorem xMemAlgebraMap_7 {O K O' L : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [Field K] [Algebra O K] [IsFractionRing O K] [CommRing O'] [IsLocalRing O'] [Field L]
    (ρ : O →+* O') (hρ : (maximalIdeal O).map ρ ≤ maximalIdeal O') (σ : O' →+* L) (hσ : Function.Injective σ)
    (τ : K →+* L) (hτ : ∀ x, τ (algebraMap O K x) = σ (ρ x)) {x : K} {y : O'} (hxy : τ x = σ y) :
    x ∈ (algebraMap O K).range := by
  rcases ValuationRing.isInteger_or_isInteger O x with ⟨t, ht⟩ | ⟨t, ht⟩
  · exact ⟨t, ht⟩
  by_cases hx : x = 0
  · exact ⟨0, by simp [hx]⟩
  by_cases hu : IsUnit t
  · refine ⟨↑hu.unit⁻¹, ?_⟩
    have h1 : x⁻¹ * algebraMap O K ↑hu.unit⁻¹ = 1 := by
      rw [← ht, ← map_mul, IsUnit.mul_val_inv, map_one]
    apply mul_left_cancel₀ (inv_ne_zero hx)
    rw [h1, inv_mul_cancel₀ hx]
  · exfalso
    have hMaximalIdealEqIdeal : ρ t ∈ maximalIdeal O' := hρ (Ideal.mem_map_of_mem ρ ((mem_maximalIdeal t).2 hu))
    have h1 : σ (ρ t * y) = σ 1 := by
      rw [map_mul, ← hτ, ht, ← hxy, ← map_mul, inv_mul_cancel₀ hx, map_one, map_one]
    exact (mem_maximalIdeal _).1 hMaximalIdealEqIdeal (IsUnit.of_mul_eq_one _ (hσ h1))

theorem hIspanHcoverAdm : ModelCondition_8 := by
  intro hS hSLImpl hIspan hH hE hM O K ι _ _ _ _ _ _ g C C' D μ Φ hg finsuppSingle_53 hcoverAdm hslImpl hDv hiso
  classical
  have hAlgebraMapIdentity_8 := hS.genusInProof
  have extInProof_5 := hS.genusInProof_2
  set φ := algebraMap O K with hDerivativeIdentity_4
  have hφ : Function.Injective φ := IsFractionRing.injective O K
  have algebraMapInProof_152 := (hAlgebraMapIdentity_8 O g D hDv).2.2.2.2.2.1 K φ
  have hOrder_12 := algebraMapInProof_152.1
  obtain ⟨D₀, hExtra_5, hOrder_24, hOrder_21⟩ := hM O K g (D.map φ) hg hOrder_12
    (fun j hj => ⟨(D.map φ).f j, Algebra.subset_adjoin ⟨j, rfl⟩,
      (hAlgebraMapIdentity_8 K g _ hOrder_12).2.1 j hj.1, fun n => ⟨(D.f j).coeff n, rfl⟩⟩)
    (fun h _ => ⟨1, one_ne_zero, fun n => ⟨(D.f h).coeff n, by rw [one_smul]; rfl⟩⟩)
  have hOrder_9 := ((hAlgebraMapIdentity_8 O g D₀ hExtra_5).2.2.2.2.2.1 K φ).1
  obtain ⟨O', _, _, _, _, ρ, integrableInProof_22, primesInProof_24, -⟩ := (hE O).1
  have hMaximalIdealIdentity_3 : ∀ x, x ∈ maximalIdeal O → ρ x ∈ maximalIdeal O' := fun x hx =>
    primesInProof_24 ▸ Ideal.mem_map_of_mem ρ hx
  have hMaximalIdealIdentity_5 : ∀ x, ρ x ∈ maximalIdeal O' → x ∈ maximalIdeal O := fun x hx =>
    (mem_maximalIdeal x).2 fun hu => (mem_maximalIdeal _).1 hx (hu.map ρ)
  have hComapMembership := (hAlgebraMapIdentity_8 O g D₀ hExtra_5).2.2.2.2.2.1 O' ρ
  have hIsUnitIdentity_2 : IsUnit (small g : O') := by simpa using finsuppSingle_53.map ρ
  have hResidueEqBy_3 : ((D₀.map ρ).map (residue O')).ValuationSubringMvPolynomial := by
    intro j w hw
    have h0 := hOrder_21 j w hw
    rw [arithmeticGenusEq_6, residue_eq_zero_iff] at h0 ⊢
    exact hMaximalIdealIdentity_3 _ h0
  obtain ⟨b, E, ⟨⟨-, hVolumeBound, naturalInProof_39, Φ₁, hΦ₁, -⟩, primesInProof_23, hDenEqOne⟩⟩ := hH O' g (D₀.map ρ) hg hIsUnitIdentity_2 hComapMembership.1 hResidueEqBy_3
  let L := FractionRing O'
  let σ := algebraMap O' L
  have hσ : Function.Injective σ := IsFractionRing.injective O' L
  have hNormBound_2 : Function.Injective (σ.comp ρ) := hσ.comp integrableInProof_22
  let τ : K →+* L := IsFractionRing.lift hNormBound_2
  have hτ : ∀ x, τ (φ x) = σ (ρ x) := IsFractionRing.lift_algebraMap hNormBound_2
  have hAevalIdentity_53 : τ.comp φ = σ.comp ρ := RingHom.ext hτ
  have hIsUnitEqCastNeZero : IsUnit (small g : L) := by simpa using hIsUnitIdentity_2.map σ
  have hPowEqMulLeMul := (hAlgebraMapIdentity_8 K g C hcoverAdm).2.2.2.2.2.1 L τ
  obtain ⟨Φ₂, hΦ₂, -⟩ := existsSubsemiringDepUnits hS hcoverAdm hOrder_12 hiso τ
  have hr₁ : ((D.map φ).map τ).ring = ((D₀.map ρ).map σ).ring := by
    rw [arithmeticGenusEq_2 D₀ ρ σ, ← hAevalIdentity_53, ← arithmeticGenusEq_2]
    exact le_antisymm (adjoinLeGenusLe hS hOrder_9 hOrder_24.ge τ) (adjoinLeGenusLe hS hOrder_12 hOrder_24.le τ)
  obtain ⟨Φ₃, hΦ₃, hOrder_23⟩ := existsSubsemiringDepUnits hS hComapMembership.1 hVolumeBound hΦ₁ σ
  have liminfInProof := (hAlgebraMapIdentity_8 O' g E hVolumeBound).2.2.2.2.2.1 L σ
  obtain ⟨G, hOneNeZero, hEqInProof_36, hMvPolynomialEqZero, hArtinLSeriesIdentity_6, -, hGj, encodeInProof_9, -⟩ :=
    (hAlgebraMapIdentity_8 L g (E.map σ) liminfInProof.1).2.2.2.2.1 (Units.map (τ : K →* L) μ)⁻¹
  have inclInProof_2 : (C.map τ).subsemiringDep G 1 ((Φ₂.trans Φ₃).trans hOneNeZero) :=
    subsemiringDepC hS (subsemiringDepC hS hΦ₂ hΦ₃ hr₁ (κ := Units.map (τ : K →* L) μ) (by simp)) hArtinLSeriesIdentity_6 rfl (by simp)
  have hLeMulOfOneLeRightIdentity_4 : G.SubMatrixLowRelEqCases := encodeInProof_9 (liminfInProof.2.2.1 primesInProof_23)
  obtain ⟨b', hb', -⟩ := (hSLImpl L g (C.map τ) hg hIsUnitEqCastNeZero hPowEqMulLeMul.1).2 G _ hEqInProof_36 inclInProof_2 hLeMulOfOneLeRightIdentity_4.1
  have hIsUnitIdentity_19 : IsUnit G.arithmeticEqMvPolynomial := by rw [hGj, liminfInProof.2.1]; exact hDenEqOne.map σ
  obtain ⟨a, ha⟩ := hslImpl.2 L τ G.cardLeDistBound b' G ⟨hb', hLeMulOfOneLeRightIdentity_4, hIsUnitIdentity_19⟩
  obtain ⟨b₀, ⟨⟨-, isAdmissibleInProof_14, -, hHv_2, hHv_3, -⟩, -, -⟩⟩ := hslImpl.1 a
  obtain ⟨H, hOrder_17, hHEqSpan, hHs, hAevalDistinctIdentity_3, -⟩ := (hAlgebraMapIdentity_8 K g (C' a) isAdmissibleInProof_14).2.2.2.2.1 μ
  have hPeriodicIdentity_2 : ∀ j w, τ (H.c j w) = σ (E.c j w) := by
    intro j w
    have hμ : τ ((μ ^ w : Kˣ) : K) = ((Units.map (τ : K →* L) μ ^ w : Lˣ) : L) := by
      rw [← map_zpow]; rfl
    rw [hHs.2 j w, map_mul, ← arithmeticGenusEq_6, ← ha, hMvPolynomialEqZero.2 j w, arithmeticGenusEq_6, hμ, ← mul_assoc, ← Units.val_mul,
      ← mul_zpow, mul_inv_cancel, one_zpow, Units.val_one, one_mul]
  obtain ⟨D', hValueEqZero_35, hOrder_20, -⟩ := (hAlgebraMapIdentity_8 K g H hHEqSpan).2.2.2.2.2.2 O φ hφ fun j w =>
    xMemAlgebraMap_7 ρ primesInProof_24.le σ hσ τ hτ (hPeriodicIdentity_2 j w)
  have hOrder_13 : ∀ j w, ρ (D'.c j w) = E.c j w := by
    intro j w
    apply hσ
    rw [← hτ, ← arithmeticGenusEq_6 D' φ, hOrder_20, hPeriodicIdentity_2]
  have hOrder_10 : D'.map ρ = E := by
    refine cIdentity_18 ?_ fun j w => hOrder_13 j w
    change (D'.map φ).cardLeDistBound = (E.map σ).cardLeDistBound
    rw [hOrder_20, hHs.1]
    change ((C' a).map τ).cardLeDistBound = _
    rw [← ha, hMvPolynomialEqZero.1]
  obtain ⟨hResidue_11, hResidue_8, -⟩ := existsSubsemiringDepUnits hS hComapMembership.1 hVolumeBound hΦ₁ (residue O')
  have naturalInProof_42 : (E.map (residue O')).ValuationSubringMvPolynomial :=
    hCSubsetAdjoin hS ((hAlgebraMapIdentity_8 O' g _ hComapMembership.1).2.2.2.2.2.1 _ (residue O')).1
      ((hAlgebraMapIdentity_8 O' g E hVolumeBound).2.2.2.2.2.1 _ (residue O')).1 hResidueEqBy_3 naturalInProof_39 hResidue_8
  have hResidueEqBy : (D'.map (residue O)).ValuationSubringMvPolynomial := by
    intro j w hw
    have h0 := naturalInProof_42 j w hw
    rw [arithmeticGenusEq_6, residue_eq_zero_iff, ← hOrder_13] at h0
    rw [arithmeticGenusEq_6, residue_eq_zero_iff]
    exact hMaximalIdealIdentity_5 _ h0
  have hOrder_2 := (hAlgebraMapIdentity_8 O g D' hValueEqZero_35).2.2.2.2.2.1 K φ
  set orderInProof_41 := (Φ.symm.trans hHv_2).trans hOrder_17 with orderInProof_43
  have hPowBound_100 : (D.map φ).subsemiringDep (D'.map φ) 1 orderInProof_41 := by
    rw [hOrder_20]
    exact subsemiringDepC hS (subsemiringDepC hS (nEq hS hiso) hHv_3 rfl (κ := μ⁻¹) (by simp)) hAevalDistinctIdentity_3 rfl (by simp)
  obtain ⟨hOrder_22, hSingleIdentity_4, hOrder_27⟩ := existsSubsemiringDepUnits hS hOrder_12 hOrder_2.1 hPowBound_100 τ
  have hOrder_3 : (D'.map φ).map τ = E.map σ := by
    rw [arithmeticGenusEq_2, hAevalIdentity_53, ← arithmeticGenusEq_2, hOrder_10]
  have hSubsemiringDepIdentity_5 : ((D.map φ).map τ).subsemiringDep ((D'.map φ).map τ) 1 hOrder_22 := by simpa using hSingleIdentity_4
  have hSubsemiringDepEqBy_4 : ((D.map φ).map τ).subsemiringDep ((D'.map φ).map τ) 1 Φ₃ := by
    rw [hOrder_3]
    exact ⟨by simpa using hΦ₃.1, by rw [hr₁]; exact hΦ₃.2⟩
  have hIsAdmissibleIdentity_3 : ((D.map φ).map τ).IsAdmissibleImpl := ((hAlgebraMapIdentity_8 K g _ hOrder_12).2.2.2.2.2.1 L τ).1
  have hWittVectorIdentity_11 : hOrder_22 = Φ₃ := (hIspan L g _ 1 hIsAdmissibleIdentity_3).1 _ hOrder_22 Φ₃ hg hIsUnitEqCastNeZero.ne_zero hSubsemiringDepIdentity_5 hSubsemiringDepEqBy_4
  have hu : ∀ n, (orderInProof_41 (single 1 1)).coeff n ∈ φ.range := by
    intro n
    refine xMemAlgebraMap_7 ρ primesInProof_24.le σ hσ τ hτ (y := (Φ₁ (single 1 1)).coeff n) ?_
    have h1 := congrArg (fun y => y.coeff n) (hOrder_27 (single 1 1))
    have h2 := congrArg (fun y => y.coeff n) (hOrder_23 (single 1 1))
    simp only [singleIdentity_129, map_coeff] at h1 h2
    rw [← h1, ← h2, hWittVectorIdentity_11]
  obtain ⟨u, hu'⟩ := existsBaseChangeToAffine hφ _ hu
  have hSBound_11 := hPowBound_100.1 1 (single 1 1) fun m hm => coeff_single_of_ne hm.ne
  have hcoeff : ∀ n, φ (u.coeff n) = (orderInProof_41 (single 1 1)).coeff n := fun n => by
    rw [← hu']; rfl
  have hu1 : u.coeff 1 = ((1 : Oˣ) : O) := hφ (by rw [hcoeff, hSBound_11.2]; simp)
  have hu0 : ∀ n < 1, u.coeff n = 0 := fun n hn => hφ (by rw [hcoeff, hSBound_11.1 n hn, map_zero])
  obtain ⟨Ψ, ⟨hΨ, hImageEqBy⟩, -⟩ := hS.extensionsInProof_5 O 1 u hu1 hu0
  obtain ⟨hIntermediateFieldEqSumMem, hOrder_26, hOrder_25⟩ := (((extInProof_5 O).2 1).2 Ψ hΨ).2.2.1 K φ
  have hOrder_15 : hIntermediateFieldEqSumMem = orderInProof_41 := by
    have hex := hS.extensionsInProof_5 K 1 (orderInProof_41 (single 1 1)) (by rw [hSBound_11.2]; simp) hSBound_11.1
    refine hex.unique ⟨by simpa using hOrder_26, ?_⟩ ⟨hPowBound_100.1, rfl⟩
    rw [← singleIdentity_129 φ, hOrder_25, hImageEqBy, hu', singleIdentity_129]
  have hOrder_5 : ∀ y, (Ψ y).map φ = orderInProof_41 (y.map φ) := fun y => by rw [← hOrder_25, hOrder_15]
  refine ⟨a, D', Ψ, hValueEqZero_35, hOrder_20 ▸ hHs, ⟨hΨ, le_antisymm ?_ ?_⟩, hResidueEqBy⟩
  · rintro _ ⟨z, hz, rfl⟩
    apply zMembership_36 hS hValueEqZero_35 hφ
    change (Ψ z).map φ ∈ _
    rw [hOrder_5, ← hPowBound_100.2]
    exact Subalgebra.mem_map.2 ⟨_, algebraMapInProof_152.2.2.2.1 z hz, rfl⟩
  · intro y hy
    have hmem : Ψ.symm y ∈ D.ring := by
      apply zMembership_36 hS hDv hφ
      have hy' : y.map φ ∈ (D'.map φ).ring := hOrder_2.2.2.2.1 y hy
      rw [← hPowBound_100.2] at hy'
      obtain ⟨z, hz, hzy⟩ := Subalgebra.mem_map.1 hy'
      have hz' : (Ψ.symm y).map φ = z := by
        apply orderInProof_41.injective
        rw [← hOrder_5, AlgEquiv.apply_symm_apply]
        exact hzy.symm
      rw [hz']
      exact hz
    exact Subalgebra.mem_map.2 ⟨_, hmem, Ψ.apply_symm_apply y⟩

end Arithmetic.MilnorWood.GenusImpl.NormalForms
