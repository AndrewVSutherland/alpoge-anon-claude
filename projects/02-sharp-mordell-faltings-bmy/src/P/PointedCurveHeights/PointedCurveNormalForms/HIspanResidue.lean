import P.PointedCurveHeights.PointedCurveNormalForms.ExtensionsNormalForm

noncomputable section

open scoped LaurentSeries
open IsLocalRing

namespace Arithmetic.MilnorWood.GenusImpl.NormalForms
open HahnSeries (single)

private theorem arithmeticGenusEq_2 {R R' R'' : Type} [CommRing R] [CommRing R'] [CommRing R''] {g : ℕ} (C : MvPolynomialPolynomialConstBallData R g)
    (ρ : R →+* R') (ρ' : R' →+* R'') : (C.map ρ).map ρ' = C.map (ρ'.comp ρ) := by
  rfl

private theorem subsemiringDepC (hL : CoeffConditionAlgEquivCondition) {R : Type} [CommRing R] {g : ℕ} {C C' C'' : MvPolynomialPolynomialConstBallData R g} {μ ν : Rˣ}
    {Φ Ψ : R⸨X⸩ ≃ₐ[R] R⸨X⸩} (h₁ : C.subsemiringDep C' μ Φ) (h₂ : C'.subsemiringDep C'' ν Ψ) : C.subsemiringDep C'' (μ * ν) (Φ.trans Ψ) := by
  refine ⟨(((hL R).2 μ).2 Φ h₁.1).2.1 ν Ψ h₂.1, ?_⟩
  rw [← h₂.2, ← h₁.2, Subalgebra.map_map]
  rfl

private theorem existsSubsemiringDepUnits (hS : NormedAddCommGroupInnerProduct_4) {R R' : Type} [CommRing R] [CommRing R'] {g : ℕ} {C C' : MvPolynomialPolynomialConstBallData R g} {μ : Rˣ}
    {Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩} (ρ : R →+* R') (hC : C.IsAdmissibleImpl) (hC' : C'.IsAdmissibleImpl) (h : C.subsemiringDep C' μ Φ) :
    ∃ Φ', (C.map ρ).subsemiringDep (C'.map ρ) (Units.map (ρ : R →* R') μ) Φ' := by
  obtain ⟨Φ', latticeInProof_18, hcomm⟩ := (((hS.genusInProof_2 R).2 μ).2 Φ h.1).2.2.1 R' ρ
  exact ⟨Φ', ((hS.genusInProof R g C hC).2.2.2.2.2.1 R' ρ).2.2.2.2 C' μ Φ Φ' hC' h latticeInProof_18 hcomm⟩

private theorem isAdmissibleGenusGt (hS : NormedAddCommGroupInnerProduct_4) (hSLImpl : IsUnitSmallCondition) {K K' ι : Type} [Field K] [Field K'] (ρ : K →+* K')
    {g : ℕ} (hg : 0 < g) (finsuppSingle_53 : IsUnit (small g : K)) {C : MvPolynomialPolynomialConstBallData K g} {C' : ι → MvPolynomialPolynomialConstBallData K g} (hC : C.IsAdmissibleImpl)
    (h : C.CellDataCondition C') : (C.map ρ).CellDataCondition (fun a => (C' a).map ρ) := by
  refine ⟨fun a => ?_, fun L _ ρ' S b D hD => ?_⟩
  · obtain ⟨b, aevalElim_16⟩ := h.1 a
    have hvImpl : (C' a).IsAdmissibleImpl := aevalElim_16.1.2.1
    have hm := (hS.genusInProof K g (C' a) hvImpl).2.2.2.2.2.1 K' ρ
    refine ⟨ρ ∘ b, ((hSLImpl K g C hg finsuppSingle_53 hC).1 _ _ _ aevalElim_16.1).2.2 K' ρ, hm.2.2.1 aevalElim_16.2.1, ?_⟩
    rw [hm.2.1]
    exact aevalElim_16.2.2.map ρ
  · rw [arithmeticGenusEq_2] at hD
    obtain ⟨a, ha⟩ := h.2 L (ρ'.comp ρ) S b D hD
    exact ⟨a, by rw [ha, arithmeticGenusEq_2]⟩

private theorem existsAlgebraMapRange_2 (hS : NormedAddCommGroupInnerProduct_4) {O K : Type} [CommRing O] [IsDomain O] [Field K] [Algebra O K]
    [IsFractionRing O K] {g : ℕ} (hg : 0 < g) (finsuppSingle_53 : IsUnit (small g : O)) {E : MvPolynomialPolynomialConstBallData K g} (hE : E.IsAdmissibleImpl)
    {z : ℕ → K⸨X⸩} (hz : SubmoduleLenCondition g E.ring z)
    (hzw : ∀ j ∈ Set.Icc (2 * g) (4 * g + 1), CoeffCondition_10 ((algebraMap O K).range : Set K) j ((4 * g + 2) ^ 2) (z j))
    (h : ℕ) (hh : h < 2 * g) : ∃ a ≠ (0 : K), LowStepFtopData ((algebraMap O K).range : Set K) (a • E.f h) := by
  classical
  have hIsUnitEqBy_14 : IsUnit (small g : (algebraMap O K).range) := by
    simpa using finsuppSingle_53.map (algebraMap O K).rangeRestrict
  have hgen := (hS.generate K (algebraMap O K).range g E hg hIsUnitEqBy_14 hE).1 z hz hzw
  by_cases hMatrixBound : h ∈ E.cardLeDistBound
  · refine ⟨1, one_ne_zero, fun n => ?_⟩
    rw [hE.zero h hMatrixBound, smul_zero, HahnSeries.coeff_zero]
    exact Subring.zero_mem _
  · obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finset (nonZeroDivisors O)
      ((Finset.range (2 * g * (2 * g + 1) + 1)).image fun w : ℕ => (E.f h).coeff ((w : ℤ) - (2 * g : ℕ)))
    have hb0Impl : algebraMap O K (b : O) ≠ 0 :=
      IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors b.2
    refine ⟨algebraMap O K (b : O), hb0Impl, ?_⟩
    have hmem : E.f h ∈ E.ring := Algebra.subset_adjoin (Set.mem_range_self h)
    refine hgen.2 _ (aMembership_4 _ _ hmem) ?_ ?_
    · intro n hn
      rw [HahnSeries.coeff_smul]
      obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = -(m : ℤ) := ⟨(-n).toNat, by omega⟩
      have hm : m ∉ E.cardLeDistBound := fun hm => by
        have := (hE.range m hm).2
        omega
      rw [hE.mvPolynomialEqCoeff h hMatrixBound m hm]
      simp [show m ≠ h by omega]
    · intro w hw
      rw [HahnSeries.coeff_smul]
      obtain ⟨x, hx⟩ := hb _ (Finset.mem_image.2 ⟨w, Finset.mem_range.2 (by omega), rfl⟩)
      refine ⟨x, ?_⟩
      rw [hx, Algebra.smul_def]
      rfl

private theorem existsIsAdmissibleAlgebraMap (hS : NormedAddCommGroupInnerProduct_4) (hclosedInProof_6 : ModelInProof) (symplecticGroupInProof_20 : ContDiffOnContinuousOnCondition) {O K ι : Type} [CommRing O]
    [IsDomain O] [IsDiscreteValuationRing O] [Field K] [Algebra O K] [IsFractionRing O K] {g : ℕ} (hg : 0 < g)
    (finsuppSingle_53 : IsUnit (small g : O)) {C : MvPolynomialPolynomialConstBallData K g} {C' : ι → MvPolynomialPolynomialConstBallData K g} (hC : C.IsAdmissibleImpl) (hslImpl : C.CellDataCondition C')
    {E : MvPolynomialPolynomialConstBallData K g} (hE : E.IsAdmissibleImpl) {ν : Kˣ} {Φ : K⸨X⸩ ≃ₐ[K] K⸨X⸩} (hΦ : C.subsemiringDep E ν Φ) {z : ℕ → K⸨X⸩}
    (hz : SubmoduleLenCondition g E.ring z)
    (hzw : ∀ j ∈ Set.Icc (2 * g) (4 * g + 1), CoeffCondition_10 ((algebraMap O K).range : Set K) j ((4 * g + 2) ^ 2) (z j)) :
    ∃ (a : ι) (D : MvPolynomialPolynomialConstBallData O g), D.IsAdmissibleImpl ∧ (C' a).OrderTacticData ν (D.map (algebraMap O K)) ∧ (D.map (residue O)).ValuationSubringMvPolynomial := by
  have hIsUnitEqBy_14 : IsUnit (small g : (algebraMap O K).range) := by
    simpa using finsuppSingle_53.map (algebraMap O K).rangeRestrict
  have hgen := (hS.generate K (algebraMap O K).range g E hg hIsUnitEqBy_14 hE).1 z hz hzw
  obtain ⟨D₀, hFactorialIdentity, hring, -⟩ := hclosedInProof_6 O K g E hg hE
    (fun j hj => by
      have hj' : j ∈ Set.Icc (2 * g) (4 * g + 1) := ⟨hj.1, by have := hj.2; omega⟩
      exact ⟨z j, (hz.2 j hj').1, (hz.2 j hj').2, hgen.1 j hj'⟩)
    (fun h hh => existsAlgebraMapRange_2 hS hg finsuppSingle_53 hE hz hzw h hh)
  obtain ⟨a, D', -, hD', hs, -, hex⟩ :=
    symplecticGroupInProof_20 O K ι g C C' D₀ ν Φ hg finsuppSingle_53 hC hslImpl hFactorialIdentity ⟨hΦ.1, hΦ.2.trans hring.symm⟩
  exact ⟨a, D', hD', hs, hex⟩

private theorem cIdentity_5 {R : Type} [CommRing R] {g : ℕ} {C C' C'' : MvPolynomialPolynomialConstBallData R g} {μ : Rˣ}
    (h' : C.OrderTacticData μ C') (h'' : C.OrderTacticData μ C'') : C' = C'' := by
  cases C' with
  | mk G' f' =>
  cases C'' with
  | mk G'' f'' =>
  obtain ⟨rfl, h1⟩ := h'
  obtain ⟨rfl, h2⟩ := h''
  congr 1
  funext j
  ext n
  have a := h1 j (n + j)
  have b := h2 j (n + j)
  simp only [MvPolynomialPolynomialConstBallData.c, add_sub_cancel_right] at a b
  rw [a, b]

private theorem existsSubsemiringDep_2 (hS : NormedAddCommGroupInnerProduct_4) {R : Type} [CommRing R] {g : ℕ} {C C' : MvPolynomialPolynomialConstBallData R g} {μ : Rˣ}
    (hC : C.IsAdmissibleImpl) (h : C.OrderTacticData μ C') : ∃ Φ, C.subsemiringDep C' μ Φ := by
  obtain ⟨C'', Φ, -, hs, hi, -⟩ := (hS.genusInProof R g C hC).2.2.2.2.1 μ
  exact ⟨Φ, cIdentity_5 hs h ▸ hi⟩

private theorem existsIsAdmissibleAlgebraMap_2 (hS : NormedAddCommGroupInnerProduct_4) (hclosedInProof_6 : ModelInProof) (symplecticGroupInProof_20 : ContDiffOnContinuousOnCondition) {O K ι : Type} [CommRing O]
    [IsDomain O] [IsDiscreteValuationRing O] [Field K] [Algebra O K] [IsFractionRing O K] {g : ℕ} (hg : 0 < g)
    (finsuppSingle_53 : IsUnit (small g : O)) {C : MvPolynomialPolynomialConstBallData K g} {C' : ι → MvPolynomialPolynomialConstBallData K g} {μ : Kˣ} (hC : C.IsAdmissibleImpl)
    (hslImpl : C.CellDataCondition C') (a₀ : ι) (ha₀ : ∀ p ∈ icc_3 g, (μ : K) ^ p.2 * (C' a₀).c p.1 p.2 ∈ (algebraMap O K).range) :
    ∃ (a : ι) (D : MvPolynomialPolynomialConstBallData O g) (Φ : K⸨X⸩ ≃ₐ[K] K⸨X⸩), D.IsAdmissibleImpl ∧ (C' a).OrderTacticData μ (D.map (algebraMap O K)) ∧
      C.subsemiringDep (D.map (algebraMap O K)) μ Φ := by
  obtain ⟨b, ⟨-, hvImpl, -, Φ₁, hΦ₁, -⟩, hN, -⟩ := hslImpl.1 a₀
  obtain ⟨E, Φ₂, hVolumeBound, submoduleSpanInProof_53, hEi, -, -, primesInProof_23, -⟩ := (hS.genusInProof K g (C' a₀) hvImpl).2.2.2.2.1 μ
  have algebraMapInProof_155 := hS.genusInProof K g E hVolumeBound
  have hchain : SubmoduleLenCondition g E.ring E.f := by
    refine ⟨(primesInProof_23 hN).1, fun j hj => ⟨Algebra.subset_adjoin ⟨j, rfl⟩, algebraMapInProof_155.2.1 j (Set.mem_Icc.1 hj).1⟩⟩
  have hzw : ∀ j ∈ Set.Icc (2 * g) (4 * g + 1),
      CoeffCondition_10 ((algebraMap O K).range : Set K) j ((4 * g + 2) ^ 2) (E.f j) := by
    intro j hj w hw
    rcases Nat.eq_zero_or_pos w with rfl | hw0
    · have := (algebraMapInProof_155.2.1 j (Set.mem_Icc.1 hj).1).1
      simp only [Nat.cast_zero, zero_sub]
      rw [this]
      exact Subring.one_mem _
    · have h1 : E.c j (w : ℤ) = _ := submoduleSpanInProof_53.2 j w
      have hmem : ((j, (w : ℤ)) : ℕ × ℤ) ∈ icc_3 g := by
        simp only [icc_3, Finset.mem_product, Finset.mem_Icc]
        exact ⟨Set.mem_Icc.1 hj, by omega, by exact_mod_cast hw⟩
      have h2 := ha₀ _ hmem
      change E.c j (w : ℤ) ∈ _
      rw [h1, Units.val_zpow_eq_zpow_val]
      exact h2
  obtain ⟨a, D, hD, hDs, -⟩ := existsIsAdmissibleAlgebraMap hS hclosedInProof_6 symplecticGroupInProof_20 hg finsuppSingle_53 hC hslImpl hVolumeBound
    (by simpa using subsemiringDepC hS.genusInProof_2 hΦ₁ hEi) hchain hzw
  obtain ⟨b', ⟨-, hv', -, Φ₃, hΦ₃, -⟩, -, -⟩ := hslImpl.1 a
  obtain ⟨hHv_2, hHv_3⟩ := existsSubsemiringDep_2 hS hv' hDs
  exact ⟨a, D, _, hD, hDs, by simpa using subsemiringDepC hS.genusInProof_2 hΦ₃ hHv_3⟩

private theorem algebraMapIdentity_270 {O K O' : Type} [CommRing O] [IsDomain O] [Field K] [Algebra O K]
    [IsFractionRing O K] [CommRing O'] [IsDomain O'] (ρ : O →+* O') (hρ : Function.Injective ρ) :
    ∃ hMap_307 : K →+* FractionRing O', ∀ o, hMap_307 (algebraMap O K o) = algebraMap O' (FractionRing O') (ρ o) := by
  exact ⟨IsLocalization.map (M := nonZeroDivisors O) (T := nonZeroDivisors O') (FractionRing O') ρ
    (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective ρ hρ), fun o => IsLocalization.map_eq _ _⟩

private theorem xMemAlgebraMap_4 {O K O' K' : Type} [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] [Field K] [Algebra O K] [IsFractionRing O K] [CommRing O'] [IsDomain O']
    [IsDiscreteValuationRing O'] [Field K'] [Algebra O' K'] [IsFractionRing O' K'] (ρ : O →+* O')
    (hMap_307 : K →+* K') (hcomm : ∀ o, hMap_307 (algebraMap O K o) = algebraMap O' K' (ρ o)) {x : K}
    (hx : hMap_307 x ∈ algebraMap O' K' '' (maximalIdeal O' : Set O')) : x ∈ algebraMap O K '' (maximalIdeal O : Set O) := by
  by_cases hx0 : x = 0
  · exact ⟨0, Ideal.zero_mem _, by rw [hx0, map_zero]⟩
  obtain ⟨p, hp, hpx⟩ := hx
  rcases ValuationRing.isInteger_or_isInteger O x with ⟨o, ho⟩ | ⟨o, ho⟩
  · refine ⟨o, ?_, ho⟩
    rw [SetLike.mem_coe, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    intro hu
    rw [← ho, hcomm] at hpx
    rw [IsFractionRing.injective O' K' hpx] at hp
    exact (IsLocalRing.mem_maximalIdeal _).1 hp (hu.map ρ)
  · exfalso
    have h1 : algebraMap O' K' (p * ρ o) = algebraMap O' K' 1 := by
      rw [map_mul, hpx, ← hcomm, ho, ← map_mul, mul_inv_cancel₀ hx0, map_one, map_one]
    have h2 := IsFractionRing.injective O' K' h1
    have hu : IsUnit p := ⟨⟨p, ρ o, h2, by rw [mul_comm]; exact h2⟩, rfl⟩
    exact (IsLocalRing.mem_maximalIdeal _).1 hp hu

private theorem maximalIdealEqIsAdmissible (hS : NormedAddCommGroupInnerProduct_4) (hIspan : IsAdmissibleSmallCondition) {O O' : Type} [CommRing O] [IsLocalRing O]
    [CommRing O'] [IsDomain O'] [IsDiscreteValuationRing O'] {g : ℕ} {D : MvPolynomialPolynomialConstBallData O g} (hD : D.IsAdmissibleImpl)
    (ρ : O →+* O') (hle : (maximalIdeal O).map ρ ≤ maximalIdeal O' ^ ((4 * g + 2) ^ 2 + 1))
    {Ψ : O⸨X⸩ ≃ₐ[O] O⸨X⸩} {y : ℕ → O⸨X⸩} (hΨ : CoeffCondition_4 1 Ψ)
    (hy : SubmoduleLenCondition g (D.ring.map (Ψ : O⸨X⸩ →ₐ[O] O⸨X⸩)) y)
    (hymImpl : ∀ j ∈ Set.Icc (2 * g) (4 * g + 1), LowStepFtopData (maximalIdeal O : Set O) (y j - single (-(j : ℤ)) 1)) :
    ∃ (π : O') (ν : (FractionRing O')ˣ) (E : MvPolynomialPolynomialConstBallData (FractionRing O') g) (Θ : _ ≃ₐ[FractionRing O'] _),
      π ∈ maximalIdeal O' ∧ algebraMap O' (FractionRing O') π * ν = 1 ∧ E.IsAdmissibleImpl ∧
      (D.map ((algebraMap O' (FractionRing O')).comp ρ)).subsemiringDep E ν Θ ∧ ∃ z, SubmoduleLenCondition g E.ring z ∧
        ∀ j ∈ Set.Icc (2 * g) (4 * g + 1),
          CoeffCondition_10 ((algebraMap O' (FractionRing O')).range : Set (FractionRing O')) j ((4 * g + 2) ^ 2) (z j) := by
  classical
  set K' := FractionRing O'
  set σ : O →+* K' := (algebraMap O' K').comp ρ
  set M := (4 * g + 2) ^ 2
  obtain ⟨π, hIrreducibleEqBy⟩ := IsDiscreteValuationRing.exists_irreducible O'
  have hIsLocalRingIdentity_2 : maximalIdeal O' = Ideal.span {π} :=
    (IsDiscreteValuationRing.irreducible_iff_uniformizer π).1 hIrreducibleEqBy
  have hValueNeZero : algebraMap O' K' π ≠ 0 := by
    rw [Ne, IsFractionRing.to_map_eq_zero_iff]
    exact hIrreducibleEqBy.ne_zero
  set ν : K'ˣ := (Units.mk0 _ hValueNeZero)⁻¹ with hν
  have hAlgebraMapIdentity_85 : algebraMap O' K' π * ν = 1 := by simp [hν, hValueNeZero]
  have hL := hS.genusInProof_2
  obtain ⟨toAffinePoint_50, hMulLeLam, hCInProof_15⟩ := (((hL O).2 1).2 Ψ hΨ).2.2.1 K' σ
  rw [map_one] at hMulLeLam
  obtain ⟨Θ, hΘ, hPowLeT⟩ := ((hL K').2 ν).1
  have hT : CoeffCondition_4 ν (toAffinePoint_50.trans Θ) := by
    simpa using (((hL K').2 1).2 toAffinePoint_50 hMulLeLam).2.1 ν Θ hΘ
  have hX := (hS.genusInProof O g D hD).2.2.2.2.2.1 K' σ
  obtain ⟨E, hE, -, hXE⟩ := (hIspan K' g (D.map σ) ν hX.1).2.1 _ hT
  have hcoeff : ∀ (j : ℕ) (n : ℤ), (((ν ^ j : K'ˣ) : K') • Θ ((y j).map σ)).coeff n =
      (ν : K') ^ (n + j) * σ ((y j).coeff n) := by
    intro j n
    have hm : ((y j).map σ).coeff n = σ ((y j).coeff n) := rfl
    rw [HahnSeries.coeff_smul, hPowLeT, smul_eq_mul, hm, Units.val_zpow_eq_zpow_val, Units.val_pow_eq_pow_val,
      zpow_add₀ ν.ne_zero, zpow_natCast]
    ring
  refine ⟨π, ν, E, toAffinePoint_50.trans Θ, (IsLocalRing.mem_maximalIdeal _).2 hIrreducibleEqBy.not_isUnit, hAlgebraMapIdentity_85, hE, hXE,
    fun j => ((ν ^ j : K'ˣ) : K') • Θ ((y j).map σ), ⟨?_, fun j hj => ⟨?_, ?_⟩⟩, ?_⟩
  · ext n
    rw [hcoeff, hy.1]
    by_cases hn : n = -((2 * g : ℕ) : ℤ)
    · subst hn
      simp
    · rw [HahnSeries.coeff_single_of_ne hn, map_zero, mul_zero, HahnSeries.coeff_single_of_ne hn]
  · obtain ⟨x, hx, hxy⟩ := Subalgebra.mem_map.1 (hy.2 j hj).1
    rw [← hXE.2]
    refine aMembership_4 _ _ (Subalgebra.mem_map.2 ⟨x.map σ, hX.2.2.2.1 x hx, ?_⟩)
    rw [← hxy]
    simp [hCInProof_15]
  · have hm := (hy.2 j hj).2
    refine ⟨?_, fun n hn => ?_⟩
    · rw [hcoeff, hm.1]
      simp
    · rw [hcoeff, hm.2 n hn]
      simp
  · intro j hj w hw
    rw [hcoeff, show (w : ℤ) - j + j = w by ring]
    rcases Nat.eq_zero_or_pos w with rfl | hw0
    · have h1 : (y j).coeff (((0 : ℕ) : ℤ) - j) = 1 := by simpa using (hy.2 j hj).2.1
      rw [h1]
      simp
    · have hmem : (y j).coeff ((w : ℤ) - j) ∈ maximalIdeal O := by
        have := hymImpl j hj ((w : ℤ) - j)
        rwa [HahnSeries.coeff_sub, HahnSeries.coeff_single_of_ne (by omega), sub_zero] at this
      have h2 : ρ ((y j).coeff ((w : ℤ) - j)) ∈ Ideal.span {π ^ (M + 1)} := by
        rw [← Ideal.span_singleton_pow, ← hIsLocalRingIdentity_2]
        exact hle (Ideal.mem_map_of_mem ρ hmem)
      obtain ⟨t, ht⟩ := Ideal.mem_span_singleton'.1 h2
      refine ⟨t * π ^ (M + 1 - w), ?_⟩
      rw [show σ ((y j).coeff ((w : ℤ) - j)) = algebraMap O' K' (ρ ((y j).coeff ((w : ℤ) - j))) from rfl, ← ht]
      have hpowImpl : π ^ (M + 1) = π ^ (M + 1 - w) * π ^ w := by
        rw [← pow_add]
        congr 1
        omega
      rw [hpowImpl, zpow_natCast]
      simp only [map_mul, map_pow]
      calc algebraMap O' K' t * algebraMap O' K' π ^ (M + 1 - w)
          = algebraMap O' K' t * algebraMap O' K' π ^ (M + 1 - w) * (algebraMap O' K' π * ν) ^ w := by
            rw [hAlgebraMapIdentity_85, one_pow, mul_one]
        _ = _ := by ring

private theorem arithmeticGenusEq_3 {R R' : Type} [CommRing R] [CommRing R'] {g : ℕ} (C : MvPolynomialPolynomialConstBallData R g) (ρ : R →+* R') (j : ℕ)
    (w : ℤ) : (C.map ρ).c j w = ρ (C.c j w) := by
  rfl

theorem hIspanResidue : ArithmeticCondition_117 := by
  intro hS hSLImpl hIspan sumElimInProof_5 hclosedInProof_6 symplecticGroupInProof_20 isWeightedHomogeneous_34 O K ι _ _ _ _ _ _ g C C' μ hg finsuppSingle_53 hC hslImpl hint hbig
  obtain ⟨a₀, ha₀⟩ := hint
  obtain ⟨a, D, Φ, hD, hDs, hRealIdentity_4⟩ := existsIsAdmissibleAlgebraMap_2 hS hclosedInProof_6 symplecticGroupInProof_20 hg finsuppSingle_53 hC hslImpl a₀ ha₀
  by_contra hno
  have hUnivGtGood : (D.map (residue O)).notInPrime := by
    by_contra hnb
    exact hno ⟨a, D, hD, hDs, hnb⟩
  obtain ⟨Ψ, y, hΨ, hy, hymImpl⟩ := isWeightedHomogeneous_34 O g D hg finsuppSingle_53 hD hUnivGtGood
  obtain ⟨O', _, _, _, ρ, hρ, hle⟩ := (sumElimInProof_5 O).2 ((4 * g + 2) ^ 2)
  obtain ⟨hMap_307, hcomm⟩ := algebraMapIdentity_270 (K := K) ρ hρ
  obtain ⟨π, ν, E, Θ, hπ, hAlgebraMapIdentity_85, hE, hDE, z, hz, hzw⟩ := maximalIdealEqIsAdmissible hS hIspan hD ρ hle hΨ hy hymImpl
  have hIsUnitIdentity_2 : IsUnit (small g : O') := by simpa using finsuppSingle_53.map ρ
  have hIsUnitEqAlgebraMap : IsUnit (small g : K) := by simpa using finsuppSingle_53.map (algebraMap O K)
  have hDv : (D.map (algebraMap O K)).IsAdmissibleImpl := ((hS.genusInProof O g D hD).2.2.2.2.2.1 K (algebraMap O K)).1
  have hcoverAdm : (C.map hMap_307).IsAdmissibleImpl := ((hS.genusInProof K g C hC).2.2.2.2.2.1 _ hMap_307).1
  obtain ⟨Φ', latticeInProof_18⟩ := existsSubsemiringDepUnits hS hMap_307 hC hDv hRealIdentity_4
  have hmapImpl : (D.map (algebraMap O K)).map hMap_307 = D.map ((algebraMap O' (FractionRing O')).comp ρ) := by
    rw [arithmeticGenusEq_2]
    congr 1
    exact RingHom.ext hcomm
  rw [hmapImpl] at latticeInProof_18
  have hCE := subsemiringDepC hS.genusInProof_2 latticeInProof_18 hDE
  obtain ⟨a', D₃, -, hHcoverAdm, -⟩ := existsIsAdmissibleAlgebraMap hS hclosedInProof_6 symplecticGroupInProof_20 hg hIsUnitIdentity_2 hcoverAdm
    (isAdmissibleGenusGt hS hSLImpl hMap_307 hg hIsUnitEqAlgebraMap hC hslImpl) hE hCE hz hzw
  obtain ⟨p, hp, hpn⟩ := hbig a'
  apply hpn
  apply xMemAlgebraMap_4 ρ hMap_307 hcomm
  have hw : 1 ≤ p.2 := (Finset.mem_Icc.1 (Finset.mem_product.1 hp).2).1
  obtain ⟨n, hn⟩ : ∃ n : ℕ, p.2 = n := ⟨p.2.toNat, by omega⟩
  have h3 := hHcoverAdm.2 p.1 p.2
  rw [arithmeticGenusEq_3, arithmeticGenusEq_3, hn] at h3
  refine ⟨π ^ n * D₃.c p.1 p.2, Ideal.mul_mem_right _ _ (Ideal.pow_mem_of_mem _ hπ _ (by omega)), ?_⟩
  rw [hn, map_mul, map_pow, h3, map_mul, map_zpow₀, zpow_natCast, zpow_natCast]
  simp only [Units.val_pow_eq_pow_val, Units.val_mul, Units.coe_map, MonoidHom.coe_coe, mul_pow]
  calc algebraMap O' (FractionRing O') π ^ n * ((hMap_307 μ) ^ n * (ν : FractionRing O') ^ n * hMap_307 ((C' a').c p.1 n))
      = (algebraMap O' (FractionRing O') π * ν) ^ n * ((hMap_307 μ) ^ n * hMap_307 ((C' a').c p.1 n)) := by ring
    _ = (hMap_307 μ) ^ n * hMap_307 ((C' a').c p.1 n) := by rw [hAlgebraMapIdentity_85, one_pow, one_mul]

end Arithmetic.MilnorWood.GenusImpl.NormalForms
