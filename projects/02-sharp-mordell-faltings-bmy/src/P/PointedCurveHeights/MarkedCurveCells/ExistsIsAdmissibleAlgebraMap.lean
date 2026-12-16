import P.PointedCurveHeights.MarkedCurveCells.TableLinear

noncomputable section

open scoped LaurentSeries
open IsLocalRing

namespace Arithmetic.MilnorWood.MarkedCurves.ProofTable.MExistIntegerMultiplesOfFinsetTheory
open GenusImpl
open HahnSeries (single)

private theorem existsAlgebraMapRange_2 (hS : NormalForms.NormedAddCommGroupInnerProduct_4) {O K : Type} [CommRing O] [IsDomain O] [Field K] [Algebra O K]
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


private theorem valueIdentity_30 {R : Type} [CommRing R] (p : ℕ → R) (k : ℕ) :
    valueImpl p (single (-(k : ℤ)) 1) = p k := by
  unfold valueImpl
  rw [finsum_eq_single _ k]
  · simp
  · intro l hl
    rw [HahnSeries.coeff_single_of_ne (by omega), zero_mul]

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


theorem existsIsAdmissibleAlgebraMap (coreInProof_3 : DegreeMvPolynomialCondition) (freeRingFilterCondition : MetricDistPData) (tableInProof_4 : NumberFieldDenMvPolynomialCofData)
    (tableInProof : IsAdmissibleSubsemiringDepCondition) (tableInProof_5 : IsDomainIsDiscreteValuationRing_6)
    {O K ι : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field K] [Algebra O K]
    [IsFractionRing O K] {g n : ℕ} (hg : 0 < g) (finsuppSingle_53 : IsUnit (small g : O)) {M : CellData K g n}
    {M' : ι → CellData K g n} (hM : M.IsAdmissibleImpl) (hslImpl : M.CellDataCondition M') {E : CellData K g n} (hE : E.IsAdmissibleImpl) {ν : Kˣ}
    {Φ : K⸨X⸩ ≃ₐ[K] K⸨X⸩} (hΦ : M.subsemiringDep E ν Φ) {z : ℕ → K⸨X⸩} (hz : SubmoduleLenCondition g E.ring z)
    (hzw : ∀ j ∈ Set.Icc (2 * g) (4 * g + 1), CoeffCondition_10 ((algebraMap O K).range : Set K) j ((4 * g + 2) ^ 2) (z j))
    (hvalImpl : ∀ i, E.val i (2 * g) ∈ (algebraMap O K).range) :
    ∃ (a : ι) (D : CellData O g n), D.IsAdmissibleImpl ∧ (M' a).OrderTacticData ν (D.map (algebraMap O K)) := by
  classical
  have hS := coreInProof_3.cells.rootIff
  have hIsUnitEqBy_14 : IsUnit (small g : (algebraMap O K).range) := by
    simpa using finsuppSingle_53.map (algebraMap O K).rangeRestrict
  have hgen := (hS.generate K (algebraMap O K).range g E.toMvPolynomialPolynomialConstBallData hg hIsUnitEqBy_14 hE.1).1 z hz hzw
  obtain ⟨D₀, hFactorialIdentity, hring, -⟩ := coreInProof_3.cells.model O K g E.toMvPolynomialPolynomialConstBallData hg hE.1
    (fun j hj => by
      have hj' : j ∈ Set.Icc (2 * g) (4 * g + 1) := ⟨hj.1, by have := hj.2; omega⟩
      exact ⟨z j, (hz.2 j hj').1, (hz.2 j hj').2, hgen.1 j hj'⟩)
    (fun h hh => existsAlgebraMapRange_2 hS hg finsuppSingle_53 hE.1 hz hzw h hh)
  have hAlgebraMapIdentity_155 : (D₀.map (algebraMap O K)).IsAdmissibleImpl :=
    ((hS.genusInProof O g D₀ hFactorialIdentity).2.2.2.2.2.1 K (algebraMap O K)).1
  have hiso : E.toMvPolynomialPolynomialConstBallData.subsemiringDep (D₀.map (algebraMap O K)) 1 AlgEquiv.refl := by
    refine ⟨(hS.genusInProof_2 K).1, ?_⟩
    rw [hring]
    exact Subalgebra.map_id _
  have h2g : 2 * g ∈ Set.Icc (2 * g) (4 * g + 1) := ⟨le_rfl, by omega⟩
  have hptImpl : ∀ i, ∃ p₀ : ℕ → O, IsPointInProof D₀ p₀ ∧
      ∀ j, E.val i j = valueImpl (algebraMap O K ∘ p₀) ((AlgEquiv.refl : K⸨X⸩ ≃ₐ[K] K⸨X⸩) (E.f j)) := by
    intro i
    have hPL := (freeRingFilterCondition K g E.toMvPolynomialPolynomialConstBallData hE.1).2 (E.val i) (hE.2 i)
    obtain ⟨⟨p', ⟨hp', hHpAlgEquiv⟩, -⟩, hAevalEqAlgebraMap_3⟩ := hPL.2.2.2.2.2 _ 1 AlgEquiv.refl hAlgebraMapIdentity_155 hiso
    have hMulIdentity_472 : p' (2 * g) = E.val i (2 * g) := by
      have h := hAevalEqAlgebraMap_3 p' hp' hHpAlgEquiv (z (2 * g)) (hz.2 (2 * g) h2g).1
      rw [hz.1] at h
      change _ = valueImpl p' (single (-((2 * g : ℕ) : ℤ)) 1) at h
      rw [valueIdentity_30, valueIdentity_30] at h
      exact h.symm
    have hmonic : CoeffCondition_2 (2 * g) (D₀.f (2 * g)) := (hS.genusInProof O g D₀ hFactorialIdentity).2.1 (2 * g) le_rfl
    have arithmeticCondition_167 : valueImpl p' ((D₀.f (2 * g)).map (algebraMap O K)) ∈ (algebraMap O K).range := by
      have h := ((freeRingFilterCondition K g _ hAlgebraMapIdentity_155).2 p' hp').2.1 (2 * g)
      change valueImpl p' ((D₀.map (algebraMap O K)).f (2 * g)) ∈ _
      rw [h, hMulIdentity_472]
      exact hvalImpl i
    obtain ⟨p₀, hp₀, hTableHp⟩ := tableInProof_4 O K g (2 * g) D₀ p' (D₀.f (2 * g)) hFactorialIdentity hp' (by omega)
      (Algebra.subset_adjoin ⟨_, rfl⟩) hmonic arithmeticCondition_167
    exact ⟨p₀, hp₀, fun j => by rw [hTableHp]; exact hHpAlgEquiv j⟩
  choose P hP hPe using hptImpl
  let D : CellData O g n := ⟨D₀, P⟩
  have hDv : D.IsAdmissibleImpl := ⟨hFactorialIdentity, hP⟩
  have hMaxBound_2 : (D.map (algebraMap O K)).IsAdmissibleImpl := ((tableInProof O g n D hg hDv).2.2.2.2.2.2 K (algebraMap O K)).1
  have hWittVectorGt : E.subsemiringDep (D.map (algebraMap O K)) 1 AlgEquiv.refl := ⟨hiso, hPe⟩
  have algebraMapInProof_159 := ((tableInProof K g n M hg hM).2.2.2.1 E ν Φ hE hΦ).2.2.2 _ 1 AlgEquiv.refl hMaxBound_2 hWittVectorGt
  rw [mul_one] at algebraMapInProof_159
  obtain ⟨a, D', -, hD', hs, -⟩ := tableInProof_5 O K ι g n M M' D ν _ hg finsuppSingle_53 hM hslImpl hDv algebraMapInProof_159
  exact ⟨a, D', hD', hs⟩

theorem existsIsAdmissibleAlgebraMap_2 (coreInProof_3 : DegreeMvPolynomialCondition) (freeRingFilterCondition : MetricDistPData) (tableInProof_4 : NumberFieldDenMvPolynomialCofData)
    (tableInProof : IsAdmissibleSubsemiringDepCondition) (tableInProof_5 : IsDomainIsDiscreteValuationRing_6)
    {O K ι : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field K] [Algebra O K]
    [IsFractionRing O K] {g n : ℕ} (hg : 0 < g) (finsuppSingle_53 : IsUnit (small g : O)) {M : CellData K g n}
    {M' : ι → CellData K g n} {μ : Kˣ} (hM : M.IsAdmissibleImpl) (hslImpl : M.CellDataCondition M') (a₀ : ι)
    (ha₀ : ∀ p ∈ icc_3 g n, (μ : K) ^ p.expBound * (M' a₀).evalIdentity_2 p ∈ (algebraMap O K).range) :
    ∃ (a : ι) (D : CellData O g n) (Φ : K⸨X⸩ ≃ₐ[K] K⸨X⸩), D.IsAdmissibleImpl ∧ (M' a).OrderTacticData μ (D.map (algebraMap O K)) ∧
      M.subsemiringDep (D.map (algebraMap O K)) μ Φ := by
  have hS := coreInProof_3.cells.rootIff
  obtain ⟨b, ⟨hcs, hvImpl, Φ₁, hΦ₁, -⟩⟩ := hslImpl.1 a₀
  obtain ⟨E, Φ₂, hVolumeBound, submoduleSpanInProof_53, hEi, -⟩ := (tableInProof K g n (M' a₀) hg hvImpl).2.1 μ
  obtain ⟨E', -, -, hEvalDistinct_4, -, -, -, hGenus_5, -⟩ := (hS.genusInProof K g (M' a₀).toMvPolynomialPolynomialConstBallData hvImpl.1).2.2.2.2.1 μ
  have hEcImpl : (M' a₀).toMvPolynomialPolynomialConstBallData.OrderTacticData μ E.toMvPolynomialPolynomialConstBallData := ⟨submoduleSpanInProof_53.1, fun j w => submoduleSpanInProof_53.2 (Sum.inl (j, w))⟩
  have primesInProof_23 : E.toMvPolynomialPolynomialConstBallData.SubMatrixLowRelEqCases := by
    rw [cIdentity_5 hEcImpl hEvalDistinct_4]
    exact hGenus_5 hcs.2.1
  have algebraMapInProof_155 := hS.genusInProof K g E.toMvPolynomialPolynomialConstBallData hVolumeBound.1
  have hchain : SubmoduleLenCondition g E.ring E.f :=
    ⟨primesInProof_23.1, fun j hj => ⟨Algebra.subset_adjoin ⟨j, rfl⟩, algebraMapInProof_155.2.1 j (Set.mem_Icc.1 hj).1⟩⟩
  have hzw : ∀ j ∈ Set.Icc (2 * g) (4 * g + 1),
      CoeffCondition_10 ((algebraMap O K).range : Set K) j ((4 * g + 2) ^ 2) (E.f j) := by
    intro j hj w hw
    rcases Nat.eq_zero_or_pos w with rfl | hw0
    · have := (algebraMapInProof_155.2.1 j (Set.mem_Icc.1 hj).1).1
      simp only [Nat.cast_zero, zero_sub]
      rw [this]
      exact Subring.one_mem _
    · have hmem : (Sum.inl (j, (w : ℤ)) : CardCarrier n) ∈ icc_3 g n := by
        rw [icc_3, Finset.inl_mem_disjSum, GenusImpl.icc_3, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
        exact ⟨Set.mem_Icc.1 hj, by dsimp only; omega, by dsimp only; exact_mod_cast hw⟩
      have h1 : E.c j (w : ℤ) = _ := submoduleSpanInProof_53.2 (Sum.inl (j, (w : ℤ)))
      have h2 := ha₀ _ hmem
      change E.c j (w : ℤ) ∈ _
      rw [h1, Units.val_zpow_eq_zpow_val]
      exact h2
  have hAevalEqAlgebraMap_3 : ∀ i, E.val i (2 * g) ∈ (algebraMap O K).range := by
    intro i
    have hmem : (Sum.inr (i, 2 * g) : CardCarrier n) ∈ icc_3 g n := by
      rw [icc_3, Finset.inr_mem_disjSum, Finset.mem_product, Finset.mem_Icc]
      exact ⟨Finset.mem_univ _, le_rfl, by omega⟩
    have h1 : E.val i (2 * g) = _ := submoduleSpanInProof_53.2 (Sum.inr (i, 2 * g))
    rw [h1, Units.val_zpow_eq_zpow_val]
    exact ha₀ _ hmem
  have coeApply := ((tableInProof K g n M hg hM).2.2.2.1 (M' a₀) 1 Φ₁ hvImpl hΦ₁).2.2.2 E μ Φ₂ hVolumeBound hEi
  rw [one_mul] at coeApply
  obtain ⟨a, D, hD, hDs⟩ := existsIsAdmissibleAlgebraMap coreInProof_3 freeRingFilterCondition tableInProof_4 tableInProof tableInProof_5 hg finsuppSingle_53
    hM hslImpl hVolumeBound coeApply hchain hzw hAevalEqAlgebraMap_3
  obtain ⟨b', ⟨-, hv', Φ₃, hΦ₃, -⟩⟩ := hslImpl.1 a
  obtain ⟨M'', hHv_2, hMTable, hSBound_4, hMemIccIdentity, -⟩ := (tableInProof K g n (M' a) hg hv').2.1 μ
  have heq : M'' = D.map (algebraMap O K) := (tableInProof K g n (M' a) hg hv').2.2.1 μ _ _ hSBound_4 hDs
  subst heq
  have algebraMapInProof_159 := ((tableInProof K g n M hg hM).2.2.2.1 (M' a) 1 Φ₃ hv' hΦ₃).2.2.2 _ μ hHv_2 hMTable hMemIccIdentity
  rw [one_mul] at algebraMapInProof_159
  exact ⟨a, D, _, hD, hDs, algebraMapInProof_159⟩

end Arithmetic.MilnorWood.MarkedCurves.ProofTable.MExistIntegerMultiplesOfFinsetTheory
