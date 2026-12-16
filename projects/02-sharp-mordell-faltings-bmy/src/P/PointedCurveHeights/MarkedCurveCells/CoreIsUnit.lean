import P.PointedCurveHeights.MarkedCurveCells.TableLinear

noncomputable section

namespace Arithmetic.MilnorWood.MarkedCurves.ProofTable
open GenusImpl

private theorem cIdentity_71 {R : Type} [CommRing R] {g : ℕ} {C C' : MvPolynomialPolynomialConstBallData R g} (h₁ : C.cardLeDistBound = C'.cardLeDistBound)
    (h₂ : ∀ j w, C.c j w = C'.c j w) : C = C' := by
  obtain ⟨S, f⟩ := C
  obtain ⟨S', f'⟩ := C'
  dsimp only at h₁
  subst h₁
  congr
  funext j
  ext m
  simpa [MvPolynomialPolynomialConstBallData.c] using h₂ j (m + j)

private theorem mIdentity_52 {R : Type} [CommRing R] {g n : ℕ} {M M' : CellData R g n}
    (h₁ : M.toMvPolynomialPolynomialConstBallData = M'.toMvPolynomialPolynomialConstBallData) (h₂ : M.val = M'.val) : M = M' := by
  obtain ⟨C, v⟩ := M
  obtain ⟨C', v'⟩ := M'
  dsimp only at h₁ h₂
  subst h₁ h₂
  rfl

private theorem isUnitSmallGt (tableInProof : IsAdmissibleSubsemiringDepCondition) {K ι : Type} [Field K] {g n : ℕ} (M : CellData K g n)
    (M' : ι → CellData K g n) (hg : 0 < g) (hs : IsUnit (small g : K)) (hM : M.IsAdmissibleImpl) (h : M.CellDataCondition M') :
    M.toMvPolynomialPolynomialConstBallData.CellDataCondition fun a => (M' a).toMvPolynomialPolynomialConstBallData := by
  refine ⟨fun a => ?_, fun L _ ρ S b D hD => ?_⟩
  · obtain ⟨b, hb⟩ := h.1 a
    exact ⟨b, hb.1⟩
  · obtain ⟨hZInProof, -, -⟩ := (tableInProof K g n M hg hM).2.2.2.2.2.2 L ρ
    have hsL : IsUnit (small g : L) := by simpa using hs.map ρ
    obtain ⟨p, hp, -⟩ := (tableInProof L g n (M.map ρ) hg hZInProof).2.2.2.2.2.1 hsL S b D hD
    obtain ⟨a, ha⟩ := h.2 L ρ S b _ hp
    exact ⟨a, congrArg CellData.toMvPolynomialPolynomialConstBallData ha⟩

theorem coreIsUnit : ArithmeticGeneratorsCondition_8 := by
  intro coreInProof_3 freeRingFilterCondition tableInProof O K ι _ _ _ _ _ _ g n M M' D μ Φ hg hs hM hslImpl hD hiso
  have hsK : IsUnit (small g : K) := by simpa using hs.map (algebraMap O K)
  obtain ⟨a, Dc, Ψ, hDrestrict, hscImpl, hΨ, -⟩ := coreInProof_3.cells.existsDominatesLocalRing O K ι g M.toMvPolynomialPolynomialConstBallData (fun a => (M' a).toMvPolynomialPolynomialConstBallData)
    D.toMvPolynomialPolynomialConstBallData μ Φ hg hs hM.1 (isUnitSmallGt tableInProof M M' hg hsK hM hslImpl) hD.1 hiso.1
  choose p hp using fun i =>
    (((freeRingFilterCondition O g D.toMvPolynomialPolynomialConstBallData hD.1).2 (D.val i) (hD.2 i)).2.2.2.2.2 Dc 1 Ψ hDrestrict hΨ).1.exists
  let D' : CellData O g n := ⟨Dc, p⟩
  have hD' : D'.IsAdmissibleImpl := ⟨hDrestrict, fun i => (hp i).1⟩
  have hDD' : D.subsemiringDep D' 1 Ψ := ⟨hΨ, fun i j => (hp i).2 j⟩
  refine ⟨a, D', Ψ, hD', ?_, hDD'⟩
  obtain ⟨algebraMapInProof_152, -, hTableAlgebraMap⟩ := (tableInProof O g n D hg hD).2.2.2.2.2.2 K (algebraMap O K)
  obtain ⟨Φ₁, hΦ₁⟩ := hTableAlgebraMap D' 1 Ψ hD' hDD'
  rw [map_one] at hΦ₁
  obtain ⟨hOrder_2, -, -⟩ := (tableInProof O g n D' hg hD').2.2.2.2.2.2 K (algebraMap O K)
  have hTableIdentity_4 := ((tableInProof K g n M hg hM).2.2.2.1 _ μ Φ algebraMapInProof_152 hiso).2.2.2 _ 1 Φ₁ hOrder_2 hΦ₁
  rw [mul_one] at hTableIdentity_4
  obtain ⟨b, -, hMLtA, hPowIdentity_362, hAlgebraMapIdentity_23, -⟩ := hslImpl.1 a
  obtain ⟨N, Φ₂, hN, hsN, hΦ₂, -⟩ := (tableInProof K g n (M' a) hg hMLtA).2.1 μ
  have hMN := ((tableInProof K g n M hg hM).2.2.2.1 _ 1 hPowIdentity_362 hMLtA hAlgebraMapIdentity_23).2.2.2 N μ Φ₂ hN hΦ₂
  rw [one_mul] at hMN
  have hc : N.toMvPolynomialPolynomialConstBallData = (D'.map (algebraMap O K)).toMvPolynomialPolynomialConstBallData := by
    refine cIdentity_71 (hsN.1.trans hscImpl.1.symm) fun j w => ?_
    have := hsN.2 (Sum.inl (j, w))
    simp only [CellData.evalIdentity_2, Sum.elim_inl, CardCarrier.expBound] at this
    rw [this]
    exact (hscImpl.2 j w).symm
  have hLeTransIdentity_35 : M.toMvPolynomialPolynomialConstBallData.subsemiringDep (D'.map (algebraMap O K)).toMvPolynomialPolynomialConstBallData μ (hPowIdentity_362.trans Φ₂) := hc ▸ hMN.1
  have hΘ := (coreInProof_3.cells.genusInProof_3 K g M.toMvPolynomialPolynomialConstBallData μ hM.1).1 _ _ _ hg hsK.ne_zero hLeTransIdentity_35 hTableIdentity_4.1
  have hvImpl : N.val = (D'.map (algebraMap O K)).val := by
    funext i
    have hu := (((freeRingFilterCondition K g M.toMvPolynomialPolynomialConstBallData hM.1).2 (M.val i) (hM.2 i)).2.2.2.2.2 _ μ _ hOrder_2.1 hTableIdentity_4.1).1
    refine hu.unique ⟨hc ▸ hN.2 i, fun j => ?_⟩ ⟨hOrder_2.2 i, hTableIdentity_4.2 i⟩
    rw [← hΘ]
    exact hMN.2 i j
  rw [← mIdentity_52 hc hvImpl]
  exact hsN

end Arithmetic.MilnorWood.MarkedCurves.ProofTable
