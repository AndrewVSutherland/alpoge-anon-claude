import P.PointedCurveHeights.MarkedCurveCells.TableLinear

noncomputable section

open scoped LaurentSeries

namespace Arithmetic.MilnorWood.MarkedCurves.ProofTable.RCellsTheory
open GenusImpl
open HahnSeries (single)

theorem arithmeticGeneratorsConditionEq_2 {R R' R'' : Type} [CommRing R] [CommRing R'] [CommRing R''] {g n : ℕ} (M : CellData R g n)
    (ρ : R →+* R') (ρ' : R' →+* R'') : (M.map ρ).map ρ' = M.map (ρ'.comp ρ) := by
  rfl

theorem existsCoreCells (coreInProof_3 : DegreeMvPolynomialCondition) (freeRingFilterCondition : MetricDistPData)
    {R ι : Type} [CommRing R] {g n : ℕ} (M : CellData R g n) (C' : ι → MvPolynomialPolynomialConstBallData R g) (hg : 0 < g)
    (finsuppSingle_53 : IsUnit (small g : R)) (hM : M.IsAdmissibleImpl) (hslImpl : M.toMvPolynomialPolynomialConstBallData.CellDataCondition C') :
    ∃ p : ι → Fin n → ℕ → R, M.CellDataCondition fun a => ⟨C' a, p a⟩ := by
  have hS := coreInProof_3.cells.rootIff
  have key : ∀ a, ∃ (b : Fin (2 * g) → R) (Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩), M.toMvPolynomialPolynomialConstBallData.SmoothMatrixMembershipCondition (C' a).cardLeDistBound b (C' a) ∧
      M.toMvPolynomialPolynomialConstBallData.subsemiringDep (C' a) 1 Φ ∧ Φ (M.instMulIdentityCard b) = single (-(2 * g : ℕ) : ℤ) 1 := by
    intro a
    obtain ⟨b, hb⟩ := hslImpl.1 a
    obtain ⟨Φ, hΦ, hahnSeries_8⟩ := hb.1.2.2.2
    exact ⟨b, Φ, hb, hΦ, hahnSeries_8⟩
  choose b Φ aevalElim_16 hiso hahnSeries_8 using key
  have key2Impl : ∀ a (i : Fin n), ∃ q : ℕ → R, IsPointInProof (C' a) q ∧ ∀ j, M.val i j = valueImpl q (Φ a (M.f j)) := by
    intro a i
    obtain ⟨q, hq, -⟩ := ((freeRingFilterCondition R g M.toMvPolynomialPolynomialConstBallData hM.1).2 (M.val i) (hM.2 i)).2.2.2.2.2 (C' a) 1 (Φ a)
      (aevalElim_16 a).1.2.1 (hiso a) |>.1
    exact ⟨q, hq⟩
  choose q hq hqv using key2Impl
  refine ⟨q, fun a => ⟨b a, aevalElim_16 a, ⟨(aevalElim_16 a).1.2.1, fun i => hq a i⟩, Φ a, ⟨hiso a, fun i j => hqv a i j⟩, hahnSeries_8 a⟩,
    fun L _ ρ S b' D hD => ?_⟩
  obtain ⟨a, hDa⟩ := hslImpl.2 L ρ S b' D.toMvPolynomialPolynomialConstBallData hD.1
  refine ⟨a, ?_⟩
  have hva : (C' a).IsAdmissibleImpl := (aevalElim_16 a).1.2.1
  have hML := (hS.genusInProof R g M.toMvPolynomialPolynomialConstBallData hM.1).2.2.2.2.2.1 L ρ
  have extInProof_5 := (hS.genusInProof R g (C' a) hva).2.2.2.2.2.1 L ρ
  obtain ⟨Φ', latticeInProof_18, hcomm⟩ := (((hS.genusInProof_2 R).2 1).2 (Φ a) (hiso a).1).2.2.1 L ρ
  have hiso' : (M.toMvPolynomialPolynomialConstBallData.map ρ).subsemiringDep ((C' a).map ρ) (Units.map (ρ : R →* L) 1) Φ' :=
    hML.2.2.2.2 (C' a) 1 (Φ a) Φ' hva (hiso a) latticeInProof_18 hcomm
  rw [map_one] at hiso'
  obtain ⟨Φ₁, hΦ₁, -⟩ := hD.2.2
  have hIsUnitEqCastNeZero : (small g : L) ≠ 0 := by
    have := (finsuppSingle_53.map ρ).ne_zero
    simpa using this
  have hRootIffIdentity : Φ₁ = Φ' := by
    have h1 : (M.toMvPolynomialPolynomialConstBallData.map ρ).subsemiringDep ((C' a).map ρ) 1 Φ₁ := by
      rw [← hDa]
      exact hΦ₁.1
    exact (coreInProof_3.cells.genusInProof_3 L g (M.toMvPolynomialPolynomialConstBallData.map ρ) 1 hML.1).1 _ _ _ hg hIsUnitEqCastNeZero h1 hiso'
  have hvalImpl : ∀ i, D.val i = ρ ∘ q a i := by
    intro i
    have hP := (freeRingFilterCondition R g M.toMvPolynomialPolynomialConstBallData hM.1).2 (M.val i) (hM.2 i)
    have hPL := (freeRingFilterCondition L g (M.toMvPolynomialPolynomialConstBallData.map ρ) hML.1).2 (ρ ∘ M.val i) (hP.2.2.2.2.1 L ρ).1
    have huniq := (hPL.2.2.2.2.2 ((C' a).map ρ) 1 Φ' extInProof_5.1 hiso').1
    have hQ := (freeRingFilterCondition R g (C' a) hva).2 (q a i) (hq a i)
    refine huniq.unique ⟨?_, fun j => ?_⟩ ⟨(hQ.2.2.2.2.1 L ρ).1, fun j => ?_⟩
    · rw [← hDa]
      exact hD.2.1.2 i
    · rw [← hRootIffIdentity]
      exact hΦ₁.2 i j
    · change ρ (M.val i j) = _
      rw [hqv a i j, ← (hQ.2.2.2.2.1 L ρ).2, ← hcomm]
      rfl
  cases D with
  | mk C v =>
    change C = (C' a).map ρ at hDa
    subst hDa
    change (⟨(C' a).map ρ, v⟩ : CellData L g n) = ⟨(C' a).map ρ, fun i => ρ ∘ q a i⟩
    congr 1
    funext i
    exact hvalImpl i

theorem isAdmissibleGenusGt (tableInProof : IsAdmissibleSubsemiringDepCondition) {K K' ι : Type} [Field K] [Field K'] (ρ : K →+* K')
    {g n : ℕ} (hg : 0 < g) {M : CellData K g n} {M' : ι → CellData K g n} (hM : M.IsAdmissibleImpl)
    (h : M.CellDataCondition M') : (M.map ρ).CellDataCondition (fun a => (M' a).map ρ) := by
  refine ⟨fun a => ?_, fun L _ ρ' S b D hD => ?_⟩
  · obtain ⟨b, hb⟩ := h.1 a
    exact ⟨ρ ∘ b, ((tableInProof K g n M hg hM).2.2.2.2.2.2 K' ρ).2.1 _ _ _ hb⟩
  · rw [arithmeticGeneratorsConditionEq_2] at hD
    obtain ⟨a, ha⟩ := h.2 L (ρ'.comp ρ) S b D hD
    exact ⟨a, by rw [ha, arithmeticGeneratorsConditionEq_2]⟩

end Arithmetic.MilnorWood.MarkedCurves.ProofTable.RCellsTheory
