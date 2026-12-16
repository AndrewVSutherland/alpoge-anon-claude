import P.MilnorWoodMethod.HolomorphicFormNorms.MapMulAlgEquivEq
import P.MilnorWoodMethod.HolomorphicFormNorms.CellsTop

noncomputable section

namespace Arithmetic.MilnorWood.MarkedCurves.SubmoduleMvPolynomialCondition_3

open GenusImpl.MetricBallCondition
open GenusImpl.MetricBallCondition Set Cone GenusImpl
open scoped LaurentSeries

namespace isAdmissibleCells

variable {R R' : Type} [CommRing R] [CommRing R'] {g n : ℕ}

theorem coeffIdentity_119 (ρ : R →+* R') (y : R⸨X⸩) (k : ℤ) : (y.map ρ).coeff k = ρ (y.coeff k) := rfl

theorem hahnSeriesCoeffSumEq (C : MvPolynomialPolynomialConstBallData R g) (ρ : R →+* R') {a : ℕ} (b : Fin a → R) :
    (C.map ρ).instMulIdentityCard (ρ ∘ b) = (C.instMulIdentityCard b).map ρ := by
  ext k
  simp [MvPolynomialPolynomialConstBallData.instMulIdentityCard, MvPolynomialPolynomialConstBallData.map, map_sum]

theorem hahnSeriesIdentity_2 (ρ : R →+* R') (m : ℤ) :
    (HahnSeries.single m (1 : R)).map ρ = HahnSeries.single m (1 : R') := by
  ext k
  rw [coeffIdentity_119, HahnSeries.coeff_single, HahnSeries.coeff_single]
  split_ifs <;> simp

theorem isAdmissibleInProof_2 (pl : MetricDistPData) (cells : GenusImpl.NormalForms.TopIntSmulSubData) {M : CellData R g n} (hM : M.IsAdmissibleImpl)
    (ρ : R →+* R') : (M.map ρ).IsAdmissibleImpl :=
  ⟨((cells.rootIff.genusInProof R g M.toMvPolynomialPolynomialConstBallData hM.1).2.2.2.2.2.1 R' ρ).1,
    fun i => (((pl R g M.toMvPolynomialPolynomialConstBallData hM.1).2 _ (hM.2 i)).2.2.2.2.1 R' ρ).1⟩

theorem cellsRootIff_2 (pl : MetricDistPData) (cells : GenusImpl.NormalForms.TopIntSmulSubData) {M D : CellData R g n}
    (hM : M.IsAdmissibleImpl) {S : Finset ℕ} {b : Fin (2 * g) → R} (h : M.SmoothMatrixMembershipCondition S b D) (ρ : R →+* R') :
    (M.map ρ).SmoothMatrixMembershipCondition S (ρ ∘ b) (D.map ρ) := by
  obtain ⟨⟨⟨hb, -, hS, -⟩, hN, hJImpl⟩, hD, Φ, ⟨hI, hvImpl⟩, hΦ⟩ := h
  obtain ⟨Φ', latticeInProof_18, hExtra_4⟩ := ((cells.rootIff.genusInProof_2 R).2 1).2 Φ hI.1 |>.2.2.1 R' ρ
  have hIso := (cells.rootIff.genusInProof R g M.toMvPolynomialPolynomialConstBallData hM.1).2.2.2.2.2.1 R' ρ |>.2.2.2.2
    D.toMvPolynomialPolynomialConstBallData 1 Φ Φ' hD.1 hI latticeInProof_18 hExtra_4
  have hMaxBound_2 := (cells.rootIff.genusInProof R g D.toMvPolynomialPolynomialConstBallData hD.1).2.2.2.2.2.1 R' ρ
  rw [map_one] at hIso
  have hfnImpl : Φ' ((M.map ρ).instMulIdentityCard (ρ ∘ b)) = HahnSeries.single (-(2 * g : ℕ) : ℤ) 1 := by
    show Φ' ((M.toMvPolynomialPolynomialConstBallData.map ρ).instMulIdentityCard (ρ ∘ b)) = _
    rw [hahnSeriesCoeffSumEq, hExtra_4, hΦ, hahnSeriesIdentity_2]
  refine ⟨⟨⟨fun h hh => ?_, hMaxBound_2.1, hS, Φ', hIso, hfnImpl⟩, hMaxBound_2.2.2.1 hN, ?_⟩,
    isAdmissibleInProof_2 pl cells hD ρ, Φ', ⟨hIso, fun i j => ?_⟩, hfnImpl⟩
  · show ρ (b h) = 0
    rw [hb h hh, map_zero]
  · show IsUnit (D.toMvPolynomialPolynomialConstBallData.map ρ).arithmeticEqMvPolynomial
    rw [hMaxBound_2.2.1]
    exact hJImpl.map ρ
  · show ρ (M.val i j) = valueImpl (ρ ∘ D.val i) (Φ' ((M.f j).map ρ))
    rw [hExtra_4, hvImpl i j]
    exact ((((pl R g D.toMvPolynomialPolynomialConstBallData hD.1).2 _ (hD.2 i)).2.2.2.2.1 R' ρ).2 (Φ (M.f j))).symm

end isAdmissibleCells

theorem isAdmissibleCells : ArithmeticGeneratorsCondition_21 := by
  intro aevalEqZero_7 g n R R' ι _ _ ρ M _ _ hM
  refine ⟨isAdmissibleCells.isAdmissibleInProof_2 aevalEqZero_7.freeRingFilterCondition aevalEqZero_7.cells hM ρ,
    fun S b D h => isAdmissibleCells.cellsRootIff_2 aevalEqZero_7.freeRingFilterCondition aevalEqZero_7.cells hM h ρ,
    fun M' hslImpl => ⟨fun a => ?_, fun L _ ρ' S b D hD => ?_⟩⟩
  · obtain ⟨b, hb⟩ := hslImpl.1 a
    exact ⟨ρ ∘ b, isAdmissibleCells.cellsRootIff_2 aevalEqZero_7.freeRingFilterCondition aevalEqZero_7.cells hM hb ρ⟩
  · obtain ⟨a, rfl⟩ := hslImpl.2 L (ρ'.comp ρ) S b D hD
    exact ⟨a, rfl⟩

end Arithmetic.MilnorWood.MarkedCurves.SubmoduleMvPolynomialCondition_3
