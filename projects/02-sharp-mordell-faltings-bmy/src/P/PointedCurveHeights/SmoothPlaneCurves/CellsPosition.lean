import P.PointedCurveHeights.SmoothPlaneCurves.PointedCech
import P.PointedCurveHeights.SmoothPlaneCurves.Genus
import P.PointedCurveHeights.SmoothPlaneCurves.CoeffConditionIdentity2
import P.PointedCurveHeights.SmoothPlaneCurves.AdjoinDistinct
import P.PointedCurveHeights.SmoothPlaneCurves.AbcAndLogarithmicRadicalBound

noncomputable section

open NumberField MvPolynomial Matrix
open scoped LaurentSeries

namespace Arithmetic.MilnorWood.PlaneCurves
open GenusImpl GenusImpl.NormalForms PositionExistsConstTheory SupportSmulSubsetLeftSmulFinsumTheory RegularGeneratorsTheory OfNonunitsAddPositionTheory

private theorem ringHomEqY_2 {F : Type} [Field F] (y : F⸨X⸩) : y.map (RingHom.id F) = y := by
  ext n
  rfl

private theorem coeffCondition_23 {E : Type} [Field E] {k : ℕ} {y : E⸨X⸩} (ho : y.order = -(k : ℤ))
    (hl : y.leadingCoeff = 1) : CoeffCondition_2 k y := by
  have hy : y ≠ 0 := by
    intro h
    simp [h] at hl
  refine ⟨?_, fun n hn => HahnSeries.coeff_eq_zero_of_lt_order (by rwa [ho])⟩
  rw [← ho, ← hl, HahnSeries.leadingCoeff_eq]

theorem cellsPosition : PlaneModelCondition_3 := by
  intro cells pointedInProof_2 position pointedInProof_3 pointedInProof_4 pointedInProof powOneAlgebraMap δ Δ hδ hΔ F _ _ G x hG hsmImpl hx hx0
  obtain ⟨G₀, X₀, X, ρ, l, hpos, hX, hl, hSumNeZero, hreg⟩ :=
    sumIdentity_278 pointedInProof_2 position G x hG hsmImpl hx hx0
  have hCells_7 : funcGtCardIdentity X = funcGtCardIdentity X₀ := by
    simpa only [ringHomEqY_2] using (hreg F (RingHom.id F)).1
  have hA : IsPointedCurve (genusImpl δ) (funcGtCardIdentity X) := by
    rw [hCells_7]
    exact genusInProof_6 cells pointedInProof_2 pointedInProof_3 pointedInProof_4 pointedInProof hδ hpos
  have hg : 0 < genusImpl δ := Nat.choose_pos (by omega)
  refine ⟨X, ρ, hX, hA, fun w a hw ha valueInProof_8 => goodReductionGenus pointedInProof_2 position powOneAlgebraMap
    (fun h => isAdmissibleIdentity pointedInProof_2 pointedInProof_3 pointedInProof_4 h) hδ hΔ hG hsmImpl hx hx0 hX w a hw ha valueInProof_8, ?_⟩
  intro E _ _ v ι μ hι
  set φ : F →+* E := algebraMap F E with hφ
  obtain ⟨C, hcoverAdm, hCe, hCr⟩ := (cells.rootIff.extensionsInProof F (genusImpl δ) (funcGtCardIdentity X)).1 hA.2.1 hA.2.2
  obtain ⟨μ', Φ, hμ', hΦ, hCellsHcoverAdm⟩ := coeffConditionIdentity_2 cells C hcoverAdm hCe hCr v ι μ hι
  set oneLtTop : Fin 3 → E⸨X⸩ := fun i => (X i).map φ with hXE
  have hCells_6 : AevalCoeffCondition (map φ G) (φ ∘ x) oneLtTop (ρ.map φ) := ((pointedInProof_2 δ F G hG).2 x X ρ hX).2.1 E φ
  obtain ⟨hPointed, ρ', hPowEqBy_123, hLamBound_4⟩ := ((pointedInProof_2 δ E (map φ G) (hG.map φ)).2 (φ ∘ x) oneLtTop (ρ.map φ) hCells_6).2.2.1 μ' Φ hΦ
  obtain ⟨D, hDv, -, hDr⟩ := isAdmissibleIdentity pointedInProof_2 pointedInProof_3 pointedInProof_4 hpos
  have hDF : D.ring = funcGtCardIdentity X₀ := by
    have hmapid : D.map (RingHom.id F) = D := by
      cases D
      simp only [MvPolynomialPolynomialConstBallData.map, ringHomEqY_2]
    simpa only [hmapid, ringHomEqY_2] using hDr F (RingHom.id F)
  have hCells_10 : funcGtCardIdentity oneLtTop = funcGtCardIdentity (fun i => (X₀ i).map φ) := (hreg E φ).1
  have hDE : (D.map φ).ring = funcGtCardIdentity oneLtTop := by rw [hCells_10, hDr E φ]
  have hmem : ∀ f ∈ funcGtCardIdentity X, f.map φ ∈ funcGtCardIdentity oneLtTop := by
    intro f hf
    rw [← hDE]
    exact ((cells.rootIff.genusInProof F (genusImpl δ) D hDv).2.2.2.2.2.1 E φ).2.2.2.1 f (by rwa [hDF, ← hCells_7])
  have hspanImpl : ∀ y ∈ Submodule.span E (Set.range ι), y ∈ funcGtCardIdentity (Φ ∘ oneLtTop) := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem _ h =>
      obtain ⟨f, rfl⟩ := h
      rw [hCellsHcoverAdm f, ← hPointed]
      exact Subalgebra.mem_map.2 ⟨_, hmem f.1 f.2, rfl⟩
    | zero => exact Subalgebra.zero_mem _
    | add _ _ _ _ h₁ h₂ => exact Subalgebra.add_mem _ h₁ h₂
    | smul a _ _ h =>
      exact aMembership_4 _ a h
  have hk : ∀ k ∈ Set.Icc (2 * genusImpl δ) (4 * genusImpl δ), ∃ y ∈ funcGtCardIdentity (Φ ∘ oneLtTop), CoeffCondition_2 k y ∧
      LowStepFtopData {w | v w ≤ 1} y := by
    intro k hk
    obtain ⟨y, hy, ho, hl, hvImpl⟩ := hι.2.2 k hk
    exact ⟨y, hspanImpl y hy, coeffCondition_23 ho hl, hvImpl⟩
  obtain ⟨y, hyr, hymImpl, hyv⟩ := hk (2 * genusImpl δ) ⟨le_rfl, by omega⟩
  obtain ⟨z, hzr, hzmImpl, hzvImpl⟩ := hk (2 * genusImpl δ + 1) ⟨by omega, by omega⟩
  obtain ⟨C', isAdmissibleInProof_14, -, hCellsGenus⟩ := (cells.genusInProof_3 E (genusImpl δ) (D.map φ)
    μ' (((cells.rootIff.genusInProof F (genusImpl δ) D hDv).2.2.2.2.2.1 E φ).1)).2.1 Φ hΦ
  have hRangeEqHS : C'.ring = funcGtCardIdentity (Φ ∘ oneLtTop) := by rw [← hCellsGenus.2, hDE, hPointed]
  have hCells_4 := evalPderivMapGt pointedInProof_2 hpos φ
  obtain ⟨c, hc0, hc⟩ := (pointedInProof_4 δ E _ _ hCells_4).2
  have hcXImpl : ∀ j, Φ c * (Φ ∘ oneLtTop) j ∈ funcGtCardIdentity (Φ ∘ oneLtTop) := by
    intro j
    have h₁ := (hreg E φ).2 c hc j
    rw [← hCells_10] at h₁
    rw [Function.comp_apply, ← map_mul, ← hPointed]
    exact Subalgebra.mem_map.2 ⟨_, h₁, rfl⟩
  have hLENeZero : ∑ i, φ (l i) * (φ ∘ x) i = 0 := by
    simp only [Function.comp_apply, ← map_mul, ← map_sum, hl, map_zero]
  have hSumDistinct_4 : ∑ i, φ (l i) • (Φ ∘ oneLtTop) i ≠ 0 := by
    have h₁ : ∑ i, φ (l i) • oneLtTop i = (∑ i, l i • X i).map φ := by
      ext n
      simp [hXE, Fin.sum_univ_three, map_add, map_mul]
    have h₂ : ∑ i, φ (l i) • (Φ ∘ oneLtTop) i = Φ (∑ i, φ (l i) • oneLtTop i) := by
      simp only [Function.comp_apply, map_sum, mapMulAlgEquivEq]
    rw [h₂, h₁]
    intro h
    apply hSumNeZero
    have h' : (∑ i, l i • X i).map φ = 0 := (map_eq_zero_iff Φ Φ.injective).1 h
    ext n
    have h₃ : φ (∑ i, l i * (X i).coeff n) = 0 := by
      simpa [map_sum, map_mul] using congrArg (fun s => s.coeff n) h'
    simpa using (map_eq_zero φ).1 h₃
  obtain ⟨c', n, H, H', hc', hHcHH, hH, hHImpl, hNeInProof, heq⟩ := adjoinDistinct_2 cells hg hPowEqBy_123 C'
    isAdmissibleInProof_14 hRangeEqHS (fun i => φ (l i)) hLENeZero hSumDistinct_4 (Φ c) ((map_ne_zero_iff Φ Φ.injective).2 hc0) hcXImpl y z hyr hzr hymImpl hzmImpl
  refine ⟨Φ ∘ oneLtTop, ρ', c', y, z, n, H, H', hPowEqBy_123, ?_, hymImpl, hzmImpl, hyv, hzvImpl, hc', hHcHH, hH, hHImpl, hNeInProof, heq⟩
  rw [hLamBound_4, hμ']
  rfl

end Arithmetic.MilnorWood.PlaneCurves
