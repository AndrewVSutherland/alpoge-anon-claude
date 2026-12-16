module

public import P.GaussianGeometryEstimates.Ultralimits.ProjectiveVarietiesRealConditionData
public import P.GaussianGeometryEstimates.Ultralimits.ZeroSmulLast
public import P.GaussianGeometryEstimates.Ultralimits.DistBound2
import P.GaussianGeometryEstimates.Ultralimits.IsCoprimeOneRightUpper

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace ArithmeticProofFramework.Ultralimits

open RadialMetricAction
namespace IndepCondition
variable {R : UltrafilterFilterAtTopUniformOnData} (S : IndepCondition R)

private theorem existsEmptyElim {σ : Type} [Fintype σ] {z : σ → ℕ → ℝ} (hz : ∀ α, R.FilterLogCondition (z α)) :
    ∃ Z, R.LocMeasureCondition_2 Z z :=
  (UltrafilterFilterAtTopUniformOnData.elimGt_3 (σ := Empty) (Z := fun α => α.elim) (fun α => α.elim) hz).imp fun _ => And.left

private theorem filterCondition_8 {𝔖 : Set (ℕ → ℝ)} (count : 𝔖.Countable)
    {Q : ∀ m, (Fin m → submoduleProjectiveVarieties) → (Fin m → ℕ → ℝ) → (ℕ → ℕ) → Prop}
    (h : ∀ m Z z, R.LocMeasureCondition_2 Z z → R.FilterCondition (Q m Z z)) : R.FilterCondition fun P => ∀ m (z : Fin m → ℕ → ℝ),
      (∀ α, z α ∈ 𝔖) → (∀ α, R.FilterLogCondition (z α)) → ∃ Z, R.LocMeasureCondition_2 Z z ∧ Q m Z z P := by
  refine .all fun m => .tailGt (Set.countable_pi fun _ => count) fun z _ => .instMaxInProof fun hz => ?_
  obtain ⟨Z, hZImpl⟩ := existsEmptyElim hz
  exact (h m Z z hZImpl).mono fun P hP => ⟨Z, hZImpl, hP⟩

private theorem existsEquivFinCompDef {𝔖 : Set (ℕ → ℝ)} {Q : ∀ m, (Fin m → submoduleProjectiveVarieties) → (Fin m → ℕ → ℝ) → Prop}
    (h : ∀ m (z : Fin m → ℕ → ℝ), (∀ α, z α ∈ 𝔖) → (∀ α, R.FilterLogCondition (z α)) → ∃ Z, R.LocMeasureCondition_2 Z z ∧ Q m Z z)
    {σ : Type} [Fintype σ] {Z : σ → submoduleProjectiveVarieties} {z} (hZImpl : R.LocMeasureCondition_2 Z z) (hz : ∀ α, z α ∈ 𝔖) :
    ∃ (m : ℕ) (e : σ ≃ Fin m) (Z₀ : Fin m → submoduleProjectiveVarieties), R.LocMeasureCondition_2 Z₀ (z ∘ e.symm) ∧ R.LocMeasureCondition_2 (Z₀ ∘ e) z ∧
      Q m Z₀ (z ∘ e.symm) := by
  let e := Fintype.equivFin σ
  obtain ⟨Z₀, dependsOnInProof_13, hQ⟩ := h _ (z ∘ e.symm) (fun _ => hz _) fun _ => hZImpl.2.1 _
  exact ⟨_, e, Z₀, dependsOnInProof_13, by simpa [Function.comp_def] using dependsOnInProof_13.comp e.toEmbedding, hQ⟩

variable {𝔖 : Set (ℕ → ℝ)} (count : 𝔖.Countable)
include count

private theorem filterConditionGtFin_4 : R.FilterCondition fun P => S.valuationLePow_3.RangeValuationSubringCondition (.fin P) 𝔖 := by
  have rangeBiUnion := filterCondition_8 count (Q := fun _ Z _ P => S.valuationLePow_3.ScalarColumnImageDepCondition (.fin P) (Set.range (S.K Z)))
    fun _ _ _ hZImpl => DivAtTopTendstoConstNhdsTheory.filterConditionGtFin_2 (.famInProof_2 hZImpl)
  refine (rangeBiUnion.depGt UltrafilterFilterAtTopUniformOnData.filterConditionGtFin).mono fun P ⟨h, hP⟩ σ _ Z z hZImpl hz => ?_
  obtain ⟨m, e, Z₀, dependsOnInProof_13, dependsOnInProof_15, clean⟩ := existsEquivFinCompDef h hZImpl hz
  exact S.valuationLePow_3.rangeInProof_48 hP dependsOnInProof_15 hZImpl (S.valuationLePow_3.rangeInProof_37 (.famInProof_2 dependsOnInProof_13) e clean)

private theorem filterLeExp : R.FilterCondition fun P => ∀ (Z : Fin 2 → submoduleProjectiveVarieties) z, R.LocMeasureCondition_2 Z z → (∀ α, z α ∈ 𝔖) →
    (∀ᶠ i in (R.U : Filter ℕ), R.J i * Real.exp (z 1 i) ≤ Real.exp (z 0 i)) →
    S.valuationLePow_3.ScalarColumnImageDepCondition (.fin P) (Set.range (S.valuationLePow_3.K ![Z 0 + Z 1, Z 0])) := by
  have rangeBiUnion : R.FilterCondition fun P => ∀ z ∈ {z : Fin 2 → ℕ → ℝ | ∀ α, z α ∈ 𝔖}, (∀ α, R.FilterLogCondition (z α)) →
      (∀ᶠ i in (R.U : Filter ℕ), R.J i * Real.exp (z 1 i) ≤ Real.exp (z 0 i)) →
      ∃ Z, R.LocMeasureCondition_2 Z z ∧ S.valuationLePow_3.ScalarColumnImageDepCondition (.fin P) (Set.range (S.K ![Z 0 + Z 1, Z 0])) := by
    refine .tailGt (Set.countable_pi fun _ => count) fun z _ => .instMaxInProof fun hz => .instMaxInProof fun completionIdentity => ?_
    obtain ⟨Z, hZImpl⟩ := existsEmptyElim hz
    exact (DivAtTopTendstoConstNhdsTheory.filterConditionGtFin_2 (ConeActMulActionDepthData.famInProof_22 hZImpl completionIdentity)).mono fun P hP => ⟨Z, hZImpl, hP⟩
  refine (rangeBiUnion.depGt UltrafilterFilterAtTopUniformOnData.filterConditionGtFin).mono fun P ⟨h, hP⟩ Z z hZImpl hz completionIdentity => ?_
  obtain ⟨Z₀, dependsOnInProof_13, clean⟩ := h z hz hZImpl.2.1 completionIdentity
  exact S.valuationLePow_3.rangeInProof_46 hP dependsOnInProof_13 hZImpl completionIdentity clean

private theorem filterConditionFin (hn : 0 < R.n) : R.FilterCondition fun P => ∀ w ∈ 𝔖, ∀ w' ∈ 𝔖,
    DivAtTopTendstoConstNhdsTheory.FilterExpCondition_3 R w w' → S.valuationLePow_3.MatrixTranslateIsSymmPhaseCases (.fin P) 𝔖 w w' := by
  have rangeBiUnion := filterCondition_8 count (Q := fun _ Z z P => ∀ α γ, α ≠ γ → DivAtTopTendstoConstNhdsTheory.FilterExpCondition_3 R (z α) (z γ) →
      S.valuationLePow_3.UpdateCondition_3 (.fin P) (coeffEqSupport P) Z α γ)
    fun _ _ _ hZImpl => .all fun _ => .all fun _ => .instMaxInProof fun hNeInProof => .instMaxInProof fun completionIdentity => DivAtTopTendstoConstNhdsTheory.finGt hn hZImpl hNeInProof completionIdentity
  refine (rangeBiUnion.depGt UltrafilterFilterAtTopUniformOnData.filterConditionGtFilter).mono fun P ⟨h, subInProof⟩ w hw w' hw' completionIdentity σ _ _ Z z α γ a hNeInProof hZImpl hα hγ sumMemSubmodule_2 ha => ?_
  subst hα hγ
  have hz : ∀ δ, z δ ∈ 𝔖 := fun δ => by
    by_cases h₁ : δ = α
    · rwa [h₁]
    by_cases h₂ : δ = γ
    · rwa [h₂]
    exact sumMemSubmodule_2 δ h₁ h₂
  obtain ⟨m, e, Z₀, dependsOnInProof_13, dependsOnInProof_15, step⟩ := existsEquivFinCompDef h hZImpl hz
  have size := Exists.intro _ (completionIdentity.addGtLog dependsOnInProof_15 hNeInProof subInProof)
  exact S.valuationLePow_3.updateCondition_2 (UltrafilterFilterAtTopUniformOnData.finInProof_4 subInProof) dependsOnInProof_15 hZImpl hNeInProof size (S.valuationLePow_3.updateCondition (.famInProof_2 dependsOnInProof_13) e hNeInProof
    size (step _ _ (e.injective.ne hNeInProof) (by simpa using completionIdentity))) a ha

omit count in
theorem algebIdentity (hn : 0 < R.n) :
    ∀ 𝔖 : Set (ℕ → ℝ), 𝔖.Countable → ∃ 𝒢 : ℕ → Finset ℕ, (∀ i, 𝒢 i ⊆ R.subInProof i) ∧
    {p : ℕ × ℕ | p.2 ∈ 𝒢 p.1} ∈ R.algebraMapGt ∧ ∀ P : ℕ → ℕ, (∀ᶠ i in (R.U : Filter ℕ), P i ∈ 𝒢 i) →
      S.valuationLePow_3.ValuationCondition 𝔖 P := fun _ count =>
  ((S.filterConditionGtFin_4 count).depGt ((S.filterLeExp count).depGt (S.filterConditionFin count hn))).jLeFinrank
end IndepCondition

end ArithmeticProofFramework.Ultralimits
