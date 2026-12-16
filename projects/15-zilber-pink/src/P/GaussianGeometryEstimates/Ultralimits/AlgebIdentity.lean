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

private theorem filterCondition_9 {𝔖 : Set (ℕ → ℝ)} (count : 𝔖.Countable) (m : ℕ)
    {Q : (Fin m → submoduleProjectiveVarieties) → (Fin m → ℕ → ℝ) → (ℕ → ℕ) → Prop}
    (h : ∀ Z z, R.LocMeasureCondition_2 Z z → R.FilterCondition (Q Z z)) : R.FilterCondition fun P => ∀ z : Fin m → ℕ → ℝ,
      (∀ α, z α ∈ 𝔖) → (∀ α, R.FilterLogCondition (z α)) → ∃ Z, R.LocMeasureCondition_2 Z z ∧ Q Z z P := by
  have : Countable 𝔖 := count.to_subtype
  have key : ∀ y : Fin m → 𝔖, R.FilterCondition fun P => (∀ α, R.FilterLogCondition (y α : ℕ → ℝ)) →
      ∃ Z, R.LocMeasureCondition_2 Z (fun α => (y α : ℕ → ℝ)) ∧ Q Z (fun α => (y α : ℕ → ℝ)) P := fun y =>
    UltrafilterFilterAtTopUniformOnData.FilterCondition.instMaxInProof fun hy => by
      obtain ⟨Z, hZImpl, -⟩ := UltrafilterFilterAtTopUniformOnData.elimGt_3 (R := R) (σ := Empty) (Z := fun e => e.elim) (fun e => e.elim) hy
      exact (h Z _ hZImpl).mono fun P hP => ⟨Z, hZImpl, hP⟩
  exact (UltrafilterFilterAtTopUniformOnData.FilterCondition.all key).mono fun P hP z hz hs => hP (fun α => ⟨z α, hz α⟩) hs

private theorem filterConditionGtFin_4 {𝔖 : Set (ℕ → ℝ)} (count : 𝔖.Countable) :
    R.FilterCondition fun P => S.valuationLePow_3.RangeValuationSubringCondition (.fin P) 𝔖 := by
  have hm : ∀ m : ℕ, R.FilterCondition fun P => ∀ z : Fin m → ℕ → ℝ, (∀ α, z α ∈ 𝔖) → (∀ α, R.FilterLogCondition (z α)) →
      ∃ Z, R.LocMeasureCondition_2 Z z ∧ S.valuationLePow_3.ScalarColumnImageDepCondition (.fin P) (Set.range (S.valuationLePow_3.K Z)) :=
    fun m => filterCondition_9 count m fun Z _ hZImpl =>
      DivAtTopTendstoConstNhdsTheory.filterConditionGtFin_2 (S := S) (ConeActMulActionDepthData.FamImpl.famInProof_2 hZImpl)
  refine ((UltrafilterFilterAtTopUniformOnData.FilterCondition.all hm).depGt UltrafilterFilterAtTopUniformOnData.filterConditionGtFin).mono fun P hP => ?_
  intro σ _ Z z hZImpl hz
  obtain ⟨hP, hok⟩ := hP
  let e := Fintype.equivFin σ
  have hZe : R.LocMeasureCondition_2 (Z ∘ e.symm) (z ∘ e.symm) := hZImpl.comp e.symm.toEmbedding
  obtain ⟨Z₀, dependsOnInProof_13, hc⟩ := hP _ (z ∘ e.symm) (fun α => hz _) hZe.2.1
  have h := S.valuationLePow_3.rangeInProof_37 (ConeActMulActionDepthData.FamImpl.famInProof_2 hZe) e (S.valuationLePow_3.rangeInProof_48 hok dependsOnInProof_13 hZe hc)
  have e' : (Z ∘ e.symm) ∘ e = Z := by funext β; simp
  rwa [e'] at h

private theorem filterLeExp {𝔖 : Set (ℕ → ℝ)} (count : 𝔖.Countable) :
    R.FilterCondition fun P => ∀ (Z : Fin 2 → submoduleProjectiveVarieties) z, R.LocMeasureCondition_2 Z z → (∀ α, z α ∈ 𝔖) →
      (∀ᶠ i in (R.U : Filter ℕ), R.J i * Real.exp (z 1 i) ≤ Real.exp (z 0 i)) →
      S.valuationLePow_3.ScalarColumnImageDepCondition (.fin P) (Set.range (S.valuationLePow_3.K ![Z 0 + Z 1, Z 0])) := by
  have h2 := filterCondition_9 count 2 (Q := fun Z z P =>
      (∀ᶠ i in (R.U : Filter ℕ), R.J i * Real.exp (z 1 i) ≤ Real.exp (z 0 i)) →
      S.valuationLePow_3.ScalarColumnImageDepCondition (.fin P) (Set.range (S.valuationLePow_3.K ![Z 0 + Z 1, Z 0])))
    fun Z z hZImpl => UltrafilterFilterAtTopUniformOnData.FilterCondition.instMaxInProof fun hz => DivAtTopTendstoConstNhdsTheory.filterConditionGtFin_2 (S := S) (ConeActMulActionDepthData.famInProof_22 hZImpl hz)
  refine (h2.depGt UltrafilterFilterAtTopUniformOnData.filterConditionGtFin).mono fun P hP Z z hZImpl hz hJImpl => ?_
  obtain ⟨Z₀, dependsOnInProof_13, hc⟩ := hP.1 z hz hZImpl.2.1
  exact S.valuationLePow_3.rangeInProof_46 hP.2 dependsOnInProof_13 hZImpl hJImpl (hc hJImpl)

private theorem filterConditionFin (hn : 0 < R.n) {𝔖 : Set (ℕ → ℝ)} (count : 𝔖.Countable) :
    R.FilterCondition fun P => ∀ w ∈ 𝔖, ∀ w' ∈ 𝔖, DivAtTopTendstoConstNhdsTheory.FilterExpCondition_3 R w w' → S.valuationLePow_3.MatrixTranslateIsSymmPhaseCases (.fin P) 𝔖 w w' := by
  have hm : ∀ m : ℕ, R.FilterCondition fun P => ∀ z : Fin m → ℕ → ℝ, (∀ α, z α ∈ 𝔖) → (∀ α, R.FilterLogCondition (z α)) →
      ∃ Z, R.LocMeasureCondition_2 Z z ∧ ∀ α γ : Fin m, α ≠ γ → DivAtTopTendstoConstNhdsTheory.FilterExpCondition_3 R (z α) (z γ) →
        S.valuationLePow_3.UpdateCondition_3 (.fin P) (coeffEqSupport P) Z α γ :=
    fun m => filterCondition_9 count m fun Z z hZImpl =>
      UltrafilterFilterAtTopUniformOnData.FilterCondition.all fun α => UltrafilterFilterAtTopUniformOnData.FilterCondition.all fun γ =>
      UltrafilterFilterAtTopUniformOnData.FilterCondition.instMaxInProof fun hNeInProof => UltrafilterFilterAtTopUniformOnData.FilterCondition.instMaxInProof fun completionIdentity => DivAtTopTendstoConstNhdsTheory.finGt hn hZImpl hNeInProof completionIdentity
  refine (((UltrafilterFilterAtTopUniformOnData.FilterCondition.all hm).depGt UltrafilterFilterAtTopUniformOnData.filterConditionGtFin).depGt UltrafilterFilterAtTopUniformOnData.filterConditionGtFilter).mono fun P hP => ?_
  obtain ⟨⟨hP, hok⟩, hIcoInclusion⟩ := hP
  intro w hw w' hw' completionIdentity σ _ _ Z z α γ a hNeInProof hZImpl hα hγ hz hI
  have hz' : ∀ δ, z δ ∈ 𝔖 := fun δ => by
    by_cases h1 : δ = α
    · rwa [h1, hα]
    by_cases h2 : δ = γ
    · rwa [h2, hγ]
    exact hz δ h1 h2
  have hCompletionIdentityIdentity : DivAtTopTendstoConstNhdsTheory.FilterExpCondition_3 R (z α) (z γ) := by rw [hα, hγ]; exact completionIdentity
  let e := Fintype.equivFin σ
  have hZe : R.LocMeasureCondition_2 (Z ∘ e.symm) (z ∘ e.symm) := hZImpl.comp e.symm.toEmbedding
  obtain ⟨Z₀, dependsOnInProof_13, hs⟩ := hP _ (z ∘ e.symm) (fun β => hz' _) hZe.2.1
  have hByIdentity_683 : DivAtTopTendstoConstNhdsTheory.FilterExpCondition_3 R ((z ∘ e.symm) (e α)) ((z ∘ e.symm) (e γ)) := by
    simp only [Function.comp_apply, Equiv.symm_apply_apply]; exact hCompletionIdentityIdentity
  have hInjectiveDistinct_5 : e α ≠ e γ := e.injective.ne hNeInProof
  have h1 := S.valuationLePow_3.updateCondition_2 hok dependsOnInProof_13 hZe hInjectiveDistinct_5 ⟨_, hByIdentity_683.addGtLog dependsOnInProof_13 hInjectiveDistinct_5 hIcoInclusion⟩ (hs _ _ hInjectiveDistinct_5 hByIdentity_683)
  have h2 := S.valuationLePow_3.updateCondition (ConeActMulActionDepthData.FamImpl.famInProof_2 hZe) e hNeInProof ⟨z α, by
    simp only [Function.comp_apply, Equiv.symm_apply_apply]; exact hCompletionIdentityIdentity.addGtLog hZImpl hNeInProof hIcoInclusion⟩ h1
  have e' : (Z ∘ e.symm) ∘ e = Z := by funext β; simp
  rw [e'] at h2
  exact h2 a hI

variable {𝔖 : Set (ℕ → ℝ)} (count : 𝔖.Countable)
include count

omit count in
theorem algebIdentity (hn : 0 < R.n) :
    ∀ 𝔖 : Set (ℕ → ℝ), 𝔖.Countable → ∃ 𝒢 : ℕ → Finset ℕ, (∀ i, 𝒢 i ⊆ R.subInProof i) ∧
    {p : ℕ × ℕ | p.2 ∈ 𝒢 p.1} ∈ R.algebraMapGt ∧ ∀ P : ℕ → ℕ, (∀ᶠ i in (R.U : Filter ℕ), P i ∈ 𝒢 i) →
      S.valuationLePow_3.ValuationCondition 𝔖 P := by
  intro 𝔖 count
  obtain ⟨𝒢, h𝒢, hDepGtIdentity, hgood⟩ := ((filterConditionGtFin_4 S count).depGt
    ((filterLeExp S count).depGt (filterConditionFin S hn count))).jLeFinrank
  exact ⟨𝒢, h𝒢, hDepGtIdentity, hgood⟩
end IndepCondition

end ArithmeticProofFramework.Ultralimits
