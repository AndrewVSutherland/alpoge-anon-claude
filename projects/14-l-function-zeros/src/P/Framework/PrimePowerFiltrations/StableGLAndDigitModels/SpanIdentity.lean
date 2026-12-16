module

public import P.Framework.PrimePowerFiltrations.AsymptoticGeometry.AsymptoticDist
public import P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.BoxInner

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
open RadialMetricAction IsCompleteCAT0 ResidueGeometry
variable {X : Type} [MetricSpace X] [RadialMetricAction X] [IsCompleteCAT0 X] {σ τ : Type}

namespace RadialMetricAction.SmulBoxMatrixInfixlData
variable {𝒦 : Set X} (h : SmulBoxMatrixInfixlData 𝒦)
include h
theorem spanIdentity_28 {s : Finset σ} {t : Finset τ} {u : σ → X} {v : τ → X} (hu : ∀ i ∈ s, u i ∈ 𝒦)
    (hvImpl : ∀ i ∈ t, v i ∈ 𝒦) (e : ∀ z ∈ 𝒦, ∑ i ∈ s, conePairing z (u i) = ∑ i ∈ t, conePairing z (v i)) :
    boxSum s u = boxSum t v :=
  h.ext (h.spanMembership hu) (h.spanMembership hvImpl) fun z hz => by
    rw [h.matrixBound_2 hz hu, h.matrixBound_2 hz hvImpl, e z hz]
theorem spanIdentity_33 {s : Finset σ} {t : Finset τ} {u : σ → τ → X}
    (hu : ∀ i ∈ s, ∀ k ∈ t, u i k ∈ 𝒦) :
    (boxSum s fun i => boxSum t fun k => u i k) = boxSum t fun k => boxSum s fun i => u i k := by
  refine h.spanIdentity_28 (fun i hi => h.spanMembership (hu i hi))
    (fun k hk => h.spanMembership fun i hi => hu i hi k hk) fun z hz => ?_
  rw [Finset.sum_congr rfl fun i hi => h.matrixBound_2 hz (hu i hi),
    Finset.sum_congr rfl fun k hk => h.matrixBound_2 hz fun i hi => hu i hi k hk, Finset.sum_comm]
theorem spanIdentity_29 [DecidableEq σ] {s t : Finset σ} (hd : Disjoint s t) {u : σ → X}
    (hu : ∀ i ∈ s ∪ t, u i ∈ 𝒦) : boxSum (s ∪ t) u = boxSum s u ⊞₂ boxSum t u := by
  have hs : ∀ i ∈ s, u i ∈ 𝒦 := fun i hi => hu i (Finset.mem_union_left t hi)
  have ht : ∀ i ∈ t, u i ∈ 𝒦 := fun i hi => hu i (Finset.mem_union_right s hi)
  refine h.ext (h.spanMembership hu) (h.box _ (h.spanMembership hs) _ (h.spanMembership ht)) fun z hz => ?_
  rw [h.add _ (h.spanMembership hs) _ (h.spanMembership ht) z hz, h.matrixBound_2 hz hu, h.matrixBound_2 hz hs,
    h.matrixBound_2 hz ht, Finset.sum_union hd]
theorem spanIdentity_7 (f : τ ↪ σ) {t : Finset τ} {u : σ → X} (hu : ∀ i ∈ t, u (f i) ∈ 𝒦) :
    boxSum (t.map f) u = boxSum t fun i => u (f i) := by
  have hu' : ∀ i ∈ t.map f, u i ∈ 𝒦 := by
    simpa only [Finset.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂] using hu
  exact h.spanIdentity_28 hu' hu fun z _ => Finset.sum_map t f _
theorem matrixIdentity_76 {s : Finset σ} {t : Finset τ} {u : σ → X} {v : τ → X} (hu : ∀ i ∈ s, u i ∈ 𝒦)
    (hvImpl : ∀ i ∈ t, v i ∈ 𝒦) : conePairing (boxSum s u) (boxSum t v) = ∑ i ∈ s, ∑ k ∈ t, conePairing (u i) (v k) := by
  rw [h.matrixBound_2 (h.spanMembership hu) hvImpl, Finset.sum_comm]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [matrixIdentity, h.matrixBound_2 (hvImpl k hk) hu]
  exact Finset.sum_congr rfl fun i _ => matrixIdentity _ _
end RadialMetricAction.SmulBoxMatrixInfixlData

namespace ResidueGeometry
variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K}
theorem spanEqCard (s : Finset σ) (x : M.F) : (boxSum s fun _ => x) = (s.card : ℝ≥0) • x := by
  have hp := smulBoxIdentityGe x x
  have mem : ∀ c : ℝ≥0, c • x ∈ {y | ∃ a b : ℝ≥0, y = a • x ⊞₂ b • x} :=
    fun c => ⟨c, 0, by rw [RadialMetricAction.valueEqZero_3, boxEqTop]⟩
  have hx : x ∈ {y | ∃ a b : ℝ≥0, y = a • x ⊞₂ b • x} := by simpa using mem 1
  refine hp.ext (hp.spanMembership fun _ _ => hx) (mem _) fun z hz => ?_
  rw [hp.matrixBound_2 hz fun _ _ => hx, matrixIdentity_2, Finset.sum_const, nsmul_eq_mul]
  rfl
theorem spanIdentity_23 (u : Fin 2 → M.F) : boxSum Finset.univ u = u 0 ⊞₂ u 1 := by
  have hp := smulBoxIdentityGe (u 0) (u 1)
  have h0 : u 0 ∈ {y | ∃ a b : ℝ≥0, y = a • u 0 ⊞₂ b • u 1} :=
    ⟨1, 0, by rw [RadialMetricAction.valueEqZero_3, boxEqTop, one_smul]⟩
  have h1 : u 1 ∈ {y | ∃ a b : ℝ≥0, y = a • u 0 ⊞₂ b • u 1} :=
    ⟨0, 1, by rw [RadialMetricAction.valueEqZero_3, xIdentity, one_smul]⟩
  have hu : ∀ i, u i ∈ {y | ∃ a b : ℝ≥0, y = a • u 0 ⊞₂ b • u 1} := fun i => by
    fin_cases i
    exacts [h0, h1]
  rw [show (Finset.univ : Finset (Fin 2)) = insert 0 {1} by decide,
    spanIdentity_4 hp (by decide) fun i _ => hu i, spanIdentity_8]
end ResidueGeometry

end ArithmeticProofFramework
