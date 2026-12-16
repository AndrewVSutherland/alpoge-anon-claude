module

public import P.Framework.PrimePowerFiltrations.AsymptoticGeometry.ProjectionToBaseCongr

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry
open RadialMetricAction
variable {X : Type} [MetricSpace X] [RadialMetricAction X] [IsCompleteCAT0 X] {σ : Type} {s : Finset σ} {u v : σ → X}

private theorem foldrIdentity_9 (c : ℝ≥0) (l : List X) :
    c • l.foldr (· ⊞₂ ·) 0 = (l.map (c • ·)).foldr (· ⊞₂ ·) 0 := by
  induction l with
  | nil => simp
  | cons x l ih => simp [RadialMetricAction.boxIdentity, ih]

@[simp] theorem spanEqZero (u : σ → X) : boxSum ∅ u = 0 := by simp [boxSum]
@[simp] theorem spanIdentity_8 (a : σ) (u : σ → X) : boxSum {a} u = u a := by simp [boxSum]
theorem spanIdentity (h : ∀ i ∈ s, u i = v i) : boxSum s u = boxSum s v := by
  unfold boxSum
  rw [List.map_congr_left fun i hi => h i (Finset.mem_toList.1 hi)]
theorem spanIdentity_3 (c : ℝ≥0) (s : Finset σ) (u : σ → X) :
    c • boxSum s u = boxSum s fun i => c • u i := by
  simp only [boxSum, foldrIdentity_9, List.map_map]
  rfl
theorem spanEqZero_3 (h : ∀ i ∈ s, u i = 0) : boxSum s u = 0 := by
  rw [spanIdentity (v := fun i => (0 : ℝ≥0) • u i) fun i hi => by simp [h i hi], ← spanIdentity_3,
    RadialMetricAction.valueEqZero_3]

end ArithmeticProofFramework.ResidueGeometry

namespace ArithmeticProofFramework.RadialMetricAction.SmulBoxMatrixInfixlData
open ResidueGeometry
variable {X : Type} [MetricSpace X] [RadialMetricAction X] [IsCompleteCAT0 X] {σ : Type} {s : Finset σ} {u v : σ → X}
  {𝒦 : Set X} (h : SmulBoxMatrixInfixlData 𝒦)
include h

theorem coneGen : SmulBoxSpanDisjointUnionRightData 𝒦 := ⟨h.zero, h.smul, h.box⟩
theorem spanMembership (hu : ∀ i ∈ s, u i ∈ 𝒦) : boxSum s u ∈ 𝒦 := h.coneGen.spanInProof hu
theorem elimCone {setInProof_5 : Set X} (h' : SmulBoxSpanDisjointUnionRightData setInProof_5) (sub : setInProof_5 ⊆ 𝒦) : SmulBoxMatrixInfixlData setInProof_5 :=
  ⟨h'.zero, h'.smul, h'.box, fun x hx y hy z hz => h.add x (sub hx) y (sub hy) z (sub hz)⟩
theorem ext {x y : X} (hx : x ∈ 𝒦) (hy : y ∈ 𝒦) (e : ∀ z ∈ 𝒦, conePairing z x = conePairing z y) : x = y := by
  have hxy : dist x y ^ 2 = 0 := by
    linarith [e x hx, e y hy, integrableOnEqIoi x y, matrixEqPow x, matrixEqPow y, matrixIdentity y x]
  simpa using hxy
theorem matrixBound_2 {z : X} (hz : z ∈ 𝒦) (hu : ∀ i ∈ s, u i ∈ 𝒦) :
    conePairing z (boxSum s u) = ∑ i ∈ s, conePairing z (u i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hs : ∀ i ∈ s, u i ∈ 𝒦 := fun i hi => hu i (Finset.mem_insert_of_mem hi)
    rw [spanIdentity_4 h ha hu, h.add _ (hu a (Finset.mem_insert_self a s)) _ (h.spanMembership hs) z hz,
      ih hs, Finset.sum_insert ha]
theorem spanIdentity_5 (hu : ∀ i ∈ s, u i ∈ 𝒦) (hvImpl : ∀ i ∈ s, v i ∈ 𝒦) :
    boxSum s (fun i => u i ⊞₂ v i) = boxSum s u ⊞₂ boxSum s v := by
  have hw : ∀ i ∈ s, u i ⊞₂ v i ∈ 𝒦 := fun i hi => h.box _ (hu i hi) _ (hvImpl i hi)
  refine h.ext (h.spanMembership hw) (h.box _ (h.spanMembership hu) _ (h.spanMembership hvImpl)) fun z hz => ?_
  rw [h.matrixBound_2 hz hw, h.add _ (h.spanMembership hu) _ (h.spanMembership hvImpl) z hz, h.matrixBound_2 hz hu,
    h.matrixBound_2 hz hvImpl, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i hi => h.add _ (hu i hi) _ (hvImpl i hi) z hz
theorem spanIdentity_9 {a : σ} (ha : a ∈ s) (hu : u a ∈ 𝒦) (h0 : ∀ i ∈ s, i ≠ a → u i = 0) :
    boxSum s u = u a := by
  have hu' : ∀ i ∈ s, u i ∈ 𝒦 := fun i hi => by
    by_cases hia : i = a
    · rw [hia]; exact hu
    · rw [h0 i hi hia]; exact h.zero
  refine h.ext (h.spanMembership hu') hu fun z hz => ?_
  rw [h.matrixBound_2 hz hu']
  exact Finset.sum_eq_single_of_mem a ha fun i hi hNeInProof => by rw [h0 i hi hNeInProof, matrixEqZero]
theorem spanIdentity_15 {τ : Type} [Fintype σ] [Fintype τ] {w : σ × τ → X} (hw : ∀ q, w q ∈ 𝒦) :
    boxSum Finset.univ w = boxSum Finset.univ fun a => boxSum Finset.univ fun b => w (a, b) := by
  have hinImpl : ∀ a ∈ (Finset.univ : Finset σ), boxSum Finset.univ (fun b : τ => w (a, b)) ∈ 𝒦 :=
    fun a _ => h.spanMembership fun b _ => hw (a, b)
  refine h.ext (h.spanMembership fun q _ => hw q) (h.spanMembership hinImpl) fun z hz => ?_
  rw [h.matrixBound_2 hz fun q _ => hw q, h.matrixBound_2 hz hinImpl, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun a _ => (h.matrixBound_2 hz fun b _ => hw (a, b)).symm
theorem spanIdentity_38 {n : ℕ} {w : ℕ → X} (hw : ∀ i < n, w i ∈ 𝒦) :
    boxSum (Finset.range n) w = boxSum Finset.univ fun i : Fin n => w i := by
  have h1 : ∀ i ∈ Finset.range n, w i ∈ 𝒦 := fun i hi => hw i (Finset.mem_range.1 hi)
  have h2 : ∀ i ∈ (Finset.univ : Finset (Fin n)), w i ∈ 𝒦 := fun i _ => hw i i.2
  refine h.ext (h.spanMembership h1) (h.spanMembership h2) fun z hz => ?_
  rw [h.matrixBound_2 hz h1, h.matrixBound_2 hz h2, Fin.sum_univ_eq_sum_range (fun i => conePairing z (w i))]
theorem spanIdentity_19 {τ : Type} [Fintype σ] [Fintype τ] (i : τ ↪ σ) (hu : ∀ a, u a ∈ 𝒦)
    (h0 : ∀ a ∉ Set.range i, u a = 0) : boxSum Finset.univ u = boxSum Finset.univ (u ∘ i) := by
  refine h.ext (h.spanMembership fun a _ => hu a) (h.spanMembership fun b _ => hu (i b)) fun z hz => ?_
  rw [h.matrixBound_2 hz fun a _ => hu a, h.matrixBound_2 (u := u ∘ i) hz fun b _ => hu (i b)]
  have hs : ∑ a ∈ Finset.univ.map i, conePairing z (u a) = ∑ a, conePairing z (u a) :=
    Finset.sum_subset (Finset.subset_univ _) fun a _ ha => by
      rw [h0 a (by simpa using ha), matrixEqZero]
  rw [← hs]
  exact Finset.sum_map _ _ _
theorem elimBoxEq_2 {a b c d : X} (ha : a ∈ 𝒦) (hb : b ∈ 𝒦) (hc : c ∈ 𝒦) (hd : d ∈ 𝒦) :
    (a ⊞₂ b) ⊞₂ (c ⊞₂ d) = (a ⊞₂ c) ⊞₂ (b ⊞₂ d) := by
  have m := h.box
  refine h.ext (m _ (m _ ha _ hb) _ (m _ hc _ hd)) (m _ (m _ ha _ hc) _ (m _ hb _ hd))
    fun z hz => ?_
  rw [h.add _ (m _ ha _ hb) _ (m _ hc _ hd) z hz, h.add _ (m _ ha _ hc) _ (m _ hb _ hd) z hz,
    h.add _ ha _ hb z hz, h.add _ hc _ hd z hz, h.add _ ha _ hc z hz, h.add _ hb _ hd z hz]
  ring
theorem spanIdentity_6 [Fintype σ] [DecidableEq σ] {a b : σ} (hab : a ≠ b) (hu : ∀ i, u i ∈ 𝒦) :
    boxSum Finset.univ u = (u a ⊞₂ u b) ⊞₂ boxSum ((Finset.univ.erase a).erase b) u := by
  have hm : ∀ i ∈ (Finset.univ : Finset σ), u i ∈ 𝒦 := fun i _ => hu i
  have hr : ∀ i ∈ (Finset.univ.erase a).erase b, u i ∈ 𝒦 := fun i _ => hu i
  have hab' := h.box _ (hu a) _ (hu b)
  refine h.ext (h.spanMembership hm) (h.box _ hab' _ (h.spanMembership hr)) fun z hz => ?_
  rw [h.matrixBound_2 hz hm, h.add _ hab' _ (h.spanMembership hr) z hz, h.add _ (hu a) _ (hu b) z hz,
    h.matrixBound_2 hz hr, ← Finset.add_sum_erase _ _ (Finset.mem_univ a),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.2 ⟨hab.symm, Finset.mem_univ b⟩)]
  ring

end ArithmeticProofFramework.RadialMetricAction.SmulBoxMatrixInfixlData
