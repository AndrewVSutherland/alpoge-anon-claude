module
public import P.GaloisReductionEstimates.UniformModularVariables.DistLeAdd
public import P.ResidueConePoints.PrimewiseSpans.SrcCompatAevalIffTgtData
public import P.ResidueConePoints.TransvectionCones.AppIncGt
public import P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.Matrix

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroFreeHalfPlane
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction

section Flat
variable {X : Type} [MetricSpace X] [RadialMetricAction X] [IsCompleteCAT0 X] {𝒦 : Set X}

theorem hunivEq (h : SmulBoxMatrixInfixlData 𝒦) {x y z : X} (hx : x ∈ 𝒦) (hy : y ∈ 𝒦) (hz : z ∈ 𝒦) :
    x ⊞₂ (y ⊞₂ z) = (x ⊞₂ y) ⊞₂ z := by
  have h1 := IndepIsDenseTheory.shiftElimEq h hy hz hx h.zero
  rw [boxEqTop, boxEqTop] at h1
  rw [boxMidIdentityEq x (y ⊞₂ z), h1, boxMidIdentityEq y x]

theorem spanMembership_8 (h : SmulBoxMatrixInfixlData 𝒦) {ι : Type} (s : Finset ι) {u : ι → X} (hu : ∀ i, u i ∈ 𝒦) :
    boxSum s u ∈ 𝒦 := by
  unfold boxSum
  induction s.toList with
  | nil => exact h.zero
  | cons b l ih => exact h.box _ (hu b) _ ih

theorem spanIdentity_118 (h : SmulBoxMatrixInfixlData 𝒦) {ι : Type} [DecidableEq ι] {s t : Finset ι} (hst : Disjoint s t)
    {u : ι → X} (hu : ∀ i, u i ∈ 𝒦) : boxSum (s ∪ t) u = boxSum s u ⊞₂ boxSum t u := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hat : a ∉ s ∪ t := by
      simp only [Finset.mem_union, not_or]
      exact ⟨ha, Finset.disjoint_left.1 hst (Finset.mem_insert_self a s)⟩
    rw [Finset.insert_union, spanIdentity_4 h hat (fun i _ => hu i), spanIdentity_4 h ha (fun i _ => hu i),
      ih (Finset.disjoint_of_subset_left (Finset.subset_insert a s) hst)]
    exact hunivEq h (hu a) (spanMembership_8 h s hu) (spanMembership_8 h t hu)

theorem spanIdentity_30 (h : SmulBoxMatrixInfixlData 𝒦) {σ τ : Type} [Fintype σ] [Fintype τ] [DecidableEq σ]
    [DecidableEq τ] {u : σ ⊕ τ → X} (hu : ∀ i, u i ∈ 𝒦) :
    boxSum Finset.univ u = boxSum Finset.univ (fun α => u (Sum.inl α)) ⊞₂ boxSum Finset.univ (fun β => u (Sum.inr β)) := by
  have huniv : (Finset.univ : Finset (σ ⊕ τ)) =
      Finset.univ.map Function.Embedding.inl ∪ Finset.univ.map Function.Embedding.inr := by
    ext x
    cases x <;> simp
  have hd : Disjoint (Finset.univ.map (Function.Embedding.inl : σ ↪ σ ⊕ τ))
      (Finset.univ.map (Function.Embedding.inr : τ ↪ σ ⊕ τ)) := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    simp only [Finset.mem_map, Finset.mem_univ, true_and] at hx hx'
    obtain ⟨a, rfl⟩ := hx
    obtain ⟨b, hb⟩ := hx'
    cases hb
  rw [huniv, spanIdentity_118 h hd hu, IndepIsDenseTheory.spanIdentity_7 h _ (fun i _ => hu _),
    IndepIsDenseTheory.spanIdentity_7 h _ (fun i _ => hu _)]
  rfl

end Flat

end ZeroFreeHalfPlane
