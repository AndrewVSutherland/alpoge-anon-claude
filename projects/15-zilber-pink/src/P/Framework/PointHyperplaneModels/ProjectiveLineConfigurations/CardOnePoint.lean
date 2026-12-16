module
public import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.Term

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry.PerfectRingInfiniteTheory_2
open RadialMetricAction IsCompleteCAT0 BinaryForms
variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K} {k : ℕ}

def RangeCondition_3 (nd : Fin k ↪ OnePoint K) (N : Finset (OnePoint K)) : Prop := ∀ v, v ∈ N ↔ v ∈ Set.range nd

def cardOnePoint_2 (N : Finset (OnePoint K)) : Fin N.card ↪ OnePoint K := N.equivFin.symm.toEmbedding.trans (.subtype _)

omit [Field K] in
theorem rangeCondition (N : Finset (OnePoint K)) : RangeCondition_3 (cardOnePoint_2 N) N := fun v =>
  ⟨fun hvImpl => ⟨N.equivFin ⟨v, hvImpl⟩, by simp [cardOnePoint_2]⟩, fun ⟨i, hi⟩ => hi ▸ (N.equivFin.symm i).2⟩

variable {nd : Fin k ↪ OnePoint K} {N : Finset (OnePoint K)}

section Sets
omit [Field K]
theorem RangeCondition_3.zModIff (h : RangeCondition_3 nd N) (i : Fin k) : nd i ∈ N := (h _).2 ⟨i, rfl⟩

theorem RangeCondition_3.supportEqHeight (h : RangeCondition_3 nd N) (F : OnePoint K → ℝ) : ∑ v ∈ N, F v = ∑ i, F (nd i) := by
  rw [show N = Finset.univ.map nd from Finset.ext fun v => by simp [h v], Finset.sum_map]

theorem RangeCondition_3.rangeConditionImage [DecidableEq (OnePoint K)] (h : RangeCondition_3 nd N) (r : OnePoint K ↪ OnePoint K) :
    RangeCondition_3 (nd.trans r) (N.image r) := by
  intro v
  simp [h _]

theorem RangeCondition_3.strictMonoEqValuation {k' : ℕ} {aEqZero_2 : Fin k' ↪ OnePoint K} {N' : Finset (OnePoint K)} (h : RangeCondition_3 nd N)
    (h' : RangeCondition_3 aEqZero_2 N') (sub : N ⊆ N') : ∃ e : Fin k ↪ Fin k', (∀ v, aEqZero_2 (e v) = nd v) ∧
      ∀ w ∉ Set.range e, aEqZero_2 w ∉ N := by
  have hx : ∀ v, ∃ w, aEqZero_2 w = nd v := fun v => (h' (nd v)).1 (sub (h.zModIff v))
  choose f hf using hx
  refine ⟨⟨f, fun a b hab => nd.injective (by rw [← hf a, ← hf b, hab])⟩, hf, ?_⟩
  intro w hw hN
  obtain ⟨i, hi⟩ := (h _).1 hN
  exact hw ⟨i, aEqZero_2.injective ((hf i).trans hi)⟩
end Sets

variable [Infinite K] (h : RangeCondition_3 nd N) (z : OnePoint K → OneCoordFiltration M) (s : OnePoint K)
include h

theorem RangeCondition_3.rangeConditionSubsetRflGt (R : ℕ) : onePointData N z R s = dualNumber_5 nd (fun v => z (nd v)) R s := by
  obtain ⟨e, he, hout⟩ := h.strictMonoEqValuation (rangeCondition N) subset_rfl
  refine (reflElimEq (cardOnePoint_2 N) (fun v => z (cardOnePoint_2 N v)) R s (dataOfPoints N z R)
    (fun v => valueEqZero_181 (cardOnePoint_2 N) (fun v => z (cardOnePoint_2 N v)) R v) fun _ => rfl).trans ?_
  refine zIdentityOneNeZeroEq nd _ R s e he (fun v => by simp only [he]) fun w hw => ?_
  exact absurd ((rangeCondition N).zModIff w) (hout w hw)

theorem RangeCondition_3.onePointEmbeddingGt (Λ : Frobenius K) : frobeniusFiber Λ N z s = tendstoFinsetSum Λ nd (fun v => z (nd v)) s := by
  classical
  funext f
  have key := (h.rangeConditionImage (onePoint_14 Λ f)).rangeConditionSubsetRflGt (fun v => Λ.Q f • z (Λ.up f v)) (Λ.down f s) (f * Λ.q ^ f)
  refine congrArg (fun x => (Λ.Q f)⁻¹ • x) (key.trans (congrArg
    (fun y => dualNumber_5 (nd.trans (onePoint_14 Λ f)) y (f * Λ.q ^ f) (Λ.down f s)) (funext fun v => ?_)))
  show Λ.Q f • z (Λ.up f (Λ.down f (nd v))) = Λ.Q f • z (nd v)
  rw [Λ.sIdentity_5]

theorem RangeCondition_3.rangeConditionGt (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p] :
    frobeniusLimit p N z s = haveILimUnder_2 p nd (fun v => z (nd v)) s := by
  unfold frobeniusLimit haveILimUnder_2
  rw [h.onePointEmbeddingGt z s]

end ArithmeticProofFramework.ResidueGeometry.PerfectRingInfiniteTheory_2
