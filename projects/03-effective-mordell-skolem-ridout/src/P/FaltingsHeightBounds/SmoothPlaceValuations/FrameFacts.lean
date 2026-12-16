module
public import P.FaltingsHeightBounds.SmoothPlaceValuations.HprodHT
public import P.FaltingsHeightBounds.SmoothPlaceValuations.HTLetI

@[expose] public section

noncomputable section
namespace Arithmetic.AbelianHeights.SmoothPlaces
open Dual IntermediateField KaehlerDifferential
open scoped NNReal

namespace FilterAppendCondition

variable {Ω : Type} [Field Ω] [Algebra AlgebraicClosureCarrier Ω] {n : ℕ} (w : Valuation Ω ℝ≥0) (U : Fin n → Ω)

def OfEquivEquivCondition (ω : Ω[Ω⁄AlgebraicClosureCarrier]) : Prop :=
  ∃ c : Fin n → Ω, (∀ i, w (c i) ≤ 1) ∧ ω = ∑ i, c i • D AlgebraicClosureCarrier Ω (U i)

variable {w U}

theorem wittVector_12 : OfEquivEquivCondition w U 0 := ⟨0, fun i => by simp, by simp⟩

theorem OfEquivEquivCondition.add {ω ω' : Ω[Ω⁄AlgebraicClosureCarrier]} (h : OfEquivEquivCondition w U ω) (h' : OfEquivEquivCondition w U ω') : OfEquivEquivCondition w U (ω + ω') := by
  obtain ⟨c, hc, rfl⟩ := h
  obtain ⟨c', hc', rfl⟩ := h'
  exact ⟨c + c', fun i => (w.map_add_le (hc i) (hc' i)), by simp [add_smul, Finset.sum_add_distrib]⟩

theorem OfEquivEquivCondition.smul {ω : Ω[Ω⁄AlgebraicClosureCarrier]} (h : OfEquivEquivCondition w U ω) {c : Ω} (hc : w c ≤ 1) : OfEquivEquivCondition w U (c • ω) := by
  obtain ⟨c', hc', rfl⟩ := h
  refine ⟨fun i => c * c' i, fun i => ?_, ?_⟩
  · rw [map_mul]
    exact mul_le_one' hc (hc' i)
  · simp [Finset.smul_sum, smul_smul]

theorem OfEquivEquivCondition.existsCharZeroIsAlgClosed {ω : Ω[Ω⁄AlgebraicClosureCarrier]} (h : OfEquivEquivCondition w U ω) : OfEquivEquivCondition w U (-ω) := by
  obtain ⟨c, hc, rfl⟩ := h
  exact ⟨-c, fun i => by simpa using hc i, by simp [neg_smul, Finset.sum_neg_distrib]⟩

theorem sumMembership_4 {ι : Type} (s : Finset ι) {ω : ι → Ω[Ω⁄AlgebraicClosureCarrier]} (h : ∀ i ∈ s, OfEquivEquivCondition w U (ω i)) :
    OfEquivEquivCondition w U (∑ i ∈ s, ω i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using wittVector_12
  | insert j s hj ih =>
    rw [Finset.sum_insert hj]
    exact (h j (Finset.mem_insert_self j s)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem singleSingleApply_5 (i : Fin n) : OfEquivEquivCondition w U (D AlgebraicClosureCarrier Ω (U i)) := by
  refine ⟨Pi.single i 1, fun j => ?_, ?_⟩
  · by_cases hj : j = i
    · subst hj
      simp
    · simp [Pi.single_apply, hj]
  · simp [Pi.single_apply]

variable (w U) in
def subringInProof_178 : Subring Ω where
  carrier := {f | w f ≤ 1 ∧ OfEquivEquivCondition w U (D AlgebraicClosureCarrier Ω f)}
  zero_mem' := ⟨by simp, by simpa using wittVector_12⟩
  one_mem' := ⟨by simp, by simpa using wittVector_12⟩
  add_mem' := fun ha hb => ⟨w.map_add_le ha.1 hb.1, by rw [map_add]; exact ha.2.add hb.2⟩
  mul_mem' := fun ha hb => ⟨by rw [map_mul]; exact mul_le_one' ha.1 hb.1, by
    rw [Derivation.leibniz]; exact (hb.2.smul ha.1).add (ha.2.smul hb.1)⟩
  neg_mem' := fun ha => ⟨by rw [Valuation.map_neg]; exact ha.1, by rw [map_neg]; exact ha.2.existsCharZeroIsAlgClosed⟩

theorem fMemSubring {f b : Ω} (hf : w f ≤ 1) (hb : b ∈ subringInProof_178 w U) (hb1 : w b = 1)
    (hfb : f * b ∈ subringInProof_178 w U) : f ∈ subringInProof_178 w U := by
  refine ⟨hf, ?_⟩
  have hb0Impl : b ≠ 0 := by
    rintro rfl
    simp at hb1
  have hD : D AlgebraicClosureCarrier Ω f = b⁻¹ • (D AlgebraicClosureCarrier Ω (f * b) - f • D AlgebraicClosureCarrier Ω b) := by
    rw [Derivation.leibniz, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hb0Impl, one_smul]
  rw [hD, sub_eq_add_neg]
  exact (hfb.2.add (hb.2.smul hf).existsCharZeroIsAlgClosed).smul (by rw [map_inv₀, hb1, inv_one])

theorem tensorProductMemAdjoin {F : Type} [Field F] [Algebra AlgebraicClosureCarrier F] {g : ℕ} (a : F →ₐ[AlgebraicClosureCarrier] Ω) {T : Fin g → F}
    (hT : OrthonormalCondition (filterInProof_3 w a) T) (e : Fin g → Fin n) (he : ∀ i, U (e i) = a (T i)) {x : F}
    (hx : w (a x) ≤ 1) : a x ∈ subringInProof_178 w U := by
  refine ⟨hx, ?_⟩
  obtain ⟨c, hc, hD⟩ := hT.span x hx
  letI : Algebra F Ω := (a : F →+* Ω).toAlgebra
  haveI : IsScalarTower AlgebraicClosureCarrier F Ω := IsScalarTower.of_algebraMap_eq fun r => (a.commutes r).symm
  have hmapImpl := congrArg (KaehlerDifferential.map AlgebraicClosureCarrier AlgebraicClosureCarrier F Ω) hD
  rw [KaehlerDifferential.map_D, map_sum] at hmapImpl
  have hx' : algebraMap F Ω x = a x := rfl
  rw [hx'] at hmapImpl
  rw [hmapImpl]
  refine sumMembership_4 _ fun i _ => ?_
  rw [LinearMap.map_smul, KaehlerDifferential.map_D, ← algebraMap_smul Ω (c i)]
  have hTi : algebraMap F Ω (T i) = U (e i) := (he i).symm
  rw [hTi]
  exact (singleSingleApply_5 (e i)).smul (hc i)

theorem factsHprod (hA : AppendCondition_2) (hB : FilterAppendCondition_2) : FilterConditionFreeRingCondition_10 := by
  intro facts _ kInProof_3 _ secondInProof
  intro F E Ω _ _ _ _ _ _ a b s w hw g g' T T' hprodImpl hOverBound hT hT'
  constructor
  · intro transcendentalAlgebraMap_9
    have hValuationIdentity := (secondInProof F E Ω a b s w hw g hprodImpl ⟨T, hT⟩ transcendentalAlgebraMap_9).1
    set U := Fin.append (a ∘ T) (b ∘ T')
    have hsub : Subring.closure (a '' {x | w (a x) ≤ 1} ∪ b '' {x | w (b x) ≤ 1}) ≤ subringInProof_178 w U := by
      rw [Subring.closure_le]
      rintro _ (⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩)
      · exact tensorProductMemAdjoin a hT.frame (Fin.castAdd g') (fun i => by simp [U, Fin.append_left]) hx
      · exact tensorProductMemAdjoin b hT'.frame (Fin.natAdd g) (fun i => by simp [U, Fin.append_right]) hy
    refine ⟨hA F E Ω a b g g' T T' hprodImpl hT.frame.basis hT'.frame.basis, fun i => ?_, fun f hf => ?_⟩
    · refine Fin.addCases (fun i => ?_) (fun i => ?_) i
      · simpa [U, Fin.append_left] using hT.frame.mem i
      · simpa [U, Fin.append_right] using hT'.frame.mem i
    · obtain ⟨α, hα, β, hβ, hAddBound_15, hfb⟩ := hValuationIdentity f (Set.mem_univ f) hf
      exact (fMemSubring hf (hsub hβ) hAddBound_15 (hfb ▸ hsub hα)).2
  · intro hframe
    have hG := facts.dualInProof_23 Ω s w (g + g') _ hOverBound hframe
    exact kInProof_3 F E Ω a b s w hw g T ⟨T, hT⟩ (hB F E Ω a b s w hw g g' T T' hT' hG)

end FilterAppendCondition

public theorem factsHprod_2 : FilterConditionFreeRingCondition_10 := FilterAppendCondition.factsHprod FilterAppendCondition.hprodHT hTLetI

end Arithmetic.AbelianHeights.SmoothPlaces
