import P.CurvesOverFunctionFields.CurveUltraproducts.Frames

noncomputable section

namespace Arithmetic.Parshin.UnivFilterCondition

open FunctionFieldCurves IntermediateField Filter

namespace ImpliesTrueEventuallyNotTheory

variable {k K : Type} [Field k] [Field K] [Algebra k K]

def intermediateFieldInProof_25 (D : Derivation k K K) : IntermediateField k K where
  carrier := {a | D a = 0}
  mul_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq] at *
    rw [Derivation.leibniz, ha, hb, smul_zero, smul_zero, add_zero]
  add_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq] at *
    rw [map_add, ha, hb, add_zero]
  algebraMap_mem' c := D.map_algebraMap c
  inv_mem' a ha := by
    simp only [Set.mem_ofPred_eq] at *
    rw [Derivation.leibniz_inv, ha, smul_zero]

def frameInProof_43 (hL : CardInjectiveSupportMonomialPrimes) [IrreducibleSubmoduleCondition k K] (x : K) (hx : ∀ c : k, x ≠ algebraMap k K c) : Frame k K :=
  ⟨x, Classical.choose (hL.frameCondition k K x hx), Classical.choose_spec (hL.frameCondition k K x hx)⟩

theorem frameInProof_94 (hL : CardInjectiveSupportMonomialPrimes) [IrreducibleSubmoduleCondition k K] : Nonempty (Frame k K) := by
  obtain ⟨x, hx, -⟩ := (inferInstance : IrreducibleSubmoduleCondition k K).heightOneSpectrumEqAsIdeal
  refine ⟨frameInProof_43 hL x fun c hc => hx ?_⟩
  rw [hc]
  exact isAlgebraic_algebraMap c

end ImpliesTrueEventuallyNotTheory

open ImpliesTrueEventuallyNotTheory in
theorem logHcard : TowerConditionTowerCondition := by
  intro hL hD I U k₀ F₀ k F _ _ _ _ _ _ _ _ φ Φ subfieldInProof_129 X₀
  have hfr : ∀ i, Nonempty (Frame k (F i)) := fun i => frameInProof_94 hL
  have key : ∀ᶠ i in U, ∀ c : k, Φ i X₀.x ≠ algebraMap k (F i) c := by
    by_contra hNeInProof
    rw [← Ultrafilter.eventually_not] at hNeInProof
    let Y : ∀ i, Frame k (F i) := fun i => (hfr i).some
    obtain ⟨z, hz⟩ := subfieldInProof_129.gen
    have hallImpl : ∀ᶠ i in U, ∀ f ∈ z, (Y i).D (Φ i f) = Φ i (X₀.D f) * (Y i).D (Φ i X₀.x) :=
      (eventually_all_finset z).2 fun f _ => hD I U k₀ F₀ k F φ Φ subfieldInProof_129 X₀ (fun i => (Y i).D) f
    obtain ⟨i, hi1, hi2Impl, hDivXIdentity⟩ := (hNeInProof.and (hz.and hallImpl)).exists
    push Not at hi1
    obtain ⟨c, hc⟩ := hi1
    have hkerImpl : adjoin k (Φ i '' (z : Set F₀)) ≤ intermediateFieldInProof_25 (Y i).D := by
      rw [adjoin_le_iff]
      rintro _ ⟨f, hf, rfl⟩
      show (Y i).D (Φ i f) = 0
      rw [hDivXIdentity f hf, hc, Derivation.map_algebraMap, mul_zero]
    rw [hi2Impl] at hkerImpl
    have h0 : (Y i).D (Y i).x = 0 := hkerImpl (mem_top (x := (Y i).x))
    rw [(Y i).hD] at h0
    exact one_ne_zero h0
  classical
  refine ⟨fun i => if h : ∀ c : k, Φ i X₀.x ≠ algebraMap k (F i) c then frameInProof_43 hL (Φ i X₀.x) h
    else (hfr i).some, ?_⟩
  filter_upwards [key] with i hi
  simp only [hi, ne_eq, not_false_eq_true, implies_true, ↓reduceDIte, frameInProof_43]

end Arithmetic.Parshin.UnivFilterCondition
