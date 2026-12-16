import P.CurvesOverFunctionFields.AdelicNormedSpaces.CommonInterLevelVData
import P.CurvesOverFunctionFields.AdelicNormedSpaces.DropFinBasis

noncomputable section

namespace Arithmetic.FunctionFieldCurves

open Module
open scoped NNReal

namespace MapCoprodProdFstApplyTheory

variable {L Ω V : Type} [Field L] [Field Ω] [Algebra L Ω] [AddCommGroup V] [Module Ω V] {t : Ω}

theorem submoduleEqZero_2 (hI : SmulPlaceReadConditionSInfData (eNNRealLeBall (L := L) (t := t))) (ν : FieldPointAbsoluteValueStrictData L t → V → ℝ≥0) :
    integralIdentity_2 ν (⊥ : Submodule Ω V) = 0 := by
  have : IsEmpty (Fin (finrank Ω (⊥ : Submodule Ω V))) := by rw [finrank_bot]; infer_instance
  have hvImpl : ∀ b, integralIdentity Ω (ν b) (algebraMapIdentity (⊥ : Submodule Ω V)) = 1 := fun b => by
    simp only [integralIdentity, Finset.univ_eq_empty, Finset.prod_empty, ciInf_const]
  unfold integralIdentity_2
  simp only [hvImpl, valueEqZero_15]
  exact hI.aevalIff

theorem aevalIff_69 (hI : SmulPlaceReadConditionSInfData (eNNRealLeBall (L := L) (t := t))) :
    eNNRealLeBall (fun _ : FieldPointAbsoluteValueStrictData L t => logLeNatAbs 1) = 0 := by
  simp only [valueEqZero_15]
  exact hI.aevalIff

end MapCoprodProdFstApplyTheory

open MapCoprodProdFstApplyTheory in
theorem vLeSupLeft : ValuationConditionVSubmodule_3 := by
  intro _ hM hS _ hP _ hL L Ω _ _ _ t hb V V' V'' _ _ _ _ _ _ ν A B hAB
  have hI := (hM L Ω t hb).vInProof
  have hA : SubmoduleSpanCondition_2 ν A := hS L Ω t hb V V V ν (A ⊔ B) A hAB le_sup_left
  have hB : SubmoduleSpanCondition_2 ν B := hS L Ω t hb V V V ν (A ⊔ B) B hAB le_sup_right
  obtain ⟨hW, hNatDegreeIdentity⟩ := hP L Ω t hb V V V ν ν A B hA hB
  set μ : FieldPointAbsoluteValueStrictData L t → V × V → ℝ≥0 := fun b p => ν b p.1 ⊔ ν b p.2
  let f : V × V →ₗ[Ω] V := LinearMap.coprod LinearMap.id LinearMap.id
  have hf : ∀ p : V × V, f p = p.1 + p.2 := fun p => by simp [f]
  have hmapImpl : (A.prod B).map f = A ⊔ B := by
    rw [LinearMap.map_coprod_prod, Submodule.map_id, Submodule.map_id]
  have hAevalGtElim_2 : SubmoduleColIdentityCondition (fun _ : FieldPointAbsoluteValueStrictData L t => logLeNatAbs 1) := by simp only [valueEqZero_15]; exact oneNeZeroMap
  have hsum : ∀ b, ∀ v ∈ A.prod B, ν b (f v) ≤ 1 * μ b v := by
    rintro b ⟨x, y⟩ hvImpl
    obtain ⟨hx, hy⟩ := Submodule.mem_prod.mp hvImpl
    obtain ⟨r, e, hs, hon⟩ := hAB.1 b
    rw [one_mul, hf]
    exact hon.add_memInProof (hs ▸ Submodule.mem_sup_left hx) (hs ▸ Submodule.mem_sup_right hy)
  have h1 := hL L Ω t hb (V × V) V V'' μ ν f (A.prod B) (fun _ => 1) hW (hmapImpl ▸ hAB)
    (fun _ => one_pos) hAevalGtElim_2 hsum
  set K := A.prod B ⊓ LinearMap.ker f
  have hKW : SubmoduleSpanCondition_2 μ K := hS L Ω t hb (V × V) V V μ (A.prod B) K hW inf_le_left
  have hLinearMapIdentity_8 : K.map (LinearMap.fst Ω V V) = A ⊓ B := by
    ext x
    constructor
    · rintro ⟨⟨x', y⟩, hvImpl, rfl⟩
      obtain ⟨hvImpl, hk⟩ := Submodule.mem_inf.mp hvImpl
      obtain ⟨hx, hy⟩ := Submodule.mem_prod.mp hvImpl
      have hxy : x' = -y := eq_neg_of_add_eq_zero_left (by rw [LinearMap.mem_ker, hf] at hk; exact hk)
      refine Submodule.mem_inf.mpr ⟨hx, ?_⟩
      simp only [LinearMap.fst_apply]
      rw [hxy]
      exact B.neg_mem hy
    · intro hx
      obtain ⟨hxA, hxB⟩ := Submodule.mem_inf.mp hx
      refine ⟨(x, -x), Submodule.mem_inf.mpr ⟨Submodule.mem_prod.mpr ⟨hxA, B.neg_mem hxB⟩, ?_⟩, rfl⟩
      rw [LinearMap.mem_ker, hf, add_neg_cancel]
  have hLinearMapEqBot : K ⊓ LinearMap.ker (LinearMap.fst Ω V V) = ⊥ := by
    rw [eq_bot_iff]
    rintro ⟨x, y⟩ hvImpl
    obtain ⟨hvImpl, h0⟩ := Submodule.mem_inf.mp hvImpl
    have hk := (Submodule.mem_inf.mp hvImpl).2
    rw [LinearMap.mem_ker, hf] at hk
    rw [LinearMap.mem_ker, LinearMap.fst_apply] at h0
    simp only at hk h0
    subst h0
    rw [zero_add] at hk
    subst hk
    exact Submodule.zero_mem _
  have hfst : ∀ b, ∀ v ∈ K, ν b (LinearMap.fst Ω V V v) ≤ 1 * μ b v := fun b v _ => by
    rw [one_mul]
    exact le_sup_left
  have h2 := hL L Ω t hb (V × V) V V'' μ ν (LinearMap.fst Ω V V) K (fun _ => 1) hKW
    (hLinearMapIdentity_8 ▸ hS L Ω t hb V V V ν (A ⊔ B) (A ⊓ B) hAB inf_le_sup) (fun _ => one_pos) hAevalGtElim_2 hfst
  rw [hmapImpl, aevalIff_69 hI, mul_zero, add_zero] at h1
  rw [hLinearMapIdentity_8, hLinearMapEqBot, submoduleEqZero_2 hI, aevalIff_69 hI, mul_zero, add_zero, sub_zero] at h2
  linarith

end Arithmetic.FunctionFieldCurves
