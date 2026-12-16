import P.CanonicalClassInequality.IntersectionPairing.LeadInter

noncomputable section

namespace Arithmetic.Parshin.Inter

open Module FunctionFieldCurves IntermediateField
open scoped NNReal Classical Matrix

set_option linter.unusedSectionVars false

variable {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω}

def InterCondition_2 (φ : FieldPointAbsoluteValueStrictData L t → ℝ) (r : ℝ) : Prop := SubmoduleColIdentityCondition φ ∧ eNNRealLeBall φ = r

namespace InterCondition_2

variable (h : BothOffVData L t) {φ ψ : FieldPointAbsoluteValueStrictData L t → ℝ} {r r' : ℝ}
include h

theorem aevalIff : InterCondition_2 (fun _ : FieldPointAbsoluteValueStrictData L t => 0) 0 := ⟨oneNeZeroMap, h.vInProof.aevalIff⟩

theorem add (a : InterCondition_2 φ r) (a' : InterCondition_2 ψ r') : InterCondition_2 (fun b => φ b + ψ b) (r + r') :=
  ⟨h.map₂ (· + ·) _ _ (by simp) a.1 a'.1, (h.vInProof.add _ _ a.1 a'.1).trans (by rw [a.2, a'.2])⟩

theorem algebraMapInProof_6 (c : ℝ) (a : InterCondition_2 φ r) : InterCondition_2 (fun b => c * φ b) (c * r) :=
  ⟨h.map₂ (fun x _ => c * x) _ _ (by simp) a.1 a.1, (h.vInProof.smul c _ a.1).trans (by rw [a.2])⟩

theorem mulGt_21 (c : ℝ) (a : InterCondition_2 φ r) : InterCondition_2 (fun b => φ b * c) (r * c) := by
  simpa only [mul_comm] using a.algebraMapInProof_6 h c

theorem existsCharZeroIsAlgClosed (a : InterCondition_2 φ r) : InterCondition_2 (fun b => -φ b) (-r) := by simpa using a.algebraMapInProof_6 h (-1)

theorem intermediateFieldGt (a : InterCondition_2 φ r) (a' : InterCondition_2 ψ r') : InterCondition_2 (fun b => φ b - ψ b) (r - r') := by
  simpa only [sub_eq_add_neg] using a.add h (a'.existsCharZeroIsAlgClosed h)

theorem mprInProof {J : Type} (s : Finset J) {φ : J → FieldPointAbsoluteValueStrictData L t → ℝ} {r : J → ℝ} (a : ∀ j ∈ s, InterCondition_2 (φ j) (r j)) :
    InterCondition_2 (fun b => ∑ j ∈ s, φ j b) (∑ j ∈ s, r j) := by
  induction s using Finset.induction_on with
  | empty => simpa using aevalIff h
  | insert j s hj ih =>
    simp only [Finset.sum_insert hj]
    exact (a j (Finset.mem_insert_self _ _)).add h (ih fun i hi => a i (Finset.mem_insert_of_mem hi))

theorem le (a : InterCondition_2 φ r) (a' : InterCondition_2 ψ r') (hle : ∀ b, φ b ≤ ψ b) : r ≤ r' :=
  a.2 ▸ a'.2 ▸ h.vInProof.mono h.both a.1 a'.1 hle

end InterCondition_2

variable {F ι : Type} [Field F] [Algebra Ω F] [IrreducibleSubmoduleCondition Ω F] [Fintype ι] {s : ι → F}

theorem detLogGt (hF : FamImpl) (ht : ElimInrCondition L t) (hs : s ≠ 0) (x : PlaceImpl Ω F) :
    InterCondition_2 (fun b : FieldPointAbsoluteValueStrictData L t => logLeNatAbs (detLog s x b.1)) (-affineHeightImpl L s t x) :=
  ⟨((hF L Ω F t ht ι s hs).1 x).2.2.2.2.1, by simp [affineHeightImpl]⟩

theorem spanRangeDegreeGt (k : SchemeBranchSmoothCurveIntegralData) (hN : NumberFieldAbelianVarietyCondition) (ht : ElimInrCondition L t) (hs : s ≠ 0) {σ : F} (h0 : σ ≠ 0)
    (hσ : σ ∈ pImpl Ω (aMemB Ω s)) :
    InterCondition_2 (fun b : FieldPointAbsoluteValueStrictData L t => logLeNatAbs (sInfValuationSubring s 1 b.1 σ)) (arithmeticInProof_9 (fun b : FieldPointAbsoluteValueStrictData L t => sInfValuationSubring s 1 b.1) σ) :=
  ⟨((k.spanRange_3.degree L Ω t ht F F F).line _ _ σ (hN L Ω F t ht ι s hs 1) (by simpa using hσ) h0).1, rfl⟩

end Arithmetic.Parshin.Inter
