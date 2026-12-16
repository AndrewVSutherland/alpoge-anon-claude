module

public import P.Framework.PointHyperplaneModels.SpectralRepresentations.MeasureSubgroupEquivCondition

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry.CompatPerfectRingTheory
open RadialMetricAction IsCompleteCAT0 PointHyperplaneModel
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {M : FiniteMassSubmoduleSystem.{0} K} {a : Action (eventuallyFixingGL p) M}

theorem eqvInProof_32 {X Y Y' Z : PointHyperplaneModel a} (h : IsBoxSum X Y Z) (h' : IsBoxSum X Y' Z) : Eqv Y Y' :=
  ⟨h.differentiableGtEval.1.trans h'.differentiableGtEval.1.symm, h.differentiableGtEval.2.trans h'.differentiableGtEval.2.symm⟩

variable [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] [IsAlgClosed K]
  (hM : M.mass = 1)
include hM
theorem boxConditionHVEq {P R R' V V' : PointHyperplaneModel a} (hP : P.IsStarExtremal) (hR : R.IsStarExtremal) (hV : IsBoxSum P V R)
    (hV' : IsBoxSum P V' R') (h : Le R R') (h' : Le R' ((p : ℝ≥0) • P)) : pairing V V' = pairing V V := by
  obtain ⟨⟨W, hW⟩, ⟨U, hU⟩⟩ := And.intro h h'
  have hVW := boxCondition_7 hV hV' hW
  have commuteMatrix := (boxCondition_8 hV).symm
  have hCompat_2 := hVW.1.symm
  have hBoxConditionIdentity := hW.topBoxCondition (eqvInProof_22 hV) hCompat_2
  have hCompat_4 := hU.topBoxCondition_2 hBoxConditionIdentity (xIdentitySmul hV.1 _)
  have e := mulIdentity_49 (p : ℝ≥0) P V
  have r := addBound_180 hM hP hR commuteMatrix
  rw [matrixIdentityEq_4 P R, hV.tendstoGtAtTop_4 (topConstSmul P) hV.1.symm, matrixIdentityEq_4 V P] at r
  push_cast at e
  linarith [hW.tendstoGtAtTop_4 (eqvInProof_22 hV) hCompat_2, hU.tendstoGtAtTop_4 hBoxConditionIdentity hCompat_4, hV.tendstoGtAtTop_4 hV.1 (topConstSmul V),
    hV.tendstoGtAtTop_4 commuteMatrix (eqvInProof_22 hV).symm, hV.tendstoGtAtTop_4 (topConstSmul P) hV.1.symm,
    hVW.tendstoGtAtTop_4 (topConstSmul V) hCompat_2, hCompat_2.valueNonneg_57, hCompat_4.valueNonneg_57,
    matrixIdentityEq_4 P R, matrixIdentityEq_4 V P, matrixIdentityEq_4 V R, matrixIdentityEq_4 V V']

theorem subgroupEquivEqApp {X P₀ : PointHyperplaneModel a} {lo : ℝ} {D : Set ℝ} (Q : ℝ → PointHyperplaneModel a) (hP : P₀.IsStarExtremal)
    (compatInProof : Compatible P₀ X) (base : ∀ t ∈ D, Compatible (Q t) X)
    (compat : ∀ s ∈ D, ∀ t ∈ D, Compatible (Q s) (Q t)) (placeInProof : ∀ t ∈ D, (Q t).IsStarExtremal)
    (ge : ∀ t ∈ D, Le P₀ (Q t)) (le : ∀ t ∈ D, Le (Q t) ((p : ℝ≥0) • P₀))
    (mono : ∀ s ∈ D, ∀ t ∈ D, s ≤ t → Le (Q s) (Q t)) (bot : ∀ t ∈ D, t < lo → Q t = P₀)
    (top : ∀ t ∈ D, p * lo ≤ t → Q t = (p : ℝ≥0) • P₀)
    (lower : ∀ t ∈ D, Le ((min t (p * lo)).toNNReal • X) (Q t))
    (upper : ∀ t ∈ D, lo ≤ t → Le (Q t) ((p * t).toNNReal • X)) : Nonempty (MeasureSubgroupEquivCondition X P₀ lo D) := by
  have hp : (1 : ℝ≥0) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  set c : ℝ≥0 := (p : ℝ≥0) - 1 with hc
  have hc₀ : c ≠ 0 := (tsub_pos_of_lt hp).ne'
  have cc : ∀ Y : PointHyperplaneModel a, c • c⁻¹ • Y = Y := fun Y => by
    rw [PointHyperplaneModel.mulIdentity_29, mul_inv_cancel₀ hc₀, PointHyperplaneModel.xIdentity_5]
  have hex : ∀ t, ∃ Y, t ∈ D → IsBoxSum P₀ Y (Q t) := fun t => by
    by_cases ht : t ∈ D
    · exact (ge t ht).imp fun _ h _ => h
    · exact ⟨P₀, fun h => (ht h).elim⟩
  choose Y hY using hex
  have ratFunc_6 : ∀ t ∈ D, ∀ W, Compatible P₀ W → Compatible (Q t) W → Compatible (Y t) W :=
    fun t ht _ h₀ h => (hY t ht).topBoxCondition_2 h₀ h
  refine ⟨⟨fun t => c⁻¹ • Y t, Q, compatInProof,
    fun t ht => xIdentitySmul (ratFunc_6 t ht X compatInProof (base t ht)) _,
    fun t ht => xIdentitySmul (ratFunc_6 t ht P₀ (topConstSmul P₀) (ge t ht).topBoxCondition.symm) _,
    fun s hs t ht =>
      (ratFunc_6 s hs _ (hY t ht).1 (ratFunc_6 t ht _ (ge s hs).topBoxCondition (compat t ht s hs)).symm).smul _ _,
    fun s hs t ht hst => ?_, fun s hs t ht hst => ?_, fun t ht hlt => ?_, fun t ht hle => ?_,
    fun t ht => (cc (Y t)).symm ▸ hY t ht, lower, upper⟩⟩
  · obtain ⟨W, hW⟩ := mono s hs t ht hst
    exact Le.smul ⟨W, boxCondition_7 (hY s hs) (hY t ht) hW⟩ _
  · simp only [mulIdentity_49, mulIdentity_86,
      boxConditionHVEq hM hP (placeInProof s hs) (hY s hs) (hY t ht) (mono s hs t ht hst) (le t ht)]
  · have e := eqvInProof_32 (bot t ht hlt ▸ hY t ht) (boxConditionGe (topConstSmul P₀))
    simp [mulIdentity_49, mulIdentity_86, eqvEqvEq e e]
  · have h₂ : IsBoxSum P₀ (c • P₀) ((p : ℝ≥0) • P₀) := by
      simpa only [PointHyperplaneModel.xIdentity_5, hc, add_tsub_cancel_of_le hp.le] using boxCondition_3 P₀ 1 c
    have e := eqvSmul (eqvInProof_32 (top t ht hle ▸ hY t ht) h₂) c⁻¹
    rwa [PointHyperplaneModel.mulIdentity_29, inv_mul_cancel₀ hc₀, PointHyperplaneModel.xIdentity_5] at e

end ArithmeticProofFramework.ResidueGeometry.CompatPerfectRingTheory
