module

public import P.Framework.PointHyperplaneModels.SpectralRepresentations.OnePointInfty

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry.CosSinDistCondition
open RadialMetricAction IsCompleteCAT0 BinaryForms PointHyperplaneModel
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime]
variable {M : FiniteMassSubmoduleSystem.{0} K} {a : Action (eventuallyFixingGL p) M} {A B C A' B' G L Y : PointHyperplaneModel a}

theorem xIdentitySmul (h : Compatible A B) (s : ℝ≥0) : Compatible (s • A) B := by
  simpa only [PointHyperplaneModel.xIdentity_5] using h.smul s 1

theorem boxCondition (h : Compatible A B) (s : ℝ≥0) : Compatible A (s • B) := by
  simpa only [PointHyperplaneModel.xIdentity_5] using h.smul 1 s

theorem aIdentity_27 {s : ℝ≥0} (hs : s ≠ 0) (A : PointHyperplaneModel a) : s⁻¹ • s • A = A := by
  rw [PointHyperplaneModel.mulIdentity_29, inv_mul_cancel₀ hs, PointHyperplaneModel.xIdentity_5]

theorem aIdentity_36 {s : ℝ≥0} (hs : s ≠ 0) (A : PointHyperplaneModel a) : s • s⁻¹ • A = A := by
  rw [PointHyperplaneModel.mulIdentity_29, mul_inv_cancel₀ hs, PointHyperplaneModel.xIdentity_5]

theorem aIdentity_41 {s : ℝ≥0} (hs : s ≠ 0) (h : Compatible (s • A) B) : Compatible A B := by
  simpa only [CosSinDistCondition.aIdentity_27 hs] using xIdentitySmul h s⁻¹

theorem hCInProof_4 (h : IsBoxSum A B C) : Compatible C A := (Le.topBoxCondition ⟨B, h⟩).symm

theorem hCInProof (h : IsBoxSum A B C) : Compatible C B := (Le.topBoxCondition ⟨A, h.symm⟩).symm

theorem hCInProof_2 (h : IsBoxSum A B C) : Le A C := ⟨B, h⟩

variable [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]

theorem mulIdentityPowEqZeroIff {c : ℝ≥0} (h : Le G (c • L)) : Compatible G L := by
  rcases eq_or_ne c 0 with rfl | hc
  · obtain ⟨D, hD⟩ := h
    have hcompG : Compatible D G := hD.1.symm
    have hsum := hD.tendstoGtAtTop_4 G.topConstSmul hcompG
    rw [mulIdentity_49, NNReal.coe_zero, zero_mul, tendstoGtAtTop_9] at hsum
    have hf : radius (G.f 0) = 0 := (pow_eq_zero_iff two_ne_zero).1
      (by linarith [sq_nonneg (radius (G.f 0)), hcompG.valueNonneg_57])
    have hh : radius (G.h 0) = 0 := (G.matrixEqMatrixEq (eventuallyGtAtTopMono 0)).trans hf
    exact (xIdentitySmul L.topConstSmul 0).congr
      ⟨by simp [RadialMetricAction.iffDistEqZeroDistIdentity.1 hf], by simp [RadialMetricAction.iffDistEqZeroDistIdentity.1 hh]⟩ ⟨rfl, rfl⟩
  · simpa only [CosSinDistCondition.aIdentity_27 hc] using boxCondition h.topBoxCondition c⁻¹

theorem submonoidEqSub (h : Le A B) (hA : Compatible A Y) (hB : Compatible B Y) :
    submonoidInProof_7 B A Y = (pairing B Y - pairing A Y) / 2 := by
  obtain ⟨D, hD⟩ := h
  have hPowEqLtTwoPowSelf_2 := hD.topBoxCondition_2 hA hB
  rw [submonoidIdentity_2 hD hPowEqLtTwoPowSelf_2, hD.tendstoGtAtTop_4 hA hPowEqLtTwoPowSelf_2]
  ring

theorem submonoidEqMul_2 (h : Compatible L Y) (s t : ℝ≥0) :
    submonoidInProof_7 (s • L) (t • L) Y = |(s : ℝ) - t| * pairing L Y / 2 := by
  wlog htsImpl : t ≤ s generalizing s t
  · rw [submonoidIdentity, this t s (le_of_not_ge htsImpl), abs_sub_comm]
  have hsum := boxCondition_3 L t (s - t)
  rw [add_tsub_cancel_of_le htsImpl] at hsum
  rw [submonoidIdentity_2 hsum (xIdentitySmul h _), mulIdentity_49, NNReal.coe_sub htsImpl,
    abs_of_nonneg (sub_nonneg.2 (NNReal.coe_le_coe.2 htsImpl))]

theorem submonoidIdentity_4 (s : ℝ≥0) (A B Y : PointHyperplaneModel a) : submonoidInProof_7 (s • A) (s • B) Y = s * submonoidInProof_7 A B Y := by
  simpa [PointHyperplaneModel.xIdentity_5] using submonoidIdentity_6 s 1 A B Y

theorem submonoidIdentity_5 (t : ℝ≥0) (A B Y : PointHyperplaneModel a) : submonoidInProof_7 A B (t • Y) = t * submonoidInProof_7 A B Y := by
  simpa [PointHyperplaneModel.xIdentity_5] using submonoidIdentity_6 1 t A B Y

theorem submonoidBound_2 (hAB : Compatible A B) (hBC : Compatible B C) (hAC : Compatible A C) (Y : PointHyperplaneModel a) :
    submonoidInProof_7 A C Y ≤ submonoidInProof_7 A B Y + submonoidInProof_7 B C Y :=
  (submonoidIdentity_3 (boxConditionBox hAB) (boxConditionBox hBC).symm hAC Y).symm.trans_le
    (submonoidBound (boxConditionBox hAB) (boxConditionBox hBC) hAB hAC B.topConstSmul hBC Y)

theorem eNNRealBound (hA : IsBoxSum A C A') (hB : IsBoxSum B C B') (h : Le A B) : Le A' B' := by
  have hABound_3 : Compatible A A' := (hCInProof_4 hA).symm; have hLtOfMulLtMulLeftIdentity_2 := (hCInProof hA).symm
  have hMatrixBound_13 : Compatible B A' := (hA.topBoxCondition h.topBoxCondition hB.1.symm).symm
  refine setoidConditionEqOrNe (hB.topBoxCondition hMatrixBound_13 hLtOfMulLtMulLeftIdentity_2).symm ?_
  rw [submonoidIdentity_3 hB hA h.topBoxCondition.symm, submonoidEqSub h hABound_3 hMatrixBound_13, hB.tendstoGtAtTop_4 hMatrixBound_13 hLtOfMulLtMulLeftIdentity_2, hA.tendstoGtAtTop_4 hABound_3 hLtOfMulLtMulLeftIdentity_2]
  linarith

theorem hcAlgebraMapLe (hA : IsBoxSum A C A') (hB : IsBoxSum B C B') (hAB : Compatible A B) (h : Le A' B') :
    Le A B := by
  have hCA : Compatible C A := hA.1.symm
  refine setoidConditionEqOrNe hAB ?_
  rw [← submonoidIdentity_3 hB hA hAB.symm, submonoidEqSub h (hCInProof_4 hA) (hB.topBoxCondition hAB.symm hCA),
    hB.tendstoGtAtTop_4 hAB.symm hCA, hA.tendstoGtAtTop_4 A.topConstSmul hCA]
  linarith

theorem linar (hCoeffMemL : Le A L) (hAB : Compatible A B) (hB : Compatible B L)
    (h : submonoidInProof_7 B A L ≤ (pairing B L - pairing A L) / 2) : Le A B := by
  obtain ⟨D, hD⟩ := hCoeffMemL
  have hDL : Compatible D L := (hCInProof hD).symm
  have hB' := boxConditionBox (hD.topBoxCondition_2 hAB hB.symm).symm
  refine hcAlgebraMapLe hD hB' hAB (setoidConditionEqOrNe (hB'.topBoxCondition hB hDL).symm ?_)
  rw [submonoidIdentity_3 hB' hD hAB.symm, hB'.tendstoGtAtTop_4 hB hDL, hD.tendstoGtAtTop_4 (hCInProof_4 hD).symm hDL]
  linarith

end ArithmeticProofFramework.ResidueGeometry.CosSinDistCondition
