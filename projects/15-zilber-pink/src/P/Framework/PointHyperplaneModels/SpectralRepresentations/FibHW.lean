module

public import P.Framework.PointHyperplaneModels.SpectralRepresentations.ArithmeticAllDegreesFormCondition
public import P.Framework.PointHyperplaneModels.SpectralRepresentations.Linar

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry.CosSinDistCondition
open RadialMetricAction IsCompleteCAT0 BinaryForms PointHyperplaneModel
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p]
  [Algebra (ZMod p) K]
variable {M : FiniteMassSubmoduleSystem.{0} K} {a : Action (eventuallyFixingGL p) M} {X G L P R T T' W : PointHyperplaneModel a} {η : MonotoneCharZeroCondition p M}

structure submoduleInProof_80 (L G : PointHyperplaneModel a) (η : MonotoneCharZeroCondition p M) : Prop where
  fin : η.MatrixSubmonoidEndCondition
  powEqFinrank : radius η ^ 2 = pairing G G / 2
  fib : ∀ s, η.ringHomBound (onePointEmbedding p s) = G.pointFiltration s
  deg : ∀ Z, Compatible Z L → asIdealEqP Z η = (p - 1) * pairing L G / 2 - (p + 1) * submonoidInProof_7 Z L G

theorem ArithmeticAllDegreesFormCondition_28.submoduleInProof_307 (h : ArithmeticAllDegreesFormCondition_28 L G η) : submoduleInProof_80 L G η :=
  ⟨h.fin, h.powEqFinrank, h.ringHomBound, fun _ hZImpl => h.finsuppIdentity_4 hZImpl⟩

theorem submoduleInProof_80.smul (h : submoduleInProof_80 L G η) (t : ℝ≥0) : submoduleInProof_80 L (t • G) (t • η) where
  fin := h.fin.smul t
  powEqFinrank := by rw [valuationIdentity_3, mulIdentity_323, mul_pow, h.powEqFinrank]; ring
  fib s := by rw [submonoidEnd.matrixMatrixIdentityEq, h.fib, smulEqSetoid]
  deg Z hZImpl := by
    rw [show CosSinDistCondition.asIdealEqP Z (t • η) = t * CosSinDistCondition.asIdealEqP Z η from submonoidEnd.mulIdentity_38 _ _ _ _, h.deg Z hZImpl,
      mulIdentity_86, submonoidIdentity_5]
    ring

theorem submoduleGtSetoid (hL : L.IsStarExtremal) {c : ℝ≥0} (hG : Le G (c • L)) :
    ∃ η : MonotoneCharZeroCondition p M, submoduleInProof_80 L G η := by
  obtain ⟨w, hw, -⟩ := polynomialEqZero_2 hL
  have hc : c + 1 ≠ 0 := by positivity
  obtain ⟨B, hB⟩ : Le ((c + 1)⁻¹ • G) L := by
    have := boxCondition (mulIdentityPowEqZeroIff hG) (c + 1)
    simpa only [PointHyperplaneModel.mulIdentity_29, inv_mul_cancel₀ hc, PointHyperplaneModel.xIdentity_5] using
      (hG.trans (actSmul L (by simp : c ≤ c + 1)) this).smul (c + 1)⁻¹
  have := ((finBox hw hB OnePoint.infty).submoduleInProof_307).smul (c + 1)
  exact ⟨_, by rwa [aIdentity_36 hc] at this⟩

variable [IsAlgClosed K] (hM : M.mass = 1)
include hM

theorem mulLeSubmonoid (hR : R.IsStarExtremal) (hP : P.IsStarExtremal) (hPR : Compatible P R) {c : ℝ≥0}
    (hG : Le G (c • R)) :
    (p - 1) * pairing R G / 2 ≤ submonoidInProof_7 ((2 : ℝ≥0) • P) (((p : ℝ≥0) + 1) • R) G := by
  obtain ⟨η, hη⟩ := submoduleGtSetoid hR hG
  set Q := (2 / ((p : ℝ≥0) + 1)) • P
  have hip := (abs_le.mp (matrixLeMul η (aevalEqAlgebraMap Q))).2
  rw [powEqCard, hP.addEqZero_2 hM, mul_zero] at hip
  have hQ : (2 : ℝ≥0) • P = ((p : ℝ≥0) + 1) • Q := by
    rw [PointHyperplaneModel.mulIdentity_29, mul_div_cancel₀ _ (by positivity)]
  rw [hQ, submonoidIdentity_4]
  push_cast
  linarith [hη.deg Q (xIdentitySmul hPR _), finrankPos Q hη.fin]

omit [IsAlgClosed K] hM in
theorem powLeSubmonoid (hR : R.IsStarExtremal) (h : Compatible X R) :
    X.S ^ 2 ≤ R.S ^ 2 - 2 * (p + 1) * (p - 1) * submonoidInProof_7 X R R +
      2 * ((p + 1) * dist (X.pointFiltration OnePoint.infty) (R.pointFiltration OnePoint.infty)) ^ 2 := by
  obtain ⟨w, hw, hPolynomialMembership⟩ := polynomialEqZero_2 hR
  have hd : ∀ Z : PointHyperplaneModel a, CosSinDistCondition.asIdealEqP Z (aevalEqAlgebraMap R) = ((p : ℝ) - 1) * CosSinDistCondition.asIdealEqP Z w := fun Z => by
    rw [← hPolynomialMembership, show CosSinDistCondition.asIdealEqP Z (((p : ℝ≥0) - 1) • w) = _ from submonoidEnd.mulIdentity_38 _ _ _ _]
    simp [NNReal.coe_sub (Nat.one_le_cast.2 (Fact.out : p.Prime).pos), CosSinDistCondition.asIdealEqP]
  have h0 : submonoidInProof_7 R R R = 0 := by simpa [PointHyperplaneModel.xIdentity_5] using submonoidEqMul_2 R.topConstSmul 1 1
  have he := powLeDist_2 h
  rw [hd, hd, hw.finsuppIdentity_4 h, hw.finsuppIdentity_4 R.topConstSmul, h0] at he
  linear_combination he

section ClsPrimesCondition
variable (hc : Compatible T T') (hW : IsBoxSum (((p : ℝ≥0) + 1) • G) T' W)
  (hW' : IsBoxSum ((2 : ℝ≥0) • L) T W)
include hc hW hW'
omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] [IsAlgClosed K] hM

theorem hWInProof_3 : Compatible G T ∧ Compatible G T' := by
  have hp : ((p : ℝ≥0) + 1) ≠ 0 := by positivity
  exact ⟨aIdentity_41 hp (hW.symm.topBoxCondition_2 hc.symm (hCInProof hW')),
    aIdentity_41 hp hW.1⟩

omit hc in
theorem addIdentity_523 {Z : PointHyperplaneModel a} (hG : Compatible G Z) (hL : Compatible L Z) (hT : Compatible T Z)
    (hT' : Compatible T' Z) :
    (p + 1) * pairing G Z + pairing T' Z = 2 * pairing L Z + pairing T Z := by
  have h₁ := hW.tendstoGtAtTop_4 (xIdentitySmul hG _) hT'
  have h₂ := hW'.tendstoGtAtTop_4 (xIdentitySmul hL _) hT
  rw [mulIdentity_49] at h₁ h₂
  push_cast at h₁ h₂
  linarith

end ClsPrimesCondition

theorem starEqSetoid (hL : L.IsStarExtremal) (h₁ : Le G L) (h₂ : Le L ((p : ℝ≥0) • G)) {c : ℝ≥0}
    (hT : Le T (c • L)) (hT' : Le T' (c • L)) (hc : Compatible T T') (h0 : pairing T T' = 0)
    (hW : IsBoxSum (((p : ℝ≥0) + 1) • G) T' W) (hW' : IsBoxSum ((2 : ℝ≥0) • L) T W) (s) :
    G.star 1 (onePointEmbedding p s) = T.pointFiltration s ⊞₂ T'.pointFiltration s := by
  have hp0 : (p : ℝ≥0) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  obtain ⟨hGT, hHW_8⟩ := hWInProof_3 hc hW hW'
  obtain ⟨logMax_19, hAddOrderOfEqN, hHW_10⟩ :=
    And.intro h₁.topBoxCondition (And.intro (mulIdentityPowEqZeroIff hT) (mulIdentityPowEqZeroIff hT'))
  have hDLeG := addIdentity_523 hW hW' G.topConstSmul logMax_19.symm hGT.symm hHW_8.symm
  have eL := addIdentity_523 hW hW' logMax_19 L.topConstSmul hAddOrderOfEqN hHW_10
  have eT := addIdentity_523 hW hW' hGT hAddOrderOfEqN.symm T.topConstSmul hc.symm
  have hAlgebraMapIdentity_101 := addIdentity_523 hW hW' hHW_8 hHW_10.symm hc T'.topConstSmul
  rw [matrixIdentityEq_4 T' G, matrixIdentityEq_4 L G, matrixIdentityEq_4 T G] at hDLeG
  rw [matrixIdentityEq_4 T' L, matrixIdentityEq_4 T L] at eL
  rw [matrixIdentityEq_4 T' T, h0] at eT
  rw [h0] at hAlgebraMapIdentity_101
  obtain ⟨ξ, hξ⟩ := submoduleGtSetoid hL hT
  have finiteIndexInProof_24 : CosSinDistCondition.asIdealEqP G ξ = pairing T T / 2 := by
    rw [hξ.deg G logMax_19, submonoidIdentity, submonoidEqSub h₁ hGT hAddOrderOfEqN.symm]
    linear_combination eT / 2
  have hL' : Le ((p : ℝ≥0)⁻¹ • L) G := by
    simpa only [PointHyperplaneModel.mulIdentity_29, inv_mul_cancel₀ hp0, PointHyperplaneModel.xIdentity_5] using h₂.smul (p : ℝ≥0)⁻¹
  obtain ⟨finiteIndexInProof, hAevalIffEval⟩ := submoduleGtSetoid (L := (p : ℝ≥0)⁻¹ • L)
    (by simpa [zpow_neg_one] using hL.powGe_2 hM (-1)) (c := c * p)
    (by rwa [PointHyperplaneModel.mulIdentity_29, mul_assoc, mul_inv_cancel₀ hp0, mul_one])
  have iL : pairing L T' = p * pairing ((p : ℝ≥0)⁻¹ • L) T' := by
    rw [mulIdentity_49, ← mul_assoc]; push_cast
    rw [mul_inv_cancel₀ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero), one_mul]
  have hFiniteIndexIdentity_4 : CosSinDistCondition.asIdealEqP G finiteIndexInProof = pairing T' T' / 2 := by
    rw [hAevalIffEval.deg G hL'.topBoxCondition.symm, submonoidEqSub hL' (xIdentitySmul hHW_10.symm _) hHW_8]
    linear_combination -hAlgebraMapIdentity_101 / 2 - iL
  have hf : conePairing (ξ.ringHomBound (onePointEmbedding p s)) (finiteIndexInProof.ringHomBound (onePointEmbedding p s)) = 0 := by
    rw [hξ.fib, hAevalIffEval.fib, matrixIdentity_193 hc, h0, zero_div]
  have hS : radius (aevalEqAlgebraMap G) ^ 2 ≤ completionIdentity G L ^ 2 := by
    rw [powEqCard]; exact pow_le_pow_left₀ (valueNonneg _) (completionIdentityBound hM G hL) 2
  have hg := completionIdentityEqPow logMax_19
  rw [← tendstoGtAtTop_9, ← tendstoGtAtTop_9] at hg
  have hg' : completionIdentity G L ^ 2 = pairing T T / 2 + pairing T' T' / 2 := by
    linear_combination hg + ((p + 1) * hDLeG - 2 * eL + eT - hAlgebraMapIdentity_101) / 2
  have hn := powEqMatrix ξ finiteIndexInProof
  rw [hξ.powEqFinrank, hAevalIffEval.powEqFinrank] at hn
  have hD : CosSinDistCondition.asIdealEqP G ξ + CosSinDistCondition.asIdealEqP G finiteIndexInProof ≤ CosSinDistCondition.asIdealEqP G (ξ ⊞₂ finiteIndexInProof) :=
    submonoidEnd.addBound_18 _ _ hξ.fin hAevalIffEval.fin
  have hi := submonoidEnd.matrixBound_5 ξ finiteIndexInProof (onePointEmbedding p s)
  have heq : ξ ⊞₂ finiteIndexInProof = aevalEqAlgebraMap G := (univLab G).sIdentity_3 (hξ.fin.box hAevalIffEval.fin) (by
    change radius (aevalEqAlgebraMap G) ^ 2 ≤ 2 * CosSinDistCondition.asIdealEqP G (ξ ⊞₂ finiteIndexInProof) - radius (ξ ⊞₂ finiteIndexInProof) ^ 2
    linarith)
  have hd := powIdentity_55 G
  rw [← powEqCard, ← heq] at hd
  rw [← starIdentity_7, ← heq, submonoidEnd.antisymmMatrixBoundEq_2 ξ finiteIndexInProof (onePointEmbedding p s) (by linarith), hξ.fib, hAevalIffEval.fib]

end ArithmeticProofFramework.ResidueGeometry.CosSinDistCondition
