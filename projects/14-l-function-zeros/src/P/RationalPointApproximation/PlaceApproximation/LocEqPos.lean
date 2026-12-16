module

public import P.RationalPointApproximation.PlaceApproximation.PosMatrixSubData
public import P.RationalPointApproximation.PlaceApproximation.IsRatLeAlgebraMap
public import P.RationalPointApproximation.PlaceApproximation.OneLePolynomialIff
public import P.RationalPointApproximation.PlaceApproximation.MulIdentity
public import P.GaloisReductionEstimates.RationalPointHeights.PolynomialIffEqZero
public import P.RationalPointApproximation.PlaceApproximation.IsRatLeInl
public import P.RationalPointApproximation.PlaceApproximation.ExpBound
public import P.RationalPointApproximation.PlaceApproximation.AlgebraMap
public import P.RationalPointApproximation.PlaceApproximation.FinBound
public import P.GaloisGeometryBaseChange.MatrixMoveHeightBounds.IsRatExt

@[expose] public section

noncomputable section

namespace ArtinLSeries.PlaceApproximation

open ArithmeticProofFramework ArithmeticProofFramework.RadialMetricAction ArithmeticProofFramework.ResidueGeometry ZeroFreeHalfPlane.Field ArtinLSeries.PlaceApproximation.ClosedImpl
open scoped NNReal NumberField

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem locEqPos : ∃ c₀ : ℝ, 1 ≤ c₀ ∧ ∀ (h : SubmoduleMaskElimMaskData L) (algebraMapInProof : ℝ) (m0 : ℕ), ModelCondition h algebraMapInProof m0 →
    ∀ (p : valuationSubringInProof L) (ι : Type) [Fintype ι] (ℓ : ι → h.W.M.F × h.W.M.F) (A : ℝ≥0) (R B ρ o E : ℝ),
      1 ≤ A → 2 ≤ ρ → 0 < o → o ≤ ρ⁻¹ →
      (∀ i, h.IsRat (ℓ i).1 R B ∧ h.IsRat (ℓ i).2 R B) →
      (∀ i, radius (polynomialIff (ℓ i).1) ≤ o ∧ radius (polynomialIff (ℓ i).2) ≤ o) →
      (∀ i, radius (ℓ i).1 ≤ ρ / 2 ∧ radius (ℓ i).2 ≤ ρ / 2) →
      2 ≤ E → (Fintype.card ι : ℝ) ≤ Real.exp E → R ≤ Real.exp E → B ≤ Real.exp E →
      (A : ℝ) ≤ Real.exp E → ρ ≤ Real.exp E → o⁻¹ ≤ Real.exp E → algebraMapInProof ≤ Real.exp E →
      ∃ U : IndepCondition h p ℓ A ρ o, U.s.lengthInProof ≤ Real.exp (E ^ c₀ * c₀) ∧ U.PosMatrixSubData (c₀ * algebraMapInProof * ρ ^ 2 * o) := by
  classical
  obtain ⟨C2Impl, submoduleMatrix_8, hbc⟩ := CharZeroIsAlgClosedCondition_9.isRatLeInl (L := L)
  obtain ⟨c, hc, hcountImpl⟩ := CharZeroIsAlgClosedCondition_9.expBound_23 152 (10 ^ 30 * C2Impl) 69 (by norm_num) (by nlinarith)
  refine ⟨max c 300, le_trans hc (le_max_left _ _), ?_⟩
  intro h algebraMapInProof m0 hL p ι _ ℓ A R B ρ o E hA hρ ho hOBound_4 logHeightLeNum hpr hℓ hE hι hR hB hMulLeExp_5 hEqInProof_46 hLeTransIdentity_29 algebraMapInProof_211
  obtain ⟨K, hK, hBoundedDegreeIdentity_11⟩ := hcountImpl E hE
  set G : ℝ := Real.exp E with hGdef
  have coefficientNormInProof_5 : 7 ≤ G := CharZeroIsAlgClosedCondition_9.expBound_117 hE
  have hG0Impl : 0 < G := by linarith
  have hG1Impl : 1 ≤ G := by linarith
  have hAlgebraMapLeT : 100 ≤ algebraMapInProof := hL.hundred
  have hA' : (1 : ℝ) ≤ A := by exact_mod_cast hA
  have hOBound_3 : G⁻¹ ≤ o := (inv_le_comm₀ ho hG0Impl).mp hLeTransIdentity_29
  have algebraMapInProof_151 : ρ⁻¹ ≤ 1 / 2 := by rw [inv_le_comm₀ (by linarith) (by norm_num)]; norm_num; linarith
  set r' : ℝ := 4 * G ^ 7 with hr'
  have hMaxEqMaxLt : 1 ≤ r' := by have : 1 ≤ G ^ 7 := one_le_pow₀ hG1Impl; linarith
  set matrixInProof_25 : ℝ := 2 * K * r' with hLLeM
  set naturalInProof_38 : ℝ := (((K : ℝ) + 1) ^ 8 * G ^ 80)⁻¹ with hδ1
  set w : ℝ := h.logCard p with hw
  have hw0 : 0 ≤ w := div_nonneg (Real.log_natCast_nonneg _) (Nat.cast_nonneg _)
  have hMatrixEqLeTrans_2 : 0 ≤ matrixInProof_25 := mul_nonneg (by positivity) (by linarith)
  have hden : 1 ≤ 1 + w * matrixInProof_25 := le_add_of_nonneg_right (mul_nonneg hw0 hMatrixEqLeTrans_2)
  set δ : ℝ := naturalInProof_38 / (1 + w * matrixInProof_25) with hδ
  set κ : ℝ := (A : ℝ) * δ * r' with hκ
  have hInvPosIdentity_6 : 0 < naturalInProof_38 := inv_pos.mpr (mul_pos (by positivity) (pow_pos hG0Impl 80))
  have hValuationEqZeroLtIff : 0 < δ := div_pos hInvPosIdentity_6 (by linarith)
  have hDivLeSelfIdentity_7 : δ ≤ naturalInProof_38 := div_le_self hInvPosIdentity_6.le hden
  obtain ⟨hValueNonneg_22, realInProof_102, finsuppSingle_53, hPowEqBy_56, hInvLeOneOfOneLeIdentity_3, -⟩ :=
    CharZeroIsAlgClosedCondition_9.smallInProof_3 (K := K) coefficientNormInProof_5 hA' hMulLeExp_5 hδ1 hValuationEqZeroLtIff.le hDivLeSelfIdentity_7 hκ
  have hPrimrecSuccEqZero_13 : δ ≤ o := hDivLeSelfIdentity_7.trans (hPowEqBy_56.trans hOBound_3)
  have hMinLeLeftIdentity_3 : δ ≤ 1 := hDivLeSelfIdentity_7.trans hInvLeOneOfOneLeIdentity_3
  set R₁ : ℝ := max R 1 with maxInProof_136
  set Bp : ℝ := max B 0 with hBLtP
  set R' : ℝ := algebraMapInProof * R₁ with resCoeff
  set mvPolynomialInProof_1023 : ℝ := Bp + R' * Real.log (2 * R' * (1 + w * matrixInProof_25) / naturalInProof_38) with coeffInProof_57
  have hR₁ : 1 ≤ R₁ := le_max_right _ _
  have hR' : 1 ≤ R' := one_le_mul_of_one_le_of_one_le (by linarith) hR₁
  have hLogNonneg : 0 ≤ Real.log (2 * R' * (1 + w * matrixInProof_25) / naturalInProof_38) := by
    apply Real.log_nonneg
    rw [le_div_iff₀ hInvPosIdentity_6]
    have h2 : 1 ≤ 2 * R' * (1 + w * matrixInProof_25) :=
      one_le_mul_of_one_le_of_one_le (show (1 : ℝ) ≤ 2 * R' by linarith) hden
    linarith
  have hByIdentity_342 : 0 ≤ mvPolynomialInProof_1023 := by
    have : 0 ≤ Bp := le_max_right _ _
    exact add_nonneg this (mul_nonneg (by linarith) hLogNonneg)
  obtain ⟨hMap_8, I₀, θ, hValuePos_26, hLe_99, hAlgebraMapBound_11, hfam⟩ : ∃ (hMap_8 : ι → h.W.M.F × h.W.M.F) (I₀ : Finset MixedAlphabetIndex) (θ : ℝ),
      0 < θ ∧ θ ≤ ρ ∧ θ ≤ 4 * algebraMapInProof * o ∧ ∀ i,
        (RenamingDisjointCondition I₀ (hMap_8 i).1 ∧ RenamingDisjointCondition I₀ (hMap_8 i).2) ∧
        (h.IsRat (hMap_8 i).1 R' mvPolynomialInProof_1023 ∧ h.IsRat (hMap_8 i).2 R' mvPolynomialInProof_1023) ∧
        (o + dist (hMap_8 i).1 (ℓ i).1 ≤ θ ∧ o + dist (hMap_8 i).2 (ℓ i).2 ≤ θ) ∧
        (radius (hMap_8 i).1 ≤ ρ ∧ radius (hMap_8 i).2 ≤ ρ) ∧
        (radius (polynomialIff (hMap_8 i).1) ≤ δ ∧ radius (polynomialIff (hMap_8 i).2) ≤ δ) := by
    have hn : ∀ x y : h.W.M.F, radius x ≤ dist x y + radius y := fun x y => dist_triangle x y 0
    have hcoImpl : 100 * o ≤ algebraMapInProof * o := mul_le_mul_of_nonneg_right hAlgebraMapLeT ho.le
    by_cases hgood : 2 * (algebraMapInProof + 2) * o ≤ ρ
    · obtain ⟨hMap_8, I₀, hrec⟩ := isRatLeAlgebraMap_2 hL ℓ (R := R₁) (B := Bp) (o := o) hR₁ hValuationEqZeroLtIff hMinLeLeftIdentity_3
        (fun i => ⟨(logHeightLeNum i).1.mono (le_max_left _ _) (le_max_left _ _),
          (logHeightLeNum i).2.mono (le_max_left _ _) (le_max_left _ _)⟩) hpr
      have differentiableOnEqExp : algebraMapInProof * R₁ * Real.log (2 * R₁ / δ) ≤ R' * Real.log (2 * R' * (1 + w * matrixInProof_25) / naturalInProof_38) := by
        apply mul_le_mul_of_nonneg_left _ (by linarith)
        apply Real.log_le_log (div_pos (by linarith) hValuationEqZeroLtIff)
        rw [hδ, div_div_eq_mul_div]
        apply div_le_div_of_nonneg_right _ hInvPosIdentity_6.le
        have : R₁ ≤ R' := le_mul_of_one_le_left (by linarith) (by linarith)
        exact mul_le_mul_of_nonneg_right (by linarith) (by linarith)
      refine ⟨hMap_8, I₀, (algebraMapInProof + 2) * o, mul_pos (by linarith only [hAlgebraMapLeT]) ho, by linarith only [hgood, hcoImpl, ho],
        by linarith only [hcoImpl, ho], fun i => ?_⟩
      obtain ⟨hlv, ⟨hr1, hr2Impl⟩, ⟨hd1Impl, hd2Impl⟩, ⟨hp1, hp2⟩⟩ := hrec i
      have hB1 : Bp + algebraMapInProof * R₁ * Real.log (2 * R₁ / δ) ≤ mvPolynomialInProof_1023 := by rw [coeffInProof_57]; linarith only [differentiableOnEqExp]
      have hCardLeR : algebraMapInProof * R₁ ≤ R' := le_of_eq resCoeff.symm
      refine ⟨hlv, ⟨hr1.mono hCardLeR hB1, hr2Impl.mono hCardLeR hB1⟩,
        ⟨by linarith only [hd1Impl, hPrimrecSuccEqZero_13], by linarith only [hd2Impl, hPrimrecSuccEqZero_13]⟩, ⟨?_, ?_⟩, ⟨hp1, hp2⟩⟩
      · have := hn (hMap_8 i).1 (ℓ i).1
        linarith only [this, hd1Impl, (hℓ i).1, hPrimrecSuccEqZero_13, hgood, ho, hcoImpl]
      · have := hn (hMap_8 i).2 (ℓ i).2
        linarith only [this, hd2Impl, (hℓ i).2, hPrimrecSuccEqZero_13, hgood, ho, hcoImpl]
    · push_neg at hgood
      have h0 : h.IsRat (0 : h.W.M.F) R' mvPolynomialInProof_1023 := Ext.IsRat.aevalIff.mono (by linarith only [hR']) hByIdentity_342
      have hAlgebraMapNeZero : RenamingDisjointCondition (∅ : Finset MixedAlphabetIndex) (0 : h.W.M.F) := fun g _ _ _ => h.W.existsFilter g
      have hSubIdentity_8 : o ≤ ρ / 2 := by
        have : ρ⁻¹ ≤ ρ / 2 := by linarith only [algebraMapInProof_151, hρ]
        linarith only [this, hOBound_4]
      refine ⟨fun _ => (0, 0), ∅, o + ρ / 2, by linarith only [ho, hρ], by linarith only [hSubIdentity_8],
        by linarith only [hgood, hcoImpl, ho], fun i => ?_⟩
      have hd : ∀ y : h.W.M.F, dist 0 y = radius y := fun y => dist_comm 0 y
      refine ⟨⟨hAlgebraMapNeZero, hAlgebraMapNeZero⟩, ⟨h0, h0⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
      · simp only [hd]; linarith only [(hℓ i).1]
      · simp only [hd]; linarith only [(hℓ i).2]
      · simp only [valueEqZero_8]; linarith only [hρ]
      · simp only [valueEqZero_8]; linarith only [hρ]
      · rw [CharZeroIsAlgClosedCondition_9.polynomialIffEqZero]; exact hValuationEqZeroLtIff.le
      · rw [CharZeroIsAlgClosedCondition_9.polynomialIffEqZero]; exact hValuationEqZeroLtIff.le
  have hLinearIndependentCast := fun i => (hfam i).1
  have hrtImpl := fun i => (hfam i).2.1
  have valuationAlgebraMap_5 := fun i => (hfam i).2.2.1
  have hnm := fun i => (hfam i).2.2.2.1
  have hp0 := fun i => (hfam i).2.2.2.2
  set φ := (inlInProof_7 h.toExt).φ with hφ
  obtain ⟨g, hg⟩ := (inlInProof_7 h.toExt).spec I₀
  have hφ1 : ∀ i, φ (hMap_8 i).1 = g • (hMap_8 i).1 := fun i => hg _ (hLinearIndependentCast i).1
  have hφ2 : ∀ i, φ (hMap_8 i).2 = g • (hMap_8 i).2 := fun i => hg _ (hLinearIndependentCast i).2
  have hgn : ∀ x : h.W.M.F, radius (g • x) = radius x := fun x => by
    have h1 := _root_.dist_smul g x (0 : h.W.M.F)
    have h2 : g • (0 : h.W.M.F) = 0 := h.W.existsFilter g
    rw [h2] at h1
    exact h1
  have hc1 : ∀ i, CardFilterCondition (φ (hMap_8 i).1) := fun i => by rw [hφ1]; exact ((hrtImpl i).1.valuationStrictBound g).mean
  have hc2Impl : ∀ i, CardFilterCondition (φ (hMap_8 i).2) := fun i => by rw [hφ2]; exact ((hrtImpl i).2.valuationStrictBound g).mean
  have hn1 : ∀ i, radius (φ (hMap_8 i).1) ≤ ρ := fun i => by rw [hφ1, hgn]; exact (hnm i).1
  have hn2 : ∀ i, radius (φ (hMap_8 i).2) ≤ ρ := fun i => by rw [hφ2, hgn]; exact (hnm i).2
  have hb2 : ∀ i, StepConditionCondition (A • φ (hMap_8 i).2) := fun i => by
    rw [hφ2]; exact ⟨A * R', ((hrtImpl i).2.valuationStrictBound g).range.smul A⟩
  set Y : Finset h.W.M.F := (Finset.univ.image fun i => φ (hMap_8 i).1) ∪
    (Finset.univ.image fun i => A • φ (hMap_8 i).2) ∪ {0} with hAlgebraMapEqAeval
  set PrImpl : Finset (h.W.M.F × h.W.M.F) :=
    (Finset.univ.image fun i => (φ (hMap_8 i).1, A • φ (hMap_8 i).2)) ∪
      (Finset.univ.image fun i => (φ (hMap_8 i).1, (0 : h.W.M.F))) with univImage_51
  have hByIdentity_17 : ∀ y ∈ Y, (∃ i, y = φ (hMap_8 i).1) ∨ (∃ i, y = A • φ (hMap_8 i).2) ∨ y = 0 := by
    intro y hy
    rw [hAlgebraMapEqAeval] at hy
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
      Finset.mem_singleton] at hy
    rcases hy with (⟨i, rfl⟩ | ⟨i, rfl⟩) | rfl
    · exact Or.inl ⟨i, rfl⟩
    · exact Or.inr (Or.inl ⟨i, rfl⟩)
    · exact Or.inr (Or.inr rfl)
  have hMvPolynomialIdentity_4 : ∀ q ∈ PrImpl, ∃ i, q = (φ (hMap_8 i).1, A • φ (hMap_8 i).2) ∨ q = (φ (hMap_8 i).1, 0) := by
    intro q hq
    rw [univImage_51] at hq
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hq
    rcases hq with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · exact ⟨i, Or.inl rfl⟩
    · exact ⟨i, Or.inr rfl⟩
  have hHahnSeriesIdentity : ∀ i, φ (hMap_8 i).1 ∈ Y := fun i => by
    rw [hAlgebraMapEqAeval]
    exact Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_image_of_mem (fun i => φ (hMap_8 i).1) (Finset.mem_univ i)))
  have hOneIdentity_12 : ∀ i, A • φ (hMap_8 i).2 ∈ Y := fun i => by
    rw [hAlgebraMapEqAeval]
    exact Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_image_of_mem (fun i => A • φ (hMap_8 i).2) (Finset.mem_univ i)))
  have hY0Impl : (0 : h.W.M.F) ∈ Y := by
    rw [hAlgebraMapEqAeval]
    exact Finset.mem_union_right _ (Finset.mem_singleton_self _)
  have hP1 : ∀ i, (φ (hMap_8 i).1, A • φ (hMap_8 i).2) ∈ PrImpl := fun i => by
    rw [univImage_51]
    exact Finset.mem_union_left _
      (Finset.mem_image_of_mem (fun i => (φ (hMap_8 i).1, A • φ (hMap_8 i).2)) (Finset.mem_univ i))
  have hP2 : ∀ i, (φ (hMap_8 i).1, (0 : h.W.M.F)) ∈ PrImpl := fun i => by
    rw [univImage_51]
    exact Finset.mem_union_right _
      (Finset.mem_image_of_mem (fun i => (φ (hMap_8 i).1, (0 : h.W.M.F))) (Finset.mem_univ i))
  have hLocGt : (Y.card : ℝ) ≤ 4 * G := by
    have h1 : Y.card ≤ Fintype.card ι + Fintype.card ι + 1 := by
      rw [hAlgebraMapEqAeval]
      exact (Finset.card_union_le _ _).trans (Nat.add_le_add ((Finset.card_union_le _ _).trans
        (Nat.add_le_add (Finset.card_image_le.trans Finset.card_univ.le)
          (Finset.card_image_le.trans Finset.card_univ.le))) (Finset.card_singleton _).le)
    have h2 : (Y.card : ℝ) ≤ Fintype.card ι + Fintype.card ι + 1 := by exact_mod_cast h1
    linarith only [h2, hι, hG1Impl]
  have hPc : (PrImpl.card : ℝ) ≤ 4 * G := by
    have h1 : PrImpl.card ≤ Fintype.card ι + Fintype.card ι := by
      rw [univImage_51]
      exact (Finset.card_union_le _ _).trans (Nat.add_le_add
        (Finset.card_image_le.trans Finset.card_univ.le) (Finset.card_image_le.trans Finset.card_univ.le))
    have h2 : (PrImpl.card : ℝ) ≤ Fintype.card ι + Fintype.card ι := by exact_mod_cast h1
    linarith only [h2, hι, hG1Impl]
  have liftInProof_38 : G ≤ G ^ 2 := le_self_pow₀ hG1Impl (by norm_num)
  have hMulEqMulLeMul_3 : (A : ℝ) * ρ ≤ G ^ 2 := by
    rw [pow_two]; exact mul_le_mul hMulLeExp_5 hEqInProof_46 (by linarith only [hρ]) hG0Impl.le
  have hPowEqBy_680 : ComputableMultisetCondition Y PrImpl (2 * G ^ 2) := by
    refine ⟨fun y hy => ?_, fun q hq => ?_⟩
    · rcases hByIdentity_17 y hy with ⟨i, rfl⟩ | ⟨i, rfl⟩ | rfl
      · exact ⟨hc1 i, by linarith only [hn1 i, hEqInProof_46, liftInProof_38, hG0Impl]⟩
      · refine ⟨MetricSpaceStepConditionConcaveOn.unfoldMulIdentity (hc2Impl i) A, ?_⟩
        rw [valuationIdentity_3]
        have := mul_le_mul_of_nonneg_left (hn2 i) A.coe_nonneg
        linarith only [this, hMulEqMulLeMul_3, liftInProof_38, hG0Impl]
      · exact ⟨L2Filtration.valueEqZero_6, by rw [valueEqZero_8]; positivity⟩
    · obtain ⟨i, rfl | rfl⟩ := hMvPolynomialIdentity_4 q hq
      · exact ⟨hHahnSeriesIdentity i, hOneIdentity_12 i, hb2 i⟩
      · exact ⟨hHahnSeriesIdentity i, hY0Impl, ⟨0, (Ext.IsRat.aevalIff (h := h.toExt)).range⟩⟩
  have hadm : MatrixCondition_29 Y r' κ (artinLSeries_12 h.toExt r') := by
    intro z hz
    obtain ⟨hzcImpl, hzb, hznImpl, J, hJImpl, hzJ⟩ := hz
    refine ⟨hzcImpl, hzb, hznImpl, fun y hy => ?_⟩
    have hz0Impl : 0 ≤ radius z := valueNonneg z
    have hip : ∀ x : h.W.M.F, RenamingDisjointCondition I₀ x → radius (polynomialIff x) ≤ δ → |conePairing (φ x) z| ≤ δ * r' :=
      fun x hx hpx => (CharZeroIsAlgClosedCondition_9.matrixLePolynomialIff h.toExt hx hJImpl hzJ).trans
        (mul_le_mul hpx hznImpl hz0Impl hValuationEqZeroLtIff.le)
    have hκ' : δ * r' ≤ κ := by
      rw [hκ, mul_assoc]
      exact le_mul_of_one_le_left (mul_nonneg hValuationEqZeroLtIff.le (by linarith only [hMaxEqMaxLt])) hA'
    rcases hByIdentity_17 y hy with ⟨i, rfl⟩ | ⟨i, rfl⟩ | rfl
    · exact (hip _ (hLinearIndependentCast i).1 (hp0 i).1).trans hκ'
    · rw [matrixIdentity_4, abs_mul, abs_of_nonneg A.coe_nonneg, hκ, mul_assoc]
      exact mul_le_mul_of_nonneg_left (hip _ (hLinearIndependentCast i).2 (hp0 i).2) A.coe_nonneg
    · rw [matrixEqZero_2, abs_zero]; exact hValueNonneg_22
  set H₀ : ℝ := 10 ^ 4 * C2Impl * G ^ 6 * (1 + Real.log ((K : ℝ) + 1)) ^ 2 with memSpanPair
  set H : ℝ := 10 ^ 4 * C2Impl * G ^ 7 * (1 + Real.log ((K : ℝ) + 1)) ^ 2 with hPInProof_3
  have hC0Impl : 0 ≤ 10 ^ 4 * C2Impl := mul_nonneg (by norm_num) (by linarith only [submoduleMatrix_8])
  have hMulNonnegIdentity_17 : 0 ≤ H₀ := mul_nonneg (mul_nonneg hC0Impl (pow_nonneg hG0Impl.le 6)) (sq_nonneg _)
  have hToExt_6 : H₀ ≤ H :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hG1Impl (by norm_num)) hC0Impl)
      (sq_nonneg _)
  have hH0 : 0 ≤ H := hMulNonnegIdentity_17.trans hToExt_6
  have hComputableGt_2 : (A : ℝ) * H₀ ≤ H := by
    have h1 : G * H₀ = H := by rw [memSpanPair, hPInProof_3]; ring
    rw [← h1]; exact mul_le_mul_of_nonneg_right hMulLeExp_5 hMulNonnegIdentity_17
  have hPowBound_121 : R' ≤ G ^ 2 := by
    rw [resCoeff, pow_two]; exact mul_le_mul algebraMapInProof_211 (max_le hR hG1Impl) (by linarith only [hR₁]) hG0Impl.le
  have hValueNonneg_109 : (0 : ℝ) ≤ Bp := le_max_right B 0
  have hMaxLeIdentity_5 : Bp ≤ G := max_le hB hG0Impl.le
  have hHbIdentity : ∀ s : MvPolynomialSmallAevalIsLeftData h p, s.lengthInProof ≤ matrixInProof_25 → ∀ x : h.W.M.F, h.IsRat x R' mvPolynomialInProof_1023 → radius (polynomialIff x) ≤ δ →
      (h.surjectiveIffValuation p).b (φ x) s.mvPolynomialEqAeval ≤ H₀ := by
    intro s hs x hx hpx
    have hEvalEqInvInv : radius (polynomialIff x) * (1 + w * matrixInProof_25) ≤ naturalInProof_38 := by
      rw [hδ, le_div_iff₀ (by linarith only [hden])] at hpx; exact hpx
    have h1 := hbc h algebraMapInProof m0 hL p s x R' Bp matrixInProof_25 naturalInProof_38 hR' hInvPosIdentity_6 hInvLeOneOfOneLeIdentity_3 hs hx hEvalEqInvInv
    rw [max_eq_left hValueNonneg_109] at h1
    exact h1.trans (CharZeroIsAlgClosedCondition_9.algebraMapLeLog_3 hGdef.symm hE submoduleMatrix_8 (by linarith only [hAlgebraMapLeT]) algebraMapInProof_211 hR' hPowBound_121 hValueNonneg_109 hMaxLeIdentity_5)
  have hValueNonneg_55 : 0 ≤ r' := by linarith only [hMaxEqMaxLt]
  have hbound : ∀ n ∈ (PairCondition.subInProof_54 (h.detEqFromCols p)).relationGt (artinLSeries_12 h.toExt r') L2Point.o (2 * K),
      ∀ y ∈ Y, (PairCondition.subInProof_54 (h.detEqFromCols p)).b y n ≤ H := by
    intro n hn y hy
    obtain ⟨s, hsn, -, hslImpl, -⟩ := MvPolynomialSmallAevalIsLeftData.mulIdentity_555 hValueNonneg_55 (fun z hz => hz) hn
    subst hsn
    have hsL : s.lengthInProof ≤ matrixInProof_25 := by
      have : ((2 * K : ℕ) : ℝ) = 2 * (K : ℝ) := by push_cast; ring
      rw [this] at hslImpl; exact hslImpl
    have hvol : s.mvPolynomialEqAeval ∈ integralIdentity_19 (h.detEqFromCols p) := s.elimMemRange.1
    show (h.detEqFromCols p).surjectiveIffValuation.b y s.mvPolynomialEqAeval ≤ H
    rcases hByIdentity_17 y hy with ⟨i, rfl⟩ | ⟨i, rfl⟩ | rfl
    · exact (hHbIdentity s hsL _ (hrtImpl i).1 (hp0 i).1).trans hToExt_6
    · rw [mulIdentity_529 hvol A (hc2Impl i)]
      exact (mul_le_mul_of_nonneg_left (hHbIdentity s hsL _ (hrtImpl i).2 (hp0 i).2) A.coe_nonneg).trans hComputableGt_2
    · rw [valueEqZero_221 hvol]; exact hH0
  have hb0Impl : ∀ y ∈ Y, (PairCondition.subInProof_54 (h.detEqFromCols p)).b y L2Point.o = 0 :=
    fun y _ => GeometryPlace.valueEqZero_16 (v := (h.detEqFromCols p).surjectiveIffValuation) y
  obtain ⟨hClosedBallMembership, hLogNonnegCoefficientNorm⟩ := CharZeroIsAlgClosedCondition_9.logNonneg_57 (K := K) coefficientNormInProof_5 submoduleMatrix_8 hPInProof_3
  have hK2 : (152 : ℝ) * (4 * G * (H + 1) * (2 * G ^ 2) * (4 * G ^ 7) / (10 ^ 6 * G ^ 13)⁻¹ ^ 4) ^
      (152 : ℝ) ≤ K :=
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hClosedBallMembership hLogNonnegCoefficientNorm (by norm_num)) (by norm_num)).trans hK
  have hK1 := CharZeroIsAlgClosedCondition_9.powLeOne_7 hClosedBallMembership hValueNonneg_22 realInProof_102 hK2
  have hG2Impl : 1 ≤ G ^ 2 := one_le_pow₀ hG1Impl
  have hε0 : 0 < (100 * G ^ 3)⁻¹ := inv_pos.mpr (mul_pos (by norm_num) (pow_pos hG0Impl 3))
  have hSubMemPow : (100 * G ^ 3)⁻¹ ≤ 1 := by
    apply inv_le_one_of_one_le₀
    have := one_le_pow₀ (n := 3) hG1Impl
    linarith only [this]
  have he0 : 0 < (10 ^ 6 * G ^ 13)⁻¹ ^ 4 := pow_pos (inv_pos.mpr (mul_pos (by norm_num) (pow_pos hG0Impl 13))) 4
  obtain ⟨Λ, hΛ, hst⟩ := MetricSpaceStepConditionConcaveOn.existsRelationGt (PairCondition.subInProof_54 (h.detEqFromCols p)) L2Point.o Y PrImpl
    (artinLSeries_12 h.toExt r') (4 * G) (2 * G ^ 2) r' H (100 * G ^ 3)⁻¹ ((10 ^ 6 * G ^ 13)⁻¹ ^ 4) κ K
    closedNIdentityMem hPowEqBy_680 hLocGt hPc hadm hbound hb0Impl (by linarith only [hG1Impl]) (by linarith only [hG2Impl])
    hMaxEqMaxLt hH0 hε0 hSubMemPow he0 (CharZeroIsAlgClosedCondition_9.addLeLog coefficientNormInProof_5) hValueNonneg_22 hK1 hK2
  obtain ⟨s, hSummableIdentity_2, -, hslImpl, -⟩ := MvPolynomialSmallAevalIsLeftData.mulIdentity_555 hValueNonneg_55 (fun z hz => hz) hΛ
  have hsL : s.lengthInProof ≤ matrixInProof_25 := by
    have : ((2 * K : ℕ) : ℝ) = 2 * (K : ℝ) := by push_cast; ring
    rw [this] at hslImpl; exact hslImpl
  have hIsNonarchimedeanBound : ρ + θ ≤ 2 * G := by linarith only [hLe_99, hEqInProof_46]
  have hPowEqPowLePowRight_206 : G ^ 2 ≤ G ^ 7 := pow_le_pow_right₀ hG1Impl (by norm_num)
  refine ⟨{
      hMap_8 := hMap_8, I₀ := I₀, overLine := hLinearIndependentCast, θ := θ, hValuePos_15 := hValuePos_26, isOpenMemTarget := valuationAlgebraMap_5, norm_le := hnm,
      s := s, Y := Y, PrImpl := PrImpl, mem := fun i => ⟨hHahnSeriesIdentity i, hOneIdentity_12 i, hP1 i, hP2 i⟩,
      e := (10 ^ 6 * G ^ 13)⁻¹ ^ 4, ε := (100 * G ^ 3)⁻¹, κ := κ, r := 2 * G ^ 2, r' := r',
      t := ⟨G ^ 6, by positivity⟩, polynomialMvPolynomial_10 := hPowEqBy_680, adm := hadm,
      intermediateFieldAlgebraicNumbers := by rw [hSummableIdentity_2]; exact hst, hValueNonneg_3 := hValueNonneg_22, addLeLog := ?_, valuePos_5 := ?_, wLeV := ?_,
      rBound_4 := hA, powBoundInProof_5 := ?_, one_le := hMaxEqMaxLt
    }, ?_, ?_⟩
  · refine finsuppSingle_53.trans (pow_le_one₀ (inv_nonneg.mpr (by positivity)) (inv_le_one_of_one_le₀ ?_))
    have := one_le_pow₀ (n := 9) hG1Impl
    linarith only [this]
  · exact NNReal.coe_pos.mp (pow_pos hG0Impl 6)
  · show G ^ 6 * (ρ + θ) ≤ r'
    have h1 := mul_le_mul_of_nonneg_left hIsNonarchimedeanBound (pow_nonneg hG0Impl.le 6)
    have h2 : G ^ 6 * (2 * G) = 2 * G ^ 7 := by ring
    have h3 : 0 ≤ G ^ 7 := pow_nonneg hG0Impl.le 7
    rw [hr']; linarith only [h1, h2, h3]
  · have h1 := mul_le_mul hMulLeExp_5 hIsNonarchimedeanBound (by linarith only [hValuePos_26, hρ]) hG0Impl.le
    have h2 : G * (2 * G) = 2 * G ^ 2 := by ring
    have h3 : 0 ≤ G ^ 7 := pow_nonneg hG0Impl.le 7
    rw [hr']; linarith only [h1, h2, hPowEqPowLePowRight_206, h3]
  · exact CharZeroIsAlgClosedCondition_9.finBound hGdef.symm hE submoduleMatrix_8 hc (le_max_left _ _) hsL hBoundedDegreeIdentity_11
  · obtain ⟨b1Impl, b2Impl, b3Impl, b4Impl, pointSubmoduleLePow, phiInProof⟩ := CharZeroIsAlgClosedCondition_9.algebraMapInProof_58 (c := max c 300) coefficientNormInProof_5 hA' hMulLeExp_5 hρ hEqInProof_46 ho hOBound_3 hOBound_4
      hAlgebraMapLeT hValuePos_26 hLe_99 hAlgebraMapBound_11 he0.le hValueNonneg_22 finsuppSingle_53 (le_max_right _ _)
    exact ⟨b1Impl, b2Impl, b3Impl, b4Impl, pointSubmoduleLePow, phiInProof⟩

end ArtinLSeries.PlaceApproximation
