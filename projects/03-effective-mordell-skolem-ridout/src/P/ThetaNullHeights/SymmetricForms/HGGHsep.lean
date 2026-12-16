module
public import P.ThetaNullHeights.SymmetricForms.FinProdFinEquiv

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights.ThetaNullHeight.LiftPositivityCondition

open Height MvPolynomial Module NumberField Arithmetic.V.EffectiveForm

theorem powLeAdd_39 {g n D : ℕ} (hD : D ≤ 2 * g ^ 3) :
    4 * g ^ 4 + 2 * (n + 1) * (8 * g ^ 4 + 1) * D ≤ arithmeticAbelianHeights_60 g n ∧
      2 * (n + 1) * D ≤ arithmeticAbelianHeights_60 g n + 1 := by
  have hg3 : g ^ 3 ≤ (g + 1) ^ 8 :=
    (Nat.pow_le_pow_left (Nat.le_succ g) 3).trans (Nat.pow_le_pow_right (Nat.succ_pos g) (by norm_num))
  have hPowBound_78 : g ^ 4 ≤ (g + 1) ^ 8 :=
    (Nat.pow_le_pow_left (Nat.le_succ g) 4).trans (Nat.pow_le_pow_right (Nat.succ_pos g) (by norm_num))
  have hPowEqAddMem_2 : g ^ 7 ≤ (g + 1) ^ 8 :=
    (Nat.pow_le_pow_left (Nat.le_succ g) 7).trans (Nat.pow_le_pow_right (Nat.succ_pos g) (by norm_num))
  have e1 : 2 * (n + 1) * (8 * g ^ 4 + 1) * D ≤ 2 * (n + 1) * (8 * g ^ 4 + 1) * (2 * g ^ 3) :=
    Nat.mul_le_mul_left _ hD
  have e2 : 2 * (n + 1) * D ≤ 2 * (n + 1) * (2 * g ^ 3) := Nat.mul_le_mul_left _ hD
  have f3Impl := Nat.mul_le_mul_left (n + 1) hg3
  have f4 := Nat.mul_le_mul_left (n + 1) hPowBound_78
  have valueEqZero_24 := Nat.mul_le_mul_left (n + 1) hPowEqAddMem_2
  unfold arithmeticAbelianHeights_60
  constructor
  · nlinarith
  · nlinarith

theorem factorialLePow_16 {G : ℕ → ℕ} (hG : ValuationCondition G) {g n M D : ℕ} (hD : D ≤ 2 * g ^ 3) :
    (2 * (n + 1) * (8 * g ^ 4 + 1) * D + 1) * G (g + arithmeticAbelianHeights_60 g n + M) +
      cardInProof g M D (2 * (n + 1) * (8 * g ^ 4 + 1)) ≤ G^[99] (g + n + M) := by
  set b := g + n + M with hb
  have hk : 1000 ≤ G^[2] b := hG.powBoundInProof_7 b
  have c : ∀ k, k ≤ 1000 → ∀ i, 2 ≤ i → k ≤ G^[i] b := fun k hk' i hi => hG.up (hk'.trans hk) hi
  have hgb : g ≤ G^[2] b := le_trans (by omega) (hG.bLePow 2 b)
  have hMb : M ≤ G^[2] b := le_trans (by omega) (hG.bLePow 2 b)
  have hn1 : n + 1 ≤ G^[2] b := le_trans (by omega) (hG.addLeMax 2 b)
  have subgroupInProof_2 : g ^ 4 ≤ G^[3] b := hG.derivIdealSheafIterate_pow_le hgb (c 4 (by norm_num) 2 le_rfl)
  have continuousLinearMapInProof : g ^ 3 ≤ G^[3] b := hG.derivIdealSheafIterate_pow_le hgb (c 3 (by norm_num) 2 le_rfl)
  have s4Impl : 4 * g ^ 4 ≤ G^[4] b := hG.mulLeMax (c 4 (by norm_num) 3 (by norm_num)) subgroupInProof_2
  have submonoidCondition : D ≤ G^[4] b := hD.trans (hG.mulLeMax (c 2 (by norm_num) 3 (by norm_num)) continuousLinearMapInProof)
  have MatrixSubringIdentityCondition : D + 1 ≤ G^[5] b := hG.add_memInProof submonoidCondition (c 1 (by norm_num) 4 (by norm_num))
  have e8 : 8 * g ^ 4 ≤ G^[4] b := hG.mulLeMax (c 8 (by norm_num) 3 (by norm_num)) subgroupInProof_2
  have intermediateFieldIndepConditionMap : 8 * g ^ 4 + 1 ≤ G^[5] b := hG.add_memInProof e8 (c 1 (by norm_num) 4 (by norm_num))
  have toNNRealSubmodule : 2 * (n + 1) ≤ G^[3] b := hG.mulLeMax (c 2 (by norm_num) 2 le_rfl) hn1
  have modelInProof_3 : 2 * (n + 1) * (8 * g ^ 4 + 1) ≤ G^[6] b := hG.mulLeMax (hG.up toNNRealSubmodule (by norm_num)) intermediateFieldIndepConditionMap
  have hPowEqSubmonoidCondition : 2 * (n + 1) * (8 * g ^ 4 + 1) * D ≤ G^[7] b := hG.mulLeMax modelInProof_3 (hG.up submonoidCondition (by norm_num))
  have hPowEqAddMem_14 : 2 * (n + 1) * (8 * g ^ 4 + 1) * D + 1 ≤ G^[8] b := hG.add_memInProof hPowEqSubmonoidCondition (c 1 (by norm_num) 7 (by norm_num))
  have g1 : g + 1 ≤ G^[3] b := hG.add_memInProof hgb (c 1 (by norm_num) 2 le_rfl)
  have subDep_3 : (g + 1) ^ 8 ≤ G^[4] b := hG.derivIdealSheafIterate_pow_le g1 (c 8 (by norm_num) 3 (by norm_num))
  have hmarkedImpl : 100 * (g + 1) ^ 8 ≤ G^[5] b := hG.mulLeMax (c 100 (by norm_num) 4 (by norm_num)) subDep_3
  have hn' : arithmeticAbelianHeights_60 g n ≤ G^[6] b := hG.mulLeMax hmarkedImpl (hG.up hn1 (by norm_num))
  have hb' : g + arithmeticAbelianHeights_60 g n + M ≤ G^[8] b :=
    hG.add_memInProof (hG.add_memInProof (hG.up hgb (by norm_num)) hn') (hG.up hMb (by norm_num))
  have t1 : (2 * (n + 1) * (8 * g ^ 4 + 1) * D + 1) * G (g + arithmeticAbelianHeights_60 g n + M) ≤ G^[10] b :=
    hG.mulLeMax (hG.up hPowEqAddMem_14 (by norm_num)) (hG.powBoundInProof_4 hb')
  have cardLeAdd_3 : ∀ {α β : Type} {i : ℕ}, Nat.card α ≤ G^[i] b → Nat.card β ≤ G^[i] b →
      Nat.card (α × β) ≤ G^[i + 1] b := fun ha hb => (Nat.card_prod _ _).le.trans (hG.mulLeMax ha hb)
  have addBound_67 : ∀ {α β : Type} [Finite α] {i : ℕ}, Nat.card α ≤ G^[i] b → Nat.card β ≤ G^[i] b →
      Nat.card (α → β) ≤ G^[i + 1] b := fun ha hb => Nat.card_fun.le.trans (hG.derivIdealSheafIterate_pow_le hb ha)
  have tSubsetS : ∀ {k i : ℕ}, k ≤ G^[i] b → Nat.card (Fin k) ≤ G^[i] b := fun h => by simpa using h
  have AbsNatAbsMaxNoIndexClass : Nat.card (Fin g → Fin M) ≤ G^[3] b := addBound_67 (tSubsetS hgb) (tSubsetS hMb)
  have HasDerivAtCondition : Nat.card (CharZeroDerivationRankGermData g M) ≤ G^[4] b := cardLeAdd_3 AbsNatAbsMaxNoIndexClass AbsNatAbsMaxNoIndexClass
  have hCardEqCardSubtypeLe_2 : Nat.card (EvenCarrier g M) ≤ G^[4] b := (Finite.card_subtype_le _).trans HasDerivAtCondition
  have T1 : Nat.card (Fin (2 * (n + 1) * (8 * g ^ 4 + 1)) → Fin (4 * g ^ 4) × EvenCarrier g M →
      Fin (D + 1)) ≤ G^[7] b :=
    addBound_67 (tSubsetS (hG.up modelInProof_3 le_rfl)) (addBound_67 (cardLeAdd_3 (tSubsetS s4Impl) hCardEqCardSubtypeLe_2) (tSubsetS MatrixSubringIdentityCondition))
  have T2Impl : Nat.card (Fin (4 * g ^ 4) → CharZeroDerivationRankGermData g M × CharZeroDerivationRankGermData g M) ≤ G^[6] b :=
    addBound_67 (tSubsetS (hG.up s4Impl (by norm_num))) (cardLeAdd_3 HasDerivAtCondition HasDerivAtCondition)
  have SpanBoundArithmeticActionCondition : Nat.card (Fin (2 * (n + 1) * (8 * g ^ 4 + 1) * D) → Fin (4 * g ^ 4) ×
      (Fin g → EvenCarrier g M) ×
      Fin g) ≤ G^[8] b :=
    addBound_67 (tSubsetS hPowEqSubmonoidCondition) (cardLeAdd_3 (tSubsetS (hG.up s4Impl (by norm_num)))
      (cardLeAdd_3 (addBound_67 (tSubsetS (hG.up hgb (by norm_num))) hCardEqCardSubtypeLe_2) (tSubsetS (hG.up hgb (by norm_num)))))
  have hS : cardInProof g M D (2 * (n + 1) * (8 * g ^ 4 + 1)) ≤ G^[10] b :=
    cardLeAdd_3 (hG.up T1 (by norm_num)) (cardLeAdd_3 (hG.up T2Impl (by norm_num)) SpanBoundArithmeticActionCondition)
  exact hG.up (hG.add_memInProof t1 hS) (by norm_num)

theorem hGGHsep (hL : MatrixSiegelCondition_127) (hS : MvPolynomialTotalDegreeCondition_38) (hP : MvPolynomialMvPolynomialCondition_4)
    (hC : MatrixMvPolynomialCondition_16) : LiftPositivityCondition := by
  intro M₁ G G' hGG' hsep hFinrankIdentity hSphereMembership g n hg
  obtain ⟨hpos, hsepImpl⟩ := hsep g (arithmeticAbelianHeights_60 g n) hg
  refine ⟨hpos, fun M hM hdvd τ hτ L _ _ i y hy H Λ evalPderiv_4 D hD Ψ hΨ hhom => ?_⟩
  obtain ⟨hMinpolyIdentity_2, hNatDegreeEqComputeDegree⟩ := powLeAdd_39 (n := n) hD
  have hconst := factorialLePow_16 hGG'.1 hD (n := n) (M := M)
  set m := 2 * (n + 1) * (8 * g ^ 4 + 1) with hm
  obtain ⟨hD0, hEvalEqZero⟩ := (hSphereMembership g (arithmeticAbelianHeights_60 g n) hg).2 M hM hdvd τ hτ L i y hy
  have polynomialPadicAlgCl_2 := logHeightMatrix_2 hL hS hP hC (n' := arithmeticAbelianHeights_60 g n) (m := m) hτ i H Λ
    evalPderiv_4 hD0 Ψ hΨ hhom (by omega)
    (hsepImpl M hM hdvd τ hτ L i y hy)
    ((hFinrankIdentity g (arithmeticAbelianHeights_60 g n) hg).2 M hM hdvd τ hτ L i y hy (4 * g ^ 4) (m * D) (by omega))
  have hprop : ArithmeticAbelianHeightsCondition i (fun E : Fin g → EvenCarrier g M =>
      matrixDet_5 M τ (Subtype.val ∘ E)) (fun E => (Matrix.of fun a l => H (E a) l).det) :=
    ⟨Λ.det, funext fun E => by simp [matrixDetEqDet i evalPderiv_4 E]⟩
  have hlowImpl := hEvalEqZero _ hprop
  have listHeightLog : 0 ≤ logHeight y := logHeight_nonneg _
  have algebraMapInProof_150 : (0 : ℝ) ≤ finrank ℚ L := Nat.cast_nonneg _
  have hm1 : (1 : ℝ) ≤ m := by
    have : 0 < m := by positivity
    exact Nat.one_le_cast.mpr this
  have hε : (m * D : ℝ) * (1 / (arithmeticAbelianHeights_60 g n + 1)) ≤ 8 * g ^ 4 + 1 := by
    have h1 : m * D ≤ (8 * g ^ 4 + 1) * (arithmeticAbelianHeights_60 g n + 1) := by
      have h2 : m * D = (8 * g ^ 4 + 1) * (2 * (n + 1) * D) := by rw [hm]; ring
      rw [h2]
      exact Nat.mul_le_mul_left _ hNatDegreeEqComputeDegree
    rw [mul_one_div, div_le_iff₀ (by positivity)]
    exact_mod_cast h1
  have hmn : (m : ℝ) * (1 / (n + 1)) * logHeight y = 2 * (8 * g ^ 4 + 1) * logHeight y := by
    rw [hm]
    push_cast
    field_simp
  have hLogBound_40 : Real.log (cardInProof g M D m) ≤ cardInProof g M D m := Real.log_le_self (Nat.cast_nonneg _)
  have hAddEqHconst : ((m * D + 1 : ℕ) : ℝ) * G (g + arithmeticAbelianHeights_60 g n + M) + cardInProof g M D m ≤
      G' (g + n + M) := by
    exact_mod_cast hconst.trans (hGG'.2 _)
  have A1 := mul_le_mul_of_nonneg_left (sub_le_iff_le_add.mpr hlowImpl) (by positivity : (0 : ℝ) ≤ m * D)
  have A2 := mul_le_mul_of_nonneg_right hε listHeightLog
  have BallEncardCondition := mul_le_mul_of_nonneg_right (by linarith [hAddEqHconst, hLogBound_40] :
    ((m * D + 1 : ℕ) : ℝ) * G (g + arithmeticAbelianHeights_60        g n + M) + Real.log (cardInProof g M D m) ≤ G' (g + n + M)) algebraMapInProof_150
  have BallSigCondition : (G' (g + n + M) : ℝ) * finrank ℚ L ≤ m * (G' (g + n + M) * finrank ℚ L) :=
    le_mul_of_one_le_left (mul_nonneg (Nat.cast_nonneg _) algebraMapInProof_150) hm1
  push_cast at polynomialPadicAlgCl_2 BallEncardCondition
  have BallDifferentiableOnCondition : (m : ℝ) * ((D - 1 / (n + 1)) * logHeight y - G' (g + n + M) * finrank ℚ L) ≤
      m * coeffHeightImpl (aeval (fun q => ∑ e, C (H e q.2) * X (q.1, e)) Ψ :
        MvPolynomial (Fin (4 * g ^ 4) × EvenCarrier g M) L) := by
    linarith
  exact le_of_mul_le_mul_left BallDifferentiableOnCondition (by linarith)

end Arithmetic.AbelianHeights.ThetaNullHeight.LiftPositivityCondition
