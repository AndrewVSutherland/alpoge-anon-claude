import P.VojtaSharpForm.GermDepthBounds.Depth
import P.VojtaSharpForm.GermDepthBounds.GermCoeProp

noncomputable section
namespace Arithmetic.V.SharpForm
open MvPolynomial NumberField Module Matrix Height Arithmetic.V.GrowthSteps Arithmetic.V.EffectiveForm
open Arithmetic.WittVectorMethod.NumberFieldSide (MatrixDerivationCondition)
open Fintype (card)

namespace LangCondition_17

theorem injectiveNeZero {K : Type} [Field K] {m s : ℕ} (B : Matrix (Fin m) (Fin s) K)
    (hB : B.rank = s) : ∃ I : Fin s → Fin m, (B.submatrix I id).det ≠ 0 := by
  obtain ⟨κ, a, -, hspanImpl, hli⟩ := exists_linearIndependent' K B.row
  have : Finite κ := hli.finite_of_isNoetherian
  have := Fintype.ofFinite κ
  have hcard : Fintype.card κ = s := by
    rw [← finrank_span_eq_card hli, hspanImpl, ← rank_eq_finrank_span_row, hB]
  let e := Fintype.equivFinOfCardEq hcard
  refine ⟨a ∘ e.symm, ?_⟩
  have hrows : LinearIndependent K (B.submatrix (a ∘ e.symm) id).row :=
    hli.comp e.symm e.symm.injective
  exact ((Matrix.isUnit_iff_isUnit_det _).mp (linearIndependent_rows_iff_isUnit.mp hrows)).ne_zero

theorem mvPolynomialNeZero {K ι : Type} [Field K] [CharZero K] {y : ι → K}
    (hy : AlgebraicIndependent ℚ y) {H : MvPolynomial ι ℤ} (hH : H ≠ 0) : aeval y H ≠ 0 := by
  intro h0
  apply hH
  have h1 : aeval y (map (algebraMap ℤ ℚ) H) = 0 := by rw [aeval_map_algebraMap]; exact h0
  have h2 := hy.eq_zero_of_aeval_eq_zero _ h1
  exact map_injective _ (algebraMap ℤ ℚ).injective_int (by rw [h2, map_zero])

theorem powBoundInProof_1017 (a β : ℕ) : a + 2 ^ β ≤ arithmeticInProof_35 a β := by
  unfold arithmeticInProof_35
  have h1 : a + 2 ^ β ≤ 2 ^ (a + β + 1) := by
    have ha : a < 2 ^ a := Nat.lt_two_pow_self
    have h2 : 2 ^ a ≤ 2 ^ (a + β) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h3 : 2 ^ β ≤ 2 ^ (a + β) := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [pow_succ]; omega
  refine h1.trans (Nat.pow_le_pow_right (by norm_num) ?_)
  have h4 : a + 11 ≤ (a + 11) ^ 163 := Nat.le_self_pow (by norm_num) _
  nlinarith

theorem unfoldLeRflLe_4 (hM : LogFinInfCondition) (a β : ℕ) : arithmeticInProof_35 a β ≤ arithmeticExplicitInequalities_2 a β :=
  (hM.1 0 0 _ _ le_rfl le_rfl).2.2.1.trans (Nat.le_self_pow (by norm_num) _)

theorem dimLeDepth_2 (hM : LogFinInfCondition) {a β L : ℕ} (hL : 0 < L) :
    L + 2 * dimInProof (arithmeticExplicitInequalities_2 a β) 1 + dimInProof (arithmeticExplicitInequalities_2 a β) 2 + dimInProof (arithmeticExplicitInequalities_2 a β) 4 + 3 ≤
      depth a β * L := by
  have hm : 0 < finInf (a ^ 2 + 1) (arithmeticExplicitInequalities_2 a β) :=
    (hM.1 _ _ (arithmeticExplicitInequalities_2 a β) (arithmeticExplicitInequalities_2 a β) le_rfl le_rfl).2.2.2.2.1
  have h9Impl : dimInProof (arithmeticExplicitInequalities_2 a β) 9 ≤ depth a β := by
    unfold depth; exact Nat.le_mul_of_pos_right _ hm
  generalize arithmeticExplicitInequalities_2 a β = A at h9Impl ⊢
  have h1 : 1000 ≤ dimInProof A 1 := by simp [dimInProof]
  have h12 : dimInProof A 1 ≤ dimInProof A 4 := dimBound_2 A (by norm_num)
  have zModCastHom_3 : dimInProof A 2 ≤ dimInProof A 4 := dimBound_2 A (by norm_num)
  have depInProof_131 : dimInProof A 1 ≤ dimInProof A 5 := dimBound_2 A (by norm_num)
  have hMulLeMulOfNonnegLeftIdentity_5 : dimInProof A 9 = dimInProof A 4 * dimInProof A 5 := by rw [← dimIdentity_6]
  have hc : 2 * dimInProof A 1 + dimInProof A 2 + dimInProof A 4 + 4 ≤ dimInProof A 9 := by
    rw [hMulLeMulOfNonnegLeftIdentity_5]; nlinarith [Nat.mul_le_mul_left (dimInProof A 4) (h1.trans depInProof_131)]
  calc L + 2 * dimInProof A 1 + dimInProof A 2 + dimInProof A 4 + 3
      ≤ (2 * dimInProof A 1 + dimInProof A 2 + dimInProof A 4 + 4) * L := by
        nlinarith [Nat.mul_le_mul_left (2 * dimInProof A 1 + dimInProof A 2 + dimInProof A 4) hL]
    _ ≤ dimInProof A 9 * L := Nat.mul_le_mul_right _ hc
    _ ≤ depth a β * L := Nat.mul_le_mul_right _ h9Impl

theorem key_le {a β L₃ D : ℕ} (ha : a ≤ L₃) (hβ : β ≤ L₃) (hD : L₃ + 2 ≤ D) :
    a ^ 2 * 2 ^ β * (2 * 2 ^ size L₃ + 2 * a) * 4 ≤ 2 ^ size D := by
  have hS2 : 2 ≤ size L₃ := sizeBound_4 L₃
  have haS : a ≤ size L₃ := ha.trans (sizeBound_3 L₃)
  have hWittVectorIdentity : β ≤ size L₃ := hβ.trans (sizeBound_3 L₃)
  have hlt : size L₃ < 2 ^ size L₃ := Nat.lt_two_pow_self
  have mvPolynomialInProof_11 : size (L₃ + 2) = size L₃ ^ 4 := by unfold size; rw [pow_add, pow_mul]; norm_num
  have h4 : 4 * size L₃ + 4 ≤ size D := by
    have h8Impl : 2 ^ 3 ≤ size L₃ ^ 3 := Nat.pow_le_pow_left hS2 3
    have hp : size L₃ ^ 4 = size L₃ ^ 3 * size L₃ := pow_succ _ _
    have : 4 * size L₃ + 4 ≤ size L₃ ^ 4 := by rw [hp]; nlinarith
    exact this.trans (mvPolynomialInProof_11 ▸ sizeBound_2 hD)
  have ha2Impl : a ≤ 2 ^ size L₃ := haS.trans hlt.le
  calc a ^ 2 * 2 ^ β * (2 * 2 ^ size L₃ + 2 * a) * 4
      ≤ (2 ^ size L₃) ^ 2 * 2 ^ size L₃ * (4 * 2 ^ size L₃) * 4 :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_left ha2Impl 2)
          (Nat.pow_le_pow_right (by norm_num) hWittVectorIdentity)) (by omega)) le_rfl
    _ = 2 ^ (4 * size L₃ + 4) := by ring
    _ ≤ 2 ^ size D := Nat.pow_le_pow_right (by norm_num) h4

theorem sqrtBound_3 {a n d β : ℕ} {J lamIdentity Λ' Λ : ℝ} (hnd : n + d ≤ a) (hJImpl : 0 ≤ J) (hLamIdentityNonneg : 0 ≤ lamIdentity)
    (hGLeLamIdentity : lamIdentity ≤ J / (2 ^ (β + 3) * a ^ 2)) (hValueNonneg_27 : Λ' = J / (2 ^ (β + 1) * a ^ 2)) (hΛ : 0 ≤ Λ)
    (hkeyImpl : (a : ℝ) ^ 2 * 2 ^ β * (2 * Λ + a) * 4 ≤ J) :
    (d : ℝ) * n * (lamIdentity + Λ' + 2 * Λ + n) ≤ J / 2 ^ β := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · have hn : n = 0 := by omega
    have hd : d = 0 := by omega
    subst hn hd
    simp only [Nat.cast_zero, zero_mul]
    exact div_nonneg hJImpl (by positivity)
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  have hP : (0 : ℝ) < 2 ^ β * a ^ 2 := by positivity
  set W := J / (2 ^ β * a ^ 2) with hW
  have hPolynomialGtAlgebraMap : 0 ≤ W := div_nonneg hJImpl hP.le
  have e8 : J / (2 ^ (β + 3) * a ^ 2) = W / 8 := by rw [hW, pow_add]; field_simp; ring
  have e2 : J / (2 ^ (β + 1) * a ^ 2) = W / 2 := by rw [hW, pow_add]; field_simp
  have hna : (n : ℝ) ≤ a := by exact_mod_cast (by omega : n ≤ a)
  have hda : (d : ℝ) ≤ a := by exact_mod_cast (by omega : d ≤ a)
  have h4 : 2 * Λ + a ≤ W / 4 := by
    rw [hW, div_div, le_div_iff₀ (by positivity)]
    calc (2 * Λ + a) * (2 ^ β * a ^ 2 * 4) = (a : ℝ) ^ 2 * 2 ^ β * (2 * Λ + a) * 4 := by ring
      _ ≤ J := hkeyImpl
  have hsum : lamIdentity + Λ' + 2 * Λ + n ≤ 7 / 8 * W := by rw [hValueNonneg_27, e2]; rw [e8] at hGLeLamIdentity; linarith
  have hRangeEqSumNonneg : 0 ≤ lamIdentity + Λ' + 2 * Λ + n := by
    rw [hValueNonneg_27, e2]; have := Nat.cast_nonneg (α := ℝ) n; linarith
  have hdn : (d : ℝ) * n ≤ a ^ 2 := by
    rw [sq]; exact mul_le_mul hda hna (Nat.cast_nonneg _) ha'.le
  calc (d : ℝ) * n * (lamIdentity + Λ' + 2 * Λ + n) ≤ a ^ 2 * (7 / 8 * W) :=
        mul_le_mul hdn hsum hRangeEqSumNonneg (by positivity)
    _ = 7 / 8 * (J / 2 ^ β) := by rw [hW]; field_simp
    _ ≤ J / 2 ^ β := by have : 0 ≤ J / 2 ^ β := div_nonneg hJImpl (by positivity); linarith

theorem powLeJ_6 {a β : ℕ} {T Q naturalInProof_3 J : ℝ} (hcast : (a : ℝ) ^ 2 * 2 ^ β * (2 * T + 2 * a) * 4 ≤ Q)
    (hQ : Q * naturalInProof_3 ≤ J) (hl : 1 / 2 ≤ naturalInProof_3) : (a : ℝ) ^ 2 * 2 ^ β * (2 * (T * naturalInProof_3) + a) * 4 ≤ J := by
  have h1 : 2 * (T * naturalInProof_3) + a ≤ (2 * T + 2 * a) * naturalInProof_3 := by
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) a) (by linarith : (0 : ℝ) ≤ 2 * naturalInProof_3 - 1)]
  have hc : 0 ≤ (a : ℝ) ^ 2 * 2 ^ β * 4 := by positivity
  calc (a : ℝ) ^ 2 * 2 ^ β * (2 * (T * naturalInProof_3) + a) * 4 = (a ^ 2 * 2 ^ β * 4) * (2 * (T * naturalInProof_3) + a) := by
        ring
    _ ≤ (a ^ 2 * 2 ^ β * 4) * ((2 * T + 2 * a) * naturalInProof_3) := mul_le_mul_of_nonneg_left h1 hc
    _ = (a ^ 2 * 2 ^ β * (2 * T + 2 * a) * 4) * naturalInProof_3 := by ring
    _ ≤ Q * naturalInProof_3 := mul_le_mul_of_nonneg_right hcast (by linarith)
    _ ≤ J := hQ

end LangCondition_17

open LangCondition_17 in
theorem langCondition_11 : LangCondition_17 := by
  intro hB hR hM hRA hRoot logHeightInProof_8 cInProof_3 hC hSB F σ _ _ _ _ a β X L r J R x V 𝒢 c hT hD isPreconnectedInProof_12 hc
  have hL0Impl : 0 < L := hD.2.2.1
  have hABound_2 := unfoldLeRflLe_4 hM a β
  have hFinsuppDistinct := powBoundInProof_1017 a β
  have hLtOfMulLtMulLeftIdentity : β < 2 ^ β := Nat.lt_two_pow_self
  have hDL := dimLeDepth_2 (a := a) (β := β) hM hL0Impl
  set A := arithmeticExplicitInequalities_2 a β with hAEqAdd
  set D := depth a β * L with denInProof_12
  have hsA : 𝒢.s ≤ A := hD.1
  have hCoeffMemL : A ≤ L := hD.2.1
  have hX2 : 2 ≤ X := hD.2.2.2.1
  have hX1 : 1 ≤ X := by omega
  have hMulEqSubMem : card σ ≤ A := by have := hT.1; omega
  obtain ⟨hValuationEqValuationLeOneIff, algebraMapInProof_156⟩ := (hR ℚ 𝒢 A X L).2.2.2.2.2.2 D J hD
  obtain ⟨𝒢', ε, ξ, hsurj, hU, hvalImpl, hzeroImpl, halg⟩ :=
    hRoot F σ a β A X L r R x V 𝒢 c hT hABound_2 hsA hCoeffMemL hX2 fun k => ⟨(hc k).1, (hc k).2.1⟩
  obtain ⟨E, hSize_10, hE⟩ := logHeightInProof_8 F σ a β X L r J 𝒢 𝒢' ε c ξ hT.1 hD isPreconnectedInProof_12
    (fun k => ⟨(hc k).1, by rw [(hc k).2.1]; exact (hc k).2.2⟩) hsurj hU halg
  subst hvalImpl
  have hR1 : 𝒢'.IntermediateFieldValMaskMaskData A X (L + dimInProof A 1) 3 := by
    refine hRA F 𝒢 𝒢' ε A X _ 3 hsurj ((algebraMapInProof_156 A _ 0 hsA (by omega) (by omega)).2.1 3 ?_)
    have := dimBound_2 A (show 3 ≤ 4 by norm_num); omega
  obtain ⟨s, e, P, matrixInProof_19, matrixInProof_2, hind, hrows, hrank, hstrictImpl, hA1, hP⟩ :=
    cInProof_3 F σ (Fin r) 𝒢' A X (L + dimInProof A 1) (dualNumber_3 R) ξ V hR1 hMulEqSubMem (fun l => (hU.2 l).1) hzeroImpl
      hT.2.2.2.2
  have hbound : ∀ i, Bounded (size (L + dimInProof A 1 + dimInProof A 2)) (dualNumber_3 R i) := fun i =>
    (hB (σ ⊕ Fin r) σ (2 ^ β) _ (dualNumber_3 R i) 0).1
      (by have := sizeBound_3 (L + dimInProof A 1 + dimInProof A 2); omega)
      ((hB (Option σ) (σ ⊕ Fin r) (2 ^ β) 0 (R i) 0).2.2.2.2.2.2.2.2.2.1 (hT.2.2.1 i) _)
  have hcard : card σ + r + finrank ℚ F ≤ A := by have := hT.1; have := hT.2.1; omega
  rcases hC F σ A X (L + dimInProof A 1 + dimInProof A 2) r s e (dualNumber_3 R) P (𝒢'.z.val ∘ ξ) V matrixInProof_19 hcard
      (by omega) hX2 hT.2.2.2.1 hbound hT.2.2.2.2 hstrictImpl hA1 hP with
    hexc | ⟨H, hH0, hHs, cardFinset⟩ | hcomp
  · left
    obtain ⟨H, hH0, boundedDegree_138, cardFinset⟩ := hexc
    exact ⟨H, hH0, (hB σ σ _ _ H 0).1
      (Nat.pow_le_pow_right (by norm_num) (sizeBound_2 (by omega))) boundedDegree_138, cardFinset⟩
  ·
    exfalso
    set L₃ := L + dimInProof A 1 + dimInProof A 2 + dimInProof A 4 with hMatrixIdentity_34
    set XB := X ^ 2 ^ size (L₃ + dimInProof A 1) with hXB
    have hSizeIdentity_28 : X ^ 2 ^ size L₃ ≤ XB :=
      Nat.pow_le_pow_right (by omega) (Nat.pow_le_pow_right (by norm_num) (sizeBound_2 (by omega)))
    have hAddNeZero_4 : 1 ≤ X ^ 2 ^ size L₃ := Nat.one_le_pow _ _ (by omega)
    have hLeSelfPowIdentity_19 : X ≤ XB := (Nat.le_self_pow (by positivity) X).trans hSizeIdentity_28
    have hy : ∀ i, 𝒢'.CoeffEvalCondition XB L₃ ((ξ ∘ Sum.inl ∘ e) i) := fun i =>
      𝒢'.sizedInProof_2 hX1 hLeSelfPowIdentity_19 (by omega) (hU.2 _).1
    have hSBound_9 : s ≤ card σ := by simpa using Fintype.card_le_of_embedding e
    have hf := (hR F 𝒢' A XB L₃).2.2.2.1 (Fin s) (ξ ∘ Sum.inl ∘ e) H hR1.1 (by omega) (by omega)
      (by rw [Fintype.card_fin]; exact nLePow_2 (by omega)) hy (sizeInProof_2 hAddNeZero_4 hSizeIdentity_28 le_rfl hHs)
    have hInsertNotMem : 𝒢'.IntermediateFieldValMaskMaskData A XB (L₃ + dimInProof A 1) 0 :=
      hRA F 𝒢 𝒢' ε A XB _ 0 hsurj
        ((algebraMapInProof_156 A (L₃ + dimInProof A 1) 0 hsA (by omega) (by omega)).2.2 0 (by rw [dimEqOne]; omega))
    have hv0Impl : 𝒢'.z.val (aeval (ξ ∘ Sum.inl ∘ e) H) = 0 := by
      rw [(mvPolynomialIdentity_3 𝒢'.z _ (fun i => (hy i).1) H).2]; exact cardFinset
    exact ((hR F 𝒢' A XB (L₃ + dimInProof A 1)).2.2.2.2.1 _ hInsertNotMem hf).1 (mvPolynomialNeZero hind hH0) hv0Impl
  ·
    right
    have primesInProof_23 : (E * matrixInProof_2).rank = s := by
      rw [rank_mul_eq_right_of_isUnit_det E matrixInProof_2 (isUnit_iff_ne_zero.mpr hSize_10), hrank]
    obtain ⟨I, hI⟩ := injectiveNeZero (E * matrixInProof_2) primesInProof_23
    obtain ⟨N, inlInr, hInlInr, valuationWithZero_4⟩ := hE s I
    have hCA : E.submatrix I id * 𝒢'.mvPolynomialIffEval 𝒢'.D ξ = (E * matrixInProof_2).submatrix I id * matrixInProof_19 := by
      rw [hrows, ← Matrix.mul_assoc]
      congr 1
    rw [hCA] at valuationWithZero_4
    have hLogNonneg : 0 ≤ Real.log X := Real.log_nonneg (by exact_mod_cast hX1)
    have hLogEqLogLeLog : 1 / 2 ≤ Real.log X := by
      have h2 : Real.log 2 ≤ Real.log X := Real.log_le_log (by norm_num) (by exact_mod_cast hX2)
      have := Real.log_two_gt_d9
      linarith
    have hJ0Impl : 0 ≤ J := le_trans (by positivity) hValuationEqValuationLeOneIff
    have hnatImpl := key_le (a := a) (β := β) (L₃ := L + dimInProof A 1 + dimInProof A 2 + dimInProof A 4) (D := D)
      (by omega) (by omega) (by omega)
    have hcast : (a : ℝ) ^ 2 * 2 ^ β * (2 * 2 ^ size (L + dimInProof A 1 + dimInProof A 2 + dimInProof A 4) + 2 * a) * 4
        ≤ ((2 ^ size D : ℕ) : ℝ) := by exact_mod_cast hnatImpl
    have hkeyImpl := powLeJ_6 (a := a) (β := β) hcast hValuationEqValuationLeOneIff hLogEqLogLeLog
    unfold InfinitePlaceFinitePlaceCondition_2
    intro a' b' ha' hb'
    refine (hSB F σ (Fin r) s N (2 ^ size (L + dimInProof A 1 + dimInProof A 2 + dimInProof A 4) * Real.log X)
      (J / (2 ^ (β + 1) * a ^ 2)) (𝒢'.z.val ∘ ξ) V matrixInProof_19 ((E * matrixInProof_2).submatrix I id) inlInr
      (mul_nonneg (pow_nonneg zero_le_two _) hLogNonneg)
      (div_nonneg hJ0Impl (mul_nonneg (pow_nonneg zero_le_two _) (sq_nonneg _))) hstrictImpl hI hcomp valuationWithZero_4
      a' b' ha' hb').trans ?_
    gcongr
    exact sqrtBound_3 (by have := hT.1; omega) hJ0Impl (Real.log_natCast_nonneg N) hInlInr rfl
      (mul_nonneg (pow_nonneg zero_le_two _) hLogNonneg) hkeyImpl

end Arithmetic.V.SharpForm
