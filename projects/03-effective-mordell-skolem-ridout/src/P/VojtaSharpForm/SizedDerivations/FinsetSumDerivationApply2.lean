module
public import P.VojtaSharpForm.SizedDerivations.ValueEqZero
public import P.VojtaSharpForm.SizedDerivations.LogHeightLeFinrank
public import P.VojtaSharpForm.SizedDerivations.CardLog
public import P.VojtaSharpForm.SizedDerivations.ElimLog

@[expose] public section

noncomputable section
namespace Arithmetic.V.SharpForm
open Matrix Height Arithmetic.V Arithmetic.V.EffectiveForm Arithmetic.V.UltrafilterLogDerivatives
open Fintype (card)

namespace LiftCondition_10
open SizedCommutatorApplyTheory

theorem dimBound_41 {a a' k L : ℕ} (ha : a ≤ a') (hk : k ≤ 10) (hL : 1 ≤ L) :
    L + 2 * dimInProof a k ≤ dimInProof a' 11 * L := by
  have h1 : dimInProof a k ≤ dimInProof a' 10 := dimBound_8 ha hk
  have h2 : dimInProof a' 11 = 1000 * (a' + 1) * dimInProof a' 10 := dimIdentity_5 a' 10
  have h3 : 1 ≤ dimInProof a' 10 := oneLeLog_3 a' 10
  have h4 : 3 * dimInProof a' 10 ≤ dimInProof a' 11 := by rw [h2]; nlinarith
  nlinarith

theorem dimBound_26 {a' L : ℕ} (hL : 1 ≤ L) : dimInProof a' 9 * (L + dimInProof a' 1) ≤ dimInProof a' 11 * L := by
  have h1 : dimInProof a' 9 * dimInProof a' 1 = dimInProof a' 10 := (dimIdentity_6 a' 9 1).symm
  have h2 : dimInProof a' 11 = 1000 * (a' + 1) * dimInProof a' 10 := dimIdentity_5 a' 10
  have h3 : dimInProof a' 9 ≤ dimInProof a' 10 := dimBound_2 a' (by norm_num)
  have h4 : 2 * dimInProof a' 10 ≤ dimInProof a' 11 := by rw [h2]; nlinarith [oneLeLog_3 a' 10]
  nlinarith

theorem clogLeExp {a' L : ℕ} (h1 : 1 ≤ a') (h : a' ≤ L) :
    a' ^ 2 * (a' + 2) * (2 * size (L + dimInProof a' 6) + 4 * a') ≤ 2 ^ size (dimInProof a' 11 * L) := by
  set P := L + dimInProof a' 6 with hPdef
  have hP2 : 2 ≤ P := by have := oneLeLog_3 a' 6; omega
  have hPL : P + 1 ≤ dimInProof a' 11 * L := by
    have := dimBound_41 (a := a') (k := 6) le_rfl (by norm_num) (by omega : 1 ≤ L)
    have := oneLeLog_3 a' 6
    omega
  set Q := 2 ^ P with hQEqAdd
  have hMapSubLeIdentity : 4 ≤ Q := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ P := Nat.pow_le_pow_right (by norm_num) hP2
  have hS : size P = 2 ^ Q := rfl
  have hPQ : P < Q := Nat.lt_two_pow_self
  have hAddLeS : Q < 2 ^ Q := Nat.lt_two_pow_self
  have haS : a' ≤ 2 ^ Q := by omega
  have hbound : a' ^ 2 * (a' + 2) * (2 * size P + 4 * a') ≤ 2 ^ 5 * (2 ^ Q) ^ 4 := by
    rw [hS]
    have hS1 : 1 ≤ 2 ^ Q := Nat.one_le_two_pow
    have e1 : a' ^ 2 ≤ (2 ^ Q) ^ 2 := Nat.pow_le_pow_left haS 2
    have e2 : a' + 2 ≤ 3 * 2 ^ Q := by omega
    have e3Impl : 2 * 2 ^ Q + 4 * a' ≤ 6 * 2 ^ Q := by omega
    calc a' ^ 2 * (a' + 2) * (2 * 2 ^ Q + 4 * a') ≤ (2 ^ Q) ^ 2 * (3 * 2 ^ Q) * (6 * 2 ^ Q) :=
          Nat.mul_le_mul (Nat.mul_le_mul e1 e2) e3Impl
      _ = 18 * (2 ^ Q) ^ 4 := by ring
      _ ≤ 2 ^ 5 * (2 ^ Q) ^ 4 := by norm_num; exact Nat.mul_le_mul_right _ (by norm_num)
  have hexpImpl : 4 * Q + 5 ≤ 2 ^ (2 * Q) := by
    have : Q + 1 ≤ 2 ^ Q := hAddLeS
    calc 4 * Q + 5 ≤ (Q + 1) ^ 2 := by nlinarith
      _ ≤ (2 ^ Q) ^ 2 := Nat.pow_le_pow_left this 2
      _ = 2 ^ (2 * Q) := by rw [← pow_mul, mul_comm]
  have hsize : 2 ^ (2 * Q) ≤ size (dimInProof a' 11 * L) := by
    have : size (P + 1) = 2 ^ (2 * Q) := by
      simp only [size, hQEqAdd, pow_succ]; ring_nf
    rw [← this]; exact sizeBound_2 hPL
  calc a' ^ 2 * (a' + 2) * (2 * size P + 4 * a') ≤ 2 ^ 5 * (2 ^ Q) ^ 4 := hbound
    _ = 2 ^ (4 * Q + 5) := by rw [← pow_mul, ← pow_add, mul_comm Q 4, add_comm]
    _ ≤ 2 ^ 2 ^ (2 * Q) := Nat.pow_le_pow_right (by norm_num) hexpImpl
    _ ≤ 2 ^ size (dimInProof a' 11 * L) := Nat.pow_le_pow_right (by norm_num) hsize

theorem logBound_610 (r a : ℕ) : 6 ≤ logInProof_15 r a := by
  have h3 : 3 ≤ 32 ^ (r + 2) * (Nat.log 2 a + 6) :=
    (by omega : 3 ≤ Nat.log 2 a + 6).trans (Nat.le_mul_of_pos_left _ (by positivity))
  calc 6 ≤ 2 ^ 3 := by norm_num
    _ ≤ logInProof_15 r a     := Nat.pow_le_pow_right (by norm_num) h3


variable {𝒢 : Germ ℚ}

theorem xNeZero_3 {K F : Type} [Field K] [Field F] (z : PointImpl K F) {x : K} (h : z.val x ≠ 0) :
    x ≠ 0 := by
  rintro rfl
  apply h
  unfold PointImpl.val
  simp only [z.A.zero_mem, dite_true]
  exact map_zero z.φ

theorem finset_sum_derivation_apply {K α : Type} [Field K] [CharZero K] (s : Finset α) (g : α → Derivation ℚ K K) (x : K) :
    (∑ b ∈ s, g b) x = ∑ b ∈ s, g b x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert b s hb ih => rw [Finset.sum_insert hb, Finset.sum_insert hb, Derivation.add_apply, ih]

theorem mvPolynomialEqZero_39 {K γ : Type} [Field K] [CharZero K] (D : Derivation ℚ K K) (y : γ → K)
    (hy : ∀ k, D (y k) = 0) (P : MvPolynomial γ ℤ) : D (MvPolynomial.aeval y P) = 0 := by
  induction P using MvPolynomial.induction_on with
  | C z => rw [MvPolynomial.aeval_C, eq_intCast (algebraMap ℤ K) z, D.map_intCast]
  | add p q hp hq => rw [map_add, map_add, hp, hq, add_zero]
  | mul_X p k hp => rw [map_mul, MvPolynomial.aeval_X, D.leibniz, hp, hy, smul_zero, smul_zero, add_zero]

theorem linearIndependentGtRow_5 (hR : CharZeroGermCondition) (hgateInProof : PrimeCharPCondition_4) {a X L : ℕ} {ι : Type} [Fintype ι]
    (f : ι → 𝒢.K) (hX : 2 ≤ X) (h2 : 𝒢.IntermediateFieldValMaskMaskData a X L 2) (h2' : 𝒢.IntermediateFieldValMaskMaskData a X (L + dimInProof a 2) 2)
    (hf : 𝒢.FieldIdentitySubmatrixCondition a X L f) (hD : LinearIndependent ℚ (𝒢.mvPolynomialIffEval 𝒢.D f).row) :
    LinearIndependent 𝒢.K (Matrix.of fun i l => 𝒢.D i (f l)).row := by
  have hreg : ∀ i l, 𝒢.CoeffEvalCondition X (L + dimInProof a 2) ((Matrix.of fun i l => 𝒢.D i (f l)) i l) := fun i l =>
    (hR ℚ 𝒢 a X L).2.2.2.2.2.1 (f l) (𝒢.D i) h2 (hf.2 l).1 (fun j => (lawsInProof hR 𝒢 hX).2 i j)
  have hrank := (hgateInProof ℚ 𝒢 a X (L + dimInProof a 2) h2').1 (Fin 𝒢.s) ι _ hf.1 hreg
  rw [linearIndependent_iff_card_eq_finrank_span] at hD ⊢
  rw [Set.finrank] at hD ⊢
  rw [← Matrix.rank_eq_finrank_span_row] at hD ⊢
  rw [← hrank]
  exact hD

theorem linearIndependentRow_3 (hR : CharZeroGermCondition) (hgateInProof : PrimeCharPCondition_4) (finrankInProof_22 : CharZeroGermCondition_2)
    (hC : CharZeroDerivationCondition_10) {a X L r n : ℕ} {ι β : Type} [Fintype ι] [Fintype β] [DecidableEq β]
    (f : ι → 𝒢.K) (v : Fin r → Derivation ℚ 𝒢.K 𝒢.K) (u : β → Derivation ℚ 𝒢.K 𝒢.K) (I : Fin r → ι)
    (y : Fin n → 𝒢.K) (hX : 2 ≤ X) (h2 : 𝒢.IntermediateFieldValMaskMaskData a X L 2) (h2' : 𝒢.IntermediateFieldValMaskMaskData a X (L + dimInProof a 2) 2)
    (h3 : 𝒢.IntermediateFieldValMaskMaskData a X L 3) (hf : 𝒢.FieldIdentitySubmatrixCondition a X L f) (hD : LinearIndependent ℚ (𝒢.mvPolynomialIffEval 𝒢.D f).row)
    (hb : 𝒢.AevalIdentityCondition_2 X L v u) (hr : r ≤ a) (hn : n ≤ a) (hjacImpl : matrixDet_2 v (f ∘ I) ≠ 0)
    (hy : ∀ k, 𝒢.CoeffEvalCondition X L (y k) ∧ ∀ i, v i (y k) = 0) (halg : MvPolynomialBoundedDegreeCondition_4 a y (f ∘ I) f) :
    LinearIndependent ℚ (𝒢.mvPolynomialIffEval u y).row := by
  have ht : 𝒢.FieldIdentitySubmatrixCondition a X L (f ∘ I) := ⟨by simpa using hr, fun k => hf.2 (I k)⟩
  have hvImpl : 𝒢.LeadInlCarrier X L v := arithmeticInProof_89 hb.1 Sum.inl Sum.inl_injective
  obtain ⟨P, hP⟩ := finrankInProof_22 ℚ 𝒢 a X L (Fin r) (f ∘ I) v h3 ht hvImpl hjacImpl
  dsimp only at hP
  have hSpanGtWithLp := hP.2.2.2.2.1
  have ht0Impl : ∀ k, f (I k) ≠ 0 := fun k => xNeZero_3 _ (ht.2 k).2
  have hSumIff_2 : ∀ i k, (∑ b, P i b • v b) (f (I k)) = 0 ↔ i ≠ k := by
    intro i k
    have := hSpanGtWithLp i k
    simp only [Function.comp_apply] at this
    rw [this]
    split_ifs with h <;> simp [h, ht0Impl]
  have hSumIdentity_60 : ∀ i k, (∑ b, P i b • v b) (y k) = 0 := by
    intro i k
    rw [finset_sum_derivation_apply]
    simp [(hy k).2]
  have hkill : ∀ d : Derivation ℚ 𝒢.K 𝒢.K, (∀ k, d (y k) = 0) → (∀ i, d (f (I i)) = 0) → d = 0 := by
    intro d hdy hdt
    have hdfImpl : ∀ l, d (f l) = 0 := by
      intro l
      obtain ⟨G, -, hG, oneLeExpExp⟩ := halg l
      exact valueEqZero_569 hC y (f ∘ I) (fun i => ∑ b, P i b • v b) hSumIff_2 hSumIdentity_60 G hG (f l) oneLeExpExp d hdy hdt
    have hzeroImpl := (Fintype.linearIndependent_iff.1 (linearIndependentGtRow_5 hR hgateInProof f hX h2 h2' hf hD))
      (fun i => d (𝒢.T i)) (by
        funext l
        have := congrArg (fun e : Derivation ℚ 𝒢.K 𝒢.K => e (f l)) ((hR ℚ 𝒢 0 0 0).2.2.1 d)
        simp only [finset_sum_derivation_apply, Derivation.smul_apply, smul_eq_mul, hdfImpl l] at this
        simp [Finset.sum_apply, Matrix.row, this])
    exact dEqZero hR 𝒢 d hzeroImpl
  have hN : LinearIndependent 𝒢.K (Matrix.of fun b k => u b (y k)).row := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hValueNonneg_46 : ∀ k, (∑ b, c b • u b) (y k) = 0 := by
      intro k
      have := congrFun hc k
      simpa [finset_sum_derivation_apply, Finset.sum_apply, Matrix.row] using this
    have hd := hkill ((∑ b, c b • u b) - ∑ i, ((∑ b, c b • u b) (f (I i)) / f (I i)) • ∑ b, P i b • v b)
      (fun k => by simp [hValueNonneg_46 k, hSumIdentity_60])
      (fun k => by
        have hk := fun i => hSpanGtWithLp i k
        simp only [Function.comp_apply] at hk
        rw [Derivation.sub_apply, finset_sum_derivation_apply Finset.univ
          (fun i => ((∑ b, c b • u b) (f (I i)) / f (I i)) • ∑ b, P i b • v b) (f (I k))]
        simp only [Derivation.smul_apply, smul_eq_mul, hk, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
          ite_true]
        rw [div_mul_cancel₀ _ (ht0Impl k), sub_self])
    have he := sub_eq_zero.1 hd
    have hA : ∑ b' : Fin r, (-∑ i : Fin r, ((∑ b, c b • u b) (f (I i)) / f (I i)) * P i b') • v b' =
        -∑ i : Fin r, ((∑ b, c b • u b) (f (I i)) / f (I i)) • ∑ b, P i b • v b := by
      simp only [neg_smul, Finset.sum_neg_distrib, Finset.sum_smul, Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm]
    have hsum : ∑ j, (Sum.elim (fun b' : Fin r => -∑ i : Fin r, ((∑ b, c b • u b) (f (I i)) / f (I i)) * P i b') c j) •
        Sum.elim v u j = 0 := by
      rw [Fintype.sum_sum_type]
      simp only [Sum.elim_inl, Sum.elim_inr]
      rw [hA, neg_add_eq_zero]
      exact he.symm
    have hCombIdentity := Fintype.linearIndependent_iff.1 hb.1.1 _ hsum
    intro b
    exact hCombIdentity (Sum.inr b)
  have hDimIdentity_10 : ∀ b k, 𝒢.CoeffEvalCondition X (L + dimInProof a 2) ((Matrix.of fun b k => u b (y k)) b k) := fun b k =>
    (hR ℚ 𝒢 a X L).2.2.2.2.2.1 (y k) (u b) h2 (hy k).1 (fun i => hb.1.2 (Sum.inr b) i)
  have hrank := (hgateInProof ℚ 𝒢 a X (L + dimInProof a 2) h2').1 β (Fin n) _ (by simpa using hn) hDimIdentity_10
  rw [linearIndependent_iff_card_eq_finrank_span] at hN ⊢
  rw [Set.finrank] at hN ⊢
  rw [← Matrix.rank_eq_finrank_span_row] at hN ⊢
  change _ = (Matrix.map (Matrix.of fun b k => u b (y k)) 𝒢.z.val).rank
  rw [hrank]
  exact hN

theorem oneLeJ {J T : ℝ} {X : ℕ} (hX : 2 ≤ X) (hT : 2 ≤ T) (hJImpl : T * Real.log X ≤ J) : 1 ≤ J := by
  have hLogEqLogLeLog : Real.log 2 ≤ Real.log X := Real.log_le_log (by norm_num) (by exact_mod_cast hX)
  have hLogIdentity_3 : (1 / 2 : ℝ) < Real.log 2 := by have := Real.log_two_gt_d9; linarith
  nlinarith

theorem hLePow_5 {g a J h s : ℝ} (hh : h ≤ g * Real.log 2 + 2 * g * s) (hs : s ≤ a * J) (hagImpl : a ≤ g)
    (hg : 1 ≤ g) (hJImpl : 1 ≤ J) : h ≤ 3 * g ^ 2 * J := by
  have hl2Impl : Real.log 2 ≤ 1 := by have := Real.log_two_lt_d9; linarith
  have h1 : g * Real.log 2 ≤ g ^ 2 * J := by nlinarith
  have h2 : 2 * g * s ≤ 2 * g ^ 2 * J := by
    have e1 : 2 * g * s ≤ 2 * g * (a * J) := mul_le_mul_of_nonneg_left hs (by linarith)
    have e2 : 2 * g * (a * J) ≤ 2 * g * (g * J) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hagImpl (by linarith)) (by linarith)
    have e3Impl : 2 * g * (g * J) = 2 * g ^ 2 * J := by ring
    linarith
  linarith

theorem addLeMul_10 {N g a' J : ℝ} (hN : N ≤ 2 * g) (hg : 6 ≤ g) (hPowBound_78 : g ^ 4 ≤ a') (hJImpl : 0 ≤ J) :
    N * (3 * g ^ 2 * J) ≤ a' * J := by
  have h1 : N * (3 * g ^ 2 * J) ≤ 2 * g * (3 * g ^ 2 * J) :=
    mul_le_mul_of_nonneg_right hN (by positivity)
  have h2 : 6 * g ^ 3 ≤ g ^ 4 := by
    have : 0 ≤ g ^ 3 := by positivity
    nlinarith
  have h3 : 2 * g * (3 * g ^ 2 * J) = 6 * g ^ 3 * J := by ring
  have h4 : 6 * g ^ 3 * J ≤ a' * J := mul_le_mul_of_nonneg_right (h2.trans hPowBound_78) hJImpl
  linarith

theorem powLeMin_3 {J k a' nβ S B : ℝ} (hk : 0 < k) (hka : k ≤ a') (filterInProof_54 : 0 ≤ nβ) (hβ : nβ ≤ a') (hS : -B ≤ S)
    (hB : 0 ≤ B) (hPowLeJ_5 : a' ^ 2 * B ≤ J) : J / a' ≤ 2 * J / k + nβ * S := by
  have ha' : 0 < a' := hk.trans_le hka
  have hJImpl : 0 ≤ J := le_trans (by positivity) hPowLeJ_5
  have h1 : nβ * (-B) ≤ nβ * S := mul_le_mul_of_nonneg_left hS filterInProof_54
  have h2 : -(a' * B) ≤ nβ * (-B) := by nlinarith
  have h3 : 2 * J / a' ≤ 2 * J / k := div_le_div_of_nonneg_left (by linarith) hk hka
  have h4 : a' * B ≤ J / a' := by
    rw [le_div_iff₀ ha']; nlinarith
  have h5 : 2 * J / a' = J / a' + J / a' := by ring
  linarith

theorem logLeJ_3 {a' : ℕ} {J lx placeValuationIdentity T : ℝ} (hLogLeLx : Real.log 2 ≤ lx) (ha' : 1 ≤ (a' : ℝ))
    (hT : (a' : ℝ) ^ 2 * (a' + 2) * (2 * placeValuationIdentity + 4 * a') ≤ T) (hJImpl : T * lx ≤ J) :
    (a' : ℝ) ^ 2 * ((a' + 2) * (2 * (placeValuationIdentity * lx) + 2 * Real.log (a' + 1))) ≤ J := by
  have hLogIdentity_3 : (1 / 2 : ℝ) < Real.log 2 := by have := Real.log_two_gt_d9; linarith
  have hLogEqLogNonneg_20 : 0 ≤ lx := by linarith
  have hLogLeAdd_3 : Real.log (a' + 1) ≤ 2 * a' * lx := by
    have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < a' + 1)
    nlinarith
  have hB : (a' + 2) * (2 * (placeValuationIdentity * lx) + 2 * Real.log (a' + 1)) ≤ (a' + 2) * (2 * placeValuationIdentity + 4 * a') * lx := by
    have : (0 : ℝ) ≤ a' + 2 := by positivity
    nlinarith
  calc (a' : ℝ) ^ 2 * ((a' + 2) * (2 * (placeValuationIdentity * lx) + 2 * Real.log (a' + 1)))
      ≤ (a' : ℝ) ^ 2 * ((a' + 2) * (2 * placeValuationIdentity + 4 * a') * lx) := mul_le_mul_of_nonneg_left hB (by positivity)
    _ = (a' : ℝ) ^ 2 * (a' + 2) * (2 * placeValuationIdentity + 4 * a') * lx := by ring
    _ ≤ T * lx := mul_le_mul_of_nonneg_right hT hLogEqLogNonneg_20
    _ ≤ J := hJImpl

theorem logNonneg_7 {M : ℕ} (hM : 1 ≤ M) (a' : ℕ) :
    0 ≤ ((a' : ℝ) + 2) * (2 * Real.log M + 2 * Real.log (a' + 1)) := by
  have h1 : 0 ≤ Real.log M := Real.log_nonneg (by exact_mod_cast hM)
  have h2 : 0 ≤ Real.log ((a' : ℝ) + 1) := Real.log_nonneg (by linarith [(Nat.cast_nonneg a' : (0 : ℝ) ≤ a')])
  positivity

end LiftCondition_10

theorem liftCondition_47 : LiftCondition_10 := by
  intro hP hB hR hgateInProof finrankInProof_22 hC hM hlength germInProof_20 𝒢 a a' k X L r J ι β _ _ _ f v u hk hka hsbImpl algebraMapInProof_156 hlength_3 halg hSphereMembership
  obtain ⟨hlev, hGerm_5, hb, -⟩ := hlength_3
  obtain ⟨I, n, y, hjacImpl, hna, hy, hyh, hIsAlgebraicEqBy⟩ := halg
  have hHbasis : 𝒢.s ≤ a' := algebraMapInProof_156.1
  have hHbasis_2 : a' ≤ L := algebraMapInProof_156.2.1
  have hL0Impl : 0 < L := algebraMapInProof_156.2.2.1
  have hX : 2 ≤ X := algebraMapInProof_156.2.2.2.1
  have hDimIdentity_6 := (hR ℚ 𝒢 a' X L).2.2.2.2.2.2 _ J algebraMapInProof_156
  have hCardEqFintypeCardLeFinrank : 𝒢.s ≤ card ι := by
    have := hGerm_5.fintype_card_le_finrank
    simpa [Module.finrank_fintype_fun_eq_card] using this
  have hsa : 𝒢.s ≤ a := hCardEqFintypeCardLeFinrank.trans hlev.1.1
  have hagImpl : a ≤ logInProof_15 r a := (hM.1 r r a a le_rfl le_rfl).2.2.1
  have hGcdEqLeOfDvd : 6 ≤ logInProof_15 r a := LiftCondition_10.logBound_610 r a
  have hg2 : logInProof_15 r a ^ 2 ≤ a' := (Nat.pow_le_pow_right (by omega) (by norm_num)).trans hsbImpl
  have hAddBound_25 : logInProof_15 r a ≤ a' := (Nat.le_self_pow (by norm_num) _).trans hsbImpl
  have h2g : 2 * logInProof_15 r a ≤ a' := by
    have : 2 * logInProof_15 r a ≤ logInProof_15 r a ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right _ (by omega)
    omega
  have hLeRflIdentity_4 : a ≤ a' := hagImpl.trans hAddBound_25
  have hSubNeAbsZero : 1 ≤ a' := by omega
  have hβ : card β ≤ a' := by have := hb.2; simp only [Fintype.card_fin] at this; omega
  have hr : r ≤ a := by have := hb.2; simp only [Fintype.card_fin] at this; omega
  have hR2Impl : 𝒢.IntermediateFieldValMaskMaskData a X L 2 := (hDimIdentity_6.2 a L 0 hsa (hLeRflIdentity_4.trans hHbasis_2) hL0Impl).2.1 2
    (by have := LiftCondition_10.dimBound_41 (k := 2) hLeRflIdentity_4 (by norm_num) hL0Impl; omega)
  have hDepthEqBy_2 : 𝒢.IntermediateFieldValMaskMaskData a X (L + dimInProof a 2) 2 := (hDimIdentity_6.2 a (L + dimInProof a 2) 0 hsa (by omega) (by omega)).2.1 2
    (by have := LiftCondition_10.dimBound_41 (k := 2) hLeRflIdentity_4 (by norm_num) hL0Impl; omega)
  have hR3 : 𝒢.IntermediateFieldValMaskMaskData a X L 3 := (hDimIdentity_6.2 a L 0 hsa (hLeRflIdentity_4.trans hHbasis_2) hL0Impl).2.1 3
    (by have := LiftCondition_10.dimBound_41 (k := 3) hLeRflIdentity_4 (by norm_num) hL0Impl; omega)
  have hDimEqAdd : 𝒢.IntermediateFieldValMaskMaskData a' X L 6 := (hDimIdentity_6.2 a' L 0 hHbasis hHbasis_2 hL0Impl).2.1 6
    (by have := LiftCondition_10.dimBound_41 (k := 6) (le_refl a') (by norm_num) hL0Impl; omega)
  have hrows := LiftCondition_10.linearIndependentRow_3 hR hgateInProof finrankInProof_22 hC f v u I y hX hR2Impl hDepthEqBy_2 hR3 hlev.1 hGerm_5 hb hr hna
    hjacImpl hy hIsAlgebraicEqBy
  obtain ⟨N, τ, hCardinalIdentity_2⟩ := hlength ℚ 𝒢 a a' X L r ι (Fin n) β f y I v u hg2 hsa hDimEqAdd hlev.1 hb (by simpa using hna)
    (fun k => ⟨(hy k).1, _, rfl⟩) (fun k => ⟨_, rfl⟩) (fun i k => (hy k).2 i) hjacImpl hrows hIsAlgebraicEqBy
  dsimp only at hCardinalIdentity_2
  obtain ⟨hτ, hunits, hHunitsHlifts, hlifts⟩ := hCardinalIdentity_2
  have hM1 : 1 ≤ X ^ size (L + dimInProof a' 6) := Nat.one_le_pow _ _ (by omega)
  have hLiftConditionIdentity := LiftCondition_10.cardLog_3 (𝒢.z.val ∘ f)
    (𝒢.z.val ∘ fun l => MvPolynomial.aeval y (τ l)) (𝒢.mvPolynomialIffEval v f) (𝒢.mvPolynomialIffEval u f)
    (𝒢.mvPolynomialIffEval u fun l => MvPolynomial.aeval y (τ l)) (2 * J / k) (LiftCondition_10.elimLog a' (X ^ size (L + dimInProof a' 6)))
    (LiftCondition_10.elimLogNeZero a' _ hM1) (LiftCondition_10.supportGtElimLog a' _)
    (fun w c hc => LiftCondition_10.existsCoeffConditionElimLog hP hB hM1 f _ v u (fun l => (hlev.1.2 l).2)
      (fun l => (hunits.2 l).2) hlifts w c hc) hSphereMembership
  have hJ1 : 1 ≤ J := by
    refine LiftCondition_10.oneLeJ hX ?_ hDimIdentity_6.1
    have : 2 ≤ 2 ^ size (dimInProof a' 11 * L) :=
      Nat.le_self_pow (by have := SizedCommutatorApplyTheory.sizeBound_4 (dimInProof a' 11 * L); omega) 2
    exact_mod_cast this
  have carrierInProof_15 : ∑ l, logHeight₁ (𝒢.z.val (MvPolynomial.aeval y (τ l))) ≤ a' * J := by
    have hyA : ∀ k, y k ∈ 𝒢.z.A := fun k => (hy k).1.1
    have honeImpl : ∀ l, logHeight₁ (𝒢.z.val (MvPolynomial.aeval y (τ l))) ≤ 3 * (logInProof_15 r a : ℝ) ^ 2 * J := by
      intro l
      rw [(LiftCondition_10.mvPolynomialIdentity_3 𝒢.z y hyA (τ l)).2]
      exact LiftCondition_10.hLePow_5 (LiftCondition_10.logHeightLeFinrank_7 (hτ l) _) hyh (by exact_mod_cast hagImpl)
        (by exact_mod_cast (by omega : 1 ≤ logInProof_15 r a)) hJ1
    calc ∑ l, logHeight₁ (𝒢.z.val (MvPolynomial.aeval y (τ l)))
        ≤ ∑ _l : Fin N, 3 * (logInProof_15 r a : ℝ) ^ 2 * J := Finset.sum_le_sum fun l _ => honeImpl l
      _ = N * (3 * (logInProof_15 r a : ℝ) ^ 2 * J) := by simp
      _ ≤ a' * J := LiftCondition_10.addLeMul_10 (by exact_mod_cast (by simpa using hunits.1 : N ≤ 2 * logInProof_15 r a))
          (by exact_mod_cast hGcdEqLeOfDvd) (by exact_mod_cast hsbImpl) (by linarith only [hJ1])
  have hgate := germInProof_20 𝒢 a' X (L + dimInProof a' 1) J (Fin N) (Fin r) β (fun l => MvPolynomial.aeval y (τ l)) v u
    (by omega) ((hDimIdentity_6.2 a' (L + dimInProof a' 1) _ hHbasis (by omega) (by omega)).1 (LiftCondition_10.dimBound_26 hL0Impl))
    ⟨SizedCommutatorApplyTheory.lenInProof_2 (by omega) h2g le_rfl le_rfl hunits, carrierInProof_15⟩
    ⟨SizedCommutatorApplyTheory.sizedInProof_5 (by omega) le_rfl (by omega) hb.1, hb.2⟩
    (fun i l => LiftCondition_10.mvPolynomialEqZero_39 (v i) y (fun k => (hy k).2 i) (τ l)) hHunitsHlifts
  apply hgate
  refine LiftCondition_10.germInProof_3 ?_ hLiftConditionIdentity
  have hPowLeJ_5 := LiftCondition_10.logLeJ_3 (a' := a') (J := J) (lx := Real.log X) (placeValuationIdentity := size (L + dimInProof a' 6))
    (T := ((2 ^ size (dimInProof a' 11 * L) : ℕ) : ℝ)) (Real.log_le_log (by norm_num) (by exact_mod_cast hX))
    (by exact_mod_cast hSubNeAbsZero) (by exact_mod_cast LiftCondition_10.clogLeExp hSubNeAbsZero hHbasis_2) hDimIdentity_6.1
  have hMeasureLeAdd : Real.log ((X ^ size (L + dimInProof a' 6) : ℕ) : ℝ) = size (L + dimInProof a' 6) * Real.log X := by
    rw [Nat.cast_pow, Real.log_pow]
  rw [← hMeasureLeAdd] at hPowLeJ_5
  have hB0 := LiftCondition_10.logNonneg_7 hM1 a'
  exact LiftCondition_10.powLeMin_3 (by exact_mod_cast hk) (by exact_mod_cast hka.trans hLeRflIdentity_4) (Nat.cast_nonneg _)
    (by exact_mod_cast hβ) (LiftCondition_10.logBound_344 a' _ hM1) hB0 hPowLeJ_5

end Arithmetic.V.SharpForm
