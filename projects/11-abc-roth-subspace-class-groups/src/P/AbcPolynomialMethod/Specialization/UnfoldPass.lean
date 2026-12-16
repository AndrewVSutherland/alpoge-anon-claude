import P.AbcPolynomialMethod.Specialization.MaxFieldWideLeafData
import P.AbcPolynomialMethod.TowerConstants.DepthSuccLeSucc
import P.AbcPolynomialMethod.SubspaceTheoremEstimates.BlockSizePowTwo

namespace ExplicitBounds.NumberFieldAbc.GrowthSteps
open Arithmetic

section ContainsSpecialLinearTopCondition
variable {X x z a b : ℕ}

private theorem mulLePow_30 (h : x ≤ X ^ a) (h' : z ≤ X ^ b) : x * z ≤ X ^ (a + b) :=
  (Nat.mul_le_mul h h').trans_eq (pow_add X a b).symm

private theorem powBoundInProof_154 (h : x ≤ X ^ a) (k : ℕ) : x ^ k ≤ X ^ (a * k) :=
  (Nat.pow_le_pow_left h k).trans_eq (pow_mul X a k).symm

private theorem xLePow_15 (hX : 2 ≤ X) (h : x ≤ X ^ a) (hab : a ≤ b) : x ≤ X ^ b :=
  h.trans (Nat.pow_le_pow_right (by omega) hab)

private theorem addLePow_65 (hX : 2 ≤ X) (h : x ≤ X ^ a) (h' : z ≤ X ^ b) (hab : b ≤ a) :
    x + z ≤ X ^ (a + 1) := by
  have h₁ := xLePow_15 hX h' hab
  have h₂ : 2 * X ^ a ≤ X ^ (a + 1) := by
    rw [pow_succ, mul_comm]
    exact Nat.mul_le_mul_left _ hX
  omega

private theorem addLePow_73 (hX : 2 ≤ X) (h : x ≤ X ^ a) : x + 1 ≤ X ^ (a + 1) :=
  addLePow_65 hX h (b := 0) (by simp) (Nat.zero_le a)

private theorem xLePow_9 (hX : 2 ≤ X) (h : x ≤ 2 ^ a) : x ≤ X ^ a :=
  h.trans (Nat.pow_le_pow_left hX a)

end ContainsSpecialLinearTopCondition

private theorem blockSizeLePow_3 (k : ℕ) : DiscrNeZeroZsmulEqMulTheory.explicitBounds_14 k ≤ (k + 2) ^ 23 := by
  have hX : 2 ≤ k + 2 := by omega
  have h₁ : k + 1 ≤ (k + 2) ^ 1 := by simp
  have h₂ : k + 2 ≤ (k + 2) ^ 1 := by simp
  have hR : DiscrNeZeroZsmulEqMulTheory.explicitBounds_45 k k ≤ (k + 2) ^ 14 := by
    unfold DiscrNeZeroZsmulEqMulTheory.explicitBounds_45
    exact xLePow_15 hX (mulLePow_30 (mulLePow_30
      (xLePow_9 hX (show 128 ≤ 2 ^ 7 by norm_num)) (powBoundInProof_154 h₂ 2))
      (powBoundInProof_154 h₂ 5))
      (by norm_num)
  have hN : DiscrNeZeroZsmulEqMulTheory.explicitBounds_50 k ≤ (k + 2) ^ 9 := by
    unfold DiscrNeZeroZsmulEqMulTheory.explicitBounds_50
    exact xLePow_15 hX (mulLePow_30 (xLePow_9 hX (show 16 ≤ 2 ^ 4 by norm_num))
      (powBoundInProof_154 h₂ 5)) (by norm_num)
  have hT : DiscrNeZeroZsmulEqMulTheory.explicitBounds_13 k ≤ (k + 2) ^ 7 := by
    unfold DiscrNeZeroZsmulEqMulTheory.explicitBounds_13
    exact xLePow_15 hX (mulLePow_30 (xLePow_9 hX (show 16 ≤ 2 ^ 4 by norm_num))
      (powBoundInProof_154 h₁ 3)) (by norm_num)
  have hS : DiscrNeZeroZsmulEqMulTheory.explicitBounds_45 k k + DiscrNeZeroZsmulEqMulTheory.explicitBounds_50 k +
      DiscrNeZeroZsmulEqMulTheory.explicitBounds_13 k ≤ (k + 2) ^ 16 :=
    addLePow_65 hX (addLePow_65 hX hR hN (by norm_num)) hT (by norm_num)
  unfold DiscrNeZeroZsmulEqMulTheory.explicitBounds_14
  exact xLePow_15 hX (mulLePow_30 (mulLePow_30
    (xLePow_9 hX (show 32 ≤ 2 ^ 5 by norm_num)) (powBoundInProof_154 h₁ 2)) hS) (by norm_num)

private theorem powLeMul_38 {b v : ℕ} (hvImpl : 2 ≤ v) (hb : b ≤ 30 * v ^ 5) :
    AbcPolynomialMethod.sqrtLog b ^ 2 ≤ 85 * v := by
  have h₁ : v ^ 5 ≤ 2 ^ (v * 5) :=
    (Nat.pow_le_pow_left Nat.lt_two_pow_self.le 5).trans_eq (pow_mul 2 v 5).symm
  have h₂ : 6 * b ≤ 2 ^ (8 + v * 5) := by
    rw [pow_add]
    have : 6 * b ≤ 256 * v ^ 5 := by omega
    exact this.trans (Nat.mul_le_mul_left _ h₁)
  have := AbcPolynomialMethod.powLeAdd_6 h₂
  omega

private theorem powBoundInProof_936 {X v c n E : ℕ} (hvImpl : 2 ≤ v) (hvX : v ≤ X)
    (hc : c ≤ 30 * v ^ 4) (hn : n ≤ v) (hE : E ≤ X ^ (3136 * v)) :
    AbcPolynomialMethod.logSqrtLog c n E ≤ X ^ (400000 * v ^ 8) := by
  have hX : 2 ≤ X := hvImpl.trans hvX
  have hcnImpl : c * n ≤ 30 * v ^ 5 :=
    (Nat.mul_le_mul hc hn).trans_eq (by ring)
  have hd := powLeMul_38 hvImpl hcnImpl
  have hl : Nat.log 2 n + 2 ≤ 2 * v := by have := Nat.log_le_self 2 n; omega
  have e₁ : c * (Nat.log 2 n + 2) * n ^ 2 * AbcPolynomialMethod.sqrtLog (c * n) ^ 2 ≤ 5100 * v ^ 8 :=
    (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hc hl) (Nat.pow_le_pow_left hn 2)) hd).trans_eq
      (by ring)
  have hvX' : v ≤ X ^ 1 := by simpa using hvX
  have hNLeX : n ≤ X ^ 1 := by simpa using hn.trans hvX
  have h₁ : 4 * 2 ^ (c * (Nat.log 2 n + 2) * n ^ 2 * AbcPolynomialMethod.sqrtLog (c * n) ^ 2) ≤
      X ^ (2 + 5100 * v ^ 8) :=
    mulLePow_30 (xLePow_9 hX (show 4 ≤ 2 ^ 2 by norm_num))
      (xLePow_9 hX (Nat.pow_le_pow_right two_pos e₁))
  have hd' : AbcPolynomialMethod.sqrtLog (c * n) ^ 2 ≤ X ^ (7 + 1) :=
    hd.trans (mulLePow_30 (xLePow_9 hX (show 85 ≤ 2 ^ 7 by norm_num)) hvX')
  have hPowEqInvMulCancel_2 : v ^ 5 ≤ X ^ (1 * 5) := powBoundInProof_154 hvX' 5
  have hFormIdentity : c * n ≤ X ^ (5 + 1 * 5) :=
    hcnImpl.trans (mulLePow_30 (xLePow_9 hX (show 30 ≤ 2 ^ 5 by norm_num)) hPowEqInvMulCancel_2)
  have h₂ : 128 * n ^ 3 * AbcPolynomialMethod.sqrtLog (c * n) ^ 2 * (c * n) ^ 4 * E ^ 4 ≤
      X ^ (12600 * v) :=
    xLePow_15 hX (mulLePow_30 (mulLePow_30 (mulLePow_30 (mulLePow_30
      (xLePow_9 hX (show 128 ≤ 2 ^ 7 by norm_num)) (powBoundInProof_154 hNLeX 3)) hd')
      (powBoundInProof_154 hFormIdentity 4)) (powBoundInProof_154 hE 4)) (by omega)
  have e₂ : 12600 * v * (c * n) ≤ 378000 * v ^ 6 :=
    (Nat.mul_le_mul_left _ hcnImpl).trans_eq (by ring)
  have h₃ := xLePow_15 hX (powBoundInProof_154 h₂ (c * n)) e₂
  have hPowEqPowLePowRight_116 : v ^ 6 ≤ v ^ 8 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have hPowEqOneLePow_6 : 1 ≤ v ^ 8 := Nat.one_le_pow _ _ (by omega)
  unfold AbcPolynomialMethod.logSqrtLog
  exact xLePow_15 hX (mulLePow_30 h₁ h₃) (by omega)

private theorem powBoundInProof_845 {X v n m : ℕ} (hvImpl : 2 ≤ v) (hvX : v ≤ X) (hn : n ≤ v)
    (hm : m ≤ X ^ (1000000 * v ^ 8)) :
    AbcPolynomialMethod.arithmeticInProof_7 n m ≤ X ^ (816200000000000 * v ^ 9) := by
  have hX : 2 ≤ X := hvImpl.trans hvX
  have hPowEqPowLePowRight_77 : v ^ 2 ≤ v ^ 8 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have hPowEqOneLePow_6 : 1 ≤ v ^ 8 := Nat.one_le_pow _ _ (by omega)
  have hn2 : n ^ 2 ≤ v ^ 2 := Nat.pow_le_pow_left hn 2
  have h₁ : (100 * m ^ 3) ^ 200 * 3 ^ (100 * n ^ 2) ≤ X ^ (700000000 * v ^ 8) :=
    xLePow_15 hX (mulLePow_30 (powBoundInProof_154 (mulLePow_30
      (xLePow_9 hX (show 100 ≤ 2 ^ 7 by norm_num)) (powBoundInProof_154 hm 3)) 200)
      (powBoundInProof_154 (xLePow_9 hX (show 3 ≤ 2 ^ 2 by norm_num)) _)) (by omega)
  have ho : E.WidthExponentTheory.maxInProof_5 n * 530 ≤ 1166000 * v := by
    unfold E.WidthExponentTheory.maxInProof_5 maxInProof_18
    omega
  have e : 700000000 * v ^ 8 * (E.WidthExponentTheory.maxInProof_5 n * 530) ≤ 816200000000000 * v ^ 9 :=
    (Nat.mul_le_mul_left _ ho).trans_eq (by ring)
  unfold AbcPolynomialMethod.arithmeticInProof_7
  exact xLePow_15 hX (powBoundInProof_154 h₁ _) e

private theorem blockSizeLePow_2 {y s n k : ℕ} (hs : s ≤ y) (hn : n ≤ y) (hyk : y ≤ k) :
    (AbcPolynomialMethod.towerConstantsSize AbcPolynomialMethod.arithmeticInProof_7 (y ^ 2 + 1) s n (DiscrNeZeroZsmulEqMulTheory.explicitBounds_14
        k) + 1) * DiscrNeZeroZsmulEqMulTheory.explicitBounds_14 k ≤
      (k + 2) ^ (y + 2) ^ 100 := by
  set X := k + 2 with hAlgebraMapEqEval
  set v := y + 2 with hvdef
  have hX : 2 ≤ X := by omega
  have hvImpl : 2 ≤ v := by omega
  have hvX : v ≤ X := by omega
  have hK := blockSizeLePow_3 k
  rw [← hAlgebraMapEqEval] at hK
  have hValuationEqOne_2 : v ≤ v ^ 6 := Nat.le_self_pow (by norm_num) v
  have hPowEqPowLePowRight_91 : v ^ 6 ≤ v ^ 9 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have hPowEqPowLePowRight_116 : v ^ 6 ≤ v ^ 8 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have hPowEqOneLePow_6 : 1 ≤ v ^ 8 := Nat.one_le_pow _ _ (by omega)
  have hPowEqPowLePowRight_89 : v ^ 8 ≤ v ^ 9 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have hPowEqOneLePow_12 : 1 ≤ v ^ 9 := Nat.one_le_pow _ _ (by omega)
  have hA : (4 * s + 2) * (y ^ 2 + 1) ≤ 6 * v ^ 3 :=
    (Nat.mul_le_mul (show 4 * s + 2 ≤ 6 * v by omega)
      (show y ^ 2 + 1 ≤ v ^ 2 by nlinarith)).trans_eq
      (by ring)
  have hc : (2 * s + 3) * ((4 * s + 2) * (y ^ 2 + 1)) ≤ 30 * v ^ 4 :=
    (Nat.mul_le_mul (show 2 * s + 3 ≤ 5 * v by omega) hA).trans_eq (by ring)
  have hk₁ : 1000 * DiscrNeZeroZsmulEqMulTheory.explicitBounds_14 k ^ 8 ≤ X ^ (10 + 23 * 8) :=
    mulLePow_30 (xLePow_9 hX (show 1000 ≤ 2 ^ 10 by norm_num)) (powBoundInProof_154 hK 8)
  have hY : 2 * (1000 * DiscrNeZeroZsmulEqMulTheory.explicitBounds_14 k ^ 8) + 2 ≤ X ^ 196 :=
    xLePow_15 hX (addLePow_65 hX (mulLePow_30 (show 2 ≤ X ^ 1 by simpa using hX) hk₁)
      (show 2 ≤ X ^ 1 by simpa using hX) (by norm_num)) (by norm_num)
  set k₁ := 1000 * DiscrNeZeroZsmulEqMulTheory.explicitBounds_14 k ^ 8 with blockSizeInProof_14
  set a₁ := (4 * s + 2) * (y ^ 2 + 1) with passInProof_2
  have eT : 196 * ((4 * s + 14) * ((2 * s + 3) * a₁ * n) + 10 * (s + 2)) ≤ 109760 * v ^ 6 := by
    have : (4 * s + 14) * ((2 * s + 3) * a₁ * n) ≤ 540 * v ^ 6 :=
      (Nat.mul_le_mul (show 4 * s + 14 ≤ 18 * v by omega) (Nat.mul_le_mul (Nat.mul_le_mul
        (show 2 * s + 3 ≤ 5 * v by omega) hA) (show n ≤ v by omega))).trans_eq (by ring)
    omega
  have hT : RationalAbc.towerConstantsSize_2 a₁ s n k₁ ≤ X ^ (109760 * v ^
      6) := by
    unfold RationalAbc.towerConstantsSize_2
    exact xLePow_15 hX (powBoundInProof_154 hY _) eT
  have hE : AbcPolynomialMethod.arithmeticInProof_27 s k₁ ≤ X ^ (3136 * v) := by
    unfold AbcPolynomialMethod.arithmeticInProof_27
    exact xLePow_15 hX (powBoundInProof_154 hY _) (by omega)
  have hD := powBoundInProof_936 (n := n) hvImpl hvX hc (by omega) hE
  have hm : (RationalAbc.towerConstantsSize_2 a₁ s n k₁ + 1) *
      AbcPolynomialMethod.logSqrtLog ((2 * s + 3) * a₁) n (AbcPolynomialMethod.arithmeticInProof_27 s k₁) ^ 2 ≤
      X ^ (1000000 * v ^ 8) :=
    xLePow_15 hX (mulLePow_30 (addLePow_73 hX hT) (powBoundInProof_154 hD 2)) (by omega)
  have hL := powBoundInProof_845 (n := n) hvImpl hvX (by omega) hm
  have hloc : AbcPolynomialMethod.towerConstantsSize_3 (AbcPolynomialMethod.constantFamilyComparisonConstant_2 AbcPolynomialMethod.arithmeticInProof_7) a₁ s n k₁ ≤
      X ^ (817000000000000 * v ^ 9) := by
    unfold AbcPolynomialMethod.towerConstantsSize_3 AbcPolynomialMethod.constantFamilyComparisonConstant_2
    exact xLePow_15 hX (mulLePow_30 (addLePow_73 hX hL) hT) (by omega)
  have hB : AbcPolynomialMethod.towerConstantsSize AbcPolynomialMethod.arithmeticInProof_7 (y ^ 2 + 1) s n
      (DiscrNeZeroZsmulEqMulTheory.explicitBounds_14 k) ≤
      X ^ (1636000000000000 * v ^ 9) := by
    change (10 ^ 4 * DiscrNeZeroZsmulEqMulTheory.explicitBounds_14 k ^ 8 *
      (AbcPolynomialMethod.towerConstantsSize_3 (AbcPolynomialMethod.constantFamilyComparisonConstant_2 AbcPolynomialMethod.arithmeticInProof_7) a₁ s n k₁ + 1)) ^ 2 ≤ _
    exact xLePow_15 hX (powBoundInProof_154 (mulLePow_30 (mulLePow_30
      (xLePow_9 hX (show 10 ^ 4 ≤ 2 ^ 14 by norm_num)) (powBoundInProof_154 hK 8))
      (addLePow_73 hX hloc)) 2) (by omega)
  have hfin : 2 ^ 51 * v ^ 9 ≤ v ^ 100 :=
    calc 2 ^ 51 * v ^ 9 ≤ v ^ 91 * v ^ 9 := Nat.mul_le_mul_right _
          ((Nat.pow_le_pow_left hvImpl 51).trans (Nat.pow_le_pow_right (by omega) (by norm_num)))
      _ = v ^ 100 := by ring
  norm_num at hfin
  exact xLePow_15 hX (mulLePow_30 (addLePow_73 hX hB) hK) (by omega)

private theorem bBound_9 {a : ℕ} {G : ℕ → ℕ} (hG : MonotoneCondition a G) (b : ℕ) : b ≤ G b := by
  have h : b ≤ arithmeticInProof a b := by
    unfold arithmeticInProof
    exact (show b ≤ a + b + 2 by omega).trans (Nat.le_self_pow (by positivity) _)
  exact h.trans (hG.2 b)

private theorem bLePow_5 {G : ℕ → ℕ} (h : ∀ b, b ≤ G b) : ∀ m b, b ≤ G^[m] b
  | 0, _ => le_rfl
  | m + 1, b => by
    rw [Function.iterate_succ_apply']
    exact (bLePow_5 h m b).trans (h _)

private theorem powBoundInProof_96 {a : ℕ} {G G' : ℕ → ℕ} (h : MatrixTranslateIsSymmPhaseCases a G G') (y : ℕ) :
    (y + 2) ^ 100 ≤ G' y := by
  have h₁ : (y + 2) ^ 100 ≤ arithmeticInProof a y := by
    unfold arithmeticInProof
    exact (Nat.pow_le_pow_left (show y + 2 ≤ a + y + 2 by omega) 100).trans
      (Nat.pow_le_pow_right (by omega)
        (le_trans (by norm_num) (Nat.pow_le_pow_left (show 10 ≤ a + 10 by omega) 2)))
  have h₂ : G y ≤ G^[9] y := by
    rw [Function.iterate_succ_apply]
    exact bLePow_5 (bBound_9 h.1) 8 _
  exact h₁.trans ((h.1.2 y).trans (h₂.trans (h.2 y)))

private theorem powLeBlockSize_2 {y k : ℕ} (hyk : y ≤ k) : y ^ 2 + 1 ≤
    DiscrNeZeroZsmulEqMulTheory.explicitBounds_14 k := by
  have hS : 1 ≤ DiscrNeZeroZsmulEqMulTheory.explicitBounds_45 k k + DiscrNeZeroZsmulEqMulTheory.explicitBounds_50 k +
      DiscrNeZeroZsmulEqMulTheory.explicitBounds_13 k := by
    have : 0 < DiscrNeZeroZsmulEqMulTheory.explicitBounds_13 k :=
        by unfold DiscrNeZeroZsmulEqMulTheory.explicitBounds_13; positivity
    omega
  have h : (k + 1) ^ 2 ≤ DiscrNeZeroZsmulEqMulTheory.explicitBounds_14 k := by
    unfold DiscrNeZeroZsmulEqMulTheory.explicitBounds_14
    calc (k + 1) ^ 2 = 1 * (k + 1) ^ 2 * 1 := by ring
      _ ≤ 32 * (k + 1) ^ 2 * (DiscrNeZeroZsmulEqMulTheory.explicitBounds_45     k k +
          DiscrNeZeroZsmulEqMulTheory.explicitBounds_50 k + DiscrNeZeroZsmulEqMulTheory.explicitBounds_13     k) := by
            gcongr; omega
  exact le_trans (by nlinarith) h

theorem unfoldPass : CardConditionArithmeticCondition := by
  unfold CardConditionArithmeticCondition IntermediateFieldSubmoduleMatrixData CardCondition_18
  intro iteratedPreimageIsPullback pass a G G' step d ι κ _ _ n s y k hy hyk hn
  have hι : Fintype.card ι ≤ y := by omega
  have hκ : Fintype.card κ ≤ y := by omega
  have hd : d ≤ y := by omega
  have hny : n ≤ y := by omega
  have hs : s ≤ y := by omega
  have hKBound : k ≤ DiscrNeZeroZsmulEqMulTheory.explicitBounds_14 k := (Nat.le_self_pow
      (by norm_num) k).trans (DiscrNeZeroZsmulEqMulTheory.powBoundInProof_260 k)
  have hA := powLeBlockSize_2 hyk
  have hprodImpl : ∀ {α : Type} [Fintype α], Fintype.card α ≤ y →
      Fintype.card (α × Fin d) ≤ y ^ 2 + 1 := fun {α} _ h => by
    rw [Fintype.card_prod, Fintype.card_fin]
    nlinarith [Nat.mul_le_mul h hd]
  have hC := iteratedPreimageIsPullback (ι × Fin d) (κ × Fin d) Unit n s (y ^ 2 + 1)
      (DiscrNeZeroZsmulEqMulTheory.explicitBounds_14 k) (hprodImpl hι) (hprodImpl hκ)
    (by rw [Fintype.card_unit]; omega) (by omega) hA hn (hny.trans (hyk.trans hKBound))
    (hs.trans (hyk.trans hKBound))
  have hO := pass.2 d ι κ n s k _ _ (hι.trans hyk) (hκ.trans hyk) (hd.trans hyk) hn (hny.trans hyk)
    (hs.trans hyk) hC
  have hB := (blockSizeLePow_2 hs hny hyk).trans
    (Nat.pow_le_pow_right (by omega) (powBoundInProof_96 step y))
  have pos : 0 < DiscrNeZeroZsmulEqMulTheory.explicitBounds_14 k := by
    unfold DiscrNeZeroZsmulEqMulTheory.explicitBounds_14 DiscrNeZeroZsmulEqMulTheory.explicitBounds_50
    positivity
  exact SubspaceTheorem.hJHQ hO
    ((Nat.le_succ _).trans ((Nat.le_mul_of_pos_right _ pos).trans hB)) hB

end ExplicitBounds.NumberFieldAbc.GrowthSteps
