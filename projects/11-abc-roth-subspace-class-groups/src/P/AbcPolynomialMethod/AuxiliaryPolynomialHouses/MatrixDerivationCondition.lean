import P.AbcPolynomialMethod.AuxiliaryPolynomialHouses.Kappa2
import P.AbcPolynomialMethod.SubspaceTheoremEstimates.LeSelfPowMulLeMulLeft
import P.AbcPolynomialMethod.TowerConstants.LamIdentityMulComm
import P.AbcPolynomialMethod.TowerConstants.Below

namespace ExplicitBounds.SubspaceTheorem.WittAuxiliaryPolynomial
open Arithmetic Arithmetic.Roth Arithmetic.Roth.Subspace
open AbcPolynomialMethod E.LamIdentityAbcStatementCondition

section ContainsSpecialLinearTopCondition
variable {x y a b : ℕ}
private theorem eNNRealBound_2 (h : x ≤ 2 ^ a) (h' : y ≤ 2 ^ b) : x * y ≤ 2 ^ (a + b) :=
  (Nat.mul_le_mul h h').trans_eq (pow_add 2 a b).symm
private theorem powBoundInProof_45 (h : x ≤ 2 ^ a) (k : ℕ) : x ^ k ≤ 2 ^ (a * k) :=
  (Nat.pow_le_pow_left h k).trans_eq (pow_mul 2 a k).symm
private theorem xLePow_3 (h : x ≤ 2 ^ a) (hab : a ≤ b) : x ≤ 2 ^ b :=
  h.trans (Nat.pow_le_pow_right two_pos hab)
private theorem eNNRealBound (h : x ≤ 2 ^ a) (h' : y ≤ 2 ^ b) (hab : b ≤ a) : x + y ≤ 2 ^ (a + 1) := by
  have := xLePow_3 h' hab
  rw [pow_succ]
  omega
private theorem addLePow_9 (h : x ≤ 2 ^ a) : x + 1 ≤ 2 ^ (a + 1) :=
  eNNRealBound h (b := 0) le_rfl (Nat.zero_le a)
private theorem logBound_12 (h : x ≤ 2 ^ a) (h' : y ≤ 2 ^ b) : x + y ≤ 2 ^ (a + b + 1) :=
  eNNRealBound (xLePow_3 h (Nat.le_add_right a b)) h' (Nat.le_add_left b a)
end ContainsSpecialLinearTopCondition

private theorem indicatorIdentity_4 (x : ℕ) : x ≤ 2 ^ x := Nat.lt_two_pow_self.le

def logMax_3 (N q d t u : ℕ) : ℕ :=
  3 * (Nat.log 2 (kappa9 N q t) + Nat.log 2 (q + 1) + Nat.log 2 (d + 1) + Nat.log 2 (u + 1)) + 64

def algebraicNumbers_13 (N q : ℕ) : ℕ := 2 ^ (Nat.log 2 (N ^ 2 * (q + 1)) / 3 + 1)

def cNePolynomial (N q d t u : ℕ) : ℕ := 1024 * (logMax_3 N q d t u * (d + 1)) * algebraicNumbers_13 N q

def explicitBounds_88 (N q d t u : ℕ) : ℕ := 2 ^ 86 * (cNePolynomial N q d t u ^ 7 * (explicitBounds_10 N q t + 1) ^ 3)

structure MatrixDerivationCondition (N q d t u z : ℕ) : Prop where
  largeImpl : 64 ≤ z
  hNLeExplicitBounds : N ≤ explicitBounds_10 N q t + 1
  expBound_3 : N ≤ 2 ^ z
  diagonalLePow : q ≤ 2 ^ z
  cardBound_5 : d + 1 ≤ 2 ^ z
  wLeV : t ≤ 2 ^ z
  addBound_29 : u ≤ 2 ^ z
  l_le : kappa9 N q t ≤ 2 ^ z
  sLeCard : kappa8 N q ≤ 2 ^ z
  r_le : matrixZModEqProd N q t ≤ 2 ^ (2 * z)
  order : explicitBounds_10 N q t + 1 ≤ 2 ^ (2 * z)
  types : explicitBounds_22 N q t ≤ 2 ^ (2 * z)

variable {N q d t u z P : ℕ}

theorem addEqPow_45 (hN : 1 ≤ N) : explicitBounds_10 N q t + 1 = explicitBounds_73 N t ^ 2 * (2 * kappa6 N q) :=
  Nat.sub_add_cancel (Nat.mul_pos (by unfold explicitBounds_73; positivity) (by unfold kappa6; omega))

theorem logMax_6 (hN : 1 ≤ N) : MatrixDerivationCondition N q d t u (logMax_3 N q d t u) := by
  have log : ∀ x, x ≤ 2 ^ (Nat.log 2 x + 1) := fun x => (Nat.lt_pow_succ_log_self one_lt_two x).le
  have hs : kappa6 N q + 4 ≤ kappa8 N q := by unfold kappa8; omega
  have hX : explicitBounds_73 N t ≤ kappa9 N q t := Nat.mul_le_mul_right _ (by nlinarith)
  have X₁ : 64 * N ≤ explicitBounds_73 N t := Nat.le_mul_of_pos_right _ t.succ_pos
  have X₂ : t + 1 ≤ explicitBounds_73 N t := Nat.le_mul_of_pos_left _ (by omega)
  have sl : 16 * kappa8 N q ≤ kappa9 N q t := le_trans (by nlinarith)
      (Nat.le_mul_of_pos_right _ t.succ_pos)
  have hl := log (kappa9 N q t)
  have hq := (Nat.le_succ q).trans (log (q + 1))
  have hm := (addEqPow_45 (q := q) (t := t) hN).trans_le
    (eNNRealBound_2 (powBoundInProof_45 (hX.trans hl) 2) ((show 2 * kappa6 N q ≤ _ by omega).trans hl))
  have hr : matrixZModEqProd N q t ≤ explicitBounds_73 N t * (explicitBounds_10 N q t + 1) := by
    rw [matrixZModEqProd, explicitBounds_73, mul_right_comm]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
  have hN' : N ≤ _ := (show N ≤ kappa9 N q t by omega).trans hl
  unfold logMax_3
  refine ⟨by omega, ?_, xLePow_3 hN' (by omega), xLePow_3 hq (by omega), xLePow_3 (log _) (by omega),
    xLePow_3 ((show t ≤ _ by omega).trans hl) (by omega),
        xLePow_3 (Nat.le_of_succ_le (log (u + 1))) (by omega),
    xLePow_3 hl (by omega), xLePow_3 ((show kappa8 N q ≤ _ by omega).trans hl) (by omega),
    xLePow_3 (hr.trans (eNNRealBound_2 (hX.trans hl) hm)) (by omega), xLePow_3 hm (by omega),
        xLePow_3 (eNNRealBound_2 hq hN') (by omega)⟩
  rw [addEqPow_45 hN]
  exact (((show N ≤ _ by omega).trans X₁).trans (Nat.le_self_pow two_ne_zero _)).trans
    (Nat.le_mul_of_pos_right _ (by unfold kappa6; omega))

theorem addLePow_155 {V : ℕ} (hV : explicitBounds_25 N q d t + 2 + explicitBounds_42 N q d t u ≤ V) :
    ∀ j, explicitBounds_30 N q d t u j + V ≤ (4 * (d + 1)) ^ j * V
  | 0 => by simp [explicitBounds_30]
  | 1 => by
    have := Nat.mul_le_mul_left d (show explicitBounds_25 N q d t ≤ V by omega)
    rw [explicitBounds_30]
    nlinarith [Nat.zero_le (d * V)]
  | j + 2 => by
    have ih := Nat.mul_le_mul_left (4 * (d + 1)) (addLePow_155 hV (j + 1))
    have := Nat.mul_le_mul (Nat.sub_le d 1) (show 4 * (explicitBounds_30 N q d t u (j + 1) + explicitBounds_25 N q d t) + 2 +
        explicitBounds_42 N q d t u ≤
      4 * (explicitBounds_30 N q d t u (j + 1) + V) by omega)
    rw [explicitBounds_30, pow_succ', mul_assoc]
    nlinarith

theorem MatrixDerivationCondition.sqrtBound (h : MatrixDerivationCondition N q d t u z) (hP : 1024 * (z * (d + 1)) ≤ P) :
    primeWittVector N q d t u ≤ 2 ^ (2 ^ 9 * (P * (explicitBounds_10 N q t + 1))) ∧ kappa28Impl N q d t u ≤
        2 ^ (P * (explicitBounds_10 N q t + 1)) := by
  obtain ⟨hz, hMatrixBound_9, hN, hq, hd', ht, hu, hl, hs, hr, hm', hy⟩ := h
  have hd := (Nat.le_succ d).trans hd'
  have hm := (Nat.le_succ _).trans hm'
  have P₂ : z ≤ z * (d + 1) := Nat.le_mul_of_pos_right z d.succ_pos
  have ha : kappa11 N q d t ≤ 2 ^ (6 * z) := xLePow_3
    (logBound_12 (eNNRealBound_2 (eNNRealBound_2 (eNNRealBound_2 (indicatorIdentity_4 2) hd) (powBoundInProof_45 hN 2)) (logBound_12 hl hs)) (indicatorIdentity_4 1))
        (by omega)
  have hT : explicitBounds_8 N q d t ≤ 2 ^ (13 * z) := xLePow_3
    (logBound_12 (logBound_12 (eNNRealBound_2 (eNNRealBound_2 (logBound_12 (eNNRealBound_2 (indicatorIdentity_4 4) hm) (indicatorIdentity_4 4))
        (logBound_12 hm (indicatorIdentity_4 1))) (logBound_12 hr
    (indicatorIdentity_4 1))) (eNNRealBound_2 (indicatorIdentity_4 8) ha)) (indicatorIdentity_4 5)) (by omega)
  have he : eD N q d t ≤ 2 ^ (7 * z) := xLePow_3
    (eNNRealBound_2 hd (logBound_12 (eNNRealBound_2 (eNNRealBound_2 (logBound_12 hm (indicatorIdentity_4 1)) hN) (logBound_12 hl hs)) (indicatorIdentity_4 1)))
        (by omega)
  have hg : explicitBounds_21 N q t ≤ 2 ^ (4 * z) := xLePow_3
    (eNNRealBound_2 (eNNRealBound_2 hl hN) hr) (by omega)
  generalize hn : explicitBounds_10 N q t + 1 = n at hMatrixBound_9 ⊢
  have n₁ : z ≤ z * n := Nat.le_mul_of_pos_right z (by omega)
  have n₂ : z * n * 1024 ≤ P * n := (Nat.mul_right_comm _ _ _).trans_le
      (Nat.mul_le_mul_right n (by omega))
  have n₃ : P ≤ P * n := Nat.le_mul_of_pos_right _ (by omega)
  refine ⟨?_, ?_⟩
  swap
  · have hw : N.factorial ≤ 2 ^ (z * n) := xLePow_3 ((Nat.factorial_le_pow N).trans (powBoundInProof_45 hN N))
        (Nat.mul_le_mul_left z hMatrixBound_9)
    exact xLePow_3
      (eNNRealBound_2 (logBound_12 (logBound_12 (logBound_12 (logBound_12 hg hr) (eNNRealBound_2 he hd)) hd) (indicatorIdentity_4 4))
          (logBound_12 (logBound_12 (logBound_12
      (eNNRealBound_2 (eNNRealBound_2 (eNNRealBound_2 (indicatorIdentity_4 8) (logBound_12 hN (indicatorIdentity_4 1))) (logBound_12 he (indicatorIdentity_4 1)))
          (logBound_12 (logBound_12 (logBound_12
      (logBound_12 (logBound_12 (eNNRealBound_2 (indicatorIdentity_4 16) (powBoundInProof_45 (logBound_12 hd (indicatorIdentity_4 1)) 2))
          (eNNRealBound_2 (logBound_12 hd (indicatorIdentity_4 1))
      (powBoundInProof_45 hN 2))) (eNNRealBound_2 (logBound_12 hd (indicatorIdentity_4 1)) hN)) (eNNRealBound_2 (indicatorIdentity_4 2) hN)) hd)
          (indicatorIdentity_4 3))) (logBound_12
      (logBound_12 (eNNRealBound_2 (eNNRealBound_2 (indicatorIdentity_4 16) (powBoundInProof_45 (logBound_12 hd (indicatorIdentity_4 1)) 2))
          (logBound_12 (logBound_12 (logBound_12 (logBound_12
      (logBound_12 (logBound_12 (indicatorIdentity_4 2) (eNNRealBound_2 hy hd)) (eNNRealBound_2 (eNNRealBound_2 (logBound_12 hd (indicatorIdentity_4 2)) hg) hy))
          (eNNRealBound_2 (eNNRealBound_2
      hg hy) hd)) hy) (eNNRealBound_2 (eNNRealBound_2 hr hy) hd)) (eNNRealBound_2 hr hd))) hN) (indicatorIdentity_4 1)))
          (logBound_12 (eNNRealBound_2 (indicatorIdentity_4 2) hw)
      (eNNRealBound_2 (eNNRealBound_2 (eNNRealBound_2 (indicatorIdentity_4 64) (powBoundInProof_45 (logBound_12 hd (indicatorIdentity_4 1)) 3))
          (logBound_12 hu (indicatorIdentity_4 1))) hN)))
      (indicatorIdentity_4 1))) (by omega)
  have hD : explicitBounds_27 N q d t ≤ 2 ^ (17 * z) := xLePow_3
    (eNNRealBound_2 (eNNRealBound_2 hN (logBound_12 hl hs)) hT) (by omega)
  have hw : (explicitBounds_27 N q d t + 2 * explicitBounds_10 N q t + 4) ^ (4 * explicitBounds_10 N q t + 2) ≤ 2 ^ (80 * (z * n)) :=
    xLePow_3 (powBoundInProof_45 (xLePow_3 (b := 20 * z) (logBound_12 (logBound_12 hD (eNNRealBound_2 (indicatorIdentity_4 2) hm)) (indicatorIdentity_4 4))
        (by omega)) _)
      ((Nat.mul_le_mul_left _ (show _ ≤ 4 * n by omega)).trans_eq (by ring))
  have hκ : explicitBounds_25 N q d t ≤ 2 ^ (100 * (z * n)) := xLePow_3
    (logBound_12 hw (eNNRealBound_2 (logBound_12 hm (indicatorIdentity_4 1)) hD)) (by omega)
  have hc : explicitBounds_42 N q d t u ≤ 2 ^ (150 * (z * n)) := xLePow_3
    (eNNRealBound_2 (eNNRealBound_2 (eNNRealBound_2 hd hN) (logBound_12 hu (indicatorIdentity_4 1)))
        (logBound_12 (logBound_12 (eNNRealBound_2 (eNNRealBound_2 (indicatorIdentity_4 2) hT) (logBound_12
    (eNNRealBound_2 (eNNRealBound_2 (indicatorIdentity_4 2) ha) he) (eNNRealBound_2 (indicatorIdentity_4 2) ha))) hT)
        (eNNRealBound_2 (eNNRealBound_2 (indicatorIdentity_4 2) hκ) hN))) (by
    omega)
  have hE : explicitBounds_30 N q d t u (d + 1) ≤ 2 ^ (3 * (P * n)) := by
    have e : (2 + z) * (d + 1) ≤ 2 * (z * (d + 1)) :=
        (Nat.mul_le_mul_right _ (show _ ≤ 2 * z by omega)).trans_eq (by ring)
    exact xLePow_3 (((Nat.le_add_right _ _).trans (addLePow_155 le_rfl (d + 1))).trans (eNNRealBound_2 (powBoundInProof_45
      (eNNRealBound_2 (show 4 ≤ 2 ^ 2 by norm_num) hd') _) (logBound_12 (logBound_12 hκ (indicatorIdentity_4 2)) hc))) (by omega)
  have hEImpl := (monotoneInProof_51 N q d t u (Nat.le_succ d)).trans hE
  have hG : explicitBounds_31 N q d t u (d + 1) ≤ 2 ^ (4 * (P * n)) := xLePow_3
    (logBound_12 (logBound_12 (eNNRealBound_2 (indicatorIdentity_4 4) (logBound_12 hEImpl hκ)) (indicatorIdentity_4 2)) hc) (by omega)
  replace hw : explicitBounds_29 N q d t ≤ 2 ^ (30 * z) := xLePow_3
    (logBound_12 (logBound_12 (logBound_12 (logBound_12 (eNNRealBound_2 (eNNRealBound_2 (indicatorIdentity_4 4) ha) he) (eNNRealBound_2 (indicatorIdentity_4 4) ha))
        (eNNRealBound_2 (eNNRealBound_2 hg
    hy) (logBound_12 (eNNRealBound_2 (eNNRealBound_2 (indicatorIdentity_4 8) hd) hN) (indicatorIdentity_4 8)))) (eNNRealBound_2 (indicatorIdentity_4 4) hN))
        (indicatorIdentity_4 4)) (by omega)
  exact xLePow_3
    (powBoundInProof_45 (logBound_12 (logBound_12 (logBound_12 (logBound_12 (logBound_12
        (logBound_12 (logBound_12 (logBound_12 (logBound_12 (logBound_12 (logBound_12 (logBound_12 (logBound_12
    (logBound_12 (logBound_12 (logBound_12 (logBound_12 (logBound_12 hN hq) hd) ht) hu) hm) hr) ha) hT) he) hg) hD) hκ) hc)
        hE) hG) hw) hy)
    (indicatorIdentity_4 10)) 8) (by omega)

theorem logMaxBound_2 : 1024 * (logMax_3 N q d t u * (d + 1)) ≤ cNePolynomial N q d t u :=
  Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)

theorem finrankLeNcard (hN : 1 ≤ N) : Fintype.card (InrCarrier N q d) * d ≤ 2 ^ 15 * cNePolynomial N q d t u ^ 3 := by
  have e : Fintype.card (InrCarrier N q d) ≤ 16 * (N ^ 2 * (q + 1)) * (d + 1) := by
    have h₁ : N * (N - 1) ≤ N ^ 2 := sq N ▸ Nat.mul_le_mul_left N (Nat.sub_le N 1)
    have h₂ : N ≤ N ^ 2 := Nat.le_self_pow two_ne_zero N
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, mul_comm (N - 1) N]
    nlinarith [Nat.mul_le_mul_left d h₁, Nat.mul_le_mul_left q h₁, Nat.mul_le_mul_left q h₂,
      Nat.mul_le_mul_left d (hN.trans h₂), Nat.mul_le_mul_left q (hN.trans h₂),
          Nat.zero_le (N ^ 2 * q * d)]
  have c : N ^ 2 * (q + 1) ≤ algebraicNumbers_13 N q ^ 3 :=
    (xLePow_3 (Nat.lt_pow_succ_log_self one_lt_two _).le (by omega)).trans_eq (pow_mul 2 _ 3)
  have s : (d + 1) * algebraicNumbers_13 N q ≤ cNePolynomial N q d t u := Nat.mul_le_mul_right _
    ((Nat.le_mul_of_pos_left _ (by unfold logMax_3; omega)).trans
        (Nat.le_mul_of_pos_left _ (by norm_num)))
  calc _ ≤ 16 * algebraicNumbers_13 N q ^ 3 * (d + 1) * (d + 1) ^ 2 := Nat.mul_le_mul (e.trans (by gcongr))
        (d.le_succ.trans (Nat.le_self_pow two_ne_zero _))
    _ = 16 * ((d + 1) * algebraicNumbers_13 N q) ^ 3 := by ring
    _ ≤ _ := Nat.mul_le_mul (by norm_num) (Nat.pow_le_pow_left s 3)

theorem logMaxLePow (hN : 1 ≤ N) : logMax_3 N q d t u * 1024 ≤ cNePolynomial N q d t u * (explicitBounds_10 N q t + 1) ∧
    cNePolynomial N q d t u * (explicitBounds_10 N q t + 1) ≤ cNePolynomial N q d t u ^ 7 * (explicitBounds_10 N q t + 1) ^ 3 :=
  ⟨(((mul_comm _ _).trans_le (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ d.succ_pos))).trans
      logMaxBound_2).trans
    (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)),
    Nat.mul_le_mul (Nat.le_self_pow (by omega) _) (Nat.le_self_pow (by omega) _)⟩

theorem finrankBound_8 (hN : 1 ≤ N) : (towerConstantsSize arithmeticInProof_7 (Fintype.card (InrCarrier N q d) * d) (d + 1)
    (explicitBounds_10 N q t + 1)
    (DiscrNeZeroZsmulEqMulTheory.explicitBounds_14 (5 * primeWittVector N q d t u ^ 2)) +
        1) * DiscrNeZeroZsmulEqMulTheory.explicitBounds_14 (5 * primeWittVector N q d t u ^ 2) ≤
            2 ^ explicitBounds_88 N q d t u := by
  have h := logMax_6 (q := q) (d := d) (t := t) (u := u) hN
  have hz := h.largeImpl
  have hP := logMaxBound_2 (N := N) (q := q) (d := d) (t := t) (u := u)
  have z₁ : logMax_3 N q d t u ≤ logMax_3 N q d t u * (d + 1) := Nat.le_mul_of_pos_right _ d.succ_pos
  have z₂ : d + 1 ≤ logMax_3 N q d t u * (d + 1) := Nat.le_mul_of_pos_left _ (by omega)
  obtain ⟨s₁, s₂⟩ := logMaxLePow (q := q) (d := d) (t := t) (u := u) hN
  have hk := xLePow_3 (b := 2 ^ 17 * (cNePolynomial N q d t u * (explicitBounds_10 N q t + 1)))
    (blockSizeLePow (by omega) (eNNRealBound_2 (show 5 ≤ 2 ^ 3 by norm_num) (powBoundInProof_45 (h.sqrtBound hP).1 2))) (by omega)
  have hB := arithmeticLePow (s := d + 1) (by omega) (by omega) (finrankLeNcard hN) (Nat.succ_pos _)
    (xLePow_3 (eNNRealBound_2 (show 4 ≤ 2 ^ 2 by norm_num) h.order) (by omega)) hk
  refine xLePow_3 (eNNRealBound_2 (addLePow_9 hB) hk) ?_
  rw [explicitBounds_88, mul_assoc (_ ^ 7), ← pow_succ]
  generalize cNePolynomial N q d t u ^ 7 * (explicitBounds_10 N q t + 1) ^ 3 = w at s₂ ⊢
  omega

theorem powLeLog_18 {n R t' : ℕ} (hn : 2 ≤ n) (h₁ : 1 ≤ N) (hN : N ≤ 2 ^ n)
    (ht : t' + 1 ≤ 4 * (n + R + 1) * (n ^ 2 * (t + 1)))
    (hu : u ≤ 2 * R ^ n * n ^ 2 * (n + R + 1) * (t + 1)) :
    explicitBounds_88 N (R ^ n) d t' u ≤ 2 ^ 109 * ((16 * (n + R + 1)) ^ (3 * n + 38) *
      ((d + 1) ^ 7 * (t + 1) ^ 6 * (Nat.log 2 ((d + 1) * (t + 1)) + 1) ^ 7)) := by
  have log : ∀ {x a : ℕ}, x ≤ 2 ^ a → Nat.log 2 x ≤ a := fun h =>
    (Nat.log_mono_right h).trans_eq (Nat.log_pow one_lt_two _)
  have hdt := (Nat.lt_pow_succ_log_self one_lt_two ((d + 1) * (t + 1))).le
  have hd := (Nat.le_mul_of_pos_right (d + 1) t.succ_pos).trans hdt
  have ht₀ := (Nat.le_mul_of_pos_left (t + 1) d.succ_pos).trans hdt
  have hq : R ^ n + 1 ≤ (n + R + 1) ^ n := Nat.pow_lt_pow_left (by omega) (by omega)
  have hR := powBoundInProof_45 (indicatorIdentity_4 R) n
  have sq : R * n + 3 * n + R + 3 ≤ (n + R + 1) ^ 2 := by
    nlinarith [Nat.zero_le (R * R), Nat.zero_le (R * n)]
  have hb : kappa6 N (R ^ n) ≤ (n + R + 1) ^ 2 := by
    have := log (eNNRealBound_2 (eNNRealBound_2 (show 8 ≤ 2 ^ 3 by norm_num) (addLePow_9 hR)) hN)
    unfold kappa6
    omega
  have hρ := indicatorIdentity_4 (n + R + 1)
  have hb' := hb.trans (powBoundInProof_45 hρ 2)
  have ht' := ht.trans (eNNRealBound_2 (eNNRealBound_2 (indicatorIdentity_4 4) hρ) (eNNRealBound_2 (powBoundInProof_45 (indicatorIdentity_4 n) 2) ht₀))
  have hl := log (x := kappa9 N (R ^ n) t') (eNNRealBound_2
      (eNNRealBound_2 (eNNRealBound_2 (show 16 ≤ 2 ^ 4 by norm_num) hN) (logBound_12 (logBound_12 hb'
    (eNNRealBound_2 (indicatorIdentity_4 2) (logBound_12 (logBound_12 hN (eNNRealBound_2 (addLePow_9 hb') hN)) hb'))) (indicatorIdentity_4 4))) ht')
  have hu' := log (addLePow_9 (hu.trans (eNNRealBound_2 (eNNRealBound_2
      (eNNRealBound_2 (eNNRealBound_2 (indicatorIdentity_4 2) hR) (powBoundInProof_45 (indicatorIdentity_4 n) 2)) hρ) ht₀)))
  have hY : algebraicNumbers_13 N (R ^ n) ^ 3 ≤ 8 * (4 * (n + R + 1)) ^ n :=
    calc _ ≤ 2 ^ (3 + Nat.log 2 (N ^ 2 * (R ^ n + 1))) := xLePow_3 (powBoundInProof_45 le_rfl 3) (by omega)
      _ ≤ 8 * ((2 ^ n) ^ 2 * (n + R + 1) ^ n) := (pow_add 2 3 _).trans_le (Nat.mul_le_mul_left _
          ((Nat.pow_log_le_self 2 (by positivity)).trans
              (Nat.mul_le_mul (Nat.pow_le_pow_left hN 2) hq)))
      _ = _ := by rw [mul_pow, show 4 ^ n = 2 ^ n * 2 ^ n from mul_pow 2 2 n, pow_two]
  have hq' := log (addLePow_9 hR)
  have hd' := log hd
  have hNormEqNormOfNonneg : n ≤ n + R + 1 := by omega
  rw [explicitBounds_88, cNePolynomial, logMax_3, addEqPow_45 h₁, explicitBounds_73]
  generalize hL : Nat.log 2 ((d + 1) * (t + 1)) + 1 = L at *
  have L₁ : (n + R + 1) ^ 2 ≤ (n + R + 1) ^ 2 * L := Nat.le_mul_of_pos_right _ (by omega)
  have L₂ : 9 * L ≤ (n + R + 1) ^ 2 * L := Nat.mul_le_mul_right _ (by omega)
  generalize hz : 3 * (_ + Nat.log 2 (u + 1)) + 64 = z
  have z₁ : z ≤ 64 * ((n + R + 1) ^ 2 * L) := by omega
  have Y₁ : algebraicNumbers_13 N (R ^ n) ^ 7 ≤ (8 * (4 * (n + R + 1)) ^ n) ^ 3 :=
    ((Nat.pow_le_pow_right (Nat.two_pow_pos _) (by norm_num)).trans_eq (pow_mul _ 3 3)).trans
        (Nat.pow_le_pow_left hY 3)
  generalize n + R + 1 = ρ at *
  calc _ ≤ 2 ^ 86 * ((1024 * (64 * (ρ ^ 2 * L) * (d + 1))) ^ 7 * (8 * (4 * ρ) ^ n) ^ 3 *
        ((64 * 2 ^ n * (4 * ρ * (ρ ^ 2 * (t + 1)))) ^ 2 * (2 * ρ ^ 2)) ^ 3) := by
        rw [mul_pow _ (algebraicNumbers_13 _ _)]
        gcongr
        exact ht.trans (by gcongr)
    _ = 2 ^ 106 * (((2 * 2 * (4 * ρ)) ^ n) ^ 3 * (16 * ρ) ^ 38 * ((d + 1) ^ 7 * (t +
        1) ^ 6 * L ^ 7)) := by
        simp only [mul_pow _ _ n]
        ring
    _ ≤ _ := by
        rw [show 2 * 2 * (4 * ρ) = 16 * ρ by ring, ← pow_mul, ← pow_add, mul_comm n]
        exact Nat.mul_le_mul_right _ (by norm_num)

end ExplicitBounds.SubspaceTheorem.WittAuxiliaryPolynomial
