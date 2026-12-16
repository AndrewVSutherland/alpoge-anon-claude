import P.AbcPolynomialMethod.TowerConstants.SizeMvPolynomial
import P.EffectiveHeightBounds.KappaConstants.Kappa41
import P.EffectiveHeightBounds.FormHeights.ComputableCondition4
import P.EffectiveHeightBounds.FormHeights.UnfoldLogNonneg

namespace Arithmetic.Roth.Subspace
open Arithmetic.E

def blockSizeInProof_7 : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ := kappa30 (kappa29 (kappa31 DepZMODTheory.sizeMvPolynomial blockSize) kappa28)

theorem blockSizeInProof_12 : NumberFieldFinrankCondition_25 blockSizeInProof_7 :=
  blockSizeInProof_3 DepZMODTheory.cardCondition_18 blockSizeInProof blockSizePowTwo oneLeCastCastNonneg cardCondition_7
    logDiscr_10 finrankPosHsmulHbasic hcArithmetic_2 finrankPos_4

theorem blockSizeInProof_4 :
    ComputableCondition_6
      (kappa39 blockSizeInProof_7 kappa34 (kappa33 kappa32) (kappa35 kappa34) kappa36) :=
  computableCondition_2 blockSizeInProof_12 lamLogDiscr_2 succInProof_2 infMatrixIsUnit lamLog_4
    arithmeticRoth_88 matrixIdentity_99 matrixDetApply matrixDetApply_2 cardUniv lamDimLamLog
    logDiscr_8 succEmbMemUniv

theorem blockSizeInProof_6 :
    ComputableCondition_10 (algebraMapInProof_16 (kappa40 (kappa39 blockSizeInProof_7 kappa34 (kappa33 kappa32) (kappa35 kappa34)
      kappa36)) arithmeticRoth_27) :=
  computableConditionAlgebraMap blockSizeInProof_4

theorem mulLeMulOfNonnegRightCastLe_6 {n e d A A' : ℕ} (h : NumberFieldFinrankCondition_236 n e d A) (hA : A ≤ A') : NumberFieldFinrankCondition_236 n e d A' := by
  intro K _ _ hK α P hα hP k hk hNeInProof
  refine (h K hK α P hα hP k hk hNeInProof).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hA) ?_)
  have h₁ := formHeightNonneg α
  have h₂ : 0 ≤ ∑ i, formHeight (fun j : Fin (e + 1) => (P i).coeff j) := Finset.sum_nonneg fun i _ => formHeightNonneg _
  have h₃ := logNonneg (K := K)
  simp only [formHeightCoeff]
  linarith

def abcStatementTower_3 (n e d : ℕ) : ℕ := 2 ^ 2 ^ AbcStatement.tower 4 (n + e + d + 440)

namespace ExplicitConstantsFormImpl
open LamIdentityAbcStatementCondition

variable {y n N q d t s u : ℕ}

theorem mulLePow_42 (hy : 4 ≤ y) : y * y ≤ 2 ^ y := by
  induction y, hy using Nat.le_induction with
  | base => norm_num
  | succ m hm ih => rw [pow_succ]; nlinarith

theorem belowInProof_7 {h a : ℕ} (ha : a ≤ 2 ^ y) : BelowInProof h y 0 a := belowInProof ha

theorem belowInProof_25 {h a : ℕ} (ha : a ≤ y) : BelowInProof h y 0 a :=
  belowInProof_7 (ha.trans Nat.lt_two_pow_self.le)

theorem belowInProof_20 {h a b : ℕ} (hy : 4 ≤ y) (ha : a ≤ y + 1) (hb : b ≤ y) : BelowInProof h y 0 (a ^ b) :=
  calc a ^ b ≤ (2 ^ y) ^ y :=
        (Nat.pow_le_pow_left (ha.trans (Nat.succ_le_of_lt Nat.lt_two_pow_self)) b).trans
          (Nat.pow_le_pow_right (Nat.two_pow_pos y) hb)
    _ = 2 ^ (y * y) := (pow_mul 2 y y).symm
    _ ≤ 2 ^ 2 ^ AbcStatement.tower h y :=
        Nat.pow_le_pow_right two_pos ((mulLePow_42 hy).trans (Nat.pow_le_pow_right two_pos (yLeTower h y)))

theorem cardBound_59 (m : ℕ) : 4 ^ m ≤ 2 ^ (2 * m) := by rw [pow_mul]; norm_num

theorem powBoundInProof_1198 (m : ℕ) : 4 ^ (m / 2) - 1 ≤ 2 ^ (2 * m) :=
  (Nat.sub_le _ _).trans ((Nat.pow_le_pow_right (by norm_num) (Nat.div_le_self _ _)).trans (cardBound_59 m))

theorem belowInProof_35 (hy : 20 ≤ y) (hN : BelowInProof 0 y 0 N) (hq : BelowInProof 0 y 0 q) : BelowInProof 0 y 10 (kappa6 N q) := by
  have c := @belowBelow 0 y hy
  exact ((((c 8).mul (hq.add (c 1))).mul hN |>.lamInProof_2 (Nat.log_le_self 2 _)).add (c 1)).mono (by decide)

theorem belowInProof_32 (hy : 20 ≤ y) (hN : BelowInProof 0 y 0 N) (hq : BelowInProof 0 y 0 q) : BelowInProof 0 y 20 (kappa7 N q) := by
  have c := @belowBelow 0 y hy
  have hb := belowInProof_35 hy hN hq
  exact ((hN.add ((hb.add (c 1)).mul hN)).add hb).mono (by decide)

theorem belowInProof_38 (hy : 20 ≤ y) (hN : BelowInProof 0 y 0 N) (hq : BelowInProof 0 y 0 q) : BelowInProof 0 y 30 (kappa8 N q) := by
  have c := @belowBelow 0 y hy
  exact (((belowInProof_35 hy hN hq).add ((c 2).mul (belowInProof_32 hy hN hq))).add (c 4)).mono (by decide)

theorem belowInProof_29 (hy : 20 ≤ y) (hN : BelowInProof 0 y 0 N) (hq : BelowInProof 0 y 0 q) (ht : BelowInProof 0 y 0 t) :
    BelowInProof 0 y 40 (kappa9 N q t) := by
  have c := @belowBelow 0 y hy
  exact ((((c 16).mul hN).mul (belowInProof_38 hy hN hq)).mul (ht.add (c 1))).mono (by decide)

theorem belowInProof_42 (hy : 20 ≤ y) (hN : BelowInProof 0 y 0 N) (ht : BelowInProof 0 y 0 t) : BelowInProof 0 y 15 (kappa5 N t) := by
  have c := @belowBelow 0 y hy
  exact (((((c 24).mul hN).mul (hN.add (c 1))).mul (ht.add (c 1))).pow 2).mono (by decide)

theorem belowInProof_33 (hy : 20 ≤ y) (hN : BelowInProof 0 y 0 N) (hq : BelowInProof 0 y 0 q) (ht : BelowInProof 0 y 0 t) :
    BelowInProof 1 y 50 (kappa10 N q t) := by
  have c := @belowBelow 0 y hy
  exact (((c 2).mul ((((belowInProof_29 hy hN hq ht).add (c 3)).add (belowInProof_35 hy hN hq)).add (c 1))).exp.lamInProof_2
    (powBoundInProof_1198 _)).mono (by decide)

theorem belowInProof_39 (hy : 20 ≤ y) (hN : BelowInProof 0 y 0 N) (hq : BelowInProof 0 y 0 q) (hd : BelowInProof 0 y 0 d)
    (ht : BelowInProof 0 y 0 t) : BelowInProof 0 y 50 (kappa11 N q d t) := by
  have c := @belowBelow 0 y hy
  exact (((((c 2).mul hd).mul (hN.pow 2)).mul ((belowInProof_29 hy hN hq ht).add (belowInProof_38 hy hN hq))).add
    (c 1)).mono (by decide)

theorem belowInProof_44 (hy : 20 ≤ y) (hN : BelowInProof 0 y 0 N) (hq : BelowInProof 0 y 0 q) (hd : BelowInProof 0 y 0 d)
    (ht : BelowInProof 0 y 0 t) : BelowInProof 1 y 70 (kappa12 N q d t) := by
  have c := @belowBelow 1 y hy
  have hm := belowInProof_33 hy hN hq ht
  exact ((((((c 4).mul hm).add (c 1)).mul (hm.add (c 1))).mul ((belowInProof_42 hy hN ht).up.add (c 1))).add
    ((c 8).mul (belowInProof_39 hy hN hq hd ht).up) |>.add (c 5)).mono (by decide)

theorem belowInProof_60 (hy : 20 ≤ y) (hN : BelowInProof 0 y 0 N) (hq : BelowInProof 0 y 0 q) (hd : BelowInProof 0 y 0 d)
    (ht : BelowInProof 0 y 0 t) : BelowInProof 1 y 70 (kappa13 N q d t) := by
  have c := @belowBelow 1 y hy
  exact (hd.up.mul (((((belowInProof_33 hy hN hq ht).add (c 1)).mul hN.up).mul
    ((belowInProof_29 hy hN hq ht).add (belowInProof_38 hy hN hq)).up).add (c 1))).mono (by decide)

theorem belowInProof_27 (hy : 20 ≤ y) (hN : BelowInProof 0 y 0 N) (hq : BelowInProof 0 y 0 q) (hd : BelowInProof 0 y 0 d)
    (ht : BelowInProof 0 y 0 t) : BelowInProof 1 y 80 (kappa14 N q d t) :=
  ((hN.mul ((belowInProof_29 hy hN hq ht).add (belowInProof_38 hy hN hq))).up.mul (belowInProof_44 hy hN hq hd ht)).mono
    (by decide)

theorem belowInProof_57 (hy : 20 ≤ y) (hN : BelowInProof 0 y 0 N) (hq : BelowInProof 0 y 0 q) (ht : BelowInProof 0 y 0 t) :
    BelowInProof 0 y 50 (kappa15 N q t) :=
  (((belowInProof_29 hy hN hq ht).mul hN).mul (belowInProof_42 hy hN ht)).mono (by decide)

theorem belowInProof_58 (hy : 20 ≤ y) (hN : BelowInProof 0 y 0 N) (hq : BelowInProof 0 y 0 q) (hd : BelowInProof 0 y 0 d)
    (ht : BelowInProof 0 y 0 t) : BelowInProof 3 y 90 (kappa16 N q d t) := by
  have c := @belowBelow 1 y hy
  have hm := belowInProof_33 hy hN hq ht
  have hds := belowInProof_27 hy hN hq hd ht
  have four : BelowInProof 2 y 52 (4 ^ kappa10 N q t) := (((c 2).mul hm).exp.lamInProof_2 (cardBound_59 _)).mono (by decide)
  have base : BelowInProof 3 y 84 (2 * kappa14 N q d t + 2) := (((c 2).mul hds).add (c 2)).up.up.mono (by decide)
  exact ((base.belowMax four).add ((hm.add (c 1)).mul hds).up.up).mono (by decide)

theorem belowInProof_56 (hy : 20 ≤ y) (hN : BelowInProof 0 y 0 N) (hq : BelowInProof 0 y 0 q) (hd : BelowInProof 0 y 0 d)
    (ht : BelowInProof 0 y 0 t) (hu : BelowInProof 0 y 0 u) : BelowInProof 3 y 100 (kappa17 N q d t u) := by
  have c := @belowBelow 3 y hy
  have a3 := (belowInProof_39 hy hN hq hd ht).up.up.up
  have SpanBoundArithmeticActionCondition := (belowInProof_44 hy hN hq hd ht).up.up
  have e3Impl := (belowInProof_60 hy hN hq hd ht).up.up
  have onePoint_2 := hN.up.up.up
  have x := ((((c 2).mul SpanBoundArithmeticActionCondition).mul ((((c 2).mul a3).mul e3Impl).add ((c 2).mul a3))).add SpanBoundArithmeticActionCondition).add
    (((c 2).mul (belowInProof_58 hy hN hq hd ht)).mul onePoint_2)
  exact (((hd.up.up.up.mul onePoint_2).mul (hu.up.up.up.add (c 1))).mul x).mono (by decide)

def explicitConstantsForm_11 (N q d t u : ℕ) : ℕ := d * kappa16 N q d t + kappa16 N q d t + kappa17 N q d t u + 2

theorem addBound_644 (N q d t u j : ℕ) :
    kappa18 N q d t u (j + 1) + explicitConstantsForm_11 N q d t u ≤ (5 * d + 5) * (kappa18 N q d t u j + explicitConstantsForm_11 N q d t u) := by
  have hk : kappa16 N q d t + 2 + kappa17 N q d t u ≤ explicitConstantsForm_11 N q d t u := by unfold explicitConstantsForm_11; omega
  have hk' : d * kappa16 N q d t ≤ explicitConstantsForm_11 N q d t u := by unfold explicitConstantsForm_11; omega
  cases j with
  | zero =>
    show d * kappa16 N q d t + explicitConstantsForm_11 N q d t u ≤ (5 * d + 5) * (0 + explicitConstantsForm_11 N q d t u)
    nlinarith
  | succ j =>
    show kappa18 N q d t u (j + 1) + kappa16 N q d t +
        (d - 1) * (4 * (kappa18 N q d t u (j + 1) + kappa16 N q d t) + 2 + kappa17 N q d t u) + explicitConstantsForm_11 N q d t u ≤
      (5 * d + 5) * (kappa18 N q d t u (j + 1) + explicitConstantsForm_11 N q d t u)
    have h₁ : (d - 1) * (4 * (kappa18 N q d t u (j + 1) + kappa16 N q d t) + 2 + kappa17 N q d t u) ≤
        d * (4 * (kappa18 N q d t u (j + 1) + kappa16 N q d t) + 2 + kappa17 N q d t u) :=
      Nat.mul_le_mul_right _ (Nat.sub_le d 1)
    have h₂ := Nat.mul_le_mul_left d hk
    have h₃ : kappa16 N q d t ≤ explicitConstantsForm_11 N q d t u := by omega
    have h₄ := Nat.mul_le_mul_left d h₃
    nlinarith

theorem addLePow_139 (N q d t u j : ℕ) :
    kappa18 N q d t u j + explicitConstantsForm_11 N q d t u ≤ (5 * d + 5) ^ j * explicitConstantsForm_11 N q d t u := by
  induction j with
  | zero => simp [kappa18]
  | succ j ih =>
    rw [pow_succ', mul_assoc]
    exact (addBound_644 N q d t u j).trans (Nat.mul_le_mul_left _ ih)

theorem powBoundInProof_1667 (N q d t u : ℕ) {j : ℕ} (hj : j ≤ d + 1) :
    kappa18 N q d t u j ≤ (5 * d + 5) ^ (d + 1) * explicitConstantsForm_11 N q d t u :=
  (Nat.le_add_right _ _).trans ((addLePow_139 N q d t u j).trans
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) hj)))

theorem belowInProof_52 (hy : 20 ≤ y) (hN : BelowInProof 0 y 0 N) (hq : BelowInProof 0 y 0 q) (hd : BelowInProof 0 y 0 d)
    (ht : BelowInProof 0 y 0 t) (hu : BelowInProof 0 y 0 u) {j : ℕ} (hj : j ≤ d + 1) : BelowInProof 3 y 120 (kappa18 N q d t u j) := by
  have c := @belowBelow 0 y hy
  have hk := belowInProof_58 hy hN hq hd ht
  have hS : BelowInProof 3 y 110 (explicitConstantsForm_11 N q d t u) :=
    ((((hd.up.up.up.mul hk).add hk).add (belowInProof_56 hy hN hq hd ht hu)).add (belowBelow (h := 3) hy 2)).mono
      (by decide)
  have hP : BelowInProof 3 y 6 ((5 * d + 5) ^ (d + 1)) :=
    ((((c 5).mul hd).add (c 5)).up.belowMax (hd.add (c 1))).up.up.mono (by decide)
  exact ((hP.mul hS).lamInProof_2 (powBoundInProof_1667 N q d t u hj)).mono (by decide)

theorem belowInProof_61 (hy : 20 ≤ y) (hN : BelowInProof 0 y 0 N) (hq : BelowInProof 0 y 0 q) (hd : BelowInProof 0 y 0 d)
    (ht : BelowInProof 0 y 0 t) (hu : BelowInProof 0 y 0 u) : BelowInProof 3 y 130 (kappa19 N q d t u (d + 1)) := by
  have c := @belowBelow 3 y hy
  exact ((((c 4).mul ((belowInProof_52 hy hN hq hd ht hu (j := d + 1 - 1) (by omega)).add
    (belowInProof_58 hy hN hq hd ht))).add (c 2)).add (belowInProof_56 hy hN hq hd ht hu)).mono (by decide)

theorem belowInProof_30 (hy : 20 ≤ y) (hN : BelowInProof 0 y 0 N) (hq : BelowInProof 0 y 0 q) (ht : BelowInProof 0 y 0 t) :
    BelowInProof 1 y 25 (kappa20 N q t) := by
  have c := @belowBelow 0 y hy
  exact (hq.up.mul (((belowInProof_42 hy hN ht).add (c 1)).up.belowMax hN)).mono (by decide)

theorem belowInProof_53 (hy : 20 ≤ y) (hN : BelowInProof 0 y 0 N) (hq : BelowInProof 0 y 0 q) (hd : BelowInProof 0 y 0 d)
    (ht : BelowInProof 0 y 0 t) : BelowInProof 1 y 90 (kappa21 N q d t) := by
  have c := @belowBelow 0 y hy
  have c1 := @belowBelow 1 y hy
  have a1 := (belowInProof_39 hy hN hq hd ht).up
  exact (((((((c1 4).mul a1).mul (belowInProof_60 hy hN hq hd ht)).add ((c1 4).mul a1)).add
    (((belowInProof_57 hy hN hq ht).up.mul (belowInProof_30 hy hN hq ht)).mul ((((c 8).mul hd).mul hN).add (c 8)).up)).add
    ((c1 4).mul hN.up)).add (c1 4)).mono (by decide)

theorem belowInProof_34 (hy : 20 ≤ y) (hN : BelowInProof 0 y 0 N) (hq : BelowInProof 0 y 0 q) (hd : BelowInProof 0 y 0 d)
    (ht : BelowInProof 0 y 0 t) (hu : BelowInProof 0 y 0 u) : BelowInProof 3 y 150 (kappa22 N q d t u) := by
  have c := @belowBelow 3 y hy
  have hm := (belowInProof_33 hy hN hq ht).up.up
  have hr := (belowInProof_42 hy hN ht).up.up.up
  have ha := (belowInProof_39 hy hN hq hd ht).up.up.up
  have hT := (belowInProof_44 hy hN hq hd ht).up.up
  have he := (belowInProof_60 hy hN hq hd ht).up.up
  have hg := (belowInProof_57 hy hN hq ht).up.up.up
  have hds := (belowInProof_27 hy hN hq hd ht).up.up
  have hw := (belowInProof_53 hy hN hq hd ht).up.up
  have hn := (belowInProof_30 hy hN hq ht).up.up
  exact (((((((((((((((((((hN.up.up.up.add hq.up.up.up).add hd.up.up.up).add ht.up.up.up).add hu.up.up.up).add
    hm).add hr).add ha).add hT).add he).add hg).add hds).add (belowInProof_58 hy hN hq hd ht)).add
    (belowInProof_56 hy hN hq hd ht hu)).add (belowInProof_52 hy hN hq hd ht hu le_rfl)).add
    (belowInProof_61 hy hN hq hd ht hu)).add hw).add hn).add (c 10)).pow 8).mono (by decide)

theorem belowInProof_48 (hy : 20 ≤ y) (hN : BelowInProof 0 y 0 N) (hq : BelowInProof 0 y 0 q) (hd : BelowInProof 0 y 0 d)
    (ht : BelowInProof 0 y 0 t) (hu : BelowInProof 0 y 0 u) : BelowInProof 1 y 90 (kappa28 N q d t u) := by
  have c := @belowBelow 0 y hy
  have c1 := @belowBelow 1 y hy
  have he := belowInProof_60 hy hN hq hd ht
  have hg := (belowInProof_57 hy hN hq ht).up
  have hr := (belowInProof_42 hy hN ht).up
  have hn := belowInProof_30 hy hN hq ht
  have hW : BelowInProof 0 y 20 (kappa24 N d) :=
    (((((((c 16).mul ((hd.add (c 1)).pow 2)).add ((hd.add (c 1)).mul (hN.pow 2))).add ((hd.add (c 1)).mul hN)).add
      ((c 2).mul hN)).add hd).add (c 3)).mono (by decide)
  have hI : BelowInProof 1 y 80 (kappa25 N q d t u) :=
    (((((c 8).mul (hN.add (c 1))).up.mul (he.add (c1 1))).mul hW.up)).mono (by decide)
  have hF : BelowInProof 1 y 80 (kappa26 N q d t u) :=
    (((((c 16).mul ((hd.add (c 1)).pow 2)).up.mul (((((((c1 2).add (hn.mul hd.up)).add
      (((hd.add (c 2)).up.mul hg).mul hn)).add ((hg.mul hn).mul hd.up)).add hn).add ((hr.mul hn).mul hd.up)).add
      (hr.mul hd.up))).add hN.up).add (c1 1)).mono (by decide)
  have hP : BelowInProof 1 y 20 (kappa27 N q d t u) :=
    (((c1 2).mul ((hN.up.belowMax hN).lamInProof_2 (Nat.factorial_le_pow N))).add
      ((((c1 64).mul ((hd.add (c 1)).pow 3).up).mul (hu.add (c 1)).up).mul hN.up)).mono (by decide)
  exact (((((hg.add hr).add (he.mul hd.up)).add hd.up).add (c1 4)).mul (((hI.add hF).add hP).add (c1 1))).mono
    (by decide)

theorem belowBlockSize_7 (hy : 20 ≤ y) (hN : BelowInProof 0 y 0 N) (hq : BelowInProof 0 y 0 q) (hd : BelowInProof 0 y 0 d)
    (ht : BelowInProof 0 y 0 t) (hu : BelowInProof 0 y 0 u) : BelowInProof 4 y 340 (blockSizeInProof_7 N q d t u) := by
  have ofNatCond := @belowBelow 4 y hy
  have hk : BelowInProof 3 y 160 (5 * kappa22 N q d t u ^ 2) :=
    ((belowBelow (h := 3) hy 5).mul ((belowInProof_34 hy hN hq hd ht hu).pow 2)).mono (by decide)
  have hs : BelowInProof 3 y 190 (blockSize (5 * kappa22 N q d t u ^ 2)) := (belowBlockSize (by omega) hk.isTranscendenceBasisInProof).belowInProof_5.mono (by decide)
  have hB : BelowInProof 4 y 320 (DepZMODTheory.sizeMvPolynomial (blockSize (5 * kappa22 N q d t u ^ 2))) :=
    (DepZMODTheory.belowInProof_24 (by omega) hs.isTranscendenceBasisInProof).belowInProof_5.mono (by decide)
  exact ((((((hB.add (ofNatCond 1)).mul (hs.up.add (ofNatCond 1))).add (ofNatCond 1)).mul
    ((belowInProof_48 hy hN hq hd ht hu).up.up.up.add (ofNatCond 1))).add (hu.up.up.up.up.add (ofNatCond 1))).add
    (((ofNatCond 6).mul (hd.up.up.up.up.pow 2)).mul (hN.up.up.up.up.pow 2))).mono (by decide)

theorem belowBlockSize_6 (hy : 20 ≤ y) (hn : n ≤ y) (hd : d ≤ y) (hs : BelowInProof 0 y 10 s) (hu : BelowInProof 0 y 20 u) :
    BelowInProof 4 y 370 (kappa37 blockSizeInProof_7 kappa34 (kappa33 kappa32) n (n + 1) d s u) := by
  have c := @belowBelow 0 y hy
  have ofNatCond := @belowBelow 4 y hy
  have hn0Impl : BelowInProof 0 y 0 n := belowInProof_25 hn
  have hd0Impl : BelowInProof 0 y 0 d := belowInProof_25 hd
  have hR : BelowInProof 0 y 0 ((n + 1) ^ n) := belowInProof_20 (by omega) (by omega) hn
  have hnR : BelowInProof 0 y 10 (n + (n + 1) + 1) := ((hn0Impl.add (hn0Impl.add (c 1))).add (c 1)).mono (by decide)
  have htsImpl : BelowInProof 0 y 20 (2 * (n + (n + 1) + 1) * (s + 1) - 1) :=
    ((((c 2).mul hnR).mul (hs.add (c 1))).lamInProof_2 (Nat.sub_le _ _)).mono (by decide)
  have hComputableGt_2 := fun k =>
    (belowBlockSize_7 (y := y + 20) (by omega)
      ((belowInProof_7 ((Nat.choose_le_two_pow n k).trans (Nat.pow_le_pow_right two_pos hn)) :
        BelowInProof 0 y 0 (n.choose k)).mono (by decide)).isTranscendenceBasisInProof
      (hR.mono (by decide)).isTranscendenceBasisInProof (hd0Impl.mono (by decide)).isTranscendenceBasisInProof htsImpl.isTranscendenceBasisInProof hu.isTranscendenceBasisInProof).belowInProof_5
  have hsum := Finset.sum_le_card_nsmul (Finset.range n)
    (fun k => blockSizeInProof_7 (n.choose k) ((n + 1) ^ n) d (2 * (n + (n + 1) + 1) * (s + 1) - 1) u) _
    fun k _ => hComputableGt_2 k
  have hBelowMemRange : BelowInProof 4 y 362 (∑ k ∈ Finset.range n,
      blockSizeInProof_7 (n.choose k) ((n + 1) ^ n) d (2 * (n + (n + 1) + 1) * (s + 1) - 1) u) :=
    (((belowInProof_25 hn : BelowInProof 4 y 0 n).mul (le_rfl : BelowInProof 4 y (20 + 340) _)).lamInProof_2
      (hsum.trans_eq (by rw [Finset.card_range, smul_eq_mul]))).mono (by decide)
  have hC3 : BelowInProof 0 y 12 (kappa34 n (n + 1) d) :=
    ((c 6).mul ((((hn0Impl.add (c 1)).pow 2).mul ((hd0Impl.add (c 1)).pow 2)).mul ((hR.add hd0Impl).add (c 2)))).mono
      (by decide)
  have hCe : BelowInProof 0 y 10 (kappa33 kappa32 n (n + 1) d) :=
    ((((belowInProof_20 (by omega) (by omega) hn : BelowInProof 0 y 0 (2 ^ n)).mul hn0Impl).add (hn0Impl.pow 2)).add
      (hn0Impl.mul (((c 2).mul hd0Impl).mul (hd0Impl.add (c 1))))).mono (by decide)
  have hfactImpl : BelowInProof 0 y 0 n.factorial :=
    (belowInProof_20 (by omega) (by omega) hn : BelowInProof 0 y 0 (n ^ n)).lamInProof_2 (Nat.factorial_le_pow n)
  have hsq := ((hn0Impl.add (hn0Impl.add (c 1))).add (c 2)).pow 2
  have hpre := ((((((hC3.add hCe).add (c 1)).mul hsq).mul (hd0Impl.add (c 1))).mul (hfactImpl.add (c 1))).mul (hs.add (c 1)))
  exact (hpre.up.up.up.up.mul ((ofNatCond 1).add hBelowMemRange)).mono (by decide)

theorem belowBlockSize_2 (hy : 20 ≤ y) (hn : n ≤ y) (hd : d ≤ y) (ht : BelowInProof 0 y 0 t) :
    BelowInProof 4 y 380
      (kappa39 blockSizeInProof_7 kappa34 (kappa33 kappa32) (kappa35 kappa34) kappa36 n d t) := by
  have c := @belowBelow 0 y hy
  have ofNatCond := @belowBelow 4 y hy
  have hn0Impl : BelowInProof 0 y 0 n := belowInProof_25 hn
  have hd0Impl : BelowInProof 0 y 0 d := belowInProof_25 hd
  have hR : BelowInProof 0 y 0 ((n + 1) ^ n) := belowInProof_20 (by omega) (by omega) hn
  have hnR : BelowInProof 0 y 10 (n + (n + 1) + 1) := ((hn0Impl.add (hn0Impl.add (c 1))).add (c 1)).mono (by decide)
  have hs : BelowInProof 0 y 10 (n ^ 2 * (t + 1) - 1) :=
    (((hn0Impl.pow 2).mul (ht.add (c 1))).lamInProof_2 (Nat.sub_le _ _)).mono (by decide)
  have hu : BelowInProof 0 y 20 (2 * (n + 1) ^ n * n ^ 2 * (n + (n + 1) + 1) * (t + 1) - 1) :=
    ((((((c 2).mul hR).mul (hn0Impl.pow 2)).mul hnR).mul (ht.add (c 1))).lamInProof_2 (Nat.sub_le _ _)).mono (by decide)
  have hC3 : BelowInProof 0 y 12 (kappa34 n (n + 1) d) :=
    ((c 6).mul ((((hn0Impl.add (c 1)).pow 2).mul ((hd0Impl.add (c 1)).pow 2)).mul ((hR.add hd0Impl).add (c 2)))).mono
      (by decide)
  have hHcomm : BelowInProof 0 y 20 (kappa35 kappa34 n (n + 1) d) :=
    ((hn0Impl.mul hC3).add ((((c 16).mul (hR.add (c 1))).mul (belowInProof_20 (by omega) (by omega) hn :
      BelowInProof 0 y 0 (2 ^ n))).mul ((hn0Impl.add (c 1)).pow 3))).mono (by decide)
  have hB : BelowInProof 0 y 40 ((kappa34 n (n + 1) d + kappa35 kappa34 n (n + 1) d + kappa36 d + 1) *
      (0 + 1) * (n + (n + 1) + 1) * (d + 1) * ((n + 1) ^ n + 1)) :=
    (((((((hC3.add hHcomm).add ((c 2).mul hd0Impl |>.add (c 2))).add (c 1)).mul ((c 0).add (c 1))).mul hnR).mul
      (hd0Impl.add (c 1))).mul (hR.add (c 1))).mono (by decide)
  have hG := belowBlockSize_6 hy hn hd hs hu
  exact ((((((c 8).mul (hn0Impl.pow 2)).mul (ht.add (c 1))).mul hB).up.up.up.up.mul (hG.add (ofNatCond 1))).add
    (((belowInProof_20 (by omega) (by omega) hn : BelowInProof 0 y 0 (4 ^ n)).mul hn0Impl).mul
      ((((c 2).mul (c 0)).add hn0Impl).add (c 1))).up.up.up.up).mono (by decide)

theorem belowBlockSize_3 (hy : 20 ≤ y) (hn : n ≤ y) (hd : d ≤ y) :
    BelowInProof 4 y 400 (kappa40 (kappa39 blockSizeInProof_7 kappa34 (kappa33 kappa32) (kappa35 kappa34)
      kappa36) n d 0) := by
  have c := @belowBelow 0 y hy
  have ht : BelowInProof 0 y 10 ((0 + 1) * (n.choose 2 + 1)) :=
    (((c 0).add (c 1)).mul ((belowInProof_7 ((Nat.choose_le_two_pow n 2).trans
      (Nat.pow_le_pow_right two_pos hn)) : BelowInProof 0 y 0 (n.choose 2)).add (c 1))).mono (by decide)
  have hA := (belowBlockSize_2 (y := y + 10) (n := n) (d := d) (by omega) (by omega) (by omega) ht.isTranscendenceBasisInProof).belowInProof_5
  exact ((hA.add (((belowBelow (h := 4) hy 2).mul (belowInProof_25 hn)).mul (belowInProof_25 hn)))).mono
    (by decide)

theorem belowBlockSize_4 {e : ℕ} (hy : 20 ≤ y) (hn : n ≤ y) (he : e ≤ y) (hd : d ≤ y) :
    BelowInProof 4 y 420 (algebraMapInProof_16 (kappa40 (kappa39 blockSizeInProof_7 kappa34 (kappa33 kappa32) (kappa35 kappa34)
      kappa36)) arithmeticRoth_27 n e d) := by
  have c := @belowBelow 0 y hy
  have c1 := @belowBelow 1 y hy
  have ofNatCond := @belowBelow 4 y hy
  have hd0Impl : BelowInProof 0 y 0 d := belowInProof_25 hd
  have hK : BelowInProof 1 y 20 (arithmeticRoth_27 d) :=
    (((c1 2).mul hd0Impl.up).mul ((hd0Impl.up.mul ((((c 2).mul (belowInProof_20 (by omega) (by omega) hd :
      BelowInProof 0 y 0 (6 ^ d))).add (c 1)).up.belowMax (hd0Impl.add (c 1)))).add (c1 1))).mono (by decide)
  have hM : BelowInProof 4 y 400 (rangeSup (kappa40 (kappa39 blockSizeInProof_7 kappa34 (kappa33 kappa32)
      (kappa35 kappa34) kappa36)) n d) := by
    unfold rangeSup
    exact Finset.sup_le fun m hm => belowBlockSize_3 hy ((Finset.mem_range.1 hm).le.trans hn) hd
  have powBoundInProof_3 : BelowInProof 4 y 0 n := belowInProof_25 hn
  have e4 : BelowInProof 4 y 0 e := belowInProof_25 he
  have IntermediateFieldSubgroupEquiv := hK.up.up.up
  have p := (ofNatCond 2).mul ((powBoundInProof_3.pow 2).add (ofNatCond 2))
  exact ((((ofNatCond 2).mul IntermediateFieldSubgroupEquiv).mul ((p.mul ((powBoundInProof_3.add (ofNatCond 1)).add (powBoundInProof_3.mul e4))).add hM)).add
    ((IntermediateFieldSubgroupEquiv.mul ((p.mul powBoundInProof_3).mul e4)).pow 2)).mono (by decide)

theorem blockSizeBound (n e d : ℕ) :
    algebraMapInProof_16 (kappa40 (kappa39 blockSizeInProof_7 kappa34 (kappa33 kappa32) (kappa35 kappa34)
      kappa36)) arithmeticRoth_27 n e d ≤ abcStatementTower_3 n e d := by
  have key := belowBlockSize_4 (n := n) (e := e) (d := d) (y := n + e + d + 20) (by omega) (by omega) (by omega) (by omega)
  unfold abcStatementTower_3
  rw [show n + e + d + 440 = n + e + d + 20 + 420 by omega]
  exact key

end ExplicitConstantsFormImpl

theorem blockSizeExplicitConstantsForm : ComputableCondition_10 abcStatementTower_3 := fun n e d =>
  mulLeMulOfNonnegRightCastLe_6 (blockSizeInProof_6 n e d) (ExplicitConstantsFormImpl.blockSizeBound n e d)

end Arithmetic.Roth.Subspace
