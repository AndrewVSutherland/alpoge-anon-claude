import P.AbcPolynomialMethod.SubspaceTheoremEstimates.CCComputable
import P.AbcPolynomialMethod.SubspaceTheoremHeights.SingleBound
import P.AbcPolynomialMethod.AuxiliaryPolynomialHouses.AddGt
import P.AbcPolynomialMethod.AuxiliaryPolynomialHouses.MatrixDerivationCondition
import P.AbcPolynomialMethod.SubspaceTheoremEstimates.ReplacePLift
import P.AbcPolynomialMethod.AuxiliaryPolynomialHouses.LogDiscr
import P.AbcPolynomialMethod.AuxiliaryPolynomialHouses.HdAddNonneg
import P.AbcPolynomialMethod.AuxiliaryPolynomialHouses.Unfold
import P.AbcPolynomialMethod.AuxiliaryPolynomialHouses.SqrtDiscr
import P.AbcPolynomialMethod.AuxiliaryPolynomialHouses.HsmulHbasic
import P.AbcPolynomialMethod.AuxiliaryPolynomialHouses.Ideal
import P.AbcPolynomialMethod.AuxiliaryPolynomialHouses.CountablePolynomialHNsubH
import P.AbcPolynomialMethod.EffectiveSubspaceTheorem.ExplicitBounds
import P.AbcPolynomialMethod.AuxiliaryPolynomialHouses.ArithmeticRoth
import P.AbcPolynomialMethod.AuxiliaryPolynomialWeights.HhSubmoduleRangeDsimp
import P.AbcPolynomialMethod.AuxiliaryPolynomialWeights.Subfield2
import P.AbcPolynomialMethod.AuxiliaryPolynomialHouses.ChartHcomapEq
import P.AbcPolynomialMethod.AbcOverRationals.RationalAbcTheorem

namespace ExplicitBounds.SubspaceTheorem.WittAuxiliaryPolynomial
open Arithmetic Arithmetic.Roth Arithmetic.Roth.Subspace
open AbcPolynomialMethod E E.LamIdentityAbcStatementCondition

theorem arithmeticInProof_48 : NumberFieldFinrankCondition_140 kappa28Impl :=
  countablePolynomialHNsubH_2 _ _ _ sqrtDiscr_3
    (replacePLift (finrankPosLogDiscr numberFieldEqInfinitePlace finrankPosMax))
    (hsmulHbasic_2 matrixMulVecLin neIffHcard haAffineHeight) unfoldInProof_6
        hNHd finrankPosMax

theorem arithmeticInProof_39 (aux : PrimeCharPCondition_106) (chartImpl : MatrixLinearIndependentCondition_3) : PrimeWittVectorCondition_21 :=
  explicitBounds_89 (chartHcomapEq aux chartImpl powPosOut monotoneDepFactorial
      elimInrHsupp_2
    hhSubmoduleRangeDsimp_2 chartHcomapEq_2) infinitePlaceHaveI
        arithmeticRoth_41
    elimInrHsupp_2

def explicitBounds_109 : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ :=
  arithmeticRothExplicitBounds (kappa30 fun N q d t u => (2 ^ explicitBounds_88 N q d t u + 1) * (kappa28Impl N q d t u + 1))

theorem logDiscrArithmetic (alg : PrimeWittVectorCondition_21) : NumberFieldFinrankCondition_19 explicitBounds_109 := by
  refine logDiscr_15 _ (replacePLift_2 _
      (addGt_58 (fun N q d t u hN hd => ?_)
    oneLeCastCastNonneg leSelfPowMulLeMulLeft logDiscr_10 arithmeticInProof_48 alg))
  obtain ⟨hL, hR, hs, hm, -⟩ := leSelfPowMulLeMulLeft N q d t u hN hd
  have bound := finrankBound_8 (N := N) (q := q) (d := d) (t := t) (u := u) (by omega)
  have card : Fintype.card (InrCarrierCarrier_3 N q d) < Fintype.card (InrCarrier N q d) := by
    simp only [Fintype.card_sum, Fintype.card_fin]
    omega
  have h : primeWittVector N q d t u ≤ 5 * primeWittVector N q d t u ^ 2 :=
    (Nat.le_self_pow (by norm_num) _).trans (Nat.le_mul_of_pos_left _ (by norm_num))
  generalize 5 * primeWittVector N q d t u ^ 2 = k at bound h ⊢
  have sq : k * k ≤ DiscrNeZeroZsmulEqMulTheory.explicitBounds_14 k :=
      sq k ▸ DiscrNeZeroZsmulEqMulTheory.arithmeticInProof_72.1 k
  have hk := (Nat.le_mul_self k).trans sq
  have pos := Nat.mul_pos ((Nat.zero_le _).trans_lt card) hd
  refine hJHQ (DiscrNeZeroZsmulEqMulTheory.arithmeticInProof_72.2 d _ _ _ _ k _ _ (by omega)
      (by omega) (by omega) (Nat.succ_pos _) (by omega) (by omega)
    (cardConditionArithmetic_2 _ _ Unit _ _ _ _ (by rw [Fintype.card_prod, Fintype.card_fin]) ?_ pos pos
      ((Nat.mul_le_mul (by omega) (by omega)).trans sq) (Nat.succ_pos _) (by omega) (by omega)))
    (((Nat.le_succ _).trans (Nat.le_mul_of_pos_right _ (by omega))).trans bound) bound
  rw [Fintype.card_prod, Fintype.card_fin]
  exact Nat.mul_le_mul_right d card.le

private theorem belowInProof_47 {x a y : ℕ} (h : x ≤ 2 ^ a) (ha : a ≤ 2 ^ y) : BelowInProof 0 y 0 x :=
  h.trans (Nat.pow_le_pow_right two_pos ha)

theorem belowInProof_43 {N q d t u y : ℕ} (hN : 1 ≤ N) (hy : 20 ≤ y)
    (h : explicitBounds_88 N q d (2 * t + 1) u ≤ 2 ^ y) : BelowInProof 0 y 14 (explicitBounds_109 N q d t u) := by
  have s := logMax_6 (q := q) (d := d) (t := 2 * t + 1) (u := u) hN
  obtain ⟨s₁, s₂⟩ := logMaxLePow (q := q) (d := d) (t := 2 * t + 1) (u := u) hN
  have c := @belowBelow 0 y hy
  have hQ := belowInProof_47 le_rfl h
  rw [explicitBounds_88] at h
  have hC := belowInProof_47 (y := y) (s.sqrtBound logMaxBound_2).2 (by omega)
  have hu := belowInProof_47 (y := y) s.addBound_29 (by omega)
  have hd := belowInProof_47 (y := y) ((Nat.le_succ d).trans s.cardBound_5) (by omega)
  have hN' := belowInProof_47 (y := y) s.expBound_3 (by omega)
  have hr := belowInProof_47 (y := y) s.r_le (by omega)
  have ht := (belowInProof_47 (y := y) s.wLeV (by omega)).add (c 1)
  exact BelowInProof.mono ((((((hQ.add (c 1)).mul (hC.add (c 1))).add (hu.add (c 1))).add
      (((c 6).mul (hd.pow 2)).mul
    (hN'.pow 2))).add (ht.lamInProof_2 (by omega))).add ((((c 8).mul hN').mul hr).mul ht)) (by decide)

theorem singleBoundBound {n R d t : ℕ} (hn : 2 ≤ n) : matrixBlockSize explicitBounds_109 kappa34
    (kappa33 kappa32)
    (kappa35 kappa34) (fun _ _ d => d) kappa36 n R d t ≤ singleBound n R d t := by
  obtain ⟨W, hW⟩ : ∃ W, W = (d + 1) ^ 7 * (t + 1) ^ 6 * (Nat.log 2 ((d + 1) * (t + 1)) + 1) ^ 7 :=
      ⟨_, rfl⟩
  obtain ⟨G, hG⟩ : ∃ G, G = (16 * (n + R + 1)) ^ (3 * n + 38) * W := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y, y = 109 + (Nat.log 2 G + 1) := ⟨_, rfl⟩
  have W₁ : (d + 1) * (t + 1) ≤ W := hW ▸ (Nat.mul_le_mul (Nat.le_self_pow (by norm_num) _)
    (Nat.le_self_pow (by norm_num) _)).trans (Nat.le_mul_of_pos_right _ (by positivity))
  have W₂ : d + t + 1 ≤ W := le_trans (by nlinarith only [Nat.zero_le (d * t)]) W₁
  have g₁ : (n + R + 1) ^ 2 ≤ G := hG ▸ ((Nat.pow_le_pow_left (by omega) 2).trans
    (Nat.pow_le_pow_right (by omega) (by omega))).trans (Nat.le_mul_of_pos_right _ (by omega))
  have g₂ : W ≤ G := hG ▸ Nat.le_mul_of_pos_left _ (pow_pos (by omega) _)
  have g₃ : n * n + R * n + 2 * n + R ≤ (n + R + 1) ^ 2 := by
    nlinarith only [Nat.zero_le (R * R), Nat.zero_le (R * n)]
  have s₁ : n ^ 2 * (t + 1) - 1 + 1 = n ^ 2 * (t + 1) :=
      Nat.sub_add_cancel (Nat.succ_le_of_lt (by positivity))
  have s₂ := Nat.sub_add_cancel (show 1 ≤ 2 * (n + R + 1) * (n ^ 2 * (t + 1)) from Nat.succ_le_of_lt
      (by positivity))
  have G₁ : 2 ^ 109 * G ≤ 2 ^ y := by
    rw [hy, pow_add]
    exact Nat.mul_le_mul_left _ (Nat.lt_pow_succ_log_self one_lt_two G).le
  have h : ∀ N t' u, 1 ≤ N → N ≤ 2 ^ n → t' + 1 ≤ 2 * (n + R + 1) * (n ^ 2 * (t + 1)) →
      u ≤ 2 * R ^ n * n ^ 2 * (n + R + 1) * (t + 1) →
          BelowInProof 0 y 14 (explicitBounds_109 N (R ^ n) d t' u) :=
    fun N t' u h₁ h₂ h₃ h₄ => belowInProof_43 h₁ (by omega)
      ((powLeLog_18 hn h₁ h₂ (by linarith only [h₃]) h₄).trans (by rwa [← hW, ← hG]))
  generalize explicitBounds_109 = IsUnitSubmonoidCondition at h
  have sum := Finset.sum_le_card_nsmul (Finset.range n) _ _ fun k hk => h (n.choose k)
    (2 * (n + R + 1) * (n ^ 2 * (t + 1) - 1 + 1) - 1) _ (Nat.choose_pos (Finset.mem_range.1 hk).le)
    (Nat.choose_le_two_pow n k) (by rw [s₁, s₂]) (Nat.sub_le _ 1)
  rw [Finset.card_range, smul_eq_mul] at sum
  have c := @belowBelow 0 y (by omega)
  have two : ∀ x : ℕ, x ≤ 2 ^ x := fun _ => Nat.lt_two_pow_self.le
  have pow : ∀ x : ℕ, x ^ n ≤ 2 ^ (x * n) := fun x =>
      (Nat.pow_le_pow_left (two x) n).trans_eq (pow_mul 2 x n).symm
  have hn' := belowInProof_47 (y := y) (two n) (by omega)
  have hR := belowInProof_47 (y := y) (two R) (by omega)
  have ht := belowInProof_47 (y := y) (two t) (by omega)
  have hd := belowInProof_47 (y := y) (two d) (by omega)
  have hq := belowInProof_47 (y := y) (pow R) (by omega)
  have h₂ := belowInProof_47 (y := y) (pow 2) (by omega)
  have h₄ := belowInProof_47 (y := y) (pow 4) (by omega)
  have hF := belowInProof_47 (y := y) ((Nat.factorial_le_pow n).trans (pow n)) (by omega)
  have hS := ((hn'.pow 2).mul (ht.add (c 1))).lamInProof_2 (Nat.sub_le _ 1)
  have hX := (hn'.mul (show BelowInProof 0 y 14 _ from le_rfl)).lamInProof_2 sum
  have hM : BelowInProof 0 y 12 (kappa34 n R d) := BelowInProof.mono
    ((c 6).mul ((((hn'.add (c 1)).pow 2).mul ((hd.add (c 1)).pow 2)).mul ((hq.add hd).add (c 2))))
        (by decide)
  have hΓ := BelowInProof.mono (c' := 30)
    (((((((hM.add (((h₂.mul hn').add (hn'.pow 2)).add
        (hn'.mul (((c 2).mul hd).mul (hd.add (c 1)))))).add (c 1)).mul
    (((hn'.add hR).add (c 2)).pow 2)).mul (hd.add (c 1))).mul (hF.add (c 1))).mul
        (hS.add (c 1))).mul ((c 1).add
    hX)) (by decide)
  refine le_trans (BelowInProof.mono (c' := 40)
    ((((((c 8).mul (hn'.pow 2)).mul (ht.add (c 1))).mul
        (((((((hM.add ((hn'.mul hM).add ((((c 16).mul (hq.add (c
    1))).mul h₂).mul ((hn'.add (c 1)).pow 3)))).add (((c 2).mul hd).add (c 2))).add (c 1)).mul
        (hd.add (c 1))).mul
    ((hn'.add hR).add (c 1))).mul (hd.add (c 1))).mul (hq.add (c 1)))).mul (hΓ.add (c 1))).add
        ((h₄.mul hn').mul
    ((((c 2).mul hd).add hn').add (c 1)))) (by decide))
    (Nat.pow_le_pow_right two_pos ?_)
  calc 2 ^ (y + 40) = (2 ^ 5) ^ 30 * 2 ^ Nat.log 2 G := by rw [hy]; ring
    _ ≤ (16 * (n + R + 1)) ^ 32 * G := Nat.mul_le_mul ((Nat.pow_le_pow_left (by omega) 30).trans
        (Nat.pow_le_pow_right (by omega) (by norm_num))) (Nat.pow_log_le_self 2 (by omega))
    _ = _ := by rw [hG, hW, ← mul_assoc, ← pow_add, add_comm 32]

theorem arithmeticAux (aux : PrimeCharPCondition_106) (chartImpl : MatrixLinearIndependentCondition_3) : SingleBoundCondition :=
  fun n R d t hn K _ _ hd L T infinitePlaceInProof_42 submoduleZMod_2 hF x hx h₁ h₂ =>
    arithmeticRoth_42 (logDiscrArithmetic (arithmeticInProof_39 aux chartImpl)) lamLogDiscr
        submoduleZMod_72
    infMatrixIsUnit lamLog_3 explicitBounds_90 matrixIdentity_99 matrixDetApply matrixDetApply_2 cardUniv normLePadicAlgCl
    finrankDim finrankSubmodule dGt
        logDiscr_8 heightLogHeight_2
    n R d t hn K hd L T infinitePlaceInProof_42 submoduleZMod_2 hF x hx h₁ (lt_of_le_of_lt
        (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (singleBoundBound hn))
      (zero_le_one.trans (heightLogHeight_2.2.2.2.2.2.2.1 K n R L T).2.2.2)) h₂)

end ExplicitBounds.SubspaceTheorem.WittAuxiliaryPolynomial
