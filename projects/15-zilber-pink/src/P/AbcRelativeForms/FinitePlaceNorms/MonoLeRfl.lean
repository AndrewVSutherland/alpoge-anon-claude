import P.AbcRelativeForms.FinitePlaceNorms.ArithmeticRelativeFormCondition

namespace Arithmetic.RelativeForm
open Arithmetic.V.GrowthSteps

section ContainsSpecialLinearTopCondition
variable {M x y i j : ℕ}

private theorem lamBound_8 (hM : 2 ≤ M) (hx : x ≤ M ^ i) (hy : y ≤ M ^ j) :
    x + y ≤ M ^ (max i j + 1) := by
  have h1 : M ^ i ≤ M ^ max i j := Nat.pow_le_pow_right (by omega) (le_max_left _ _)
  have h2 : M ^ j ≤ M ^ max i j := Nat.pow_le_pow_right (by omega) (le_max_right _ _)
  have h3 : 2 * M ^ max i j ≤ M ^ max i j * M := by
    rw [mul_comm]; exact Nat.mul_le_mul_left _ hM
  rw [pow_succ]
  omega

private theorem finrankLeMult (hx : x ≤ M ^ i) (hy : y ≤ M ^ j) : x * y ≤ M ^ (i + j) :=
  (pow_add M i j).symm ▸ Nat.mul_le_mul hx hy

private theorem powBoundInProof_680 (hx : x ≤ M ^ i) (j : ℕ) : x ^ j ≤ M ^ (i * j) :=
  (pow_mul M i j).symm ▸ Nat.pow_le_pow_left hx j

end ContainsSpecialLinearTopCondition

section CoeffCondition
variable {a s : ℕ} {G : ℕ → ℕ}

private theorem addBound_9 (hG : MonotoneCondition a G) {b x E : ℕ} (hE : E ≤ 100) (hx : x ≤ (a + b + 2) ^ E) :
    x ≤ G b := by
  have hmarkedImpl : 100 ≤ (a + 10) ^ 2 := by
    have := Nat.pow_le_pow_left (show 10 ≤ a + 10 by omega) 2
    norm_num at this ⊢
    exact this
  calc x ≤ (a + b + 2) ^ E := hx
    _ ≤ (a + b + 2) ^ ((a + 10) ^ 2) := Nat.pow_le_pow_right (by omega) (hE.trans hmarkedImpl)
    _ ≤ G b := hG.2 b

private theorem xLePow_8 (hG : MonotoneCondition a G) {x E : ℕ} (i : ℕ) (hE : E ≤ 100)
    (hx : x ≤ (a + G^[i] s + 2) ^ E) : x ≤ G^[i + 1] s := by
  rw [Function.iterate_succ_apply']
  exact addBound_9 hG hE hx

private theorem monotoneGtPow_3 (hG : MonotoneCondition a G) : Monotone fun i => G^[i] s := by
  refine monotone_nat_of_le_succ fun i => xLePow_8 hG i (E := 1) (by norm_num) ?_
  rw [pow_one]
  omega

private theorem powBoundInProof_277 (hG : MonotoneCondition a G) {x i : ℕ} (hx : x ≤ G^[i] s) : G x ≤ G^[i + 1] s := by
  rw [Function.iterate_succ_apply']
  exact hG.1 hx

private theorem lastBound {x i : ℕ} (hx : x ≤ G^[i] s) : x ≤ (a + G^[i] s + 2) ^ 1 := by
  rw [pow_one]; omega

private theorem addLePow_111 {x i : ℕ} (hx : x ≤ G^[i] s) : x + 1 ≤ (a + G^[i] s + 2) ^ 1 := by
  rw [pow_one]; omega

private theorem xLePow_17 {x i : ℕ} (hx : x ≤ a) : x ≤ (a + G^[i] s + 2) ^ 1 := by
  rw [pow_one]; omega

private theorem xLePow_38 {x i : ℕ} (hx : x ≤ 4) : x ≤ (a + G^[i] s + 2) ^ 2 := by
  have := Nat.pow_le_pow_left (show 2 ≤ a + G^[i] s + 2 by omega) 2
  norm_num at this
  omega

private theorem powBoundInProof_912 {i : ℕ} : 8 ≤ (a + G^[i] s + 2) ^ 3 := by
  have := Nat.pow_le_pow_left (show 2 ≤ a + G^[i] s + 2 by omega) 3
  norm_num at this
  exact this

end CoeffCondition

theorem monoLeRfl_5 : EffectiveFormCondition_2 := by
  intro a G G' hS s n k c N hn hk hc hN
  have hG : MonotoneCondition a G := hS.1
  have mono := monotoneGtPow_3 (s := s) hG
  have hs0 : s ≤ G^[0] s := le_rfl
  have hk0Impl : k ≤ G^[0] s := hk
  have hValuationIdentity_19 : s + a ≤ G^[1] s :=
    xLePow_8 hG 0 (by norm_num) (lamBound_8 (by omega) (lastBound hs0) (xLePow_17 le_rfl))
  have hPowIdentity_83 : s + n * k ≤ G^[1] s :=
    xLePow_8 hG 0 (by norm_num) (lamBound_8 (by omega) (lastBound hs0)
      (finrankLeMult (xLePow_17 hn) (lastBound hk0Impl)))
  have hPowEqPowBound_10 : G (s + a) ≤ G^[2] s := powBoundInProof_277 hG hValuationIdentity_19
  have hPowEqPowBound_9 : G (s + n * k) ≤ G^[2] s := powBoundInProof_277 hG hPowIdentity_83
  have hPowEqMono_5 : s + a ≤ G^[2] s := hValuationIdentity_19.trans (mono (by norm_num))
  have hk2Impl : k ≤ G^[2] s := hk0Impl.trans (mono (by norm_num))
  have B2Impl : 2 ≤ a + G^[2] s + 2 := by omega
  have p1 : 1 ≤ (a + G^[2] s + 2) ^ 0 := by simp
  have pS := lastBound (a := a) hPowEqMono_5
  have hPowOne := addLePow_111 (a := a) hPowEqMono_5
  have morMvPolynomialGt := lastBound (a := a) hPowEqPowBound_10
  have ta := finrankLeMult morMvPolynomialGt (powBoundInProof_680 hPowOne 2)
  have algebraMapIdentity_3 := lamBound_8 B2Impl (lamBound_8 B2Impl p1 ta) (finrankLeMult pS hPowOne)
  have mapMulMulNeZeroEq := lamBound_8 B2Impl (finrankLeMult hPowOne algebraMapIdentity_3) ta
  have hq3 : V.EffectiveForm.ModelProximityRelations.EffectiveFormLiftCondition.hcoverInProof G (s + a) + (s + a) + n * k ≤ G^[3] s :=
    xLePow_8 hG 2 (by norm_num) (lamBound_8 B2Impl (lamBound_8 B2Impl mapMulMulNeZeroEq pS)
      (finrankLeMult (xLePow_17 hn) (lastBound hk2Impl)))
  have hPowIdentity_112 : G (s + n * k) + (s + a) ≤ G^[3] s :=
    xLePow_8 hG 2 (by norm_num) (lamBound_8 B2Impl (lastBound hPowEqPowBound_9) pS)
  have extInProof_11 : N ≤ G^[4] s := hN.trans (powBoundInProof_277 hG hq3)
  have hPowEqPowBound_11 : G (G (s + n * k) + (s + a)) ≤ G^[4] s := powBoundInProof_277 hG hPowIdentity_112
  have hPowEqMono_2 : s + a ≤ G^[4] s := hValuationIdentity_19.trans (mono (by norm_num))
  have hPowEqMono_11 : G (s + n * k) ≤ G^[4] s := hPowEqPowBound_9.trans (mono (by norm_num))
  have hSBound_4 : s ≤ G^[4] s := hs0.trans (mono (by norm_num))
  have hc4Impl : c ≤ G^[4] s := hc.trans (hs0.trans (mono (by norm_num)))
  have MvPowerSeriesMonomialCondition : 2 ≤ a + G^[4] s + 2 := by omega
  have r1 : 1 ≤ (a + G^[4] s + 2) ^ 0 := by simp
  have hPowOne_2 := addLePow_111 (a := a) hPowEqMono_2
  have lamIdentityMatrix := lastBound (a := a) extInProof_11
  have hSideEqBy_3 : G (G (s + n * k) + (s + a)) + N + (s + a + 1) ^ 4 + G (s + n * k) +
      8 * (s + a + 1) ^ 2 ≤ G^[5] s :=
    xLePow_8 hG 4 (by norm_num) (lamBound_8 MvPowerSeriesMonomialCondition (lamBound_8 MvPowerSeriesMonomialCondition (lamBound_8 MvPowerSeriesMonomialCondition
      (lamBound_8 MvPowerSeriesMonomialCondition (lastBound hPowEqPowBound_11) lamIdentityMatrix) (powBoundInProof_680 hPowOne_2 4)) (lastBound hPowEqMono_11))
      (finrankLeMult powBoundInProof_912 (powBoundInProof_680 hPowOne_2 2)))
  have hPowIdentity_310 : c + 3 + (4 * N + 1) * s + 1 ≤ G^[5] s :=
    xLePow_8 hG 4 (by norm_num) (lamBound_8 MvPowerSeriesMonomialCondition (lamBound_8 MvPowerSeriesMonomialCondition (lamBound_8 MvPowerSeriesMonomialCondition (lastBound hc4Impl)
      (xLePow_38 (by norm_num))) (finrankLeMult (lamBound_8 MvPowerSeriesMonomialCondition
        (finrankLeMult (xLePow_38 (by norm_num)) lamIdentityMatrix) r1) (lastBound hSBound_4))) r1)
  have hPowBoundIdentity_11 := powBoundInProof_277 hG hSideEqBy_3
  have hPowEqMono_12 : c + 3 + (4 * N + 1) * s + 1 ≤ G^[6] s := hPowIdentity_310.trans (mono (by norm_num))
  have h7 := xLePow_8 hG 6 (by norm_num) (lamBound_8 (by omega) (lastBound hPowBoundIdentity_11) (lastBound hPowEqMono_12))
  exact (h7.trans (mono (by norm_num : 7 ≤ 9))).trans (hS.2 s)

end Arithmetic.RelativeForm
