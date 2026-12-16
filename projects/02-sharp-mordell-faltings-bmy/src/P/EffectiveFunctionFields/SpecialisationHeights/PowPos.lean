import P.EffectiveFunctionFields.SpecialisationHeights.ValuationConditionCondition
import P.EffectiveFunctionFields.SpecialisationHeights.Height

namespace Arithmetic.MilnorWood.Cone.SystemIterateTheory
open Arithmetic.V.EffectiveForm

private theorem bStrictBound_2 {G : ℕ → ℕ} (hG : ValuationCondition G) (b : ℕ) : b < G b := by
  have : b + 2 ≤ (b + 2) ^ (b + 2) := Nat.le_self_pow (by omega) _
  have := hG.2 b; omega

private theorem bLePow {G : ℕ → ℕ} (hG : ValuationCondition G) (i b : ℕ) : b ≤ G^[i] b := by
  induction i with
  | zero => exact le_rfl
  | succ i ih => rw [Function.iterate_succ_apply']; exact ih.trans (bStrictBound_2 hG _).le

private theorem powBoundInProof_6 {G : ℕ → ℕ} (hG : ValuationCondition G) {i j b b' : ℕ} (hij : i ≤ j) (hb : b ≤ b') :
    G^[i] b ≤ G^[j] b' := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij
  rw [Function.iterate_add_apply]
  exact hG.1.iterate i (hb.trans (bLePow hG k b'))

private theorem xLePow_4 {G : ℕ → ℕ} (hG : ValuationCondition G) {i j b x : ℕ} (hx : x ≤ G^[i] b) (hij : i ≤ j) : x ≤ G^[j] b :=
  hx.trans (powBoundInProof_6 hG hij le_rfl)

private theorem powBoundInProof_1117 {G : ℕ → ℕ} (hG : ValuationCondition G) {i b x y : ℕ} (hx : x ≤ G^[i] b + 2) (hy : y ≤ G^[i] b + 2) :
    x ^ y ≤ G^[i + 1] b := by
  rw [Function.iterate_succ_apply']
  exact ((Nat.pow_le_pow_left hx y).trans (Nat.pow_le_pow_right (by omega) hy)).trans (hG.2 _)

private theorem derivIdealSheafIterate_pow_le {G : ℕ → ℕ} (hG : ValuationCondition G) {i b x y : ℕ} (hx : x ≤ G^[i] b) (hy : y ≤ G^[i] b) :
    x ^ y ≤ G^[i + 1] b := powBoundInProof_1117 hG (by omega) (by omega)

private theorem mulLeMax {G : ℕ → ℕ} (hG : ValuationCondition G) {i b x y : ℕ} (hx : x ≤ G^[i] b) (hy : y ≤ G^[i] b) :
    x * y ≤ G^[i + 1] b :=
  le_trans (by nlinarith [Nat.mul_le_mul hx hy]) (powBoundInProof_1117 hG (i := i) (b := b) (y := 2) le_rfl (by omega))

private theorem add_memInProof {G : ℕ → ℕ} (hG : ValuationCondition G) {i b x y : ℕ} (hx : x ≤ G^[i] b) (hy : y ≤ G^[i] b) :
    x + y ≤ G^[i + 1] b :=
  le_trans (by nlinarith) (powBoundInProof_1117 hG (i := i) (b := b) (y := 2) le_rfl (by omega))

private theorem factorialLeExp {G : ℕ → ℕ} (hG : ValuationCondition G) {i b x : ℕ} (hx : x ≤ G^[i] b) :
    x.factorial ≤ G^[i + 1] b :=
  x.factorial_le_pow.trans (derivIdealSheafIterate_pow_le hG hx hx)

private theorem powBoundInProof_4 {G : ℕ → ℕ} (hG : ValuationCondition G) {i b x : ℕ} (hx : x ≤ G^[i] b) : G x ≤ G^[i + 1] b := by
  rw [Function.iterate_succ_apply']
  exact hG.1 hx

private theorem addBound_731 {G : ℕ → ℕ} (hG : ValuationCondition G) {s : ℕ} (hs : 1 ≤ s) : s + 5 ≤ G s := by
  refine le_trans ?_ (hG.2 s)
  have h2 : (s + 2) ^ 2 ≤ (s + 2) ^ (s + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  nlinarith

theorem powPos_12 {G : ℕ → ℕ} (hG : ValuationCondition G) {Q : System} {s n i : ℕ} (hQ : Q.CardNatAbsCondition s) (hn : n ≤ s)
    (hi : i ≤ (n + 3) * Q.W) (hW : 0 < Q.W) :
    0 < (s * ((n + 5) * Q.E + 1) * Q.existsLogCard s + (n + 5) * Q.E + 1) * Q.W ∧
    0 < (s * ((n + 5) * Q.E + 1) * Q.existsLogCard s + i) * Q.W ∧
    s * ((s * ((n + 5) * Q.E + 1) * Q.existsLogCard s + (n + 5) * Q.E + 1) * Q.W) ≤
      (s + 1) * ((s * ((n + 5) * Q.E + 1) * Q.existsLogCard s + i) * Q.W) ∧
    (s * ((n + 5) * Q.E + 1) * Q.existsLogCard s + (n + 5) * Q.E + 1) * Q.W ≤ G^[10] s ∧
    G (s + Q.W + (s * ((n + 5) * Q.E + 1) * Q.existsLogCard s + i) * Q.W) ≤ G^[10] s ∧
    ∀ L ≤ G^[11] s, (s * ((n + 5) * Q.E + 1) * Q.existsLogCard s + (n + 5) * Q.E + 1) * Q.W * L +
      (s * ((n + 5) * Q.E + 1) * Q.existsLogCard s + i) * Q.W * L + L ≤ G^[14] s := by
  obtain ⟨heightLeFinrank, -⟩ := hQ
  have hWs : Q.W ≤ s := by omega
  have hNsImpl : Q.N ≤ s := by omega
  have submoduleSpanInProof_53 : Q.E ≤ s := by omega
  have hs1 : 1 ≤ s := by omega
  have hMulPosIdentity_9 : 0 < Q.existsLogCard s := Nat.mul_pos hW (Nat.factorial_pos _)
  set K := (n + 5) * Q.E + 1 with hK
  set lv := Q.existsLogCard s with hlv
  have decayLog : s + 5 ≤ G^[1] s := addBound_731 hG hs1
  have l1 : ∀ x, x ≤ s + 5 → x ≤ G^[1] s := fun x hx => hx.trans decayLog
  have hA1 : (Q.N + 1) ^ (s + 1) ≤ G^[2] s := derivIdealSheafIterate_pow_le hG (l1 _ (by omega)) (l1 _ (by omega))
  have hA2 : (Q.N + 1) ^ (s + 1) * (s + 1) ≤ G^[3] s := mulLeMax hG hA1 (xLePow_4 hG (l1 _ (by omega)) (by norm_num))
  have hA3 : ((Q.N + 1) ^ (s + 1) * (s + 1)).factorial ≤ G^[4] s := factorialLeExp hG hA2
  have hL : lv ≤ G^[5] s := mulLeMax hG (xLePow_4 hG (l1 _ (by omega)) (by norm_num)) hA3
  have hK1 : (n + 5) * Q.E ≤ G^[2] s := mulLeMax hG (l1 _ (by omega)) (l1 _ (by omega))
  have hK2 : K ≤ G^[3] s := add_memInProof hG hK1 (xLePow_4 hG (l1 _ (by omega)) (by norm_num))
  have hJImpl : s * K ≤ G^[4] s := mulLeMax hG (xLePow_4 hG (l1 _ (by omega)) (by norm_num)) hK2
  have hMulEqLeMulOfOneLeRight_2 : s * K * lv ≤ G^[6] s := mulLeMax hG (xLePow_4 hG hJImpl (by norm_num)) hL
  have hM1 : s * K * lv + (n + 5) * Q.E + 1 ≤ G^[7] s := by
    have := add_memInProof hG hMulEqLeMulOfOneLeRight_2 (xLePow_4 hG hK2 (by norm_num))
    rw [hK] at this; omega
  have hM : (s * K * lv + (n + 5) * Q.E + 1) * Q.W ≤ G^[8] s :=
    mulLeMax hG hM1 (xLePow_4 hG (l1 _ (by omega)) (by norm_num))
  have hi2Impl : i ≤ G^[6] s := xLePow_4 hG (hi.trans (mulLeMax hG (l1 _ (by omega)) (l1 _ (by omega)))) (by norm_num)
  have he : (s * K * lv + i) * Q.W ≤ G^[8] s :=
    mulLeMax hG (add_memInProof hG hMulEqLeMulOfOneLeRight_2 hi2Impl) (xLePow_4 hG (l1 _ (by omega)) (by norm_num))
  have hPowIdentity_642 : s + Q.W + (s * K * lv + i) * Q.W ≤ G^[9] s :=
    add_memInProof hG (xLePow_4 hG (add_memInProof hG (l1 _ (by omega)) (l1 _ (by omega))) (by norm_num)) he
  refine ⟨Nat.mul_pos (by omega) hW, Nat.mul_pos ?_ hW, ?_, xLePow_4 hG hM (by norm_num), powBoundInProof_4 hG hPowIdentity_642, ?_⟩
  · have : 0 < s * K * lv := Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) hMulPosIdentity_9
    omega
  · have h1 : s * K ≤ s * K * lv := Nat.le_mul_of_pos_right _ hMulPosIdentity_9
    have h2 : s * (s * K * lv + (n + 5) * Q.E + 1) ≤ (s + 1) * (s * K * lv + i) := by
      have : s * (s * K * lv + (n + 5) * Q.E + 1) = s * (s * K * lv) + s * K := by rw [hK]; ring
      rw [this]; nlinarith
    calc s * ((s * K * lv + (n + 5) * Q.E + 1) * Q.W) = s * (s * K * lv + (n + 5) * Q.E + 1) * Q.W := by ring
      _ ≤ (s + 1) * (s * K * lv + i) * Q.W := Nat.mul_le_mul_right _ h2
      _ = (s + 1) * ((s * K * lv + i) * Q.W) := by ring
  · intro L frameInProof_16
    have hSin := xLePow_4 hG hM (show 8 ≤ 11 by norm_num)
    have hIterateSuccApply := xLePow_4 hG he (show 8 ≤ 11 by norm_num)
    have := add_memInProof hG (add_memInProof hG (mulLeMax hG hSin frameInProof_16) (mulLeMax hG hIterateSuccApply frameInProof_16)) (xLePow_4 hG frameInProof_16 (show 11 ≤ 13 by norm_num))
    exact this

end Arithmetic.MilnorWood.Cone.SystemIterateTheory
