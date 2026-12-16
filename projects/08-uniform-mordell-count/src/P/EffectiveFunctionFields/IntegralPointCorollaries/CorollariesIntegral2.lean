module
public import P.EffectiveFunctionFields.DivisorialForms.IterateIterateSuccApply

@[expose] public section

namespace Corollaries.Integral
open Arithmetic.V.EffectiveForm

def corollariesIntegral_6 (G : ℕ → ℕ) (d H : ℕ) : ℕ :=
  let g := 10 ^ 4 * (40400 * (G d + 1) + 1)
  let B := 25 + 6 * H + 4 * G g
  let D := G d * (1 + 10100 * (1 + B) + H)
  2 * G g + 20 + G (d + 100 * (1 + 10100 * (1 + B) + (10100 * (1 + B) + H + 2 * D + 2 * G g + 10))) ^ 2

private lemma xLePow_4 {G : ℕ → ℕ} (hG : ValuationCondition G) {b x i : ℕ} (j : ℕ) (hx : x ≤ G^[i] b)
    (hij : i ≤ j := by norm_num) : x ≤ G^[j] b :=
  hx.trans ((iterateSuccPos G hG).2.2.2.1 i j b b hij le_rfl)

private lemma corollariesIntegral_8 {G : ℕ → ℕ} (hG : ValuationCondition G) (b c : ℕ) (hc : c ≤ 10 ^ 9 := by norm_num) :
    c ≤ G^[3] b :=
  hc.trans ((iterateSuccPos G hG).2.2.2.2.2.1 b)

private lemma addLeMax {G : ℕ → ℕ} (hG : ValuationCondition G) {b x y i j : ℕ} (k : ℕ) (hx : x ≤ G^[i] b)
    (hy : y ≤ G^[j] b) (hi : i ≤ k := by norm_num) (hj : j ≤ k := by norm_num) : x + y ≤ G^[k + 1] b :=
  ((iterateSuccPos G hG).2.2.2.2.1 k b x y (xLePow_4 hG k hx hi) (xLePow_4 hG k hy hj)).1

private lemma mulLeMax_2 {G : ℕ → ℕ} (hG : ValuationCondition G) {b x y i j : ℕ} (k : ℕ) (hx : x ≤ G^[i] b)
    (hy : y ≤ G^[j] b) (hi : i ≤ k := by norm_num) (hj : j ≤ k := by norm_num) : x * y ≤ G^[k + 1] b :=
  ((iterateSuccPos G hG).2.2.2.2.1 k b x y (xLePow_4 hG k hx hi) (xLePow_4 hG k hy hj)).2.1

private lemma powLeMax_4 {G : ℕ → ℕ} (hG : ValuationCondition G) {b x y i j : ℕ} (k : ℕ) (hx : x ≤ G^[i] b)
    (hy : y ≤ G^[j] b) (hi : i ≤ k := by norm_num) (hj : j ≤ k := by norm_num) : x ^ y ≤ G^[k + 1] b :=
  ((iterateSuccPos G hG).2.2.2.2.1 k b x y (xLePow_4 hG k hx hi) (xLePow_4 hG k hy hj)).2.2.1

private lemma powBoundInProof_131 {G : ℕ → ℕ} (hG : ValuationCondition G) {b x i : ℕ} (k : ℕ) (hx : x ≤ G^[i] b)
    (hi : i ≤ k := by norm_num) : G x ≤ G^[k + 1] b :=
  ((iterateSuccPos G hG).2.2.2.2.1 k b x x (xLePow_4 hG k hx hi)
    (xLePow_4 hG k hx hi)).2.2.2.2.2

theorem addBound_386 {G G' : ℕ → ℕ} (h : Lift G G') (d H : ℕ) :
    d * (corollariesIntegral_6 G d H + 1) + 5 ≤ G' (d + H) := by
  obtain ⟨hG, hG'⟩ := h
  have hd : d ≤ G^[0] (d + H) := Nat.le_add_right d H
  have hH : H ≤ G^[0] (d + H) := Nat.le_add_left H d
  have differentiableAtInProof_33 : G d ≤ G^[0 + 1] (d + H) := powBoundInProof_131 hG 0 hd
  have hg : 10 ^ 4 * (40400 * (G d + 1) + 1) ≤ G^[6 + 1] (d + H) :=
    mulLeMax_2 hG 6 (corollariesIntegral_8 hG _ (10 ^ 4)) (addLeMax hG 5
      (mulLeMax_2 hG 4 (corollariesIntegral_8 hG _ 40400) (addLeMax hG 3 differentiableAtInProof_33 (corollariesIntegral_8 hG _ 1)))
      (corollariesIntegral_8 hG _ 1))
  have hFInProof : G (10 ^ 4 * (40400 * (G d + 1) + 1)) ≤ G^[7 + 1] (d + H) := powBoundInProof_131 hG 7 hg
  have hB : 25 + 6 * H + 4 * G (10 ^ 4 * (40400 * (G d + 1) + 1)) ≤ G^[9 + 1] (d + H) :=
    addLeMax hG 9 (addLeMax hG 4 (corollariesIntegral_8 hG _ 25)
      (mulLeMax_2 hG 3 (corollariesIntegral_8 hG _ 6) hH)) (mulLeMax_2 hG 8 (corollariesIntegral_8 hG _ 4) hFInProof)
  simp only [corollariesIntegral_6]
  generalize 10 ^ 4 * (40400 * (G d + 1) + 1) = g at hFInProof hB ⊢
  generalize 25 + 6 * H + 4 * G g = B at hB ⊢
  have hB' : 10100 * (1 + B) ≤ G^[11 + 1] (d + H) :=
    mulLeMax_2 hG 11 (corollariesIntegral_8 hG _ 10100) (addLeMax hG 10 (corollariesIntegral_8 hG _ 1) hB)
  have hA : 1 + 10100 * (1 + B) ≤ G^[12 + 1] (d + H) := addLeMax hG 12 (corollariesIntegral_8 hG _ 1) hB'
  have hD : G d * (1 + 10100 * (1 + B) + H) ≤ G^[14 + 1] (d + H) :=
    mulLeMax_2 hG 14 differentiableAtInProof_33 (addLeMax hG 13 hA hH)
  generalize G d * (1 + 10100 * (1 + B) + H) = D at hD ⊢
  have h2g : 2 * G g ≤ G^[8 + 1] (d + H) := mulLeMax_2 hG 8 (corollariesIntegral_8 hG _ 2) hFInProof
  have hE : 10100 * (1 + B) + H + 2 * D + 2 * G g + 10 ≤ G^[18 + 1] (d + H) :=
    addLeMax hG 18 (addLeMax hG 17 (addLeMax hG 16 (addLeMax hG 12 hB' hH)
      (mulLeMax_2 hG 15 (corollariesIntegral_8 hG _ 2) hD)) h2g) (corollariesIntegral_8 hG _ 10)
  have hsq : G (d + 100 * (1 + 10100 * (1 + B) + (10100 * (1 + B) + H + 2 * D + 2 * G g + 10))) ^ 2 ≤
      G^[23 + 1] (d + H) :=
    powLeMax_4 hG 23 (powBoundInProof_131 hG 22 (addLeMax hG 21 hd (mulLeMax_2 hG 20
      (corollariesIntegral_8 hG _ 100) (addLeMax hG 19 hA hE)))) (corollariesIntegral_8 hG _ 2)
  have hS := addLeMax hG 24 (addLeMax hG 9 h2g (corollariesIntegral_8 hG _ 20)) hsq
  have hT := addLeMax hG 27 (mulLeMax_2 hG 26 hd (addLeMax hG 25 hS
    (corollariesIntegral_8 hG _ 1))) (corollariesIntegral_8 hG (d + H) 5)
  exact (xLePow_4 hG 99 hT).trans (hG' _)

end Corollaries.Integral
