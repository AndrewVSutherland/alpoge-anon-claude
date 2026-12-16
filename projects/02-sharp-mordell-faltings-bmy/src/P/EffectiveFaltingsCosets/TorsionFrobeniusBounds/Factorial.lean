module
public import P.EffectiveFunctionFields.DivisorialForms.IterateIterateSuccApply

@[expose] public section

namespace Corollaries.LogCotangent.GCondition_7
open Arithmetic.V.EffectiveForm

def factorialInProof_13 (N c g : ℕ) : ℕ := N ^ 2 * 2 ^ N * ((g + 1) * (c + 1) ^ g * 2 ^ (g + 1)) ^ N

theorem powLeLog {G G' : ℕ → ℕ} (hJImpl : ClosedConditionDimCondition 1 G G') {g n m c : ℕ} (hm : m ≤ (g + 1) ^ g)
    (hc : c ≤ ((g + 1) ^ g) ^ 2 * g) :
    (g + 1) ^ g ≤ G' g ∧ m ≤ G' (g + n) ∧ n * m * factorialInProof_13 (n * m) c g ≤ G' (g + n) := by
  have hG := hJImpl.1
  have hL : Lift G G' := ClosedConditionDimCondition.lift (i := 0) hJImpl
  obtain ⟨b, hb⟩ : ∃ b, g + n = b := ⟨_, rfl⟩
  rw [hb]
  have h0 : (g + 1) ^ g ≤ G^[1] g := by
    have a1 : (g + 1) ^ g ≤ (g + 2) ^ g := Nat.pow_le_pow_left (by omega) g
    have a2 : (g + 2) ^ g ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    exact a1.trans (a2.trans (hG.2 g))
  have hpowImpl : (g + 1) ^ g ≤ G^[1] b := h0.trans (hG.powLeSize (i := 1) (j := 1) (b := g) (b' := b) le_rfl (by omega))
  have hg1 : g ≤ G^[1] b := (by omega : g ≤ b).trans (hG.bLePow 1 b)
  have hn1 : n ≤ G^[1] b := (by omega : n ≤ b).trans (hG.bLePow 1 b)
  have h2 : 2 ≤ G^[1] b := (by omega : 2 ≤ b + 2).trans (hG.addBound_4 b)
  have h1 : 1 ≤ G^[1] b := by omega
  have hm1 : m ≤ G^[1] b := hm.trans hpowImpl
  have hN : n * m ≤ G^[2] b := hG.mulLeMax hn1 hm1
  have hm2Impl : ((g + 1) ^ g) ^ 2 ≤ G^[2] b := hG.derivIdealSheafIterate_pow_le hpowImpl h2
  have hc3 : c ≤ G^[3] b := hc.trans (hG.mulLeMax hm2Impl (hG.up hg1 (by norm_num)))
  have hc4Impl : c + 1 ≤ G^[4] b := hG.add_memInProof hc3 (hG.up h1 (by norm_num))
  have hcg : (c + 1) ^ g ≤ G^[5] b := hG.derivIdealSheafIterate_pow_le hc4Impl (hG.up hg1 (by norm_num))
  have hg2 : g + 1 ≤ G^[2] b := hG.add_memInProof hg1 h1
  have h2g : 2 ^ (g + 1) ≤ G^[3] b := hG.powLeExp hg2
  have integerInProof_24 : (g + 1) * (c + 1) ^ g ≤ G^[6] b := hG.mulLeMax (hG.up hg2 (by norm_num)) hcg
  have sumFinsuppEquivProdFinsuppInProof_2 : (g + 1) * (c + 1) ^ g * 2 ^ (g + 1) ≤ G^[7] b := hG.mulLeMax integerInProof_24 (hG.up h2g (by norm_num))
  have hN2 : (n * m) ^ 2 ≤ G^[3] b := hG.derivIdealSheafIterate_pow_le hN (hG.up h2 (by norm_num))
  have coreInProof_93 : 2 ^ (n * m) ≤ G^[3] b := hG.powLeExp hN
  have frameInProof_4 : (n * m) ^ 2 * 2 ^ (n * m) ≤ G^[4] b := hG.mulLeMax hN2 coreInProof_93
  have hBN : ((g + 1) * (c + 1) ^ g * 2 ^ (g + 1)) ^ (n * m) ≤ G^[8] b := hG.derivIdealSheafIterate_pow_le sumFinsuppEquivProdFinsuppInProof_2 (hG.up hN (by norm_num))
  have hFactorialIdentity_10 : factorialInProof_13 (n * m) c g ≤ G^[9] b := hG.mulLeMax (hG.up frameInProof_4 (by norm_num)) hBN
  have hT : n * m * factorialInProof_13 (n * m) c g ≤ G^[10] b := hG.mulLeMax (hG.up hN (by norm_num)) hFactorialIdentity_10
  exact ⟨hL.le h0 (by norm_num), hL.le hm1 (by norm_num), hL.le hT (by norm_num)⟩

end Corollaries.LogCotangent.GCondition_7
