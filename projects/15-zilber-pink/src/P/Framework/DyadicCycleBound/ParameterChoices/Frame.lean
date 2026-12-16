module
public import P.Framework.DyadicCycleBound.SortingByKeys.ColInl

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound.ClogLePowClogTheory
open Finset hPowIdentity_7 Classical
open MulUnusedSectionVarsTheory (zMod)
open W (F)
open Fintype (card)
noncomputable section

lemma valuePos_49 (w : ℕ) : 0 < logLeNatAbs w := by
  unfold logLeNatAbs; positivity

lemma powLePowLeftSuccLeSuccLe {w w' : ℕ} (e : w ≤ w') : logLeNatAbs w ≤ logLeNatAbs w' := by
  unfold logLeNatAbs; gcongr

lemma mulBoundInProof_92 (w : ℕ) : logLeNatAbs (2 * w) ≤ 8 * logLeNatAbs w := by
  unfold logLeNatAbs
  have h : Nat.log 2 (2 * w) ≤ Nat.log 2 w + 1 := by
    rcases Nat.eq_zero_or_pos w with rfl | hw
    · simp
    · rw [mul_comm, Nat.log_mul_base (by norm_num) hw.ne']
  calc (Nat.log 2 (2 * w) + 1) ^ 3 ≤ (2 * (Nat.log 2 w + 1)) ^ 3 := by gcongr; omega
    _ = 8 * (Nat.log 2 w + 1) ^ 3 := by ring

lemma clogLeMul {a : ℕ} (h : 0 < a) : 2 ^ Nat.clog 2 a ≤ 2 * a := by
  rcases Nat.lt_or_ge 1 a with ha | ha
  · have h1 := Nat.pow_pred_clog_lt_self (b := 2) (by norm_num) ha
    have h2 := Nat.clog_pos (b := 2) (by norm_num) ha
    have : 2 ^ Nat.clog 2 a = 2 * 2 ^ (Nat.clog 2 a).pred := by
      rw [← pow_succ', Nat.pred_eq_sub_one, Nat.sub_add_cancel h2]
    omega
  · obtain rfl : a = 1 := by omega
    simp

variable [V : Val] {frameInProof : Frame} {T h i : ℕ} {p q : AddBoxData} {W N τ u W' N' τ' u' k b η m : ℕ}

lemma frameInProof_40 (H : HFCondition frameInProof T h i p W N τ u) (e : p.Le q) (hF : frameInProof.Flat i (i + q.epImpl) h) : HFCondition frameInProof T h i q W N τ u := by
  intro Q J submoduleSubmonoidEnd Kv _ _ _ _ a b c d
  exact (H Q J submoduleSubmonoidEnd Kv a b c d).mono e hF

lemma frameInProof_33 (H : XB frameInProof T h i p N τ u) (e : p.Le q) (hF : frameInProof.Flat i (i + q.epImpl) h) : XB frameInProof T h i q N τ u := by
  intro J submoduleSubmonoidEnd Kv _ _ _ a b c
  exact (H J submoduleSubmonoidEnd Kv a b c).mono e hF

lemma frameInProof_27 (H : HFCondition frameInProof T h i p W N τ u) (a : W' ≤ W) (b : N' ≤ N) (c : τ' ≤ τ) (d : u' ≤ u) :
    HFCondition frameInProof T h i p W' N' τ' u' := by
  intro Q J submoduleSubmonoidEnd Kv _ _ _ _ h1 h2 h3 h4
  exact H Q J submoduleSubmonoidEnd Kv (h1.trans a) (h2.trans b) (h3.trans c) (h4.trans d)

lemma frameInProof_54 (hN : N ≤ 2 ^ k) (hb : τ + u + 2 * k + 4 ≤ b) :
    HFCondition frameInProof T h i ⟨0, 0, W * (1002 * (N * b * (k + 1) ^ 2)), 0, 0⟩ W N τ u := by
  intro Q J submoduleSubmonoidEnd Kv _ _ _ _ hQ hJImpl hAevalGt_2 hKEqPeriodPair
  refine Box.subringLinearMap ?_ fun x => SignTypeExactsCondition.inlMemInr fun g => SignTypeExactsCondition.inlMemInr fun q => SignTypeExactsCondition.adjoinEqTop _
  let := Val.aevalEqZero_2
  exact StarCastGtCondition.detLog (submoduleInProof_27 (submoduleGtProd fun q => submoduleGt_5 (submoduleInProof_126 (submoduleSubmonoidEnd := submoduleSubmonoidEnd) (Kv := Kv) hJImpl hN (by omega)) fun p => (q, p))
    (Nat.mul_le_mul_right _ hQ))

lemma frameInProof_38 (hN : N ≤ 2 ^ (2 * η)) (hu : (τ + η + 1) ^ 5 ≤ u) (hm : W * 2 ^ (2 * η) * u ≤ m)
    (H : HFCondition frameInProof T h i p (W * (2 * 2 ^ η)) (3 * 2 ^ η) η u) :
    HFCondition frameInProof T h i (p + ⟨0, 40 * m, 2 * 10 ^ 15 * m + 40 * m, 0, 0⟩) W N τ u := by
  intro Q J submoduleSubmonoidEnd Kv _ _ _ _ hQ hJImpl hAevalGt_2 hKEqPeriodPair
  have hτ : card submoduleSubmonoidEnd + η + 1 ≤ τ + η + 1 := by omega
  have h5 : (card submoduleSubmonoidEnd + η + 1) ^ 5 ≤ u := (Nat.pow_le_pow_left hτ 5).trans hu
  have h1 : card submoduleSubmonoidEnd + η + 1 ≤ u := (Nat.le_self_pow (by norm_num) _).trans h5
  have key : ∀ r ≤ u, card Q * 2 ^ (2 * η) * (card Kv + r) ≤ 2 * m := fun r hr =>
    calc card Q * 2 ^ (2 * η) * (card Kv + r) ≤ W * 2 ^ (2 * η) * (2 * u) := by gcongr; omega
      _ ≤ 2 * m := by linarith
  refine Box.use ((cardInProof_61 T η Q J submoduleSubmonoidEnd Kv (hJImpl.trans hN)).mono (s' := 2 * 10 ^ 15 * m) (a' := 40 * m) ?_ le_rfl ?_)
    (H _ _ _ _ (by simp [zMod]; gcongr) (by simp [zMod]) (by simp) hKEqPeriodPair)
  · nlinarith [key _ h5]
  · nlinarith [key _ h1]

lemma frameInProof_48 (hT : 10 ^ 8 ≤ T) (hN : N ≤ N') (h1 : 2 ^ (T / 2 + 1) ≤ N') (hu : (τ + T) ^ 12 ≤ u) (hm : N' * u ≤ m)
    (hm' : m ≤ 2 ^ T) (H : HFCondition frameInProof T h i p 3 (16 * N') T u) :
    XB frameInProof T h i (p + ⟨0, 200 * m, 200 * m + 200 * m, N' * (τ + T) ^ 11, 0⟩) N τ u := by
  intro J submoduleSubmonoidEnd Kv _ _ _ hJImpl hAevalGt_2 hKEqPeriodPair
  have finrankEqSubmodule : ∀ e ≤ 12, (card submoduleSubmonoidEnd + T) ^ e ≤ u := fun e he =>
    (Nat.pow_le_pow_left (by omega) e).trans ((Nat.pow_le_pow_right (by omega) he).trans hu)
  have dimInProof : ∀ r ≤ u, 100 * N' * (card Kv + r) ≤ 200 * m := fun r hr =>
    calc 100 * N' * (card Kv + r) ≤ 100 * N' * (2 * u) := by gcongr; omega
      _ ≤ 200 * m := by linarith
  have h2 : N' * (card submoduleSubmonoidEnd + T) ^ 8 ≤ 2 ^ T :=
    ((Nat.mul_le_mul_left _ (finrankEqSubmodule 8 (by norm_num))).trans hm).trans hm'
  have h10Impl : (card submoduleSubmonoidEnd + T) ^ 10 ≤ (τ + T) ^ 11 :=
    (Nat.pow_le_pow_left (by omega) 10).trans (Nat.pow_le_pow_right (by omega) (by norm_num))
  refine Box.use ((cardInProof_55 T N' J submoduleSubmonoidEnd Kv hT (hJImpl.trans hN) h1 h2).mono (s' := 200 * m) (α' := N' * (τ + T) ^ 11)
    (a' := 200 * m) (dimInProof _ (finrankEqSubmodule 12 le_rfl)) (Nat.mul_le_mul_left _ h10Impl) ?_) (H _ _ _ _ (by simp) (by simp) (by simp) hKEqPeriodPair)
  have := dimInProof _ (by simpa using finrankEqSubmodule 1 (by norm_num))
  linarith

end
end ArithmeticProofFramework.DyadicCycleBound.ClogLePowClogTheory
