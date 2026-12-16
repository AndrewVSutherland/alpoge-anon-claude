module
public import P.DiophantineApplications.PlaneModelHeights.LiftCondition

@[expose] public section

noncomputable section
namespace Corollaries.Curves
open NumberField Module Polynomial Arithmetic.V.EffectiveForm

private lemma mulBoundInProof_35 {G : ℕ → ℕ} (hG : ValuationCondition G) (x : ℕ) : 2 * x ≤ G x :=
  calc 2 * x ≤ (x + 2) ^ 2 := by nlinarith
    _ ≤ (x + 2) ^ (x + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ G x := hG.2 x

private lemma idLeG_2 {G : ℕ → ℕ} (hG : ValuationCondition G) : id ≤ G := fun x =>
  (Nat.le_mul_of_pos_left x two_pos).trans (mulBoundInProof_35 hG x)

private lemma addBound_618 {G G' : ℕ → ℕ} (hL : Lift G G') {n d g : ℕ} (hg : g ≤ G n) :
    G (g + d) + G n ≤ G' (n + d) := by
  obtain ⟨hG, hG'⟩ := hL
  have hidImpl := idLeG_2 hG
  set b := n + d
  have hn : G n ≤ G b := hG.1 (by omega)
  have hb : b ≤ G b := hidImpl b
  have h1 : g + d ≤ G (G b) :=
    calc g + d ≤ 2 * G b := by omega
      _ ≤ G (G b) := mulBoundInProof_35    hG _
  have h2 : G (g + d) ≤ G^[3] b := by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_one]
    exact hG.1 h1
  have h3 : G n ≤ G^[3] b := hn.trans (by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_one]
    exact hG.1 (hb.trans (hidImpl _)))
  calc G (g + d) + G n ≤ 2 * G^[3] b := by omega
    _ ≤ G^[4] b := by rw [Function.iterate_succ_apply']; exact mulBoundInProof_35 hG _
    _ ≤ G^[99] b := Function.monotone_iterate_of_id_le hidImpl (by norm_num) b
    _ ≤ G' b := hG' b

theorem liftCondition_151 : LiftCondition_79 := by
  intro G G' hL hP hU n F _ _ K _ _ P t y hC hg hM hD primeInProof_32
  obtain ⟨aevalElim_16, hgen⟩ := hP F K P t y n hC hM hD
  calc {p : F × F | P.evalEval p.1 p.2 = 0}.encard
      ≤ (pointsImpl F K).encard + G n := aevalElim_16 primeInProof_32
    _ ≤ (G (functionFieldGenus F K + finrank ℚ F) : ℕ∞) + G n := add_le_add (hU F K hC hg) le_rfl
    _ = ((G (functionFieldGenus F K + finrank ℚ F) + G n : ℕ) : ℕ∞) := by push_cast; rfl
    _ ≤ (G' (n + finrank ℚ F) : ℕ∞) := by exact_mod_cast addBound_618 hL hgen

end Corollaries.Curves
