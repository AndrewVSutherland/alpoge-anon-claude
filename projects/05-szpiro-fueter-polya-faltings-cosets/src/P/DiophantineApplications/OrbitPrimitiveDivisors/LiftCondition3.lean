module
public import P.DiophantineApplications.OrbitPrimitiveDivisors.FinrankConditionCondition

@[expose] public section

noncomputable section

namespace Corollaries.EffectiveNumberFieldBounds

open Module Arithmetic.V.EffectiveForm FormMvPolynomialHomogeneousFormData

private lemma powBoundInProof_1677 {G G' : ℕ → ℕ} (h : Lift G G') (g : ℕ) :
    (G g + 1) ^ 2 * (1 + 4 * G g) + 1 ≤ G' g := by
  have hG := h.1
  have h1 : 1 ≤ G^[2] g := le_trans (by norm_num) (hG.powBoundInProof_7 g)
  have h2 : 2 ≤ G^[2] g := le_trans (by norm_num) (hG.powBoundInProof_7 g)
  have h4 : 4 ≤ G^[2] g := le_trans (by norm_num) (hG.powBoundInProof_7 g)
  have hb : G g ≤ G^[2] g := hG.up (i := 1) le_rfl (by norm_num)
  have hsq : (G g + 1) ^ 2 ≤ G^[4] g :=
    hG.derivIdealSheafIterate_pow_le (hG.add_memInProof hb h1) (hG.up h2 (by norm_num))
  have hlinImpl : 1 + 4 * G g ≤ G^[4] g := hG.add_memInProof (hG.up h1 (by norm_num)) (hG.mulLeMax h4 hb)
  exact h.le (hG.add_memInProof (hG.mulLeMax hsq hlinImpl) (hG.up h1 (by norm_num))) (by norm_num)

theorem liftCondition_91 : LiftCondition_143 := by
  intro G G' hGG' independentInProof_2 hId g F _ _ d f hd hf x
  obtain ⟨q, hq, hsum⟩ := hId g F d f hd hf
  have hlo : _ ≤ Height.logHeight (f.apply x) :=
    Height.logHeight_eval_ge (M := d - 1) (N := d) (fun a => (hq a).1) f.form (x := x)
      fun k => by simpa using congrArg (MvPolynomial.eval x) (hsum k)
  have hC := independentInProof_2 F (Fin 2 × Fin 2) q (G g) (G g) (Nat.cast_nonneg _) (fun a => (hq a).2.1)
    fun a m => (hq a).2.2 m
  have hG' : ((G g + 1) ^ 2 * (1 + 4 * G g) + 1 : ℝ) ≤ G' g := mod_cast powBoundInProof_1677 hGG' g
  have hLogIdentity_3 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (x := 2) (by norm_num)
    linarith
  have hpos : (0 : ℝ) < finrank ℚ F := mod_cast finrank_pos
  simp only [Nat.card_eq_fintype_card, Fintype.card_fin, NumberField.totalWeight_eq_finrank,
    Nat.cast_ofNat] at hlo
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow] at hlo
  simp only [heightLogHeight_5]
  rw [mul_div_assoc', div_add' _ _ _ hpos.ne', div_le_div_iff_of_pos_right hpos]
  simp only [Fintype.card_prod, Fintype.card_fin] at hC
  have := mul_le_mul_of_nonneg_left hG' hpos.le
  have : (finrank ℚ F : ℝ) * Real.log 2 ≤ finrank ℚ F * 1 := by gcongr
  push_cast at hC
  linarith

end Corollaries.EffectiveNumberFieldBounds
