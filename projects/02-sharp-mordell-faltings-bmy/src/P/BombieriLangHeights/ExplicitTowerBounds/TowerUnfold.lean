import P.BombieriLangHeights.ExplicitTowerBounds.TowerFactorialUnfold
import P.BombieriLangHeights.ExplicitTowerBounds.PowLeTower

noncomputable section
namespace Arithmetic.TowerFactorials
open AbcStatement NumberField Module Arithmetic.V Arithmetic.V.EffectiveForm Arithmetic.V.SharpForm Arithmetic.ExplicitHeights Arithmetic.DivisorialModels ArithmeticAllDegreesFormCondition_37

namespace AbcStatementCondition
variable {S C N E E' : ℕ → ℕ} {T : ℕ → ℕ → ℕ}

theorem addBound_733 {T S C l A E d : ℕ} {L ℓ : ℝ} (hT : 1 ≤ T) (hA : S ≤ A) (hE : S * (C + l + 3) * T ≤ E)
    (hd : 1 ≤ d) (hL : 0 ≤ L) (hℓ : ℓ ≤ l + 1) : (S : ℝ) * ((L + T) / d + ℓ + 1) ≤ A * (L / d) + E := by
  have h₁ : S * (T + l + 2) ≤ E := by
    have : T + l + 2 ≤ (C + l + 3) * T := by nlinarith
    exact ((Nat.mul_le_mul_left S this).trans_eq (mul_assoc _ _ _).symm).trans hE
  have h₂ : (S : ℝ) * (T + l + 2) ≤ E := by exact_mod_cast h₁
  have h₃ : (T : ℝ) / d ≤ T := div_le_self (Nat.cast_nonneg _) (by exact_mod_cast hd)
  have h₄ : (S : ℝ) * (L / d) ≤ A * (L / d) := mul_le_mul_of_nonneg_right (Nat.cast_le.2 hA) (by positivity)
  have h₅ : (S : ℝ) * (T / d + ℓ + 1) ≤ S * (T + l + 2) := mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
  rw [add_div]
  linarith

theorem valuationLtOne_14 (hT : ∀ g d, 1 ≤ T g d) (hS : ∀ g, 4 * g + 2 ≤ S g)
    (hE : ∀ g d, S g * (C g + Nat.log 2 (N g) + 3) * T g d ≤ E (g + d))
    (h : PairAlgebraicIndependentCondition (fun _ P m f => ∀ i, ValuationSubringIsDivisorial P m 0 (f i)) S (fun g d => T g d + C g) fun g d L =>
      S g * ((L + T g d) / d + Real.log (N g) + 1)) : DivisorialModels.RegularPairCondition E := by
  intro g P T' m f hF hQ hI F _ _ y hy
  have hA : S g ≤ E g := sLeE (hT g 0) (hE g 0)
  refine (h g P T' m f hF hQ hI F y hy).imp (Arithmetic.ExplicitHeights.LiftLangCondition.exceptionalInProof
    (addLeE (hT g _) (by have := hS g; omega) (hE g _))) fun hH => hH.trans (add_le_add ?_ ?_)
  · exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 hA) (PairLiftTheory.valueNonneg_40 P y)
  · exact addBound_733 (hT g _) hA (hE g _) Module.finrank_pos (PairLiftTheory.logNonneg_2 F)
      (logBound_449 _)

theorem addGt_47 (mono : Monotone E) (hE : ∀ g, E ((g + 2) ^ 2) ≤ E' g)
    (h : NumberFieldIdealCondition_6 (fun g => atSum E ((g + 2) ^ 2)) fun g d L =>
      E ((g + 2) ^ 2) * (L / d) + E ((g + 2) ^ 2 + d)) :
    NumberFieldIdealCondition_6 (atSum E') fun g d L => E' g * (L / d) + E' (g + d) := by
  have le : ∀ g d, E ((g + 2) ^ 2 + d) ≤ E' (g + d) := fun g d =>
    (mono (by nlinarith [Nat.zero_le (g * d), Nat.zero_le (d * d)])).trans (hE (g + d))
  intro g k _ _ θ V b hb n m T f w t h1 h2 h3 h4 h5 h6Impl F _ _ _ x hx hxb
  exact (h g k θ V b hb n m T f h1 h2 h3 h4 h5 h6Impl F x hx hxb).imp (Arithmetic.ExplicitHeights.LiftLangCondition.exceptionalInProof (le g _))
    fun hH => hH.trans (add_le_add (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (hE g))
      (div_nonneg (PairLiftTheory.logNonneg_2 F) (Nat.cast_nonneg _))) (Nat.cast_le.2 (le g _)))

end AbcStatementCondition

theorem towerUnfold : TowerFactorials.AbcStatementCondition := by
  intro hT
  have hB : ∀ a β, 1 ≤ towerInProof a β := fun a β => by unfold towerInProof; exact oneLeTower _ (by norm_num)
  have mono : Monotone towerInProof_3 := fun a b hab => by
    unfold towerInProof_3
    exact PowLtPowRightAddRightCommTheory.towerBoundInProof _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.succ_le_succ hab) 2))
  unfold TowerCondition_2 TowerCondition_3 TowerCondition_4
  dsimp only
  exact ⟨elimInProof_3 (S := fun g => size (depth g)) (C := fun g => size (countImpl g + 1)) (N := fun g => logSize g)
      (T := fun g d => towerInProof (g + 1 + d) (sizeDepth_2 g)) (fun _ _ => hB _ _) (fun g => (hT g 0).2.2.1)
      fun g d => (hT g d).2.1,
    AbcStatementCondition.valuationLtOne_14 (S := fun g => size (depth g)) (C := fun g => size (countImpl g + 1)) (N := fun g => logSize g)
      (T := fun g d => towerInProof (g + 1 + d) (sizeDepth_2 g)) (fun _ _ => hB _ _) (fun g => (hT g 0).2.2.1)
      fun g d => (hT g d).2.1,
    AbcStatementCondition.addGt_47 mono fun g => (hT g 0).2.2.2⟩

end Arithmetic.TowerFactorials
