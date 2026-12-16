import P.ArithmeticVariants.ExplicitTowerBounds.TowerConditionTowerCondition
import P.VarietiesOverNumberFields.LocalHeightSums.NumberFieldClosedsCondition
import P.VojtaSharpForm.GermDepthBounds.SubringLogMax

noncomputable section
namespace Arithmetic.V.SharpForm
open MvPolynomial NumberField Module Height Arithmetic.V.EffectiveForm LangCondition_10
open AbcStatement (ht)
open Fintype (card)

private theorem logHeightLeFinrank_46 (hAlgebraMapIdentity_8 : MvPolynomialBoundedDegreeCondition) {G : ℕ → ℕ} (hG : LangImpl.NumberFieldPolynomialCondition G) {F σ ν : Type} [Field F]
    [NumberField F] [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] {R : ν → MvPolynomial (Option σ) ℤ}
    {x : σ ⊕ ν → F} {v : σ → σ ⊕ ν → F} (htan : TangentImpl (dualNumber_3 R) x v) {b : ℕ} (l : ν) (hR : Bounded b (R l)) :
    logHeight₁ (x (.inr l)) ≤ G b * (finrank ℚ F + ∑ i, logHeight₁ (x (.inl i))) := by
  have hc : x ∘ (fun o : Option σ => o.elim (Sum.inr l) Sum.inl) = fun o => o.elim (x (.inr l)) (x ∘ Sum.inl) := by
    funext o
    rcases o with _ | s <;> rfl
  have h := hG b F σ (x ∘ .inl) (x (.inr l)) _ (optionEquivLeftInProof_4 hAlgebraMapIdentity_8 hR) (by
    by_contra hallImpl
    push Not at hallImpl
    refine htan.2.1 (Matrix.det_eq_zero_of_row_eq_zero l fun j => ?_)
    rw [Matrix.of_apply]
    by_cases hj : l = j
    · subst hj
      rw [show pderiv (Sum.inr l) (dualNumber_3 R l) =
          rename (fun o : Option σ => o.elim (Sum.inr l) Sum.inl) (pderiv none (R l)) from
          pderiv_rename (injectiveElim_3 l) none (R l), aeval_rename, hc]
      exact mvPolynomialEqPolynomial_8 hallImpl
    · rw [pderivEqZero_15 R hj, map_zero]) (by
    rw [optionEquivLeftEqAeval_4, ← hc, ← aeval_rename]
    exact htan.1 l)
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  simp only [AbcStatement.ht, Function.comp, ← Finset.sum_div] at h
  rw [div_le_iff₀ hd] at h
  refine h.trans (le_of_eq ?_)
  field_simp

theorem factorialGt_4 (hAlgebraMapIdentity_8 : MvPolynomialBoundedDegreeCondition) {G E : ℕ → ℕ} (hG : LangImpl.NumberFieldPolynomialCondition G)
    (hE : PointsImpl.MvPolynomialCardCondition_4 E) : MvPolynomialCardCondition_34 (fun n β _ => E (factorialInProof_31 G n β)) fun n β d L =>
      E (factorialInProof_31 G n β) * (d * (1 + Real.log d) ^ E (factorialInProof_31 G n β) + L) + d := by
  intro n β σ ν _ _ _ _ R hσ hν hR F _ _ x v htan
  have hDepPos_3 := fun l => logHeightLeFinrank_46 hAlgebraMapIdentity_8 hG htan l (hR l)
  have hg : factorialInProof_31 G n β = n + 2 ^ β * (1 + 2 ^ β * G (2 ^ β)) := rfl
  have hB : 1 ≤ 2 ^ β := Nat.one_le_two_pow
  have hcast : (2 : ℝ) ^ β = ((2 ^ β : ℕ) : ℝ) := by push_cast; rfl
  beta_reduce
  rw [hcast]
  generalize factorialInProof_31 G n β = g at hg ⊢
  generalize G (2 ^ β) = K at hg hDepPos_3
  generalize 2 ^ β = B at hν hR hg hB ⊢
  have hBg : n + B ≤ g := by nlinarith [Nat.zero_le (B * (B * K))]
  refine (hE g σ ν (dualNumber_3 R) (by rw [Fintype.card_sum]; omega) (fun l => ?_) F x v htan).imp_right
    fun h a b ha hb => (h a b ha hb).trans ?_
  · have h1 : B ≤ 2 ^ 2 ^ g := le_trans (by omega) (Nat.lt_two_pow_self.le.trans (Nat.lt_two_pow_self (n := 2 ^ g)).le)
    exact (hAlgebraMapIdentity_8 (Option σ) (σ ⊕ ν) _ 0 (R l) 0).2.2.2.2.2.2.2.2.2.1 ((hAlgebraMapIdentity_8 (Option σ) σ _ _ (R l) 0).1 h1 (hR l)) _
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hJImpl : 0 ≤ ∑ i, logHeight₁ (x (.inl i)) := Finset.sum_nonneg fun i _ => zero_le_logHeight₁ _
  have hsum := Finset.sum_le_card_nsmul Finset.univ _ _ fun l _ => hDepPos_3 l
  have hErrBound : finrank ℚ F * AllDegreesForm.sizeMvPolynomial (E g) F =
      E g * (finrank ℚ F * (1 + Real.log (finrank ℚ F)) ^ E g + Real.log |(discr F : ℝ)|) := by
    rw [AllDegreesForm.sizeMvPolynomial, AllDegreesForm.cfInProof]
    field_simp
  rw [Fintype.sum_sum_type, hErrBound]
  rw [nsmul_eq_mul, Finset.card_univ] at hsum
  generalize ∑ l, logHeight₁ (x (.inr l)) = J' at hsum ⊢
  generalize ∑ i, logHeight₁ (x (.inl i)) = J at hsum hJImpl ⊢
  generalize (finrank ℚ F : ℝ) = d at hsum hd ⊢
  have hB' : (1 : ℝ) ≤ B := by exact_mod_cast hB
  have hK : (0 : ℝ) ≤ K := Nat.cast_nonneg _
  have hν' : (card ν : ℝ) ≤ B := by exact_mod_cast hν
  have hg' : (B : ℝ) * (1 + B * K) ≤ g + 1 := by
    have : B * (1 + B * K) ≤ g + 1 := by omega
    exact_mod_cast this
  have h1 : J + J' ≤ (1 + B * K) * (J + d) := by
    have : (card ν : ℝ) * (K * (d + J)) ≤ B * (K * (d + J)) := by gcongr
    nlinarith
  have h2 : 1 / ((g : ℝ) + 1) * (J + J') ≤ 1 / B * (J + d) := by
    rw [one_div_mul_eq_div, one_div_mul_eq_div, div_le_div_iff₀ (by positivity) (by positivity)]
    calc (J + J') * B ≤ (1 + B * K) * (J + d) * B := by gcongr
      _ = (J + d) * (B * (1 + B * K)) := by ring
      _ ≤ _ := by gcongr
  have h3 : 1 / (B : ℝ) * d ≤ d := mul_le_of_le_one_left hd.le ((div_le_one (by positivity)).2 hB')
  linarith [mul_add (1 / (B : ℝ)) J d]

end Arithmetic.V.SharpForm
