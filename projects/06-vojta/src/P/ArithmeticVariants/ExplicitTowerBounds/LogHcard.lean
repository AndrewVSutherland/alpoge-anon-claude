import P.ArithmeticVariants.ExplicitTowerBounds.HcardBetaReduce
import P.ArithmeticVariants.ExplicitTowerBounds.TowerConditionTowerCondition

noncomputable section
namespace Arithmetic.PointsImpl
open MvPolynomial NumberField Module Height Arithmetic.V Arithmetic.V.GrowthSteps Arithmetic.V.EffectiveForm Arithmetic.V.GrowthSteps.TowerConditionCondition_2 Arithmetic.AllDegreesForm
open Arithmetic.AllDegreesForm.UniformVojtaSteps
open AbcStatement (ht tower)
open Fintype (card)

private theorem powBoundInProof_1552 {c Z : ℕ} (g : ℕ) (hc : c ≤ Z) (hZImpl : 4 ≤ Z) :
    2 * c * (1 + 2 ^ Z ^ (2 * (g + 1) + 2)) ≤ 2 ^ Z ^ (2 * g + 5) := by
  have h₁ : Z ≤ Z ^ (2 * (g + 1) + 2) := Nat.le_self_pow (by omega) Z
  rw [show Z ^ (2 * g + 5) = Z ^ (2 * (g + 1) + 2) * Z from pow_succ Z _]
  generalize Z ^ (2 * (g + 1) + 2) = A at h₁
  have h₂ : 1 ≤ 2 ^ A := Nat.one_le_two_pow
  calc 2 * c * (1 + 2 ^ A) ≤ 2 * 2 ^ Z * (2 * 2 ^ A) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left 2 (hc.trans Nat.lt_two_pow_self.le)) (by omega)
    _ = 2 ^ (Z + A + 2) := by ring
    _ ≤ _ := Nat.pow_le_pow_right two_pos (le_trans (by omega) (Nat.mul_le_mul_left A hZImpl))

theorem logHcard : TowerConditionTowerCondition := by
  intro logInProof logHeightInProof_12 hclosedInProof quotInProof_4 hSubmoduleCompletionWitt matrixCondition_92 hTypesInProof hquotInProof_2 logHcard_2 g σ ν _ _ _ _ ρ hcard hρ F _ _ x v hx
  beta_reduce
  have hE : 2 ^ (((arithmeticInProof (2 ^ (20000 * (g + 1) ^ 4 + 1)))^[9 ^ 9])^[3 * (g + 1) + 3] (2 * 2 ^ 2 ^ g)) ^ (2 * g + 5) ≤
      tower 3 (10 ^ 15 * (g + 1) ^ 5) := hquotInProof_2 g
  have hga : g ≤ 2 ^ (20000 * (g + 1) ^ 4 + 1) := by
    have : g + 1 ≤ (g + 1) ^ 4 := Nat.le_self_pow (by norm_num) _
    exact Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right two_pos (by omega))
  obtain ⟨submoduleMatrix_215, hPowEqLeSelfPow⟩ := powBoundInProof_578 logHeightInProof_12 _ g hga
  have hcs : card σ + card ν ≤ g := Fintype.card_sum.ge.trans hcard
  have hg0 : g ≤ 2 ^ 2 ^ g := Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right two_pos Nat.lt_two_pow_self.le)
  have hstepImpl : MatrixTranslateIsSymmPhaseCases (2 ^ (20000 * (g + 1) ^ 4 + 1)) _ (arithmeticInProof (2 ^ (20000 * (g + 1) ^ 4 + 1)))^[9] :=
    ⟨(logHeightInProof_12 _).1, fun _ => le_rfl⟩
  have hjacImpl := fun β => quotInProof_4 _ _ _ hstepImpl _ F (σ ⊕ ν) x _
    ((hSubmoduleCompletionWitt _ _ _ hstepImpl (2 ^ 2 ^ g) σ ν F ρ x v (hcard.trans hg0) hρ hx).2.2 β)
  have hCardIdentity_144 := fun ρ' x' v' hLamBound_4 => logHcard_2 (2 ^ (20000 * (g + 1) ^ 4 + 1)) F σ (card ν + 1) (g + 1) (g + 1) (2 ^ g)
    (20000 * (g + 1) ^ 4) (48 * (g + 1)) (2 * 2 ^ 2 ^ g) ρ' x' v' (Nat.succ_pos _) (Nat.succ_pos _) (by omega) hLamBound_4
    (powBoundInProof_536 g) (powBoundInProof_664 g) le_rfl
  have naturalInProof_39 : (g + 1) ^ 5 ≤ tower 3 (10 ^ 15 * (g + 1) ^ 5) := (Nat.le_mul_of_pos_left _ (by positivity)).trans (yLeTower _ _)
  clear hstepImpl logHcard_2 hquotInProof_2
  generalize ((arithmeticInProof (2 ^ (20000 * (g + 1) ^ 4 + 1)))^[9 ^ 9])^[3 * (g + 1) + 3] (2 * 2 ^ 2 ^ g) = Z at hE submoduleMatrix_215 hPowEqLeSelfPow hCardIdentity_144
  generalize (arithmeticInProof (2 ^ (20000 * (g + 1) ^ 4 + 1)))^[9] ((arithmeticInProof (2 ^ (20000 * (g + 1) ^ 4 + 1)))^[9] (2 ^ 2 ^ g)) = C
    at submoduleMatrix_215 hjacImpl
  generalize tower 3 (10 ^ 15 * (g + 1) ^ 5) = E at hE naturalInProof_39 ⊢
  have hZE : 2 ^ Z ≤ E := (Nat.pow_le_pow_right two_pos (Nat.le_self_pow (by omega) Z)).trans hE
  by_cases h0 : ∃ s, x (.inl s) = 0
  · obtain ⟨s, hs⟩ := h0
    exact .inl (exceptionalInProof (exceptionalInProof_9 (t := x ∘ .inl) (s := s) hs) (Nat.one_le_two_pow.trans hZE))
  push Not at h0
  have d0 : (0 : ℝ) < finrank ℚ F := Nat.cast_pos.2 finrank_pos
  have sum : ∀ {ι : Type} [Fintype ι] (y : ι → F), ∑ l, logHeight₁ (y l) = finrank ℚ F * ∑ l, ht (y l) := fun y => by
    simp only [ht, ← Finset.sum_div, mul_div_cancel₀ _ d0.ne']
  have hH0 : 0 ≤ ∑ l, ht (x l) := Finset.sum_nonneg fun _ _ => div_nonneg (zero_le_logHeight₁ _) d0.le
  obtain ⟨hOneBound_26, finrankBound_3, -⟩ := (logInProof F).2 E
  have hLogIdentity_245 := ((logInProof F).2 Z).2.2 E (Nat.lt_two_pow_self.le.trans hZE)
  rw [finrankBound_3, sum]
  refine or_iff_not_imp_right.2 fun hallImpl => ?_
  push Not at hallImpl
  obtain ⟨a, b, ha, hb, hlt⟩ := hallImpl
  obtain ⟨ρ', x', v', f, hLamBound_4, hAevalIdentity_33, hMulNeZeroDistinct, hxl, hH, hf⟩ := hTypesInProof F (2 ^ 2 ^ g) σ ν ρ x v (by positivity) hρ hx h0
  rw [sum, sum, mul_right_inj' d0.ne'] at hH
  obtain ⟨S, o, o', h₁, h₂, h₃⟩ := matrixCondition_92 F σ (σ ⊕ ν) (σ ⊕ Fin (card ν + 1)) x v x' v' f a b hf ha hb
  refine hxl ▸ exceptionalInProof (hCardIdentity_144 ρ' x' v' hLamBound_4 hMulNeZeroDistinct hAevalIdentity_33 ?_ ⟨S, o, o', h₁, le_trans ?_ h₂, h₃⟩) hZE
  · rw [hH]
    refine le_of_not_gt fun small => hlt.not_ge ((hclosedInProof F (σ → σ ⊕ ν) σ _ _ a b).trans ?_)
    have hB : card (σ → σ ⊕ ν) ≤ (g + 1) ^ g := by
      rw [Fintype.card_fun, Fintype.card_sum]
      exact (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (by omega))
    have mulEqCard : ((2 * (card (σ → σ ⊕ ν) * C) * (1 + 2 ^ Z ^ (2 * (g + 1) + 2)) : ℕ) : ℝ) ≤ E :=
      Nat.cast_le.2 ((powBoundInProof_1552 g ((Nat.mul_le_mul_right C hB).trans submoduleMatrix_215) hPowEqLeSelfPow).trans hE)
    generalize 2 ^ Z ^ (2 * (g + 1) + 2) = B at small mulEqCard
    push_cast at mulEqCard
    have one : 1 + ∑ l, ht (x l) ≤ 2 * (1 + B) * logFinrank E F := by
      linarith [mul_le_mul_of_nonneg_left (add_le_add hOneBound_26 hLogIdentity_245) (B.cast_nonneg (α := ℝ))]
    rw [sum]
    refine le_add_of_nonneg_of_le (mul_nonneg (one_div_nonneg.2 (add_nonneg g.cast_nonneg zero_le_one))
      (mul_nonneg d0.le hH0)) (mul_le_mul_of_nonneg_left ((Finset.sum_le_sum fun β _ =>
      (hjacImpl β).trans (mul_le_mul_of_nonneg_left one C.cast_nonneg)).trans ?_) d0.le)
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    linarith [mul_le_mul_of_nonneg_right mulEqCard (zero_le_one.trans hOneBound_26)]
  · have sq : (card σ : ℝ) ^ 2 ≤ E := by
      exact_mod_cast ((Nat.pow_le_pow_left (by omega) 2).trans (Nat.pow_le_pow_right (by omega) (by norm_num))).trans naturalInProof_39
    have := mul_le_mul_of_nonneg_left (sq.trans (le_mul_of_one_le_right E.cast_nonneg hOneBound_26)) d0.le
    rw [hH, mul_sub, mul_div_cancel₀ _ d0.ne', div_eq_mul_one_div]
    push_cast
    linarith

end Arithmetic.PointsImpl
