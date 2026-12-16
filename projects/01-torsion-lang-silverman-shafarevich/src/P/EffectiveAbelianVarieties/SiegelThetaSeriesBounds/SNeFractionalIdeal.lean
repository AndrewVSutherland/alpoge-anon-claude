import P.EffectiveAbelianVarieties.HermiteReduction.ExistsLift
import P.EffectiveAbelianVarieties.SiegelThetaSeriesBounds.InrBound
import P.EffectiveAbelianVarieties.ThetaNullHeights.IntermediateFieldIdentity
import P.EffectiveAbelianVarieties.QuasiPeriodicFunctions.Isomorphic

namespace ExplicitAbelianVarieties

open ThetaCharacteristics.K Matrix Complex MeasureTheory Relation

variable {g : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ}

theorem oneLeT (h : subringMvPolynomial Ω) {t : ℝ} (k : ∀ a, ‖intermediateFieldInProof Ω a‖ ≤ t) : 1 ≤ t := by
  have e := CompOfRealCompContinuousTheory.intermediateFieldIdentity_20 h 0
  have z : CompOfRealCompContinuousTheory.ofRealEqOne (0 : Fin g → ℤ) = 0 := funext fun i => by simp [CompOfRealCompContinuousTheory.ofRealEqOne]
  simp only [CompOfRealCompContinuousTheory.co, CompOfRealCompContinuousTheory.valueEqZero_138, z, zero_dotProduct, mul_zero, add_zero, neg_zero, CompOfRealCompContinuousTheory.oneIdentity, one_mul] at e
  have := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := CompOfRealCompContinuousTheory.expIdentity 0) (f := fun x => intermediateFieldInProof Ω (0, x))
    (by simp [CompOfRealCompContinuousTheory.integralIdentity]) fun x _ => k _
  rw [e] at this
  simpa [measureReal_def, CompOfRealCompContinuousTheory.integralIdentity] using this

theorem intermediateFieldLeT (h : subringMvPolynomial Ω) : ∃ t : ℝ, ∀ a, ‖intermediateFieldInProof Ω a‖ ≤ t := by
  obtain ⟨K, k⟩ := valuationLtOne_12 h.2
  simp only [← intermediateFieldIdentity_3 h.1, elimIdentity_12]
  exact ⟨_, fun a => k.inrBound_2 (elimGt_6 none) a (m := 0) fun l => by
    simpa [hermiteInProof_2] using h.2.posSemidef.dotProduct_mulVec_nonneg _⟩

theorem actionEqY_2 (h : subringMvPolynomial Ω) : ∃ W, ReflTransGen MatrixTranslateIsSymmPhaseCases Ω W ∧ subringMvPolynomial W ∧ (∀ i j, |(W i j).re| ≤ 1 / 2) ∧
    MatrixSizeFormHermiteData (W.map im) ∧ ∀ c, ∃ a, ‖intermediateFieldInProof W c‖ = ‖intermediateFieldInProof Ω a‖ := by
  obtain ⟨U, hU⟩ := existsMatrix_6 h.2
  have u : IsUnit (U : Matrix (Fin g) (Fin g) ℤ).det := (isUnit_iff_isUnit_det _).1 U.isUnit
  have s₁ := MatrixTranslateIsSymmPhaseCases.rotate Ω _ u
  have n₁ := intermediateFieldIdentity_29 h _ u
  have e : matrixInProof_232 U (Ω.map im) = ((((U : Matrix (Fin g) (Fin g) ℤ).map (↑))ᵀ * Ω *
      (U : Matrix (Fin g) (Fin g) ℤ).map (↑) : Matrix _ _ ℂ)).map im := by
    ext i j
    simp [matrixInProof_232, mul_apply]
  rw [e] at hU
  generalize (((U : Matrix (Fin g) (Fin g) ℤ).map (↑))ᵀ * Ω * (U : Matrix (Fin g) (Fin g) ℤ).map (↑) :
    Matrix _ _ ℂ) = W at s₁ n₁ hU
  have h₁ := s₁.pNeEval h
  have hS : (of fun i j => -round (W i j).re).IsSymm := IsSymm.ext fun i j => by simp [h₁.1.apply]
  have s₂ := MatrixTranslateIsSymmPhaseCases.translate W _ hS
  refine ⟨_, (ReflTransGen.single s₁).tail s₂, s₂.pNeEval h₁, fun i j => ?_, ?_, fun c => ?_⟩
  · simpa [← sub_eq_add_neg] using abs_sub_round (W i j).re
  · convert hU using 1
    ext i j
    simp
  · obtain ⟨a, ha⟩ := intermediateFieldIdentity_32 h₁ _ hS c
    exact (n₁ a).imp fun _ => ha.trans

theorem sNeFractionalIdeal (h : subringMvPolynomial Ω) : ∃ W, MatrixIsSymmHermiteHermiteData W ∧ ReflTransGen MatrixTranslateIsSymmPhaseCases Ω W := by
  obtain ⟨t, ht⟩ := intermediateFieldLeT h
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (2 * t ^ 4) (one_lt_two (α := ℝ))
  replace hk : ∀ a, 2 * ‖intermediateFieldInProof Ω a‖ ^ 4 ≤ 2 ^ k := fun a => le_trans (by gcongr; exact ht a) hk.le
  clear ht
  induction k generalizing Ω with
  | zero =>
    have := oneLeT h (t := 9 / 10) fun a =>
      le_of_pow_le_pow_left₀ four_ne_zero (by norm_num) (by linarith [hk a])
    norm_num at this
  | succ k ih =>
    obtain ⟨W, s, hW, re, torsionPoints_2, n⟩ := actionEqY_2 h
    by_cases d : ∀ i, 1 / 2 ≤ (W i i).im
    · exact ⟨W, ⟨hW.1, re, d, torsionPoints_2⟩, s⟩
    obtain ⟨i, d⟩ := not_forall.1 d
    obtain ⟨W', r, s'⟩ := ih ((MatrixTranslateIsSymmPhaseCases.invert W i).pNeEval hW) fun c => by
      obtain ⟨a, ha⟩ := intermediateFieldIdentity_25 hW i c
      obtain ⟨b, hb⟩ := n a
      have small : ‖W i i‖ ^ 2 ≤ 1 / 2 := by
        rw [Complex.sq_norm, normSq_apply]
        nlinarith [abs_le.1 (re i i), valuePos_46 hW i]
      have := hk b
      rw [show ‖intermediateFieldInProof (matrixInProof_116 i W) c‖ ^ 4 = ‖W i i‖ ^ 2 * ‖intermediateFieldInProof Ω b‖ ^ 4 by
        rw [show 4 = 2 * 2 from rfl, pow_mul, ha, hb, mul_pow, ← pow_mul]]
      nlinarith [pow_nonneg (norm_nonneg (intermediateFieldInProof Ω b)) 4, pow_succ (2 : ℝ) k]
    exact ⟨W', r, (s.tail (MatrixTranslateIsSymmPhaseCases.invert W i)).trans s'⟩

end ExplicitAbelianVarieties
