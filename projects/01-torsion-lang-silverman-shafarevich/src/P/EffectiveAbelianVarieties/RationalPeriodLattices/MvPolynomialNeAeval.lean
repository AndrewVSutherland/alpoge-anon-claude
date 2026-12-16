import P.EffectiveAbelianVarieties.RationalPeriodLattices.ValuationIdentityNeForm
import P.EffectiveAbelianVarieties.RationalPeriodLattices.VectorLattice

namespace ExplicitAbelianVarieties.ThetaHeights.SubmoduleEvenCondition

open ThetaCharacteristics.K ChartsAndUniformization Matrix

variable {g : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ}

private theorem latticeIff {z : Fin g → ℂ} : z ∈ addSubgroupInProof_3 Ω ↔ ∃ l, mapsToIdentity Ω (weierstrassPIdentity l) = z := by
  have e : ∀ v : Fin g ⊕ Fin g → ℤ, fromCols Ω (1 : Matrix (Fin g) (Fin g) ℂ) *ᵥ (fun i => (v i : ℂ)) =
      mapsToIdentity Ω (weierstrassPIdentity (v ∘ Sum.inl, v ∘ Sum.inr)) := fun v => by
    funext i
    simp [mapsToIdentity, weierstrassPIdentity, ofRealIdentity, mulVec, dotProduct, one_apply]
  exact ⟨fun ⟨v, hvImpl⟩ => ⟨_, (e v).symm.trans hvImpl⟩, fun ⟨l, hl⟩ => ⟨Sum.elim l.1 l.2, (e _).trans hl⟩⟩

theorem mulEqZ_3 (b : toLexInProof (Fin g) 2) {l : ZmultiplesCarrier (Fin g)} (hl : l ∈ submoduleInProof_19 (Fin g)) :
    ∃ z : ℤ, ((2 : ℕ) : ℚ) * subIsSymm (natDegreeEqEval b) l = z := by
  obtain ⟨m, rfl⟩ := submoduleIff_14.1 hl
  refine ⟨∑ i, ((b.1 i : ℕ) : ℤ) * m.2 i - ∑ i, ((b.2 i : ℕ) : ℤ) * m.1 i, ?_⟩
  simp only [subIsSymm, natDegreeEqEval, zmultiplesCarrier, dotProduct]
  push_cast
  rw [mul_sub, Finset.mul_sum, Finset.mul_sum]
  congr 1 <;> refine Finset.sum_congr rfl fun i _ => ?_ <;> ring

theorem submoduleInProof_590 (mvPowerSeriesPderiv : subringMvPolynomial Ω) (b : toLexInProof (Fin g) 2) :
    ActionCondition Ω (submoduleInProof_19 (Fin g)) (2 ^ 2) (isOfFinOrderEqValuationIdentity Ω 2 (natDegreeEqEval b)) := by
  have := powGt_3 (mvPowerSeriesPderiv.differentiableAtGtTop.algebraicIndependentEqZero mvPowerSeriesPderiv (existsEncArr (natDegreeEqEval b))) ((2 : ℕ) : ℝ)
  rw [mul_one, ← Nat.cast_pow] at this
  refine ⟨this, fun l hl => ?_⟩
  obtain ⟨z, hz⟩ := mulEqZ_3 b hl
  rw [powEqMul_33 mvPowerSeriesPderiv even_two hl, hz, SpanBoundArithmeticActionCondition.mulOneMulRightCancelEq (t := 0) z (by simp)]
  simp [ex]

theorem mvPolynomialNeAeval_3 (mvPowerSeriesPderiv : subringMvPolynomial Ω) {y : V (Fin g)} (hy : ∀ l, y ≠ weierstrassPIdentity l) : ∃ F₁ F₂ : V (Fin g) → ℂ,
    ActionCondition Ω (submoduleInProof_19 (Fin g)) (2 ^ 2) F₁ ∧ ActionCondition Ω (submoduleInProof_19 (Fin g)) (2 ^ 2) F₂ ∧ F₁ 0 = 0 ∧ F₁ y ≠ 0 ∧
      F₂ 0 ≠ 0 := by
  classical
  have comapIffValuation : ∀ a b, isOfFinOrderEqValuationIdentity Ω 2 (natDegreeEqEval b) a = inlIdentity 2 Ω a b := fun a b => by rw [isOfFinOrderEqValuationIdentity, actionEq_3]; rfl
  have E := addSubgroupInProof_9 mvPowerSeriesPderiv even_two two_ne_zero
  obtain ⟨P, hP⟩ := mvPowerSeriesPderiv.algebraMapEqAeval
  obtain ⟨b₀, hb₀⟩ : ∃ b₀, inlIdentity 2 Ω 0 b₀ ≠ 0 := Function.ne_iff.1 (by
    rw [mvPowerSeriesPderiv.inlIdentityEqPow]
    exact smul_ne_zero (SpanBoundArithmeticActionCondition.valueNeZero _) (E.ne_zero _))
  obtain ⟨b, hb⟩ : ∃ b, inlIdentity 2 Ω 0 b₀ * inlIdentity 2 Ω y b - inlIdentity 2 Ω 0 b * inlIdentity 2 Ω y b₀ ≠ 0 := by
    by_contra! h
    have lin : inlIdentity 2 Ω y = (inlIdentity 2 Ω y b₀ / inlIdentity 2 Ω 0 b₀) • inlIdentity 2 Ω 0 := funext fun b' => by
      rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff hb₀]
      linear_combination h b'
    rw [mvPowerSeriesPderiv.inlIdentityEqPow, mvPowerSeriesPderiv.inlIdentityEqPow, smul_smul, ← eq_inv_smul_iff₀ (SpanBoundArithmeticActionCondition.valueNeZero _), smul_smul] at lin
    have mem := (E.fibre _ _).1 ⟨_, lin⟩
    rw [show mapsToIdentity Ω 0 = 0 by rw [← hP, map_zero], sub_zero] at mem
    obtain ⟨l, hl⟩ := latticeIff.1 mem
    rw [← hP] at hl
    exact hy l (P.injective hl).symm
  have m : ∀ b, isOfFinOrderEqValuationIdentity Ω 2 (natDegreeEqEval b) ∈ submoduleInProof_79 Ω (submoduleInProof_19 (Fin g)) (2 ^ 2) := submoduleInProof_590 mvPowerSeriesPderiv
  refine ⟨inlIdentity 2 Ω 0 b₀ • isOfFinOrderEqValuationIdentity Ω 2 (natDegreeEqEval b) - inlIdentity 2 Ω 0 b • isOfFinOrderEqValuationIdentity Ω 2 (natDegreeEqEval b₀), isOfFinOrderEqValuationIdentity Ω 2 (natDegreeEqEval b₀),
    Submodule.sub_mem _ (Submodule.smul_mem _ _ (m b)) (Submodule.smul_mem _ _ (m b₀)), m b₀, ?_, ?_, ?_⟩
  · simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, comapIffValuation]
    ring
  · simpa only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, comapIffValuation] using hb
  · rwa [comapIffValuation]

end ExplicitAbelianVarieties.ThetaHeights.SubmoduleEvenCondition
