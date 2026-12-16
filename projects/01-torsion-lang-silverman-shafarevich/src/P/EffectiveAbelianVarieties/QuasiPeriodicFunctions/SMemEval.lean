import P.EffectiveAbelianVarieties.QuasiPeriodicFunctions.SymEven
import P.EffectiveAbelianVarieties.QuasiPeriodicFunctions.Height
import P.EffectiveAbelianVarieties.QuasiPeriodicFunctions.ComputablePredComputable
import P.EffectiveAbelianVarieties.QuasiPeriodicFunctions.SpecMap2

namespace ChartsAndUniformization.DsImpl

open Complex ComplexConjugate NumberField AlgebraicNumberSetting AllData ThetaCharacteristics ThetaCharacteristics.K
variable {σ σ' : RingAut ℂ} {τ τ' : ℂ} {κ N M M₀ L : ℕ} {F G W : ℂ → ℂ} {e : AlgebraicNumbers →+* ℂ}

open SpanBoundArithmeticActionCondition AddMulEmodSelfLeftNatCastModTheory Matrix in
theorem sMemEval {n : Type} [Fintype n] [DecidableEq n] {Ω Ω' : Matrix n n ℂ} {m : ℕ} [NeZero m]
    {F F' : V n → ℂ} (h : subringMvPolynomial Ω) (h' : subringMvPolynomial Ω') (hm : Even m) (hF : OpensDifferentiableAtToMulData Ω 1 F) (hF' : OpensDifferentiableAtToMulData Ω' 1 F')
    (hn : F ≠ 0) (hl : ∀ l, algebraicIndependentEqZero 1 ((m : ℝ) • weierstrassPIdentity l) F = F) (hl' : ∀ l, algebraicIndependentEqZero 1 ((m : ℝ) • weierstrassPIdentity l) F' = F')
    (T : V n →ₗ[ℝ] V n) (Λ : AddSubgroup (V n)) {c : ℂ}
    (h₁ : ∀ l, ∃ l', T (weierstrassPIdentity l) = weierstrassPIdentity (l + (2 : ℤ) • l'))
    (h₂ : ∀ l l', T (weierstrassPIdentity l) = (m : ℝ) • weierstrassPIdentity l' → ∃ l'', weierstrassPIdentity l = (m : ℝ) • weierstrassPIdentity l'')
    (h₃ : ∀ a ∈ Λ, σ (F a) = c * F' (T a))
    (h₄ : ∀ a ∈ Λ, ∀ b ∈ Λ, σ (ex (sym a b)) = ex (sym (T a) (T b)))
    (h₅ : ∀ l, weierstrassPIdentity l ∈ Λ) (h₆ : ∀ b : toLexInProof n m, mvPolynomialEqAeval b ∈ Λ) :
    ∃ d : ℂ, ∀ a ∈ Λ, σ (intermediateFieldInProof Ω a) = d * intermediateFieldInProof Ω' (T a) := by
  have k : (Fintype.card (toLexInProof n m) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  obtain ⟨b, -, hb⟩ := Finset.exists_ne_zero_of_sum_ne_zero
    ((sumEqCard_2 (m := m) (F := F)).trans_ne (smul_ne_zero k hn))
  obtain ⟨c₀, hc⟩ := intermediateFieldIdentity_5 h hm hF hl b
  have c0 : c₀ ≠ 0 := by
    rintro rfl
    exact hb (by rw [hc, zero_smul])
  choose U hU using h₁
  obtain ⟨u, hu⟩ := existsSmulInvSmulCastNeZero b
  have hu' : (m : ℝ) • T (mvPolynomialEqAeval b) = weierstrassPIdentity (u + (2 : ℤ) • U u) := by rw [← map_smul, hu, hU]
  obtain ⟨c₁, hc'⟩ := arrIdentityIdentity_3 h' hm hF' hl' hu'
  choose r hr using fun c : toLexInProof n m => polynomialIdentity (m := m) (up c + (2 : ℤ) • U (up c))
  choose w hw using fun c => hr c 0
  simp only [show up (0 : toLexInProof n m) = 0 from rfl, zero_add] at hw
  have inj : Function.Injective r := fun c c' e => by
    obtain ⟨l, hl⟩ := h₂ (up c + (-1 : ℤ) • up c') (w c + (-1 : ℤ) • w c') (by
      rw [addIdentity_8, symEq, map_add, map_smul, hU, hU, hw, hw, e]
      simp only [addIdentity_8, symEq]
      push_cast
      module)
    rw [← Int.cast_natCast, ← symEq] at hl
    exact injectiveInProof_26 (l := l) (by rw [← injectiveInProof_147 hl]; simp)
  have key : ∀ a ∈ Λ, σ c₀ * σ (intermediateFieldInProof Ω a) = c * c₁ * intermediateFieldInProof Ω' (T a) := fun a ha => by
    have y := sub_mem ha (h₆ b)
    have e := congrArg σ (congrFun hc (a - mvPolynomialEqAeval b))
    have e' := congrFun hc' (T (a - mvPolynomialEqAeval b))
    rw [AddMulEmodSelfLeftNatCastModTheory.Q, ← (Finite.injective_iff_bijective.1 inj).sum_comp
      fun c => ex (-2 * sym (T (mvPolynomialEqAeval b)) (weierstrassPIdentity (up c))) • S (up c) F'] at e'
    rw [Finset.sum_congr rfl fun c _ => (AddMulEmodSelfLeftNatCastModTheory.mapsToIdentity hm hl' hu' (up (r c)) (w c)).symm] at e'
    simp only [← hw] at e'
    simp only [P, S, algebraicIndependentEqZero, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, sub_add_cancel, map_sum,
      map_mul, ← hU, ← map_add, ofReal_one, one_mul] at e e'
    rw [h₄ _ (h₆ b) _ y] at e
    refine mul_left_cancel₀ (valueNeZero (sym (T (mvPolynomialEqAeval b)) (T (a - mvPolynomialEqAeval b)))) ?_
    rw [mul_left_comm, ← e, mul_left_comm, mul_assoc, ← e', Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    have a1 := h₄ _ (neg_mem (add_mem (h₆ b) (h₆ b))) _ (h₅ (up l))
    rw [map_neg, map_add, symIdentity_10, symIdentity_10, symIdentity_8, symIdentity_8, ← two_mul,
      ← two_mul] at a1
    push_cast at a1
    rw [neg_mul, neg_mul, a1, h₄ _ (h₅ _) _ y, h₃ _ (add_mem y (h₅ _)), mulEqPow, map_zpow₀, map_neg,
      map_one, ← mulEqPow, mulOneMulRightCancelEq (s := ((up l + (2 : ℤ) • U (up l)).1 ⬝ᵥ
        (up l + (2 : ℤ) • U (up l)).2 : ℤ)) (t := ((up l).1 ⬝ᵥ (up l).2 : ℤ))
        ((up l).1 ⬝ᵥ (U (up l)).2 + (U (up l)).1 ⬝ᵥ (up l).2 + 2 * ((U (up l)).1 ⬝ᵥ (U (up l)).2)) (by
      simp only [Prod.fst_add, Prod.snd_add, add_dotProduct, dotProduct_add, Prod.smul_fst,
        Prod.smul_snd, smul_dotProduct, dotProduct_smul, smul_eq_mul]
      push_cast
      ring)]
    ring
  exact ⟨(σ c₀)⁻¹ * (c * c₁), fun a ha => by
    rw [mul_assoc, ← key a ha, inv_mul_cancel_left₀ ((map_ne_zero σ).2 c0)]⟩

end ChartsAndUniformization.DsImpl
