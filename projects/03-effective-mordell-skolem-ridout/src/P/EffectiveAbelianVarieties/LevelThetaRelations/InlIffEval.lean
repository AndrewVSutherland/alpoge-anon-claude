import P.EffectiveAbelianVarieties.LevelThetaRelations.TNeZMod
import P.EffectiveAbelianVarieties.ComputableUniformBounds.SumDistinct

namespace ExplicitAbelianVarieties

open ThetaCharacteristics.K Matrix Arithmetic.AbelianHeights MvPolynomial

variable {g M n k : ℕ} {Ω Ω' : Matrix (Fin g) (Fin g) ℂ} {K : Type} [Field K] {i s : K →+* ℂ}

private def residualByPow (n : ℕ) (l : (Fin g → ℤ) × (Fin g → ℤ)) : (Fin g → ℤ) × (Fin g → ℤ) := (l.1, (n : ℤ) • l.2)

private theorem residualByPowIdentity (l m : (Fin g → ℤ) × (Fin g → ℤ)) : residualByPow n (l + m) = residualByPow n l + residualByPow n m :=
  Prod.ext rfl (smul_add _ _ _)

private theorem residualByPowIdentity_6 (e : ℤ) (l : (Fin g → ℤ) × (Fin g → ℤ)) : residualByPow n (e • l) = e • residualByPow n l :=
  Prod.ext rfl (smul_comm (n : ℤ) e l.2)

private theorem inlIdentity_123 (z : Fin g → ℂ) (c : CharZeroDerivationRankGermData g M) :
    inlInProof_22 M n Ω z c = inlInProof_28 M Ω z (residualByPow n (SpanBoundArithmeticActionCondition.up c)) :=
  congrArg (inlInProof_28 M Ω z) (Prod.ext rfl (funext fun j => Nat.cast_mul n (c.2 j)))

private theorem inlIdentity_108 (hM : M ≠ 0) (h : subringMvPolynomial Ω) (z : Fin g → ℂ) (m : Fin g → ℤ)
    (l : (Fin g → ℤ) × (Fin g → ℤ)) :
    inlInProof_28 M Ω (z + mapsToIdentity Ω (nNeValuation M ((M : ℤ) • (0, (M : ℤ) • m)))) l = inlInProof_28 M Ω z l := by
  have e : ofRealIdentity (nNeValuation M ((M : ℤ) • ((0 : Fin g → ℤ), (M : ℤ) • m))).1 = 0 := by
    funext j
    simp [ofRealIdentity, nNeValuation, weierstrassPIdentity]
  rw [addEqPow_19 h, addEqPow_17 hM, e, dotProduct_smul, smul_eq_mul, ← mul_assoc (M : ℤ), ← sq,
    _root_.zpow_mul _ _ (l.1 ⬝ᵥ m), ← Nat.cast_pow (α := ℤ), (isPrimitiveRoot_4 hM).zpow_eq_one]
  simp [SpanBoundArithmeticActionCondition.oneIdentity]

private theorem evalEqZero_160 (hM : M ≠ 0) (h₄ : 4 ∣ M) (hk : k ≠ 0) (hn : n.Coprime (M * k)) (h : subringMvPolynomial Ω)
    {G : MvPolynomial (CharZeroDerivationRankGermData g M) ℂ} (hG : G.IsHomogeneous k)
    (e : ∀ a, eval (inlInProof_22 M n Ω (mapsToIdentity Ω (nNeValuation (M * k) (residualByPow n a)))) G = 0) (z : Fin g → ℂ) :
    eval (inlInProof_22 M n Ω z) G = 0 := by
  have h₂ : Even M := even_iff_two_dvd.2 (dvd_trans ⟨2, rfl⟩ h₄)
  have hn' := hn.coprime_mul_right_right
  obtain ⟨σ, ε, -, -, -, hσ⟩ := tNeZMod (g := g) hM h₄ hn'
  have key (a) : ∃ d : ℂ, d ≠ 0 ∧ eval (inlInProof_22 M n Ω (mapsToIdentity Ω a)) G =
      d * eval (fun c => ε c * phaseInProof_2 (σ c) * valuationIdentity_4 M Ω a (σ c)) G := by
    obtain ⟨d, d₀, hd⟩ := dNeValuationIdentity (M := M) h a
    refine ⟨_, pow_ne_zero k d₀, Eq.trans (congrArg (eval · G) (funext fun c => ?_))
      (mvPolynomialIdentity_5 hG d _)⟩
    rw [hσ _ _ _ h, hd, Pi.smul_apply, smul_eq_mul]
    ring
  have zero : (fun a => eval (fun c => ε c * phaseInProof_2 (σ c) * valuationIdentity_4 M Ω a (σ c)) G) = 0 := by
    by_contra o
    obtain ⟨l, hl⟩ := (WittVectorMvPolynomialCondition.eval (w := 1) (fun c => (WittVectorMvPolynomialCondition.const (ε c * phaseInProof_2 (σ c))).mul
      (valuationIdentityGt h h₂ (σ c))) hG).evalNeZero_3 h h₂ (mul_ne_zero hM hk) dvd_rfl o
    obtain ⟨d, d₀, hd⟩ := key (nNeValuation (M * k) l)
    refine mul_ne_zero d₀ hl (hd.symm.trans ?_)
    obtain ⟨u, v, huv⟩ := Nat.isCoprime_iff_coprime.2 (hn.mul_right hn')
    have M₀ : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hM
    have k₀ : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hk
    have e₁ : nNeValuation (M * k) l =
        nNeValuation (M * k) (residualByPow n (l.1, u • l.2)) + nNeValuation M ((M : ℤ) • (0, (M : ℤ) • v • l.2)) := by
      have e₂ : (u : ℝ) * n + v * (M * k * M) = 1 := by exact_mod_cast huv
      ext j
      · simp [nNeValuation, weierstrassPIdentity, residualByPow]
      · simp only [nNeValuation, weierstrassPIdentity, residualByPow, Prod.smul_snd, Prod.snd_add, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        push_cast
        field_simp
        linear_combination -(l.2 j : ℝ) * e₂
    rw [e₁, addIdentity_23, ← e (l.1, u • l.2)]
    exact congrArg (eval · G) (funext fun c => inlIdentity_108 hM h _ _ _)
  obtain ⟨P, hP⟩ := h.algebraMapEqAeval
  obtain ⟨a, rfl⟩ := P.surjective z
  obtain ⟨d, -, hd⟩ := key a
  rw [hP, hd, congrFun zero a, Pi.zero_apply, mul_zero]

theorem inlIffEval (hM : M ≠ 0) (h₄ : 4 ∣ M) (hk : k ≠ 0) (ζ : K) (y : CharZeroDerivationRankGermData g (M * k) → K) :
    ∃ x : (Fin g → ℤ) × (Fin g → ℤ) → CharZeroDerivationRankGermData g M → K, ∀ (s : K →+* ℂ) (n : ℕ) Ω, n.Coprime (M * k) →
      s ζ = ex (2 / (M * k : ℕ) ^ 2) ^ n → subringMvPolynomial Ω → IdealSpanCondition s y (inlInProof_22 (M * k) n Ω 0) →
        IdealSpanCondition s (x 0) (inlInProof_22 M n Ω 0) ∧ ∀ G : MvPolynomial (CharZeroDerivationRankGermData g M) ℂ, G.IsHomogeneous k →
          ((∀ z, eval (inlInProof_22 M n Ω z) G = 0) ↔ ∀ a, eval (s ∘ x a) G = 0) := by
  have N₀ := mul_ne_zero hM hk
  have := NeZero.mk N₀
  choose r hr using SpanBoundArithmeticActionCondition.polynomialIdentity (n := Fin g) (m := M * k)
  choose m hm using fun l => hr l 0
  replace hm (l) : l = SpanBoundArithmeticActionCondition.up (r l) + ((M * k : ℕ) : ℤ) • m l := by
    simpa only [show SpanBoundArithmeticActionCondition.up (0 : toLexInProof (Fin g) (M * k)) = 0 from rfl, zero_add] using hm l
  let Y (l) : K := ζ ^ (((M * k : ℕ) : ℤ) * ((SpanBoundArithmeticActionCondition.up (r l)).1 ⬝ᵥ (m l).2)) * y (r l)
  refine ⟨fun a c => ζ ^ (-(a.1 ⬝ᵥ (k : ℤ) • (SpanBoundArithmeticActionCondition.up c).2)) * Y ((k : ℤ) • SpanBoundArithmeticActionCondition.up c + a), ?_⟩
  rintro s n Ω hn hζ h ⟨κ, infinitePlaceInProof, hκ⟩
  have hz (e : ℤ) : s (ζ ^ e) = ex (2 / (M * k : ℕ) ^ 2) ^ (n * e) := by
    rw [map_zpow₀, hζ, _root_.zpow_mul, zpow_natCast]
  have hY (l) : inlInProof_28 (M * k) Ω 0 (residualByPow n l) = κ * s (Y l) := by
    rw [hm l, residualByPowIdentity, residualByPowIdentity_6, addEqPow_17 N₀, ← inlIdentity_123, hκ, ← hm l, map_mul, hz,
      mul_left_comm κ]
    simp only [residualByPow, dotProduct_smul, smul_eq_mul, mul_left_comm (n : ℤ), Pi.smul_apply, Function.comp_apply]
  have hx (a) : IdealSpanCondition s (fun c => ζ ^ (-(a.1 ⬝ᵥ (k : ℤ) • (SpanBoundArithmeticActionCondition.up c).2)) * Y ((k : ℤ) • SpanBoundArithmeticActionCondition.up c + a))
      (inlInProof_22 M n Ω (mapsToIdentity Ω (nNeValuation (M * k) (residualByPow n a)))) := by
    obtain ⟨u, hu⟩ : ∃ u, u = nNeValuation (M * k) (residualByPow n a) := ⟨_, rfl⟩
    refine ⟨_, mul_ne_zero (SpanBoundArithmeticActionCondition.valueNeZero (-(ofRealIdentity u.1 ⬝ᵥ (Ω *ᵥ ofRealIdentity u.1 + 2 • (0 + ofRealIdentity u.2))))) infinitePlaceInProof, funext fun c => ?_⟩
    rw [inlIdentity_123, ← mulIdentity_778 hk, ← zero_add (mapsToIdentity Ω _), addEqPow_19 h, ← residualByPowIdentity_6,
      ← residualByPowIdentity, hY, Pi.smul_apply, Function.comp_apply, map_mul s (ζ ^ _) (Y _), hz, ← hu]
    simp only [residualByPow, Prod.smul_snd, dotProduct_smul, smul_eq_mul, mul_neg]
    ring
  refine ⟨?_, fun G hG => ⟨fun e a => ?_, fun e => evalEqZero_160 hM h₄ hk hn h hG fun a => ?_⟩⟩
  · simpa [residualByPow, nNeValuation, Prod.mk_zero_zero, SpanBoundArithmeticActionCondition.valueEqZero_40, mapsToIdentity,
      show ofRealIdentity (0 : Fin g → ℝ) = 0 from funext fun _ => Complex.ofReal_zero] using hx 0
  · obtain ⟨d, d₀, hd⟩ := hx a
    have := e (mapsToIdentity Ω (nNeValuation (M * k) (residualByPow n a)))
    rwa [hd, mvPolynomialIdentity_5 hG, mul_eq_zero_iff_left (pow_ne_zero _ d₀)] at this
  · obtain ⟨d, -, hd⟩ := hx a
    rw [hd, mvPolynomialIdentity_5 hG, e, mul_zero]

end ExplicitAbelianVarieties
