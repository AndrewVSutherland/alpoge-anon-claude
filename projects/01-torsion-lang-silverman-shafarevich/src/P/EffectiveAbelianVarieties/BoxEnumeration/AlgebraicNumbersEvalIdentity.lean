import P.EffectiveAbelianVarieties.LevelThetaRelations.IffLtOfLtOfLeUnfold
import P.EffectiveAbelianVarieties.LevelThetaRelations.EvalIdentityEqIntermediateField
import P.EffectiveAbelianVarieties.ComputableAlgebraicNumbers.IsAdmissible

namespace ExplicitAbelianVarieties.AbelianVarietyEnumeration

open ThetaCharacteristics.K GaloisIsCommMonObjOfIsProperOfTheory

variable {g N M s k : ℕ}

theorem realZMODConditionIffAdd {q : ℕ} {x y : (Fin g → ℤ) × (Fin g → ℤ)} : RealZMODCondition q x y ↔ ∃ t, x = y + q • t := by
  refine ⟨fun h => ?_, ?_⟩
  · choose t ht using fun i => (h i).1
    choose u hu using fun i => (h i).2
    exact ⟨(t, u), Prod.ext (funext fun i => by simp [← ht]) (funext fun i => by simp [← hu])⟩
  · rintro ⟨t, rfl⟩ i
    simp

theorem factorialBound_6 (g : ℕ) (hk : 2 ≤ k) : factorialInProof g ≤ denseInProof_2 g k := by
  have h₁ : g.factorial ≤ (g + 1) ^ g := (Nat.factorial_le_pow g).trans (Nat.pow_le_pow_left g.le_succ g)
  have h₂ : g + 2 ≤ 2 * 2 ^ g := by have := @Nat.lt_two_pow_self g; omega
  have h₃ : 2 ^ g * 2 ^ g ≤ ((16 * k) ^ 2) ^ g := by
    rw [← mul_pow]
    exact Nat.pow_le_pow_left (by nlinarith) g
  calc factorialInProof g = 16 * (g + 1) * (g.factorial * (2 ^ g * (g + 2))) := by
        rw [factorialInProof, Nat.factorial_succ, Nat.factorial_succ]
        ring
    _ ≤ 16 * (g + 1) * ((g + 1) ^ g * (k * ((16 * k) ^ 2) ^ g)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul h₁
        ((Nat.mul_le_mul_left _ h₂).trans ((mul_left_comm _ _ _).trans_le (Nat.mul_le_mul hk h₃))))
    _ = _ := by
        rw [denseInProof_2, denseInProof, mul_pow (g + 1)]
        ring

private theorem isPrimitiveRootIffAlgebraicNumbers [NeZero M] {ζ : AlgebraicNumbers} :
    IsPrimitiveRoot ζ (2 * M ^ 2) ↔ ∃ e : AlgebraicNumbers →+* ℂ, e ζ = ex (1 / M ^ 2) := by
  have M₂ : (M : ℂ) ≠ 0 := NeZero.ne _
  have p : IsPrimitiveRoot (ex (1 / M ^ 2)) (2 * M ^ 2) := by
    convert Complex.isPrimitiveRoot_exp _ (NeZero.ne (2 * M ^ 2)) using 1
    rw [ex]
    congr 1
    push_cast
    field_simp
  refine ⟨fun h => ?_, fun ⟨e, h⟩ => (h ▸ p).of_map_of_injective e.injective⟩
  have : Algebra.IsAlgebraic ℚ AlgebraicNumbers := AlgebraicClosure.isAlgebraic ℚ
  obtain ⟨e, he⟩ := (Algebra.IsAlgebraic.range_eval_eq_rootSet_minpoly (F := ℚ) ℂ ζ).ge (Polynomial.mem_rootSet.2
    ⟨minpoly.ne_zero (Algebra.IsIntegral.isIntegral ζ), by
      rw [← Polynomial.cyclotomic_eq_minpoly_rat h (NeZero.pos _),
        Polynomial.cyclotomic_eq_minpoly_rat p (NeZero.pos _), minpoly.aeval]⟩)
  exact ⟨e, he⟩

private theorem valuationIdentityEqEvalIdentity (hM : M ≠ 0) (hN : N ∣ M) {Ω : Matrix (Fin g) (Fin g) ℂ} (h : subringMvPolynomial Ω)
    (l : (Fin g → ℤ) × (Fin g → ℤ)) (b : toLexInProof (Fin g) N) :
    valuationIdentity_4 N Ω (nNeValuation M l) b = evalIdentity_2 (ex (1 / M ^ 2)) (intermediateFieldInProof_3 M Ω) l ((M / N) • SpanBoundArithmeticActionCondition.up b) := by
  obtain ⟨j, rfl⟩ := hN
  have N₀ := left_ne_zero_of_mul hM
  have j₀ : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (right_ne_zero_of_mul hM)
  rw [evalIdentityEqIntermediateField _ _ hM h, valuationIdentityEqIntermediate h, SpanBoundArithmeticActionCondition.wittVectorIdentity, Nat.mul_div_cancel_left _ N₀.bot_lt, ← natCast_zsmul,
    nNeValuation.eq_1 _ (_ • _), SpanBoundArithmeticActionCondition.symEq, smul_smul, Nat.cast_mul, Int.cast_natCast, mul_inv, inv_mul_cancel_right₀ j₀]

theorem FactorialIooCondition.evalIdentityLtOfLtOfLe (hL : factorialInProof g ≤ M) (h₄ : 4 ∣ M) (hN : N ∣ M) {R : Type} [CommRing R] [DecidableEq R]
    {φ : R →+* AlgebraicNumbers} (hφ : Function.Injective φ) {ζ : R} {y : toLexInProof (Fin g) M → R} (h : FactorialIooCondition ζ y) :
    AlgebraicNumbersValuationIdentity (N := N) (M := M) (s := s) fun l b => φ (evalIdentity_2 ζ y (SpanBoundArithmeticActionCondition.up l) ((M / N) • SpanBoundArithmeticActionCondition.up b)) := by
  have hM : M ≠ 0 := (lt_of_lt_of_le (by unfold factorialInProof; positivity) hL).ne'
  have := NeZero.mk hM
  obtain ⟨e, he⟩ := isPrimitiveRootIffAlgebraicNumbers.1 ((h.isPrimitiveRoot_5 hM).map_of_injective hφ)
  obtain ⟨Ω, mvPowerSeriesPderiv, κ, infinitePlaceInProof, hκ⟩ := (iffLtOfLtOfLeUnfold hL h₄ (e := e.comp φ) (e.injective.comp hφ) he).1 h
  refine ⟨e, Ω, κ, mvPowerSeriesPderiv, infinitePlaceInProof, fun l b => ?_⟩
  rw [valuationIdentityEqEvalIdentity hM hN mvPowerSeriesPderiv, hκ, letIInProof_4, ← he]
  exact congrArg _ (elimIdentity_4 _ _ (e.comp φ) ζ y).symm

theorem algebraicNumbersEvalIdentity [DecidableEq AlgebraicNumbers] (hL : factorialInProof g ≤ M) (h₄ : 4 ∣ M) (hN : N ∣ M) (hs : M ≤ s)
    {w : toLexInProof (Fin g) s → toLexInProof (Fin g) N → AlgebraicNumbers} (h : AlgebraicNumbersValuationIdentity (M := M) w) : ∃ (ζ : AlgebraicNumbers) (y : toLexInProof (Fin g) M → AlgebraicNumbers),
      ζ ^ (2 * M ^ 2) = 1 ∧ (∀ r, ∃ l b, y r = w l b) ∧ FactorialIooCondition ζ y ∧
        ∀ l b, w l b = evalIdentity_2 ζ y (SpanBoundArithmeticActionCondition.up l) ((M / N) • SpanBoundArithmeticActionCondition.up b) := by
  have hM : M ≠ 0 := (lt_of_lt_of_le (by unfold factorialInProof; positivity) hL).ne'
  have := NeZero.mk hM
  have := NeZero.mk (ne_zero_of_dvd_ne_zero hM hN)
  obtain ⟨e, Ω, κ, mvPowerSeriesPderiv, infinitePlaceInProof, h⟩ := h
  obtain ⟨ζ, hζ⟩ : ∃ ζ, e ζ = ex (1 / M ^ 2) := by
    obtain ⟨η, hη⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot AlgebraicNumbers (2 * M ^ 2)
    obtain ⟨e', heImpl⟩ := isPrimitiveRootIffAlgebraicNumbers.1 hη
    obtain ⟨n, -, hn⟩ := (hη.map_of_injective e.injective).eq_pow_of_pow_eq_one
      (heImpl ▸ (hη.map_of_injective e'.injective).pow_eq_one)
    exact ⟨η ^ n, (map_pow _ _ _).trans hn⟩
  let y (r : toLexInProof (Fin g) M) : AlgebraicNumbers := w (fun i => (r.1 i).castLE hs, fun i => (r.2 i).castLE hs) 0
  have hy : intermediateFieldInProof_3 M Ω = κ • (e ∘ y) := funext fun r => by
    refine Eq.trans ?_ (h _ 0)
    rw [valuationIdentityEqIntermediate mvPowerSeriesPderiv, show mvPolynomialEqAeval (0 : toLexInProof (Fin g) N) = 0 by ext <;> simp [mvPolynomialEqAeval], SpanBoundArithmeticActionCondition.depEqAlgHom, intermediateFieldInProof_3, SpanBoundArithmeticActionCondition.wittVectorIdentity]
    rfl
  refine ⟨ζ, y, (isPrimitiveRootIffAlgebraicNumbers.2 ⟨e, hζ⟩).pow_eq_one, fun r => ⟨_, _, rfl⟩,
    (iffLtOfLtOfLeUnfold hL h₄ e.injective hζ).2 ⟨Ω, mvPowerSeriesPderiv, κ, infinitePlaceInProof, hy⟩, fun l b => e.injective (mul_left_cancel₀ infinitePlaceInProof ?_)⟩
  rw [← h, valuationIdentityEqEvalIdentity hM hN mvPowerSeriesPderiv, hy, letIInProof_4, elimIdentity_4, hζ]

end ExplicitAbelianVarieties.AbelianVarietyEnumeration
