import P.EffectiveAbelianVarieties.QExpansionSystems.MatrixGtMul
import P.EffectiveAbelianVarieties.LevelThetaRelations.SubsetAdjoinIdentity
import P.EffectiveAbelianVarieties.ThetaNullHeights.ExponentIdentity

namespace ExplicitAbelianVarieties

open ThetaCharacteristics.K Matrix Complex Arithmetic.AbelianHeights NumberField Module MvPolynomial

variable {g M k : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ}

theorem numberFieldEqAlgebraMap (hL : factorialInProof g ≤ M) (h₄ : 4 ∣ M) (hk : k ≠ 0) : ∃ m : ℕ,
    ∀ Ω : Matrix (Fin g) (Fin g) ℂ, SiegelImpl Ω → ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ)
      (y : CharZeroDerivationRankGermData g M → L), ArithmeticAbelianHeightsCondition i (expInProof M Ω) y →
      ∃ (L' : Type) (_ : Field L') (_ : NumberField L') (_ : Algebra L L') (z : MatrixRootIntermediateFieldData g (M * k) L'),
        z.Ω = Ω ∧ z.i.comp (algebraMap L L') = i ∧ finrank L L' ≤ m := by
  have M₀ : M ≠ 0 := (lt_of_lt_of_le (by unfold factorialInProof; positivity) hL).ne'
  have N₀ : M * k ≠ 0 := mul_ne_zero M₀ hk
  have even : Even M := even_iff_two_dvd.2 (dvd_trans (by norm_num) h₄)
  choose q monic root using fun r => matrixGtMul_2 hL h₄ hk r
  refine ⟨(2 * (M * k) ^ 2) ^ Fintype.card (Option (toLexInProof (Fin g) M)) *
    (Finset.univ.sup fun r => (q r).natDegree) ^ Fintype.card (toLexInProof (Fin g) (M * k)), ?_⟩
  rintro Ω h L _ _ i y ⟨κ, hκ⟩
  have value : ∀ b, phaseInProof_2 b * intermediateFieldInProof_3 M Ω b = κ * i (y b) := fun b =>
    (mulIdentity_20 h.1 b).symm.trans (congrFun hκ b)
  have phase : ∀ b : toLexInProof (Fin g) M, phaseInProof_2 b ≠ 0 := fun b => exp_ne_zero _
  have infinitePlaceInProof : κ ≠ 0 := by
    rintro rfl
    refine subringMvPolynomial.valueNeZero_10 (Ω := Ω) h even M₀ 0 (funext fun b => ?_)
    have e : intermediateFieldInProof Ω (mvPolynomialEqAeval b) = 0 := (mul_eq_zero.1 ((value b).trans (zero_mul _))).resolve_left (phase b)
    rw [ThetaCharacteristics.K.inlIdentity, algebraicIndependentEqZero, smul_zero, zero_add, e, mul_zero, Pi.zero_apply]
  let := i.toAlgebra
  let u : Option (toLexInProof (Fin g) M) → ℂ := fun o => o.elim (ex (1 / (M * k : ℕ) ^ 2)) phaseInProof_2
  have unit : ∀ o, u o ^ (2 * (M * k) ^ 2) = 1 := by
    rintro (_ | b)
    · have : ((M * k : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 N₀
      change ex _ ^ _ = 1
      rw [ex, ← exp_nat_mul, Nat.cast_mul 2, Nat.cast_pow]
      refine (congrArg exp ?_).trans exp_two_pi_mul_I
      field_simp
      norm_num
    · change phaseInProof_2 b ^ _ = 1
      rw [mul_pow, ← mul_assoc, pow_mul, powEqOne_2, one_pow]
  obtain ⟨hIntegrableOnGtRel_2, le₁⟩ := finiteDimensionalLeCard (E := L) (D := 2 * (M * k) ^ 2) (x := u) fun o =>
    ⟨Polynomial.X ^ (2 * (M * k) ^ 2) - Polynomial.C 1, Polynomial.X_pow_sub_C_ne_zero (by positivity) _,
      Polynomial.natDegree_X_pow_sub_C.le, by simp [unit]⟩
  set E := IntermediateField.adjoin L (Set.range u)
  have mem : ∀ o, u o ∈ E := fun o => IntermediateField.subset_adjoin _ _ ⟨o, rfl⟩
  let s : toLexInProof (Fin g) M → E := fun b => algebraMap L E (y b) / ⟨_, mem (some b)⟩
  have hs : ∀ b, algebraMap E ℂ (s b) = κ⁻¹ * intermediateFieldInProof_3 M Ω b := fun b => by
    have := phase b
    rw [map_div₀]
    change i (y b) / phaseInProof_2 b = _
    field_simp
    linear_combination -value b
  let x : toLexInProof (Fin g) (M * k) → ℂ := fun r => κ⁻¹ * intermediateFieldInProof_3 (M * k) Ω r
  obtain ⟨hIntegrableOnGtRel, le₂⟩ := finiteDimensionalLeCard (E := E) (D := Finset.univ.sup fun r => (q r).natDegree) (x := x)
    fun r => ⟨(q r).map (eval₂Hom (algebraMap ℚ E) s), ((monic r).map _).ne_zero,
      Polynomial.natDegree_map_le.trans (Finset.le_sup (f := fun r => (q r).natDegree) (Finset.mem_univ r)), by
        rw [Polynomial.aeval_def, Polynomial.eval₂_map, ← root r (Ω, (Units.mk0 κ infinitePlaceInProof)⁻¹) h]
        congr 1
        refine MvPolynomial.ringHom_ext' (Subsingleton.elim _ _) fun b => ?_
        simpa using hs b⟩
  set F := IntermediateField.adjoin E (Set.range x)
  have : FiniteDimensional L F := FiniteDimensional.trans L E F
  refine ⟨F, inferInstance, NumberField.of_module_finite L F, inferInstance,
    ⟨Ω, algebraMap F ℂ, fun r => ⟨x r, IntermediateField.subset_adjoin _ _ ⟨r, rfl⟩⟩, h,
      ⟨algebraMap E F ⟨_, mem none⟩, ?_⟩, κ, infinitePlaceInProof, funext fun r => (mul_inv_cancel_left₀ infinitePlaceInProof _).symm⟩, rfl, rfl, ?_⟩
  · rfl
  · have := Module.Free.of_divisionRing E F
    rw [← finrank_mul_finrank L E F]
    exact Nat.mul_le_mul le₁ le₂

end ExplicitAbelianVarieties
