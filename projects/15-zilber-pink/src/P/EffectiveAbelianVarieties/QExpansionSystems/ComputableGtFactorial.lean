import P.EffectiveAbelianVarieties.ThetaNullHeights.NormExpOfRealMulIDetMulColumn
import P.EffectiveAbelianVarieties.QuasiPeriodicFunctions.ComputablePredComputable

namespace ExplicitAbelianVarieties

open ThetaCharacteristics.K Matrix

open NumberField Height Module QExpansionSystems

variable {g N M : ℕ}

theorem intermediateFieldInProof_52 (hP : MatrixIntermediateFieldCondition_5) (hC : MatrixIntermediateFieldCondition_8) (hM : M ≠ 0) (h₄ : 4 ∣ M)
    {c : ℕ} (h : ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (Ω : Matrix (Fin g) (Fin g) ℂ) l χ u w (α β : ℂ),
      subringMvPolynomial Ω → PhaseCondition χ → α ≠ 0 → finsuppMembership N M (nNeValuation M l) χ (supportMemIdeal Ω) ∘ .inr ∘ .inl = α • (i ∘ u) →
      finsuppMembership N M (nNeValuation M l) χ (supportMemIdeal Ω) ∘ .inr ∘ .inr = β • (i ∘ w) → logHeight u ≤ logHeight w + c * finrank ℚ L) :
    NumberFieldTangentCondition g N M c := by
  rintro L _ _ z l w ⟨μ, -, hw⟩
  obtain ⟨κ, padicAlgCl_21, hy⟩ := z.addSubgroupInProof_4
  obtain ⟨χ, m, n⟩ := intermediateFieldNeZero hP hC hM h₄ z.pNeEval
  have polynomialMvPolynomial (b) : intermediateFieldInProof z.Ω (mvPolynomialEqAeval b) = κ * z.i (z.y b) := congrFun hy b
  have jt (b) : supportMemIdeal z.Ω (mvPolynomialEqAeval b) none = κ * z.i (z.y b) := (hP g _ z.pNeEval _).1.trans (polynomialMvPolynomial b)
  have ne (c) : z.y (χ c) ≠ 0 := fun o => n c (by rw [polynomialMvPolynomial, o, map_zero, mul_zero])
  have D0Impl : phaseInProof_4 g ≠ 0 := by
    unfold phaseInProof_4
    positivity
  have k := h L z.i z.Ω l χ (z.y ^ ((g + 2) * phaseInProof_4 g + 1)) (fun x => (w ^ phaseInProof_4 g) x.1 * z.y x.2)
    ((∏ c, intermediateFieldInProof z.Ω (mvPolynomialEqAeval (χ c))) ^ 4 * κ ^ ((g + 2) * phaseInProof_4 g + 1)) ((M ^ g * μ) ^ phaseInProof_4 g * κ) z.pNeEval m
    (mul_ne_zero (pow_ne_zero _ (Finset.prod_ne_zero_iff.2 fun c _ => n c)) (pow_ne_zero _ padicAlgCl_21))
    (funext fun b => by simp [finsuppMembership, jt, polynomialMvPolynomial, mul_pow, mul_assoc]) (funext fun ⟨I, b⟩ => by
      change (M ^ g * tangentImpl N z.Ω (nNeValuation M l) I) ^ phaseInProof_4 g * supportMemIdeal z.Ω (mvPolynomialEqAeval b) none = _
      simp only [hw, jt, Pi.smul_apply, Function.comp_apply, smul_eq_mul, map_mul, Pi.pow_apply, map_pow, mul_pow]
      ring)
  have y0Impl := logHeight_nonneg z.y
  have u : logHeight (fun x : _ × _ => (w ^ phaseInProof_4 g) x.1 * z.y x.2) ≤ phaseInProof_4 g * logHeight w + logHeight z.y := by
    rw [← logHeight_pow]
    rcases eq_or_ne (w ^ phaseInProof_4 g) 0 with o | o
    · rw [o]
      simpa [← Pi.zero_def] using y0Impl
    · exact (logHeight_fun_mul_eq o (Function.ne_iff.2 ⟨_, ne (0, 0)⟩)).le
  have D1 : (1 : ℝ) ≤ phaseInProof_4 g := Nat.one_le_cast.2 D0Impl.bot_lt
  rw [logHeight_pow] at k
  push_cast at k
  refine le_of_mul_le_mul_left ?_ (one_pos.trans_le D1)
  nlinarith [mul_le_mul_of_nonneg_right D1 (by positivity : (0 : ℝ) ≤ c * finrank ℚ L)]

theorem computableGtFactorial_5 {α : Type} [Primcodable α] {g M R : α → ℕ} (hg : Computable g) (hM : Computable M)
    (hR : Computable R) : Computable fun x => factorialInProof_20 (g x) (M x) (R x) := by
  unfold factorialInProof_20 phaseInProof_7 factorialInProof_63 factorialInProof_13 phaseInProof_5 phaseInProof_4
  fun_prop

end ExplicitAbelianVarieties
