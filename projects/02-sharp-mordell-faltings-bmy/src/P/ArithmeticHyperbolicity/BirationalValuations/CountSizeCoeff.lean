import P.ArithmeticHyperbolicity.BirationalValuations.Coeff
import P.ArithmeticHyperbolicity.BirationalValuations.Derivation
import P.ArithmeticHyperbolicity.BirationalValuations.ExistsCommutingDualDerivations

noncomputable section

open MvPolynomial Arithmetic.V.SchemeSetting Arithmetic.BombieriLang

namespace Arithmetic.SubmoduleSubmoduleCondition_3.TranscendentalXRatFuncTheory

theorem piTensorProductIdentity_6 (f w g : RatFunc ℚ) (hw : w ≠ 0) (hg : g ≠ 0)
    (hD : KaehlerDifferential.D ℚ (RatFunc ℚ) w = g • KaehlerDifferential.D ℚ (RatFunc ℚ) RatFunc.X) :
    existsSubalgebraAlgebraicIndependent ℚ 2 algebraMapIdentity f = (f * w ^ 2 / g ^ 2 / ∏ _e : Fin 2, ∏ _i : Fin 1, w) •
      (PiTensorProduct.tprod (RatFunc ℚ) fun _ : Fin 2 => wedgeD ℚ 1 fun _ : Fin 1 => w :
        PluriForm ℚ (RatFunc ℚ) 1 2) := by
  have h1 : wedgeD ℚ 1 (fun _ : Fin 1 => w) = g • wedgeD ℚ 1 algebraMapIdentity := by
    have := (exteriorPower.ιMulti (RatFunc ℚ) 1 (M := Ω[RatFunc ℚ⁄ℚ])).map_smul_univ (fun _ => g)
      (fun _ => KaehlerDifferential.D ℚ (RatFunc ℚ) RatFunc.X)
    simpa [wedgeD, algebraMapIdentity, hD] using this
  have h2 := (PiTensorProduct.tprod (RatFunc ℚ) (s := fun _ : Fin 2 => ⋀[RatFunc ℚ]^1 (Ω[RatFunc ℚ⁄ℚ]))).map_smul_univ
    (fun _ => g) (fun _ => wedgeD ℚ 1 algebraMapIdentity)
  rw [h1, existsSubalgebraAlgebraicIndependent, h2, smul_smul]
  congr 1
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  field_simp

theorem valuationEqOne_10 {L : Type} [Field L] (O : ValuationSubring L) {a b : L} (ha : a ∈ O) (hb : b ∈ O)
    (hab : a * b = 1) : O.valuation a = 1 := by
  refine le_antisymm ((O.valuation_le_one_iff _).2 ha) ?_
  calc 1 = O.valuation a * O.valuation b := by rw [← map_mul, hab, map_one]
    _ ≤ O.valuation a * 1 := by gcongr; exact (O.valuation_le_one_iff _).2 hb
    _ = O.valuation a := mul_one _

theorem countSizeRatFunc (O : ValuationSubring (RatFunc ℚ)) (hX : RatFunc.X ∈ O) :
    countSize_2.GroundMvPolynomialMonicDownData O (0 : Fin 1) ratFunc_46 := by
  refine ⟨0, (0 : Fin 1), fun i => ?_, ?_, fun _ => le_rfl⟩
  · fin_cases i
    · simp [aevalNeIdeal]
    · simpa [aevalNeIdeal] using hX
  · show O.valuation ratFunc_46 = O.valuation (aeval aevalNeIdeal.x mvPolynomialInProof_302 / aevalNeIdeal.x 0 ^ 6)
    rw [aevalEqRatFunc, aevalNeIdeal.x_zero, one_pow, div_one]

theorem countSize_6 (O : ValuationSubring (RatFunc ℚ)) (f w g : RatFunc ℚ) (l : Option (Fin 1)) (hw : w ≠ 0)
    (hg : g ≠ 0)
    (hD : KaehlerDifferential.D ℚ (RatFunc ℚ) w = g • KaehlerDifferential.D ℚ (RatFunc ℚ) RatFunc.X)
    (hl : l.elim (O.valuation w = 1) fun j => countSize_2.GroundMvPolynomialMonicDownData O j w)
    (hvImpl : O.valuation (f * w ^ 2 / g ^ 2) ^ 2 ≤ ∏ _e : Fin 2, ∏ _i : Fin 1, O.valuation w ^ l.elim 0 countSize_2.weight) :
    countSize_2.RelIndexCondition O (existsSubalgebraAlgebraicIndependent ℚ 2 algebraMapIdentity f) := by
  refine ⟨1, fun _ => f * w ^ 2 / g ^ 2, fun _ _ _ => w, fun _ _ _ => l, fun _ _ _ => ?_, fun _ => hvImpl, ?_⟩
  · cases l with
    | none => exact hl
    | some j => exact Or.inl hl
  · rw [Fin.sum_univ_one]
    exact piTensorProductIdentity_6 f w g hw hg hD

theorem countSizeCoeff (i : Fin 2) (O : ValuationSubring (RatFunc ℚ))
    (hO : ∀ a : ℚ, algebraMap ℚ (RatFunc ℚ) a ∈ O) :
    countSize_2.RelIndexCondition O (existsSubalgebraAlgebraicIndependent ℚ 2 algebraMapIdentity (coeff i)) := by
  have hi : (i : ℕ) ≤ 1 := Nat.lt_succ_iff.1 i.2
  have hs : O.valuation ratFunc_46 ≠ 0 := (Valuation.ne_zero_iff _).2 ratFuncNeZero
  by_cases hX : RatFunc.X ∈ O
  · by_cases hX1 : O.valuation RatFunc.X = 1
    · have h6Impl : O.valuation (6 : RatFunc ℚ) = 1 := by
        refine valuationEqOne_10 O (b := algebraMap ℚ (RatFunc ℚ) 6⁻¹) ?_ (hO _) ?_
        · simp
        · simp
      refine countSize_6 O _ ratFunc_46 (6 * RatFunc.X ^ 5) (some 0) ratFuncNeZero
        (mul_ne_zero (by norm_num) (pow_ne_zero _ RatFunc.X_ne_zero)) ?_ (countSizeRatFunc O hX) ?_
      · rw [ratFunc_46, map_sub, Derivation.leibniz_pow, Derivation.map_one_eq_zero, sub_zero, ← smul_assoc,
          nsmul_eq_mul]
        norm_num
      · simp [coeff, countSize_2, map_mul, map_div₀, map_pow, hX1, h6Impl]
        rw [sq (O.valuation ratFunc_46), ← mul_assoc, inv_mul_cancel₀ hs, one_mul, sq]
    · have hlt : O.valuation RatFunc.X < 1 := lt_of_le_of_ne ((O.valuation_le_one_iff _).2 hX) hX1
      have hw := Valuation.map_one_add_of_lt _ hlt
      refine countSize_6 O _ (1 + RatFunc.X) 1 none ((Valuation.ne_zero_iff _).1 (by rw [hw]; exact one_ne_zero))
        one_ne_zero (by simp) hw ?_
      have h6Impl : O.valuation (RatFunc.X ^ 6) < O.valuation 1 := by
        rw [map_pow, map_one]
        exact pow_lt_one₀ zero_le hlt (by norm_num)
      have hs1 : O.valuation ratFunc_46 = 1 := by
        rw [ratFunc_46, Valuation.map_sub_eq_of_lt_right _ h6Impl, map_one]
      simp [coeff, map_mul, map_div₀, map_pow, hw, hs1]
      exact pow_le_one₀ zero_le (pow_le_one₀ zero_le hlt.le)
  · have hgt : 1 < O.valuation RatFunc.X := lt_of_not_ge fun h => hX ((O.valuation_le_one_iff _).1 h)
    have hinv : O.valuation RatFunc.X⁻¹ < 1 := by
      rw [map_inv₀]
      exact (inv_lt_one₀ (zero_lt_one.trans hgt)).2 hgt
    have hw := Valuation.map_one_add_of_lt _ hinv
    refine countSize_6 O _ (1 + RatFunc.X⁻¹) (-RatFunc.X⁻¹ ^ 2) none
      ((Valuation.ne_zero_iff _).1 (by rw [hw]; exact one_ne_zero)) (by simp [RatFunc.X_ne_zero])
      (by simp [Derivation.leibniz_inv]) hw ?_
    have h6Impl : O.valuation 1 < O.valuation (RatFunc.X ^ 6) := by
      rw [map_pow, map_one]
      exact one_lt_pow₀ hgt (by norm_num)
    have hSumUnivSixIdentity : O.valuation ratFunc_46 = O.valuation RatFunc.X ^ 6 := by
      rw [ratFunc_46, Valuation.map_sub_eq_of_lt_left _ h6Impl, map_pow]
    simp [coeff, map_mul, map_div₀, map_pow, hw, hSumUnivSixIdentity]
    refine pow_le_one₀ zero_le ?_
    rw [div_mul_eq_mul_div, ← pow_mul, ← pow_add, div_le_one₀ (pow_pos (zero_lt_one.trans hgt) _)]
    exact pow_le_pow_right₀ hgt.le (by omega)

theorem countSizeCoeff_2 : countSize_2.IndependentRatiosValuationSubring 2 algebraMapIdentity coeff := by
  have hind : AlgebraicIndependent ℚ algebraMapIdentity :=
    algebraicIndependent_unique_type_iff.2 (RatFunc.transcendental_X (K := ℚ))
  obtain ⟨D, hD⟩ := ZeroLtIffInvLeOneTheory.exists_commuting_dual_derivations algebraMapIdentity hind
  refine ⟨one_pos, ⟨fun h => ?_, algebraMapIdentity, hind, fun i => ?_⟩, fun i O hO => countSizeCoeff i O hO⟩
  · have := congrArg (LinearIndependentIffNotMemSpanIffTheory.derivationInProof_18 2 D) h
    simp [existsSubalgebraAlgebraicIndependent, LinearIndependentIffNotMemSpanIffTheory.derivationEqProd_2, LinearIndependentIffNotMemSpanIffTheory.wedgeDEqMatrix, hD, coeff, ratFuncNeZero] at this
  · fin_cases i
    simp [existsSubalgebraAlgebraicIndependent, coeff, algebraMapIdentity, smul_smul, div_eq_mul_inv]

end Arithmetic.SubmoduleSubmoduleCondition_3.TranscendentalXRatFuncTheory
