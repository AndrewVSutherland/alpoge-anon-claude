import P.ArithmeticHyperbolicity.BirationalValuations.BirationalData2
import P.ArithmeticHyperbolicity.BirationalValuations.CountSizeCoeff

noncomputable section

open MvPolynomial Arithmetic.V.SchemeSetting Arithmetic.BombieriLang

namespace Arithmetic.SubmoduleSubmoduleCondition_3.TranscendentalXRatFuncTheory

def restrictImpl (G : MvPolynomial (Fin 2) ℚ) : Polynomial ℚ := aeval ![1, Polynomial.X] G

theorem aevalPolynomial_2 {A : Type} [CommRing A] [Algebra ℚ A] (G : MvPolynomial (Fin 2) ℚ) (a : A) :
    aeval ![1, a] G = Polynomial.aeval a (restrictImpl G) := by
  have h : (fun i => Polynomial.aeval a ((![1, Polynomial.X] : Fin 2 → Polynomial ℚ) i)) = ![1, a] := by
    funext i
    fin_cases i <;> simp
  rw [restrictImpl, MvPolynomial.comp_aeval_apply, h]

theorem restrictEqZero {G : MvPolynomial (Fin 2) ℚ} (h : aeval aevalNeIdeal.x G = 0) : restrictImpl G = 0 :=
  transcendental_iff.1 (RatFunc.transcendental_X (K := ℚ)) _ (by rw [← aevalPolynomial_2]; exact h)

theorem oneNeZeroAevalPolynomialMap {F : Type} [Field F] [CharZero F] (t : F) : AdditiveToMulCondition aevalNeIdeal (![1, t] : Fin 2 → F) := by
  refine ⟨fun h => one_ne_zero (congrFun h 0), fun G _ _ hG => ?_⟩
  exact (aevalPolynomial_2 G t).trans (by rw [restrictEqZero hG, map_zero])

theorem valuationSubringValuationMap {F : Type} [Field F] [CharZero F] (t : F)
    (ht : ∀ O : ValuationSubring F, O.valuation 6 = 1 → O.valuation (t ^ 6 - 1) < 1 →
      ∃ ξ, O.valuation ξ < 1 ∧ O.valuation (t ^ 6 - 1) ≤ O.valuation ξ ^ 2) :
    countSize_2.ValuationSubringValuationCondition_4 ({1 / 6} : Finset F) (![1, t] : Fin 2 → F) := by
  show ∀ O : ValuationSubring F, (∀ c ∈ ({1 / 6} : Finset F), c ∈ O) → ∀ (_ : Fin 1) (b : Fin 2),
    (![1, t] : Fin 2 → F) b ≠ 0 → (∀ i : Fin 2, (![1, t] : Fin 2 → F) i / (![1, t] : Fin 2 → F) b ∈ O) →
      (∃ _ : Fin 1, 1 ≤ O.valuation (aeval (![1, t] : Fin 2 → F) mvPolynomialInProof_302 / (![1, t] : Fin 2 → F) b ^ 6)) ∨
        ∃ x, O.valuation x < 1 ∧ ∀ _ : Fin 1,
          O.valuation (aeval (![1, t] : Fin 2 → F) mvPolynomialInProof_302 / (![1, t] : Fin 2 → F) b ^ 6) ^ 1 ≤ O.valuation x ^ 2
  intro O hO _ b hb hbO
  have h6Impl : O.valuation 6 = 1 := valuationEqOne_10 O (b := 1 / 6) (by simp) (hO _ (by simp)) (by norm_num)
  have hT : aeval (![1, t] : Fin 2 → F) mvPolynomialInProof_302 = t ^ 6 - 1 := by simp [mvPolynomialInProof_302]
  suffices key : 1 ≤ O.valuation ((t ^ 6 - 1) / (![1, t] : Fin 2 → F) b ^ 6) ∨
      (O.valuation ((t ^ 6 - 1) / (![1, t] : Fin 2 → F) b ^ 6) ≤ O.valuation (t ^ 6 - 1) ∧
        O.valuation (t ^ 6 - 1) < 1) by
    rw [hT]
    rcases key with key | ⟨hle, hlt⟩
    · exact Or.inl ⟨0, key⟩
    · obtain ⟨ξ, hξ, hMvPolynomialDistinct_4⟩ := ht O h6Impl hlt
      exact Or.inr ⟨ξ, hξ, fun _ => by rw [pow_one]; exact hle.trans hMvPolynomialDistinct_4⟩
  have hunit : ∀ r : F, O.valuation r = O.valuation (t ^ 6 - 1) →
      1 ≤ O.valuation r ∨ (O.valuation r ≤ O.valuation (t ^ 6 - 1) ∧ O.valuation (t ^ 6 - 1) < 1) := by
    intro r hr
    by_cases hlt : O.valuation (t ^ 6 - 1) < 1
    · exact Or.inr ⟨hr.le, hlt⟩
    · exact Or.inl (hr ▸ not_lt.1 hlt)
  fin_cases b
  · exact hunit _ (by simp)
  · have ht0Impl : t ≠ 0 := by simpa using hb
    have hinv : O.valuation     t⁻¹ ≤ 1 := (O.valuation_le_one_iff _).2 (by simpa using hbO 0)
    rw [map_inv₀, inv_le_one₀   (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 ht0Impl))] at hinv
    rcases hinv.eq_or_lt with   h1 | h1
    · exact hunit _ (by simp    [map_div₀, ← h1])
    · refine Or.inl (le_of_eq   ?_)
      have hValuationEqBy_14 : O.valuation 1 < O.valuation (t ^ 6) := by
        rw [map_pow, map_one]
        exact one_lt_pow₀ h1    (by norm_num)
      simp [map_div₀, Valuation.map_sub_eq_of_lt_left _ hValuationEqBy_14, map_pow,
        pow_ne_zero 6 ((Valuation.ne_zero_iff _).2 ht0Impl)]

theorem aevalEqAlgebraMap_7 (i : Fin 2) :
    aeval (![1, RatFunc.X] : Fin 2 → RatFunc ℚ) (X i : MvPolynomial (Fin 2) ℚ) = ratFunc_46 * coeff i := by
  fin_cases i <;> simp [coeff, ratFuncNeZero, mul_div_cancel₀ _ ratFuncNeZero]

theorem ratFuncCoeff_2 (h : BombieriLang.CharZeroModelCondition_3) : CharZeroIntermediateFieldCondition_48 := by
  intro F _ _ hF
  obtain ⟨G, g, -, hG, hfin⟩ := h ℚ (RatFunc ℚ) aevalNeIdeal countSize_2 1 2 1 algebraMapIdentity coeff (fun i => X i) ratFunc_46
    ⟨∅, eq_top_iff.2 fun x _ => by simpa using SubfieldClass.ratCast_mem (⊥ : IntermediateField ℚ ℚ) x⟩
    countSizeCoeff_2 ratFuncNeZero (fun i => ⟨isHomogeneous_X ℚ i, aevalEqAlgebraMap_7 i⟩)
  have hP : restrictImpl G ≠ 0 := fun h0 => hG ((aevalPolynomial_2 G RatFunc.X).trans (by rw [h0, map_zero]))
  refine ((Polynomial.finite_setOfPred_isRoot (Polynomial.map_ne_zero (f := algebraMap ℚ F) hP)).union
    ((hfin F {1 / 6} hF).image fun v => v 0)).subset fun t ht => ?_
  by_cases h0 : aeval (![1, t] : Fin 2 → F) G = 0
  · left
    show Polynomial.IsRoot _ t
    rw [Polynomial.IsRoot.def, Polynomial.eval_map, ← Polynomial.aeval_def]
    exact (aevalPolynomial_2 G t).symm.trans h0
  · right
    refine ⟨fun _ => t, ⟨![1, t], oneNeZeroAevalPolynomialMap t, h0, valuationSubringValuationMap t ht, fun i => ?_⟩, rfl⟩
    fin_cases i
    show t * aeval (![1, t] : Fin 2 → F) (X 0 : MvPolynomial (Fin 2) ℚ) =
      aeval (![1, t] : Fin 2 → F) (X 1 : MvPolynomial (Fin 2) ℚ)
    simp

end Arithmetic.SubmoduleSubmoduleCondition_3.TranscendentalXRatFuncTheory

namespace Arithmetic.SubmoduleSubmoduleCondition_3

theorem arithmeticInProof_314 : ArithmeticCondition_484 :=
  TranscendentalXRatFuncTheory.ratFuncCoeff_2

end Arithmetic.SubmoduleSubmoduleCondition_3
