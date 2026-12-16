import P.NumberFieldHouses.BinaryFormHouses.NumberFieldMvPolynomialCondition
import P.NumberFieldHouses.IdealNormBounds.FinrankBoundFinrankNonneg
import P.NumberFieldHouses.IdealNormBounds.Split

noncomputable section
namespace Arithmetic.AllDegreesForm.BinaryForms.DataImpl
open NumberField Module MvPolynomial Arithmetic.modularFormCard Arithmetic.AllDegreesForm
open ArithmeticProofFramework.PrimePowerModules.RadicalEqProdPrimeFactorsRadicalTheory (ex)

private theorem evalIdentity_286 {R : Type} [CommRing R] {r : ℕ} (z : ArithmeticAllDegreesFormCarrier r → R)
    (P : MvPolynomial (Fin 2) R) :
    eval z (rename ![(.inl 0 : ArithmeticAllDegreesFormCarrier r), .inl 1] P) = eval ![z (.inl 0), z (.inl 1)] P := by
  have hz : z ∘ ![(.inl 0 : ArithmeticAllDegreesFormCarrier r), .inl 1] = ![z (.inl 0), z (.inl 1)] := by
    funext i
    fin_cases i <;> rfl
  rw [eval_rename, hz]

private theorem oneLeProd_5 {F : Type} [Field F] [NumberField F] {n : ℕ} (x : 𝓞 F) (u : Fin n → 𝓞 F)
    (K : ℕ) (e : Fin n → ℕ) (w : InfinitePlace F) (hx : 1 ≤ w (x : F)) (hu : ∀ i, 1 ≤ w (u i : F)) :
    1 ≤ w ((x ^ K * ∏ i, u i ^ e i : 𝓞 F) : F) := by
  push_cast
  rw [map_mul, map_pow, map_prod]
  exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ hx)
    (Finset.one_le_prod₀ fun i _ => by rw [map_pow]; exact one_le_pow₀ (hu i))

private theorem cLeNormFinrank (hL : NumberFieldNormFinrankCondition) {F : Type} [Field F] [NumberField F] (x : 𝓞 F)
    (hx : x ≠ 0) (c : ℝ) (hc : ∀ w : InfinitePlace F, c ≤ Real.log (w (x : F))) : c ≤ normFinrank x := by
  have hxF : (x : F) ≠ 0 := by exact_mod_cast hx
  have hpos : ∀ w : InfinitePlace F, 0 < w (x : F) := fun w => w.pos_iff.mpr hxF
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hnorm : |((Algebra.norm ℤ x : ℤ) : ℝ)| = ∏ w : InfinitePlace F, w (x : F) ^ w.mult := by
    rw [InfinitePlace.prod_eq_abs_norm, ← Algebra.coe_norm_int]
    push_cast
    rfl
  have differentiableOnEqExp : Real.log |((Algebra.norm ℤ x : ℤ) : ℝ)| = ∑ w : InfinitePlace F, w.mult * Real.log (w (x : F)) := by
    rw [hnorm, Real.log_prod (fun w _ => (pow_pos (hpos w) _).ne')]
    simp [Real.log_pow]
  have hsum : finrank ℚ F * c ≤ ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (w (x : F)) := by
    rw [← InfinitePlace.sum_mult_eq, Nat.cast_sum, Finset.sum_mul]
    exact Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (hc w) (Nat.cast_nonneg _)
  have key := (hL F x x hx hx).2.2.2.2
  rw [differentiableOnEqExp] at key
  nlinarith

theorem hcoefHlead : ∀ (_ : NumberFieldLogCondition_3) (_ : NumberFieldNormFinrankCondition) (_ : NumberFieldMvPolynomialCondition_66) (_ : NumberFieldLogCondition_6)
    (_ : NumberFieldLogCondition_4) (_ : NumberFieldInfinitePlaceCondition_15) (_ : NumberFieldInfinitePlaceCondition_14), NumberFieldMvPolynomialCondition_75 := by
  intro _ hL hP hN hU hS hB F _ _ q r K G H a b hr hG hH hcoefImpl hb hab hh
  obtain ⟨j, x, y, hj, -, -, hlead, hY, hw, hLogLeLx, hLogBound_51, hnorm, hLLeY, hradImpl, hSubringClosure⟩ :=
    hP F q G H a b hG hH hcoefImpl hb hab hh
  set Y := eval ![x, y] (mvPolynomialInProof_46 j G) with hAlgebraMapEqAeval
  obtain ⟨β, ζ, s₀, hMulIdentity_44, hs₀, hInfinitePlace_25, hPowEqMulBound, hInfinitePlace_26⟩ := hN F r (by omega) Y hY
  obtain ⟨u, n₀, y', hn₀, hu0, hfac, hInfinitePlace_27, hLiouville, hlu, hInfinitePlace_22, hSphereMembership, hwu⟩ := hU F r hr Y hY
  set ψ := ∏ i, u i ^ (ex r i - 1)
  have hx0 : x ≠ 0 := by
    obtain ⟨w⟩ : Nonempty (InfinitePlace F) := inferInstance
    have hxF : (x : F) ≠ 0 := w.pos_iff.mp (lt_of_lt_of_le one_pos (hw w).1)
    exact fun h => hxF (by rw [h]; exact_mod_cast rfl)
  have finsuppSingle_54 : ψ ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (hu0 i)
  have hConstantCoeffEqZero : x ^ K * ψ ≠ 0 := mul_ne_zero (pow_ne_zero _ hx0) finsuppSingle_54
  have hPowIdentity_44 : ∀ w : InfinitePlace F, 1 ≤ w ((x ^ K * ψ : 𝓞 F) : F) := fun w =>
    oneLeProd_5 x u K _ w (hw w).1 fun i => hwu w i
  obtain ⟨ζ', ρ', hsplit, hHsplit, hHsplit_2⟩ := hS F β ζ s₀ (x ^ K * ψ) hMulIdentity_44 hConstantCoeffEqZero hPowIdentity_44
  obtain ⟨s', t', M, hrootsInProof_8, hM0Impl, hMDivisibility_2, hlt', hAddIdentity_26⟩ := hB F x y hx0 (fun w => (hw w).1) hnorm
  have hLogIdentity_8 : AbcStatement.ht ((a : F) / b) - Real.log (2 * (finrank ℚ F + q + 1)) ≤ normFinrank x :=
    cLeNormFinrank hL x hx0 _ fun w => (hw w).2
  have hlφ : normFinrank (x ^ K * ψ) = K * normFinrank x + normFinrank ψ := by
    rw [(hL F (x ^ K) ψ (pow_ne_zero _ hx0) finsuppSingle_54).2.2.1, (hL F x x hx0 hx0).2.2.2.1 K]
  have hPowEqBy_193 : varLocalHeight (x ^ K * ψ) ≤ K * varLocalHeight x + varLocalHeight ψ := by
    linarith [(Arithmetic.F.finrankBoundFinrankNonneg F (x ^ K) ψ).1, Arithmetic.F.powLeMul_21 Arithmetic.F.finrankBoundFinrankNonneg x K]
  refine ⟨j, Sum.elim ![x, y, β, Y * ζ ^ r, ζ', ρ', y', x ^ K * ψ, s', t'] u, s₀, n₀, M, ?_⟩
  refine
    { rel := ?_
      shift := hj
      lead := hlead
      iffBasicOpen := hY
      ne := ⟨hs₀, hn₀, hM0Impl, hx0, hConstantCoeffEqZero⟩
      coeff := hSubringClosure
      const := ⟨hInfinitePlace_25, hInfinitePlace_27, hMDivisibility_2⟩
      value := hLLeY
      point := ⟨hLogLeLx, hLogBound_51, hLogIdentity_8⟩
      unit := ⟨hPowEqMulBound, hInfinitePlace_26⟩
      mvPolynomialInProof_4 := ?_
      hInlBound := ?_
      sizes := ⟨hHsplit, (by linarith : varLocalHeight ρ' ≤ varLocalHeight β + 3 * logInProof_25 F), hLiouville, hAddIdentity_26, hlt', hlu⟩ }
  · intro i
    fin_cases i <;>
      simp only [mvPolynomialInProof_33, evalIdentity_286, Sum.elim_inl, Sum.elim_inr, map_sub, map_mul, map_add,
        map_pow, map_prod, eval_C, eval_X, Matrix.cons_val, Fin.reduceFinMk, Fin.isValue] <;>
      try simp only [← hAlgebraMapEqAeval]
    · rw [← hMulIdentity_44]; ring
    · exact sub_eq_zero.mpr hfac
    · exact sub_eq_zero.mpr hsplit
    · exact sub_self _
    · exact sub_eq_zero.mpr hrootsInProof_8
  · show K * normFinrank x + ((1 - 2 / (r : ℝ)) * normFinrank Y - heightOneSpectrumIntValuation_2 q G a b - logInProof_25 F) ≤
      normFinrank (x ^ K * ψ)
    rw [hlφ]
    linarith
  · show varLocalHeight (x ^ K * ψ) ≤ K * varLocalHeight x + normFinrank Y + r ^ 4 * logInProof_25 F
    linarith

end Arithmetic.AllDegreesForm.BinaryForms.DataImpl
