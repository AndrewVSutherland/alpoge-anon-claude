import P.NumberFieldHouses.CandidateOrderBounds.ArithmeticAllDegreesFormCondition
import P.AbcPolynomialMethod.BinaryFormAbc.ArithmeticConditionCondition
import P.AbcPolynomialMethod.BinaryFormAbc.ExpBound
import P.AbcPolynomialMethod.BinaryFormAbc.HfdefWittVector

noncomputable section
namespace Arithmetic.AllDegreesForm.BinaryForms
open MvPolynomial

theorem finCasesMvPolynomial : MvPolynomialMvPolynomialCondition_3 := by
  intro R S _ _ f r K G s₀ n₀ M i
  fin_cases i <;>
    simp [mvPolynomialInProof_33, map_sub, map_mul, map_add, map_pow, map_prod, map_C, map_X, map_rename]

end Arithmetic.AllDegreesForm.BinaryForms

end

noncomputable section
namespace Arithmetic.AllDegreesForm.BinaryForms
open NumberField Arithmetic.modularFormCard

variable {F : Type} [Field F] [NumberField F]

private theorem maxPos_7 (x : F) : 0 < max 1 (house x) :=
  lt_max_of_lt_left one_pos

private theorem maxBound_14 {u v : ℝ} (hvImpl : 0 ≤ v) :
    max 1 (u * v) ≤ max 1 u * max 1 v :=
  max_le (one_le_mul_of_one_le_of_one_le (le_max_left _ _) (le_max_left _ _))
    (mul_le_mul (le_max_right _ _) (le_max_right _ _) hvImpl (zero_le_one.trans (le_max_left _ _)))

private theorem mulLeAdd_3 (x y : 𝓞 F) : varLocalHeight (x * y) ≤ varLocalHeight x + varLocalHeight y := by
  unfold varLocalHeight
  rw [← Real.log_mul (maxPos_7 _).ne' (maxPos_7 _).ne']
  refine Real.log_le_log (maxPos_7 _) ?_
  push_cast
  exact (max_le_max le_rfl (house_mul_le _ _)).trans
    (maxBound_14 (house_nonneg _))

private theorem normLeHouse_2 (x : 𝓞 F) :
    |((Algebra.norm ℤ x : ℤ) : ℝ)| ≤ house (x : F) ^ Module.finrank ℚ F := by
  obtain ⟨σ⟩ : Nonempty (F →+* ℂ) := inferInstance
  have hd : 0 < Module.finrank ℚ F := Module.finrank_pos
  have hN : |((Algebra.norm ℤ x : ℤ) : ℝ)| = ‖Algebra.norm ℚ (x : F)‖ := by
    rw [← Algebra.coe_norm_int, ← Rat.norm_cast_real, Real.norm_eq_abs, Rat.cast_intCast]
  rw [hN]
  calc ‖Algebra.norm ℚ (x : F)‖ ≤ ‖σ x‖ * house (x : F) ^ (Module.finrank ℚ F - 1) :=
        norm_norm_le_norm_mul_house_pow _ σ
    _ ≤ house (x : F) * house (x : F) ^ (Module.finrank ℚ F - 1) :=
        mul_le_mul_of_nonneg_right (norm_embedding_le_house _ σ) (pow_nonneg (house_nonneg _) _)
    _ = house (x : F) ^ Module.finrank ℚ F := by
        rw [← pow_succ', Nat.sub_add_cancel hd]

private theorem finrankFinrankPosLe (x : 𝓞 F) : normFinrank x ≤ varLocalHeight x := by
  have hd : (0 : ℝ) < Module.finrank ℚ F := by exact_mod_cast Module.finrank_pos
  unfold normFinrank intLogHeight varLocalHeight
  rw [div_le_iff₀ hd]
  have hle : max 1 |((Algebra.norm ℤ x : ℤ) : ℝ)| ≤ max 1 (house (x : F)) ^ Module.finrank ℚ F :=
    max_le (one_le_pow₀ (le_max_left _ _))
      ((normLeHouse_2 x).trans (pow_le_pow_left₀ (house_nonneg _) (le_max_right _ _) _))
  calc Real.log (max 1 |((Algebra.norm ℤ x : ℤ) : ℝ)|)
      ≤ Real.log (max 1 (house (x : F)) ^ Module.finrank ℚ F) :=
        Real.log_le_log (lt_max_of_lt_left one_pos) hle
    _ = Real.log (max 1 (house (x : F))) * Module.finrank ℚ F := by
        rw [Real.log_pow, mul_comm]

theorem arithmeticAllDegreesForm_7 : NumberFieldExpCondition_2 := fun _ _ _ x y => ⟨mulLeAdd_3 x y, finrankFinrankPosLe x⟩

end Arithmetic.AllDegreesForm.BinaryForms

end

noncomputable section
namespace Arithmetic.AllDegreesForm.BinaryForms
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial

namespace PrimeIsUnitCondition_2

theorem coeffIdentity_8 {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type} {m : ℕ} (ζ : Pt p ι K)
    (x : ι) :
    ev K (fun _ : ι => m + 1) ζ (grpOver p (fun _ : ι => m + 1) K (X x)) = (ζ x).coeff 0 ^ p ^ m := by
  have : (aevalIdentity p (fun _ : ι => m + 1) K x).coeff 0 = X ⟨(x, 0), Nat.succ_pos m⟩ := by
    simp [aevalIdentity, WittVector.coeff_mk]
  rw [grpOver, aeval_X, this, map_pow]
  exact congrArg (· ^ p ^ m) (depEqCoeff (K := K) (dep := fun _ : ι => m + 1) ζ ⟨(x, 0), Nat.succ_pos m⟩)

theorem coeffNeZero {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {w : WittVector p K}
    (hw : IsUnit w) :
    w.coeff 0 ≠ 0 :=
  (hw.map (WittVector.constantCoeff (p := p) (R := K))).ne_zero

end PrimeIsUnitCondition_2

theorem mapPowCoeffIdentity : PrimeIsUnitCondition_2 := by
  intro p _ ι n z a E hn ha
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [map_pow, map_pow, PrimeIsUnitCondition_2.coeffIdentity_8]
  exact pow_ne_zero _ (pow_ne_zero _ (PrimeIsUnitCondition_2.coeffNeZero ha))

end Arithmetic.AllDegreesForm.BinaryForms

end

noncomputable section
namespace Arithmetic.AllDegreesForm.BinaryForms
open MvPolynomial NumberField Arithmetic.modularFormCard Arithmetic.BinaryForms

theorem hcoefMvPolynomial : NumberFieldMvPolynomialCondition_81 := by
  intro F _ _ q j G B hq hG hsq h01Impl hB hcoefImpl
  have hsizeInProof_3 : mvPolynomialInProof_46 j G = mvPolynomialDvdAeval (j : 𝓞 F) G := rfl
  obtain ⟨hhom, -, -, hmapImpl, -⟩ := arithmeticInProof_47 (𝓞 F) (j : 𝓞 F) G
  have hSqrtEqSqrtNonneg : Squarefree (map (algebraMap (𝓞 F) F) (mvPolynomialInProof_46 j G)) := by
    rw [hsizeInProof_3, hmapImpl, map_natCast]
    exact hbackMulIdentity arithmeticInProof_47 F _ _ hsq
  exact hBHcoef polynomialIdentitySupport polynomialCoeff_2 hcoefAlgebraMap F q (mvPolynomialInProof_46 j G) B hq
      (hhom q hG) hSqrtEqSqrtNonneg h01Impl hB hcoefImpl

end Arithmetic.AllDegreesForm.BinaryForms

end

noncomputable section
namespace Arithmetic.AllDegreesForm.BinaryForms
open MvPolynomial Arithmetic.BinaryForms

namespace NumberFieldPrimeCondition_17

theorem evalIdentity_241 {R S : Type} [CommRing R] [CommRing S] (f : R →+* S)
    (G : MvPolynomial (Fin 2) R) :
    eval ![0, 1] (map f G) = f (eval ![0, 1] G) := by
  rw [eval_map, eval, coe_eval₂Hom, hom_eval₂, RingHom.comp_id]
  congr 1
  funext i
  fin_cases i <;> simp

end NumberFieldPrimeCondition_17

open NumberFieldPrimeCondition_17 in
theorem rangeCoeffEval : NumberFieldPrimeCondition_17 := by
  intro F _ _ p _ σ q G wittVectorSubfield_16 u w hq hG hrel hg hΔ
  have logHeightLeFinrank : rangeCoeff (map σ G) 0 1 = σ (eval ![0, 1] G) := evalIdentity_241 σ G
  have hmapImpl : u.map σ * polynomialInProof_7 (map σ G) + w.map σ * Polynomial.derivative
      (polynomialInProof_7 (map σ G)) =
      Polynomial.C (σ wittVectorSubfield_16) := by
    rw [MvPolynomialIsHomogeneousCondition_21.polynomialIdentity_24, Polynomial.derivative_map, ← Polynomial.map_mul,
        ← Polynomial.map_mul,
      ← Polynomial.map_add, hrel, Polynomial.map_C]
  obtain ⟨θ, hinj, hfac⟩ := hfdefWittVector p q (map σ G) hq (hG.map σ) (logHeightLeFinrank ▸ hg) (σ wittVectorSubfield_16) (u.map σ)
      (w.map σ) hΔ hmapImpl
  exact ⟨θ, hinj, by rw [hfac, logHeightLeFinrank]; rfl⟩

end Arithmetic.AllDegreesForm.BinaryForms

end
