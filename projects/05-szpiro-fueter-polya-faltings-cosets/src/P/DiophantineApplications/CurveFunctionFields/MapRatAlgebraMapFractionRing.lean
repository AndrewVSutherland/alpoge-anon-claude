module
public import P.DiophantineApplications.CurveFunctionFields.ExteriorPowerAlternatingMapLinear

@[expose] public section

noncomputable section
namespace Arithmetic.Deduction.RationalValues.MapRatAlgebraMapToIntermediateTheory
open MvPolynomial Arithmetic.V.SchemeSetting

variable {K : Type} [Field K] [CharZero K]

def mvPolynomialInProof_676 (a : Fin 4 → K) : MvPolynomial (Fin 4) ℚ →+* MvPolynomial (Fin 1) K :=
  (aeval fun i => C (a i) * X 0 : MvPolynomial (Fin 4) ℚ →ₐ[ℚ] MvPolynomial (Fin 1) K).toRingHom

theorem mvPolynomialAeval_46 (a : Fin 4 → K) (p : MvPolynomial (Fin 4) ℚ) :
    mvPolynomialInProof_676 a p = aeval (fun i => C (a i) * X 0 : Fin 4 → MvPolynomial (Fin 1) K) p := rfl

theorem mvPolynomialEqZero_77 (a : Fin 4 → K) {p : MvPolynomial (Fin 4) ℚ} (hp : mvPolynomialInProof_676 a p = 0)
    (d : ℕ) : mvPolynomialInProof_676 a (homogeneousComponent d p) = 0 := by
  have hh : ∀ j, mvPolynomialInProof_676 a (homogeneousComponent j p) ∈ homogeneousSubmodule (Fin 1) K j := fun j => by
    rw [mem_homogeneousSubmodule, mvPolynomialAeval_46]
    simpa using (homogeneousComponent_isHomogeneous j p).aeval _ fun i => isHomogeneous_C_mul_X (a i) 0
  have h := congrArg (homogeneousComponent d) hp
  rw [← sum_homogeneousComponent p, map_sum, map_sum, map_zero] at h
  rw [Finset.sum_eq_single d (fun j _ hj => by simp [homogeneousComponent_of_mem (hh j), Ne.symm hj])
    (fun hd => by
      rw [homogeneousComponent_eq_zero d p (by simp only [Finset.mem_range, not_lt] at hd; omega), map_zero,
        map_zero]), homogeneousComponent_of_mem (hh d)] at h
  simpa using h

def coneImpl (a : Fin 4 → K) (h0 : a 0 = 1) : ProjVariety ℚ where
  M := 3
  ideal := RingHom.ker (mvPolynomialInProof_676 a)
  isPrime := RingHom.ker_isPrime _
  homogeneous p hp d := mvPolynomialEqZero_77 a hp d
  relevant := ⟨0, fun h => by
    rw [RingHom.mem_ker, mvPolynomialAeval_46, aeval_X] at h
    rw [h0, C_1, one_mul] at h
    exact X_ne_zero 0 h⟩

def fractionRingMvPolynomial_10 : K →+* FractionRing (MvPolynomial (Fin 1) K) :=
  (algebraMap (MvPolynomial (Fin 1) K) (FractionRing (MvPolynomial (Fin 1) K))).comp C

omit [CharZero K] in
theorem injectiveInProof_190 : Function.Injective (fractionRingMvPolynomial_10 (K := K)) :=
  (IsFractionRing.injective (MvPolynomial (Fin 1) K) _).comp (C_injective _ _)

def coneFracField (a : Fin 4 → K) (h0 : a 0 = 1) : (coneImpl a h0).FracFieldInProof →+* FractionRing (MvPolynomial (Fin 1) K) :=
  IsFractionRing.lift (A := MvPolynomial (Fin ((coneImpl a h0).M + 1)) ℚ ⧸ (coneImpl a h0).ideal)
    (g := (algebraMap (MvPolynomial (Fin 1) K) (FractionRing (MvPolynomial (Fin 1) K))).comp
      (RingHom.kerLift (mvPolynomialInProof_676 a)))
    ((IsFractionRing.injective (MvPolynomial (Fin 1) K) _).comp (RingHom.kerLift_injective _))

theorem coneEqAlgebraMap_2 (a : Fin 4 → K) (h0 : a 0 = 1) (i : Fin 4) :
    coneFracField a h0 ((coneImpl a h0).coordImpl i) = fractionRingMvPolynomial_10 (a i) *
      algebraMap (MvPolynomial (Fin 1) K) (FractionRing (MvPolynomial (Fin 1) K)) (X 0) := by
  unfold coneFracField ProjVariety.coordImpl
  rw [IsFractionRing.lift_algebraMap]
  show algebraMap (MvPolynomial (Fin 1) K) _
    (RingHom.kerLift (mvPolynomialInProof_676 a) (Ideal.Quotient.mk (RingHom.ker (mvPolynomialInProof_676 a)) (X i))) = _
  rw [RingHom.kerLift_mk, mvPolynomialAeval_46, aeval_X, map_mul]
  rfl

theorem coneIdentity_72 (a : Fin 4 → K) (h0 : a 0 = 1) (i j : Fin 4) :
    coneFracField a h0 ((coneImpl a h0).coordImpl i / (coneImpl a h0).coordImpl j) = fractionRingMvPolynomial_10 (a i / a j) := by
  have hX : algebraMap (MvPolynomial (Fin 1) K) (FractionRing (MvPolynomial (Fin 1) K)) (X 0) ≠ 0 :=
    fun h => X_ne_zero (R := K) 0 ((IsFractionRing.injective _ _) (h.trans (map_zero _).symm))
  rw [map_div₀, coneEqAlgebraMap_2, coneEqAlgebraMap_2, mul_div_mul_right _ _ hX, map_div₀]

theorem existsIntermediateFieldCone (a : Fin 4 → K) (h0 : a 0 = 1) (z : (coneImpl a h0).functionFieldInProof) : ∃ k, fractionRingMvPolynomial_10 k = coneFracField a h0 z := by
  let F : IntermediateField ℚ (coneImpl a h0).FracFieldInProof := ((fractionRingMvPolynomial_10 (K := K)).fieldRange.comap (coneFracField a h0)).toIntermediateField
    fun q => ⟨algebraMap ℚ K q, by rw [RingHom.map_rat_algebraMap, RingHom.map_rat_algebraMap]⟩
  have hF : (coneImpl a h0).functionFieldInProof ≤ F := IntermediateField.adjoin_le_iff.2 (by
    rintro _ ⟨i, j, -, rfl⟩
    exact ⟨a i / a j, (coneIdentity_72 a h0 i j).symm⟩)
  exact hF z.2

def arithmeticDeduction_7 (a : Fin 4 → K) (h0 : a 0 = 1) (z : (coneImpl a h0).functionFieldInProof) : K := (existsIntermediateFieldCone a h0 z).choose

theorem arithmeticDeductionIdentity (a : Fin 4 → K) (h0 : a 0 = 1) (z : (coneImpl a h0).functionFieldInProof) :
    fractionRingMvPolynomial_10 (arithmeticDeduction_7 a h0 z) = coneFracField a h0 z := (existsIntermediateFieldCone a h0 z).choose_spec

def mvPolynomialFrame (a : Fin 4 → K) (h0 : a 0 = 1) : (coneImpl a h0).functionFieldInProof →+* K where
  toFun := arithmeticDeduction_7 a h0
  map_one' := injectiveInProof_190 (by
    rw [arithmeticDeductionIdentity, RingHom.map_one fractionRingMvPolynomial_10, OneMemClass.coe_one, RingHom.map_one (coneFracField a h0)])
  map_mul' x y := injectiveInProof_190 (by
    rw [arithmeticDeductionIdentity, RingHom.map_mul fractionRingMvPolynomial_10, arithmeticDeductionIdentity, arithmeticDeductionIdentity, MulMemClass.coe_mul,
      RingHom.map_mul (coneFracField a h0)])
  map_zero' := injectiveInProof_190 (by
    rw [arithmeticDeductionIdentity, RingHom.map_zero fractionRingMvPolynomial_10, ZeroMemClass.coe_zero, RingHom.map_zero (coneFracField a h0)])
  map_add' x y := injectiveInProof_190 (by
    rw [arithmeticDeductionIdentity, RingHom.map_add fractionRingMvPolynomial_10, arithmeticDeductionIdentity, arithmeticDeductionIdentity, AddMemClass.coe_add,
      RingHom.map_add (coneFracField a h0)])

theorem arithmeticDeductionEq (a : Fin 4 → K) (h0 : a 0 = 1) (z : (coneImpl a h0).functionFieldInProof) :
    fractionRingMvPolynomial_10 (mvPolynomialFrame a h0 z) = coneFracField a h0 z := arithmeticDeductionIdentity a h0 z

theorem coneIdentity_55 (a : Fin 4 → K) (h0 : a 0 = 1) (i j : Fin 4) (h : (coneImpl a h0).coordImpl i / (coneImpl a h0).coordImpl j ∈ (coneImpl a h0).functionFieldInProof) :
    mvPolynomialFrame a h0 ⟨(coneImpl a h0).coordImpl i / (coneImpl a h0).coordImpl j, h⟩ = a i / a j :=
  injectiveInProof_190 (by rw [arithmeticDeductionEq, ← coneIdentity_72])

end Arithmetic.Deduction.RationalValues.MapRatAlgebraMapToIntermediateTheory
