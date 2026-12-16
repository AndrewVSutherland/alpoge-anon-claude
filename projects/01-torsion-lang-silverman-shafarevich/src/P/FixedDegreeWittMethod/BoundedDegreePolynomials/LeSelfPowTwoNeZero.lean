import P.FixedDegreeWittMethod.BoundedDegreePolynomials.CardConditionEvalCondition

noncomputable section
namespace Arithmetic.FixedDegree
open MvPolynomial Arithmetic.V Arithmetic.V.GrowthSteps SumAssocPolyTheory

namespace CardConditionDerivationCondition

variable {s r : ℕ} {φ R : Type} [Fintype φ] [DecidableEq φ] [CommRing R]

omit [Fintype φ] in
theorem matrixLeAckMembership (i i' : ArithmeticFixedDegreeCarrier_2 s r φ) (n : ℕ) : derivativeEqHahnSeries i n i' ≤ n := by
  unfold derivativeEqHahnSeries; split_ifs <;> omega

theorem powIdentity_21 (F : ArithmeticFixedDegreeCarrier_2 s r φ → R) (i : ArithmeticFixedDegreeCarrier_2 s r φ) (n : ℕ) :
    ∏ i', F i' ^ derivativeEqHahnSeries i n i' = F i ^ n := by
  simp only [derivativeEqHahnSeries, pow_ite, pow_zero]
  rw [Finset.prod_ite_eq']
  simp

omit [DecidableEq φ] in
theorem derivationIdentity_16 (hfe : ArithmeticFixedDegreeCondition_3) (P : ShapeKindData s r φ) (𝓛 : IsAlgClosedCharZeroCondition_2 (Fin s) r) (g : ℕ)
    (c : 𝓛.γ → R) (x : ArithmeticFixedDegreeCarrier s r φ → R) (E : R) (hE : derivationInProof_2 c x (polynomialMvPolynomial_5 P 𝓛 g) * E = 1)
    (k : ArithmeticFixedDegreeCarrier_2 s r φ → ℕ) (hk : ∀ i, k i ≤ kindInProof g) (a : Poly 𝓛.γ s r φ) :
    E * derivationInProof_2 c x (basicOpenEqPresheaf P 𝓛 g k a) * ∏ i, derivationInProof_2 c x (polyInProof_4 P 𝓛 i) ^ k i =
      derivationInProof_2 c x a := by
  have hD : E * ∏ i, derivationInProof_2 c x (polyInProof_4 P 𝓛 i) ^ kindInProof g = 1 := by
    rw [mul_comm, ← hE, polynomialMvPolynomial_5, map_prod]
    simp only [map_pow]
  have h := hfe R (ArithmeticFixedDegreeCarrier_2 s r φ) (fun i => derivationInProof_2 c x (polyInProof_4 P 𝓛 i)) (kindInProof g) k E
    (derivationInProof_2 c x a) hk hD
  rw [basicOpenEqPresheaf, map_mul, map_prod]
  simp only [map_pow]
  exact h

omit [DecidableEq φ] in
theorem isUnitDerivation_2 (P : ShapeKindData s r φ) (𝓛 : IsAlgClosedCharZeroCondition_2 (Fin s) r) (g : ℕ)
    (c : 𝓛.γ → R) (x : ArithmeticFixedDegreeCarrier s r φ → R) (E : R) (hE : derivationInProof_2 c x (polynomialMvPolynomial_5 P 𝓛 g) * E = 1)
    (i : ArithmeticFixedDegreeCarrier_2 s r φ) : IsUnit (derivationInProof_2 c x (polyInProof_4 P 𝓛 i)) := by
  have hu : IsUnit (derivationInProof_2 c x (polynomialMvPolynomial_5 P 𝓛 g)) := ⟨⟨_, E, hE, by rw [mul_comm]; exact hE⟩, rfl⟩
  simp only [polynomialMvPolynomial_5, map_prod, map_pow] at hu
  exact (isUnit_pow_iff (by unfold kindInProof; positivity)).1 (IsUnit.prod_iff.1 hu i (Finset.mem_univ i))

omit [Fintype φ] [DecidableEq φ] in
theorem polyEqValuationIdentity (P : ShapeKindData s r φ) (𝓛 : IsAlgClosedCharZeroCondition_2 (Fin s) r) (a : Bool) :
    polyInProof_4 P 𝓛 (inrInl_6 a) = valuationIdentity_2 a := rfl

omit [Fintype φ] [DecidableEq φ] in
theorem polyEqCoord (P : ShapeKindData s r φ) (𝓛 : IsAlgClosedCharZeroCondition_2 (Fin s) r) (l : Fin s ⊕ Fin r) :
    polyInProof_4 P 𝓛 (inlInr_21 l) = coordImpl l := rfl

end CardConditionDerivationCondition

open CardConditionDerivationCondition in
theorem leSelfPowTwoNeZero : CardConditionDerivationCondition := by
  intro hfe s r D W T θ e t g φ _ _ P 𝓛 hP R _ c x E hE
  have hW : W ≤ g := by have := hP.2.2; omega
  have hN : g + 1 ≤ kindInProof g := by
    have : g + 2 ≤ (g + 2) ^ 2 := Nat.le_self_pow two_ne_zero _
    unfold kindInProof; omega
  have key := derivationIdentity_16 hfe P 𝓛 g c x E hE
  refine ⟨by simp [derivationCoord, size], fun f => ⟨fun l => ?_, ?_⟩⟩
  · have hl := (hP.1.2.2.2.1 f).1 l
    have k1Impl := key (derivativeEqHahnSeries (inrInl_6 (P.shape f).real) ((P.shape f).e l).toNat)
      (fun i => (matrixLeAckMembership _ i _).trans (by omega)) (polyInProof_9 P 𝓛 f l)
    have k2Impl := key (derivativeEqHahnSeries (inlInr_21 l) 1 + derivativeEqHahnSeries (inrInl_6 (P.shape f).real) (-(P.shape f).e l).toNat)
      (fun i => (Nat.add_le_add (matrixLeAckMembership _ i _) (matrixLeAckMembership _ i _)).trans (by omega))
      (polyInProof_11 P 𝓛 f l)
    have e1 : derivationInProof_2 c x (polyInProof_9 P 𝓛 f l) = derivationInProof_2 c x (coordImpl l) *
        derivationInProof_2 c x (valuationIdentity_2 (P.shape f).real) ^ (-(P.shape f).e l).toNat := by
      simp only [polyInProof_9, map_mul, map_pow]
    have e2 : derivationInProof_2 c x (polyInProof_11 P 𝓛 f l) =
        derivationInProof_2 c x (valuationIdentity_2 (P.shape f).real) ^ (if (P.shape f).kind = 2 then 1 else 0) *
          derivationInProof_2 c x (valuationIdentity_2 (P.shape f).real) ^ ((P.shape f).e l).toNat := by
      rw [polyInProof_11, pow_add, map_mul, map_pow, map_pow]
    rw [e1] at k1Impl
    rw [e2] at k2Impl
    simp only [Pi.add_apply, pow_add, Finset.prod_mul_distrib, powIdentity_21, polyEqValuationIdentity,
      polyEqCoord, pow_one] at k1Impl k2Impl
    have hu := (isUnitDerivation_2 P 𝓛 g c x E hE (inrInl_6 (P.shape f).real)).pow
      ((P.shape f).e l).toNat
    rw [polyEqValuationIdentity] at hu
    have euImpl : derivationInProof_2 c x (mvPolynomialBase P 𝓛 g 0 f (.inl (.inl (.inl (some l))))) =
      derivationInProof_2 c x (basicOpenEqPresheaf P 𝓛 g (derivativeEqHahnSeries (inrInl_6 (P.shape f).real) ((P.shape f).e l).toNat)
        (polyInProof_9 P 𝓛 f l)) := rfl
    have etaleLam : derivationInProof_2 c x (mvPolynomialBase P 𝓛 g 0 f (.inl (.inl (.inr l)))) =
      derivationInProof_2 c x (basicOpenEqPresheaf P 𝓛 g (derivativeEqHahnSeries (inlInr_21 l) 1 +
        derivativeEqHahnSeries (inrInl_6 (P.shape f).real) (-(P.shape f).e l).toNat) (polyInProof_11 P 𝓛 f l)) := rfl
    dsimp only [derivationCoord]
    rw [euImpl, etaleLam]
    refine ⟨by rw [← k1Impl]; ring, hu.mul_right_cancel ?_⟩
    rw [mul_assoc, k1Impl, k2Impl]
  · have k3 := key 0 (fun i => Nat.zero_le _) (polyInProof_8 P 𝓛 e t f)
    simp only [Pi.zero_apply, pow_zero, Finset.prod_const_one, mul_one] at k3
    have evalIdentity : derivationInProof_2 c x (polyInProof_12 P 𝓛 D W T e t g none f) =
      derivationInProof_2 c x (basicOpenEqPresheaf P 𝓛 g 0 (polyInProof_8 P 𝓛 e t f)) := rfl
    dsimp only [derivationCoord]
    rw [evalIdentity, k3, polyInProof_8, map_pow]
