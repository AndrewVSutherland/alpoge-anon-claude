import P.FixedDegreeWittMethod.BoundedDegreePolynomials.CardConditionEvalCondition

noncomputable section
namespace Arithmetic.FixedDegree
open MvPolynomial Arithmetic.V Arithmetic.V.GrowthSteps SumAssocPolyTheory

namespace CardConditionDerivationCondition_3

variable {s r : ℕ} {φ : Type}

theorem powIdentity_21 [Fintype φ] [DecidableEq φ] {R : Type} [CommMonoid R]
    (F : ArithmeticFixedDegreeCarrier_2 s r φ → R) (i₀ : ArithmeticFixedDegreeCarrier_2 s r φ) (n : ℕ) :
    ∏ i, F i ^ SumAssocPolyTheory.derivativeEqHahnSeries i₀ n i = F i₀ ^ n := by
  simp [SumAssocPolyTheory.derivativeEqHahnSeries, pow_ite]

theorem natAbsBound_2 {ι : Type} [Fintype ι] (κ : DepTauCardDepData ι) (D W : ℕ) :
    κ.valuationEqOne_2 D W ≤ D + W + 2 * ∑ l, (κ.e l).natAbs + 1 := by
  unfold DepTauCardDepData.valuationEqOne_2
  generalize κ.kind = k
  fin_cases k <;> simp
  omega

theorem iccBound_5 {κ : DepTauCardDepData (Fin s ⊕ Fin r)} {W : ℕ} (h : κ.ShiftCondition W) :
    ∑ l, (κ.e l).natAbs ≤ (s + r) * W := by
  calc ∑ l, (κ.e l).natAbs ≤ ∑ _l : Fin s ⊕ Fin r, W := Finset.sum_le_sum fun l _ => h.1 l
    _ = (s + r) * W := by simp

theorem shapeIccBoundLe [Fintype φ] [DecidableEq φ] {P : ShapeKindData s r φ} {D W T θ g : ℕ}
    (hP : P.NumberFieldLogHeightCondition W T θ g) (hg : s + r + D + W ≤ g) (j : Fin (s + 1)) (f : φ)
    (i : ArithmeticFixedDegreeCarrier_2 s r φ) : inrInlShape P D W j f i ≤ kindInProof g := by
  obtain ⟨-, -, -, hValueNeZero_21, hG, -⟩ := hP
  have h1 := natAbsBound_2 (P.shape f) D W
  have h2 := iccBound_5 (hValueNeZero_21 f)
  have h3 := (hG (j : ℕ)).1
  have h4 : (s + r) * W ≤ g * g := Nat.mul_le_mul (by omega) (by omega)
  have hs : ∀ (i₀ : ArithmeticFixedDegreeCarrier_2 s r φ) n, SumAssocPolyTheory.derivativeEqHahnSeries i₀ n i ≤ n := fun i₀ n => by
    unfold SumAssocPolyTheory.derivativeEqHahnSeries
    split_ifs <;> omega
  have hk : inrInlShape P D W j f i ≤ (P.shape f).valuationEqOne_2 D W + P.G j := by
    have h5 := hs (inrInl_6 (P.shape f).real) ((P.shape f).valuationEqOne_2 D W)
    have h6Impl := hs inrInl_17 (P.G j)
    simp only [inrInlShape, Pi.add_apply]
    split_ifs
    · omega
    · simp only [Pi.zero_apply]
      omega
  unfold kindInProof
  nlinarith

theorem prodEqValuationIdentity [Fintype φ] [DecidableEq φ] (P : ShapeKindData s r φ) (𝓛 : IsAlgClosedCharZeroCondition_2 (Fin s) r)
    (D W : ℕ) {R : Type} [CommRing R] (c : 𝓛.γ → R) (x : ArithmeticFixedDegreeCarrier s r φ → R) (j : Fin (s + 1))
    (f : φ) : ∏ i, derivationInProof_2 c x (polyInProof_4 P 𝓛 i) ^ inrInlShape P D W j f i =
      derivationInProof_2 c x (valuationIdentity_2 (P.shape f).real) ^ (P.shape f).valuationEqOne_2 D W *
        derivationInProof_2 c x (size (P.shape f).real) ^ P.G j := by
  simp only [inrInlShape, Pi.add_apply, pow_add, Finset.prod_mul_distrib, powIdentity_21]
  cases (P.shape f).real
  · simp [polyInProof_4, inrInl_6, size]
  · simp only [↓reduceIte, powIdentity_21]
    simp [polyInProof_4, inrInl_6, inrInl_17, size]

end CardConditionDerivationCondition_3

open CardConditionDerivationCondition_3 in
theorem mulCommMapProd : CardConditionDerivationCondition_3 := by
  intro hFE s r D W T θ e t g φ _ _ P 𝓛 hsetImpl R _ c x E hE z f j κ u v
  obtain ⟨hP, -, hg⟩ := hsetImpl
  have hden : E * ∏ i, derivationInProof_2 c x (polyInProof_4 P 𝓛 i) ^ kindInProof g = 1 := by
    rw [mul_comm, ← hE]
    simp [polynomialMvPolynomial_5, map_prod, map_pow]
  have key := hFE R (ArithmeticFixedDegreeCarrier_2 s r φ) (fun i => derivationInProof_2 c x (polyInProof_4 P 𝓛 i)) (kindInProof g)
    (inrInlShape P D W j f) E (derivationInProof_2 c x (polyInProof_10 P 𝓛 D T j f))
    (fun i => shapeIccBoundLe hP (by omega) j f i) hden
  rw [prodEqValuationIdentity] at key
  calc z.β (some j) f * u ^ κ.valuationEqOne_2 D W * v ^ P.G j
      = E * (derivationInProof_2 c x (polyInProof_10 P 𝓛 D T j f) * ∏ i, derivationInProof_2 c x (polyInProof_4 P 𝓛 i) ^
          (kindInProof g - inrInlShape P D W j f i)) * (derivationInProof_2 c x (valuationIdentity_2 (P.shape f).real) ^
          (P.shape f).valuationEqOne_2 D W * derivationInProof_2 c x (size (P.shape f).real) ^ P.G j) := by
        simp only [z, κ, u, v, derivationCoord, polyInProof_12, basicOpenEqPresheaf, Option.elim, map_mul,
          map_prod, map_pow]
        ring
    _ = derivationInProof_2 c x (polyInProof_10 P 𝓛 D T j f) := key
    _ = _ := by simp [z, derivationCoord, polyInProof_10, map_prod, map_pow]

end Arithmetic.FixedDegree
