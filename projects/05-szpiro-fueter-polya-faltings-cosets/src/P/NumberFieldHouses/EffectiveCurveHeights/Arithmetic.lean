import P.NumberFieldHouses.EffectiveCurveHeights.ArithmeticCondition
import P.NumberFieldHouses.IdealNormBounds.PolyCanonicalEmbedding

namespace Arithmetic.D
open NumberField Polynomial ArithmeticProofFramework
open ArithmeticProofFramework.ResidueGeometry (PrimeFieldClosure)

def arithmeticInProof_26 (cg ci : ℕ → ℕ → ℕ → ℕ) (a N d : ℕ) : ℕ := cg a N d + ci a N d

theorem isHomogeneousInProof_3 {R S ι : Type} [CommSemiring R] [CommSemiring S] {f : R →+* S}
    (hf : Function.Injective f) {φ : MvPolynomial ι R} {n : ℕ} (h : (MvPolynomial.map f φ).IsHomogeneous n) :
    φ.IsHomogeneous n := fun d hd => h (by rwa [MvPolynomial.coeff_map, ne_eq, map_eq_zero_iff f hf])

theorem MvPolynomialMonicMonicWittVectorData.algebraMapIdentity_11 {R K : Type} [CommRing R] [Field K] {a N : ℕ} {G : (MvPolynomial (Fin 2) R)[X]}
    (hG : MvPolynomialMonicMonicWittVectorData a N G) (φ : R →+* K) : SubfieldWittVectorCondition a N (G.map (MvPolynomial.map φ)) where
  monic := hG.monic.map _
  deg := by rw [hG.monic.natDegree_map, hG.deg]
  hom i hi := by
    rw [Polynomial.coeff_map]
    exact (hG.hom i hi).map φ

theorem mvPolynomialIdentity_42 {F : Type} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime]
    (σ : 𝓞 F →+* WittVector p (PrimeFieldClosure p)) (G : (MvPolynomial (Fin 2) (𝓞 F))[X]) :
    subringSubfield σ G = G.map (MvPolynomial.map (isReducedIdeal.comp σ)) := by
  rw [subringSubfield, Polynomial.map_map]
  congr 1
  ext <;> simp

theorem hstrictPullbackRangeConst {cg ci : ℕ → ℕ → ℕ → ℕ} (hg : NumberFieldFinrankCondition_160 cg) (hi : NumberFieldFinrankCondition_113 ci) :
    NumberFieldFinrankCondition_212 (arithmeticInProof_26 cg ci) := by
  intro a N d F _ _ hd matrixSubmoduleZMod α₁ β₁ mvPolynomialInProof_1024 Λ hΛ hSubMemIdeal hstrictPullback h01Impl rangeConst hValueEqZero_28 hSumIdentity_3 hclImpl
  obtain ⟨AevalCondition_6, naturalInProof_39, hAevalConditionHstrictPullback, hAevalConditionHstrictPullback_2⟩ := hg a N d F hd matrixSubmoduleZMod α₁ β₁ mvPolynomialInProof_1024 Λ hΛ hSubMemIdeal hstrictPullback h01Impl rangeConst hValueEqZero_28 hSumIdentity_3 hclImpl
  obtain ⟨Ei, hEi, hHstrictPullbackRangeConst_3, hHstrictPullbackRangeConst_4⟩ := hi a N d F hd matrixSubmoduleZMod α₁ β₁ mvPolynomialInProof_1024 Λ hΛ hSubMemIdeal hstrictPullback h01Impl rangeConst
  refine ⟨AevalCondition_6 * Ei, mul_ne_zero naturalInProof_39 hEi, ?_, fun p _ σ hFinrankEqBy hkp => ?_⟩
  · calc intLogHeight (AevalCondition_6 * Ei) ≤ intLogHeight AevalCondition_6 + intLogHeight Ei := modularFormCard.arithmeticBound _ _
      _ ≤ cg a N d * (1 + Λ) + ci a N d * (1 + Λ) := add_le_add hAevalConditionHstrictPullback hHstrictPullbackRangeConst_3
      _ = (arithmeticInProof_26 cg ci a N d : ℝ) * (1 + Λ) := by
        simp only [arithmeticInProof_26, Nat.cast_add]
        ring
  · have hpg : ¬ (p : ℤ) ∣ AevalCondition_6 := fun h => hFinrankEqBy (dvd_mul_of_dvd_left h Ei)
    have hpi : ¬ (p : ℤ) ∣ Ei := fun h => hFinrankEqBy (dvd_mul_of_dvd_right h AevalCondition_6)
    have hlam : mvPolynomialInProof_1024.IsHomogeneous (a - 1) :=
      isHomogeneousInProof_3 (IsFractionRing.injective (𝓞 F) F) hstrictPullback.hlam
    refine ⟨hstrictPullback.a1, hstrictPullback.N2, ?_, hlam.map _, hHstrictPullbackRangeConst_4 p σ hpi hkp, hAevalConditionHstrictPullback_2 p σ hpg hkp⟩
    rw [mvPolynomialIdentity_42]
    exact hSubMemIdeal.algebraMapIdentity_11 _

end Arithmetic.D
