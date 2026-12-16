import Mathlib
import P.EllipticTranscendence.IsogenyEstimates.RatFuncDenom
import P.EllipticTranscendence.IsogenyEstimates.TaylorExpansion
import P.EllipticTranscendence.IsogenyEstimates.AddValuationWithTop
import P.EllipticTranscendence.DifferentialElimination.PowerSeriesDerivation
import P.EllipticTranscendence.DifferentialElimination.NumberFieldLamCondition

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace IsogenyEstimates.X

open MvPolynomial NumberField IsDedekindDomain IsogenyEstimates.G IsogenyEstimates.E

noncomputable section

abbrev MvPolynomialCarrier_2 : Type := MvPolynomial (Fin 10) ℤ

def ev {F : Type*} [CommRing F] (x : Fin 10 → F) : MvPolynomialCarrier_2 →+* F := (aeval x).toRingHom

def mvPolynomialInProof_180 : MvPolynomialCarrier_2 := mvPolynomialInProof_173 0 - mvPolynomialInProof_74 0

def bindMvPolynomial (b : Y) : MvPolynomialCarrier_2 := bind₁ mvPolynomialInProof_74 b

def factorialMvPolynomial_3 (μ c : ℕ) : MvPolynomialCarrier_2 :=
  C (μ.factorial : ℤ) * mvPolynomialInProof_180 ^ (μ + 1) +
    ∑ i : Fin 3, C ((c : ℤ) ^ (i.val + 1)) * mvPolynomialInProof_156 μ (IsogenyEstimates.M.powerSeries_7 i)

def polynomialInProof_16 (μ T c : ℕ) : Polynomial MvPolynomialCarrier_2 :=
  Polynomial.C (C ((μ.factorial * T.factorial : ℕ) : ℤ)) +
    ∑ i : Fin 3, ∑ j ∈ Finset.Ioo μ T,
      Polynomial.C (C ((c ^ (i.val + 1) * μ.factorial * (T.factorial / j.factorial) : ℕ) : ℤ) *
        bindMvPolynomial ((D ℤ)^[j] (X (IsogenyEstimates.M.powerSeries_7 i)))) * Polynomial.X ^ (j - μ - 1)

def rangeNatDegree_3 {F : Type*} [CommRing F] (PpImpl : Polynomial MvPolynomialCarrier_2) (x : Fin 10 → F) (u v : F) : F :=
  ∑ n ∈ Finset.range (PpImpl.natDegree + 1), ev x (PpImpl.coeff n) * u ^ n * v ^ (PpImpl.natDegree - n)

def VarsUnivFilterCondition (z : ℕ) (f g : MvPolynomialCarrier_2) : Prop :=
  ∃ A B : MvPolynomialCarrier_2, A.vars ⊆ univFilter_4 z ∧ B.vars ⊆ univFilter_4 z ∧ A * f + B * g ≠ 0 ∧
    (A * f + B * g).vars ⊆ univFilter_4 (z - 1)

def polynomialInProof_12 (lam : Fin 10 → MvPolynomialCarrier_2) (μ T' c : ℕ) (N PpImpl : Polynomial MvPolynomialCarrier_2) (α β' : MvPolynomialCarrier_2) :
    Polynomial MvPolynomialCarrier_2 :=
  Polynomial.C (C (((T' + μ).factorial ^ PpImpl.natDegree : ℕ) : ℤ) * α) * N +
    Polynomial.C β' * ∑ i ∈ Finset.range (PpImpl.natDegree + 1),
      Polynomial.C (PpImpl.coeff (PpImpl.natDegree - i) *
          C (((T' + μ).factorial ^ (PpImpl.natDegree - i) : ℕ) : ℤ)) *
        (Polynomial.X * (polynomialInProof_16 μ (T' + μ) c).map (bind₁ lam)) ^ i

def aevalMvPolynomial_7 {F : Type*} [CommRing F] (j : Fin 10) (c : Fin 10 → ℕ) (ξ : Fin 10 → F) : Fin 10 → F :=
  fun i => aeval ξ (mvPolynomialInProof_72 j c i)

def bindInProof_3 (j : Fin 10) (c : Fin 10 → ℕ) (P : Fin 10 → MvPolynomialCarrier_2) : Fin 10 → MvPolynomialCarrier_2 :=
  fun i => bind₁ (mvPolynomialDvdAeval j c) (P i)

def bindMvPolynomial_2 (j : Fin 10) (c : Fin 10 → ℕ) (mu : Fin 10 → MvPolynomialCarrier_2) : Fin 10 → MvPolynomialCarrier_2 :=
  fun i => bind₁ mu (mvPolynomialInProof_72 j c i)

def encodeBoundElim : Prop :=
  ∀ (F : Type) [Field F] [CharZero F] (x : Fin 10 → F) (z δ : ℕ) (ξ : Fin 10 → F)
    (lam mu m : Fin 10 → MvPolynomialCarrier_2), 1024 ≤ δ → LamAevalCondition x z δ ξ lam mu m →
    (∀ i, l1InProof_2 (lam i) ≤ 2 ^ δ ∧ l1InProof_2 (mu i) ≤ 2 ^ δ) →
    (∀ j : Fin 10, z ≤ j.val → l1InProof_2 (m j) ≤ 2 ^ δ) →
    ∀ (j1Impl j2Impl : Fin 10) (c1 c2 : Fin 10 → ℕ), j1Impl.val < z → j2Impl.val < z →
      (∀ i, c1 i ≤ δ ^ 14 + 1) → (∀ i, c2 i ≤ δ ^ 62 + 1) →
      LamAevalCondition x z δ (aevalMvPolynomial_7 j1Impl c1 ξ) (bindInProof_3 j1Impl c1 lam) (bindMvPolynomial_2 j1Impl c1 mu) (bindInProof_3 j1Impl c1 m) ∧
      LamAevalCondition x z δ (aevalMvPolynomial_7 j2Impl c2 (aevalMvPolynomial_7 j1Impl c1 ξ)) (bindInProof_3 j2Impl c2 (bindInProof_3 j1Impl c1 lam))
        (bindMvPolynomial_2 j2Impl c2 (bindMvPolynomial_2 j1Impl c1 mu)) (bindInProof_3 j2Impl c2 (bindInProof_3 j1Impl c1 m))

def NumberFieldLamCondition_4 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (y q : Fin 5 → F), q 0 - y 0 ≠ 0 →
    ∀ (z δ : ℕ) (ξ : Fin 10 → F) (lam mu m : Fin 10 → MvPolynomialCarrier_2),
    1024 ≤ δ → LamAevalCondition (appendInProof y q) z δ ξ lam mu m →
    ∀ (FractionRingMvPolynomialCarrier : Type) [Field FractionRingMvPolynomialCarrier] [CharZero FractionRingMvPolynomialCarrier] (η : Fin 10 → FractionRingMvPolynomialCarrier), IntermediateFieldAdjoinCondition_8 z δ ξ m η →
      ∃ N : Polynomial MvPolynomialCarrier_2, N.coeff 0 ≠ 0 ∧ N.natDegree ≤ matrixZMod_7 δ ∧
        (∀ i, (N.coeff i).vars ⊆ univFilter_4 z ∧ (N.coeff i).totalDegree ≤ δ ^ 14 ∧
          l1InProof_2 (N.coeff i) ≤ 2 ^ (δ ^ 312)) ∧
        (N.map (ev η)).eval (aevalLamLam lam η) = 0

def NumberFieldHeightOneSpectrum_36 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (S : Finset (HeightOneSpectrum (𝓞 F)))
    (ξ : Fin 10 → F) (t : F) (N : Polynomial MvPolynomialCarrier_2) (n0 : ℤ), n0 ≠ 0 → N.coeff 0 = C n0 →
    (∀ w ∈ S, (∀ i, w.valuation F (ξ i) ≤ 1) ∧ Core.numberFieldHeightOneSpectrum w t < 1 ∧
      Core.numberFieldHeightOneSpectrum w ((N.map (ev ξ)).eval t) ≤ Core.numberFieldHeightOneSpectrum w t) →
    ∑ w ∈ S, Real.log (Core.numberFieldHeightOneSpectrum w t)⁻¹ / (Module.finrank ℚ F : ℝ) ≤ Real.log |(n0 : ℝ)|

def CharZeroDerivationCondition_14 : Prop :=
  ∀ (F : Type) [Field F] [CharZero F] (z δ : ℕ) (ξ : Fin 10 → F) (m : Fin 10 → MvPolynomialCarrier_2)
    (FractionRingMvPolynomialCarrier : Type) [Field FractionRingMvPolynomialCarrier] [CharZero FractionRingMvPolynomialCarrier] (η : Fin 10 → FractionRingMvPolynomialCarrier), IntermediateFieldAdjoinCondition_8 z δ ξ m η →
    ∀ (w : Fin 10), w.val + 1 = z → ∀ (l : FractionRingMvPolynomialCarrier) (d : Fin 10 → Derivation ℚ FractionRingMvPolynomialCarrier FractionRingMvPolynomialCarrier),
    (∀ i : Fin 10, i.val < z → DetIdentityCondition z η (d i) i) → (∃ i : Fin 10, i.val < z ∧ d i l ≠ 0) →
    ∀ inlInr_2 : MvPolynomialCarrier_2, inlInr_2.vars ⊆ univFilter_4 z → 0 < inlInr_2.totalDegree →
      ∃ c : Fin 10 → ℕ, (∀ i, c i ≤ inlInr_2.totalDegree + 1) ∧ (∀ i, w ≤ i → c i = 0) ∧
        TotalDegreeCondition_2 w (bind₁ (mvPolynomialDvdAeval w c) inlInr_2) ∧
        ∀ d' : Derivation ℚ FractionRingMvPolynomialCarrier FractionRingMvPolynomialCarrier, DetIdentityCondition z (fun i => aeval η (mvPolynomialInProof_72 w c i)) d' w → d' l ≠ 0

def CharZeroTranscendentalCondition_23 : Prop :=
  ∀ (zilberPinkHeightsIdentity K : Type) [Field zilberPinkHeightsIdentity] [CharZero zilberPinkHeightsIdentity] [Field K] [Algebra zilberPinkHeightsIdentity K] (σ : K),
    Transcendental zilberPinkHeightsIdentity σ → FiniteDimensional (IntermediateField.adjoin zilberPinkHeightsIdentity {σ}) K →
    ∀ (N : Polynomial zilberPinkHeightsIdentity) (ρ sumSubDistribSubEqAddNegGt : ℕ), N ≠ 0 → N.natDegree ≤ sumSubDistribSubEqAddNegGt →
      Module.finrank (IntermediateField.adjoin zilberPinkHeightsIdentity {σ}) K ≤ ρ →
      ∀ (ι : Type) [Fintype ι] (nu : ι → AddValuation K (WithTop ℤ)) (pi : ι → K),
        Function.Injective nu → (∀ j, AlgebraMapCondition_10 (κ := zilberPinkHeightsIdentity) σ (nu j) (pi j)) →
        (∀ j, 0 < nu j (Polynomial.aeval σ N)) → Fintype.card ι ≤ sumSubDistribSubEqAddNegGt * ρ

def CharZeroAddValuationCondition : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (ι : Type) [Fintype ι]
    (nu : ι → AddValuation K (WithTop ℤ)), (∀ j (r : ℕ), r ≠ 0 → nu j (r : K) = 0) →
    ∀ (x : Fin 10 → K) (μ : ℕ), aeval x mvPolynomialInProof_180 ≠ 0 →
      (∀ j, 0 < nu j (aeval x mvPolynomialInProof_180) → ∃ i ∈ ({2, 3, 4} : Finset (Fin 5)),
        nu j (aeval x (mvPolynomialInProof_156 μ i)) ≤ ((μ : ℤ) : WithTop ℤ)) →
      ∃ c : ℕ, c ≤ 3 * Fintype.card ι ∧ aeval x (factorialMvPolynomial_3 μ c) ≠ 0 ∧ ∀ j,
        nu j (aeval x (factorialMvPolynomial_3 μ c)) = min (nu j (aeval x mvPolynomialInProof_180 ^ (μ + 1)))
            (({2, 3, 4} : Finset (Fin 5)).inf fun i => nu j (aeval x (mvPolynomialInProof_156 μ i))) ∧
          nu j (aeval x (factorialMvPolynomial_3 μ c)) ≤ nu j (aeval x mvPolynomialInProof_180 ^ μ)

def injectiveNeSubmatrix : Prop :=
  ∀ (F : Type) [Field F] [CharZero F] (z δ : ℕ) (ξ : Fin 10 → F) (lam m : Fin 10 → MvPolynomialCarrier_2),
    1024 ≤ δ → ∀ (FractionRingMvPolynomialCarrier : Type) [Field FractionRingMvPolynomialCarrier] [CharZero FractionRingMvPolynomialCarrier] (η : Fin 10 → FractionRingMvPolynomialCarrier), IntermediateFieldAdjoinCondition_8 z δ ξ m η →
    ∀ w : Fin 10, w.val + 1 = z → ∀ inlInr_2 : MvPolynomialCarrier_2, TotalDegreeCondition_2 w inlInr_2 → inlInr_2.totalDegree ≤ δ ^ 14 →
    aevalLamLam lam η ≠ 0 →
    (∀ (nu : AddValuation FractionRingMvPolynomialCarrier (WithTop ℤ)) (π : FractionRingMvPolynomialCarrier), AlgebraMapCondition_10 (κ := intermediateFieldInProof_26 z η) (η w) nu π →
      0 < nu (aevalLamLam lam η) → ∃ i ∈ ({2, 3, 4} : Finset (Fin 5)),
        nu (aeval η (bind₁ lam (mvPolynomialInProof_156 (relInProof δ) i)) / ((relInProof δ).factorial : FractionRingMvPolynomialCarrier)) ≤
          (((relInProof δ : ℕ) : ℤ) : WithTop ℤ)) →
    ∃ c : ℕ, c ≤ 3 * δ ^ 24 ∧ aeval η (bind₁ lam (factorialMvPolynomial_3 (relInProof δ) c)) ≠ 0 ∧
      ∀ (nu : AddValuation FractionRingMvPolynomialCarrier (WithTop ℤ)) (π : FractionRingMvPolynomialCarrier), AlgebraMapCondition_10 (κ := intermediateFieldInProof_26 z η) (η w) nu π →
        0 < nu (aeval η inlInr_2) →
          nu (aeval η (bind₁ lam (factorialMvPolynomial_3 (relInProof δ) c))) = min (nu (aevalLamLam lam η ^ (relInProof δ + 1)))
              (({2, 3, 4} : Finset (Fin 5)).inf fun i => nu (aeval η (bind₁ lam (mvPolynomialInProof_156 (relInProof δ) i)))) ∧
            nu (aeval η (bind₁ lam (factorialMvPolynomial_3 (relInProof δ) c))) ≤ nu (aevalLamLam lam η ^ relInProof δ)

def logLeSubmodule : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (y q : Fin 5 → F) (z δ : ℕ) (ξ : Fin 10 → F)
    (lam mu m : Fin 10 → MvPolynomialCarrier_2), 1024 ≤ δ → LamAevalCondition (appendInProof y q) z δ ξ lam mu m →
    ∀ (FractionRingMvPolynomialCarrier : Type) [Field FractionRingMvPolynomialCarrier] [CharZero FractionRingMvPolynomialCarrier] (η : Fin 10 → FractionRingMvPolynomialCarrier), IntermediateFieldAdjoinCondition_8 z δ ξ m η →
    ∀ w : Fin 10, w.val + 1 = z → ∀ inlInr_2 : MvPolynomialCarrier_2, TotalDegreeCondition_2 w inlInr_2 → inlInr_2.totalDegree ≤ δ ^ 14 →
    ∀ c : ℕ, c ≤ 3 * δ ^ 24 → aevalLamLam lam η ≠ 0 → aeval η (bind₁ lam (factorialMvPolynomial_3 (relInProof δ) c)) ≠ 0 →
    (∀ (nu : AddValuation FractionRingMvPolynomialCarrier (WithTop ℤ)) (π : FractionRingMvPolynomialCarrier), AlgebraMapCondition_10 (κ := intermediateFieldInProof_26 z η) (η w) nu π →
      0 < nu (aeval η inlInr_2) →
        nu (aeval η (bind₁ lam (factorialMvPolynomial_3 (relInProof δ) c))) ≤ nu (aevalLamLam lam η ^ relInProof δ)) →
    ∃ PpImpl : Polynomial MvPolynomialCarrier_2,
      (∀ n, (PpImpl.coeff n).vars ⊆ univFilter_4 z) ∧ (∀ n ≤ PpImpl.natDegree, (PpImpl.coeff n).totalDegree + n ≤ δ ^ 43) ∧
      ∑ n ∈ Finset.range (PpImpl.natDegree + 1), l1InProof_2 (PpImpl.coeff n) ≤ 2 ^ (δ ^ 892) ∧
      rangeNatDegree_3 PpImpl η (aevalLamLam lam η ^ relInProof δ) (aeval η (bind₁ lam (factorialMvPolynomial_3 (relInProof δ) c))) = 0 ∧
      VarsUnivFilterCondition z inlInr_2 PpImpl.leadingCoeff

def finitePlaceLeHeight : Prop :=
  ∀ (z δ : ℕ) (w : Fin 10), w.val + 1 = z → 1024 ≤ δ →
    ∀ inlInr_2 b0Impl : MvPolynomialCarrier_2, TotalDegreeCondition_2 w inlInr_2 → inlInr_2.totalDegree ≤ δ ^ 14 →
    l1InProof_2 inlInr_2 ≤ 2 ^ (δ ^ 312) * (δ ^ 14 + 2) ^ (δ ^ 14) →
    b0Impl.vars ⊆ univFilter_4 z → b0Impl.totalDegree ≤ δ ^ 43 → l1InProof_2 b0Impl ≤ 2 ^ (δ ^ 892) → VarsUnivFilterCondition z inlInr_2 b0Impl →
      ∃ α β' : MvPolynomialCarrier_2, α.vars ⊆ univFilter_4 z ∧ β'.vars ⊆ univFilter_4 z ∧ α * inlInr_2 + β' * b0Impl ≠ 0 ∧
        (α * inlInr_2 + β' * b0Impl).vars ⊆ univFilter_4 (z - 1) ∧
        α.totalDegree ≤ δ ^ 62 ∧ β'.totalDegree ≤ δ ^ 62 ∧
        (α * inlInr_2 + β' * b0Impl).totalDegree ≤ δ ^ 62 ∧
        l1InProof_2 α ≤ 2 ^ (δ ^ 1530) ∧ l1InProof_2 β' ≤ 2 ^ (δ ^ 1530) ∧
        l1InProof_2 (α * inlInr_2 + β' * b0Impl) ≤ 2 ^ (δ ^ 1530)

def NumberFieldHeightOneSpectrum_34 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (w : HeightOneSpectrum (𝓞 F)) (y q : Fin 5 → F)
    (μ T' c : ℕ), 1 ≤ T' → q 0 - y 0 ≠ 0 → Core.TaylorExpansionImpl w y q (T' + μ) →
      Core.numberFieldHeightOneSpectrum w (((T' + μ).factorial : F) * aeval (appendInProof y q) (factorialMvPolynomial_3 μ c) / (q 0 - y 0) ^ μ -
          (q 0 - y 0) * (polynomialInProof_16 μ (T' + μ) c).eval₂ (ev (appendInProof y q)) (q 0 - y 0)) ≤
        Core.numberFieldHeightOneSpectrum w (q 0 - y 0) ^ T'

def NumberFieldHeightOneSpectrum_54 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (w : HeightOneSpectrum (𝓞 F)) (y q : Fin 5 → F)
    (ξ : Fin 10 → F) (lam : Fin 10 → MvPolynomialCarrier_2), (∀ i, aeval ξ (lam i) = appendInProof y q i) →
    (∀ i, w.valuation F (ξ i) ≤ 1) →
    ∀ (μ T' c : ℕ) (N PpImpl : Polynomial MvPolynomialCarrier_2) (α β' : MvPolynomialCarrier_2), q 0 - y 0 ≠ 0 →
      (N.map (ev ξ)).eval (q 0 - y 0) = 0 →
      rangeNatDegree_3 PpImpl ξ ((q 0 - y 0) ^ μ) (aeval (appendInProof y q) (factorialMvPolynomial_3 μ c)) = 0 →
      Core.numberFieldHeightOneSpectrum w (((T' + μ).factorial : F) * aeval (appendInProof y q) (factorialMvPolynomial_3 μ c) / (q 0 - y 0) ^ μ -
          (q 0 - y 0) * (polynomialInProof_16 μ (T' + μ) c).eval₂ (ev (appendInProof y q)) (q 0 - y 0)) ≤
        Core.numberFieldHeightOneSpectrum w (q 0 - y 0) ^ T' →
      Core.numberFieldHeightOneSpectrum w (((polynomialInProof_12 lam μ T' c N PpImpl α β').map (ev ξ)).eval (q 0 - y 0)) ≤
        Core.numberFieldHeightOneSpectrum w (q 0 - y 0) ^ T'

def NumberFieldLamCondition_6 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (y q : Fin 5 → F) (z δ K : ℕ) (ξ : Fin 10 → F)
    (lam mu m : Fin 10 → MvPolynomialCarrier_2), 1024 ≤ K → K ≤ δ → LamAevalCondition (appendInProof y q) z δ ξ lam mu m →
    ∀ w : Fin 10, w.val + 1 = z → ∀ c1 : Fin 10 → ℕ, (∀ i, c1 i ≤ δ ^ 14 + 1) →
    ∀ (c : ℕ) (N PpImpl : Polynomial MvPolynomialCarrier_2) (α β' : MvPolynomialCarrier_2), c ≤ 3 * δ ^ 24 →
      TotalDegreeCondition_2 w (N.coeff 0) → N.natDegree ≤ matrixZMod_7 δ →
      (∀ i, (N.coeff i).vars ⊆ univFilter_4 z ∧ (N.coeff i).totalDegree ≤ δ ^ 14 ∧
        l1InProof_2 (N.coeff i) ≤ 2 ^ (δ ^ 312) * (δ ^ 14 + 2) ^ (δ ^ 14)) →
      (∀ n, (PpImpl.coeff n).vars ⊆ univFilter_4 z) → (∀ n ≤ PpImpl.natDegree, (PpImpl.coeff n).totalDegree + n ≤ δ ^ 43) →
      ∑ n ∈ Finset.range (PpImpl.natDegree + 1), l1InProof_2 (PpImpl.coeff n) ≤ 2 ^ (δ ^ 892) →
      α.vars ⊆ univFilter_4 z → β'.vars ⊆ univFilter_4 z → α.totalDegree ≤ δ ^ 62 → β'.totalDegree ≤ δ ^ 62 →
      l1InProof_2 α ≤ 2 ^ (δ ^ 1530) → l1InProof_2 β' ≤ 2 ^ (δ ^ 1530) →
      (α * N.coeff 0 + β' * PpImpl.leadingCoeff).vars ⊆ univFilter_4 (z - 1) →
      0 < (α * N.coeff 0 + β' * PpImpl.leadingCoeff).totalDegree →
      (α * N.coeff 0 + β' * PpImpl.leadingCoeff).totalDegree ≤ δ ^ 62 →
      (N.map (ev ξ)).eval (q 0 - y 0) = 0 →
      ∃ T' D0Impl : ℕ, 1 ≤ D0Impl ∧ T' = K * D0Impl ∧ T' ≤ δ ^ 673 ∧
        ∃ subgroupRingAut : MvPolynomialCarrier_2, subgroupRingAut ≠ 0 ∧ subgroupRingAut.vars ⊆ univFilter_4 z ∧ subgroupRingAut.totalDegree ≤ D0Impl ∧
          EncArrTopEncData (bind₁ (mvPolynomialInProof_72 w c1) subgroupRingAut) (AddSubmonoidIsFormCondition δ) ∧
          ∀ p : HeightOneSpectrum (𝓞 F), (∀ i, p.valuation F (ξ i) ≤ 1) →
            Core.numberFieldHeightOneSpectrum p (((polynomialInProof_12 lam (relInProof δ) T' c N PpImpl α β').map (ev ξ)).eval (q 0 - y 0)) ≤
              Core.numberFieldHeightOneSpectrum p (q 0 - y 0) ^ T' →
            Core.numberFieldHeightOneSpectrum p (aeval ξ subgroupRingAut) ≤ Core.numberFieldHeightOneSpectrum p (q 0 - y 0) ^ T'

def NumberFieldLamCondition_8 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (y q : Fin 5 → F) (ξ : Fin 10 → F) (δ : ℕ)
    (lam mu : Fin 10 → MvPolynomialCarrier_2), LamIsHomogeneousCondition δ lam mu → (∀ i, aeval ξ (lam i) = appendInProof y q i) →
    ∀ (K D0Impl T' : ℕ) (subgroupRingAut : MvPolynomialCarrier_2) (S : Finset (HeightOneSpectrum (𝓞 F))),
      1 ≤ K → K ≤ δ → 1 ≤ D0Impl → T' = K * D0Impl → subgroupRingAut.totalDegree ≤ D0Impl → EncArrTopEncData subgroupRingAut (AddSubmonoidIsFormCondition δ) →
      aeval ξ subgroupRingAut ≠ 0 → (∀ w ∈ S, Core.numberFieldHeightOneSpectrum w (aeval ξ subgroupRingAut) ≤ Core.numberFieldHeightOneSpectrum w (q 0 - y 0) ^ T') →
      ∑ w ∈ S, Real.log (Core.numberFieldHeightOneSpectrum w (q 0 - y 0))⁻¹ / (Module.finrank ℚ F : ℝ) ≤
        Height.logHeight (Core.coreInProof_22 y q) / (Module.finrank ℚ F : ℝ) / (K : ℝ) +
          2 * (AddSubmonoidIsFormCondition δ : ℝ)

def NumberFieldValuationCondition_3 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (y q : Fin 5 → F), ValuationCondition y → ValuationCondition q → q 0 - y 0 ≠ 0 →
    ∀ K : ℕ, 1024 ≤ K → ∀ (z δ : ℕ) (ξ : Fin 10 → F) (lam mu m : Fin 10 → MvPolynomialCarrier_2),
      K ≤ δ → δ ≤ K ^ (50000 ^ 10) → LamAevalCondition (appendInProof y q) z δ ξ lam mu m → FilterCondition z δ ξ →
      (∀ i, l1InProof_2 (lam i) ≤ 2 ^ δ ∧ l1InProof_2 (mu i) ≤ 2 ^ δ) →
      (∀ j : Fin 10, z ≤ j.val → l1InProof_2 (m j) ≤ 2 ^ δ) →
        affineHeightImpl (y 0) ≤ (Core.coreInProof_2 K : ℝ) ∨ Core.IntermediateFieldSubmoduleMatrixData y (Core.coreInProof_2 K) ∨
          ∀ S : Finset (HeightOneSpectrum (𝓞 F)), (∀ w ∈ S, ∀ T ≤ Core.coreInProof_2 K, Core.TaylorExpansionImpl w y q T) →
            ∑ w ∈ S, Real.log (Core.numberFieldHeightOneSpectrum w (q 0 - y 0))⁻¹ / (Module.finrank ℚ F : ℝ) ≤
              Height.logHeight (Core.coreInProof_22 y q) / (Module.finrank ℚ F : ℝ) / (K : ℝ) +
                (Core.coreInProof_2 K : ℝ)

theorem coreInProof_83 (h2 : AlgebraicNumbersCondition) (h5 : NumberFieldValuationCondition_3) : Core.Core := by
  intro F _ _ y q hy hq ht K hK
  obtain ⟨z, δ, hSqrtIdentity_2, hTrdegEqBy, ξ, lam, mu, m, hS, hG, hm, hlm⟩ := h2 F (appendInProof y q) K hK
  exact h5 F y q hy hq ht K hK z δ ξ lam mu m hSqrtIdentity_2 hTrdegEqBy hS hG hlm hm

end

end IsogenyEstimates.X
