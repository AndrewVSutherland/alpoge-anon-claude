module
public import P.EffectiveHeightBounds.WittMinpolySplitting.DepthSplitting

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

open MvPolynomial NumberField Height Module depthInProof

section Data

variable {𝒞 : Cone} {L L' : Type} [Field L] [NumberField L] [Field L'] [NumberField L']
  [Algebra L L']

def Cone.aevalIdentityLaurentPolynomial (𝒞 : Cone) (s : L) (t : 𝒞.θ → L) (y : 𝒞.η → L') : 𝒞.θ ⊕ 𝒞.η → L' :=
  Sum.elim (fun a => algebraMap L L' (s * t a)) fun j => algebraMap L L' s ^ 𝒞.wt j * y j

def PadicValNatCondition {K : Type} [Field K] {m : ℕ} (θ : K) (n : ℤ) (N : Fin m → ℤ) (α : K) : Prop :=
  α = ∑ k, ((N k : K) / n) * θ ^ (k : ℕ)

def polynomialInProof_10 (m : ℕ) (n : ℤ) (N : Fin m → ℤ) : Polynomial ℚ :=
  Polynomial.X ^ m + ∑ k : Fin m, Polynomial.C ((N k : ℚ) / n) * Polynomial.X ^ (k : ℕ)

variable (𝒞 L L') in
structure PadicValNatData where
  padicValNatInProof : L'
  polynomialMvPolynomial : L
  s : L
  G : L'
  A : 𝒞.Φ → L'

namespace PadicValNatData

variable (D : PadicValNatData 𝒞 L L')

def valuationIdentity_4 (t : 𝒞.θ → L) (y : 𝒞.η → L') : 𝒞.θ ⊕ 𝒞.η → L' := 𝒞.aevalIdentityLaurentPolynomial D.s t y

def omega (t : 𝒞.θ → L) (y : 𝒞.η → L') (f : 𝒞.Φ) : L' := aeval (D.valuationIdentity_4 t y) (𝒞.W f) / D.G

def IntermediateFieldAdjoinCondition_7 (g : ℕ) (t : 𝒞.θ → L) (y : 𝒞.η → L') : Prop :=
  IntermediateField.adjoin ℚ {D.padicValNatInProof} = ⊤ ∧ IntermediateField.adjoin ℚ {D.polynomialMvPolynomial} = ⊤ ∧ D.s ≠ 0 ∧
    D.G ≠ 0 ∧ ∑ f, D.A f * aeval (D.valuationIdentity_4 t y) (𝒞.W f) ^ g = D.G ^ g

def ExpValuationIdentityCondition (C : ℝ) (t : 𝒞.θ → L) (y : 𝒞.η → L') : Prop :=
  (∀ φ : L' →+* ℂ, ‖φ D.padicValNatInProof‖ ≤ Real.exp C) ∧
  (∀ φ ψ : L' →+* ℂ, φ ≠ ψ → Real.exp (-C) ≤ ‖φ D.padicValNatInProof - ψ D.padicValNatInProof‖) ∧
  (∀ φ : L →+* ℂ, ‖φ D.polynomialMvPolynomial‖ ≤ Real.exp C) ∧
  (∀ φ ψ : L →+* ℂ, φ ≠ ψ → Real.exp (-C) ≤ ‖φ D.polynomialMvPolynomial - ψ D.polynomialMvPolynomial‖) ∧
  (∀ φ : L' →+* ℂ, (∃ a, Real.exp (-C) ≤ ‖φ (D.valuationIdentity_4 t y (Sum.inl a))‖) ∧
    ∀ v, ‖φ (D.valuationIdentity_4 t y v)‖ ≤ Real.exp C) ∧
  (∀ φ : L' →+* ℂ, (∃ f, Real.exp (-C) ≤ ‖φ (D.omega t y f)‖) ∧
    ∀ f, ‖φ (D.omega t y f)‖ ≤ Real.exp C) ∧
  ∀ (φ : L' →+* ℂ) f, ‖φ (D.A f)‖ ≤ Real.exp C

def IsDedekindDomainHeightOneSpectrum_2 (q : ℕ) (α : L') : Prop :=
  ∀ w : IsDedekindDomain.HeightOneSpectrum (𝓞 L'), (q : 𝓞 L') ∈ w.asIdeal → w.valuation L' α ≤ 1

def IsDedekindDomainHeightOneSpectrum {ι : Type} (q : ℕ) (v : ι → L') : Prop :=
  ∀ w : IsDedekindDomain.HeightOneSpectrum (𝓞 L'), (q : 𝓞 L') ∈ w.asIdeal →
    (∀ i, w.valuation L' (v i) ≤ 1) ∧ ∃ i, w.valuation L' (v i) = 1

def PadicValNatAdjoinCondition (S : Finset ℕ) (c₀ : ℕ) (t : 𝒞.θ → L) (y : 𝒞.η → L') : Prop :=
  (∃ θ : 𝓞 L, D.polynomialMvPolynomial = θ ∧ ∀ q ∈ S, padicValNat q
    (Algebra.adjoin ℤ {θ}).toSubmodule.toAddSubgroup.index ≤ padicValNat q c₀) ∧
  (∃ θ : 𝓞 L', D.padicValNatInProof = θ ∧ ∀ q ∈ S, padicValNat q
    (Algebra.adjoin ℤ {θ}).toSubmodule.toAddSubgroup.index ≤ padicValNat q c₀) ∧
  ∀ q ∈ S, IsDedekindDomainHeightOneSpectrum q (fun a => D.valuationIdentity_4 t y (Sum.inl a)) ∧
    (∀ j, IsDedekindDomainHeightOneSpectrum_2 q (D.valuationIdentity_4 t y (Sum.inr j))) ∧ (∀ f, IsDedekindDomainHeightOneSpectrum_2 q (D.A f)) ∧
    IsDedekindDomainHeightOneSpectrum q (D.omega t y)

def PrimeIsDedekindDomainCondition (S : Finset ℕ) (n : ℤ) (t : 𝒞.θ → L) (y : 𝒞.η → L') : Prop :=
  (∀ q : ℕ, q.Prime → (q : ℤ) ∣ n → q ∈ S) ∧
  ∀ q : ℕ, q.Prime → q ∉ S →
    (∀ w : IsDedekindDomain.HeightOneSpectrum (𝓞 L'), (q : 𝓞 L') ∈ w.asIdeal →
      w.valuation L' (algebraMap L L' (Polynomial.aeval D.polynomialMvPolynomial (Polynomial.derivative (minpoly ℚ D.polynomialMvPolynomial)))) = 1 ∧
      w.valuation L' D.G = 1) ∧
    IsDedekindDomainHeightOneSpectrum q (fun a => D.valuationIdentity_4 t y (Sum.inl a)) ∧
    (∀ j, IsDedekindDomainHeightOneSpectrum_2 q (D.valuationIdentity_4 t y (Sum.inr j))) ∧
    IsDedekindDomainHeightOneSpectrum q (fun f => aeval (D.valuationIdentity_4 t y) (𝒞.W f))

variable (d₀ d' : ℕ)

def DenMinpolyCondition (c : Bool) (t : 𝒞.θ → L) (y : 𝒞.η → L') (ζ : depthInProof 𝒞 d₀ d' → ℤ) : Prop :=
  0 < ζ (den c) ∧
  minpoly ℚ D.padicValNatInProof = polynomialInProof_10 d' (ζ (den c)) (fun k => ζ (inlInr_22 c k)) ∧
  minpoly ℚ D.polynomialMvPolynomial = polynomialInProof_10 d₀ (ζ (den c)) (fun k => ζ (minpolyInl c k)) ∧
  PadicValNatCondition D.padicValNatInProof (ζ (den c)) (fun k => ζ (inlInr_36 c k)) (algebraMap L L' D.polynomialMvPolynomial) ∧
  (∀ a, PadicValNatCondition D.polynomialMvPolynomial (ζ (den c)) (fun k => ζ (inlInr_35 c a k)) (D.s * t a)) ∧
  (∀ j, PadicValNatCondition D.padicValNatInProof (ζ (den c)) (fun k => ζ (inlInr_29 c j k)) (D.valuationIdentity_4 t y (Sum.inr j))) ∧
  PadicValNatCondition D.padicValNatInProof (ζ (den c)) (fun k => ζ (inlInr_27 c k)) D.G ∧
  ∀ f, PadicValNatCondition D.padicValNatInProof (ζ (den c)) (fun k => ζ (inlInr_48 c f k)) (D.A f)

end PadicValNatData

variable (d₀ d' : ℕ)

def InrInlCondition_5 (D subringMvPowerSeries : PadicValNatData 𝒞 L L') (ζ : depthInProof 𝒞 d₀ d' → ℤ) : Prop :=
  0 < ζ inrInl_3 ∧ PadicValNatCondition D.padicValNatInProof (ζ inrInl_3) (fun k => ζ (inrInl_26 k)) subringMvPowerSeries.padicValNatInProof ∧
    PadicValNatCondition subringMvPowerSeries.padicValNatInProof (ζ inrInl_3) (fun k => ζ (inrInl_31 k)) D.padicValNatInProof ∧
    PadicValNatCondition D.polynomialMvPolynomial (ζ inrInl_3) (fun k => ζ (inrInl_32 k)) (subringMvPowerSeries.s / D.s)

def PadicValNatData.normAlgebraMap_2 (D : PadicValNatData 𝒞 L L') (g a : ℕ) : ℚ :=
  Algebra.norm ℚ (algebraMap L L' (Polynomial.aeval D.polynomialMvPolynomial (Polynomial.derivative (minpoly ℚ D.polynomialMvPolynomial))) * D.G) ^
    (g * a)

def normAlgebraMap (D subringMvPowerSeries : PadicValNatData 𝒞 L L') (n boxSubmoduleZMod : ℤ) (g e a a' : ℕ) : ℚ :=
  (n : ℚ) ^ a' * D.normAlgebraMap_2 g a *
      Algebra.norm ℚ (algebraMap L L' (subringMvPowerSeries.s / D.s)) ^ (-(depthInProof_4 (𝒞 := 𝒞) g e a)).toNat /
    ((boxSubmoduleZMod : ℚ) ^ a' * subringMvPowerSeries.normAlgebraMap_2 g a *
      Algebra.norm ℚ (algebraMap L L' (subringMvPowerSeries.s / D.s)) ^ (depthInProof_4 (𝒞 := 𝒞) g e a).toNat)

def padicValIntInProof (S : Finset ℕ) (A : ℤ) : ℕ := ∏ q ∈ S, q ^ padicValInt q A

def IsCoprimeCondition (X : ℚ) (S : Finset ℕ) (ζ : depthInProof 𝒞 d₀ d' → ℤ) : Prop :=
  0 < ζ (surjectiveIffValuation 1) ∧ IsCoprime (ζ (surjectiveIffValuation 0)) (ζ (surjectiveIffValuation 1)) ∧
    ((ζ (surjectiveIffValuation 0) : ℚ) / ζ (surjectiveIffValuation 1)) = X ∧ ζ (surjectiveIffValuation 2) = padicValIntInProof S (ζ (surjectiveIffValuation 0)) ∧
    ζ (surjectiveIffValuation 0) = ζ (surjectiveIffValuation 2) * ζ (surjectiveIffValuation 3) ∧
    ζ (surjectiveIffValuation 4) * ζ (surjectiveIffValuation 1) + ζ (surjectiveIffValuation 5) * ζ (surjectiveIffValuation 2) = 1 ∧
    0 ≤ ζ (surjectiveIffValuation 4) ∧ ζ (surjectiveIffValuation 4) < ζ (surjectiveIffValuation 2)

end Data

open PadicValNatData

def logHeightFinrank {L ι : Type} [Field L] [NumberField L] [Finite ι] (t : ι → L) : ℝ :=
  logHeight t / finrank ℚ L

def Cone.FinrankIntermediateFieldCondition (𝒞 : Cone) (d : ℕ) (K : ℝ) (a₀ : 𝒞.θ) (α : 𝒞.A) {L L' : Type} [Field L]
    [NumberField L] [Field L'] [NumberField L'] [Algebra L L'] (t : 𝒞.θ → L) (y : 𝒞.η → L') :
    Prop :=
  finrank ℚ L' ≤ d ∧ IntermediateField.adjoin L (Set.range y) = ⊤ ∧
    (∀ G ∈ 𝒞.I, aeval (𝒞.elimAlgebraMap t y) G = 0) ∧ aeval (𝒞.elimAlgebraMap t y) (𝒞.Δ α) ≠ 0 ∧
    t a₀ ≠ 0 ∧ (∃ f, aeval (𝒞.elimAlgebraMap t y) (𝒞.W f) ≠ 0) ∧
    Real.log |(discr L : ℝ)| / finrank ℚ L ≤ K * (logHeightFinrank t + 1)

def ConeNumberFieldCondition_25 : Prop :=
  ∀ (𝒞 : Cone) (g d : ℕ) (K : ℝ) (a₀ : 𝒞.θ) (α : 𝒞.A), ∃ C : ℝ,
    ∀ (L L' : Type) [Field L] [NumberField L] [Field L'] [NumberField L'] [Algebra L L']
      (t : 𝒞.θ → L) (y : 𝒞.η → L'), 𝒞.FinrankIntermediateFieldCondition d K a₀ α t y →
      ∃ D : PadicValNatData 𝒞 L L', D.IntermediateFieldAdjoinCondition_7 g t y ∧ D.ExpValuationIdentityCondition C t y ∧
        logHeight ![(1 : L'), D.padicValNatInProof] / finrank ℚ L' ≤ C * (logHeightFinrank t + 1) ∧
        logHeight ![(1 : L), D.polynomialMvPolynomial] / finrank ℚ L ≤ C * (logHeightFinrank t + 1) ∧
        (∀ v, logHeight ![(1 : L'), D.valuationIdentity_4 t y v] / finrank ℚ L' ≤ C * (logHeightFinrank t + 1)) ∧
        logHeight ![(1 : L'), D.G] / finrank ℚ L' ≤ C * (logHeightFinrank t + 1) ∧
        ∀ f, logHeight ![(1 : L'), D.A f] / finrank ℚ L' ≤ C * (logHeightFinrank t + 1)

def ConeNumberFieldCondition_26 : Prop :=
  ∀ (𝒞 : Cone) (g d : ℕ) (K C₀ : ℝ) (a₀ : 𝒞.θ) (α : 𝒞.A), ∃ C : ℝ,
    ∀ (L L' : Type) [Field L] [NumberField L] [Field L'] [NumberField L'] [Algebra L L']
      (t : 𝒞.θ → L) (y : 𝒞.η → L') (D : PadicValNatData 𝒞 L L'), 𝒞.FinrankIntermediateFieldCondition d K a₀ α t y →
      D.IntermediateFieldAdjoinCondition_7 g t y → D.ExpValuationIdentityCondition C₀ t y →
      logHeight ![(1 : L'), D.padicValNatInProof] / finrank ℚ L' ≤ C₀ * (logHeightFinrank t + 1) →
      logHeight ![(1 : L), D.polynomialMvPolynomial] / finrank ℚ L ≤ C₀ * (logHeightFinrank t + 1) →
      (∀ v, logHeight ![(1 : L'), D.valuationIdentity_4 t y v] / finrank ℚ L' ≤ C₀ * (logHeightFinrank t + 1)) →
      logHeight ![(1 : L'), D.G] / finrank ℚ L' ≤ C₀ * (logHeightFinrank t + 1) →
      (∀ f, logHeight ![(1 : L'), D.A f] / finrank ℚ L' ≤ C₀ * (logHeightFinrank t + 1)) →
      ∃ ζ : depthInProof 𝒞 (finrank ℚ L) (finrank ℚ L') → ℤ, D.DenMinpolyCondition _ _ true t y ζ ∧
        Real.log (ζ (den true)) ≤ C * (logHeightFinrank t + 1) ∧
        ∀ l, inlInProof_9 true l → |(ζ l : ℝ)| ≤ ζ (den true) * Real.exp C

def ConeNumberFieldCondition_22 : Prop :=
  ∀ (𝒞 : Cone) (g d : ℕ) (K C₀ : ℝ) (a₀ : 𝒞.θ) (α : 𝒞.A), ∃ C : ℝ,
    ∀ (L L' : Type) [Field L] [NumberField L] [Field L'] [NumberField L'] [Algebra L L']
      (t : 𝒞.θ → L) (y : 𝒞.η → L') (D : PadicValNatData 𝒞 L L') (n : ℤ), 𝒞.FinrankIntermediateFieldCondition d K a₀ α t y →
      D.IntermediateFieldAdjoinCondition_7 g t y → D.ExpValuationIdentityCondition C₀ t y →
      logHeight ![(1 : L'), D.padicValNatInProof] / finrank ℚ L' ≤ C₀ * (logHeightFinrank t + 1) →
      logHeight ![(1 : L), D.polynomialMvPolynomial] / finrank ℚ L ≤ C₀ * (logHeightFinrank t + 1) →
      (∀ v, logHeight ![(1 : L'), D.valuationIdentity_4 t y v] / finrank ℚ L' ≤ C₀ * (logHeightFinrank t + 1)) →
      logHeight ![(1 : L'), D.G] / finrank ℚ L' ≤ C₀ * (logHeightFinrank t + 1) →
      0 < n → Real.log n ≤ C₀ * (logHeightFinrank t + 1) →
      ∃ S : Finset ℕ, (∀ q ∈ S, q.Prime) ∧ D.PrimeIsDedekindDomainCondition S n t y ∧
        ∑ q ∈ S, Real.log q ≤ C * (logHeightFinrank t + 1)

def ConeNumberFieldCondition_24 : Prop :=
  ∀ (𝒞 : Cone) (g d : ℕ) (K C₀ : ℝ) (a₀ : 𝒞.θ) (α : 𝒞.A), ∃ (c₀ : ℕ) (C : ℝ), 0 < c₀ ∧
    ∀ (L L' : Type) [Field L] [NumberField L] [Field L'] [NumberField L'] [Algebra L L']
      (t : 𝒞.θ → L) (y : 𝒞.η → L') (D : PadicValNatData 𝒞 L L') (n : ℤ) (S : Finset ℕ),
      𝒞.FinrankIntermediateFieldCondition d K a₀ α t y → D.IntermediateFieldAdjoinCondition_7 g t y → D.ExpValuationIdentityCondition C₀ t y →
      (∀ v, logHeight ![(1 : L'), D.valuationIdentity_4 t y v] / finrank ℚ L' ≤ C₀ * (logHeightFinrank t + 1)) →
      (∀ q ∈ S, q.Prime) → D.PrimeIsDedekindDomainCondition S n t y → ∑ q ∈ S, Real.log q ≤ C₀ * (logHeightFinrank t + 1) →
      ∃ subringMvPowerSeries : PadicValNatData 𝒞 L L', subringMvPowerSeries.IntermediateFieldAdjoinCondition_7 g t y ∧ subringMvPowerSeries.PadicValNatAdjoinCondition S c₀ t y ∧
        logHeight ![(1 : L'), subringMvPowerSeries.padicValNatInProof] / finrank ℚ L' ≤ C * (logHeightFinrank t + 1) ∧
        logHeight ![(1 : L), subringMvPowerSeries.polynomialMvPolynomial] / finrank ℚ L ≤ C * (logHeightFinrank t + 1) ∧
        logHeight ![(1 : L), subringMvPowerSeries.s / D.s] / finrank ℚ L ≤ C * (logHeightFinrank t + 1) ∧
        (∀ v, logHeight ![(1 : L'), subringMvPowerSeries.valuationIdentity_4 t y v] / finrank ℚ L' ≤ C * (logHeightFinrank t + 1)) ∧
        logHeight ![(1 : L'), subringMvPowerSeries.G] / finrank ℚ L' ≤ C * (logHeightFinrank t + 1) ∧
        ∀ f, logHeight ![(1 : L'), subringMvPowerSeries.A f] / finrank ℚ L' ≤ C * (logHeightFinrank t + 1)

def ConeNumberFieldCondition_20 : Prop :=
  ∀ (𝒞 : Cone) (g d : ℕ) (K C₀ : ℝ) (c₀ : ℕ) (a₀ : 𝒞.θ) (α : 𝒞.A), ∃ C : ℝ,
    ∀ (L L' : Type) [Field L] [NumberField L] [Field L'] [NumberField L'] [Algebra L L']
      (t : 𝒞.θ → L) (y : 𝒞.η → L') (subringMvPowerSeries : PadicValNatData 𝒞 L L') (S : Finset ℕ),
      (∀ q ∈ S, q.Prime) →
      𝒞.FinrankIntermediateFieldCondition d K a₀ α t y → subringMvPowerSeries.IntermediateFieldAdjoinCondition_7 g t y → subringMvPowerSeries.PadicValNatAdjoinCondition S c₀ t y →
      logHeight ![(1 : L'), subringMvPowerSeries.padicValNatInProof] / finrank ℚ L' ≤ C₀ * (logHeightFinrank t + 1) →
      logHeight ![(1 : L), subringMvPowerSeries.polynomialMvPolynomial] / finrank ℚ L ≤ C₀ * (logHeightFinrank t + 1) →
      (∀ v, logHeight ![(1 : L'), subringMvPowerSeries.valuationIdentity_4 t y v] / finrank ℚ L' ≤ C₀ * (logHeightFinrank t + 1)) →
      logHeight ![(1 : L'), subringMvPowerSeries.G] / finrank ℚ L' ≤ C₀ * (logHeightFinrank t + 1) →
      (∀ f, logHeight ![(1 : L'), subringMvPowerSeries.A f] / finrank ℚ L' ≤ C₀ * (logHeightFinrank t + 1)) →
      ∃ ζ : depthInProof 𝒞 (finrank ℚ L) (finrank ℚ L') → ℤ, subringMvPowerSeries.DenMinpolyCondition _ _ false t y ζ ∧
        (∀ q ∈ S, padicValInt q (ζ (den false)) ≤ padicValNat q c₀) ∧
        Real.log (ζ (den false)) ≤ C * (logHeightFinrank t + 1) ∧
        ∀ l, inlInProof_9 false l → Arithmetic.intLogHeight (ζ l) ≤ C * (logHeightFinrank t + 1)

def ConeNumberFieldCondition_23 : Prop :=
  ∀ (𝒞 : Cone) (g d : ℕ) (K C₀ : ℝ) (a₀ : 𝒞.θ) (α : 𝒞.A), ∃ C : ℝ,
    ∀ (L L' : Type) [Field L] [NumberField L] [Field L'] [NumberField L'] [Algebra L L']
      (t : 𝒞.θ → L) (y : 𝒞.η → L') (D subringMvPowerSeries : PadicValNatData 𝒞 L L'), 𝒞.FinrankIntermediateFieldCondition d K a₀ α t y →
      D.IntermediateFieldAdjoinCondition_7 g t y → subringMvPowerSeries.IntermediateFieldAdjoinCondition_7 g t y →
      logHeight ![(1 : L'), D.padicValNatInProof] / finrank ℚ L' ≤ C₀ * (logHeightFinrank t + 1) →
      logHeight ![(1 : L'), subringMvPowerSeries.padicValNatInProof] / finrank ℚ L' ≤ C₀ * (logHeightFinrank t + 1) →
      logHeight ![(1 : L), D.polynomialMvPolynomial] / finrank ℚ L ≤ C₀ * (logHeightFinrank t + 1) →
      logHeight ![(1 : L), subringMvPowerSeries.s / D.s] / finrank ℚ L ≤ C₀ * (logHeightFinrank t + 1) →
      ∃ ζ : depthInProof 𝒞 (finrank ℚ L) (finrank ℚ L') → ℤ, InrInlCondition_5 _ _ D subringMvPowerSeries ζ ∧
        ∀ l : depthInProof_14 (finrank ℚ L) (finrank ℚ L'), Arithmetic.intLogHeight (ζ (Sum.inr (Sum.inl l))) ≤
          C * (logHeightFinrank t + 1)

def ConePrimeCondition_6 : Prop :=
  ∀ (𝒞 : Cone) (d₀ d' : ℕ) (X : ℚ) (S : Finset ℕ), X ≠ 0 → (∀ q ∈ S, q.Prime) →
    ∃ ζ : Fin 6 → ℤ, ∀ ζ' : depthInProof 𝒞 d₀ d' → ℤ, (∀ i, ζ' (surjectiveIffValuation i) = ζ i) →
      IsCoprimeCondition _ _ X S ζ' ∧ ∀ i, Arithmetic.intLogHeight (ζ i) ≤ 2 * logHeight₁ X + 1

def ConeNumberFieldCondition_16 : Prop :=
  ∀ (𝒞 : Cone) (g e d : ℕ) (K C₀ : ℝ) (c₀ : ℕ) (a₀ : 𝒞.θ) (α : 𝒞.A), ∃ C : ℝ, ∀ a a' : ℕ,
    0 < a →
    ∀ (L L' : Type) [Field L] [NumberField L] [Field L'] [NumberField L'] [Algebra L L']
      (t : 𝒞.θ → L) (y : 𝒞.η → L') (D subringMvPowerSeries : PadicValNatData 𝒞 L L') (n boxSubmoduleZMod : ℤ) (S : Finset ℕ),
      𝒞.FinrankIntermediateFieldCondition d K a₀ α t y → D.IntermediateFieldAdjoinCondition_7 g t y → D.ExpValuationIdentityCondition C₀ t y →
      (∀ q ∈ S, q.Prime) → D.PrimeIsDedekindDomainCondition S n t y → 0 < n →
      subringMvPowerSeries.IntermediateFieldAdjoinCondition_7 g t y → subringMvPowerSeries.PadicValNatAdjoinCondition S c₀ t y → 0 < boxSubmoduleZMod →
      (∀ q ∈ S, padicValInt q boxSubmoduleZMod ≤ padicValNat q c₀) →
      (a' : ℝ) * Real.log n + a * finrank ℚ L' * (g * (logHeight
          (fun f => aeval (𝒞.elimAlgebraMap t y) (𝒞.W f)) / finrank ℚ L') - e * logHeightFinrank t -
          g * (Real.log |(discr L : ℝ)| / finrank ℚ L)) - finrank ℚ L' * logHeightFinrank t -
          C * (a + a' + 1) ≤
        Real.log (padicValIntInProof S (normAlgebraMap D subringMvPowerSeries n boxSubmoduleZMod g e a a').num)

def ConeNumberFieldCondition_7 : Prop :=
  ∀ (𝒞 : Cone) (g e d a a' : ℕ) (K : ℝ) (a₀ : 𝒞.θ) (α : 𝒞.A) (L L' : Type) [Field L]
    [NumberField L] [Field L'] [NumberField L'] [Algebra L L'] (t : 𝒞.θ → L) (y : 𝒞.η → L')
    (D subringMvPowerSeries : PadicValNatData 𝒞 L L') (S : Finset ℕ) (ζ : depthInProof 𝒞 (finrank ℚ L) (finrank ℚ L') → ℤ),
    𝒞.FinrankIntermediateFieldCondition d K a₀ α t y → D.IntermediateFieldAdjoinCondition_7 g t y → subringMvPowerSeries.IntermediateFieldAdjoinCondition_7 g t y →
    D.DenMinpolyCondition _ _ true t y ζ → subringMvPowerSeries.DenMinpolyCondition _ _ false t y ζ → InrInlCondition_5 _ _ D subringMvPowerSeries ζ →
    IsCoprimeCondition _ _ (normAlgebraMap D subringMvPowerSeries (ζ (den true)) (ζ (den false)) g e a a') S ζ →
    (∀ i, eval ζ (mvPolynomialInProof_146 (𝒞 := 𝒞) (d₀ := finrank ℚ L) (d' := finrank ℚ L') g e a a' i) = 0) ∧
      eval ζ (mvPolynomialInProof_94 (𝒞 := 𝒞) (d₀ := finrank ℚ L) (d' := finrank ℚ L') a₀ α) ≠ 0

def ConeNumberFieldCondition_21 : Prop :=
  ∀ (𝒞 : Cone) (g e d : ℕ) (K C₀ : ℝ) (a₀ : 𝒞.θ) (α : 𝒞.A), ∃ C : ℝ, ∀ a a' : ℕ,
    ∀ (L L' : Type) [Field L] [NumberField L] [Field L'] [NumberField L'] [Algebra L L']
      (t : 𝒞.θ → L) (y : 𝒞.η → L') (D subringMvPowerSeries : PadicValNatData 𝒞 L L') (n boxSubmoduleZMod : ℤ),
      𝒞.FinrankIntermediateFieldCondition d K a₀ α t y → D.IntermediateFieldAdjoinCondition_7 g t y → subringMvPowerSeries.IntermediateFieldAdjoinCondition_7 g t y →
      logHeight ![(1 : L), D.polynomialMvPolynomial] / finrank ℚ L ≤ C₀ * (logHeightFinrank t + 1) →
      logHeight ![(1 : L), subringMvPowerSeries.polynomialMvPolynomial] / finrank ℚ L ≤ C₀ * (logHeightFinrank t + 1) →
      logHeight ![(1 : L'), D.G] / finrank ℚ L' ≤ C₀ * (logHeightFinrank t + 1) →
      logHeight ![(1 : L'), subringMvPowerSeries.G] / finrank ℚ L' ≤ C₀ * (logHeightFinrank t + 1) →
      logHeight ![(1 : L), subringMvPowerSeries.s / D.s] / finrank ℚ L ≤ C₀ * (logHeightFinrank t + 1) →
      0 < n → 0 < boxSubmoduleZMod → Real.log n ≤ C₀ * (logHeightFinrank t + 1) →
      Real.log boxSubmoduleZMod ≤ C₀ * (logHeightFinrank t + 1) →
      normAlgebraMap D subringMvPowerSeries n boxSubmoduleZMod g e a a' ≠ 0 ∧
        logHeight₁ (normAlgebraMap D subringMvPowerSeries n boxSubmoduleZMod g e a a') ≤ C * (a + a' + 1) * (logHeightFinrank t + 1)

def PadicValNatCondition_5 : Prop :=
  ConeNumberFieldCondition_6 → ConeNumberFieldCondition_25 → ConeNumberFieldCondition_26 → ConeNumberFieldCondition_22 →
    ConeNumberFieldCondition_24 → ConeNumberFieldCondition_20 → ConeNumberFieldCondition_23 → ConePrimeCondition_6 → ConeNumberFieldCondition_21 → ConeNumberFieldCondition_16 →
    ConeNumberFieldCondition_7 → ConeNumberFieldCondition_8

def PadicValNatCondition_3 : Prop :=
  NumberFieldFinrankCondition_178 → NumberFieldFinrankCondition_175 → NumberFieldFinrankCondition_198 → ConeNumberFieldCondition_9 →
    ConeNumberFieldCondition_11 → ConeNumberFieldCondition_25

def PadicValNatCondition_8 : Prop := NumberFieldFinrankCondition_192 → NumberFieldLogHeightCondition_5 → ConeNumberFieldCondition_26

def PadicValNatCondition_9 : Prop :=
  NumberFieldFinrankCondition_203 → NumberFieldFinrankCondition_204 → NumberFieldFinrankCondition_206 → ConeNumberFieldCondition_9 →
    ConeNumberFieldCondition_11 → ConeNumberFieldCondition_24

def PadicValNatCondition_6 : Prop := NumberFieldFinrankCondition_192 → NumberFieldLogHeightCondition_5 → ConeNumberFieldCondition_20

def PadicValNatCondition_7 : Prop := NumberFieldLogHeightCondition_5 → ConeNumberFieldCondition_23


def PadicValNatCondition_4 : Prop := NumberFieldLogHeightCondition_5 → ConeNumberFieldCondition_22

def PadicValNatCondition_11 : Prop := NumberFieldLogHeightCondition_5 → ConeNumberFieldCondition_21

end Arithmetic.AbelianHeights
