module
public import P.EffectiveHeightBounds.PrimrecPolynomials.OthersZip
public import P.EffectiveHeightBounds.WittVectorHeights.ComputableCondition2
public import P.EffectiveHeightBounds.WittVectorHeights.Omega

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial NumberField Height Module depthInProof

section logHeightInProof_34

variable {𝒞 : Cone} {d₀ d' : ℕ}

variable (𝒞 d') in
abbrev arithmeticAbelianHeights_156 (rangeEqTop : Finset (MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ)) :=
  Fin d' ⊕ ({G // G ∈ rangeEqTop} × Fin d') ⊕ Fin d'

variable (𝒞 d') in
abbrev arithmeticAbelianHeights_97 (rangeEqTop : Finset (MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ)) :=
  (Bool × arithmeticAbelianHeights_156 𝒞 d' rangeEqTop) ⊕ depthInProof_11 𝒞 d' ⊕ Fin 3

def inlInr_72 (rangeEqTop : Finset (MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ)) (g : ℕ) (c : Bool) :
    arithmeticAbelianHeights_156 𝒞 d' rangeEqTop → mvPolynomialInProof_47 𝒞 d₀ d'
  | Sum.inl k => mvPolynomialInProof_132 c ((polynomialMvPolynomial_18 c).comp (polynomialMvPolynomial_15 c)) k
  | Sum.inr (Sum.inl (G, k)) => mvPolynomialInProof_132 c (aeval (frameInProof_15 c) G.1) k
  | Sum.inr (Sum.inr k) => mvPolynomialInProof_132 c
      (∑ f, polynomialMvPolynomial_20 c f * aeval (frameInProof_15 c) (𝒞.W f) ^ g - polynomialMvPolynomial_27 c ^ g) k

def inlInlInr (rangeEqTop : Finset (MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ)) (g e a a' : ℕ) :
    arithmeticAbelianHeights_97 𝒞 d' rangeEqTop → mvPolynomialInProof_47 𝒞 d₀ d'
  | Sum.inl (c, i) => mvPolynomialInProof_59 (inlInr_72 rangeEqTop g c i)
  | Sum.inr (Sum.inl i) => mvPolynomialInProof_59 (mvPolynomialInProof_236 i)
  | Sum.inr (Sum.inr i) => mvPolynomialInProof_149 g e a a' i

end logHeightInProof_34

def ConeMvPolynomialCondition_3 : Prop :=
  ∀ (𝒞 : Cone) (d₀ d' g e a a' : ℕ) (a₀ : 𝒞.θ) (α : 𝒞.A)
    (rangeEqTop : Finset (MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ)),
    Ideal.span (rangeEqTop : Set (MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ)) = 𝒞.I →
    (∀ ζ : depthInProof 𝒞 d₀ d' → ℤ, ζ (den true) ≠ 0 → ζ (den false) ≠ 0 → ζ inrInl_3 ≠ 0 →
      ((∀ i, eval ζ (mvPolynomialInProof_146 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') g e a a' i) = 0) ↔
        ∀ i, eval ζ (inlInlInr (d₀ := d₀) (d' := d') rangeEqTop g e a a' i) = 0)) ∧
    ∀ (p : ℕ) [Fact p.Prime] (S : Type) [Field S] [Algebra (ResidueGeometry.PrimeFieldClosure p) S]
      (x : Pt p (depthInProof 𝒞 d₀ d') S),
      IsUnit ((aeval x (mvPolynomialInProof_94 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') a₀ α)).coeff 0) →
      ((∀ i, aeval x (mvPolynomialInProof_146 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') g e a a' i) = 0) ↔
        ∀ i, aeval x (inlInlInr (d₀ := d₀) (d' := d') rangeEqTop g e a a' i) = 0)

def ConeMvPolynomialCondition_2 (F : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (𝒞 : Cone) (N d₀ d' g e a a' : ℕ) (a₀ : 𝒞.θ) (α : 𝒞.A)
    (rangeEqTop : Finset (MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ)),
    rangeEqTop.card ≤ N → (∀ G ∈ rangeEqTop, G.totalDegree ≤ N ∧ ∀ m, |G.coeff m| ≤ N) →
    Fintype.card 𝒞.θ ≤ N → Fintype.card 𝒞.η ≤ N → Fintype.card 𝒞.Φ ≤ N → 𝒞.k₁ ≤ N →
    (∀ y, 𝒞.wt y ≤ N) → (∀ f, (𝒞.W f).totalDegree ≤ N ∧ ∀ m, |(𝒞.W f).coeff m| ≤ N) →
    (𝒞.Δ α).totalDegree ≤ N → (∀ m, |(𝒞.Δ α).coeff m| ≤ N) →
    d₀ ≤ N → d' ≤ N → g ≤ N → e ≤ N →
    CardTotalDegreeCondition (inlInlInr (d₀ := d₀) (d' := d') rangeEqTop g e a a') (F N a a') ∧
      (mvPolynomialInProof_94 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') a₀ α).totalDegree ≤ F N a a' ∧
      ∀ m, |(mvPolynomialInProof_94 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') a₀ α).coeff m| ≤ F N a a'

def ComputableCondition_92 : Prop :=
  ∃ F : ℕ → ℕ → ℕ → ℕ, Computable (fun x : ℕ × ℕ × ℕ => F x.1 x.2.1 x.2.2) ∧
    ConeMvPolynomialCondition_2 F

def ConePrimeCondition_4 (a' p₀ : ℕ → ℕ → ℕ) : Prop :=
  ∀ (𝒞 : Cone) (N d₀ d' g e b a : ℕ) (a₀ : 𝒞.θ), d₀ ≤ N → d' ≤ N → g ≤ N → e ≤ N → b ≤ N →
    ∀ (p : ℕ) [Fact p.Prime], p₀ N a < p → a * b ≤ p →
    ∀ P : 𝒞.Φ → idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) 𝒞.depth, 𝒞.IsWeightedHomogeneousExpBound p g e b P →
      ∀ c : Bool, ∃ R, SubmoduleDepVarsCondition (d₀ := d₀) (d' := d') p g a b (a' N a) a₀ c P R

def ComputableCondition_115 : Prop :=
  ∃ a' p₀ : ℕ → ℕ → ℕ, Computable₂ a' ∧ Computable₂ p₀ ∧ ConePrimeCondition_4 a' p₀

def ConePrimeCondition_5 : Prop :=
  ∀ (𝒞 : Cone) (d₀ d' g e b a a' : ℕ) (a₀ : 𝒞.θ) (α : 𝒞.A) (p : ℕ) [Fact p.Prime], a * b ≤ p →
    ∀ (P : 𝒞.Φ → idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) 𝒞.depth), 𝒞.IsWeightedHomogeneousExpBound p g e b P →
    ∀ R R' : idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) (depthInProof_3 𝒞 d₀ d'),
      SubmoduleDepVarsCondition p g a b a' a₀ true P R → SubmoduleDepVarsCondition p g a b a' a₀ false P R' →
      ∀ (S : Type) [Field S] [Algebra (ResidueGeometry.PrimeFieldClosure p) S] (x : Pt p (depthInProof 𝒞 d₀ d') S),
        (∀ i, aeval x (mvPolynomialInProof_146 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') g e a a' i) = 0) →
        IsUnit ((aeval x (mvPolynomialInProof_94 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') a₀ α)).coeff 0) →
        ev (ResidueGeometry.PrimeFieldClosure p) _ x (grpOver p _ _ (X (surjectiveIffValuation 1)) * R) =
          ev (ResidueGeometry.PrimeFieldClosure p) _ x (grpOver p _ _ (X (surjectiveIffValuation 0)) * R')

def ConePrimeCondition_3 : Prop :=
  ∀ (𝒞 : Cone) (d₀ d' g e b a a' : ℕ) (a₀ : 𝒞.θ) (α : 𝒞.A) (p : ℕ) [Fact p.Prime], a * b ≤ p →
    ∀ (P : 𝒞.Φ → idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) 𝒞.depth), 𝒞.IsWeightedHomogeneousExpBound p g e b P →
    ∀ R : idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) (depthInProof_3 𝒞 d₀ d'), SubmoduleDepVarsCondition p g a b a' a₀ true P R →
    ∀ (x : Pt p (depthInProof 𝒞 d₀ d') (ResidueGeometry.PrimeFieldClosure p)) (ρ : Fin d' → WittVector p (ResidueGeometry.PrimeFieldClosure p)),
      (∀ i, aeval x (mvPolynomialInProof_146 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') g e a a' i) = 0) →
      IsUnit ((aeval x (mvPolynomialInProof_94 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') a₀ α)).coeff 0) →
      (polynomialMvPolynomial_9 true).map (mvPolynomialWittVector_5 x) = ∏ σ, (Polynomial.X - Polynomial.C (ρ σ)) →
      (∀ σ, ∃ f, ev (ResidueGeometry.PrimeFieldClosure p) _ (frameEval true x (ρ σ)) (P f) ≠ 0) →
      ev (ResidueGeometry.PrimeFieldClosure p) _ x R ≠ 0

def ConeNumberFieldCondition_4 (a₁ : ℕ → ℕ) (C : ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (𝒞 : Cone) (N g e d n : ℕ), 𝒞.CardEqnCondition N → 0 < g → g ≤ N → e ≤ N → d ≤ N →
    ∀ a : ℕ, a₁ n ≤ a → ∀ (d₀ d' a' : ℕ) (a₀ : 𝒞.θ) (α : 𝒞.A),
    ∀ (L L' : Type) [Field L] [NumberField L] [Field L'] [NumberField L'] [Algebra L L'],
      finrank ℚ L = d₀ → finrank ℚ L' = d' → d' ≤ d →
      ∀ (t : 𝒞.θ → L) (y : 𝒞.η → L'), IntermediateField.adjoin L (Set.range y) = ⊤ →
      (∀ G ∈ 𝒞.I, aeval (𝒞.elimAlgebraMap t y) G = 0) → aeval (𝒞.elimAlgebraMap t y) (𝒞.Δ α) ≠ 0 →
      t a₀ ≠ 0 →
      (e + 1 / (n + 1 : ℝ)) * (logHeight t / d₀) + g * (Real.log |(discr L : ℝ)| / d₀) +
          C N n a a' < g * (logHeight (fun f => aeval (𝒞.elimAlgebraMap t y) (𝒞.W f)) / d') →
      ∃ ζ : depthInProof 𝒞 d₀ d' → ℤ,
        (∀ i, eval ζ (mvPolynomialInProof_146 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') g e a a' i) = 0) ∧
        eval ζ (mvPolynomialInProof_94 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') a₀ α) ≠ 0 ∧ 0 < ζ (surjectiveIffValuation 2) ∧
        (∀ l, Arithmetic.intLogHeight (ζ l) ≤ C N n a a' * (logHeight t / d₀ + 1)) ∧
        (∀ l, inlInProof_9 true l → Arithmetic.intLogHeight (ζ l) ≤ Arithmetic.intLogHeight (ζ (den true)) + C N n a a') ∧
        a' * Arithmetic.intLogHeight (ζ (den true)) + a * (logHeight t / d₀) / (2 * (n + 1)) ≤
          Real.log ((ζ (surjectiveIffValuation 2) : ℤ) : ℝ)

def ComputableCondition_100 : Prop :=
  ∃ (a₁ : ℕ → ℕ) (C : ℕ → ℕ → ℕ → ℕ → ℕ), Computable a₁ ∧
    Computable (fun x : ℕ × ℕ × ℕ × ℕ => C x.1 x.2.1 x.2.2.1 x.2.2.2) ∧ ConeNumberFieldCondition_4 a₁ C

section TowerFactorialCondition

open PadicValNatData

def ConeNumberFieldCondition_17 (F : ℕ → ℕ) : Prop :=
  ∀ (𝒞 : Cone) (N g d K : ℕ) (a₀ : 𝒞.θ) (α : 𝒞.A), 𝒞.CardEqnCondition N → g ≤ N → d ≤ N → K ≤ N →
    ∀ (L L' : Type) [Field L] [NumberField L] [Field L'] [NumberField L'] [Algebra L L']
      (t : 𝒞.θ → L) (y : 𝒞.η → L'), 𝒞.FinrankIntermediateFieldCondition d K a₀ α t y →
      ∃ D : PadicValNatData 𝒞 L L', D.IntermediateFieldAdjoinCondition_7 g t y ∧ D.ExpValuationIdentityCondition (F N) t y ∧
        logHeight ![(1 : L'), D.padicValNatInProof] / finrank ℚ L' ≤ F N * (logHeightFinrank t + 1) ∧
        logHeight ![(1 : L), D.polynomialMvPolynomial] / finrank ℚ L ≤ F N * (logHeightFinrank t + 1) ∧
        (∀ v, logHeight ![(1 : L'), D.valuationIdentity_4 t y v] / finrank ℚ L' ≤ F N * (logHeightFinrank t + 1)) ∧
        logHeight ![(1 : L'), D.G] / finrank ℚ L' ≤ F N * (logHeightFinrank t + 1) ∧
        ∀ f, logHeight ![(1 : L'), D.A f] / finrank ℚ L' ≤ F N * (logHeightFinrank t + 1)

def ConeNumberFieldCondition_12 (F : ℕ → ℕ) : Prop :=
  ∀ (𝒞 : Cone) (N g d K C₀ : ℕ) (a₀ : 𝒞.θ) (α : 𝒞.A), 𝒞.CardEqnCondition N → g ≤ N → d ≤ N → K ≤ N →
    C₀ ≤ N →
    ∀ (L L' : Type) [Field L] [NumberField L] [Field L'] [NumberField L'] [Algebra L L']
      (t : 𝒞.θ → L) (y : 𝒞.η → L') (D : PadicValNatData 𝒞 L L'), 𝒞.FinrankIntermediateFieldCondition d K a₀ α t y →
      D.IntermediateFieldAdjoinCondition_7 g t y → D.ExpValuationIdentityCondition C₀ t y →
      logHeight ![(1 : L'), D.padicValNatInProof] / finrank ℚ L' ≤ C₀ * (logHeightFinrank t + 1) →
      logHeight ![(1 : L), D.polynomialMvPolynomial] / finrank ℚ L ≤ C₀ * (logHeightFinrank t + 1) →
      (∀ v, logHeight ![(1 : L'), D.valuationIdentity_4 t y v] / finrank ℚ L' ≤ C₀ * (logHeightFinrank t + 1)) →
      logHeight ![(1 : L'), D.G] / finrank ℚ L' ≤ C₀ * (logHeightFinrank t + 1) →
      (∀ f, logHeight ![(1 : L'), D.A f] / finrank ℚ L' ≤ C₀ * (logHeightFinrank t + 1)) →
      ∃ ζ : depthInProof 𝒞 (finrank ℚ L) (finrank ℚ L') → ℤ, D.DenMinpolyCondition _ _ true t y ζ ∧
        Real.log (ζ (den true)) ≤ F N * (logHeightFinrank t + 1) ∧
        ∀ l, inlInProof_9 true l → |(ζ l : ℝ)| ≤ ζ (den true) * Real.exp (F N)

def ConeNumberFieldCondition_19 (F : ℕ → ℕ) : Prop :=
  ∀ (𝒞 : Cone) (N g d K C₀ : ℕ) (a₀ : 𝒞.θ) (α : 𝒞.A), 𝒞.CardEqnCondition N → g ≤ N → d ≤ N → K ≤ N →
    C₀ ≤ N →
    ∀ (L L' : Type) [Field L] [NumberField L] [Field L'] [NumberField L'] [Algebra L L']
      (t : 𝒞.θ → L) (y : 𝒞.η → L') (D : PadicValNatData 𝒞 L L') (n : ℤ), 𝒞.FinrankIntermediateFieldCondition d K a₀ α t y →
      D.IntermediateFieldAdjoinCondition_7 g t y → D.ExpValuationIdentityCondition C₀ t y →
      logHeight ![(1 : L'), D.padicValNatInProof] / finrank ℚ L' ≤ C₀ * (logHeightFinrank t + 1) →
      logHeight ![(1 : L), D.polynomialMvPolynomial] / finrank ℚ L ≤ C₀ * (logHeightFinrank t + 1) →
      (∀ v, logHeight ![(1 : L'), D.valuationIdentity_4 t y v] / finrank ℚ L' ≤ C₀ * (logHeightFinrank t + 1)) →
      logHeight ![(1 : L'), D.G] / finrank ℚ L' ≤ C₀ * (logHeightFinrank t + 1) →
      0 < n → Real.log n ≤ C₀ * (logHeightFinrank t + 1) →
      ∃ S : Finset ℕ, (∀ q ∈ S, q.Prime) ∧ D.PrimeIsDedekindDomainCondition S n t y ∧
        ∑ q ∈ S, Real.log q ≤ F N * (logHeightFinrank t + 1)

def ConeNumberFieldCondition_13 (c₀ F : ℕ → ℕ) : Prop :=
  ∀ (𝒞 : Cone) (N g d K C₀ : ℕ) (a₀ : 𝒞.θ) (α : 𝒞.A), 𝒞.CardEqnCondition N → g ≤ N → d ≤ N → K ≤ N →
    C₀ ≤ N → 0 < c₀ N ∧
    ∀ (L L' : Type) [Field L] [NumberField L] [Field L'] [NumberField L'] [Algebra L L']
      (t : 𝒞.θ → L) (y : 𝒞.η → L') (D : PadicValNatData 𝒞 L L') (n : ℤ) (S : Finset ℕ),
      𝒞.FinrankIntermediateFieldCondition d K a₀ α t y → D.IntermediateFieldAdjoinCondition_7 g t y → D.ExpValuationIdentityCondition C₀ t y →
      (∀ v, logHeight ![(1 : L'), D.valuationIdentity_4 t y v] / finrank ℚ L' ≤ C₀ * (logHeightFinrank t + 1)) →
      (∀ q ∈ S, q.Prime) → D.PrimeIsDedekindDomainCondition S n t y → ∑ q ∈ S, Real.log q ≤ C₀ * (logHeightFinrank t + 1) →
      ∃ subringMvPowerSeries : PadicValNatData 𝒞 L L', subringMvPowerSeries.IntermediateFieldAdjoinCondition_7 g t y ∧ subringMvPowerSeries.PadicValNatAdjoinCondition S (c₀ N) t y ∧
        logHeight ![(1 : L'), subringMvPowerSeries.padicValNatInProof] / finrank ℚ L' ≤ F N * (logHeightFinrank t + 1) ∧
        logHeight ![(1 : L), subringMvPowerSeries.polynomialMvPolynomial] / finrank ℚ L ≤ F N * (logHeightFinrank t + 1) ∧
        logHeight ![(1 : L), subringMvPowerSeries.s / D.s] / finrank ℚ L ≤ F N * (logHeightFinrank t + 1) ∧
        (∀ v, logHeight ![(1 : L'), subringMvPowerSeries.valuationIdentity_4 t y v] / finrank ℚ L' ≤ F N * (logHeightFinrank t + 1)) ∧
        logHeight ![(1 : L'), subringMvPowerSeries.G] / finrank ℚ L' ≤ F N * (logHeightFinrank t + 1) ∧
        ∀ f, logHeight ![(1 : L'), subringMvPowerSeries.A f] / finrank ℚ L' ≤ F N * (logHeightFinrank t + 1)

def ConeNumberFieldCondition_10 (F : ℕ → ℕ → ℕ) : Prop :=
  ∀ (𝒞 : Cone) (N g d K C₀ c₀ : ℕ) (a₀ : 𝒞.θ) (α : 𝒞.A), 𝒞.CardEqnCondition N → g ≤ N → d ≤ N →
    K ≤ N → C₀ ≤ N →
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
        Real.log (ζ (den false)) ≤ F N c₀ * (logHeightFinrank t + 1) ∧
        ∀ l, inlInProof_9 false l → Arithmetic.intLogHeight (ζ l) ≤ F N c₀ * (logHeightFinrank t + 1)

def ConeNumberFieldCondition_18 (F : ℕ → ℕ) : Prop :=
  ∀ (𝒞 : Cone) (N g d K C₀ : ℕ) (a₀ : 𝒞.θ) (α : 𝒞.A), 𝒞.CardEqnCondition N → g ≤ N → d ≤ N → K ≤ N →
    C₀ ≤ N →
    ∀ (L L' : Type) [Field L] [NumberField L] [Field L'] [NumberField L'] [Algebra L L']
      (t : 𝒞.θ → L) (y : 𝒞.η → L') (D subringMvPowerSeries : PadicValNatData 𝒞 L L'), 𝒞.FinrankIntermediateFieldCondition d K a₀ α t y →
      D.IntermediateFieldAdjoinCondition_7 g t y → subringMvPowerSeries.IntermediateFieldAdjoinCondition_7 g t y →
      logHeight ![(1 : L'), D.padicValNatInProof] / finrank ℚ L' ≤ C₀ * (logHeightFinrank t + 1) →
      logHeight ![(1 : L'), subringMvPowerSeries.padicValNatInProof] / finrank ℚ L' ≤ C₀ * (logHeightFinrank t + 1) →
      logHeight ![(1 : L), D.polynomialMvPolynomial] / finrank ℚ L ≤ C₀ * (logHeightFinrank t + 1) →
      logHeight ![(1 : L), subringMvPowerSeries.s / D.s] / finrank ℚ L ≤ C₀ * (logHeightFinrank t + 1) →
      ∃ ζ : depthInProof 𝒞 (finrank ℚ L) (finrank ℚ L') → ℤ, InrInlCondition_5 _ _ D subringMvPowerSeries ζ ∧
        ∀ l : depthInProof_14 (finrank ℚ L) (finrank ℚ L'), Arithmetic.intLogHeight (ζ (Sum.inr (Sum.inl l))) ≤
          F N * (logHeightFinrank t + 1)

def ConeNumberFieldCondition_14 (F : ℕ → ℕ) : Prop :=
  ∀ (𝒞 : Cone) (N g e d K C₀ : ℕ) (a₀ : 𝒞.θ) (α : 𝒞.A), 𝒞.CardEqnCondition N → g ≤ N → e ≤ N →
    d ≤ N → K ≤ N → C₀ ≤ N → ∀ a a' : ℕ,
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
        logHeight₁ (normAlgebraMap D subringMvPowerSeries n boxSubmoduleZMod g e a a') ≤ F N * (a + a' + 1) * (logHeightFinrank t + 1)

def ConeNumberFieldCondition_15 (F : ℕ → ℕ → ℕ) : Prop :=
  ∀ (𝒞 : Cone) (N g e d K C₀ c₀ : ℕ) (a₀ : 𝒞.θ) (α : 𝒞.A), 𝒞.CardEqnCondition N → g ≤ N → e ≤ N →
    d ≤ N → K ≤ N → C₀ ≤ N → ∀ a a' : ℕ, 0 < a →
    ∀ (L L' : Type) [Field L] [NumberField L] [Field L'] [NumberField L'] [Algebra L L']
      (t : 𝒞.θ → L) (y : 𝒞.η → L') (D subringMvPowerSeries : PadicValNatData 𝒞 L L') (n boxSubmoduleZMod : ℤ) (S : Finset ℕ),
      𝒞.FinrankIntermediateFieldCondition d K a₀ α t y → D.IntermediateFieldAdjoinCondition_7 g t y → D.ExpValuationIdentityCondition C₀ t y →
      (∀ q ∈ S, q.Prime) → D.PrimeIsDedekindDomainCondition S n t y → 0 < n →
      subringMvPowerSeries.IntermediateFieldAdjoinCondition_7 g t y → subringMvPowerSeries.PadicValNatAdjoinCondition S c₀ t y → 0 < boxSubmoduleZMod →
      (∀ q ∈ S, padicValInt q boxSubmoduleZMod ≤ padicValNat q c₀) →
      (a' : ℝ) * Real.log n + a * finrank ℚ L' * (g * (logHeight
          (fun f => aeval (𝒞.elimAlgebraMap t y) (𝒞.W f)) / finrank ℚ L') - e * logHeightFinrank t -
          g * (Real.log |(discr L : ℝ)| / finrank ℚ L)) - finrank ℚ L' * logHeightFinrank t -
          F N c₀ * (a + a' + 1) ≤
        Real.log (padicValIntInProof S (normAlgebraMap D subringMvPowerSeries n boxSubmoduleZMod g e a a').num)

def ComputableCondition_145 : Prop := ∃ F : ℕ → ℕ, Computable F ∧ ConeNumberFieldCondition_17 F

def ComputableCondition_133 : Prop := ∃ F : ℕ → ℕ, Computable F ∧ ConeNumberFieldCondition_12 F

def ComputableCondition_134 : Prop := ∃ F : ℕ → ℕ, Computable F ∧ ConeNumberFieldCondition_19 F

def ComputableCondition_142 : Prop :=
  ∃ c₀ F : ℕ → ℕ, Computable c₀ ∧ Computable F ∧ ConeNumberFieldCondition_13 c₀ F

def ComputableCondition_143 : Prop := ∃ F : ℕ → ℕ → ℕ, Computable₂ F ∧ ConeNumberFieldCondition_10 F

def ComputableCondition_149 : Prop := ∃ F : ℕ → ℕ, Computable F ∧ ConeNumberFieldCondition_18 F

def ComputableCondition_138 : Prop := ∃ F : ℕ → ℕ, Computable F ∧ ConeNumberFieldCondition_14 F

def ComputableCondition_108 : Prop := ∃ F : ℕ → ℕ → ℕ, Computable₂ F ∧ ConeNumberFieldCondition_15 F

def ComputableConditionCondition_15 : Prop :=
  ComputableCondition_57 → ComputableCondition_84 → ComputableCondition_60 → ComputableCondition_67 →
    ComputableCondition_51 → ComputableCondition_145

def ComputableConditionCondition_14 : Prop :=
  ComputableCondition_74 → ComputableCondition_87 → ComputableCondition_133

def ComputableConditionCondition_12 : Prop := ComputableCondition_87 → ComputableCondition_134

def ComputableConditionCondition_22 : Prop :=
  ComputableCondition_58 → ComputableCondition_61 → ComputableCondition_59 → ComputableCondition_67 →
    ComputableCondition_51 → ComputableCondition_142

def ComputableConditionCondition_23 : Prop := ComputableCondition_74 → ComputableCondition_87 → ComputableCondition_143

def ComputableConditionCondition_13 : Prop := ComputableCondition_87 → ComputableCondition_149

def ComputableConditionCondition_20 : Prop := ComputableCondition_87 → ComputableCondition_138

def ComputableConditionCondition_18 : Prop :=
  ComputableCondition_55 → ComputableCondition_145 → ComputableCondition_133 → ComputableCondition_134 →
    ComputableCondition_142 → ComputableCondition_143 → ComputableCondition_149 → ConePrimeCondition_6 → ComputableCondition_138 →
    ComputableCondition_108 → ConeNumberFieldCondition_7 → ComputableCondition_100

end TowerFactorialCondition

def ConeCondition_7 (C : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (𝒞 : Cone) (g e b N : ℕ) (p₀ : ℕ → ℕ), 𝒞.CardEqnCondition N → 0 < g → g ≤ N → e ≤ N → b ≤ N →
    𝒞.PrimeSubfieldCondition_5 g e b p₀ → ∀ d n : ℕ, p₀ d ≤ N →
      𝒞.NumberFieldFinrankCondition_18 g e d (1 / (n + 1 : ℝ)) fun D _ => g * D + C N d n

def ComputableConeConditionCondition_2 : Prop :=
  ∃ C : ℕ → ℕ → ℕ → ℕ, Computable (fun x : ℕ × ℕ × ℕ => C x.1 x.2.1 x.2.2) ∧
    ConeCondition_7 C

def ComputableConditionCondition_19 : Prop :=
  ComputableCondition_65 → ConeMvPolynomialCondition_3 → ComputableCondition_92 →
    ConePrimeCondition → ComputableCondition_115 → ConePrimeCondition_5 → ConePrimeCondition_3 →
    ConePrimeCondition_2 → ComputableCondition_100 → ConeCondition_5 → ComputableCondition_55 →
    ComputableConeConditionCondition_2

def ComputableCondition_103 : Prop :=
  ComputableConeConditionCondition → ComputableConeConditionCondition_2 → ComputableCondition_75 → NumberFieldAlgebraMapCondition_4 →
    ∃ (M₀ : ℕ → ℕ) (C : ℕ → ℕ → ℕ → ℕ → ℕ), Computable M₀ ∧
      Computable (fun x : ℕ × ℕ × ℕ × ℕ => C x.1 x.2.1 x.2.2.1 x.2.2.2) ∧ ArithmeticAbelianHeightsCondition_37 M₀ C

end Arithmetic.AbelianHeights
