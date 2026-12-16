import P.AbcPolynomialMethod.FinalStage.ArithmeticSubmoduleMatrixCondition

section

noncomputable section
namespace ExplicitBounds.SharpInequalityReduction
open MvPolynomial IntermediateField
structure MinpolyNatDegreeDerivationMinpoly (X b s d : ℕ) (t : Fin s → ℚ) (c : Fin d → ℂ) where
  Θ : integralClosureIntermediateField s
  hΘ : DerivationMvPolynomialCondition X b Θ ∧ (minpoly (mvPolynomialFractionRing_2 s) Θ).natDegree ≤ b
  χ : integralClosureIntermediateField s →+* ℂ
  hχ : ∀ i, χ (derivationInProof_4 (MvPolynomial.X i)) = t i
  g₀ : ℤ
  hg : g₀ ≠ 0 ∧ g₀.natAbs ≤ X ^ b
  y : Fin d → integralClosureIntermediateField s
  hy : ∀ i, (y i : algebraicClosureIntegralClosure s) ∈ (fractionRingAlgebraicClosure s)⟮(Θ : algebraicClosureIntegralClosure s)⟯ ∧ DerivationMvPolynomialCondition X b (y i) ∧ χ (y i) = g₀ * c i
  ζ : integralClosureIntermediateField s
  hζ : (ζ : algebraicClosureIntegralClosure s) ∈ (fractionRingAlgebraicClosure s)⟮(Θ : algebraicClosureIntegralClosure s)⟯ ∧ ζ ^ d.factorial = 1 ∧
    IsPrimitiveRoot (χ ζ) d.factorial
  coords : ∀ j, ∃ P : MvPolynomial (Fin d) ℤ,
    aeval (fun i => (y i : algebraicClosureIntegralClosure s) / g₀) P = ((derivationInProof_4 (MvPolynomial.X j) : integralClosureIntermediateField s) : algebraicClosureIntegralClosure s)

def NumberFieldLmulCharpolyCondition (G : ℕ → ℕ) : Prop :=
  ∀ (X b s r d : ℕ) (F : Type) [Field F] [NumberField F] (x₀ : F)
      (S : MvPolynomialSmallAevalIsLeftData X b s r (lmulCharpoly d x₀))
    (σ : Fin d ≃ (F →ₐ[ℚ] ℂ)), Module.finrank ℚ F = d → s + r = d → 0 < d → 2 ≤ X → d ≤ b →
    Nonempty (MinpolyNatDegreeDerivationMinpoly X (G b) s d S.imLmEqReLm fun i => σ i x₀)

structure PolynomialSmallMinpolyMinpolyData (X b : ℕ) {s : ℕ} {Φ : Type} (Θ : integralClosureIntermediateField s)
    (f : Φ → (fractionRingAlgebraicClosure s)⟮(Θ : algebraicClosureIntegralClosure s)⟯) where
  dl : mvPolynomialFractionRing_2 s
  δ : mvPolynomialFractionRing_2 s
  el : Φ → Polynomial (mvPolynomialFractionRing_2 s)
  small : MatrixDerivationCondition X b dl ∧ MatrixDerivationCondition X b δ ∧ NatDegreeCoeffCondition X b (minpoly (mvPolynomialFractionRing_2 s) Θ) ∧
    ∀ φ, NatDegreeCoeffCondition X b (el φ) ∧ NatDegreeCoeffCondition X b (minpoly (mvPolynomialFractionRing_2 s) (Polynomial.aeval Θ (el φ)))
  ne : δ ≠ 0 ∧ dl ∣ δ
  rel : ∀ φ, ((derivationInProof_4 dl : integralClosureIntermediateField s) : algebraicClosureIntegralClosure s) * (f φ : algebraicClosureIntegralClosure s) =
    (Polynomial.aeval Θ (el φ) : integralClosureIntermediateField s)
  A : Type
  [ring : CommRing A]
  ι : A →+* (fractionRingAlgebraicClosure s)⟮(Θ : algebraicClosureIntegralClosure s)⟯
  inj : Function.Injective ι
  T : Fin s → A
  x : Φ → A
  lift : (∀ i, ι (T i) = algebraMapMvPolynomial _ i) ∧ ∀ φ, ι (x φ) = f φ
  spec : ∀ (S : Type) [CommRing S] (T' : Fin s → S) (carrierInProof : S) (v : Φ → S), IsUnit (aeval T' dl) →
    (minpoly (mvPolynomialFractionRing_2 s) Θ).eval₂ (aeval T').toRingHom carrierInProof = 0 →
    (∀ φ, aeval T' dl * v φ = (el φ).eval₂ (aeval T').toRingHom carrierInProof) →
    IsUnit ((minpoly (mvPolynomialFractionRing_2 s) Θ).derivative.eval₂ (aeval T').toRingHom carrierInProof) ∧
    (∀ φ, (minpoly (mvPolynomialFractionRing_2 s) (Polynomial.aeval Θ (el φ))).eval₂ (aeval T').toRingHom
      ((el φ).eval₂ (aeval T').toRingHom carrierInProof) = 0) ∧
    ∃ ρ : A →+* S, (∀ i, ρ (T i) = T' i) ∧ ∀ φ, ρ (x φ) = v φ
  sep : ∀ χ : integralClosureIntermediateField s →+* ℂ, χ (derivationInProof_4 δ) ≠ 0 → ∀ φ,
    ((minpoly (mvPolynomialFractionRing_2 s) (Polynomial.aeval Θ (el φ))).map (χ.comp derivationInProof_4)).Separable ∧
    ∀ c, ((minpoly (mvPolynomialFractionRing_2 s) (Polynomial.aeval Θ (el φ))).map (χ.comp derivationInProof_4)).IsRoot c →
      ∃ ϑ, ((minpoly (mvPolynomialFractionRing_2 s) Θ).map (χ.comp derivationInProof_4)).IsRoot ϑ ∧ c = (el φ).eval₂ (χ.comp derivationInProof_4) ϑ

def elimInProof_37 {s : ℕ} {K : intermediateFieldInProof_17 s} {subringMvPolynomial : Type} (v : subringMvPolynomial → K) (β : Fin s → Option subringMvPolynomial)
    (i : Fin s) : K :=
  (β i).elim (algebraMapMvPolynomial K i) v

def NumberFieldFinrankCondition_61 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] {d : ℕ} (σ : Fin d ≃ (F →ₐ[ℚ] ℂ))
      (x : F), Module.finrank ℚ F = d →
    ((Algebra.lmul ℚ F x).charpoly).map (algebraMap ℚ ℂ) = ∏ i, (Polynomial.X - Polynomial.C
    (σ i x))

def MonotoneConditionCondition_10 : Prop := NumberFieldFinrankCondition_61 → MonotoneCondition_2 NumberFieldLmulCharpolyCondition_2

def MonotoneConditionCondition_6 : Prop :=
  MvPolynomialMaxCondition → MaxDerivationCondition → DerivationMvPolynomialCondition_3 → PolynomialMonicCondition_3 → PolynomialMonicCondition_4 → PolynomialMonicCondition_2 → DerivationTotalDegreeCondition →
      IntermediateFieldFiniteDimensional_5 →
    MonotoneCondition_2 ArithmeticSubmoduleMatrixCondition_2

end ExplicitBounds.SharpInequalityReduction
