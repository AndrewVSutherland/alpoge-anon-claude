module
public import P.AbcRelativeForms.MinimalPolynomialModels.MinpolyIsRoot

@[expose] public section

noncomputable section
namespace Arithmetic.WittVectorMethod.NumberFieldSide
open Arithmetic.WittVectorMethod.Core MvPolynomial IntermediateField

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
  hζ : (ζ : algebraicClosureIntegralClosure s) ∈ (fractionRingAlgebraicClosure s)⟮(Θ : algebraicClosureIntegralClosure s)⟯ ∧ ζ ^ d.factorial = 1 ∧ IsPrimitiveRoot (χ ζ) d.factorial
  coords : ∀ j, ∃ P : MvPolynomial (Fin d) ℤ,
    aeval (fun i => (y i : algebraicClosureIntegralClosure s) / g₀) P = ((derivationInProof_4 (MvPolynomial.X j) : integralClosureIntermediateField s) : algebraicClosureIntegralClosure s)

def FinrankAdjoinCondition (G : ℕ → ℕ) : Prop :=
  ∀ (X b s n : ℕ) (g : Fin n → integralClosureIntermediateField s), 2 ≤ X → n ≤ b → (∀ k, DerivationMvPolynomialCondition X b (g k)) →
    Module.finrank (fractionRingAlgebraicClosure s) (adjoin (fractionRingAlgebraicClosure s) (Set.range fun k => (g k : algebraicClosureIntegralClosure s))) ≤ b →
    ∃ Θ : integralClosureIntermediateField s, DerivationMvPolynomialCondition X (G b) Θ ∧ (minpoly (mvPolynomialFractionRing_2 s) Θ).natDegree ≤ b ∧
      ∀ k, (g k : algebraicClosureIntegralClosure s) ∈ (fractionRingAlgebraicClosure s)⟮(Θ : algebraicClosureIntegralClosure s)⟯

def NumberFieldLmulCharpolyCondition (G : ℕ → ℕ) : Prop :=
  ∀ (X b s r d : ℕ) (F : Type) [Field F] [NumberField F] (x₀ : F) (S : MvPolynomialSmallAevalIsLeftData X b s r (lmulCharpoly d x₀))
    (σ : Fin d ≃ (F →ₐ[ℚ] ℂ)), Module.finrank ℚ F = d → s + r = d → 0 < d → 2 ≤ X → d ≤ b →
    Nonempty (MinpolyNatDegreeDerivationMinpoly X (G b) s d S.imLmEqReLm fun i => σ i x₀)

structure PolynomialSmallMinpolyMinpolyData (X b : ℕ) {s : ℕ} {Φ : Type} (Θ : integralClosureIntermediateField s) (f : Φ → (fractionRingAlgebraicClosure s)⟮(Θ : algebraicClosureIntegralClosure s)⟯) where
  dl : mvPolynomialFractionRing_2 s
  δ : mvPolynomialFractionRing_2 s
  el : Φ → Polynomial (mvPolynomialFractionRing_2 s)
  small : MatrixDerivationCondition X b dl ∧ MatrixDerivationCondition X b δ ∧ NatDegreeCoeffCondition X b (minpoly (mvPolynomialFractionRing_2 s) Θ) ∧
    ∀ φ, NatDegreeCoeffCondition X b (el φ) ∧ NatDegreeCoeffCondition X b (minpoly (mvPolynomialFractionRing_2 s) (Polynomial.aeval Θ (el φ)))
  ne : δ ≠ 0 ∧ dl ∣ δ
  rel : ∀ φ, ((derivationInProof_4 dl : integralClosureIntermediateField s) : algebraicClosureIntegralClosure s) * (f φ : algebraicClosureIntegralClosure s) = (Polynomial.aeval Θ (el φ) : integralClosureIntermediateField s)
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

def CardMinpolyCondition (G : ℕ → ℕ) : Prop :=
  ∀ (X b s : ℕ) (Φ : Type) [Fintype Φ] (Θ : integralClosureIntermediateField s) (f : Φ → (fractionRingAlgebraicClosure s)⟮(Θ : algebraicClosureIntegralClosure s)⟯), 2 ≤ X → s ≤ b →
    Fintype.card Φ ≤ b → DerivationMvPolynomialCondition X b Θ → (minpoly (mvPolynomialFractionRing_2 s) Θ).natDegree ≤ b → (∀ φ, ArithmeticSubmoduleMatrixCondition X b (f φ)) →
    Nonempty (PolynomialSmallMinpolyMinpolyData X (G b) Θ f)

def elimInProof_37 {s : ℕ} {K : intermediateFieldInProof_17 s} {subringMvPolynomial : Type} (v : subringMvPolynomial → K) (β : Fin s → Option subringMvPolynomial) (i : Fin s) : K :=
  (β i).elim (algebraMapMvPolynomial K i) v

def MinpolyNatDegreeCondition (G : ℕ → ℕ) : Prop :=
  ∀ (X b s : ℕ) (subringMvPolynomial : Type) [Fintype subringMvPolynomial] [DecidableEq subringMvPolynomial] (Θ : integralClosureIntermediateField s) (𝒟 : IntermediateFieldDerivationCoordData (fractionRingAlgebraicClosure s)⟮(Θ : algebraicClosureIntegralClosure s)⟯)
    (v : subringMvPolynomial → (fractionRingAlgebraicClosure s)⟮(Θ : algebraicClosureIntegralClosure s)⟯), 2 ≤ X → 0 < s → s ≤ b → DerivationMvPolynomialCondition X b Θ →
    (minpoly (mvPolynomialFractionRing_2 s) Θ).natDegree ≤ b → (∀ a, ArithmeticSubmoduleMatrixCondition X b (v a)) →
    ∃ (S : Finset (Fin s → Option subringMvPolynomial)) (root : S) (par : S → S) (pos : S → Fin s)
      (P : S → MvPolynomial (Option (Fin s)) ℤ),
      root.1 = (fun _ => none) ∧ (∀ β : S, 𝒟.det (elimInProof_37 v β) ≠ 0 ∧ MatrixDerivationCondition X (G b) (P β)) ∧
      (∀ β ≠ root, β.1 (pos β) ≠ none ∧ (par β).1 = Function.update β.1 (pos β) none ∧
        aeval (fun o => o.elim (algebraMapMvPolynomial _ (pos β)) (elimInProof_37 v β)) (P β) = 0 ∧
        aeval (fun o => o.elim (algebraMapMvPolynomial _ (pos β)) (elimInProof_37 v β)) (pderiv none (P β)) ≠ 0 ∧
        aeval (fun o => o.elim (algebraMapMvPolynomial _ (pos β)) (elimInProof_37 v β)) (pderiv (some (pos β)) (P β)) ≠ 0 ∧
        𝒟.det (elimInProof_37 v (par β)) * aeval (fun o => o.elim (algebraMapMvPolynomial _ (pos β)) (elimInProof_37 v β)) (pderiv none (P β)) =
          -(aeval (fun o => o.elim (algebraMapMvPolynomial _ (pos β)) (elimInProof_37 v β)) (pderiv (some (pos β)) (P β)) *
            𝒟.det (elimInProof_37 v β))) ∧
      ∀ H : Fin s → subringMvPolynomial, 𝒟.det (fun a => v (H a)) ≠ 0 → ∃ π : Equiv.Perm (Fin s), (fun a => some (H (π a))) ∈ S

def SubringCondition_17 : Prop :=
  ∀ (K L : Type) [Field K] [Field L] (Γ : Subring (K × L)) {d s : ℕ} (ζ : K) (ζ' : L) (x : Fin d → K) (x' : Fin d → L)
    (g : Fin d → Fin s → K) (g' : Fin d → Fin s → L), (ζ, ζ') ∈ Γ →
    (∀ i, (x i, x' i) ∈ Γ ∧ ((x i)⁻¹, (x' i)⁻¹) ∈ Γ ∧ ∀ j, (g i j, g' i j) ∈ Γ) →
    (∀ b : PermEquivPermData d, (b.algebraMapIdentity ζ x, b.algebraMapIdentity ζ' x') ∈ Γ ∧ (b.val ζ x, b.val ζ' x') ∈ Γ ∧
      ∀ j, (b.evalLeUniv ζ x g j, b.evalLeUniv ζ' x' g' j) ∈ Γ) ∧
    ∀ H : Fin s → PermEquivPermData d, (∀ a, (((H a).algebraMapIdentity ζ x)⁻¹, ((H a).algebraMapIdentity ζ' x')⁻¹) ∈ Γ) →
      (matrixDependent ζ x g H, matrixDependent ζ' x' g' H) ∈ Γ

def CharZeroDerivationCondition_20 : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] {d s : ℕ} (D : Fin s → Derivation ℤ K K) (ζ : K) (x : Fin d → K),
    ζ ^ d.factorial = 1 →
    (∀ (b : PermEquivPermData d) j, D j (b.algebraMapIdentity ζ x) = b.evalLeUniv ζ x (fun i j => D j (x i)) j) ∧
    ∀ H : Fin s → PermEquivPermData d, (∀ a, (H a).algebraMapIdentity ζ x ≠ 0) →
      (Matrix.of fun a j => D j ((H a).val ζ x)).det = (∏ a, (H a).val ζ x) * matrixDependent ζ x (fun i j => D j (x i)) H

def MvPolynomialAevalCondition_19 (G : ℕ → ℕ) : Prop :=
  ∀ (d : ℕ) (b : PermEquivPermData d), ∃ P P' : MvPolynomial (Option (Fin d × Bool)) ℤ, MatrixDerivationCondition 2 (G d) P ∧ MatrixDerivationCondition 2 (G d) P' ∧
    ∀ (K : Type) [Field K] (ζ : K) (x : Fin d → K),
      aeval (fun o : Option (Fin d × Bool) => o.elim ζ fun p => if p.2 then (x p.1)⁻¹ else x p.1) P = b.algebraMapIdentity ζ x ∧
      aeval (fun o : Option (Fin d × Bool) => o.elim ζ fun p => if p.2 then (x p.1)⁻¹ else x p.1) P' = b.val ζ x

def NumberFieldPolynomialCondition_14 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (q : Polynomial ℚ), q ≠ 0 → ∃ L : IntermediateField ℚ ℂ,
    FiniteDimensional ℚ L ∧ IsGalois ℚ L ∧ Nat.card (L ≃ₐ[ℚ] L) ≤ (q.natDegree + Module.finrank ℚ F).factorial ∧
    (∀ z : ℂ, Polynomial.aeval z q = 0 → z ∈ L) ∧ ∀ (σ : F →ₐ[ℚ] ℂ) y, σ y ∈ L

def SingleMatrixCondition : Prop :=
  ∀ (L : Type) [Field L] {d s : ℕ} (g : Fin d → Fin s → L), (∀ j, ∃ c : Fin d → L, ∑ i, c i • g i = Pi.single j 1) →
    ∃ A : Fin s → Fin d, (Matrix.of fun a => g (A a)).det ≠ 0

def NumberFieldFinrankCondition_61 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] {d : ℕ} (σ : Fin d ≃ (F →ₐ[ℚ] ℂ)) (x : F), Module.finrank ℚ F = d →
    ((Algebra.lmul ℚ F x).charpoly).map (algebraMap ℚ ℂ) = ∏ i, (Polynomial.X - Polynomial.C (σ i x))

def MonotoneConditionCondition_10 : Prop := NumberFieldFinrankCondition_61 → MonotoneCondition_2 NumberFieldLmulCharpolyCondition_2

def MonotoneConditionCondition_19 : Prop :=
  NumberFieldFinrankCondition_61 → DerivationMvPolynomialCondition_3 → MaxDerivationCondition → PolynomialMonicCondition_3 → PolynomialMonicCondition_4 → MonotoneCondition_2 FinrankAdjoinCondition →
    MonotoneCondition_2 NumberFieldLmulCharpolyCondition

def MonotoneConditionCondition_15 : Prop :=
  MaxDerivationCondition → DerivationMvPolynomialCondition_3 → DerivationTotalDegreeCondition → IntermediateFieldFiniteDimensional_5 → MonotoneCondition_2 MinpolyNatDegreeCondition_3

def MonotoneConditionCondition_18 : Prop :=
  MvPolynomialMaxCondition → MaxDerivationCondition → IntermediateFieldFiniteDimensional_5 → DerivationMvPolynomialCondition_2 → MonotoneCondition_2 IntermediateFieldFiniteDimensional_6

def MonotoneConditionCondition_7 : Prop :=
  MaxDerivationCondition → DerivationMvPolynomialCondition_3 → DerivationTotalDegreeCondition → IntermediateFieldFiniteDimensional_5 → DerivationMvPolynomialCondition_2 → MonotoneCondition_2 MinpolyNatDegreeCondition_2

def MonotoneConditionCondition_4 : Prop := DerivationMvPolynomialCondition_2 → MonotoneCondition_2 MinpolyNatDegreeCondition_2 → MonotoneCondition_2 MinpolyNatDegreeCondition

def MonotoneConditionCondition_16 : Prop :=
  MvPolynomialMaxCondition → MaxDerivationCondition → DerivationMvPolynomialCondition_3 → PolynomialMonicCondition_3 → PolynomialMonicCondition_4 → PolynomialMonicCondition_2 → DerivationTotalDegreeCondition → IntermediateFieldFiniteDimensional_5 →
    MonotoneCondition_2 MinpolyNatDegreeCondition_3 → MonotoneCondition_2 CardMinpolyCondition

def MonotoneConditionCondition_6 : Prop :=
  MvPolynomialMaxCondition → MaxDerivationCondition → DerivationMvPolynomialCondition_3 → PolynomialMonicCondition_3 → PolynomialMonicCondition_4 → PolynomialMonicCondition_2 → DerivationTotalDegreeCondition → IntermediateFieldFiniteDimensional_5 →
    MonotoneCondition_2 ArithmeticSubmoduleMatrixCondition_2

end Arithmetic.WittVectorMethod.NumberFieldSide
