import P.EffectiveAbelianVarieties.RiemannForms.AlgebraicNumbersComputableCondition
import P.EffectiveAbelianVarieties.AbelianVarietyEnumeration.IffCoverInfinitePlace

namespace ExplicitAbelianVarieties

open ThetaCharacteristics.K Matrix GaloisIsCommMonObjOfIsProperOfTheory NumberField MvPolynomial

def AlgebraicNumbersValuationIdentity_2 (ζ : AlgebraicNumbers) {g N M s : ℕ} (w : toLexInProof (Fin g) s → toLexInProof (Fin g) N → AlgebraicNumbers) : Prop := ∃ (e : AlgebraicNumbers →+* ℂ) (Ω : _) (κ : ℂ),
  e ζ = ex (1 / M ^ 2) ∧ subringMvPolynomial Ω ∧ κ ≠ 0 ∧ ∀ l b, valuationIdentity_4 N Ω (nNeValuation M (SpanBoundArithmeticActionCondition.up l)) b = κ * e (w l b)

abbrev ToLexDenseCarrier (g k : ℕ) : Type := toLexInProof (Fin g) (16 * k * denseInProof_2 g k)

def denseInProof_5 (g q d : ℕ) : ℕ := denseInProof g (16 * q) * d + 8 * d + d * d + 1

namespace SpacePtsConditionCondition
variable {g k m m' : ℕ} (c : SpacePtsConditionCondition g k m) (c' : SpacePtsConditionCondition g k m')

structure AtTopMeasureCondition (ζ : AlgebraicNumbers) (q R : ℕ) : Prop where
  dvd : q * q * R.factorial ∣ k
  exponent : ∀ a, (∃ t, SpanBoundArithmeticActionCondition.up a = q • t) → a ∈ c.classes
  table : AlgebraicNumbersValuationIdentity_2 ζ (M := denseInProof_2 g k) c.table

def RealZMODConditionElimCondition (q d : ℕ) (S : Set (ToLexDenseCarrier g k × ToLexDenseCarrier g k)) : Prop :=
  (∀ l, (∃ t, SpanBoundArithmeticActionCondition.up l = q • t) → ∃ l', (l, l') ∈ S) ∧ ∃ G : Fin m' → (Fin d → Fin m) → AlgebraicNumbers,
    (∃ i, ∑ μ, G i μ * ∏ t, c.origin (μ t) ≠ 0) ∧ ∀ p ∈ S, ∀ i j,
      (∑ μ, G i μ * ∏ t, c.value (μ t) p.1) * c'.value j p.2 = (∑ μ, G j μ * ∏ t, c.value (μ t) p.1) * c'.value i p.2

def NullCondition (s : RingAut AlgebraicNumbers) (l l' : ToLexDenseCarrier g k) : Prop :=
  ∀ i j, s (c.value i l) * c.value j l' = s (c.value j l) * c.value i l'

structure DoubleCoverData (K : snocLast) (q d : ℕ) (S : Set (ToLexDenseCarrier g k × ToLexDenseCarrier g k)) : Prop where
  zero : ∃ p ∈ S, SpanBoundArithmeticActionCondition.up p.1 = 0 ∧ SpanBoundArithmeticActionCondition.up p.2 = 0
  double : ∀ p ∈ S, ∃ p' ∈ S, (∃ t, SpanBoundArithmeticActionCondition.up p'.1 = 2 • (SpanBoundArithmeticActionCondition.up p.1 + (8 * k * denseInProof_2 g k) • t)) ∧
    ∃ t, SpanBoundArithmeticActionCondition.up p'.2 = 2 • (SpanBoundArithmeticActionCondition.up p.2 + (8 * k * denseInProof_2 g k) • t)
  intermediateFieldAlgebraicNumbers : ∀ s : DualCondition K, ∀ p ∈ S, ∃ p' ∈ S, c.NullCondition s.1 p.1 p'.1 ∧ c'.NullCondition s.1 p.2 p'.2
  forward : c.RealZMODConditionElimCondition c' q d S
  backward : c'.RealZMODConditionElimCondition c q d (Prod.swap ⁻¹' S)

def SmoothHypersurfacesSubmoduleChart (K : snocLast) (q d : ℕ) : Prop := ∃ S, c.DoubleCoverData c' K q d S

end SpacePtsConditionCondition

def NumberFieldIsAdmissibleCondition : Prop := ∀ (K : snocLast) [NumberField K] n n' g k m m' q d ζ (c : SpacePtsConditionCondition g k m)
  (c' : SpacePtsConditionCondition g k m') (A B : OverSpecGrpGaloisData K), c.IsAdmissibleImpl K n → c'.IsAdmissibleImpl K n' → c.AtTopMeasureCondition ζ q (denseInProof_5 g q d) →
    c'.AtTopMeasureCondition ζ q (denseInProof_5 g q d) → c.DenMinpolyCondition A → c'.DenMinpolyCondition B → c.SmoothHypersurfacesSubmoduleChart c' K q d → IsomorphicImpl A B

variable (β : ℕ → ℕ)

def ComplexFactorialCondition (H : ℕ → ℕ → ℕ) : Prop := ∀ n k, NumberFieldAlgebraicNumbersCondition_2 (β n) n fun {K A e g} F =>
  ∀ (B : OverSpecGrpGaloisData K) (F' : AlgebraicNumbersChartOpensComplex B e g) χ E E', AlgebraicNumbersCondition_2 χ → MatrixAlternatingPosDefComplexData F.complex E k.factorial →
    MatrixAlternatingPosDefComplexData F'.complex E' k.factorial → (∀ s, ComplexCondition (F.law s) (χ s) E E) →
    (∀ s, ComplexCondition (F'.law s) (χ s) E' E') → IsomorphicImpl A B → ∃ a : Matrix (ComplexCarrier g) (ComplexCarrier g) ℤ, IsUnit a ∧
      ComplexCondition_2 F.complex F'.complex a ∧ (∀ s, ComplexCondition_3 (F.law s) (F'.law s) a a) ∧
        (F.complexᵀ * (H n k • E - aᵀ * E' * a).map ((↑) : ℤ → ℝ)).PosSemidef ∧
          (F.complexᵀ * (H n k • (aᵀ * E' * a) - E).map ((↑) : ℤ → ℝ)).PosSemidef

def NumberFieldFinrankCondition_54 (D : ℕ → ℕ → ℕ) : Prop := ∀ (K : snocLast) [NumberField K] n r r' g k m m' q R ζ (c : SpacePtsConditionCondition g k m)
  (c' : SpacePtsConditionCondition g k m') (A B : OverSpecGrpGaloisData K), Module.finrank ℚ K ≤ min (β n) n → (discr K).natAbs ≤ n → g ≤ β n →
    DimCondition_2 (β n) n A → c.IsAdmissibleImpl K r → c'.IsAdmissibleImpl K r' → c.AtTopMeasureCondition ζ q R → c'.AtTopMeasureCondition ζ q R → c.DenMinpolyCondition A → c'.DenMinpolyCondition B →
      IsomorphicImpl A B → c.SmoothHypersurfacesSubmoduleChart c' K q (D n q)

def NumberFieldFinrankCondition_51 (q : ℕ → ℕ) (H : ℕ → ℕ → ℕ) : Prop := ∀ (K : snocLast) [NumberField K] n (A : OverSpecGrpGaloisData K) k R ζ, 2 ≤ n →
  Module.finrank ℚ K ≤ min (β n) n → (discr K).natAbs ≤ n → DimCondition_2 (β n) n A → k ≠ 0 →
    q n * q n * R.factorial ∣ k → IsPrimitiveRoot ζ (2 * denseInProof_2 (dim A) k ^ 2) →
      ∃ m, ∃ c : SpacePtsConditionCondition (dim A) k m, c.IsAdmissibleImpl K n ∧ c.MatrixDerivationCondition (H n k) ∧ c.DenMinpolyCondition A ∧ c.AtTopMeasureCondition ζ (q n) R

structure SubgroupRingAutCoverCoverData (g q m : ℕ) (C : Type) [AddCommGroup C] (Γ : Subgroup (RingAut ℂ)) where
  cover : UniformlyEncardCondition g q C ⊥
  ψ : Fin m → V (Fin g) → ℂ
  action : Γ →* Module.End ℤ C
  evalIffGtMul : cover.IsThetaGenEvalIdentityActionData ψ
  conjugate : ∀ σ a a', action σ (cover.map a) = cover.map a' →
    ∃ c : ℂ, ∀ i, σ.1 (ψ i (16 • a)) = c * ψ i (16 • a')

namespace SubgroupRingAutCoverCoverData
variable {g q k m m' : ℕ} {C C' : Type} [AddCommGroup C] [AddCommGroup C'] {Γ : Subgroup (RingAut ℂ)}
  (Y : SubgroupRingAutCoverCoverData g q m C Γ) (Y' : SubgroupRingAutCoverCoverData g q m' C' Γ)

def valueIdentity (a : V (Fin g)) (i : Fin m) : ℂ := Y.ψ i (16 • a)

def ValueCondition (e : AlgebraicNumbers →+* ℂ) (c : SpacePtsConditionCondition g k m) : Prop :=
  ∀ i l, Y.ψ i (nNeValuation (denseInProof_2 g k) (SpanBoundArithmeticActionCondition.up l)) = e (c.value i l)

structure LinearMatrixCoverCoverData (U : V (Fin g) →ₗ[ℝ] V (Fin g)) : Prop where
  linear : ∃ T : Matrix (Fin g) (Fin g) ℂ, ∀ a, mapsToIdentity Y'.cover.Ω (U a) = T *ᵥ mapsToIdentity Y.cover.Ω a
  kernel : ∀ a, Y.cover.map a = 0 → Y'.cover.map (U a) = 0
  action : ∀ σ (n : ℕ) a a', n ≠ 0 → Y.cover.map (n • a) = 0 → Y.action σ (Y.cover.map a) = Y.cover.map a' →
    Y'.action σ (Y'.cover.map (U a)) = Y'.cover.map (U a')

def ArithmeticAbelianHeightsCondition_4 (d : ℕ) (S : Set (C × C')) (G : Fin m' → MvPolynomial (Fin m) ℂ) : Prop :=
  (∀ i, (G i).IsHomogeneous d) ∧ (∃ i, eval (Y.valueIdentity 0) (G i) ≠ 0) ∧
    ∀ a a', (Y.cover.map a, Y'.cover.map a') ∈ S → ∃ c : ℂ, ∀ i, eval (Y.valueIdentity a) (G i) = c * Y'.valueIdentity a' i

def IsDense (R : ℕ) (S : Set C) : Prop := ∀ r ≤ R, ∀ Q : MvPolynomial (Fin m) ℂ, Q.IsHomogeneous r →
  (∀ a, Y.cover.map a ∈ S → eval (Y.valueIdentity a) Q = 0) → ∀ a, eval (Y.valueIdentity a) Q = 0

structure InrInlCondition_4 (d : ℕ) (S : Set (C × C')) : Prop where
  zero : 0 ∈ S
  double : ∀ p ∈ S, 2 • p ∈ S
  intermediateFieldAlgebraicNumbers : ∀ σ, ∀ p ∈ S, (Y.action σ p.1, Y'.action σ p.2) ∈ S
  dense : Y.IsDense (denseInProof_5 g q d) (Prod.fst '' S)
  hMap_36 : ∃ G, Y.ArithmeticAbelianHeightsCondition_4 Y' d S G

def evalDistinctEqComapSubmodule (U : V (Fin g) →ₗ[ℝ] V (Fin g)) : Set (C × C') := Set.range fun a => (Y.cover.map a, Y'.cover.map (U a))

end SubgroupRingAutCoverCoverData

variable {K : snocLast} {A : OverSpecGrpGaloisData K} {e : AlgebraicNumbers →+* ℂ} {g q m : ℕ} (F : AlgebraicNumbersChartOpensComplex A e g)

def AlgebraicNumbersChartOpensComplex.IsThetaGenEvalIdentityActionData (Y : SubgroupRingAutCoverCoverData g q m (Pt A (e.comp (algebraMap K AlgebraicNumbers))) (submoduleMatrix_2 (e '' K))) : Prop :=
  (∃ N : Matrix (Fin g) (Fin g) ℂ, N.det ≠ 0 ∧ ∀ a, Y.cover.map a = F.exp (N *ᵥ mapsToIdentity Y.cover.Ω a)) ∧
    ∀ σ P, (Y.action σ P).xIdentity_2 = CategoryTheory.CategoryStruct.comp (specMapImpl (σ.1 : ℂ →+* ℂ)) P.xIdentity_2

structure AlgebraicNumbersChartOpensComplex.IsFormImpl (Ω N : Matrix (Fin g) (Fin g) ℂ) (T : (ComplexCarrier g → ℝ) ≃ₗ[ℝ] V (Fin g))
    (E : Matrix (ComplexCarrier g) (ComplexCarrier g) ℤ) : Prop where
  linear : ∀ x, N *ᵥ mapsToIdentity Ω (T x) = F.period *ᵥ fun i => (x i : ℂ)
  integral : ∀ x : ComplexCarrier g → ℤ, ∃ l, T (fun i => x i) = weierstrassPIdentity l
  form : ∀ x y, sym (T x) (T y) = x ⬝ᵥ E.map (↑) *ᵥ y

end ExplicitAbelianVarieties
