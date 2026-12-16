import P.EffectiveVojtaInequality.WittTaylorExpansion.NumberFieldIdealCondition
import P.EffectiveVojtaInequality.VojtaBoundAssembly.FoundationsLemmas
import P.ArithmeticVariants.EtaleCoordinateSystems.LiftCondition

noncomputable section
namespace Arithmetic.LeadInlCarrier.ArithmeticCondition_3
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial NumberField Height Module AbcStatement V V.FinitePlaceCoreTheory V.EffectiveForm V.EffectiveForm.Field V.EffectiveForm.ModelProximityRelations
open ArithmeticProofFramework.ResidueGeometry (PrimeFieldClosure)
open Arithmetic.WittVectorMethod.Core (ModelInProof)
open Fintype (card)
variable (G : ℕ → ℕ)

def IdealMvPolynomialCondition_106 (q : ℕ → Prop) : Prop :=
  ∀ (γ σ ν ζ φ : Type) [Fintype γ] [Fintype σ] [Fintype ν] [Fintype ζ] [Fintype φ] (𝒜 : UniformlyEncardCondition γ (σ ⊕ ν) ζ φ)
    (I : Ideal (MvPolynomial γ ℤ)) (n k e d g : ℕ) (δ C r : ℝ), q 𝒜.W.natDegree → 0 < n → 𝒜.CharZeroMvPolynomialCondition_2 I →
    PrimeWittVectorCondition_39 𝒜 I n k e → n + k + e + d + card γ + card σ + card ν + card ζ + card φ ≤ g → BoundedDegreeCondition_2 g 𝒜 →
    1 ≤ g * δ → C ≤ g → 1 ≤ g * r → ∃ ρ : ℝ, 1 ≤ G g * ρ ∧ NumberFieldInfinitePlaceCondition_3 𝒜 I d e δ C r ρ

def ModelIdealCondition_20 : Prop := ∀ (γ Φ B ψ ζ : Type) [Fintype γ] [Fintype Φ] [Fintype B] [Fintype ψ] [Nonempty ψ] [Fintype ζ] (s : ℕ)
  (𝓜 : ModelInProof γ s Φ B) (I : Ideal (MvPolynomial γ ℤ)) (β : ψ → Φ) (z : ψ → ζ → Option Φ) (n g : ℕ),
  AevalConditionIsUnitCondition 𝓜 I → AevalConditionIsUnitCondition_2 𝓜 I → CardBoundedDegreeCondition g 𝓜 → 0 < n →
  ∃ D' ≤ G (g + n), ∀ k a : ℕ, ∃ e ≤ G (g + n + k + a), ∀ (p : ℕ) [Fact p.Prime], e < p →
    ∀ c : γ → WittVector p (PrimeFieldClosure p), AevalCondition_2 I c → SubfieldSubmoduleDepCondition 𝓜 β z p n k c →
      ∃ (m : ℕ) (A : Fin m → idealMvPowerSeries (PrimeFieldClosure p) fun _ : Fin s => n) (R : Fin m → ψ × Φ → idealMvPowerSeries (PrimeFieldClosure p) fun _ : ζ ⊕ Option Φ => n)
        (h : MvPolynomial (Fin s) (PrimeFieldClosure p)), h ≠ 0 ∧ h.totalDegree ≤ e ∧
        (∀ i, A i ∈ submoduleDep p _ _ 1 e ∧ ∀ f, R i f ∈ submoduleDep p _ _ 1 e) ∧
        ∀ (S : Type) [Field S] [IsAlgClosed S] [Algebra (PrimeFieldClosure p) S] T Θ (v : Pt p Φ S),
          WittTaylorExpansion.IsPointInProof 𝓜 (fun g => WittVector.map (algebraMap (PrimeFieldClosure p) S) (c g)) T Θ v →
          ∃ q : Fin m → S, (∀ i f, q i = mvPolynomialIteratedPreimage (v (β f.1) ^ a * v f.2 ^ D') (R i f)
              (Sum.elim (fun j => (z f.1 j).elim 0 v) fun o => o.elim 1 v * v (𝓜.inv f.2))) ∧
            ev (PrimeFieldClosure p) _ T (grpOver p (fun _ : Fin s => n) _ h) = ∑ i, ev (PrimeFieldClosure p) _ T (A i) * q i

def SizedModelCondition : Prop := ∀ (g : ℕ) (X : FieldCharZeroCharZeroContractionData) (τ γ ι : Type) [Fintype τ] [Fintype γ] [Fintype ι]
  (y : τ → X.K) (c : γ → X.K) (w : ι → X.K) (𝒢 : Finset X.K), SizedImpl g X y c w → FormsNcardCondition g y 𝒢 → 0 < X.s →
    ∃ (Φ : Type) (_ : Fintype Φ) (𝓜 : ModelInProof γ X.s Φ Unit) (ϑ : X.K) (v : Φ → X.K) (A : Subring X.K) (hc : ∀ j, c j ∈ A)
      (hvImpl : ∀ f, v f ∈ A), CardBoundedDegreeCondition (G g) 𝓜 ∧ AlgOfSize (G g) y ϑ ∧ (∀ f, AlgOfSize (G g) y (v f)) ∧
      AevalConditionIsUnitCondition 𝓜 (MvPolynomialPolynomialRootClsData.evalEqZero_4 c) ∧ AevalConditionIsUnitCondition_2 𝓜 (MvPolynomialPolynomialRootClsData.evalEqZero_4 c) ∧ WittTaylorExpansion.IsPointInProof 𝓜 c X.T ϑ v ∧
      (∀ x ∈ 𝒢, x = 0 ∨ ∃ f, v f = x) ∧
      ∀ (S : Type) [CommRing S] (c' : γ → S) T Θ (v' : Φ → S), AevalCondition_2 (MvPolynomialPolynomialRootClsData.evalEqZero_4 c) c' →
        WittTaylorExpansion.IsPointInProof 𝓜 c' T Θ v' → ∃ χ : A →+* S, (∀ j, χ ⟨c j, hc j⟩ = c' j) ∧ ∀ f, χ ⟨v f, hvImpl f⟩ = v' f

def PrimeWittVectorCondition_43 (X : FieldCharZeroCharZeroContractionData) (S 𝒢 : Finset X.K) {ψ ζ : Type} (β : ψ → X.K) (z : ψ → ζ → X.K) (n k : ℕ) : Prop :=
  (∀ y ∈ S, y ∈ X.κ) ∧ ∀ (p : ℕ) [Fact p.Prime], k < p → ∀ c : X.K → WittVector p (PrimeFieldClosure p),
    ∃ (m : ℕ) (R : Fin m → ψ → idealMvPowerSeries (PrimeFieldClosure p) fun _ : ζ => n), (∀ i f, R i f ∈ submoduleDep p _ _ 1 k) ∧
      ∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] [Algebra (PrimeFieldClosure p) Ω] (A : Subring X.K) (χ : A →+* WittVector p Ω)
        (hβ : ∀ f, β f ∈ A) (hz : ∀ f j, z f j ∈ A) (hT : ∀ i, X.T i ∈ A), (∀ y ∈ 𝒢, y ∈ A) →
        (∀ y ∈ S, ∃ hy : y ∈ A, χ ⟨y, hy⟩ = WittVector.map (algebraMap (PrimeFieldClosure p) Ω) (c y)) →
        ∃ q : Fin m → Ω, (∀ i f, q i = mvPolynomialIteratedPreimage (χ ⟨β f, hβ f⟩) (R i f) fun j => χ ⟨z f j, hz f j⟩) ∧
          (Function.Injective (ev (PrimeFieldClosure p) (fun _ : Fin X.s => n) fun i => χ ⟨X.T i, hT i⟩) → q ≠ 0)

def SizedCardCondition_3 : Prop := ∀ (g : ℕ) (X : FieldCharZeroCharZeroContractionData) (τ γ ι ψ ζ : Type) [Fintype τ] [Fintype γ] [Fintype ι]
  [Fintype ψ] [Fintype ζ] (y : τ → X.K) (c : γ → X.K) (w : ι → X.K) (β : ψ → X.K) (z : ψ → ζ → X.K) (n k : ℕ)
  (S 𝒢 : Finset X.K), SizedImpl g X y c w → n + k + card ψ + card ζ ≤ g → FormsNcardCondition g y S → FormsNcardCondition g y 𝒢 →
    (∀ f, β f ≠ 0 ∧ AlgOfSize g y (β f) ∧ ∀ j, AlgOfSize g y (z f j)) → 0 < n → PrimeWittVectorCondition_43 X S 𝒢 β z n k →
    ∃ 𝒢' : Finset X.K, FormsNcardCondition (G g) y 𝒢' ∧ ∀ (E : Type) [Field E] [NumberField E] (g₁ g₂ : ℕ) (δ C r : ℝ),
      g + finrank ℚ E ≤ g₁ → 1 ≤ g₁ * δ → C ≤ g₁ → g₁ ≤ g₂ → 1 ≤ g₂ * r → ∀ (x : PointImpl X.K E) (J : ℝ)
        (a : InfinitePlace E → ψ) (b : FinitePlace E → ψ), (∀ f ∈ 𝒢', f ∈ x.A) →
        G g₂ * (1 + Real.log |(discr E : ℝ)|) ≤ J → (∀ j, G g₂ * ht (x.val (c j)) ≤ J) → (∀ l, ht (x.val (w l)) ≤ C * J) →
        (∀ (v : FinitePlace E) j, v (x.val (z (b v) j)) ≤ 1) → (∀ (v : InfinitePlace E) j, v (x.val (z (a v) j)) ≤ 1) →
        δ * J ≤ infinitePlaceMult_2 (fun f => x.val (β f)) a b → MvPolynomialAevalCondition_2 (G g₁) (r * J) fun i => x.val (X.T i)

def PrimeCharPCondition_209 : Prop := ∀ n d : ℕ, ∃ c ≤ G (n + d), ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (η S : Type)
  [CommRing S] [Algebra K S] (x : η → WittVector p S) (g a : Fin d → η) (θ : WittVector p S),
    θ ^ d + ∑ j, x (g j) * θ ^ (j : ℕ) = 0 →
    let u := ((d : WittVector p S) * θ ^ (d - 1) + ∑ j, x (g j) * ((j : ℕ) * θ ^ ((j : ℕ) - 1))).coeff 0
    IsUnit u → ∀ j < n, u ^ (n * j * p ^ j) * (∑ i, x (a i) * θ ^ (i : ℕ)).coeff j ∈
      UniformlyEncardCondition.submoduleInProof_17 p K n (fun o : Option η => o.elim (WittVector.teichmuller p (θ.coeff 0)) x) (c * (p : ℝ) ^ (j + 1) / p ^ n)

def PrimeSubfieldCondition_42 : Prop := ∀ n d k : ℕ, 0 < n → ∃ k' ≤ G (n + d + k), ∀ (p : ℕ) [Fact p.Prime], d < p → ∀ (η : Type) [Fintype η]
  (R : idealMvPowerSeries (PrimeFieldClosure p) fun _ : η => n), R ∈ submoduleDep p _ _ 1 k → ∃ R' : idealMvPowerSeries (PrimeFieldClosure p) fun _ : Fin d ⊕ η × Fin d => n,
    R' ∈ submoduleDep p _ _ 1 k' ∧ ∀ (Ω : Type) [Field Ω] [Algebra (PrimeFieldClosure p) Ω] (θ : Fin d → WittVector p Ω)
      (a : η × Fin d → WittVector p Ω),
      let g := ∏ s, (Polynomial.X - Polynomial.C (θ s))
      ∏ s, mvPolynomialIteratedPreimage ((Polynomial.derivative g).eval (θ s) ^ (n ^ 2 * k)) R (fun l => ∑ j, a (l, j) * θ s ^ (j : ℕ)) =
        ev (PrimeFieldClosure p) _ (Sum.elim (fun j : Fin d => g.coeff j) a) R'

def FiniteDimensionalSizedCondition_2 : Prop := ∀ (g : ℕ) (X : FieldCharZeroCharZeroContractionData) (τ γ ι L : Type) [Fintype τ] [Fintype γ] [Fintype ι] [Field L]
  [Algebra X.K L] [FiniteDimensional X.K L] (y : τ → X.K) (c : γ → X.K) (w : ι → X.K) (θ : L), SizedImpl g X y c w →
    finrank X.K L ≤ g → IntermediateField.adjoin X.K {θ} = ⊤ → AlgOfSize g (algebraMap X.K L ∘ y) θ →
    ∀ a : Fin (finrank X.K L) → X.K, AlgOfSize g (algebraMap X.K L ∘ y) (∑ j, a j • θ ^ (j : ℕ)) →
      ∀ j, AlgOfSize (G g) y (a j)

def FiniteDimensionalSizedCondition : Prop := ∀ (g : ℕ) (X : FieldCharZeroCharZeroContractionData) (τ γ ι L μ : Type) [Fintype τ] [Fintype γ] [Fintype ι]
  [Field L] [Algebra X.K L] [FiniteDimensional X.K L] [Fintype μ] (y : τ → X.K) (c : γ → X.K) (w : ι → X.K) (x : μ → L),
  SizedImpl g X y c w → card μ ≤ g → (∀ i, AlgOfSize g (algebraMap X.K L ∘ y) (x i)) →
    (∃ (h : μ → L) (i₀ : μ), h i₀ = 1 ∧ ∑ i, h i * x i = 0 ∧ ∀ i, AlgOfSize (G g) (algebraMap X.K L ∘ y) (h i) ∧
      ∃ q : Polynomial X.κ, q.Monic ∧ q.natDegree ≤ G g ∧ (∀ j, AlgOfSize (G g) y (q.coeff j : X.K)) ∧
        (q.map X.κ.subtype).aeval (h i) = 0) ∨
    (∀ h : μ → L, (∀ i, ∃ q : Polynomial X.κ, q ≠ 0 ∧ (q.map X.κ.subtype).aeval (h i) = 0) → ∑ i, h i * x i = 0 → h = 0) ∧
    ∃ H : Finset L, FormsNcardCondition (G g) (algebraMap X.K L ∘ y) H ∧ ∀ (k Ω : Type) [Field k] [Field Ω] [Algebra k Ω]
      (z : PointImpl L Ω), (∀ f ∈ H, f ∈ z.A) → (∀ j, z.val (algebraMap _ L (c j)) ∈ Set.range (algebraMap k Ω)) →
      AlgebraicIndependent k (fun i => z.val (algebraMap _ L (X.T i))) → LinearIndependent k fun i => z.val (x i)

def IdealMvPolynomialCondition_117 : Prop := ∀ (γ σ ν ζ φ ψ : Type) [Fintype γ] [Fintype σ] [Fintype ν] [Fintype ζ] [Fintype φ]
  [Fintype ψ] (𝒜 : UniformlyEncardCondition γ (σ ⊕ ν) ζ φ) (I : Ideal (MvPolynomial γ ℤ)) (n k e p₀ d g : ℕ) (X : FieldCharZeroCharZeroContractionData) (L : Type)
  [Field L] [Algebra X.K L] (c : γ → X.K) (t : σ ⊕ ν → L) (ϑ : L)
  (τ γ' ι : Type) [Fintype τ] [Fintype γ'] [Fintype ι] (y : τ → X.K) (c₀ : γ' → X.K) (w : ι → X.K), SizedImpl g X y c₀ w →
    n + k + e + p₀ + d + card γ + card σ + card ν + card ζ + card φ + card ψ ≤ g → BoundedDegreeCondition_2 g 𝒜 →
    (∀ j, AlgOfSize g y (c j)) → (∀ l, AlgOfSize g (algebraMap X.K L ∘ y) (t l)) → AlgOfSize g (algebraMap X.K L ∘ y) ϑ →
    0 < n → 0 < d → 𝒜.CharZeroMvPolynomialCondition_2 I → PrimeWittVectorCondition_30 𝒜 I n k e p₀ →
    finrank X.K L = d → (∀ g, c g ∈ X.κ) → AevalCondition_2 I c →
    let c' := fun g => algebraMap X.K L (c g)
    let β := fun f => evalDerivation c' t ϑ (𝒜.β f) / derivationInProof_2 c' t 𝒜.D
    evalDerivation c' t ϑ 𝒜.W = 0 → derivationInProof_2 c' t 𝒜.D ≠ 0 → (∀ f, β f ≠ 0) →
    (∀ H : MvPolynomial σ L, H.totalDegree ≤ e →
      (∀ α, ∃ q : Polynomial X.κ, q ≠ 0 ∧ (q.map X.κ.subtype).aeval (H.coeff α) = 0) →
      eval (fun l => t (.inl l)) H = 0 → H = 0) →
    ∀ κ : ψ → EtaleCoordinates X.K L d fun f i => evalDerivation c' t ϑ (𝒜.z f i) / derivationInProof_2 c' t 𝒜.D, (∀ j, (κ j).expBound β (n * k) ≠ 0) →
      (∀ j i, AlgOfSize g y ((κ j).towerImpl i)) → ∃ k' ≤ G g, ∃ S 𝒢, FormsNcardCondition (G g) y S ∧ FormsNcardCondition (G g) y 𝒢 ∧
        PrimeWittVectorCondition_43 X S 𝒢 (fun j => (κ j).mvPolynomialInProof_4 β (n * k) (n ^ 3 * k)) (fun j => (κ j).towerImpl) n k'

def NumberFieldFinrankCondition_103 : Prop := ∀ d : ℕ, ∃ C ≤ (G d : ℝ), ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
  (∀ (x : 𝓞 F) (m : ℕ), m ≠ 0 → ∃ y : 𝓞 F, (m : 𝓞 F) ∣ x - y ∧
    ht (y : F) ≤ Real.log m + C * (1 + Real.log |(discr F : ℝ)|)) ∧
  ∀ (x : (F →+* ℂ) → ℂ) (L : ℝ), 0 ≤ L → (∀ τ, x (ComplexEmbedding.conjugate τ) = star (x τ) ∧ ‖x τ‖ ≤ 1) →
    ∃ y : F, (∀ τ : F →+* ℂ, ‖τ y - x τ‖ ≤ Real.exp (-L)) ∧ ht y ≤ L + C * (1 + Real.log |(discr F : ℝ)|)

def CardNumberFieldCondition_13 : Prop := ∀ (φ ζ : Type) [Fintype φ] [Fintype ζ] (d₀ N M g : ℕ) (C : ℝ), 0 < N →
  card φ + card ζ + d₀ + N + M ≤ g → C ≤ g → ∃ C' ≤ (G g : ℝ),
  ∀ (E F : Type) [Field E] [NumberField E] [Field F] [NumberField F] [Algebra E F] (J : ℝ) (z : φ → ζ → F) (β : φ → F)
    (a : InfinitePlace F → φ) (b : FinitePlace F → φ), finrank ℚ F = d₀ →
    (∀ 𝔭 : Ideal (𝓞 E), 𝔭.IsMaximal → finrank E F ^ 2 < Ideal.absNorm 𝔭) → 1 ≤ J → Real.log |(discr F : ℝ)| ≤ C * J →
    (∀ f i, ht (z f i) ≤ C * J) → (∀ f, β f ≠ 0 ∧ ht (β f) ≤ C * J) → (∀ (w : FinitePlace F) i, w (z (b w) i) ≤ 1) →
    (∀ (w : InfinitePlace F) i, w (z (a w) i) ≤ 1) →
    ∃ (κ : Fin 3 → EtaleCoordinates E F (finrank E F) z) (b' : FinitePlace E → Fin 3),
      (∀ j, (κ j).expBound β N ≠ 0 ∧ ht (κ j).θ ≤ C' * J ∧ ∀ f, ht ((κ j).ε f) ≤ C' * J) ∧
      (∀ (v : FinitePlace E) i, v ((κ (b' v)).towerImpl i) ≤ 1) ∧ (∀ (v : InfinitePlace E) i, v ((κ 0).towerImpl i) ≤ 1) ∧
      infinitePlaceMult_2 β a b - M * Real.log |(discr F : ℝ)| - C' ≤ infinitePlaceMult_2 (fun j => (κ j).mvPolynomialInProof_4 β N M) (fun _ => 0) b'

def NumberFieldFinrankCondition_349 : Prop := ∀ d₀ : ℕ, ∃ C ≤ (G d₀ : ℝ), ∀ (E F : Type) [Field E] [NumberField E] [Field F] [NumberField F]
  [Algebra E F], finrank ℚ F = d₀ →
    (∀ (θ : F) (a : Fin (finrank E F) → E), IntermediateField.adjoin E {θ} = ⊤ →
      ∀ j, ht (a j) ≤ C * (1 + ht θ + ht (∑ i, a i • θ ^ (i : ℕ)))) ∧
    ∀ (s : Set E) (L : ℝ), 0 ≤ L → IntermediateField.adjoin ℚ s = ⊤ → (∀ y ∈ s, ht y ≤ L) →
      Real.log |(discr E : ℝ)| ≤ C * (1 + L)

def NumberFieldCardCondition_39 : Prop := ∀ (g : ℕ) (σ F : Type) [Fintype σ] [Field F] [NumberField F] (S : MvPolynomialSmallAevalIsLeftData σ)
  (c : S.γ → F) (t : σ → F), card σ ≤ g → S.CardNatAbsCondition g → S.RelativeInequalityAt c t →
  (Exceptional g (S.vEqAlgebraicIndependent c t) → ∃ (S' : MvPolynomialSmallAevalIsLeftData σ) (c' : S'.γ → F), S'.CardNatAbsCondition (G g) ∧ S'.RelativeInequalityAt c' t ∧
    Set.range c' = Set.range c ∧ (S'.T.card < S.T.card ∨ S'.T = S.T ∧ S'.U.card < S.U.card)) ∧
  ∀ r : ℝ, (MvPolynomialAevalCondition_2 g r fun i : S.T => t i) → ∃ (S' : MvPolynomialSmallAevalIsLeftData σ) (c' : S'.γ → F), S'.CardNatAbsCondition (G g) ∧ S'.RelativeInequalityAt c' t ∧
    (∀ j, ∃ j', c' j' = c j) ∧ (∀ j', (∃ j, c' j' = c j) ∨ ht (c' j') ≤ r) ∧ S'.T.card < S.T.card

def ArithmeticSubmoduleMatrixCondition_2 : Prop := ∀ G G', ClosedConditionDimCondition 2 G G' → NumberFieldCardCondition_39 G → ∀ (g₀ : ℕ) (γ τ E : Type) [Fintype γ] [Fintype τ]
  [Field E] [NumberField E] (J : ℝ) (c : γ → E) (y : τ → E), card γ + card τ ≤ g₀ → (∀ j, G' g₀ * ht (c j) ≤ J) → 0 ≤ J →
    ¬ ∀ (g g' : ℕ) (r : ℝ) (S : MvPolynomialSmallAevalIsLeftData τ) (c' : S.γ → E), g₀ ≤ g → g ≤ g' → G g' ≤ G' g₀ → 1 ≤ g' * r → S.CardNatAbsCondition g →
      S.RelativeInequalityAt c' y → (∀ j, ∃ j', c' j' = c j) → (∀ j', G g' * ht (c' j') ≤ J) →
      Exceptional (G g) (S.vEqAlgebraicIndependent c' y) ∨ MvPolynomialAevalCondition_2 (G g) (r * J) fun i : S.T => y i

def NumberFieldFinrankCondition_292 {γ σ ν ζ φ : Type} (𝒜 : UniformlyEncardCondition γ (σ ⊕ ν) ζ φ) (I : Ideal (MvPolynomial γ ℤ)) (d e B : ℕ) (δ C r ρ : ℝ)
    (good : ∀ (F : Type) [Field F] [NumberField F], Prop) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → good F →
    ∀ (J : ℝ) (c : γ → F) (t : σ ⊕ ν → F) (ϑ : F) (a : InfinitePlace F → φ) (b : FinitePlace F → φ),
      1 ≤ ρ * J → Real.log |(discr F : ℝ)| ≤ C * J → AevalCondition_2 I c → (∀ g, ht (c g) ≤ ρ * J) → (∀ l, ht (t l) ≤ C * J) →
      ht ϑ ≤ C * J → derivationInProof_2 c t 𝒜.D ≠ 0 → evalDerivation c t ϑ 𝒜.W = 0 → (∀ f, evalDerivation c t ϑ (𝒜.β f) ≠ 0) →
      (∀ (w : FinitePlace F) i, w (evalDerivation c t ϑ (𝒜.z (b w) i) / derivationInProof_2 c t 𝒜.D) ≤ 1) →
      (∀ (v : InfinitePlace F) i, v (evalDerivation c t ϑ (𝒜.z (a v) i) / derivationInProof_2 c t 𝒜.D) ≤ 1) →
      δ * J + B * Real.log |(discr F : ℝ)| ≤ infinitePlaceMult_2 (fun f => evalDerivation c t ϑ (𝒜.β f) / derivationInProof_2 c t 𝒜.D) a b →
      MvPolynomialAevalCondition_2 e (r * J) fun l => t (.inl l)

def MvPolynomialBoundedDegreeCondition_31 (g : ℕ) {γ : Type} (I : Ideal (MvPolynomial γ ℤ)) : Prop :=
  ∃ s : Set (MvPolynomial γ ℤ), (∀ f ∈ s, Bounded g f) ∧ I = Ideal.span s

def IdealMvPolynomialCondition_102 (good : ∀ (F : Type) [Field F] [NumberField F], Prop) : Prop :=
  ∀ (γ σ ν ζ φ : Type) [Fintype γ] [Fintype σ] [Fintype ν] [Fintype ζ] [Fintype φ] (𝒜 : UniformlyEncardCondition γ (σ ⊕ ν) ζ φ)
    (I : Ideal (MvPolynomial γ ℤ)) (n k e p₀ d g : ℕ) (δ C r : ℝ), 0 < n → 0 < k → 𝒜.CharZeroMvPolynomialCondition_2 I →
    PrimeWittVectorCondition_30 𝒜 I n k e p₀ → n + k + e + p₀ + d + card γ + card σ + card ν + card ζ + card φ ≤ g → BoundedDegreeCondition_2 g 𝒜 → MvPolynomialBoundedDegreeCondition_31 g I →
    1 ≤ g * δ → C ≤ g → 1 ≤ g * r → ∃ ρ : ℝ, 1 ≤ G g * ρ ∧ NumberFieldFinrankCondition_292 𝒜 I d e (n ^ 3 * k) δ C r ρ good

def LiftCondition_250 : Prop := ∀ G G', Lift G G' → DenMvPolynomialCondition_7 G → CardNumberFieldCondition G → NatDegreeCardCondition G →
  MvPolynomialBoundedDegreeCondition_2 G → NumberFieldQuotOfSizeCondition G → IdealMvPolynomialCondition_106 G' (· = 1)
def LiftCondition_239 : Prop := ∀ G G', Lift G G' → PrimeCharPCondition_120 G → MvPolynomialBoundedDegreeCondition_5 G → MvPolynomialNatDegreeCondition G →
  IdealMvPolynomialCondition_106 G (· = 1) → IdealMvPolynomialCondition_106 G' fun _ => True
def LiftCondition_242 : Prop := ∀ G G', Lift G G' → PrimeCharPCondition_120 G → ModelIdealCondition G → PrimeCharPCondition_130 G →
  ModelIdealCondition_20 G'
def LiftCondition_241 : Prop := ∀ G G', Lift G G' → SizeCalculus.ModelCondition G → SizedPolynomialCondition G → SizedModelCondition G'
def LiftCondition_248 : Prop := ∀ G G', Lift G G' → SizeCalculus.ModelCondition G → FamGenCondition_2 G → SizedModelCondition G →
  ModelIdealCondition_20 G → (IdealMvPolynomialCondition_106 G fun _ => True) → SizedCardCondition_3 G'
def LiftCondition_253 : Prop := ∀ G G', ClosedConditionDimCondition 1 G G' → NumberFieldFinrankCondition_36 G → SizeCalculus.ModelCondition G → DerivationSizedCondition G →
  PrimeCharPCondition_209 G' ∧ PrimeSubfieldCondition_42 G' ∧ FiniteDimensionalSizedCondition_2 G' ∧ FiniteDimensionalSizedCondition G' ∧ NumberFieldFinrankCondition_103 G' ∧ CardNumberFieldCondition_13 G' ∧
    NumberFieldFinrankCondition_349 G' ∧ NumberFieldCardCondition_39 G'
def LiftHeightTransferCondition_12 : Prop := ∀ G G', Lift G G' → SizeCalculus.ModelCondition G → PrimeSubfieldCondition_42 G → FiniteDimensionalSizedCondition_2 G →
  FiniteDimensionalSizedCondition G → IdealMvPolynomialCondition_117 G'
def HeightTransferLiftCondition : Prop := ArithmeticSubmoduleMatrixCondition_2 → ∀ G G', ClosedConditionDimCondition 3 G G' → SizeCalculus.ModelCondition G →
  V.EffectiveLogDerivatives.HeightTransferImpl.PolynomialCardCondition G → CharZeroMvPolynomialCondition_17 G → FamGenCondition G →
  FamGenCondition_2 G → NumberFieldQuotOfSizeCondition G → SizedCardCondition_3 G → IdealMvPolynomialCondition_117 G → FiniteDimensionalSizedCondition_2 G →
  FiniteDimensionalSizedCondition G → CardNumberFieldCondition_13 G → NumberFieldFinrankCondition_349 G → ChainLiftValidData G NumberFieldCardCondition_39 → IdealMvPolynomialCondition_102 G' ValuationEvalCondition
def LiftCondition_249 : Prop := ∀ G G', Lift G G' → IdealMvPolynomialCondition_102 G ValuationEvalCondition → IdealMvPolynomialCondition_102 G' fun _ _ _ => True

end Arithmetic.LeadInlCarrier.ArithmeticCondition_3
