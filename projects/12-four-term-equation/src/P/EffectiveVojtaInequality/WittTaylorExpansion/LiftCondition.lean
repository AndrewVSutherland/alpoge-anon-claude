module
public import P.EffectiveVojtaInequality.DegreeOneTransfer.EffectiveFormLiftCondition
public import P.EffectiveVojtaInequality.WittTaylorExpansion.HasseDerivWittVector
public import P.EffectiveVojtaInequality.WittTaylorExpansion.UnivCondition

@[expose] public section

noncomputable section
namespace Arithmetic.V.EffectiveForm.ModelProximityRelations
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials NumberField Module AbcStatement Arithmetic.V.UniformlyEncardCondition Arithmetic.V.FinitePlaceCoreTheory Arithmetic.V.WittTaylorExpansion
open Arithmetic.WittVectorMethod.Core (ModelInProof rowInProof)
open Arithmetic.WittVectorMethod.RationalPointInProof (MatrixCoeffCarrier BallEtaleSizedIteratesData)
open Arithmetic.WittVectorMethod.BlowupSubstitution (GenFrRootJacData)
open Fintype (card)
variable (G : ℕ → ℕ)

section Covers
open Polynomial

def PrimeCharPCondition_120 : Prop := ∀ N c n : ℕ, ∃ c' ≤ G (N + c + n), ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p]
  (η S : Type) [CommRing S] [Algebra K S] (x : η → WittVector p S) (g : (WittVector p S)[X]) (θ : WittVector p S)
  (u : S), g.natDegree ≤ N → (∀ k, OfEquivEquivCondition p K n x c (g.coeff k)) → g.eval θ = 0 →
    u * ((derivative g).eval θ).coeff 0 = 1 → OfEquivEquivCondition p K n x c (WittVector.teichmuller p (θ.coeff 0)) →
    OfEquivEquivCondition p K n x c (WittVector.teichmuller p u) → OfEquivEquivCondition p K n x c' θ

def PrimeCharPCondition_122 : Prop := ∀ N M n k : ℕ, 0 < n → ∃ E k' : ℕ, E + k' ≤ G (N + M + n + k) ∧ 0 < E ∧
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K]
  [CharP K p] (η ζ Ω : Type) [Field Ω] [Algebra K Ω] (x : η → WittVector p Ω) (ε : Fin N → WittVector p Ω)
  (Z : Fin N → ζ → WittVector p Ω) (a : ζ → Fin (M + 1) → η) (R : idealMvPowerSeries K fun _ : ζ => n) (y : Ω),
    (∀ i, (expBound ε i).coeff 0 ≠ 0) → (∀ j < N, ∃ l, (∏ i, (X - C (ε i))).coeff j = x l) →
    (∀ i w, ε i ^ M * Z i w = ∑ j, x (a w j) * ε i ^ (M - j)) → R ∈ submoduleDep p _ K 1 k → (∀ i, y = ev K _ (Z i) R) →
    (∑ i, expBound ε i ^ E).coeff 0 ^ p ^ (n - 1) * y ∈ submoduleInProof_17 p K n x k'

def MvPolynomialBoundedDegreeCondition_5 : Prop := ∀ N E : ℕ, ∃ τ : MvPolynomial (Fin N) ℤ, Bounded (G (N + E)) τ ∧ MvPolynomialAevalCondition_6 E τ

def MvPolynomialNatDegreeCondition : Prop := ∀ (γ σ ν ζ φ : Type) [Fintype ζ] [Fintype φ] (𝒜 : UniformlyEncardCondition γ (σ ⊕ ν) ζ φ) (M g : ℕ)
  (τ : MvPolynomial (Fin 𝒜.W.natDegree) ℤ), M + card ζ + card φ ≤ g → BoundedDegreeCondition_2 g 𝒜 → Bounded g τ →
    ∃ ℬ, BoundedDegreeCondition_2 (G g) ℬ ∧ ElimInrCondition 𝒜 M τ ℬ

def IdealMvPolynomialCondition_40 : Prop := ∀ N M n k : ℕ, 0 < n → ∃ E k' : ℕ, E + k' ≤ G (N + M + n + k) ∧ 0 < E ∧ k ≤ k' ∧
  ∀ (γ σ ν ζ φ : Type) (𝒜 : UniformlyEncardCondition γ (σ ⊕ ν) ζ φ) (I : Ideal (MvPolynomial γ ℤ)) τ ℬ, 𝒜.W.natDegree = N →
    (∀ f, (𝒜.β f).natDegree ≤ M ∧ ∀ i, (𝒜.z f i).natDegree ≤ M) → 𝒜.CharZeroMvPolynomialCondition_2 I → MvPolynomialAevalCondition_6 E τ → ElimInrCondition 𝒜 M τ ℬ →
    ∀ (p : ℕ) [Fact p.Prime] (c : γ → WittVector p (ResidueGeometry.PrimeFieldClosure p)) f Q₀, AevalCondition_2 I c → IsAlgClosedSubfieldCondition 𝒜 p n k c f Q₀ →
      ∃ R' ∈ submoduleDep p _ (ResidueGeometry.PrimeFieldClosure p) 1 k', ℬ.SubfieldWittVectorCondition p n c f Q₀ R'

def IdealMvPolynomialCondition_9 : Prop := ∀ (γ σ ν ζ φ : Type) (𝒜 : UniformlyEncardCondition γ (σ ⊕ ν) ζ φ) (I : Ideal (MvPolynomial γ ℤ))
  (M E : ℕ) τ ℬ (d e : ℕ) (δ C r ρ : ℝ), 0 < E → 𝒜.CharZeroMvPolynomialCondition_2 I → MvPolynomialAevalCondition_6 E τ → ElimInrCondition 𝒜 M τ ℬ →
    NumberFieldInfinitePlaceCondition_3 ℬ I d e δ C r ρ → NumberFieldInfinitePlaceCondition_3 𝒜 I d e δ C r ρ
end Covers

open MvPolynomial

def ModelIdealCondition : Prop := ∀ (γ Φ B : Type) [Fintype γ] [Fintype Φ] [Fintype B] (s : ℕ) (𝓜 : ModelInProof γ s Φ B)
  (I : Ideal (MvPolynomial γ ℤ)) (g : ℕ), AevalConditionIsUnitCondition 𝓜 I → AevalConditionIsUnitCondition_2 𝓜 I → CardBoundedDegreeCondition g 𝓜 → ∃ N ≤ G g,
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n t : ℕ)
    (c : γ → WittVector p K), 0 < n → AevalCondition_2 I c → ∃ ρ : Pt p Φ (idealMvPowerSeries (MatrixCoeffCarrier K n Φ) fun _ : Fin s => n),
      (∀ f, ∀ j < n, ((ρ f).coeff j).coeff 0 = 0 ∧ ∀ J, ((ρ f).coeff j).coeff J ∈ submoduleDep p _ K 1 (N * asIdealEqP p 1 J)) ∧
      ∀ (A : Type) [CommRing A] [Algebra K A] (T ε : Pt p (Fin s) A) (Θ : WittVector p A) (v : Pt p Φ A),
        IsPointInProof 𝓜 (fun g => WittVector.map (algebraMap K A) (c g)) T Θ v →
        (∀ J : ProjectiveVarietiesCondition fun _ : Fin s => n, t ≤ asIdealEqP p 1 J → ev K _ ε (monomial J 1) = 0) →
        ∃ (carrierInProof : WittVector p A) (v' : Pt p Φ A),
          IsPointInProof 𝓜 (fun g => WittVector.map (algebraMap K A) (c g)) (T + ε) carrierInProof v' ∧ ∀ f, rowInProof n (v' f) (v f *
            (1 + WittVector.map (eval₂Hom (ev K _ v).toRingHom fun x => (ε x.1.1).coeff x.1.2) (ρ f)))

def ModelIdealCondition_18 : Prop := ∀ (γ Φ B : Type) [Fintype γ] [Fintype Φ] [Fintype B] (s : ℕ) (𝓜 : ModelInProof γ s Φ B)
  (I : Ideal (MvPolynomial γ ℤ)) (g : ℕ), AevalConditionIsUnitCondition 𝓜 I → AevalConditionIsUnitCondition_2 𝓜 I → CardBoundedDegreeCondition g 𝓜 →
  ∀ n t : ℕ, 0 < n → ∃ D' ≤ G (g + n + t), ∀ (p : ℕ) [Fact p.Prime]
    (c : γ → WittVector p (ResidueGeometry.PrimeFieldClosure p)), AevalCondition_2 I c → ∀ (κ : FrameTopSideSideData Φ B s) (l E k : ℕ) Q R,
    R ∈ submoduleDep p _ _ 1 k → κ.SubfieldWittVectorCondition 𝓜 l E p n c Q R → ∀ J, asIdealEqP p 1 J ≤ t →
      ∃ R', R' ∈ submoduleDep p _ _ 1 (k + D' : ℕ) ∧ κ.SubfieldWittVectorCondition 𝓜 l (E + D') p n c (D p _ J Q) R'

def PrimeCharPCondition_130 : Prop := ∀ s n k : ℕ, 0 < n → ∃ e ≤ G (s + n + k), ∀ (p : ℕ) [Fact p.Prime], e < p →
  ∀ (K : Type) [Field K] [CharP K p] [Infinite K] (Q : MatrixCoeffCarrier K n (Fin s)), Q ≠ 0 → Q ∈ submoduleDep p _ K 1 k →
    ∃ (m : ℕ) (J : Fin m → ProjectiveVarietiesCondition fun _ : Fin s => n) (A : Fin m → MatrixCoeffCarrier K n (Fin s)) (h : MvPolynomial (Fin s) K),
      h ≠ 0 ∧ h.totalDegree ≤ e ∧ grpOver p _ K h = ∑ i, A i * D p K (J i) Q ∧
      ∀ i, asIdealEqP p 1 (J i) ≤ (2 * (s + 1) * n : ℕ) ∧ A i ∈ submoduleDep p _ K 1 e

def ModelIdealCondition_12 : Prop := ∀ (γ Φ B : Type) [Fintype γ] [Fintype Φ] [Fintype B] (s : ℕ) (𝓜 : ModelInProof γ s Φ B)
  (I : Ideal (MvPolynomial γ ℤ)) (g : ℕ), AevalConditionIsUnitCondition 𝓜 I → AevalConditionIsUnitCondition_2 𝓜 I → CardBoundedDegreeCondition g 𝓜 →
  ∀ n : ℕ, 0 < n → ∃ D' ≤ G (g + n), ∀ k a : ℕ, ∃ e ≤ G (g + n + k + a), ∀ (p : ℕ) [Fact p.Prime], e < p →
    ∀ c : γ → WittVector p (ResidueGeometry.PrimeFieldClosure p), AevalCondition_2 I c → ∀ Q₀ : MatrixCoeffCarrier (ResidueGeometry.PrimeFieldClosure p) n (Fin s), Q₀ ≠ 0 →
    Q₀ ∈ submoduleDep p _ _ 1 k → ∃ (m : ℕ) (Q A : Fin m → MatrixCoeffCarrier (ResidueGeometry.PrimeFieldClosure p) n (Fin s))
      (h : MvPolynomial (Fin s) (ResidueGeometry.PrimeFieldClosure p)), h ≠ 0 ∧ h.totalDegree ≤ e ∧ grpOver p _ _ h = ∑ i, A i * Q i ∧
      ∀ i, A i ∈ submoduleDep p _ _ 1 e ∧ ∀ (κ : FrameTopSideSideData Φ B s) (l E : ℕ) R₀, R₀ ∈ submoduleDep p _ _ 1 k → κ.SubfieldWittVectorCondition 𝓜 l E p n c Q₀ R₀ →
        ∃ R, R ∈ submoduleDep p _ _ 1 e ∧ FrameTopSideSideData.SubfieldWittVectorCondition 𝓜 { κ with N := a * κ.N } (a * l) (a * E + D') p n c (Q i) R

def ModelIdealCondition_16 : Prop := ∀ (γ Φ B : Type) [Fintype γ] [Fintype Φ] [Fintype B] (s : ℕ) (𝓜 : ModelInProof γ s Φ B)
  (g₀ : ℕ), CardBoundedDegreeCondition g₀ 𝓜 → ∃ g ρ : ℕ, g + ρ ≤ G g₀ ∧ ∀ I : Ideal (MvPolynomial γ ℤ), AevalConditionIsUnitCondition 𝓜 I →
    ∀ (Λ : Type) [CommRing Λ] (c : γ → Λ), AevalCondition_2 I c →
    ∃ (𝒜 : Type) (_ : CommRing 𝒜) (_ : Algebra Λ 𝒜) (M : GenFrRootJacData Λ 𝒜 s g ρ Φ B), RootGenCondition 𝓜 c M

def NatAbsCondition (g : ℕ) {Φ B : Type} {s : ℕ} (κ : FrameTopSideSideData Φ B s) : Prop := (∀ i, (κ.e i).natAbs ≤ g) ∧ κ.ε + κ.N ≤ g

def ModelCardCondition_2 : Prop := ∀ (γ Φ B : Type) [Fintype γ] [Fintype Φ] [Fintype B] (s : ℕ) (𝓜 : ModelInProof γ s Φ B)
  (φ : Type) [Fintype φ] (κ : φ → FrameTopSideSideData Φ B s) (l D g : ℕ), CardBoundedDegreeCondition g 𝓜 → l + D + card φ ≤ g →
  (∀ f, NatAbsCondition g (κ f)) → ∃ 𝒜 : UniformlyEncardCondition γ (Fin s ⊕ Bool) (TowerConstantsImpl Φ s) φ, BoundedDegreeCondition_2 (G g) 𝒜 ∧
    (∀ I, AevalConditionIsUnitCondition 𝓜 I → 𝒜.CharZeroMvPolynomialCondition_2 I) ∧
    (∀ (p : ℕ) [Fact p.Prime] (n : ℕ) (c : γ → WittVector p (ResidueGeometry.PrimeFieldClosure p)) (f : φ) Q R,
      (κ f).SubfieldWittVectorCondition 𝓜 l D p n c Q R → 𝒜.SubfieldWittVectorCondition p n c f Q R) ∧
    ∀ (F : Type) [Field F] (c : γ → F) (t : Fin s → F) (ϑ : F) (v : Φ → F) (u : Bool → Fˣ),
      derivationInProof_2 c t 𝓜.dl ≠ 0 → evalDerivation c t ϑ 𝓜.W = 0 → (∀ f, derivationInProof_2 c t 𝓜.dl * v f = evalDerivation c t ϑ (𝓜.el f)) →
      let x : Fin s ⊕ Bool → F := Sum.elim t fun j => u j
      derivationInProof_2 c x 𝒜.D ≠ 0 ∧ evalDerivation c x ϑ 𝒜.W = 0 ∧
        (∀ f i, evalDerivation c x ϑ (𝒜.z f i) / derivationInProof_2 c x 𝒜.D = (κ f).towerImpl 𝓜 v u i) ∧
        ∀ f, evalDerivation c x ϑ (𝒜.β f) / derivationInProof_2 c x 𝒜.D = (κ f).mvPolynomialInProof_4 𝓜 l D v u

def CardNcardCondition : Prop := ∀ (Φ B : Type) [Fintype Φ] [Fintype B] (s g : ℕ), s + card Φ + card B ≤ g →
  {κ : FrameTopSideSideData Φ B s | NatAbsCondition g κ}.Finite ∧ {κ : FrameTopSideSideData Φ B s | NatAbsCondition g κ}.ncard ≤ G g

def ModelIdealCondition_14 : Prop := ∀ (γ Φ B : Type) [Fintype γ] [Fintype Φ] [Fintype B] (s : ℕ) (𝓜 : ModelInProof γ s Φ B) (g : ℕ),
  0 < s → CardBoundedDegreeCondition g 𝓜 → ∃ D c : ℕ, D + c ≤ G g ∧ ∀ l : ℕ, ∃ n W k : ℕ, n + W + k ≤ G (g + l) ∧ 0 < n ∧
    ∀ (A : ℕ) (I : Ideal (MvPolynomial γ ℤ)), AevalConditionIsUnitCondition 𝓜 I →
      PrimeWittVectorCondition_4 𝓜 I {κ | κ.NatAbsMinCondition l c W A} l D n k (max k A)

def ModelIdealCondition_13 : Prop :=
  ∀ (γ Φ B : Type) [Fintype γ] [Fintype Φ] [Fintype B] (s : ℕ) (𝓜 : ModelInProof γ s Φ B) (I : Ideal (MvPolynomial γ ℤ))
    (n k g : ℕ) (C : ℝ), AevalConditionIsUnitCondition 𝓜 I → AevalConditionIsUnitCondition_2 𝓜 I → CardBoundedDegreeCondition g 𝓜 → 0 < n → n + k ≤ g → C ≤ g →
    ∃ e ≤ G g, ∀ (𝒞 : Set (FrameTopSideSideData Φ B s)) (l D p₀ d g' : ℕ) (C' r : ℝ), g + l + D + p₀ + d ≤ g' → C' ≤ g' →
    1 ≤ g' * r → (∀ κ ∈ 𝒞, NatAbsCondition g' κ) → PrimeWittVectorCondition_4 𝓜 I 𝒞 l D n k p₀ → ∃ ρ : ℝ, 1 ≤ G g' * ρ ∧
      ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
        ∀ (J : ℝ) (c : γ → F) (t : Fin s → F) (ϑ : F) (v : Φ → F) (u : Bool → Fˣ)
          (a : InfinitePlace F → FrameTopSideSideData Φ B s) (b : FinitePlace F → FrameTopSideSideData Φ B s),
          1 + Real.log |(discr F : ℝ)| ≤ ρ * J → AevalCondition_2 I c → (∀ g, ht (c g) ≤ ρ * J) → ht ϑ ≤ C * J →
          (∀ f, ht (v f) ≤ C * J) → (∀ j, ht (u j : F) ≤ C' * J) → derivationInProof_2 c t 𝓜.dl ≠ 0 → evalDerivation c t ϑ 𝓜.W = 0 →
          (∀ f, derivationInProof_2 c t 𝓜.dl * v f = evalDerivation c t ϑ (𝓜.el f)) →
          (∀ w, a w ∈ 𝒞 ∧ ∀ i, w ((a w).towerImpl 𝓜 v u i) ≤ 1) → (∀ w, b w ∈ 𝒞 ∧ ∀ i, w ((b w).towerImpl 𝓜 v u i) ≤ 1) →
          d * J ≤ infinitePlaceMult_2 (fun κ : FrameTopSideSideData Φ B s => κ.mvPolynomialInProof_4 𝓜 l D v u) a b → MvPolynomialAevalCondition_2 e (r * J) t

def LiftCondition_78 : Prop := ∀ G G', ClosedConditionDimCondition 1 G G' → PrimeCharPCondition_120 G'
def LiftCondition_83 : Prop := ∀ G G', Lift G G' → PrimeCharPCondition_120 G → PrimeCharPCondition_122 G'
def LiftCondition_57 : Prop := ∀ G G', ClosedConditionDimCondition 1 G G' → MvPolynomialBoundedDegreeCondition_5 G'
def LiftCondition_55 : Prop := ∀ G G', Lift G G' → MvPolynomialNatDegreeCondition G'
def LiftCondition_60 : Prop := PrimeWittVectorCondition → ∀ G G', Lift G G' → PrimeCharPCondition_122 G → IdealMvPolynomialCondition_40 G'
def LiftCondition_8 : Prop := IdealMvPolynomialCondition_9 → ∀ G G', Lift G G' → MvPolynomialBoundedDegreeCondition_5 G → MvPolynomialNatDegreeCondition G →
  IdealMvPolynomialCondition_40 G → IdealMvPolynomialCondition_22 G (· = 1) → IdealMvPolynomialCondition_22 G' fun _ => True
def LiftCondition_95 : Prop := PrimeMvPolynomialCondition → PolynomialMonicCondition_2 → ∀ G G', Lift G G' → ModelIdealCondition G'
def LiftCondition_93 : Prop := PrimeCharPCondition_8 → ∀ G G', Lift G G' → ModelIdealCondition G → ModelIdealCondition_18 G'
def LiftFacCondition : Prop := PrimeCharPCondition_8 → ∀ G G', ClosedConditionDimCondition 1 G G' → PrimeCharPCondition_130 G'
def LiftPrimeCondition_4 : Prop := ∀ G G', Lift G G' → ModelIdealCondition_18 G → PrimeCharPCondition_130 G → ModelIdealCondition_12 G'
def LiftPrimeCondition_2 : Prop := ∀ G G', Lift G G' → ModelIdealCondition_16 G'
def LiftPrimeCondition_3 : Prop := ∀ G G', Lift G G' → ModelCardCondition_2 G'
def LiftPrimeCondition : Prop := ∀ G G', Lift G G' → CardNcardCondition G'
def PrimeSubmoduleMatrixCondition : Prop := ModelIdealCondition_5 → (∀ (p : ℕ) [Fact p.Prime], WittVectorMethod.BlowupSubstitution.WittVectorCardCondition p (ResidueGeometry.PrimeFieldClosure p)) →
  ∀ G G', Lift G G' → ModelIdealCondition_16 G → ModelIdealCondition_14 G'
def LiftCondition_31 : Prop := ∀ G G', Lift G G' → ModelIdealCondition_12 G → ModelCardCondition_2 G → CardNcardCondition G →
  (IdealMvPolynomialCondition_22 G fun _ => True) → ModelIdealCondition_13 G'
def LiftCondition_197 : Prop := ModelNumberFieldCondition → ∀ G G', Lift G G' → ModelIdealCondition_14 G → ModelIdealCondition_13 G →
  ModelIdealCondition_2 G'

end Arithmetic.V.EffectiveForm.ModelProximityRelations
