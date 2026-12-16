module
public import P.ArithmeticVariants.ParameterDependence.ArgCondition
public import P.ArithmeticVariants.ParameterDependence.WittVectorCardCondition

@[expose] public section

noncomputable section
namespace Arithmetic.V.FinitePlaceCoreTheory
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials NumberField Module AbcStatement Height
open Arithmetic.WittVectorMethod.Core (ModelInProof)
open Arithmetic.WittVectorMethod.BlowupSubstitution (GenFrRootJacData)

structure FrameTopSideSideData (Φ B : Type) (s : ℕ) where
  frame : B
  top : Φ
  side : Bool
  e : Fin s → ℤ
  ε : ℕ
  N : ℕ

abbrev TowerConstantsImpl (Φ : Type) (s : ℕ) : Type := Option Φ ⊕ Option (Fin s) ⊕ Fin s

namespace FrameTopSideSideData
variable {γ Φ B : Type} {s : ℕ} (𝓜 : ModelInProof γ s Φ B) (κ : FrameTopSideSideData Φ B s)

def towerImpl {S : Type} [CommRing S] (v : Φ → S) (u : Bool → Sˣ) : TowerConstantsImpl Φ s → S :=
  Sum.elim (fun o => o.elim 1 v * v (𝓜.inv κ.top))
    (Sum.elim (fun o => o.elim (u κ.side : S) fun i => v (𝓜.fr κ.frame i) * (u κ.side ^ (-κ.e i) : Sˣ))
      fun i => v (𝓜.inv (𝓜.fr κ.frame i)) * (u κ.side ^ (κ.e i + κ.ε) : Sˣ))

def mvPolynomialInProof_4 (l D : ℕ) {S : Type} [CommRing S] (v : Φ → S) (u : Bool → Sˣ) : S :=
  v (𝓜.primrecGtUnpair_2 κ.frame) ^ l * v κ.top ^ D * ((u κ.side)⁻¹ ^ κ.N : Sˣ)

def NatAbsMinCondition (l c W A : ℕ) : Prop := (∀ i, (κ.e i).natAbs ≤ A) ∧
  ((κ.e = 0 ∧ κ.ε = 0 ∧ κ.N = 0) ∨ (κ.e ≠ 0 ∧ κ.ε = 0 ∧ κ.N = min (l + c + ∑ i, (κ.e i).natAbs) W) ∨
    (κ.ε = 1 ∧ κ.N = W))

def SubfieldWittVectorCondition (l D : ℕ) (p : ℕ) [Fact p.Prime] (n : ℕ) (c : γ → WittVector p (ResidueGeometry.PrimeFieldClosure p))
    (Q : idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) fun _ : Fin s => n) (R : idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) fun _ : TowerConstantsImpl Φ s => n) : Prop :=
  ∀ (S : Type) [CommRing S] [Algebra (ResidueGeometry.PrimeFieldClosure p) S] (T : Pt p (Fin s) S) (Θ : WittVector p S) (v : Pt p Φ S)
    (u : Bool → (WittVector p S)ˣ), let c' := fun g => WittVector.map (algebraMap (ResidueGeometry.PrimeFieldClosure p) S) (c g)
    IsUnit (derivationInProof_2 c' T 𝓜.dl) → evalDerivation c' T Θ 𝓜.W = 0 →
    (∀ f, derivationInProof_2 c' T 𝓜.dl * v f = evalDerivation c' T Θ (𝓜.el f)) →
    ev (ResidueGeometry.PrimeFieldClosure p) _ T Q =
      (κ.mvPolynomialInProof_4 𝓜 l D v u).coeff 0 ^ p ^ (n - 1) * ev (ResidueGeometry.PrimeFieldClosure p) _ (κ.towerImpl 𝓜 v u) R
end FrameTopSideSideData

def RootGenCondition {γ Φ B Λ 𝒜 : Type} {s g ρ : ℕ} [CommRing Λ] [CommRing 𝒜] [Algebra Λ 𝒜] (𝓜 : ModelInProof γ s Φ B) (c : γ → Λ)
    (M : GenFrRootJacData Λ 𝒜 s g ρ Φ B) : Prop :=
  M.fr = 𝓜.fr ∧ M.root = 𝓜.root ∧ (∀ β, M.existsMatrixTrace β = M.gen (𝓜.primrecGtUnpair_2 β)) ∧
    ∀ (S : Type) [CommRing S] (τ : Λ →+* S) (T : Fin s → S) (Θ : S) (v : Φ → S),
      IsUnit (derivationInProof_2 (τ ∘ c) T 𝓜.dl) → evalDerivation (τ ∘ c) T Θ 𝓜.W = 0 →
      (∀ f, derivationInProof_2 (τ ∘ c) T 𝓜.dl * v f = evalDerivation (τ ∘ c) T Θ (𝓜.el f)) →
      ∃ χ : 𝒜 →+* S, (∀ a, χ (algebraMap Λ 𝒜 a) = τ a) ∧ ∀ f, χ (M.gen f) = v f

def ModelIdealCondition_11 : Prop := ∀ (γ Φ B : Type) [Fintype Φ] [Fintype B] (s : ℕ) (𝓜 : ModelInProof γ s Φ B),
  ∃ g ρ : ℕ, ∀ I : Ideal (MvPolynomial γ ℤ), AevalConditionIsUnitCondition 𝓜 I → ∀ (Λ : Type) [CommRing Λ] (c : γ → Λ), AevalCondition_2 I c →
    ∃ (𝒜 : Type) (_ : CommRing 𝒜) (_ : Algebra Λ 𝒜) (M : GenFrRootJacData Λ 𝒜 s g ρ Φ B), RootGenCondition 𝓜 c M

def ModelIdealCondition_5 : Prop := ∀ (γ Φ B : Type) [Fintype Φ] (s : ℕ) (𝓜 : ModelInProof γ s Φ B) (I : Ideal (MvPolynomial γ ℤ)),
  AevalConditionIsUnitCondition 𝓜 I → ∀ (p : ℕ) [Fact p.Prime] (c : γ → WittVector p (ResidueGeometry.PrimeFieldClosure p)), AevalCondition_2 I c →
  ∀ (𝒜 : Type) [CommRing 𝒜] [Algebra (WittVector p (ResidueGeometry.PrimeFieldClosure p)) 𝒜] (g ρ : ℕ)
    (M : GenFrRootJacData (WittVector p (ResidueGeometry.PrimeFieldClosure p)) 𝒜 s g ρ Φ B), RootGenCondition 𝓜 c M →
  ∀ (l m D k : ℕ) (Q : idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) fun _ : Fin s => m + 1) (κ : FrameTopSideSideData Φ B s),
    M.MvPolynomialElimCondition p (ResidueGeometry.PrimeFieldClosure p) (RingHom.id _) l m (D * p ^ m) (k * p ^ m) Q κ.frame κ.e κ.ε (κ.N * p ^ m) →
    ∃ R, R ∈ submoduleDep p _ _ 1 (D + k : ℕ) ∧ κ.SubfieldWittVectorCondition 𝓜 l D p (m + 1) c Q R

def ModelTowerConstantsCondition : Prop := ∀ (γ Φ B : Type) (s : ℕ) (𝓜 : ModelInProof γ s Φ B) (φ : Type) [Fintype φ] (κ : φ → FrameTopSideSideData Φ B s)
  (l D : ℕ), ∃ 𝒜 : UniformlyEncardCondition γ (Fin s ⊕ Bool) (TowerConstantsImpl Φ s) φ,
    (∀ I, AevalConditionIsUnitCondition 𝓜 I → 𝒜.CharZeroMvPolynomialCondition_2 I) ∧
    (∀ (p : ℕ) [Fact p.Prime] (n : ℕ) (c : γ → WittVector p (ResidueGeometry.PrimeFieldClosure p)) (f : φ) Q R,
      (κ f).SubfieldWittVectorCondition 𝓜 l D p n c Q R → 𝒜.SubfieldWittVectorCondition p n c f Q R) ∧
    ∀ (F : Type) [Field F] (c : γ → F) (t : Fin s → F) (ϑ : F) (v : Φ → F) (u : Bool → Fˣ),
      derivationInProof_2 c t 𝓜.dl ≠ 0 → evalDerivation c t ϑ 𝓜.W = 0 → (∀ f, derivationInProof_2 c t 𝓜.dl * v f = evalDerivation c t ϑ (𝓜.el f)) →
      let x : Fin s ⊕ Bool → F := Sum.elim t fun j => u j
      derivationInProof_2 c x 𝒜.D ≠ 0 ∧ evalDerivation c x ϑ 𝒜.W = 0 ∧
        (∀ f i, evalDerivation c x ϑ (𝒜.z f i) / derivationInProof_2 c x 𝒜.D = (κ f).towerImpl 𝓜 v u i) ∧
        ∀ f, evalDerivation c x ϑ (𝒜.β f) / derivationInProof_2 c x 𝒜.D = (κ f).mvPolynomialInProof_4 𝓜 l D v u

def SideCondition_3 : Prop := ∀ (Φ B : Type) [Fintype Φ] [Fintype B] (s l c W A : ℕ),
  {κ : FrameTopSideSideData Φ B s | κ.NatAbsMinCondition l c W A}.Finite

def NumberFieldInfinitePlaceCondition_4 : Prop := ∀ (F : Type) [Field F] [NumberField F] (Φ : Type) [Fintype Φ] (v : Φ → F)
  (a : InfinitePlace F → Φ) (b : FinitePlace F → Φ),
  (Function.support fun w : FinitePlace F => Real.posLog (w (v (b w)))).Finite ∧
    ∑ w : InfinitePlace F, w.mult * Real.posLog (w (v (a w))) + ∑ᶠ w : FinitePlace F, Real.posLog (w (v (b w))) ≤
      ∑ f, logHeight₁ (v f)

def NumberFieldFinitePlaceCondition_10 : Prop := ∀ (F : Type) [Field F] [NumberField F] (w : FinitePlace F),
  2 ≤ Ideal.absNorm w.maximalIdeal.asIdeal ∧
    ∀ x : F, x ≠ 0 → ∃ e : ℤ, w x = (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) ^ (-e)

def NumberFieldFinitePlaceCondition_29 : Prop := ∀ (F : Type) [Field F] [NumberField F], ∃ q : FinitePlace F → ℕ,
  (∀ w, (q w).Prime ∧ q w ≤ Ideal.absNorm w.maximalIdeal.asIdeal ∧ w (q w : F) ≤ (q w : ℝ)⁻¹ ∧
    (∀ q' : ℕ, q'.Prime → q' ≠ q w → w (q' : F) = 1) ∧
    (¬ (q w : ℤ) ∣ discr F → w (q w : F) = (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ)⁻¹)) ∧
  ∀ (m : ℕ) (S : Finset (FinitePlace F)), m ≠ 0 → ∑ w ∈ S, -Real.log (w (m : F)) ≤ finrank ℚ F * Real.log m

def NumberFieldFinitePlaceCondition_2 : Prop := ∀ (F : Type) [Field F] [NumberField F] (n : FinitePlace F → ℝ) (A : ℕ), 0 < A →
  (Function.support n).Finite → (∀ w, n w = 0 ∨ Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) ≤ n w) →
  ∃ (u : ℕ) (S : Finset (FinitePlace F)), u ≠ 0 ∧ Real.log u ≤ 2 * ∑ᶠ w, n w ∧
    (∀ w ∈ S, w (u : F) < 1 ∧ n w ≤ A * -Real.log (w (u : F))) ∧
    (∀ w ∉ S, n w = 0 ∨ w (u : F) = (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ)⁻¹ ∧
      n w ≤ A * Real.log (Ideal.absNorm w.maximalIdeal.asIdeal)) ∧
    ∑ w ∈ S, -Real.log (w (u : F)) ≤ finrank ℚ F * (2 * (∑ᶠ w, n w) / A + Real.log |(discr F : ℝ)|)

def ModelAbsoluteValueCondition : Prop := ∀ (γ Φ B : Type) (s : ℕ) (𝓜 : ModelInProof γ s Φ B) (l D c W A : ℕ) (F : Type) [Field F]
  (w : AbsoluteValue F ℝ) (v : Φ → F) (u : Bool → Fˣ) (β : B) (f : Φ) (j : Bool), (∀ g, v g * v (𝓜.inv g) = 1) →
  (∀ g, w (v g) ≤ w (v f)) → w (u j : F) ≤ 1 →
  (w (u j : F) < 1 → Real.log (w (v f)) ≤ A * -Real.log (w (u j : F)) → ∃ κ : FrameTopSideSideData Φ B s, κ.NatAbsMinCondition l c W A ∧
    (∀ i, w (κ.towerImpl 𝓜 v u i) ≤ 1) ∧ Real.log (w (κ.mvPolynomialInProof_4 𝓜 l D v u)) ≤
      l * Real.log (w (v (𝓜.primrecGtUnpair_2 β))) + D * Real.log (w (v f)) + W * -Real.log (w (u j : F))) ∧
  ((∀ i, w (v (𝓜.fr β i)) = 1) → ∃ κ : FrameTopSideSideData Φ B s, κ.NatAbsMinCondition l c W A ∧ (∀ i, w (κ.towerImpl 𝓜 v u i) ≤ 1) ∧
    Real.log (w (κ.mvPolynomialInProof_4 𝓜 l D v u)) = l * Real.log (w (v (𝓜.primrecGtUnpair_2 β))) + D * Real.log (w (v f))) ∧
  (w (u j : F) < 1 → Real.log (w (v f)) ≤ A * -Real.log (w (u j : F)) →
    (∀ i, ∃ e : ℤ, w (v (𝓜.fr β i)) = w (u j : F) ^ e) → ∃ κ : FrameTopSideSideData Φ B s, κ.NatAbsMinCondition l c W A ∧
    (∀ i, w (κ.towerImpl 𝓜 v u i) ≤ 1) ∧ Real.log (w (κ.mvPolynomialInProof_4 𝓜 l D v u)) ≤
      l * (Real.log (w (v (𝓜.primrecGtUnpair_2 β))) + -Real.log (w (u j : F))) + (D + c + s) * Real.log (w (v f)))

def NumberFieldLogCondition_9 : Prop := ∀ (F : Type) [Field F] [NumberField F] (m : ℕ), m ≠ 0 →
  ht (m : F) ≤ Real.log m ∧ ht (m : F)⁻¹ ≤ Real.log m

def ModelNumberFieldCondition : Prop := ∀ (γ Φ B : Type) [Fintype Φ] [Fintype B] (s : ℕ) (𝓜 : ModelInProof γ s Φ B) (l D c W A : ℕ), 0 < A →
  ∀ (F : Type) [Field F] [NumberField F] (v : Φ → F) (a : InfinitePlace F → B) (b : FinitePlace F → B),
    (∀ g, v g * v (𝓜.inv g) = 1) →
    ∃ (u : Bool → Fˣ) (a' : InfinitePlace F → FrameTopSideSideData Φ B s) (b' : FinitePlace F → FrameTopSideSideData Φ B s),
      (∀ j, ht (u j : F) ≤ 2 * ∑ f, logHeight₁ (v f) + 1) ∧
      (∀ w, (a' w).NatAbsMinCondition l c W A ∧ ∀ i, w ((a' w).towerImpl 𝓜 v u i) ≤ 1) ∧
      (∀ w, (b' w).NatAbsMinCondition l c W A ∧ ∀ i, w ((b' w).towerImpl 𝓜 v u i) ≤ 1) ∧
      l * infinitePlaceMult (fun β => (v (𝓜.primrecGtUnpair_2 β))⁻¹) (fun β i => v (𝓜.fr β i)) a b - (D + c + s) * ∑ f, logHeight₁ (v f) -
        W * finrank ℚ F * (3 * (∑ f, logHeight₁ (v f)) / A + (1 + Real.log |(discr F : ℝ)|)) ≤
        infinitePlaceMult_2 (fun κ : FrameTopSideSideData Φ B s => κ.mvPolynomialInProof_4 𝓜 l D v u) a' b'

def SideCondition : Prop := NumberFieldFinitePlaceCondition_29 → NumberFieldFinitePlaceCondition_2

def SideCondition_2 : Prop :=
  NumberFieldInfinitePlaceCondition_4 → NumberFieldFinitePlaceCondition_10 → NumberFieldFinitePlaceCondition_2 → ModelAbsoluteValueCondition → NumberFieldLogCondition_9 → ModelNumberFieldCondition

end Arithmetic.V.FinitePlaceCoreTheory
