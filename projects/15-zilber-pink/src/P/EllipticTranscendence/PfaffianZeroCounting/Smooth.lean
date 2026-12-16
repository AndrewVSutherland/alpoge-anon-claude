import Mathlib
import P.EllipticTranscendence.UnlikelyIntersections.DerivIdealSheafIteratePowLe

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ModularRelationBounds.K

open Metric Set Module

noncomputable section

structure HasDerivAtCondition (X : Type) where
  U : Set X
  G : Set (X → ℝ)

inductive addSubmonoidInProof {X : Type} (C : HasDerivAtCondition X) : ℕ → (X → ℝ) → Prop
  | const (c : ℝ) : addSubmonoidInProof C 0 (fun _ => c)
  | gen {g : X → ℝ} : g ∈ C.G → addSubmonoidInProof C 1 g
  | add {d : ℕ} {f g : X → ℝ} : addSubmonoidInProof C d f → addSubmonoidInProof C d g → addSubmonoidInProof C d (fun x => f x + g x)
  | mul {d e : ℕ} {f g : X → ℝ} : addSubmonoidInProof C d f → addSubmonoidInProof C e g → addSubmonoidInProof C (d + e) (fun x => f x * g x)
  | mono {d e : ℕ} {f : X → ℝ} : d ≤ e → addSubmonoidInProof C d f → addSubmonoidInProof C e f
  | congr {d : ℕ} {f g : X → ℝ} : (∀ x ∈ C.U, g x = f x) → addSubmonoidInProof C d f → addSubmonoidInProof C d g

section
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

def AddSubmonoidNormedAddCommGroup {X V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] (C : HasDerivAtCondition X) (d : ℕ) (F : X → V) : Prop :=
  ∀ l : V →L[ℝ] ℝ, addSubmonoidInProof C d (fun x => l (F x))
def BijectiveFderivCondition {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] (U : Set X) (F : X → V) (x : X) : Prop :=
  x ∈ U ∧ F x = 0 ∧ Function.Bijective (fderiv ℝ F x)
def NormedAddCommGroupNormedSpace_2 (C : HasDerivAtCondition X) (d b : ℕ) : Prop :=
  ∀ (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] (F : X → V),
    AddSubmonoidNormedAddCommGroup C d F → ∀ Z : Finset X, (∀ x ∈ Z, BijectiveFderivCondition C.U F x) → Z.card ≤ b
def HasDerivAtCondition.ext {X : Type} (C : HasDerivAtCondition X) (W : Type) [NormedAddCommGroup W] [NormedSpace ℝ W] : HasDerivAtCondition (X × W) :=
  ⟨C.U ×ˢ univ, {h | (∃ g ∈ C.G, h = fun p => g p.1) ∨ ∃ l : W →L[ℝ] ℝ, h = fun p => l p.2}⟩
def NormedAddCommGroupNormedSpace_4 (C : HasDerivAtCondition X) (b : ℕ → ℕ) : Prop :=
  ∀ (M : ℕ) (W : Type) [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W],
    finrank ℝ X + finrank ℝ W ≤ M → NormedAddCommGroupNormedSpace_2 (C.ext W) M (b M)
def HasDerivAtCondition.detLog {X : Type} (C : HasDerivAtCondition X) (g : X → ℝ) : HasDerivAtCondition X :=
  ⟨{x | x ∈ C.U ∧ g x ≠ 0}, insert (fun x => (g x)⁻¹) C.G⟩
def HasDerivAtCondition.countableLeIntermediateField {X : Type} (C : HasDerivAtCondition X) (r : X → ℂ) : HasDerivAtCondition X :=
  ⟨C.U, insert (fun x => (r x).re) (insert (fun x => (r x).im) C.G)⟩
def HasDerivAtCondition.inlMemInr {X Y : Type} (C : HasDerivAtCondition X) (D : HasDerivAtCondition Y) : HasDerivAtCondition (X × Y) :=
  ⟨C.U ×ˢ D.U, {h | (∃ g ∈ C.G, h = fun p => g p.1) ∨ ∃ g ∈ D.G, h = fun p => g p.2}⟩
def SmoothImpl (C : HasDerivAtCondition X) : Prop := IsOpen C.U ∧ ∀ g ∈ C.G, ContDiffOn ℝ 1 g C.U
structure SmoothSmoothBijContDiffOnData (C : HasDerivAtCondition X) (α : ℕ) (ξ : X → X →L[ℝ] X) : Prop where
  smooth : SmoothImpl C
  bij : ∀ x ∈ C.U, Function.Bijective (ξ x)
  frame : ∀ g ∈ C.G, ∀ e : X, addSubmonoidInProof C α (fun x => fderiv ℝ g x (ξ x e))
  mvPolynomialIffAeval : ∃ ρ, addSubmonoidInProof C α ρ ∧ (∀ x ∈ C.U, 0 ≤ ρ x) ∧ ∀ R : ℝ, IsCompact {x | x ∈ C.U ∧ ρ x ≤ R}
  sep : ∀ x ∈ C.U, ∀ ζ : X, ζ ≠ 0 → ∃ g ∈ C.G, fderiv ℝ g x ζ ≠ 0
structure DiffContDiffOnDifferentiableOnData (C : HasDerivAtCondition X) (α : ℕ) (ξ : X → X →L[ℝ] X) (K : ℕ) (c : X → ℂ) : Prop where
  diff : ContDiffOn ℝ 1 c C.U
  ex : ∃ (μ : X → ℂ) (A : X → X →L[ℝ] ℂ) (k : ℕ) (g : Fin k → X → ℝ), k ≤ α ∧
    DifferentiableOn ℝ μ C.U ∧ (∀ x ∈ C.U, μ x ≠ 0 ∧ ∀ ζ, fderiv ℝ c x ζ = μ x * A x ζ) ∧
    (∀ e : X, AddSubmonoidNormedAddCommGroup C α (fun x => A x (ξ x e))) ∧ (∀ i, addSubmonoidInProof C α (g i) ∧ ∀ x ∈ C.U, |g i x| ≤ K) ∧
    ∀ x ∈ C.U, ∀ ζ, |(fderiv ℝ μ x ζ / μ x).im| ≤ ∑ i, |fderiv ℝ (g i) x ζ|
end

def submoduleMatrix_9 : Prop :=
  ∀ (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X] (C : HasDerivAtCondition X),
    (SmoothImpl C → ∀ (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] (d : ℕ)
      (F : X → V), AddSubmonoidNormedAddCommGroup C d F → ContDiffOn ℝ 1 F C.U) ∧
    (∀ α ξ d f, SmoothSmoothBijContDiffOnData C α ξ → addSubmonoidInProof C d f → ∀ e, addSubmonoidInProof C (d + α) (fun x => fderiv ℝ f x (ξ x e))) ∧
    (∀ (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] (d : ℕ)
      (L : X → X →L[ℝ] V), (∀ e, AddSubmonoidNormedAddCommGroup C d (fun x => L x e)) →
      (finrank ℝ V = finrank ℝ X → ∃ J, addSubmonoidInProof C (finrank ℝ X * d) J ∧
        ∀ x, J x ≠ 0 ↔ Function.Bijective (L x)) ∧
      (finrank ℝ V + 1 = finrank ℝ X → ∃ t : X → X, AddSubmonoidNormedAddCommGroup C (finrank ℝ X * d) t ∧
        ∀ x, L x (t x) = 0 ∧ (Function.Surjective (L x) ↔ t x ≠ 0))) ∧
    (∀ d (f : X → ℂ), AddSubmonoidNormedAddCommGroup C d f ↔ addSubmonoidInProof C d (fun x => (f x).re) ∧ addSubmonoidInProof C d (fun x => (f x).im)) ∧
    (∀ d (f : X → ℝ), AddSubmonoidNormedAddCommGroup C d f ↔ addSubmonoidInProof C d f) ∧
    (∀ (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] (d e : ℕ) (L : X → X →L[ℝ] V) (t : X → X),
      (∀ v, AddSubmonoidNormedAddCommGroup C d (fun x => L x v)) → AddSubmonoidNormedAddCommGroup C e t → AddSubmonoidNormedAddCommGroup C (d + e) (fun x => L x (t x))) ∧
    ∀ d e (f g : X → ℂ), AddSubmonoidNormedAddCommGroup C d f → AddSubmonoidNormedAddCommGroup C e g → AddSubmonoidNormedAddCommGroup C (d + e) (fun x => f x * g x)
def NormedAddCommGroupNormedSpace_5 : Prop :=
  ∀ (X Y : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y] (C : HasDerivAtCondition X) (D : HasDerivAtCondition Y) (b : ℕ → ℕ),
    (∀ (φ : Y → X) (e : ℕ), 1 ≤ e → SmoothImpl C → IsOpen D.U → MapsTo φ D.U C.U → InjOn φ D.U →
      (∀ y ∈ D.U, DifferentiableAt ℝ φ y ∧ Function.Bijective (fderiv ℝ φ y)) →
      (∀ h ∈ D.G, ∃ f, addSubmonoidInProof C e f ∧ ∀ y ∈ D.U, h y = f (φ y)) → NormedAddCommGroupNormedSpace_4 C b → NormedAddCommGroupNormedSpace_4 D (fun M => b (e * M))) ∧
    (SmoothImpl C → NormedAddCommGroupNormedSpace_4 C b → NormedAddCommGroupNormedSpace_4 (C.ext Y) b) ∧
    (SmoothImpl C → NormedAddCommGroupNormedSpace_4 C b → ∀ M, finrank ℝ X ≤ M → NormedAddCommGroupNormedSpace_2 C M (b M)) ∧
    ∀ (n : ℕ) (O : Fin n → Set X), C.U ⊆ ⋃ i, O i → (∀ i, NormedAddCommGroupNormedSpace_4 ⟨C.U ∩ O i, C.G⟩ b) →
      NormedAddCommGroupNormedSpace_4 C (fun M => n * b M)
def NormedAddCommGroupNormedSpace_19 : Prop :=
  ∀ (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X] (C : HasDerivAtCondition X)
    (b : ℕ → ℕ) (e : ℕ), SmoothImpl C →
    (∀ (r : X → ℂ) (p : X × ℂ → ℂ), ContDiffOn ℝ 1 r C.U → AddSubmonoidNormedAddCommGroup (C.ext ℂ) e p →
      (∀ x ∈ C.U, p (x, r x) = 0 ∧ Function.Bijective (fderiv ℝ (fun y => p (x, y)) (r x))) →
      NormedAddCommGroupNormedSpace_4 C b → NormedAddCommGroupNormedSpace_4 (C.countableLeIntermediateField r) (fun M => b (M + e + 2))) ∧
    (∀ g, addSubmonoidInProof C e g → NormedAddCommGroupNormedSpace_4 C b → NormedAddCommGroupNormedSpace_4 (C.detLog g) (fun M => b (M + e + 3))) ∧
    ∀ (r : X → ℂ) (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
      (F : X → V), AddSubmonoidNormedAddCommGroup (C.countableLeIntermediateField r) e F →
      ∃ F' : X × ℂ → V, AddSubmonoidNormedAddCommGroup (C.ext ℂ) e F' ∧ ∀ x ∈ C.U, F x = F' (x, r x)
def NormedAddCommGroupNormedSpace_17 : Prop :=
  ∀ (X Y : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y] (C : HasDerivAtCondition X) (α : ℕ)
    (ξ : X → X →L[ℝ] X), 2 ≤ α → SmoothSmoothBijContDiffOnData C α ξ →
    (∀ e g, addSubmonoidInProof C e g → SmoothSmoothBijContDiffOnData (C.detLog g) (α + e + 2) ξ ∧
      ∀ K c, DiffContDiffOnDifferentiableOnData C α ξ K c → DiffContDiffOnDifferentiableOnData (C.detLog g) (α + e + 2) ξ K c) ∧
    SmoothSmoothBijContDiffOnData (C.ext Y) α (fun p => (ξ p.1).prodMap (ContinuousLinearMap.id ℝ Y)) ∧
    ∀ (D : HasDerivAtCondition Y) (η : Y → Y →L[ℝ] Y), SmoothSmoothBijContDiffOnData D α η →
      SmoothSmoothBijContDiffOnData (C.inlMemInr D) α (fun p => (ξ p.1).prodMap (η p.2)) ∧
      ∀ K c, DiffContDiffOnDifferentiableOnData D α η K c → DiffContDiffOnDifferentiableOnData (C.inlMemInr D) α (fun p => (ξ p.1).prodMap (η p.2)) K (fun p => c p.2)
def subgroupInProof_7 : Prop := NormedAddCommGroupNormedSpace_4 (⟨univ, ∅⟩ : HasDerivAtCondition (Fin 0 → ℂ)) (fun M => (M + 2) ^ (4 * (M + 1) ^ 2))
def Lift {X V : Type} [NormedAddCommGroup X] [NormedAddCommGroup V] [NormedSpace ℝ V] (U : Set X)
    (H : X → V) (v d : V) (a b : ℝ) (σ : ℝ → X) : Prop :=
  ContinuousOn σ (Icc a b) ∧ ∀ t ∈ Icc a b, σ t ∈ U ∧ H (σ t) = v + t • d
def IsOpenContDiffOnCondition_2 {X V : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup V]
    [NormedSpace ℝ V] (U : Set X) (H : X → V) : Prop :=
  IsOpen U ∧ ContDiffOn ℝ 1 H U ∧ ∀ x ∈ U, Function.Bijective (fderiv ℝ H x)
def NormedAddCommGroupNormedSpace_3 : Prop :=
  ∀ (X V : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] (U : Set X) (H : X → V),
    IsOpenContDiffOnCondition_2 U H →
    (∀ (a b : ℝ) (σ σ' : ℝ → X), ContinuousOn σ (Icc a b) → ContinuousOn σ' (Icc a b) →
      (∀ t ∈ Icc a b, σ t ∈ U ∧ σ' t ∈ U ∧ H (σ t) = H (σ' t)) → (∃ t ∈ Icc a b, σ t = σ' t) →
        ∀ t ∈ Icc a b, σ t = σ' t) ∧
    (∀ v d a b σ, Lift U H v d a b σ → ∀ t ∈ Ioo a b, ∃ ζ, HasDerivAt σ ζ t ∧ fderiv ℝ H (σ t) ζ = d) ∧
    ∀ CutOutInWeightContainsSpecial : Set X, IsCompact CutOutInWeightContainsSpecial → CutOutInWeightContainsSpecial ⊆ U → ∃ ε > 0, ∀ x ∈ CutOutInWeightContainsSpecial, ∃ s : V → X,
      ContinuousOn s (ball (H x) ε) ∧ s (H x) = x ∧ ∀ v ∈ ball (H x) ε, s v ∈ U ∧ H (s v) = v
def NormedAddCommGroupNormedSpace_10 : Prop :=
  ∀ (X V : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] (U : Set X) (H : X → V)
    (ρ : X → ℝ) (R₀ : ℝ) (ι : Type) [Fintype ι] (p : ι → X) (d : ι → V), IsOpenContDiffOnCondition_2 U H →
    ContDiffOn ℝ 1 ρ U → (∀ R : ℝ, IsCompact {x | x ∈ U ∧ ρ x ≤ R}) →
    (∀ i, p i ∈ U ∧ ρ (p i) ≤ R₀ ∧ d i ≠ 0) →
      ∃ R, R₀ < R ∧ R < R₀ + 1 ∧ ∀ i, ∃ (τ : ℝ) (σ : ℝ → X), 0 < τ ∧ Lift U H (H (p i)) (d i) 0 τ σ ∧
        σ 0 = p i ∧ ρ (σ τ) = R ∧ ∃ ζ, fderiv ℝ H (σ τ) ζ = d i ∧ fderiv ℝ ρ (σ τ) ζ ≠ 0
def NormedAddCommGroupNormedSpace_6 : Prop :=
  ∀ (X V : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] (C : HasDerivAtCondition X) (M b : ℕ)
    (ξ : X → X →L[ℝ] X) (F : X → V) (u : X → ℝ) (E : Finset X), SmoothSmoothBijContDiffOnData C M ξ → NormedAddCommGroupNormedSpace_2 C M b →
    AddSubmonoidNormedAddCommGroup C M F → IsOpenContDiffOnCondition_2 C.U (fun x => (F x, u x)) → (∀ x ∈ E, x ∈ C.U ∧ F x = 0) →
      ∃ (n : ℕ) (a a' : Fin n → ℝ) (σ : Fin n → ℝ → X), n ≤ b ∧
        (∀ j, Lift C.U (fun x => (F x, u x)) (0, 0) (0, 1) (a j) (a' j) (σ j)) ∧
        ∀ x ∈ E, ∃ j, ∃ t ∈ Ioo (a j) (a' j), σ j t = x
def IooHasDerivAtCondition : Prop :=
  ∀ (a b V B ε : ℝ) (G : ℕ) (κ κ' realInProof_77 : ℝ → ℂ) (Φ Φ' : ℝ → ℝ) (E : Fin G → Finset ℝ), 0 < ε → 0 ≤ V →
    0 ≤ B → (∀ t ∈ Ioo a b, HasDerivAt κ (κ' t) t ∧ HasDerivAt κ' (realInProof_77 t) t ∧ κ' t ≠ 0 ∧
      HasDerivAt Φ (Φ' t) t ∧ |(realInProof_77 t / κ' t).im| ≤ Φ' t ∧ |Φ t| ≤ V ∧ ‖κ t‖ ≤ B) →
    (∀ g, ∀ t ∈ E g, t ∈ Ioo a b ∧ (κ t * Complex.exp (-((g : ℝ) / G : ℝ) * Complex.I)).im = 0) →
    (∀ g, ∀ t ∈ E g, ∀ t' ∈ E g, t < t' → ∃ s ∈ Icc t t', ε ≤ ‖κ s - κ t‖) →
      (∑ g, ((E g).card : ℝ)) ≤ (16 * V + 4) * (2 * G + 16 * B / ε + 8)
def NormedAddCommGroupNormedSpace_11 : Prop :=
  ∀ (X V : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] (C : HasDerivAtCondition X) (M K : ℕ) (b : ℕ → ℕ)
    (ξ : X → X →L[ℝ] X) (c : X → ℂ) (F : X → V) (Z : Finset X), 10 ≤ M → 1 ≤ K → finrank ℝ X ≤ M →
    Monotone b → NormedAddCommGroupNormedSpace_4 C b → SmoothSmoothBijContDiffOnData C M ξ → DiffContDiffOnDifferentiableOnData C M ξ K c → AddSubmonoidNormedAddCommGroup C M F →
    (∀ x ∈ Z, BijectiveFderivCondition C.U (fun y => (F y, c y)) x) → Z.card ≤ K * M ^ 4 * b (M ^ 10)
def NormedAddCommGroupNormedSpace_8 : Prop :=
  ∀ (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X] (C : HasDerivAtCondition X) (D : HasDerivAtCondition ℂ)
    (K : ℕ) (b : ℕ → ℕ) (ξ : X → X →L[ℝ] X) (η : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ) (r : ℂ → ℂ)
    (g : ℂ × ℂ → ℝ) (c : ℂ × ℂ → ℂ), 1 ≤ K → Monotone b → SmoothSmoothBijContDiffOnData C 30 ξ → SmoothImpl D →
    ContDiffOn ℝ 1 r D.U → addSubmonoidInProof (D.ext ℂ) 2 g →
    SmoothSmoothBijContDiffOnData ⟨{p | p.1 ∈ D.U ∧ 0 < g p}, ((D.ext ℂ).detLog g).G⟩ 30 η →
    DiffContDiffOnDifferentiableOnData ⟨{p | p.1 ∈ D.U ∧ 0 < g p}, ((D.ext ℂ).detLog g).G⟩ 30 η K c →
    (∀ z ∈ D.U, 0 < g (z, r z) ∧ c (z, r z) = 0 ∧
      Function.Bijective (fderiv ℝ (fun y => c (z, y)) (r z))) →
    NormedAddCommGroupNormedSpace_4 (C.inlMemInr D) b → NormedAddCommGroupNormedSpace_4 (C.inlMemInr (D.countableLeIntermediateField r)) (fun M => K * (M + 30) ^ 4 * b ((M + 30) ^ 11))
def Base (D : HasDerivAtCondition ℂ) (n : ℕ) : Prop :=
  ∀ (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X] (C : HasDerivAtCondition X) (b : ℕ → ℕ),
    SmoothImpl C → Monotone b → NormedAddCommGroupNormedSpace_4 C b → NormedAddCommGroupNormedSpace_4 (C.inlMemInr D) (fun M => b (M + n))
def NormedAddCommGroupNormedSpace_14 : Prop :=
  (∀ (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X] (C : HasDerivAtCondition X) (α : ℕ)
    (ξ : X → X →L[ℝ] X),
    (∀ α', α ≤ α' → SmoothSmoothBijContDiffOnData C α ξ → SmoothSmoothBijContDiffOnData C α' ξ) ∧
    (∀ r : X → ℂ, SmoothSmoothBijContDiffOnData C α ξ → ContDiffOn ℝ 1 r C.U →
      (∀ e, AddSubmonoidNormedAddCommGroup (C.countableLeIntermediateField r) α (fun x => fderiv ℝ r x (ξ x e))) → SmoothSmoothBijContDiffOnData (C.countableLeIntermediateField r) α ξ) ∧
    ∀ e g, SmoothImpl C → addSubmonoidInProof C e g → SmoothSmoothBijContDiffOnData (C.detLog g) α ξ → SmoothSmoothBijContDiffOnData ⟨{x | x ∈ C.U ∧ 0 < g x}, (C.detLog g).G⟩ α ξ) ∧
  (∀ (U : Set ℂ) (x : ℂ → ℂ), IsOpen U → DifferentiableOn ℂ x U → InjOn x U → (∀ z ∈ U, deriv x z ≠ 0) →
    Base ⟨U, {fun z => (x z).re, fun z => (x z).im}⟩ 0) ∧
  ∀ (D : HasDerivAtCondition ℂ) (n e : ℕ), SmoothImpl D → Base D n →
    (∀ n', n ≤ n' → Base D n') ∧
    (∀ (r : ℂ → ℂ) (p : ℂ × ℂ → ℂ), ContDiffOn ℝ 1 r D.U → AddSubmonoidNormedAddCommGroup (D.ext ℂ) e p →
      (∀ z ∈ D.U, p (z, r z) = 0 ∧ ∃ w ≠ 0, HasDerivAt (fun y => p (z, y)) w (r z)) →
      Base (D.countableLeIntermediateField r) (n + e + 2)) ∧
    ∀ g, addSubmonoidInProof D e g → (∀ z ∈ D.U, g z ≠ 0) → Base ⟨D.U, insert (fun z => (g z)⁻¹) D.G⟩ (n + e + 3)

def ePImpl (z : ℂ) : ℂ := EisensteinSeries.E2 (UpperHalfPlane.ofComplex z)
def eQImpl (z : ℂ) : ℂ := ModularForm.E₄ (UpperHalfPlane.ofComplex z)
def eRImpl (z : ℂ) : ℂ := ModularForm.E₆ (UpperHalfPlane.ofComplex z)
def modularFormEta (z : ℂ) : ℂ := ModularForm.eta z ^ 4
def univIdentity_2 (z : ℂ) : ℂ := eQImpl z / modularFormEta z ^ 2
def continuousLinearMapInProof (z : ℂ) : ℂ := eRImpl z / modularFormEta z ^ 3
def rangeInclusion (z : ℂ) : ℂ := ePImpl z / modularFormEta z
def continuousLinearMapUnivIdentity : ℂ := 2 * Real.pi * Complex.I
def continuousLinearMapUnivIdentity_2 (z : ℂ) : ℂ →L[ℝ] ℂ := ContinuousLinearMap.mul ℝ ℂ (continuousLinearMapUnivIdentity * modularFormEta z)⁻¹
def J0Impl : Prop :=
  (∀ z ∈ JInvariantUnlikelyIntersections.HsInProof, modularFormEta z ≠ 0 ∧ modularFormEta z ^ 6 = modularFormDiscriminant_2 z ∧ univIdentity_2 z ^ 3 - continuousLinearMapInProof z ^ 2 = 1728 ∧ JInvariantUnlikelyIntersections.upperHalfPlaneOfComplex z = univIdentity_2 z ^ 3 ∧
    HasDerivAt modularFormEta (continuousLinearMapUnivIdentity * modularFormEta z * (modularFormEta z * rangeInclusion z / 6)) z ∧ HasDerivAt univIdentity_2 (continuousLinearMapUnivIdentity * modularFormEta z * (-continuousLinearMapInProof z / 3)) z ∧
    HasDerivAt continuousLinearMapInProof (continuousLinearMapUnivIdentity * modularFormEta z * (-univIdentity_2 z ^ 2 / 2)) z ∧
    HasDerivAt rangeInclusion (continuousLinearMapUnivIdentity * modularFormEta z * (-(rangeInclusion z ^ 2 + univIdentity_2 z) / 12)) z ∧
    HasDerivAt ePImpl (continuousLinearMapUnivIdentity * (ePImpl z ^ 2 - eQImpl z) / 12) z ∧ HasDerivAt eQImpl (continuousLinearMapUnivIdentity * (ePImpl z * eQImpl z - eRImpl z) / 3) z ∧
    HasDerivAt eRImpl (continuousLinearMapUnivIdentity * (ePImpl z * eRImpl z - eQImpl z ^ 2) / 2) z) ∧
  ∀ z : ℂ, 7 / 10 ≤ z.im → ‖ePImpl z - 1‖ ≤ 120 * ‖JInvariantUnlikelyIntersections.eeImpl z‖ ∧ ‖eQImpl z - 1‖ ≤ 1200 * ‖JInvariantUnlikelyIntersections.eeImpl z‖ ∧
    ‖eRImpl z - 1‖ ≤ 2520 * ‖JInvariantUnlikelyIntersections.eeImpl z‖ ∧ ‖modularFormEta z / JInvariantUnlikelyIntersections.eeImpl (z / 6) - 1‖ ≤ 10 * ‖JInvariantUnlikelyIntersections.eeImpl z‖
structure idealInProof_3 (D : HasDerivAtCondition ℂ) : Prop where
  sub : D.U ⊆ JInvariantUnlikelyIntersections.HsInProof
  base : Base D 100
  nice : SmoothSmoothBijContDiffOnData D 10 continuousLinearMapUnivIdentity_2
  p2 : AddSubmonoidNormedAddCommGroup D 1 univIdentity_2
  p3Impl : AddSubmonoidNormedAddCommGroup D 1 continuousLinearMapInProof
  ex : ∃ (y0Impl lam mvPolynomialInProof_1020 : ℂ → ℂ) (a : ℂ) (g : Fin 3 → ℂ → ℝ), AddSubmonoidNormedAddCommGroup D 2 y0Impl ∧ AddSubmonoidNormedAddCommGroup D 2 lam ∧ AddSubmonoidNormedAddCommGroup D 2 mvPolynomialInProof_1020 ∧
    DifferentiableOn ℂ y0Impl D.U ∧ DifferentiableOn ℂ lam D.U ∧ (∀ i, addSubmonoidInProof D 2 (g i)) ∧
    ∀ z ∈ D.U, lam z * mvPolynomialInProof_1020 z = 1 ∧ ‖(rangeInclusion z - y0Impl z) * mvPolynomialInProof_1020 z‖ < 1 ∧ (∀ i, |g i z| ≤ 1) ∧
      ‖(z - a) * modularFormEta z * lam z‖ ≤ 1 / 4 ∧ ∀ e : ℂ, |(continuousLinearMapUnivIdentity * ePImpl z / 6 * e).im| +
        4 * (‖deriv (fun w => (w - a) * modularFormEta w * lam w) z‖ +
          ‖deriv (fun w => (w - a) * modularFormEta w * (rangeInclusion w - y0Impl w)) z‖) * ‖e‖ ≤ ∑ i, |fderiv ℝ (g i) z e|
def LamAlgebraicNumbersCondition : Prop :=
  ∀ D : HasDerivAtCondition ℂ, idealInProof_3 D → ∃ D' : HasDerivAtCondition ℂ, D'.U = D.U ∧ SmoothSmoothBijContDiffOnData D' 30 continuousLinearMapUnivIdentity_2 ∧ AddSubmonoidNormedAddCommGroup D' 6 id ∧ AddSubmonoidNormedAddCommGroup D' 6 ePImpl ∧
    AddSubmonoidNormedAddCommGroup D' 6 eQImpl ∧ AddSubmonoidNormedAddCommGroup D' 6 eRImpl ∧ AddSubmonoidNormedAddCommGroup D' 6 (fun z => (modularFormDiscriminant_2 z)⁻¹) ∧
    ∀ (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X] (C : HasDerivAtCondition X)
      (ξ : X → X →L[ℝ] X) (b : ℕ → ℕ), Monotone b → SmoothSmoothBijContDiffOnData C 30 ξ → NormedAddCommGroupNormedSpace_4 C b →
        NormedAddCommGroupNormedSpace_4 (C.inlMemInr D') (fun M => (M + 100) ^ 2000 * b ((M + 100) ^ 2000))
def NumberFieldIsCMCondition : Prop :=
  ∀ z₀ : ℂ, 3 / 4 ≤ z₀.im → z₀.im ≤ 20 → ∃ D, idealInProof_3 D ∧ ball z₀ (1 / 10 ^ 224) ⊆ D.U
def IdealCondition : Prop := ∀ a : ℝ, ∃ D, idealInProof_3 D ∧ {z : ℂ | |z.re - a| ≤ 1 / 8 ∧ 20 ≤ z.im} ⊆ D.U
def contDiffOnInProof_3 (N : ℕ) : HasDerivAtCondition (Fin N → ℂ) :=
  ⟨{z | ∀ i, |(z i).re| < 1 ∧ 3 / 4 < (z i).im},
    {h | ∃ i, ∃ f ∈ ({id, ePImpl, eQImpl, eRImpl, fun z => (modularFormDiscriminant_2 z)⁻¹} : Set (ℂ → ℂ)),
      (h = fun z => (f (z i)).re) ∨ h = fun z => (f (z i)).im}⟩
def ContDiffOnCondition_2 : Prop := ∀ N, NormedAddCommGroupNormedSpace_4 (contDiffOnInProof_3 N) (fun M => iteratedTower 6 (M + 16))

end

end ModularRelationBounds.K
