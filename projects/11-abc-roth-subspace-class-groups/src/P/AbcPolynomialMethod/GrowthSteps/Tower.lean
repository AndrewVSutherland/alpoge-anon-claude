import P.AbcPolynomialMethod.WittTaylorShifts.LogValue
import P.AbcPolynomialMethod.Specialization.RootCondition

section

noncomputable section

namespace ExplicitBounds.AbcToolkit

open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials NumberField Module _root_.AbcStatement Height

structure icc_4 (Φ B : Type) (s : ℕ) where
  frame : B
  top : Φ
  side : Bool
  e : Fin s → ℤ
  ε : ℕ
  N : ℕ

abbrev TowerConstantsImpl (Φ : Type) (s : ℕ) : Type := Option Φ ⊕ Option (Fin s) ⊕ Fin s

namespace icc_4

variable {γ Φ B : Type} {s : ℕ} (𝓜 : SharpInequalityReduction.MvPolynomialPolynomialRootClsData γ s Φ B) (κ : icc_4 Φ B s)

def towerImpl {S : Type} [CommRing S] (v : Φ → S) (u : Bool → Sˣ) : TowerConstantsImpl Φ s → S :=
  Sum.elim (fun o => o.elim 1 v * v (𝓜.inv κ.top))
    (Sum.elim (fun o => o.elim (u κ.side : S) fun i =>
        v (𝓜.fr κ.frame i) * (u κ.side ^ (-κ.e i) : Sˣ))
      fun i => v (𝓜.inv (𝓜.fr κ.frame i)) * (u κ.side ^ (κ.e i + κ.ε) : Sˣ))

def mvPolynomialInProof_4 (l D : ℕ) {S : Type} [CommRing S] (v : Φ → S) (u : Bool → Sˣ) : S :=
  v (𝓜.primrecGtUnpair_2 κ.frame) ^ l * v κ.top ^ D * ((u κ.side)⁻¹ ^ κ.N : Sˣ)

def NatAbsMinCondition (l c W A : ℕ) : Prop := (∀ i, (κ.e i).natAbs ≤ A) ∧
  ((κ.e = 0 ∧ κ.ε = 0 ∧ κ.N = 0) ∨
  (κ.e ≠ 0 ∧ κ.ε = 0 ∧ κ.N = min (l + c + ∑ i, (κ.e i).natAbs) W) ∨ (κ.ε = 1 ∧ κ.N = W))

def SubfieldWittVectorCondition (l D : ℕ) (p : ℕ) [Fact p.Prime] (n : ℕ) (c : γ → WittVector p (ResidueGeometry.PrimeFieldClosure p))
    (Q : idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) fun _ : Fin s => n) (R : idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) fun _ : TowerConstantsImpl Φ s => n) :
    Prop :=
  ∀ (S : Type) [CommRing S] [Algebra (ResidueGeometry.PrimeFieldClosure p) S] (T : Pt p (Fin s) S) (Θ : WittVector p S)
    (v : Pt p Φ S) (u : Bool → (WittVector p S)ˣ),
    let c' := fun g => WittVector.map (algebraMap (ResidueGeometry.PrimeFieldClosure p) S) (c g)
    IsUnit (mvPolynomialInProof_13 c' T 𝓜.dl) → evalMvPolynomial c' T Θ 𝓜.W = 0 →
    (∀ f, mvPolynomialInProof_13 c' T 𝓜.dl * v f = evalMvPolynomial c' T Θ (𝓜.el f)) →
    ev (ResidueGeometry.PrimeFieldClosure p) _ T Q =
      (κ.mvPolynomialInProof_4 𝓜 l D v u).coeff 0 ^ p ^ (n - 1) * ev (ResidueGeometry.PrimeFieldClosure p) _ (κ.towerImpl 𝓜 v u) R

theorem icc_19 (Φ B : Type) [Finite Φ] [Finite B] (s l c W A : ℕ) :
    {κ : icc_4 Φ B s | κ.NatAbsMinCondition l c W A}.Finite := by
  let g : icc_4 Φ B s → B × Φ × Bool × (Fin s → ℤ) × ℕ × ℕ :=
    fun κ => (κ.frame, κ.top, κ.side, κ.e, κ.ε, κ.N)
  have hg : Function.Injective g := by
    rintro ⟨_, _, _, _, _, _⟩ ⟨_, _, _, _, _, _⟩ h
    simp_all [g]
  refine Set.Finite.of_finite_image (f := g) ?_ hg.injOn
  refine (Set.finite_univ.prod <| Set.finite_univ.prod <| Set.finite_univ.prod <|
    (Set.Finite.pi' fun _ => Set.finite_Icc (-(A : ℤ)) A).prod <|
      (Set.finite_Iic 1).prod (Set.finite_Iic W)).subset ?_
  rintro _ ⟨κ, ⟨he, hk⟩, rfl⟩
  refine ⟨trivial, trivial, trivial, fun i => abs_le.mp ?_, ?_, ?_⟩
  · exact Int.abs_eq_natAbs (κ.e i) ▸ Int.ofNat_le.mpr (he i)
  · rcases hk with ⟨-, h, -⟩ | ⟨-, h, -⟩ | ⟨h, -⟩ <;> simp [g, h]
  · rcases hk with ⟨-, -, h⟩ | ⟨-, -, h⟩ | ⟨-, h⟩ <;> simp [g, h]

end icc_4

def RootGenCondition {γ Φ B Λ 𝒜 : Type} {s g ρ : ℕ} [CommRing Λ] [CommRing 𝒜] [Algebra Λ 𝒜]
    (𝓜 : SharpInequalityReduction.MvPolynomialPolynomialRootClsData γ s Φ B) (c : γ → Λ)
    (M : SharpInequalityReduction.GenFrRootJacData_2 Λ 𝒜 s g ρ Φ B) : Prop :=
  M.fr = 𝓜.fr ∧ M.root = 𝓜.root ∧ (∀ β, M.jacGen β = M.gen (𝓜.primrecGtUnpair_2 β)) ∧
    ∀ (S : Type) [CommRing S] (τ : Λ →+* S) (T : Fin s → S) (Θ : S) (v : Φ → S),
      IsUnit (mvPolynomialInProof_13 (τ ∘ c) T 𝓜.dl) → evalMvPolynomial (τ ∘ c) T Θ 𝓜.W = 0 →
      (∀ f, mvPolynomialInProof_13 (τ ∘ c) T 𝓜.dl * v f = evalMvPolynomial (τ ∘ c) T Θ (𝓜.el f)) →
      ∃ χ : 𝒜 →+* S, (∀ a, χ (algebraMap Λ 𝒜 a) = τ a) ∧ ∀ f, χ (M.gen f) = v f

def PrimeWittVectorCondition_4 {γ Φ B : Type} {s : ℕ} (𝓜 : SharpInequalityReduction.MvPolynomialPolynomialRootClsData γ s Φ B)
    (I : Ideal (MvPolynomial γ ℤ)) (𝒞 : Set (icc_4 Φ B s)) (l D n k p₀ : ℕ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], p₀ < p → ∀ c : γ → WittVector p (ResidueGeometry.PrimeFieldClosure p),
    AevalCondition_3 I c →
    ∃ Q : idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) fun _ : Fin s => n, Q ≠ 0 ∧ Q ∈ submoduleDep p _ _ 1 k ∧
      ∀ κ ∈ 𝒞, ∃ R, R ∈ submoduleDep p _ _ 1 k ∧ κ.SubfieldWittVectorCondition 𝓜 l D p n c Q R

def ModelIdealCondition_5 : Prop := ∀ (γ Φ B : Type) [Fintype Φ] (s : ℕ) (𝓜 : SharpInequalityReduction.MvPolynomialPolynomialRootClsData γ s Φ B)
  (I : Ideal (MvPolynomial γ ℤ)), AevalConditionIsUnitCondition_3 𝓜 I → ∀ (p : ℕ) [Fact p.Prime]
  (c : γ → WittVector p (ResidueGeometry.PrimeFieldClosure p)), AevalCondition_3 I c →
  ∀ (𝒜 : Type) [CommRing 𝒜] [Algebra (WittVector p (ResidueGeometry.PrimeFieldClosure p)) 𝒜] (g ρ : ℕ)
    (M : SharpInequalityReduction.GenFrRootJacData_2 (WittVector p (ResidueGeometry.PrimeFieldClosure p)) 𝒜 s g ρ Φ B), RootGenCondition 𝓜 c M →
  ∀ (l m D k : ℕ) (Q : idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) fun _ : Fin s => m + 1) (κ : icc_4 Φ B s),
    M.MvPolynomialElimCondition p (ResidueGeometry.PrimeFieldClosure p) (RingHom.id _) l m (D * p ^ m) (k * p ^ m) Q κ.frame κ.e
      κ.ε (κ.N * p ^ m) →
    ∃ R, R ∈ submoduleDep p _ _ 1 (D + k : ℕ) ∧ κ.SubfieldWittVectorCondition 𝓜 l D p (m + 1) c Q R

def ModelNumberFieldCondition : Prop := ∀ (γ Φ B : Type) [Fintype Φ] [Fintype B] (s : ℕ)
    (𝓜 : SharpInequalityReduction.MvPolynomialPolynomialRootClsData γ s Φ B) (l D c W A : ℕ),
  0 < A → ∀ (F : Type) [Field F] [NumberField F] (v : Φ → F) (a : InfinitePlace F → B)
  (b : FinitePlace F → B),
    (∀ g, v g * v (𝓜.inv g) = 1) →
    ∃ (u : Bool → Fˣ) (a' : InfinitePlace F → icc_4 Φ B s)
      (b' : FinitePlace F → icc_4 Φ B s),
      (∀ j, ht (u j : F) ≤ 2 * ∑ f, logHeight₁ (v f) + 1) ∧
      (∀ w, (a' w).NatAbsMinCondition l c W A ∧ ∀ i, w ((a' w).towerImpl 𝓜 v u i) ≤ 1) ∧
      (∀ w, (b' w).NatAbsMinCondition l c W A ∧ ∀ i, w ((b' w).towerImpl 𝓜 v u i) ≤ 1) ∧
      l * Arithmetic.V.infinitePlaceMult (fun β => (v (𝓜.primrecGtUnpair_2 β))⁻¹) (fun β i => v (𝓜.fr β i)) a b -
          (D + c + s) * ∑ f, logHeight₁ (v f) -
        W * finrank ℚ F * (3 * (∑ f, logHeight₁ (v f)) / A + (1 + Real.log |(discr F : ℝ)|)) ≤
        infinitePlaceMult_2 (fun κ : icc_4 Φ B s => κ.mvPolynomialInProof_4 𝓜 l D v u) a' b'

end ExplicitBounds.AbcToolkit
