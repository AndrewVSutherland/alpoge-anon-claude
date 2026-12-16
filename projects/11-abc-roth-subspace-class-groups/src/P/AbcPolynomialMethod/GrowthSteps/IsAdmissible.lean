import P.AbcPolynomialMethod.Specialization.ArithmeticCondition

section

noncomputable section
namespace ExplicitBounds.NumberFieldAbc.GrowthSteps
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial NumberField Module _root_.AbcStatement
open ArithmeticProofFramework.ResidueGeometry (PrimeFieldClosure)
open Fintype (card)

structure WittVectorData (Φ η ψ ζ : Type) where
  β : ψ → Φ × (η → ℤ)
  z : ψ → ζ → Option (Φ × (η → ℤ))

def wittVector_13 {Φ η S : Type} [Fintype η] [CommRing S] (v : Φ → S) (u : η → Sˣ)
    (μ : Φ × (η → ℤ)) : S :=
  v μ.1 * (∏ j, u j ^ μ.2 j : Sˣ)

namespace WittVectorData
variable {Φ η ψ ζ : Type} [Fintype η] (𝒞 : WittVectorData Φ η ψ ζ)

def mvPolynomialInProof_4 {S : Type} [CommRing S] (v : Φ → S) (u : η → Sˣ) (f : ψ) : S := wittVector_13 v u (𝒞.β f)

def evalIdentity_2 {S : Type} [CommRing S] (v : Φ → S) (u : η → Sˣ) (f : ψ) (i : ζ) : S :=
  (𝒞.z f i).elim 0 (wittVector_13 v u)

def CardNatAbsCondition [Fintype ψ] [Fintype ζ] (g : ℕ) : Prop := card η + card ψ + card ζ ≤ g ∧
  ∀ f j, ((𝒞.β f).2 j).natAbs ≤ g ∧ ∀ i μ, 𝒞.z f i = some μ → (μ.2 j).natAbs ≤ g

def mvPolynomialInProof_81 {S : Type} [CommRing S] (b D : ℕ) (v : Φ → S) (u : η → Sˣ) (f : ψ × Φ) : S :=
  𝒞.mvPolynomialInProof_4 v u f.1 ^ b * v f.2 ^ D

def elimEvalIdentity {S : Type} [CommRing S] (inv : Φ → Φ) (v : Φ → S) (u : η → Sˣ) (f : ψ × Φ) :
    ζ ⊕ Option Φ → S :=
  Sum.elim (𝒞.evalIdentity_2 v u f.1) fun o => o.elim 1 v * v (inv f.2)
end WittVectorData

section AtPrime
variable {γ Φ η ψ ζ : Type} [Fintype η] {s : ℕ} (𝓜 : SharpInequalityReduction.MvPolynomialPolynomialRootClsData γ s Φ Unit) (𝒞 : WittVectorData Φ
    η ψ ζ) (p : ℕ)
  [Fact p.Prime]
  (n : ℕ) (c : γ → WittVector p (PrimeFieldClosure p))

def IsPointWittVectorCondition {S : Type} [CommRing S] [Algebra (PrimeFieldClosure p) S] (T : Pt p (Fin s) S) (Θ : WittVector p S)
    (v : Pt p Φ S) :
    Prop := WittVectorMonotoneTheory.IsUnitMvPolynomialCondition_2 𝓜
        (fun g => WittVector.map (algebraMap (PrimeFieldClosure p) S) (c g)) T Θ v

def InjectiveAlgeCondition (k : ℕ) : Prop := ∀ (Ω : Type) [Field Ω] [Algebra (PrimeFieldClosure p) Ω] T Θ (v : Pt p Φ Ω),
  IsPointWittVectorCondition 𝓜 p c T Θ v → Function.Injective (ev (PrimeFieldClosure p) (fun _ : Fin s => n) T) →
    ∃ Q ∈ submoduleDep p (fun _ : Φ => n) (PrimeFieldClosure p) 1 k, ev (PrimeFieldClosure p) _ v Q ≠ 0 ∧ ∀ f,
      ∃ R ∈ submoduleDep p (fun _ : ζ => n) (PrimeFieldClosure p) 1 k,
          ∀ (Ω' : Type) [Field Ω'] [Algebra (PrimeFieldClosure p) Ω'] [Algebra Ω Ω'] [IsScalarTower (PrimeFieldClosure p) Ω Ω']
        (u : η → (WittVector p Ω')ˣ), algebraMap Ω Ω' (ev (PrimeFieldClosure p) _ v Q) =
          mvPolynomialIteratedPreimage (𝒞.mvPolynomialInProof_4 (Pt.map (algebraMap Ω Ω') v) u f) R
              (𝒞.evalIdentity_2 (Pt.map (algebraMap Ω Ω') v) u f)

def WittVectorMvPolynomialCondition (b D k : ℕ) (P : SharpInequalityReduction.ExplicitBoundsCarrier_2 (PrimeFieldClosure p) n Φ) : Prop :=
  ∀ f, ∃ R ∈ submoduleDep p (fun _ : ζ ⊕ Option Φ => n) (PrimeFieldClosure p) 1 k,
      ∀ (S : Type) [CommRing S] [Algebra (PrimeFieldClosure p) S] T Θ
    (v : Pt p Φ S) (u : η → (WittVector p S)ˣ), IsPointWittVectorCondition 𝓜 p c T Θ v →
      ev (PrimeFieldClosure p) _ v P = mvPolynomialIteratedPreimage (𝒞.mvPolynomialInProof_81 b D v u f) R (𝒞.elimEvalIdentity 𝓜.inv v u f)

def InjectiveCondition_3 (P : SharpInequalityReduction.ExplicitBoundsCarrier_2 (PrimeFieldClosure p) n Φ) : Prop :=
  ∀ (Ω : Type) [Field Ω] [Algebra (PrimeFieldClosure p) Ω] T Θ (v : Pt p Φ Ω),
  IsPointWittVectorCondition 𝓜 p c T Θ v → Function.Injective (ev (PrimeFieldClosure p) (fun _ : Fin s => n) T) →
      ev (PrimeFieldClosure p) _ v P ≠ 0

def MvPolynomialTotalDegreeCondition_25 (b D e : ℕ) : Prop :=
  ∃ (m : ℕ) (A : Fin m → SharpInequalityReduction.ExplicitBoundsCarrier_2 (PrimeFieldClosure p) n (Fin s)) (P : Fin m →
      SharpInequalityReduction.ExplicitBoundsCarrier_2 (PrimeFieldClosure p) n Φ)
    (h : MvPolynomial (Fin s) (PrimeFieldClosure p)), h ≠ 0 ∧ h.totalDegree ≤ e ∧
        (∀ i, A i ∈ submoduleDep p _ _ 1 e ∧ WittVectorMvPolynomialCondition 𝓜 𝒞 p n c b D e (P i)) ∧
    ∀ (S : Type) [CommRing S] [Algebra (PrimeFieldClosure p) S] T Θ (v : Pt p Φ S), IsPointWittVectorCondition 𝓜 p c T Θ v →
      ev (PrimeFieldClosure p) _ T (grpOver p (fun _ : Fin s => n) _ h) = ∑ i,
          ev (PrimeFieldClosure p) _ T (A i) * ev (PrimeFieldClosure p) _ v (P i)
end AtPrime

def IsAdmissibleImpl (g : ℕ) {γ Φ : Type} [Fintype γ] [Fintype Φ] {s : ℕ} (𝓜 : SharpInequalityReduction.MvPolynomialPolynomialRootClsData γ s Φ Unit)
    (I : Ideal (MvPolynomial γ ℤ)) :
    Prop := AevalConditionIsUnitCondition_3 𝓜 I ∧ AevalConditionIsUnitCondition_4 𝓜 I ∧ EffectiveFormSteps.CardArithmeticCondition g 𝓜

variable (a : ℕ) (G : ℕ → ℕ)

def ModelIsAdmissibleCondition_4 : Prop := ∀ (γ Φ : Type) [Fintype γ] [Fintype Φ] (s : ℕ) (𝓜 :
    SharpInequalityReduction.MvPolynomialPolynomialRootClsData γ s Φ Unit) I
  (n g : ℕ), IsAdmissibleImpl g 𝓜 I → 0 < n → n ≤ a → ∃ E ≤ G g,
    ∀ (p : ℕ) [Fact p.Prime] (c : γ → WittVector p (PrimeFieldClosure p)), AevalCondition_3 I c →
      ∀ P ∈ submoduleDep p
          (fun _ : Φ => n) (PrimeFieldClosure p) 1 g, ∃ A : Fin 𝓜.W.natDegree →
              SharpInequalityReduction.ExplicitBoundsCarrier_2 (PrimeFieldClosure p) n (Fin s),
          (∀ j, A j ∈ submoduleDep p _ _ 1 (G g)) ∧
              ∀ (S : Type) [CommRing S] [Algebra (PrimeFieldClosure p) S] T Θ (v : Pt p Φ S),
        IsPointWittVectorCondition 𝓜 p c T Θ v →
        (mvPolynomialInProof_13 (fun g => WittVector.map (algebraMap (PrimeFieldClosure p) S) (c g)) T 𝓜.dl).coeff
          0 ^ (E * p ^ (n - 1)) * ev (PrimeFieldClosure p) _ v P = ∑ j, ev (PrimeFieldClosure p) _ T (A j) * Θ.coeff 0 ^ (j : ℕ)

def ModelPrimeCondition_2 : Prop := ∀ (γ Φ η : Type) [Fintype η] (s : ℕ) (𝓜 : SharpInequalityReduction.MvPolynomialPolynomialRootClsData γ s Φ
    Unit) I,
  AevalConditionIsUnitCondition_3 𝓜 I → ∀ (p : ℕ) [Fact p.Prime] (n : ℕ) (c : γ → WittVector p (PrimeFieldClosure p))
    (P : SharpInequalityReduction.ExplicitBoundsCarrier_2 (PrimeFieldClosure p) n (Φ ⊕ η ⊕ η)), AevalCondition_3 I c → 0 < n → (∀ (Ω :
        Type) [Field Ω]
      [Algebra (PrimeFieldClosure p) Ω] T Θ (v : Pt p Φ Ω) (u : η → (WittVector p Ω)ˣ), IsPointWittVectorCondition 𝓜 p c T Θ v →
      Function.Injective (ev (PrimeFieldClosure p) (fun _ : Fin s => n) T) → ev (PrimeFieldClosure p) _
      (Sum.elim v (Sum.elim (fun j => u j) fun j => ((u j)⁻¹ : (WittVector p Ω)ˣ))) P = 0) →
    ∀ (S : Type) [CommRing S] [Algebra (PrimeFieldClosure p) S] T Θ (v : Pt p Φ S) (u : η → (WittVector p S)ˣ),
      IsPointWittVectorCondition 𝓜 p c T Θ v → ev (PrimeFieldClosure p) _
          (Sum.elim v (Sum.elim (fun j => u j) fun j => ((u j)⁻¹ : (WittVector p S)ˣ))) P = 0

def ModelIsAdmissibleCondition : Prop := ∀ (γ Φ : Type) [Fintype γ] [Fintype Φ] (s : ℕ) (𝓜 : SharpInequalityReduction.MvPolynomialPolynomialRootClsData γ
    s Φ Unit) I
  (n g : ℕ), IsAdmissibleImpl g 𝓜 I → 0 < n → ∀ (p : ℕ) [Fact p.Prime] (c : γ → WittVector p (PrimeFieldClosure p)),
    AevalCondition_3 I c → ∃ (m : ℕ) (Ω : Fin m → Type) (_ : ∀ i, Field (Ω i))
        (_ : ∀ i, Algebra (PrimeFieldClosure p) (Ω i)) (T : ∀ i, Pt p (Fin s) (Ω i))
      (Θ : ∀ i, WittVector p (Ω i)) (v : ∀ i, Pt p Φ (Ω i)) (Γ : Fin m → MvPolynomial Φ (PrimeFieldClosure p)),
      (∀ i, IsPointWittVectorCondition 𝓜 p c (T i) (Θ i) (v i) ∧
        Function.Injective (ev (PrimeFieldClosure p) (fun _ : Fin s => n) (T i)) ∧ (Γ i).totalDegree ≤ 2 * g ∧ ∀ j,
        aeval (fun f => (v j f).coeff 0) (Γ i) ≠ 0 ↔ i = j) ∧
      ∀ (Ω' : Type) [Field Ω'] [Algebra (PrimeFieldClosure p) Ω'] T' carrierInProof (v' : Pt p Φ Ω'),
        IsPointWittVectorCondition 𝓜 p c T' carrierInProof v' → Function.Injective (ev (PrimeFieldClosure p) (fun _ : Fin s => n) T') →
        ∃ (i : Fin m) (χ : Ω i →ₐ[PrimeFieldClosure p] Ω'), ∀ f, ∀ j < n, χ ((v i f).coeff j) = (v' f).coeff j

def ModelIsAdmissibleCondition_6 : Prop := ∀ (γ Φ η ψ ζ : Type) [Fintype γ] [Fintype Φ] [Fintype η] (s : ℕ)
    (𝓜 : SharpInequalityReduction.MvPolynomialPolynomialRootClsData γ s Φ Unit) I
  (𝒞 : WittVectorData Φ η ψ ζ) (n g k b : ℕ), IsAdmissibleImpl g 𝓜 I → 0 < n →
    ∀ (p : ℕ) [Fact p.Prime] (c : γ → WittVector p (PrimeFieldClosure p)), AevalCondition_3 I c →
      InjectiveAlgeCondition 𝓜 𝒞 p n c k → ∃ P ∈ submoduleDep p (fun _ : Φ => n) (PrimeFieldClosure p) 1 (b * k + 2 * g : ℕ),
          InjectiveCondition_3 𝓜 p n c P ∧ WittVectorMvPolynomialCondition 𝓜 𝒞 p n c b (2 * g) (b * k + 2 * g) P

def ModelIsAdmissibleCondition_7 : Prop := ∀ (γ Φ : Type) [Fintype γ] [Fintype Φ] (s : ℕ) (𝓜 : SharpInequalityReduction.MvPolynomialPolynomialRootClsData γ s Φ
    Unit) I
  (n g : ℕ), IsAdmissibleImpl g 𝓜 I → 0 < n → n ≤ a → ∀ (p : ℕ) [Fact p.Prime] (c : γ → WittVector p (PrimeFieldClosure p)),
    AevalCondition_3 I c → ∀ P ∈ submoduleDep p (fun _ : Φ => n) (PrimeFieldClosure p) 1 g, InjectiveCondition_3 𝓜 p n c P →
      ∃ N ∈ submoduleDep p (fun _ : Fin s => n) (PrimeFieldClosure p) 1 (G g),
        ∃ P' ∈ submoduleDep p (fun _ : Φ => n) (PrimeFieldClosure p) 1 (G g), N ≠ 0 ∧
          ∀ (S : Type) [CommRing S] [Algebra (PrimeFieldClosure p) S] T Θ (v : Pt p Φ S), IsPointWittVectorCondition 𝓜 p c T Θ v →
              ev (PrimeFieldClosure p) _ T N = ev (PrimeFieldClosure p) _ v P * ev (PrimeFieldClosure p) _ v P'

def ModelIsAdmissibleCondition_5 : Prop := ∀ (γ Φ : Type) [Fintype γ] [Fintype Φ] (s : ℕ) (𝓜 : SharpInequalityReduction.MvPolynomialPolynomialRootClsData
    γ s Φ Unit) I
  (n t g : ℕ), IsAdmissibleImpl g 𝓜 I → 0 < n → ∃ D' ≤ G (g + n + t),
    ∀ (p : ℕ) [Fact p.Prime] (c : γ → WittVector p (PrimeFieldClosure p)), AevalCondition_3 I c → ∃ Δ :
      (ProjectiveVarietiesCondition fun _ : Fin s => n) → SharpInequalityReduction.ExplicitBoundsCarrier_2 (PrimeFieldClosure p) n Φ →
          SharpInequalityReduction.ExplicitBoundsCarrier_2 (PrimeFieldClosure p) n Φ, ∀ J, asIdealEqP p 1 J ≤ t →
          (∀ (k : ℕ) P, P ∈ submoduleDep p _ _ 1 k → Δ J P ∈ submoduleDep p _ _ 1 (k + D' : ℕ)) ∧
      (∀ (η ψ ζ : Type) [Fintype η] [Fintype ζ] (𝒞 : WittVectorData Φ η ψ ζ) (b E k : ℕ) P,
        WittVectorMvPolynomialCondition 𝓜 𝒞 p n c b E k P → WittVectorMvPolynomialCondition 𝓜 𝒞 p n c b (E + D') (k + D') (Δ J P)) ∧
      ∀ (N : SharpInequalityReduction.ExplicitBoundsCarrier_2 (PrimeFieldClosure p) n (Fin s)) P P',
          (∀ (S : Type) [CommRing S] [Algebra (PrimeFieldClosure p) S] T Θ (v : Pt p Φ S), IsPointWittVectorCondition 𝓜 p c T Θ v →
              ev (PrimeFieldClosure p) _ T N = ev (PrimeFieldClosure p) _ v P * ev (PrimeFieldClosure p) _ v P') →
        ∀ (S : Type) [CommRing S] [Algebra (PrimeFieldClosure p) S] T Θ (v : Pt p Φ S), IsPointWittVectorCondition 𝓜 p c T Θ v →
          ev (PrimeFieldClosure p) _ T (D p _ J N) =
            ∑ q ∈ Finset.HasAntidiagonal.antidiagonal J,
                ev (PrimeFieldClosure p) _ v (Δ q.1 P) * ev (PrimeFieldClosure p) _ v (Δ q.2 P')

def ModelIsAdmissibleCondition_3 : Prop := ∀ (γ Φ η ψ ζ : Type) [Fintype γ] [Fintype Φ] [Fintype η]
    [Fintype ζ] (s : ℕ)
  (𝓜 : SharpInequalityReduction.MvPolynomialPolynomialRootClsData γ s Φ Unit) I (𝒞 : WittVectorData Φ η ψ ζ) (n g : ℕ), IsAdmissibleImpl g 𝓜 I → 0 < n → n +
      s ≤ a → ∃ D ≤
    G g, ∀ b : ℕ, ∀ (p : ℕ) [Fact p.Prime], G (g + b) < p → ∀ c : γ → WittVector p (PrimeFieldClosure p),
      AevalCondition_3 I c → InjectiveAlgeCondition 𝓜 𝒞 p n c g → MvPolynomialTotalDegreeCondition_25 𝓜 𝒞 p n c b D (G (g + b))

def ModelPrimeCondition : Prop := ∀ (γ Φ η ψ ζ : Type) [Fintype γ] [Fintype Φ] [Fintype η] [Fintype ψ]
    [Fintype ζ] (s : ℕ)
  (𝓜 : SharpInequalityReduction.MvPolynomialPolynomialRootClsData γ s Φ Unit) (𝒞 : WittVectorData Φ η ψ ζ) (b D g : ℕ),
      EffectiveFormSteps.CardArithmeticCondition g 𝓜 → 𝒞.CardNatAbsCondition g →
      b + D ≤ g →
  ∃ 𝒜 : MvPolynomialPolynomialMonicRootData γ (Fin s ⊕ η) (ζ ⊕ Option Φ) (ψ × Φ), EffectiveFormSteps.ArithmeticEffectiveFormCondition_5
      (G g) 𝒜 ∧
    (∀ I, AevalConditionIsUnitCondition_3 𝓜 I → 𝒜.IsIntegralAlgebraMapCondition I) ∧ (∀ (p : ℕ) [Fact p.Prime] (n e : ℕ)
      (c : γ → WittVector p (PrimeFieldClosure p)), MvPolynomialTotalDegreeCondition_25 𝓜 𝒞 p n c b D e → SubfieldMvPolynomialCondition 𝒜 p n e e c) ∧
    ∀ (F : Type) [Field F] (c : γ → F) (t : Fin s → F) (ϑ : F) (v : Φ → F) (u : η → Fˣ),
      WittVectorMonotoneTheory.IsUnitMvPolynomialCondition_2 𝓜 c t ϑ v → let x : Fin s ⊕ η → F := Sum.elim t fun j => u j
      mvPolynomialInProof_13 c x 𝒜.D ≠ 0 ∧ evalMvPolynomial c x ϑ 𝒜.W = 0 ∧
        (∀ f i, evalMvPolynomial c x ϑ (𝒜.z f i) / mvPolynomialInProof_13 c x 𝒜.D = 𝒞.elimEvalIdentity 𝓜.inv v u f
            i) ∧
        ∀ f, evalMvPolynomial c x ϑ (𝒜.β f) / mvPolynomialInProof_13 c x 𝒜.D = 𝒞.mvPolynomialInProof_81 b D v u f

def ModelIsAdmissibleCondition_2 : Prop := ∀ (γ Φ η ψ ζ : Type) [Fintype γ] [Fintype Φ] [Fintype η] [Fintype ψ]
    [Fintype ζ] (s : ℕ)
  (𝓜 : SharpInequalityReduction.MvPolynomialPolynomialRootClsData γ s Φ Unit) I (𝒞 : WittVectorData Φ η ψ ζ) (n g Q : ℕ), IsAdmissibleImpl g 𝓜 I → 𝒞.CardNatAbsCondition g
      →
      0 < s → 0 < n →
  (∀ (p : ℕ) [Fact p.Prime], g < p → ∀ c, AevalCondition_3 I c → InjectiveAlgeCondition 𝓜 𝒞 p n c g) →
  ∀ (F : Type) [Field F] [NumberField F], n + s + finrank ℚ F ≤ a →
      ∀ (J : ℝ) (c : γ → F) (t : Fin s → F) (ϑ : F)
    (v : Φ → F) (u : η → Fˣ) (f₀ : InfinitePlace F → ψ) (f₁ : FinitePlace F → ψ),
    (Q + 2) ^ G g * (1 + Real.log |(discr F : ℝ)|) ≤ J → (∀ j, (Q + 2) ^ G g * ht (c j) ≤ J) →
        AevalCondition_3 I c →
    WittVectorMonotoneTheory.IsUnitMvPolynomialCondition_2 𝓜 c t ϑ v → (∀ f, ht (v f) ≤ g * J) → (∀ j, ht (u j : F) ≤ g *
        J) →
    (∀ (w : InfinitePlace F) i, w (𝒞.evalIdentity_2 v u (f₀ w) i) ≤ 1) →
    (∀ (w : FinitePlace F) i, w (𝒞.evalIdentity_2 v u (f₁ w) i) ≤ 1) →
    J ≤ g * ExplicitBounds.infinitePlaceMult_2 (𝒞.mvPolynomialInProof_4 v u) f₀ f₁ → MvPolynomialTotalDegreeCondition_4 (G g) (J / (Q + 1)) t

def WittVectorCondition : Prop := ∀ a G G', MatrixTranslateIsSymmPhaseCases a G G' → PrimeCharPCondition_68 a G → ModelIsAdmissibleCondition_4 a G'
def WittVectorCondition_5 : Prop := ModelIsAdmissibleCondition → ModelPrimeCondition_2 → ModelIsAdmissibleCondition_6
def WittVectorCondition_3 : Prop := ∀ a G G', MatrixTranslateIsSymmPhaseCases a G G' → ModelIsAdmissibleCondition_4 a G → ModelIsAdmissibleCondition_7 a G'
def WittVectorCondition_4 : Prop := WittVectorMonotoneTheory.PrimeCharPCondition_52 → ∀ a G G', MatrixTranslateIsSymmPhaseCases a G G' →
    EffectiveFormSteps.ModelIdealCondition G →
    ModelIsAdmissibleCondition_5 G'
def WittVectorCondition_6 : Prop := ModelIsAdmissibleCondition_6 → ∀ a G G', MatrixTranslateIsSymmPhaseCases a G G' → ModelIsAdmissibleCondition_4 a G →
  ModelIsAdmissibleCondition_7 a G → ModelIsAdmissibleCondition_5 G → PrimeCharPCondition_28 a G → ModelIsAdmissibleCondition_3 a G'
def WittVectorCondition_2 : Prop := ∀ a G G', MatrixTranslateIsSymmPhaseCases a G G' → ModelIsAdmissibleCondition_3 a G →
  ModelPrimeCondition G → (IdealMvPolynomialCondition_23 a G fun _ => True) → ModelIsAdmissibleCondition_2 a G'

end ExplicitBounds.NumberFieldAbc.GrowthSteps
