module
public import Mathlib.RingTheory.Kaehler.Basic
public import Mathlib.FieldTheory.TranscendentalSeparable
public import Mathlib.RingTheory.WittVector.Basic
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.FieldTheory.Perfect

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

open MvPolynomial

section Field

variable (k : Type) {K : Type} [Field k] [Field K] [Algebra k K]

def IsTranscendenceBasisIsSeparable {ι : Type} (x : ι → K) : Prop :=
  IsTranscendenceBasis k x ∧ Algebra.IsSeparable (IntermediateField.adjoin k (Set.range x)) K


def arithmeticAbelianHeights_223 {R : Type} [CommRing R] (p : ℕ) {g : ℕ} (x : Fin g → R)
    (c : (Fin g → Fin p) → R) : R :=
  ∑ a, c a ^ p * ∏ j, x j ^ (a j : ℕ)

variable (p : ℕ) (K)

structure MapExactKaehlerDifferentialWittData (C : Ω[K⁄k] →+ Ω[K⁄k]) : Prop where
  smoothCurveIdentity_2 : ∀ (f : K) (ω : Ω[K⁄k]), C (f ^ p • ω) = f • C ω
  map_exact : ∀ f : K, C (KaehlerDifferential.D k K f) = 0
  wittVector_103 : ∀ f : K,
    C (f ^ (p - 1) • KaehlerDifferential.D k K f) = KaehlerDifferential.D k K f

end Field

section ExpSymSubmoduleValuationSubringData

variable (p : ℕ) [Fact p.Prime] (k : Type) [CommRing k] (σ : Type)

def wittVectorMvPolynomial_16 (j : σ) : WittVector p (MvPolynomial (σ × Fin 2) k) :=
  WittVector.mk p fun n => if n = 0 then X (j, 0) else if n = 1 then X (j, 1) else 0

variable {σ}

def mvPolynomialInProof_558 (F : MvPolynomial σ (WittVector p k)) (n : ℕ) : MvPolynomial (σ × Fin 2) k :=
  (eval₂ (WittVector.map (C : k →+* MvPolynomial (σ × Fin 2) k)) (wittVectorMvPolynomial_16 p k σ) F).coeff n

def mvPolynomialInProof_608 (j : σ) (P : MvPolynomial (σ × Fin 2) k) : MvPolynomial (σ × Fin 2) k :=
  pderiv (j, 0) P - X (j, 0) ^ (p - 1) * pderiv (j, 1) P

def depthInProof_2 (P : MvPolynomial σ k) : MvPolynomial (σ × Fin 2) k :=
  rename (fun j => (j, (0 : Fin 2))) P

def mvPolynomialValuation (F : MvPolynomial σ (WittVector p k)) : MvPolynomial σ k :=
  map (WittVector.constantCoeff : WittVector p k →+* k) F

end ExpSymSubmoduleValuationSubringData


section Module

variable (p : ℕ) [Fact p.Prime] (k : Type) {K σ κ : Type} [Field k] [Field K] [Algebra k K]

def arithmeticAbelianHeights_241 (ξ : σ → K) : σ × Fin 2 → K := fun v => if v.2 = 0 then ξ v.1 else 0

def wittVectorMvPolynomial_4 (ξ : σ → K) (F : MvPolynomial σ (WittVector p k)) : K × (σ → K) :=
  (aeval (arithmeticAbelianHeights_241 ξ) (mvPolynomialInProof_558 p k F 1),
    fun j => aeval (arithmeticAbelianHeights_241 ξ) (pderiv (j, 1) (mvPolynomialInProof_558 p k F 1)))

def submoduleInProof_626 (ξ : σ → K) (G : κ → MvPolynomial σ (WittVector p k)) :
    Submodule K (K × (σ → K)) :=
  Submodule.span K (Set.range fun i => wittVectorMvPolynomial_4 p k ξ (G i))

abbrev SubmoduleCarrier_4 (ξ : σ → K) (G : κ → MvPolynomial σ (WittVector p k)) : Type :=
  (K × (σ → K)) ⧸ submoduleInProof_626 p k ξ G

def submoduleCarrier_4 (ξ : σ → K) (G : κ → MvPolynomial σ (WittVector p k)) :
    K →ₗ[K] SubmoduleCarrier_4 p k ξ G :=
  (submoduleInProof_626 p k ξ G).mkQ ∘ₗ LinearMap.inl K K (σ → K)

def submoduleCarrier_2 (ξ : σ → K) (G : κ → MvPolynomial σ (WittVector p k))
    (F : MvPolynomial σ (WittVector p k)) : SubmoduleCarrier_4 p k ξ G :=
  Submodule.Quotient.mk (wittVectorMvPolynomial_4 p k ξ F)

abbrev SubmoduleLinearMapCarrier (ξ : σ → K) (G : κ → MvPolynomial σ (WittVector p k)) : Type :=
  (σ → K) ⧸ (submoduleInProof_626 p k ξ G).map (LinearMap.snd K K (σ → K))

def submoduleCarrier_5 (ξ : σ → K) (G : κ → MvPolynomial σ (WittVector p k)) :
    SubmoduleCarrier_4 p k ξ G →ₗ[K] SubmoduleLinearMapCarrier p k ξ G :=
  Submodule.mapQ _ _ (LinearMap.snd K K (σ → K)) (Submodule.le_comap_map _ _)

def elimFderiv (ξ : σ → K) (F : MvPolynomial σ (WittVector p k)) : σ → K :=
  fun j => aeval ξ (pderiv j (mvPolynomialValuation p k F))

def subalgebraMetric (ξ : σ → K) (F : MvPolynomial σ (WittVector p k)) : K :=
  aeval ξ (mvPolynomialValuation p k F)

structure MvPolynomialWittVectorIntermediate [Fintype σ] (ξ : σ → K) (G : κ → MvPolynomial σ (WittVector p k)) :
    Prop where
  adjoinEqTop_2 : IntermediateField.adjoin k (Set.range ξ) = ⊤
  evalEqZero_6 : ∀ i, subalgebraMetric p k ξ (G i) = 0
  independent : LinearIndependent K fun i => elimFderiv p k ξ (G i)
  relations : ∀ b : σ → K, ∑ j, b j • KaehlerDifferential.D k K (ξ j) = 0 ↔
    b ∈ Submodule.span K (Set.range fun i => elimFderiv p k ξ (G i))

variable [Fintype σ]

def kaehlerDifferential (ξ : σ → K) (v : K × (σ → K)) : Ω[K⁄k] × (σ → Ω[K⁄k]) :=
  (KaehlerDifferential.D k K v.1 - ∑ j, (v.2 j * ξ j ^ (p - 1)) • KaehlerDifferential.D k K (ξ j),
    fun j => KaehlerDifferential.D k K (v.2 j))

end Module

end Arithmetic.AbelianHeights
