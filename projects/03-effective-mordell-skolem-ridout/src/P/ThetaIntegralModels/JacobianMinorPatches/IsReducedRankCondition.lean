module
public import P.ThetaIntegralModels.JacobianMinorPatches.BasisDerivationCondition

@[expose] public section

namespace Arithmetic.AbelianHeights.PDerivationLifts

open MvPolynomial

def IsPushoutLinearOrderCondition : Prop :=
  ∀ (B S R K C : Type) [CommRing B] [CommRing S] [CommRing R] [CommRing K] [Algebra B S]
    [Algebra B R] [Algebra B K] [Algebra R K] [Algebra S K] [IsScalarTower B R K]
    [IsScalarTower B S K] [Algebra.IsPushout B R S K] [Fintype C] [LinearOrder C] (g n n' : ℕ)
    (𝔞 : Ideal (MvPolynomial C R)) (x : C → Sˣ) (y : C → Kˣ) (o : C)
    (e : Module.Basis (Fin g) S Ω[S⁄B]), n < n' → x o = 1 →
    (∀ a, (y a : K) = algebraMap S K (x a)) →
    Algebra.adjoin B (Set.range (fun a => (x a : S)) ∪ Set.range fun a => (((x a)⁻¹ : Sˣ) : S))
      = ⊤ →
    (∀ c, Algebra.FormallySmooth B (subalgebraInProof_24 B x c)) →
    (∀ c a b, e.repr (KaehlerDifferential.D B S ((x a * (x c)⁻¹ : Sˣ) : S)) b ∈ subalgebraInProof_24 B x c) →
    (∀ c a, ∃ (m : ℕ) (u v : Fin m → S), (∀ i, u i ∈ subalgebraInProof_24 B x c ∧ v i ∈ subalgebraInProof_24 B x c) ∧
      e a = ∑ i, u i • KaehlerDifferential.D B S (v i)) →
    Function.Injective (algebraMap R K) → IdealMvPolynomialAevalEqZeroLinear 𝔞 y → LinearMapMulLeftCondition 𝔞 2 n →
      ∃ 𝒟 : BaseRedAlgebraMapOnFunData g n n' C B S R K, 𝒟.base = algebraMap B R ∧ 𝒟.red = algebraMap S K ∧
        𝒟.liftedAlgebraHsurj = subalgebraInProof_24 B x ∧ 𝒟.chartImpl = subalgebraInProof_24 R y ∧
        (∀ c, 𝒟.pole c = ((y c)⁻¹ : Kˣ)) ∧ 𝒟.origin = o ∧ 𝒟.coframe = e ∧
        ∀ a v, 𝒟.derivationInProof_7 a v = e.repr (KaehlerDifferential.D B S v) a

def ArithmeticAbelianHeightsCondition_249 : Prop :=
  LinearOrderIdealCondition_2 → AdjoinRangeCondition_8 → IsPushoutDerivationCondition → BasisDerivationCondition_2 →
    IsPushoutLinearOrderCondition

def DerivationAlgebraMapCondition_5 : Prop :=
  ∀ (R K R' K' C : Type) [CommRing R] [CommRing K] [CommRing R'] [CommRing K'] [Algebra R K]
    [Algebra R' K'] (g : ℕ) (D : Fin g → Derivation R K K) (D' : Derivation R' K' K')
    (φ : R →+* R') (ψ : K →+* K') (N : Fin g → R') (y : C → Kˣ),
    (∀ r, ψ (algebraMap R K r) = algebraMap R' K' (φ r)) →
    Algebra.adjoin R (Set.range (fun a => (y a : K)) ∪ Set.range fun a => (((y a)⁻¹ : Kˣ) : K))
      = ⊤ →
    (∀ c, D' (ψ (y c)) = ∑ a, N a • ψ (D a (y c))) → ∀ z, D' (ψ z) = ∑ a, N a • ψ (D a z)

def IsReducedRankCondition : Prop :=
  ∀ (g n n' r : ℕ) (ι B S R K J L : Type) [CommRing B] [CommRing S] [CommRing R] [IsReduced R]
    [CommRing K] [Algebra B S] [Algebra R K] (𝒟 : BaseRedAlgebraMapOnFunData g n n' ι B S R K) (μ : 𝒟.FuncFormFormsOnFunData J L),
    (∀ (A : Type) [Field A] (y : R →+* A), Module.rank A (Submodule.span A
      (Set.range fun z => μ.finrankEqLogHeight y (𝒟.formsInProof z))) ≤ r) →
    ∀ (z : Fin (r + 1) → 𝒟.specialisesLeLogHeight n) (γ : Fin (r + 1) → L),
      (Matrix.of fun i j => μ.form (γ i) (𝒟.formsInProof (z j))).det = 0

end Arithmetic.AbelianHeights.PDerivationLifts
