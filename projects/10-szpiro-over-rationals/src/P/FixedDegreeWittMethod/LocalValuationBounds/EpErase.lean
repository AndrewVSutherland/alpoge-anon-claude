module
public import P.FixedDegreeWittMethod.CharacteristicPElimination.ClsArg
public import P.EffectiveVojtaInequality.WittTaylorExpansion.HasseDerivWittVector

@[expose] public section

open scoped BigOperators
noncomputable section
namespace Arithmetic.WittVectorMethod.Loc
open Polynomial ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials Arithmetic.WittVectorMethod.Core

def MonicNatDegreeCondition_8 : Prop :=
  ∀ (B : Type) [CommRing B] (m a : B[X]), m.Monic → ∃ (t : B) (g : B[X]), g.natDegree ≤ m.natDegree ∧
    (∀ (R : Type) [CommRing R] [IsDomain R] (χ : B →+* R) (ι : Type) [Fintype ι] (ρ : ι → R),
      Function.Injective ρ → m.map χ = ∏ i, (X - C (ρ i)) →
      χ t = ∑ i, a.eval₂ χ (ρ i) ∧ g.map χ = ∏ i, (X - C (a.eval₂ χ (ρ i)))) ∧
    ∀ (R : Type) [CommRing R] (χ : B →+* R), IsUnit (χ (g.coeff 0)) → IsCoprime (m.map χ) (a.map χ)

structure MatrixInProof (R η ζ A : Type) (E : ζ → Type) where
  s : ∀ i, A → E i
  polynomialMvPolynomial : ∀ i, E i → R
  ep' : ∀ i, E i → R
  z : ∀ i, E i → R
  epImpl : A → R
  be : A → R
  aLePow : A → R
  y : η → A → R
  ia : ζ → A → R
  ib : ζ → A → R
  vp : R
  β : R
  normedFieldEqNorm : R

namespace MatrixInProof
variable {R η ζ A : Type} {E : ζ → Type} [CommRing R] [Fintype η] [Fintype ζ] [Fintype A]
  [∀ i, Fintype (E i)] [∀ i, DecidableEq (E i)] (T : MatrixInProof R η ζ A E)

def g' (i : ζ) (σ : E i) : R := ∏ σ' ∈ Finset.univ.erase σ, (T.polynomialMvPolynomial i σ - T.polynomialMvPolynomial i σ')

def zeroLocusNeEval (i : ζ) (a : E i → R) : R[X] := ∑ σ, C (a σ) * ∏ σ' ∈ Finset.univ.erase σ, (X - C (T.polynomialMvPolynomial i σ'))

def matrixInProof_43 : Fin 3 ⊕ η ⊕ Fin 3 × ζ → A → R := fun j a => T.epImpl a *
  j.elim ![1, T.vp, T.aLePow a] (Sum.elim (T.y · a) fun v => ![T.polynomialMvPolynomial v.2 (T.s v.2 a), T.ia v.2 a, T.ib v.2 a] v.1)

def SubringLamCondition (k₁ k₂ : ℕ) : Prop :=
  (∀ i a, T.ia i a * T.g' i (T.s i a) = T.vp ∧ T.ib i a * (T.ep' i (T.s i a) * T.g' i (T.s i a)) = T.vp) ∧
    (∀ a, T.aLePow a * T.β * T.vp ^ (k₁ + 1) = T.be a) ∧ T.normedFieldEqNorm * ∑ a, T.epImpl a ^ k₂ = T.vp

def formsImpl : Set R :=
  {t | t = T.normedFieldEqNorm ∨
    (∃ i k, t = (∏ σ, (X - C (T.polynomialMvPolynomial i σ))).coeff k ∨ t = (T.zeroLocusNeEval i (T.ep' i)).coeff k ∨
      t = (T.zeroLocusNeEval i (T.ep' i * T.z i)).coeff k) ∨
    (∃ j k, t = (∏ a, (X - C (T.matrixInProof_43 j a))).coeff k) ∨
    ∃ μ : Fin 3 ⊕ η ⊕ Fin 3 × ζ → ℕ, (∀ j, μ j < Fintype.card A) ∧ t = ∑ a, ∏ j, T.matrixInProof_43 j a ^ μ j}
end MatrixInProof

def UnivEraseCondition : Prop :=
  ∀ (R ι : Type) [CommRing R] [Fintype ι] [DecidableEq ι] (θ a : ι → R) (i : ι),
    (∑ σ, C (a σ) * ∏ σ' ∈ Finset.univ.erase σ, (X - C (θ σ'))).eval (θ i) =
      a i * ∏ σ' ∈ Finset.univ.erase i, (θ i - θ σ')

def SubmoduleMonotoneCondition : Prop :=
  ∀ (K S : Type) [Field K] [CommRing S] [Algebra K S] (FInProof : ℕ → Submodule K S) (η ι : Type) [Fintype η] [Fintype ι]
    (y : η → ι → S), Monotone FInProof → (1 : S) ∈ FInProof 0 → (∀ a b, FInProof a * FInProof b ≤ FInProof (a + b)) →
    (∀ a k, (∏ i, (X - C (y a i))).coeff k ∈ FInProof 1) →
    (∀ μ : η → ℕ, (∀ a, μ a < Fintype.card ι) → ∑ i, ∏ a, y a i ^ μ a ∈ FInProof 1) →
    ∀ (b : S) (k : ℕ) (μ : η → ℕ), b ∈ FInProof k → ∑ i, b * ∏ a, y a i ^ μ a ∈ FInProof (k + ∑ a, μ a + 1)

def k2Impl (c infinitePlaceInProof k : ℕ) : ℕ := 2 * c * (k + infinitePlaceInProof) + 1

def PrimeCharPCondition_158 : Prop :=
  ∀ δ n : ℕ, ∃ isAdicCompleteIdeal_2 : ℕ, ∀ (p : ℕ) [Fact p.Prime] (K Ω : Type) [Field K] [CharP K p] [Field Ω] [Algebra K Ω] (infinitePlaceInProof k : ℕ) (η ζ A η' : Type)
    (E : ζ → Type) [Fintype η] [Fintype ζ] [Fintype A] [Nonempty A] [∀ i, Fintype (E i)] [∀ i, DecidableEq (E i)]
    (T : MatrixInProof (WittVector p Ω) η ζ A E) (r : η' → WittVector p Ω) (c₀ : Ω) (R : idealMvPowerSeries K fun _ : η ⊕ ζ => n),
    0 < n → (∀ i, Fintype.card (E i) ≤ δ) → T.SubringLamCondition (isAdicCompleteIdeal_2 * infinitePlaceInProof) (k2Impl isAdicCompleteIdeal_2 infinitePlaceInProof k) → T.vp.coeff 0 ≠ 0 →
    T.formsImpl ⊆ Set.range r → R ∈ submoduleDep p _ K 1 k → R ∈ submoduleDep p _ K (Sum.elim 0 1) infinitePlaceInProof →
    (∀ a, c₀ = (T.be a).coeff 0 ^ p ^ (n - 1) *
      ev K _ (Sum.elim (fun j => WittVector.teichmuller p ((T.y j a).coeff 0)) fun i => T.z i (T.s i a)) R) →
    ∃ c₁ ∈ Arithmetic.V.UniformlyEncardCondition.submoduleInProof_17 p K n r (2 * k2Impl isAdicCompleteIdeal_2 infinitePlaceInProof k + 2 : ℕ), c₀ = T.β.coeff 0 ^ p ^ (n - 1) * c₁

def IntermediateFieldAdjoinCondition_8 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] {σ ν ζ : Type} (n : ℕ) (D : MvPolynomial (σ ⊕ ν) ℤ) (b : ζ → MvPolynomial (σ ⊕ ν) ℤ) (i : ν)
    (Q₀ : idealMvPowerSeries (ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p) fun _ : σ => n) (R : idealMvPowerSeries (ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p) fun _ : ζ => n) (Ω : Type) [Field Ω]
    [Algebra (ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p) Ω] (j : idealMvPowerSeries (ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p) (fun _ : σ ⊕ ν => n) →ₐ[ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p] Ω)
    (y : Pt p ζ Ω), 0 < n → Function.Injective j →
    (MvPolynomial.aeval (Pt.map j.toRingHom (aevalIdentity p _ _)) D).coeff 0 = 0 ∨
      ((∀ w, MvPolynomial.aeval (Pt.map j.toRingHom (aevalIdentity p _ _)) D * y w =
          MvPolynomial.aeval (Pt.map j.toRingHom (aevalIdentity p _ _)) (b w)) ∧
        ev _ _ (fun l => Pt.map j.toRingHom (aevalIdentity p (fun _ : σ ⊕ ν => n) (ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p)) (.inl l)) Q₀ =
          (Pt.map j.toRingHom (aevalIdentity p (fun _ : σ ⊕ ν => n) (ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p)) (.inr i)).coeff 0 ^ p ^ (n - 1) *
            ev _ _ y R) →
    SubfieldIsUnitCondition p n D b i Q₀ R

end Arithmetic.WittVectorMethod.Loc
