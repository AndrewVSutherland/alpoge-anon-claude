import Q.WittVectorsAndTensors.FilteredWittVectors.MulCompatibleAddSubgroups
import P.AbcPolynomialMethod.WittCoordinatePolynomials.DepRestrictSupport

noncomputable section

namespace ExplicitBounds.SharpInequalityReduction

open MvPolynomial WittVectorDegrees ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials

variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p]

structure SpaceSubmoduleMonoParentData (R : Type) [CommRing R] [Algebra K R] (s H : ℕ) where
  space : ℕ → Submodule K R
  mono : Monotone space
  one_mem : (1 : R) ∈ space 0
  mul_mem : ∀ {a b x y}, x ∈ space a → y ∈ space b → x * y ∈ space (a + b)
  finite : ∀ D, Module.Finite K (space D) ∧ Module.finrank K (space D) ≤ H * (D + 1) ^ s

abbrev mvPolynomialInProof_51 (R : Type) [CommRing R] (s m : ℕ) := MvPolynomial (Fin s × Fin m) R

def natCastNonneg {s m : ℕ} (i : Fin s) (v : Fin s × Fin m) : ℕ :=
  if v.1 = i then p ^ (v.2 + 1 : ℕ) else 0

def elimInProof_12 {s m : ℕ} (v : Fin s × Fin m) : ℕ := (v.2 + 1) * p ^ (v.2 + 1 : ℕ)

def evalAlgebraMapInProof {R σ : Type} [CommRing R] [Algebra K R] (x : σ → R)
    (P : MvPolynomial σ (WittVector p K)) : R :=
  eval₂ ((algebraMap K R).comp (WittVector.constantCoeff (p := p) (R := K))) x P

def wittVector_65 {A σ : Type} [CommRing A] [Algebra K A] (x : σ → WittVector p A)
    (P : MvPolynomial σ (WittVector p K)) : WittVector p A :=
  eval₂ (WittVectorDegrees.coeffEqSupport p K A) x P

def wittVector_41 {A : Type} [CommRing A] {m : ℕ} (x₀ : A) (y : Fin m → A) : WittVector p A :=
  WittVector.mk p fun j => match j with
    | 0 => x₀
    | j + 1 => if h : j < m then y ⟨j, h⟩ else 0

structure IntermediateFieldAlgebraicCondition_2 {R : Type} [CommRing R] [Algebra K R] {s H : ℕ} (Φ : SpaceSubmoduleMonoParentData K R s H)
    (g : ℕ) (y : R) (ξ : Fin s → R) where
  i₀ : Fin s
  P : MvPolynomial (Option (Fin s)) (WittVector p K)
  u : R
  u' : R
  hTotalDegreeLtG : P.totalDegree < g
  mem : y ∈ Φ.space 1 ∧ (∀ i, ξ i ∈ Φ.space 1) ∧ u ∈ Φ.space 1 ∧ u' ∈ Φ.space 1
  evalEqZero_9 : evalAlgebraMapInProof p K (fun o : Option (Fin s) => o.elim y ξ) P = 0
  hElimEqOne : u * evalAlgebraMapInProof p K (fun o : Option (Fin s) => o.elim y ξ) (pderiv none P) = 1
  spaceInProof_44 :
    u' * evalAlgebraMapInProof p K (fun o : Option (Fin s) => o.elim y ξ) (pderiv (some i₀) P) = 1

def IntermediateFieldAlgebraicCondition_2.elimPderiv {R : Type} [CommRing R] [Algebra K R] {s H : ℕ}
    {Φ : SpaceSubmoduleMonoParentData K R s H} {g : ℕ} {y : R} {ξ : Fin s → R} (E : IntermediateFieldAlgebraicCondition_2 p K Φ g y ξ) : R :=
  -(E.u * evalAlgebraMapInProof p K (fun o : Option (Fin s) => o.elim y ξ) (pderiv (some E.i₀) E.P))

def IntermediateFieldAlgebraicCondition_2.elimPderiv_2 {R : Type} [CommRing R] [Algebra K R] {s H : ℕ}
    {Φ : SpaceSubmoduleMonoParentData K R s H} {g : ℕ} {y : R} {ξ : Fin s → R} (E : IntermediateFieldAlgebraicCondition_2 p K Φ g y ξ) : R :=
  -(E.u' * evalAlgebraMapInProof p K (fun o : Option (Fin s) => o.elim y ξ) (pderiv none E.P))

structure MinpolyNatDegreeCondition {R : Type} [CommRing R] [Algebra K R] {s H : ℕ} (Φ : SpaceSubmoduleMonoParentData K R s H)
    (g : ℕ) (B : Type) where
  ξ : B → Fin s → R
  finiteIndexInProof : B → Fin s → R
  inv : ∀ β i, ξ β i * finiteIndexInProof β i = 1 ∧ ξ β i ∈ Φ.space 1 ∧ finiteIndexInProof β i ∈ Φ.space 1
  root : B
  parent : B → B
  depth : B → ℕ
  depth_le : ∀ β, depth β ≤ s
  hDepthEqZero : depth root = 0
  pos : B → Fin s
  exchange : ∀ β, β ≠ root → IntermediateFieldAlgebraicCondition_2 p K Φ g (ξ (parent β) (pos β)) (ξ β)
  step : ∀ β h, depth (parent β) < depth β ∧ (exchange β h).i₀ = pos β ∧
    ∀ i ≠ pos β, ξ (parent β) i = ξ β i
  jac : B → R
  genEqOne : jac root = 1
  genIdentity_5 : ∀ β h, jac β = jac (parent β) * (exchange β h).elimPderiv

structure MinpolyNatDegreeCondition.IsPointWittVectorCondition {R : Type} [CommRing R] [Algebra K R] {s H : ℕ}
    {Φ : SpaceSubmoduleMonoParentData K R s H} {g : ℕ} {B : Type} (𝒯 : MinpolyNatDegreeCondition p K Φ g B) (m : ℕ) (A : Type)
    [CommRing A] [Algebra K A] where
  f : R →ₐ[K] A
  x : B → Fin s → WittVector p A
  coeff_zero : ∀ β i, (x β i).coeff 0 = f (𝒯.ξ β i)
  coeff_eq : ∀ β ≠ 𝒯.root, ∀ i ≠ 𝒯.pos β, ∀ j ≤ m, (x (𝒯.parent β) i).coeff j = (x β i).coeff j
  hWittVectorBound : ∀ β h, ∀ j ≤ m, (wittVector_65 p K
    (fun o : Option (Fin s) => o.elim (x (𝒯.parent β) (𝒯.pos β)) (x β))
      (𝒯.exchange β h).P).coeff j = 0

def coordBlowupSubst (R : Type) [CommRing R] {s : ℕ} (m : ℕ) (e : Fin s → ℤ) (i₀ : Fin s) :
    mvPolynomialInProof_51 R s m →ₐ[R] mvPolynomialInProof_51 R s m :=
  aeval fun v => ((wittVector_41 p (A := mvPolynomialInProof_51 R s m) 1 (fun j => X (i₀, j)) ^
      (e v.1 % (p : ℤ) ^ m).toNat *
    (if v.1 = i₀ then 1 else wittVector_41 p (A := mvPolynomialInProof_51 R s m) 1 fun j => X (v.1, j)) :
      WittVector p (mvPolynomialInProof_51 R s m))).coeff (v.2 + 1)

def CardMvPolynomialCondition_14 : Prop :=
  ∀ (s g H l c' : ℕ) (B R : Type) [Fintype B] [CommRing R] [Algebra K R]
    (Φ : SpaceSubmoduleMonoParentData K R s H) (𝒯 : MinpolyNatDegreeCondition p K Φ g B), 0 < s → 0 < g → 0 < H →
    2 * 2 ^ l ≤ p → 100 * Fintype.card B * H * (2000 * g * s ^ 3) ^ s < 2 ^ c' →
    let m := 2 ^ l; let c := 4 * c'
    ∃ (Q : idealMvPowerSeries K fun _ : Fin s => m + 1) (q : B → mvPolynomialInProof_51 R s m), Q ≠ 0 ∧
      Q ∈ submoduleDep p _ K 1 (s * (l + c + 1) : ℕ) ∧
      (∀ β, (∀ b, (q β).coeff b ∈ Φ.space (27 * g * s ^ 2 * c * p ^ m)) ∧
        PolynomialCondition (elimInProof_12 p) ((m * s * (l + c) + c) * p ^ m) (q β) ∧
        ∀ e i₀, PolynomialCondition (natCastNonneg p i₀) ((l + c + ∑ i, (e i).natAbs) * p ^ m)
          (coordBlowupSubst p R m e i₀ (q β))) ∧
      ∀ (A : Type) [CommRing A] [Algebra K A] (z : 𝒯.IsPointWittVectorCondition p K m A) (β : B),
        ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials.ev K _ (z.x 𝒯.root) Q =
          z.f (𝒯.jac β * ∏ i, 𝒯.ξ β i) ^ (l * p ^ m) *
            eval₂ z.f.toRingHom
              (fun v => (z.x β v.1).coeff (v.2 + 1) * z.f (𝒯.finiteIndexInProof β v.1) ^ p ^ (v.2 + 1 : ℕ)) (q β)

end ExplicitBounds.SharpInequalityReduction
