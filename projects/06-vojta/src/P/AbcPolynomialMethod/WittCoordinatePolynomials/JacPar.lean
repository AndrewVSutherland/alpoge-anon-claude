module
public import Q.WittVectorsAndTensors.FilteredWittVectors.MulCompatibleAddSubgroups
public import P.AbcPolynomialMethod.WittCoordinatePolynomials.DepRestrictSupport

@[expose] public section

noncomputable section
namespace Arithmetic.WittVectorMethod.CharPAuxiliary
open MvPolynomial WittVectorDegrees ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p]

structure TotalDegreeTopCondition (R : Type) [CommRing R] [Algebra K R] (s H : ℕ) where
  F : ℕ → Submodule K R
  mono : Monotone F
  one : (1 : R) ∈ F 0
  mul : ∀ {a b x y}, x ∈ F a → y ∈ F b → x * y ∈ F (a + b)
  fin : ∀ D, Module.Finite K (F D) ∧ Module.finrank K (F D) ≤ H * (D + 1) ^ s
abbrev mvPolynomialWittVector_2 (R : Type) [CommRing R] (s m : ℕ) := MvPolynomial (Fin s × Fin m) R
def mvPolynomialWittVector_3 {s m : ℕ} (i : Fin s) (v : Fin s × Fin m) : ℕ := if v.1 = i then p ^ (v.2 + 1 : ℕ) else 0
def analyticAtMatrix {s m : ℕ} (v : Fin s × Fin m) : ℕ := (v.2 + 1) * p ^ (v.2 + 1 : ℕ)
def evalIffAeval_2 {R σ : Type} [CommRing R] [Algebra K R] (x : σ → R) (P : MvPolynomial σ (WittVector p K)) : R :=
  eval₂ ((algebraMap K R).comp (WittVector.constantCoeff (p := p) (R := K))) x P
def wittVector_22 {A σ : Type} [CommRing A] [Algebra K A] (x : σ → WittVector p A) (P : MvPolynomial σ (WittVector p K)) : WittVector p A :=
  eval₂ (WittVectorDegrees.coeffEqSupport p K A) x P
def inlIdentity {A : Type} [CommRing A] {m : ℕ} (x₀ : A) (y : Fin m → A) : WittVector p A :=
  WittVector.mk p fun j => match j with | 0 => x₀ | j + 1 => if h : j < m then y ⟨j, h⟩ else 0
structure MvPolynomialWittVectorDegJacData {R : Type} [CommRing R] [Algebra K R] {s H : ℕ} (Φ : TotalDegreeTopCondition K R s H) (g : ℕ) (y : R) (ξ : Fin s → R) where
  i₀ : Fin s
  P : MvPolynomial (Option (Fin s)) (WittVector p K)
  u : R
  u' : R
  deg : P.totalDegree < g
  mem : y ∈ Φ.F 1 ∧ (∀ i, ξ i ∈ Φ.F 1) ∧ u ∈ Φ.F 1 ∧ u' ∈ Φ.F 1
  zero : evalIffAeval_2 p K (fun o : Option (Fin s) => o.elim y ξ) P = 0
  hu : u * evalIffAeval_2 p K (fun o : Option (Fin s) => o.elim y ξ) (pderiv none P) = 1
  hu' : u' * evalIffAeval_2 p K (fun o : Option (Fin s) => o.elim y ξ) (pderiv (some i₀) P) = 1
def MvPolynomialWittVectorDegJacData.M {R : Type} [CommRing R] [Algebra K R] {s H : ℕ} {Φ : TotalDegreeTopCondition K R s H} {g : ℕ} {y : R} {ξ : Fin s → R} (E : MvPolynomialWittVectorDegJacData p K Φ g y ξ) : R := -(E.u * evalIffAeval_2 p K (fun o : Option (Fin s) => o.elim y ξ) (pderiv (some E.i₀) E.P))
def MvPolynomialWittVectorDegJacData.M' {R : Type} [CommRing R] [Algebra K R] {s H : ℕ} {Φ : TotalDegreeTopCondition K R s H} {g : ℕ} {y : R} {ξ : Fin s → R} (E : MvPolynomialWittVectorDegJacData p K Φ g y ξ) : R := -(E.u' * evalIffAeval_2 p K (fun o : Option (Fin s) => o.elim y ξ) (pderiv none E.P))
structure RootParFinrankBoundJacData {R : Type} [CommRing R] [Algebra K R] {s H : ℕ} (Φ : TotalDegreeTopCondition K R s H) (g : ℕ) (B : Type) where
  ξ : B → Fin s → R
  finiteIndexInProof : B → Fin s → R
  inv : ∀ β i, ξ β i * finiteIndexInProof β i = 1 ∧ ξ β i ∈ Φ.F 1 ∧ finiteIndexInProof β i ∈ Φ.F 1
  root : B
  par : B → B
  rk : B → ℕ
  finrankBound_2 : ∀ β, rk β ≤ s
  finiteDimensionalLePow : rk root = 0
  pos : B → Fin s
  E : ∀ β, β ≠ root → MvPolynomialWittVectorDegJacData p K Φ g (ξ (par β) (pos β)) (ξ β)
  step : ∀ β h, rk (par β) < rk β ∧ (E β h).i₀ = pos β ∧ ∀ i ≠ pos β, ξ (par β) i = ξ β i
  jac : B → R
  genEqOne : jac root = 1
  genIdentity_5 : ∀ β h, jac β = jac (par β) * (E β h).M
structure RootParFinrankBoundJacData.Pt {R : Type} [CommRing R] [Algebra K R] {s H : ℕ} {Φ : TotalDegreeTopCondition K R s H} {g : ℕ} {B : Type} (𝒯 : RootParFinrankBoundJacData p K Φ g B) (m : ℕ) (A : Type) [CommRing A] [Algebra K A] where
  f : R →ₐ[K] A
  x : B → Fin s → WittVector p A
  subMembership : ∀ β i, (x β i).coeff 0 = f (𝒯.ξ β i)
  statement_eq_proof_type : ∀ β ≠ 𝒯.root, ∀ i ≠ 𝒯.pos β, ∀ j ≤ m, (x (𝒯.par β) i).coeff j = (x β i).coeff j
  rel : ∀ β h, ∀ j ≤ m, (wittVector_22 p K (fun o : Option (Fin s) => o.elim (x (𝒯.par β) (𝒯.pos β)) (x β)) (𝒯.E β h).P).coeff j = 0
def aevalInlIdentity (R : Type) [CommRing R] {s : ℕ} (m : ℕ) (e : Fin s → ℤ) (i₀ : Fin s) : mvPolynomialWittVector_2 R s m →ₐ[R] mvPolynomialWittVector_2 R s m :=
  aeval fun v => ((inlIdentity p (A := mvPolynomialWittVector_2 R s m) 1 (fun j => X (i₀, j)) ^ (e v.1 % (p : ℤ) ^ m).toNat *
    (if v.1 = i₀ then 1 else inlIdentity p (A := mvPolynomialWittVector_2 R s m) 1 fun j => X (v.1, j)) : WittVector p (mvPolynomialWittVector_2 R s m))).coeff (v.2 + 1)

def CardCondition_3 : Prop := ∀ (s g H l c' : ℕ) (B R : Type) [Fintype B] [CommRing R] [Algebra K R]
  (Φ : TotalDegreeTopCondition K R s H) (𝒯 : RootParFinrankBoundJacData p K Φ g B), 0 < s → 0 < g → 0 < H → 2 * 2 ^ l ≤ p →
  100 * Fintype.card B * H * (2000 * g * s ^ 3) ^ s < 2 ^ c' →
  let m := 2 ^ l; let c := 4 * c'
  ∃ (Q : idealMvPowerSeries K fun _ : Fin s => m + 1) (q : B → mvPolynomialWittVector_2 R s m), Q ≠ 0 ∧ Q ∈ submoduleDep p _ K 1 (s * (l + c + 1) : ℕ) ∧
    (∀ β, (∀ b, (q β).coeff b ∈ Φ.F (27 * g * s ^ 2 * c * p ^ m)) ∧ PolynomialCondition (analyticAtMatrix p) ((m * s * (l + c) + c) * p ^ m) (q β) ∧
      ∀ e i₀, PolynomialCondition (mvPolynomialWittVector_3 p i₀) ((l + c + ∑ i, (e i).natAbs) * p ^ m) (aevalInlIdentity p R m e i₀ (q β))) ∧
    ∀ (A : Type) [CommRing A] [Algebra K A] (z : 𝒯.Pt p K m A) (β : B),
      ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials.ev K _ (z.x 𝒯.root) Q = z.f (𝒯.jac β * ∏ i, 𝒯.ξ β i) ^ (l * p ^ m) *
        eval₂ z.f.toRingHom (fun v => (z.x β v.1).coeff (v.2 + 1) * z.f (𝒯.finiteIndexInProof β v.1) ^ p ^ (v.2 + 1 : ℕ)) (q β)


end Arithmetic.WittVectorMethod.CharPAuxiliary
