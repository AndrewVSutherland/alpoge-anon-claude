module
public import P.DiophantineApplications.AbcStatementSettings.Point
public import Mathlib.RingTheory.AdicCompletion.LocalRing
public import Mathlib.RingTheory.Smooth.Basic
public import Mathlib.RingTheory.Flat.Basic

@[expose] public section

noncomputable section
namespace Arithmetic.CompleteVarieties
open AlgebraicGeometry CategoryTheory NumberField Module IsLocalRing Filter Arithmetic.V.SchemeSetting

abbrev Place (F : Type) [Field F] [NumberField F] : Type := InfinitePlace F ⊕ FinitePlace F

namespace Place
variable {F : Type} [Field F] [NumberField F]

def norm : Place F → F → ℝ
  | .inl v, x => v x ^ v.mult
  | .inr v, x => v x

def logNorm : Place F → ℝ
  | .inl _ => 0
  | .inr v => Real.log (Ideal.absNorm v.maximalIdeal.asIdeal)

def bound (w : Place F) (N : ℕ+) : ℝ := max (w.norm ((N : ℕ) : F)) (w.norm ((N : ℕ) : F))⁻¹

def LiesOver {k : Type} [Field k] [NumberField k] [Algebra k F] (w : Place F) (v : Place k) : Prop :=
  ∀ c : k, w.norm (algebraMap k F c) < 1 ↔ v.norm c < 1
end Place

def logDiscr_9 (k F : Type) [Field k] [NumberField k] [Field F] [NumberField F] [Algebra k F] : ℝ :=
  Real.log |(discr F : ℝ)| / finrank k F - Real.log |(discr k : ℝ)|

def IsPartOfParameters {R : Type} [CommRing R] [IsLocalRing R] {r : ℕ} (z : Fin r → R) : Prop :=
  (∀ i, z i ∈ maximalIdeal R) ∧ ∀ c : Fin r → R, ∑ i, c i * z i ∈ maximalIdeal R ^ 2 → ∀ i, c i ∈ maximalIdeal R

def HasNormalCrossings {A : Type} [CommRing A] [IsLocalRing A] (h : A) : Prop :=
  ∃ (R : Type) (_ : CommRing R) (_ : IsLocalRing R) (_ : IsNoetherianRing R) (_ : Algebra A R),
    Module.Flat A R ∧ Algebra.FormallySmooth A R ∧ (maximalIdeal A).map (algebraMap A R) = maximalIdeal R ∧
      ∃ (r : ℕ) (z : Fin r → AdicCompletion (maximalIdeal R) R), IsPartOfParameters z ∧
        Associated (algebraMap R _ (algebraMap A R h)) (∏ i, z i)

structure Variety (k : Type) [Field k] : Type 1 where
  X : Scheme.{0}
  toBase : X ⟶ Spec (CommRingCat.of k)
  [isIntegral : IsIntegral X]
  [isProper : IsProper toBase]
  dim : ℕ
  [smooth : SmoothOfRelativeDimension dim toBase]
  [algebra : Algebra k X.functionField]
  algebraMap_eq : algebraMap k X.functionField =
    ((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ toBase.appTop ≫ X.presheaf.germ ⊤ (genericPoint X) trivial).hom

attribute [instance] Variety.isIntegral Variety.isProper Variety.smooth Variety.algebra

namespace Variety
variable {k : Type} [Field k] (V : Variety k)

abbrev K : Type := V.X.functionField

structure Point (F : Type) [Field F] [Algebra k F] where
  pt : V.X
  eval : V.X.presheaf.stalk pt →+* F
  isLocalHom : IsLocalHom eval
  eval_const : ∀ c a, algebraMap _ V.K a = algebraMap k V.K c → eval a = algebraMap k F c

variable {V}

def Point.value {F : Type} [Field F] [Algebra k F] (P : V.Point F) : V.K → F :=
  Function.extend (algebraMap (V.X.presheaf.stalk P.pt) V.K) P.eval 0

def IsUnitAt (x : V.X) (f : V.K) : Prop := f ≠ 0 ∧ RegAt x f ∧ RegAt x f⁻¹

def IdealMvPolynomialAevalEqZeroLinear (U : V.X.affineOpens) {s : ℕ} (t : Fin s → V.K) : Prop :=
  ∀ f, (∀ x ∈ U.1, RegAt x f) ↔ f ∈ Algebra.adjoin k (Set.range t)

def dimInProof_4 (z : Fin V.dim → V.K) : ⋀[V.K]^V.dim Ω[V.K⁄k] :=
  exteriorPower.ιMulti V.K V.dim fun i => KaehlerDifferential.D k V.K (z i)

def PresheafStalkCondition_2 (x : V.X) (ω : ⋀[V.K]^V.dim Ω[V.K⁄k]) : Prop :=
  ∃ (T : ℕ) (c : Fin T → V.K) (z : Fin T → Fin V.dim → V.K), (∀ a, RegAt x (c a)) ∧
    (∀ a i, RegAt x (z a i)) ∧ ω = ∑ a, c a • dimInProof_4 (z a)

variable (V) in
structure Divisor where
  eqn : V.X → V.K
  locally : ∀ x, ∃ U : V.X.Opens, x ∈ U ∧ ∀ y ∈ U, IsUnitAt y (eqn x / eqn y)

namespace Divisor
variable (D : V.Divisor)

def EqnCondition_3 (U : V.X.affineOpens) (f : V.K) : Prop := ∀ x ∈ U.1, IsUnitAt x (f / D.eqn x)

def supportIdentity_2 : Set V.X := {x | ¬ IsUnitAt x (D.eqn x)}

def WittVectorMvPolynomialCondition (m : ℕ) (f : V.K) : Prop := ∀ x, RegAt x (f * D.eqn x ^ m)

def AtTopDimCondition : Prop :=
  ∃ c > (0 : ℝ), ∃ᶠ m : ℕ in atTop, c * m ^ V.dim ≤ finrank k (Submodule.span k {f | D.WittVectorMvPolynomialCondition m f})

def RegAtEqnCondition (ω : ⋀[V.K]^V.dim Ω[V.K⁄k]) : Prop :=
  ω ≠ 0 ∧ ∀ x f, PresheafStalkCondition_2 x (f • ω) ↔ RegAt x (f * D.eqn x)

def IsHomogeneousEvalCondition : Prop := ∃ ω, D.RegAtEqnCondition ω

def IsClosedPresheafCondition : Prop := ∀ x : V.X, IsClosed ({x} : Set V.X) →
  ∃ h : V.X.presheaf.stalk x, algebraMap _ V.K h = D.eqn x ∧ HasNormalCrossings h
end Divisor

variable (V) in
def LocalHeight : Type 1 := ∀ (F : Type) [Field F] [NumberField F] [Algebra k F], V.Point F → Place F → ℝ

def Divisor.IsWeilFunction (D : V.Divisor) (l : V.LocalHeight) : Prop :=
  ∀ x : V.X, ∃ (U : V.X.affineOpens) (f : V.K) (s : ℕ) (t : Fin s → V.K), x ∈ U.1 ∧ D.EqnCondition_3 U f ∧
    IdealMvPolynomialAevalEqZeroLinear U t ∧ ∀ N, ∃ N', ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (P : V.Point F) (w : Place F),
      P.pt ∈ U.1 → P.pt ∉ D.supportIdentity_2 → (∀ j, w.norm (P.value (t j)) ≤ w.bound N) →
        |l F P w + Real.log (w.norm (P.value f))| ≤ Real.log (w.bound N')

namespace LocalHeight
variable (l : V.LocalHeight) {F : Type} [Field F] [NumberField F] [Algebra k F] (P : V.Point F)

def height : ℝ := (∑ᶠ w, l F P w) / finrank k F

variable [NumberField k] (S : Finset (Place k))

def placeFinrank : ℝ := (∑ᶠ (w : Place F) (_ : ∃ v ∈ S, w.LiesOver v), l F P w) / finrank k F

def heightOneSpectrumLog : ℝ := (∑ᶠ (w : Place F) (_ : ∀ v ∈ S, ¬ w.LiesOver v), min (l F P w) w.logNorm) / finrank k F
end LocalHeight

end Variety
end Arithmetic.CompleteVarieties
