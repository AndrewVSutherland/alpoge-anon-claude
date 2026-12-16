import Mathlib

namespace Arithmetic.FunctionFieldCurves

open scoped Classical

class IrreducibleSubmoduleCondition (k F : Type) [Field k] [Field F] [Algebra k F] : Prop where
  isAlgClosedInProof : IsAlgClosed k
  charZeroInProof : CharZero k
  heightOneSpectrumEqAsIdeal : ∃ x : F, Transcendental k x ∧ FiniteDimensional (IntermediateField.adjoin k {x}) F

structure PlaceImpl (k F : Type) [Field k] [Field F] [Algebra k F] where
  R : ValuationSubring F
  hAlgebraMapMemR : ∀ c : k, algebraMap k F c ∈ R
  ne_top : R ≠ ⊤

variable {k F : Type} [Field k] [Field F] [Algebra k F]

namespace PlaceImpl

variable (P : PlaceImpl k F)

noncomputable def sSupIsLocalRing (a : F) : ℕ :=
  sSup {n : ℕ | ∃ h : a ∈ P.R, (⟨a, h⟩ : P.R) ∈ (IsLocalRing.maximalIdeal P.R) ^ n}

noncomputable def valuationIdentity (a : F) : ℤ :=
  if a ∈ P.R then (P.sSupIsLocalRing a : ℤ) else -(P.sSupIsLocalRing a⁻¹ : ℤ)

def oneLeFinrank (n : ℤ) (a : F) : Prop := a = 0 ∨ n ≤ P.valuationIdentity a

noncomputable def val (a : F) : k :=
  if h : ∃ c : k, P.oneLeFinrank 1 (a - algebraMap k F c) then Classical.choose h else 0

noncomputable def aevalIff_4 : F :=
  if h : ∃ z : F, P.valuationIdentity z = 1 then Classical.choose h else 0

noncomputable def polynomialMvPolynomial_17 (z f : F) : ℕ → F
  | 0 => f * z ^ (-(P.valuationIdentity f))
  | n + 1 => (polynomialMvPolynomial_17 z f n - algebraMap k F (P.val (polynomialMvPolynomial_17 z f n))) / z

noncomputable def aevalEqZero_4 (z : F) (i : ℤ) (f : F) : k :=
  if i < P.valuationIdentity f then 0 else P.val (P.polynomialMvPolynomial_17 z f (i - P.valuationIdentity f).toNat)

noncomputable def powerSeriesExpand (z f : F) : LaurentSeries k :=
  if h : (Function.support fun i => P.aevalEqZero_4 z i f).IsPWO then ⟨fun i => P.aevalEqZero_4 z i f, h⟩ else 0

end PlaceImpl

abbrev EqnLocallyOpensToBaseData (k F : Type) [Field k] [Field F] [Algebra k F] := PlaceImpl k F →₀ ℤ

namespace EqnLocallyOpensToBaseData

def asIdealEqP (D : EqnLocallyOpensToBaseData k F) : ℤ := D.sum fun _ n => n

noncomputable def wittVector_11 (φ : PlaceImpl k F → ℤ) : EqnLocallyOpensToBaseData k F :=
  if h : (Function.support φ).Finite then Finsupp.ofSupportFinite φ h else 0

end EqnLocallyOpensToBaseData

noncomputable def evalLePow (k : Type) {F : Type} [Field k] [Field F] [Algebra k F] (f : F) :
    EqnLocallyOpensToBaseData k F :=
  EqnLocallyOpensToBaseData.wittVector_11 fun P : PlaceImpl k F => P.valuationIdentity f

noncomputable def pImpl (k : Type) {F : Type} [Field k] [Field F] [Algebra k F] (E : EqnLocallyOpensToBaseData k F) :
    Submodule k F :=
  Submodule.span k {f : F | ∀ P : PlaceImpl k F, P.oneLeFinrank (-(E P)) f}

noncomputable def submoduleInProof_239 (k F : Type) [Field k] [Field F] [Algebra k F] :
    Submodule k (Ω[F⁄k]) :=
  Submodule.span k {ω | ∀ P : PlaceImpl k F, ω ∈ AddSubmonoid.closure
      {η | ∃ r ∈ P.R, ∃ s ∈ P.R, η = r • KaehlerDifferential.D k F s}}

noncomputable def genusImpl (k F : Type) [Field k] [Field F] [Algebra k F] : ℕ :=
  Module.finrank k (submoduleInProof_239 k F)

structure Frame (k F : Type) [Field k] [Field F] [Algebra k F] where
  x : F
  D : Derivation k F F
  hD : D x = 1

namespace Frame

variable (Φ : Frame k F)

noncomputable def K : EqnLocallyOpensToBaseData k F :=
  EqnLocallyOpensToBaseData.wittVector_11 fun P : PlaceImpl k F => -(P.valuationIdentity (Φ.D P.aevalIff_4))

noncomputable def R (n : ℤ) (E : EqnLocallyOpensToBaseData k F) : Submodule k F :=
  pImpl k (n • Φ.K + E)

noncomputable def finrankBound (P : PlaceImpl k F) (f : F) : k :=
  P.aevalEqZero_4 P.aevalIff_4 (-1) (f / Φ.D P.aevalIff_4)

end Frame

section Ext

variable {E : Type} [Field E] [Algebra k E] [Algebra F E] [IsScalarTower k F E]

omit [Algebra k F] [IsScalarTower k F E] in
theorem comapNeTop [FiniteDimensional F E] (Q : PlaceImpl k E) :
    Q.R.comap (algebraMap F E) ≠ ⊤ := by
  intro h
  apply Q.ne_top
  have hF : ∀ a : F, algebraMap F E a ∈ Q.R := fun a => by
    have : a ∈ Q.R.comap (algebraMap F E) := by rw [h]; exact ValuationSubring.mem_top a
    exact ValuationSubring.mem_comap.mp this
  let _ : Algebra F Q.R := ((algebraMap F E).codRestrict Q.R hF).toAlgebra
  have : IsScalarTower F Q.R E := IsScalarTower.of_algebraMap_eq fun _ => rfl
  rw [eq_top_iff]
  intro e _
  have hi : IsIntegral F e := Algebra.IsIntegral.isIntegral e
  have hi' : IsIntegral Q.R e := hi.tower_top
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.mp hi'
  rw [← hy]
  exact y.2

def PlaceImpl.finitePlaceEqFinrank (F : Type) [Field F] [Algebra k F] [Algebra F E] [IsScalarTower k F E]
    [FiniteDimensional F E] (Q : PlaceImpl k E) : PlaceImpl k F where
  R := Q.R.comap (algebraMap F E)
  hAlgebraMapMemR c := by
    rw [ValuationSubring.mem_comap, ← IsScalarTower.algebraMap_apply]
    exact Q.hAlgebraMapMemR c
  ne_top := comapNeTop Q

noncomputable def PlaceImpl.hasDerivAtEqEta (F : Type) [Field F] [Algebra k F] [Algebra F E] [IsScalarTower k F E]
    [FiniteDimensional F E] (Q : PlaceImpl k E) : ℕ :=
  (Q.valuationIdentity (algebraMap F E (Q.finitePlaceEqFinrank F).aevalIff_4)).toNat

end Ext

structure CommAlgebraMapNeTopData (k F F' : Type) [Field k] [Field F] [Field F'] [Algebra k F] [Algebra k F'] where
  σ : F ≃+* F'
  τ : k ≃+* k
  comm : ∀ c : k, σ (algebraMap k F c) = algebraMap k F' (τ c)

def PlaceImpl.injectiveIdentity_2 {F' : Type} [Field F'] [Algebra k F'] (φ : CommAlgebraMapNeTopData k F F') (P : PlaceImpl k F) :
    PlaceImpl k F' where
  R := P.R.comap φ.σ.symm.toRingHom
  hAlgebraMapMemR c := by
    rw [ValuationSubring.mem_comap]
    have hc : φ.σ.symm (algebraMap k F' c) = algebraMap k F (φ.τ.symm c) := by
      apply φ.σ.injective
      rw [RingEquiv.apply_symm_apply, φ.comm, RingEquiv.apply_symm_apply]
    simpa [hc] using P.hAlgebraMapMemR (φ.τ.symm c)
  ne_top h := P.ne_top <| by
    rw [eq_top_iff]
    intro a _
    have ha : φ.σ a ∈ P.R.comap φ.σ.symm.toRingHom := by rw [h]; exact ValuationSubring.mem_top _
    rw [ValuationSubring.mem_comap] at ha
    simpa using ha

end Arithmetic.FunctionFieldCurves
