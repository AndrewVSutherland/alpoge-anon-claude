module
public import P.SmallPlaneModels.AdmissibleFamilies.SizeSizeZero

@[expose] public section

noncomputable section

open Polynomial
open scoped Polynomial.Bivariate

namespace Arithmetic.CurveReduction

variable {R S : Type} [CommRing R] [CommRing S] {ν : ProjectiveVarietiesCondition_2 R} {n : ℕ} {s : BasisBranchData} {ψ φ : Type}

theorem NumData.SizePolyCentreClassesData.eqnTrace {κ : Type} {N : ℕ} {t : NumData κ N R} (h : t.SizePolyCentreClassesData ν n) (f : R →+* S) :
    (t.toFunAdditive f).SizePolyCentreClassesData (sizeSizeZero S) n :=
  ⟨fun c => (sizeBound_17 ν f (t.χ c)).trans (h.eqn c),
    fun γ => (sizeBound_15 ν f (t.τ γ)).trans (h.trace γ)⟩

theorem CoreBranchComputableGtBranchData.SizePolyCentreClassesData.eqnTrace {t : CoreBranchComputableGtBranchData s R} (h : t.SizePolyCentreClassesData ν n) (f : R →+* S) :
    (t.toFunAdditive f).SizePolyCentreClassesData (sizeSizeZero S) n :=
  ⟨fun _ => Nat.zero_le _, fun _ => Nat.zero_le _, fun _ _ _ => Nat.zero_le _, Nat.zero_le _, Nat.zero_le _,
    Nat.zero_le _, Nat.zero_le _, fun η => (sizeBound_17 ν f (t.polynomialMvPolynomial_7 η)).trans (h.polynomialMvPolynomial_7 η),
    fun η => (sizeBound_15 ν f (t.denom η)).trans (h.denom η),
    fun η => (sizeBound_15 ν f (t.hSizeLeN_5 η)).trans (h.hSizeLeN_5 η), h.hNBound_2⟩

theorem PadicValNatData.SizePolyCentreClassesData.eqnTrace {t : PadicValNatData s φ R} (h : t.SizePolyCentreClassesData ν n) (f : R →+* S) :
    (t.toFunAdditive f).SizePolyCentreClassesData (sizeSizeZero S) n :=
  ⟨fun _ _ => Nat.zero_le _, fun c η => (h.table c η).eqnTrace f⟩

theorem ModelMvPolynomialDualIsHomogeneous.SizePolyCentreClassesData.eqnTrace {t : ModelMvPolynomialDualIsHomogeneous R} (h : t.SizePolyCentreClassesData ν n) (f : R →+* S) :
    (t.toFunAdditive f).SizePolyCentreClassesData (sizeSizeZero S) n :=
  ⟨(sizeBound_17 ν f t.num).trans h.num, (sizeBound_17 ν f t.den).trans h.den,
    (sizeBound_17 ν f t.hSizeLeN_2).trans h.hSizeLeN_2,
    (sizeBound_17 ν f t.hSizeLeN_3).trans h.hSizeLeN_3,
    (sizeBound_15 ν f t.n).trans h.poly, (sizeBound_15 ν f t.hSizeLeN_4).trans h.hSizeLeN_4,
    h.hNBound_2, (sizeBound_15 ν f t.a).trans h.inverse, (sizeBound_17 ν f t.χ).trans h.eqn,
    Nat.zero_le _⟩

theorem BaseClassesClassesData.SizePolyCentreClassesData.eqnTrace {t : BaseClassesClassesData s φ R} (h : t.SizePolyCentreClassesData ν n) (f : R →+* S) :
    (t.toFunAdditive f).SizePolyCentreClassesData (sizeSizeZero S) n :=
  ⟨h.base.eqnTrace f, h.classes.eqnTrace f, fun _ _ => Nat.zero_le _, fun _ _ => Nat.zero_le _⟩

theorem BaseClassesPairLcInvData.SizePolyCentreClassesData.eqnTrace {t : BaseClassesPairLcInvData s ψ φ R} (h : t.SizePolyCentreClassesData ν n) (f : R →+* S) :
    (t.toFunAdditive f).SizePolyCentreClassesData (sizeSizeZero S) n :=
  ⟨h.base.eqnTrace f, h.classes.eqnTrace f, fun c => (h.pair c).eqnTrace f,
    fun _ _ _ => Nat.zero_le _, fun _ _ _ => Nat.zero_le _⟩

end Arithmetic.CurveReduction
