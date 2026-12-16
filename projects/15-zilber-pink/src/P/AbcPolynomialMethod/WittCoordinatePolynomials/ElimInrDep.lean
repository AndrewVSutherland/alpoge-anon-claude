module
public import P.AbcPolynomialMethod.WittCoordinatePolynomials.DepRestrictSupport

@[expose] public section

noncomputable section
namespace ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials.DepWittVectorTheory
open MvPolynomial

variable {p : ℕ} {ι : Type} {dep : ι → ℕ} {K : Type} [CommRing K]

def elimInrDep_4 (l : ι) (i : ℕ) (h : i < dep l) : elimInr dep := ⟨(l, i), h⟩

theorem uEqV_2 {u v : elimInr dep} (h₁ : u.1.1 = v.1.1) (h₂ : u.1.2 = v.1.2) : u = v := by
  obtain ⟨⟨a, i⟩, _⟩ := u; obtain ⟨⟨b, j⟩, _⟩ := v
  obtain rfl : a = b := h₁; obtain rfl : i = j := h₂; rfl

theorem aevalIdentityIdentity {l : ι} {i : ℕ} (h : i < dep l) :
    (aevalIdentity p dep K l).coeff i = X (elimInrDep_4 l i h) := by
  unfold aevalIdentity; exact dite_eq_left h

theorem aevalIdentityEqZero (v : elimInr dep) : (aevalIdentity p dep K v.1.1).coeff v.1.2 = X v := by
  unfold aevalIdentity; exact dite_eq_left v.2

variable [Fact p.Prime]

theorem depEqWittVector (v : elimInr dep) :
    isRelPrimeBind p dep K (X v) =
      (WittVector.map (C : idealMvPowerSeries K dep →+* idealMvPowerSeries (idealMvPowerSeries K dep) dep) (aevalIdentity p dep K v.1.1) +
        aevalIdentity p dep (idealMvPowerSeries K dep) v.1.1).coeff v.1.2 := by
  simp [isRelPrimeBind, ev, Pt.map]

theorem wittVectorIffCoeff {S : Type} [CommRing S] {n : ℕ} {a b : WittVector p S} :
    WittVector.truncate n a = WittVector.truncate n b ↔ ∀ j < n, a.coeff j = b.coeff j := by
  simp only [TruncatedWittVector.ext_iff, WittVector.coeff_truncate, Fin.forall_iff]

end ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials.DepWittVectorTheory
