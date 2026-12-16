module
public import P.SmallPlaneModels.BranchClasses.ClassesLcInv

@[expose] public section

noncomputable section

namespace Arithmetic.CurveReduction
open Polynomial
open scoped Polynomial.Bivariate

variable {R : Type} [CommRing R] {n : ℕ}

variable (R) in
def sizeSizeZero : ProjectiveVarietiesCondition_2 R where
  size _ := 0
  size_zero := rfl
  size_one := rfl
  sizeIdentity_2 _ := rfl
  sizeIdentity _ _ := le_rfl
  sizeLeMax _ _ := Nat.zero_le _

@[simp] theorem sizeEqZero_2 (x : R) : (sizeSizeZero R).size x = 0 := rfl

theorem sizeLeN (x : R) : (sizeSizeZero R).size x ≤ n := Nat.zero_le n

theorem sizeEqNatDegree (p : R[X]) : (sizeSizeZero R).starRingEndEqPadicAlgCl.size p = p.natDegree :=
  le_antisymm ((sizeSizeZero R).sizeLeAdd le_rfl fun _ => le_rfl) ((sizeSizeZero R).natDegreeLeSize p)

section Map
variable {S : Type} [CommRing S] (ν : ProjectiveVarietiesCondition_2 R) (f : R →+* S)

theorem sizeBound_15 (p : R[X]) : (sizeSizeZero S).starRingEndEqPadicAlgCl.size (p.map f) ≤ ν.starRingEndEqPadicAlgCl.size p :=
  ν.sizeBound_22 _ f (fun _ => Nat.zero_le _) p

theorem sizeBound_17 (u : R[X][Y]) : (sizeSizeZero S).finsuppEqAdd.size (u.map (mapRingHom f)) ≤ ν.finsuppEqAdd.size u :=
  ν.sizeBound_18 _ f (fun _ => Nat.zero_le _) u

theorem sizeBound_25 (p : R[X]) : (sizeSizeZero R).starRingEndEqPadicAlgCl.size p ≤ ν.starRingEndEqPadicAlgCl.size p := by
  simpa using sizeBound_15 ν (RingHom.id R) p

theorem sizeBound_24 (u : R[X][Y]) : (sizeSizeZero R).finsuppEqAdd.size u ≤ ν.finsuppEqAdd.size u := by
  simpa using sizeBound_17 ν (RingHom.id R) u

variable {ν}

theorem NumData.SizePolyCentreClassesData.transcendentalEqFinrank {κ : Type} {N : ℕ} {t : NumData κ N R} (h : t.SizePolyCentreClassesData ν n) :
    t.SizePolyCentreClassesData (sizeSizeZero R) n :=
  ⟨fun c => (sizeBound_24 ν _).trans (h.eqn c), fun γ => (sizeBound_25 ν _).trans (h.trace γ)⟩

end Map

end Arithmetic.CurveReduction
