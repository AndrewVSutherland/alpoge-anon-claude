import P.AbcPolynomialMethod.NullSpaceVanishing.IteratedPreimage
import P.AbcPolynomialMethod.NullSpaceVanishing.MvPolynomialCastRingHom

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.ConstantTuple
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial
open ContainsSpecialLinearNumberField

namespace PlaceImpl
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {L : Type} {dep : L → ℕ} {ω : L → ℝ}

def bottomImpl (l : L) (h : 0 < dep l) : elimInr dep := ⟨(l, 0), h⟩

theorem aevalIdentityEqBottom (l : L) (h : 0 < dep l) : (aevalIdentity p dep K l).coeff 0 = X (bottomImpl l h) := by
  simp only [aevalIdentity, WittVector.coeff_mk]
  exact dif_pos h

theorem depMembership_13 {l : L} {m : ℕ} (h : 0 < dep l) (hl : dep l = m + 1) (j : ℕ) :
    ((X (bottomImpl l h) ^ p ^ m) ^ j : idealMvPowerSeries K dep) ∈ submoduleDep_2 p dep K ω (j * ω l) := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have h1 := SigDepTheory.depMemSubmoduleDep_2 (p := p) (K := K) (ω := ω) (bottomImpl l h) (p ^ m)
  have e : ((p ^ m : ℕ) : ℝ) * (ω l * natDegreeBound p (bottomImpl l h)) = ω l := by
    show ((p ^ m : ℕ) : ℝ) * (ω l * ((p : ℝ) ^ (0 + 1) / (p : ℝ) ^ dep l)) = ω l
    rw [hl]
    push_cast
    field_simp
    ring
  exact powMemDep_2 (e ▸ h1) j

theorem powMemSubmoduleDep [Fintype L] [DecidableEq L] (hω : ∀ l, 0 ≤ ω l) {y : Pt p L K} {Q : idealMvPowerSeries K dep}
    (h : algebraicIndependentEqZero dep K y Q ∈ submoduleDep_3 p dep K ω 1) {a : ℕ}
    {θ : ℝ} (hθ : θ < a) (R R' : idealMvPowerSeries K dep) : R * Q ^ a * R' ∈ submoduleDep_4 dep K y ω θ := by
  rw [mul_comm R, mul_assoc]
  refine mulMemDep_5 hω ?_ _
  rw [submoduleDep_4, Submodule.mem_comap, AlgHom.toLinearMap_apply, map_pow]
  exact SigDepTheory.qMemSubmoduleDep_2 (powMemDep_5 h a) (by rwa [mul_one])

variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {m s : ℕ}

end PlaceImpl
open PlaceImpl GeometryPlace

end Arithmetic.ConstantTuple
