import P.AbcPolynomialMethod.SubspaceAuxiliaryPolynomial.RelNorm

noncomputable section
namespace Arithmetic.A
open ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial Arithmetic.modularFormCard

abbrev arithmeticInProof_2 (r m : ℕ) : LtImpl r → ℕ := fun _ => m + 1
abbrev arithmeticInProof_59 (d r m : ℕ) : LtImpl r × Fin d → ℕ := fun _ => m + 1

section
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (d r m : ℕ)

def aevalAevalIdentity : Pt p (Fin 7) (idealMvPowerSeries K (arithmeticInProof_2 r m)) := fun j => aeval (aevalIdentity p (arithmeticInProof_2 r m) K) (rel r j)
def aevalAevalIdentity_8 : Pt p (Fin 7 × Fin d) (idealMvPowerSeries K (arithmeticInProof_59 d r m)) :=
  fun x => aeval (fun y => aevalIdentity p (arithmeticInProof_59 d r m) K (y, x.2)) (rel r x.1)
def submoduleInProof_76 (k : ℕ) : Submodule K (idealMvPowerSeries K (arithmeticInProof_2 r m)) := submoduleInProof_15 p K (m + 1) k (aevalAevalIdentity p K r m)
def submoduleInProof_128 (k : ℕ) : Submodule K (idealMvPowerSeries K (arithmeticInProof_59 d r m)) := submoduleInProof_15 p K (m + 1) k (aevalAevalIdentity_8 p K d r m)
def boxInProof_3 (i : Fin d) : idealMvPowerSeries K (arithmeticInProof_2 r m) →ₐ[K] idealMvPowerSeries K (arithmeticInProof_59 d r m) :=
  ev (p := p) K (arithmeticInProof_2 r m) (fun y => aevalIdentity p (arithmeticInProof_59 d r m) K (y, i))
def aevalIdentityCoeffGt : Pt p (Fin 2) (idealMvPowerSeries K (arithmeticInProof_2 r m)) :=
  ![aevalIdentity p (arithmeticInProof_2 r m) K LtImpl.coeffGt ^ r * aevalIdentity p (arithmeticInProof_2 r m) K LtImpl.aevalEqCoeff, aevalIdentity p (arithmeticInProof_2 r m) K LtImpl.eighthPowerDifference ^ r * aevalIdentity p (arithmeticInProof_2 r m) K LtImpl.b0Impl]
def grpOver_2 (y : LtImpl r) : idealMvPowerSeries K (arithmeticInProof_2 r m) := grpOver p (arithmeticInProof_2 r m) K (X y)
end

section
variable (K : Type) [Field K] (d r : ℕ)
def mvPolynomialInProof_63 (h : MvPolynomial (Fin 2) K) (i : Fin d) : MvPolynomial (LtImpl r × Fin d) K :=
  aeval ![X (LtImpl.a, i), X (LtImpl.c, i) - X (LtImpl.a, i)] h
def subgroupEquivMvPolynomial (κ : ℕ) (i : Fin d) : ℕ := subgroupEquiv d κ ((i : ℕ) + 1)
def mvPolynomialInProof_82 (κ δ : ℕ) (i : Fin d) : MvPolynomial (LtImpl r × Fin d) K :=
  X (LtImpl.c, i) ^ δ * X (LtImpl.m, i) ^ subgroupEquivMvPolynomial d κ i * (∏ i' ∈ Finset.univ.erase i, X (LtImpl.c, i')) ^ subgroupEquivMvPolynomial d κ i
def mvPolynomialInProof_43 (h : MvPolynomial (Fin 2) K) (κ δ j : ℕ) : MvPolynomial (LtImpl r × Fin d) K :=
  (∏ i ∈ Finset.univ.filter (fun i : Fin d => j ≤ (i : ℕ)), mvPolynomialInProof_63 K d r h i) *
    ∏ i ∈ Finset.univ.filter (fun i : Fin d => (i : ℕ) < j), mvPolynomialInProof_82 K d r κ δ i
def mvPolynomialInProof_297 (j : Fin 7) (i : Fin d) : MvPolynomial (LtImpl r × Fin d) K :=
  rename (fun y => (y, i)) (map (Int.castRingHom K) (rel r j))
end

def submoduleUniv_2 (r s l m : ℕ) : ℕ := submoduleInProof_26 m * ((r - 1) * l - s * r)
def submoduleUniv_3 (r s l m : ℕ) : ℕ := 3 * (6 * r ^ 4) * (2 * submoduleInProof_26 m * (l + s))
def univErase_4 (d κ δ : ℕ) (i : Fin d) : ℕ := δ + ∑ i' ∈ Finset.univ.erase i, subgroupEquivMvPolynomial d κ i'
def arithmeticInProof_115 (d κ : ℕ) (i : Fin d) : ℕ := subgroupEquivMvPolynomial d κ i

end Arithmetic.A
