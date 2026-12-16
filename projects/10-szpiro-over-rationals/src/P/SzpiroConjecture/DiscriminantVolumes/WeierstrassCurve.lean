module

public import P.SzpiroConjecture.DiscriminantVolumes.NegCubicDiscr
public import Mathlib.AlgebraicGeometry.EllipticCurve.Weierstrass
public import Mathlib.NumberTheory.LSeries.RiemannZeta

@[expose] public section

namespace Corollaries.ConductorCountBounds

def weierstrassCurve_28 (A B : ℤ) : WeierstrassCurve ℚ := ⟨0, 0, 0, A, B⟩

theorem weierstrassCurveEqMul_5 (A B : ℤ) : (weierstrassCurve_28 A B).Δ = -16 * negCubicDiscr A B := by
  simp [weierstrassCurve_28, negCubicDiscr, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]; ring

theorem weierstrassCurveIdentity_23 (A B : ℤ) [(weierstrassCurve_28 A B).IsElliptic] :
    (weierstrassCurve_28 A B).j = corollariesInProof_92 A B := by
  have h : (weierstrassCurve_28 A B).Δ ≠ 0 := (weierstrassCurve_28 A B).isUnit_Δ.ne_zero
  have h2 : (negCubicDiscr A B : ℚ) ≠ 0 := by rw [weierstrassCurveEqMul_5] at h; simpa using h
  rw [WeierstrassCurve.j, Units.val_inv_eq_inv_val, WeierstrassCurve.coe_Δ', weierstrassCurveEqMul_5,
    corollariesInProof_92]
  simp [weierstrassCurve_28, WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄]
  field_simp
  ring

theorem riemannZetaIdentity_2 : (corollariesInProof_44 : ℂ) = riemannZeta 10 := by
  rw [zeta_eq_tsum_one_div_nat_add_one_cpow (by norm_num), corollariesInProof_44]
  push_cast
  refine tsum_congr fun n => ?_
  rw [show (10 : ℂ) = ((10 : ℕ) : ℂ) by norm_num, Complex.cpow_natCast]

theorem powDivisibility_99 (A B : ℤ) (hD : negCubicDiscr A B ≠ 0) :
    gcdNatAbs_2 A B ^ 2 ∣ natAbsPrimeFactors_2 A B := by
  unfold gcdNatAbs_2 natAbsPrimeFactors_2
  rw [← Finset.prod_pow]
  have hm : ∀ p ∈ (Nat.gcd A.natAbs B.natAbs).primeFactors, (p : ℤ) ∣ A ∧ (p : ℤ) ∣ B :=
    fun p hp =>
      ⟨Int.natCast_dvd.2 ((Nat.dvd_of_mem_primeFactors hp).trans (Nat.gcd_dvd_left _ _)),
        Int.natCast_dvd.2 ((Nat.dvd_of_mem_primeFactors hp).trans (Nat.gcd_dvd_right _ _))⟩
  rw [Finset.prod_congr rfl (g := fun p : ℕ => if (p : ℤ) ∣ A then p ^ 2 else p)
    fun p hp => by simp [(hm p (Finset.mem_filter.1 hp).1).1]]
  refine Finset.prod_dvd_prod_of_subset _ _ _ fun p hp => ?_
  obtain ⟨h1, h2, _⟩ := Finset.mem_filter.1 hp
  refine Finset.mem_filter.2 ⟨Nat.mem_primeFactors.2 ⟨Nat.prime_of_mem_primeFactors h1, ?_,
    Int.natAbs_ne_zero.2 hD⟩, h2⟩
  refine Int.natCast_dvd.1 (dvd_add ?_ ?_)
  · exact (dvd_pow (hm p h1).1 (by norm_num)).mul_left _
  · exact (dvd_pow (hm p h1).2 (by norm_num)).mul_left _

end Corollaries.ConductorCountBounds
