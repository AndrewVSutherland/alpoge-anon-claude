module
public import P.EllipticGaloisImages.WeierstrassPFunction.ToAffinePoint

@[expose] public section

namespace Corollaries

open WeierstrassCurve WeierstrassCurve.Affine

private theorem addIdentityAddZeroEq (hF : PeriodPairLatticeCondition) {W : WeierstrassCurve ℂ}
    {L : PeriodPair} (hL : CorollariesCondition_2 W L) {z w : ℂ} (h : z - w ∈ L.lattice) :
    toAffinePoint_3 W L z = toAffinePoint_3 W L w := by
  have hzw := addIdentity_42 hF hL w (z - w)
  rwa [show w + (z - w) = z by ring, (latticeIff_2 hF hL _).2 h, add_zero] at hzw

theorem toAffineIdentity_6 (hF : PeriodPairLatticeCondition) {W : WeierstrassCurve ℂ} {L : PeriodPair}
    (hL : CorollariesCondition_2 W L) {n : ℕ} (hn : 0 < n) :
    {P : W.toAffine.Point | n • P = 0}.Finite := by
  refine (Set.finite_range fun differentiableOnIdentity : Fin n × Fin n =>
    toAffinePoint_3 W L (((differentiableOnIdentity.1 : ℕ) : ℂ) * L.ω₁ / n + ((differentiableOnIdentity.2 : ℕ) : ℂ) * L.ω₂ / n)).subset ?_
  intro P hP
  obtain ⟨z, rfl⟩ := surjectiveInProof_3 hF hL P
  have hnz : (n : ℂ) * z ∈ L.lattice := by
    rw [← latticeIff_2 hF hL, ← nsmul_eq_mul]
    have hmapImpl := map_nsmul (toAffinePoint_13 hF hL) n z
    exact hmapImpl.trans hP
  obtain ⟨a, b, hab⟩ := PeriodPair.mem_lattice.mp hnz
  have hn' : (n : ℤ) ≠ 0 := by exact_mod_cast hn.ne'
  have hnCImpl : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have ha0 := Int.emod_nonneg a hn'
  have hb0Impl := Int.emod_nonneg b hn'
  have ha1Impl := Int.emod_lt_of_pos a (by exact_mod_cast hn : (0 : ℤ) < n)
  have hb1 := Int.emod_lt_of_pos b (by exact_mod_cast hn : (0 : ℤ) < n)
  refine ⟨(⟨(a % n).toNat, by omega⟩, ⟨(b % n).toNat, by omega⟩), ?_⟩
  apply addIdentityAddZeroEq hF hL
  rw [PeriodPair.mem_lattice]
  refine ⟨-(a / n), -(b / n), ?_⟩
  have ha : (a : ℂ) = n * ((a / n : ℤ) : ℂ) + ((a % n : ℤ) : ℂ) := by
    have h := congrArg (Int.cast (R := ℂ)) (Int.emod_add_mul_ediv a n)
    push_cast at h
    linear_combination -h
  have hb : (b : ℂ) = n * ((b / n : ℤ) : ℂ) + ((b % n : ℤ) : ℂ) := by
    have h := congrArg (Int.cast (R := ℂ)) (Int.emod_add_mul_ediv b n)
    push_cast at h
    linear_combination -h
  have hca : (((a % n).toNat : ℕ) : ℂ) = ((a % n : ℤ) : ℂ) := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg ha0]
  have hcb : (((b % n).toNat : ℕ) : ℂ) = ((b % n : ℤ) : ℂ) := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg hb0Impl]
  simp only [hca, hcb]
  push_cast
  rw [ha, hb] at hab
  field_simp
  linear_combination -hab

end Corollaries
