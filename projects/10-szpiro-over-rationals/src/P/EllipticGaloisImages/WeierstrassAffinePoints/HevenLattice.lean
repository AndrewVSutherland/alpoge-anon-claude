module

public import P.EllipticGaloisImages.WeierstrassAffinePoints.CorollariesCondition2

@[expose] public section

namespace Corollaries

private lemma mulMemLattice_5 {L : PeriodPair} {x : ℂ} (hx : x ∈ L.lattice) :
    2 * x ∈ L.lattice := by
  simpa [two_mul] using add_mem hx hx

private lemma xMemLattice (dualInProof_78 : PeriodPairLatticeConditionCondition) {L L' : PeriodPair} {s : Finset ℂ}
    (hAevalIdentity_6 : LatticeCondition L L' s) (heven : Even s.card) {x : ℂ} (hx : x ∈ L'.lattice)
    (hMulMemLattice : 2 * x ∈ L.lattice) : x ∈ L.lattice := by
  obtain ⟨k, hk⟩ := heven
  have hmul := dualInProof_78 L L' s hAevalIdentity_6 x hx
  have hsub := sub_mem hmul (Submodule.smul_mem L.lattice (k : ℤ) hMulMemLattice)
  convert hsub using 1
  rw [hk, zsmul_eq_mul]
  push_cast
  ring

private lemma addNotMemLattice_2 (L : PeriodPair) :
    L.ω₁ / 2 + L.ω₂ / 2 ∉ L.lattice := by
  have h := (L.mul_ω₁_add_mul_ω₂_mem_lattice (α := 1 / 2) (β := 1 / 2)).not.mpr (by norm_num)
  rwa [show ((1 / 2 : ℚ) : ℂ) * L.ω₁ + ((1 / 2 : ℚ) : ℂ) * L.ω₂ = L.ω₁ / 2 + L.ω₂ / 2 by
    push_cast; ring] at h

theorem hevenLattice_3 : CorollariesCondition_314 := by
  intro dualInProof_78 placeInProof_33 argumentInProof_16 L L' s hle heven hs hinj hcov
  have hAevalIdentity_6 : LatticeCondition L L' s := ⟨hle, hs, hinj, hcov⟩
  set a := L.ω₁ / 2
  set b := L.ω₂ / 2
  have h2aImpl : 2 * a ∈ L.lattice := by simpa [a, mul_div_cancel₀] using L.ω₁_mem_lattice
  have h2b : 2 * b ∈ L.lattice := by simpa [b, mul_div_cancel₀] using L.ω₂_mem_lattice
  have ha : a ∉ L.lattice := L.ω₁_div_two_notMem_lattice
  have hb : b ∉ L.lattice := L.ω₂_div_two_notMem_lattice
  have hab : a + b ∉ L.lattice := addNotMemLattice_2 L
  have hLatticeEqMulAdd : 2 * (a + b) ∈ L.lattice := by rw [mul_add]; exact add_mem h2aImpl h2b
  have hnot : ∀ c, 2 * c ∈ L.lattice → c ∉ L.lattice → c ∉ L'.lattice := fun c h2InProof_4 hc hc' ↦
    hc (xMemLattice dualInProof_78 hAevalIdentity_6 heven hc' h2InProof_4)
  set z := L'.ω₁ / 4
  have hz : 2 * z ∉ L'.lattice := by
    rw [show 2 * z = L'.ω₁ / 2 by ring]
    exact L'.ω₁_div_two_notMem_lattice
  have hzcImpl : ∀ c, 2 * c ∈ L'.lattice → z + c ∉ L'.lattice := fun c hc h ↦ hz (by
    convert sub_mem (mulMemLattice_5 h) hc using 1
    ring)
  have hzt : ∀ t ∈ s, 2 * (z + t) ∉ L.lattice := fun t ht h ↦ hz (by
    convert sub_mem (hle h) (mulMemLattice_5 (hs t ht).1) using 1
    ring)
  have hT := fun c hc ↦ placeInProof_33 L L' s hAevalIdentity_6 heven (z + c) (hzcImpl c hc)
  have h0 := placeInProof_33 L L' s hAevalIdentity_6 heven z (by simpa using hzcImpl 0 (by simp))
  have hprodImpl := congrArg₂ (· * ·) (congrArg₂ (· * ·) (congrArg₂ (· * ·) h0 (hT a (hle h2aImpl)))
    (hT b (hle h2b))) (hT (a + b) (hle hLatticeEqMulAdd))
  have htermImpl : ∀ t ∈ s, L.derivWeierstrassP (z + t) * L.derivWeierstrassP (z + a + t) *
      L.derivWeierstrassP (z + b + t) * L.derivWeierstrassP (z + (a + b) + t) =
        corollariesInProof_11 L := fun t ht ↦ by
    rw [add_right_comm z a, add_right_comm z b, add_right_comm z (a + b)]
    exact argumentInProof_16 L a b h2aImpl h2b ha hb hab (z + t) (hzt t ht)
  have hL := argumentInProof_16 L a b h2aImpl h2b ha hb hab z (fun h ↦ hz (hle h))
  have hL' := argumentInProof_16 L' a b (hle h2aImpl) (hle h2b) (hnot a h2aImpl ha) (hnot b h2b hb)
    (hnot (a + b) hLatticeEqMulAdd hab) z hz
  change corollariesInProof_11 L' * _ = corollariesInProof_11 L ^ _
  rw [← hL', pow_succ (corollariesInProof_11 L) s.card,
    ← Finset.prod_const (b := corollariesInProof_11 L), ← Finset.prod_congr rfl htermImpl, ← hL]
  simp only [Finset.prod_mul_distrib]
  linear_combination -hprodImpl

end Corollaries
