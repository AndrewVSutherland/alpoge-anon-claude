module
public import P.EllipticGaloisImages.WeierstrassPFunction.WeierstrassPIdentity

@[expose] public section

namespace Corollaries.LargeModPImage

open AbcStatement IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix Polynomial
open scoped MatrixGroups Classical NNReal

variable {L L' : PeriodPair} {s : Finset ℂ}

private lemma subMemLattice_8 (hs : LatticeCondition L L' s) {t : ℂ} (ht : t ∈ s) :
    ∃ u ∈ s, -t - u ∈ L.lattice := by
  rcases hs.2.2.2 (-t) (neg_mem (hs.2.1 t ht).1) with h | h
  · exact absurd (by simpa using neg_mem h) (hs.2.1 t ht).2
  · exact h

private lemma weierstrassPIdentity_28 {t u : ℂ} (h : -t - u ∈ L.lattice) :
    L.weierstrassP u = L.weierstrassP t ∧ L.derivWeierstrassP u = -L.derivWeierstrassP t := by
  have e : u = -t - (-t - u) := by ring
  constructor
  · calc L.weierstrassP u = L.weierstrassP (-t - (-t - u)) := congrArg _ e
      _ = L.weierstrassP (-t) := L.weierstrassP_sub_coe (-t) ⟨-t - u, h⟩
      _ = L.weierstrassP t := L.weierstrassP_neg t
  · calc L.derivWeierstrassP u = L.derivWeierstrassP (-t - (-t - u)) := congrArg _ e
      _ = L.derivWeierstrassP (-t) := L.derivWeierstrassP_sub_coe (-t) ⟨-t - u, h⟩
      _ = -L.derivWeierstrassP t := L.derivWeierstrassP_neg t

private lemma derivWeierstrassPEqZero_9 (hs : LatticeCondition L L' s) (x : ℂ) :
    ∑ t ∈ s, L.derivWeierstrassP t / (2 * (x - L.weierstrassP t) ^ 2) = 0 := by
  have hodd : ∀ t u : ℂ, -t - u ∈ L.lattice →
      L.derivWeierstrassP u / (2 * (x - L.weierstrassP u) ^ 2) =
        -(L.derivWeierstrassP t / (2 * (x - L.weierstrassP t) ^ 2)) := by
    intro t u h
    obtain ⟨h₁, h₂⟩ := weierstrassPIdentity_28 h
    rw [h₁, h₂, neg_div]
  refine Finset.sum_involution (fun t ht ↦ (subMemLattice_8 hs ht).choose) ?_ ?_ ?_ ?_
  · intro t ht
    rw [hodd t _ (subMemLattice_8 hs ht).choose_spec.2, add_neg_cancel]
  · intro t ht hNeInProof heq
    have h := hodd t _ (subMemLattice_8 hs ht).choose_spec.2
    rw [heq] at h
    exact hNeInProof (by linear_combination h / 2)
  · intro t ht
    exact (subMemLattice_8 hs ht).choose_spec.1
  · intro t ht
    have hu := (subMemLattice_8 hs ht).choose_spec
    have hvImpl := (subMemLattice_8 hs hu.1).choose_spec
    refine hs.2.2.1 _ hvImpl.1 t ht ?_
    have e : (subMemLattice_8 hs hu.1).choose - t =
        (-(subMemLattice_8 hs ht).choose - t) -
          (-(subMemLattice_8 hs ht).choose - (subMemLattice_8 hs hu.1).choose) := by
      ring
    rw [e]
    refine L.lattice.sub_mem ?_ hvImpl.2
    convert hu.2 using 1
    ring

theorem weierstrassPIdentity_11 (hs : LatticeCondition L L' s)
    {z : ℂ} (hz : z ∉ L.lattice) (hNeInProof : ∀ t ∈ s, L.weierstrassP z ≠ L.weierstrassP t) :
    L'.weierstrassP z = corollariesInProof_105 L.weierstrassP
      (fun t ↦ (4 * L.weierstrassP t ^ 3 - L.g₂ * L.weierstrassP t - L.g₃) / 2)
      (fun t ↦ (12 * L.weierstrassP t ^ 2 - L.g₂) / 4) s (L.weierstrassP z) := by
  have htermImpl : ∀ t ∈ s, L.weierstrassP (z - t) - L.weierstrassP t =
      ((4 * L.weierstrassP t ^ 3 - L.g₂ * L.weierstrassP t - L.g₃) / 2 /
          (L.weierstrassP z - L.weierstrassP t) ^ 2 +
        (12 * L.weierstrassP t ^ 2 - L.g₂) / 4 / (L.weierstrassP z - L.weierstrassP t)) +
      L.derivWeierstrassP z *
        (L.derivWeierstrassP t / (2 * (L.weierstrassP z - L.weierstrassP t) ^ 2)) := by
    intro t ht
    have h := sub_ne_zero.mpr (hNeInProof t ht)
    rw [weierstrassPIdentity_9 L hz (hs.2.1 t ht).2 (hNeInProof t ht)]
    field_simp
  rw [weierstrassPIdentity_5 hs, corollariesInProof_105, Finset.sum_congr rfl htermImpl, Finset.sum_add_distrib,
    ← Finset.mul_sum, derivWeierstrassPEqZero_9 hs, mul_zero, add_zero]

end Corollaries.LargeModPImage
