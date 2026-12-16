import P.PointedCurveHeights.ExplicitDiscriminantFamilies.RootSetDiscr

noncomputable section

open NumberField Module Polynomial

namespace Arithmetic.MilnorWood.CosSinDistCondition
open CoversAndRothBounds

theorem prodIdentity_17 {K : Type} [Field K] {f : K[X]} (hm : f.Monic) (hs : f.Splits) {d : ℕ}
    (hd : f.natDegree = d) : ∃ α : Fin d → K, f = ∏ i, (X - C (α i)) := by
  have hlen : f.roots.toList.length = d := by
    rw [Multiset.length_toList, ← hs.natDegree_eq_card_roots, hd]
  subst hlen
  refine ⟨fun i => f.roots.toList[(i : ℕ)], ?_⟩
  rw [Fin.prod_univ_fun_getElem f.roots.toList fun a => X - C a, ← Multiset.prod_coe, ← Multiset.map_coe,
    Multiset.coe_toList]
  exact hs.eq_prod_roots_of_monic hm

theorem leadingCoeffMapOne {R K : Type} [CommRing R] [Field K] [Algebra R K] {f : R[X]} (hm : f.Monic) {d : ℕ}
    {α : Fin d → K} (h : f.map (algebraMap R K) = ∏ i, (X - C (α i))) : AlgebraMapLeadingCoeffCondition f α := by
  rw [AlgebraMapLeadingCoeffCondition, hm.leadingCoeff, map_one, C_1, one_mul, h]

theorem finsuppMembershipIdentity {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) (n : ℕ) (u : R) :
    (finsuppMembership n u).map φ = finsuppMembership n (φ u) := by
  simp [finsuppMembership, Polynomial.map_pow]

variable {F : Type} [Field F] [NumberField F]

theorem oneBound_61 (w : FinitePlace F) (k : ℕ) : w k ≤ 1 :=
  IsNonarchimedean.apply_natCast_le_one (f := w) (apply_nonneg w 1 |>.trans' (map_zero w).le) (map_one w) w.add_le

theorem powEqOne_15 (w : FinitePlace F) (n j : ℕ) (h : w (2 * n : ℕ) = 1) : w (n * 2 ^ j) = 1 := by
  have h₁ := oneBound_61 w 2
  have h₂ := oneBound_61 w n
  rw [Nat.cast_mul, map_mul] at h
  have h₃ : w (2 : ℕ) = 1 := by nlinarith [apply_nonneg w ((2 : ℕ) : F), apply_nonneg w (n : F)]
  rw [h₃, one_mul] at h
  rw [Nat.cast_ofNat] at h₃
  rw [map_mul, map_pow, h, h₃, one_pow, one_mul]

end Arithmetic.MilnorWood.CosSinDistCondition
