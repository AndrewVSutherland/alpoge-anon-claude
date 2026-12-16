module

public import P.EllipticGaloisImages.WeierstrassAffinePoints.CorollariesCondition3

@[expose] public section

namespace Corollaries

open WeierstrassCurve

theorem hdescHbasis : CorollariesCondition_476 := by
  classical
  intro hmapImpl hdesc hbasis ⟨_, hC⟩ F _ _ W p _ hΔ hp3
  have hp : p.Prime := Fact.out
  let σ : F →+* ℂ := (IsAlgClosed.lift : F →ₐ[ℚ] ℂ).toRingHom
  let _ : Algebra F ℂ := σ.toAlgebra
  let ι : AlgebraicClosure F →ₐ[F] ℂ := IsAlgClosed.lift
  let Φ := Affine.Point.map (W' := W) ι
  have hΦ : Function.Injective Φ := Affine.Point.map_injective _
  have hBaseChangeDistinct_5 : (W.baseChange ℂ).Δ ≠ 0 := by
    rw [baseChange, map_Δ]
    exact (map_ne_zero _).2 hΔ
  obtain ⟨-, s, hs, hcard, hprodImpl⟩ := hC (W.baseChange ℂ) p hBaseChangeDistinct_5 hp hp3
  have isOfFinAddOrderInProof_6 (T : (W.baseChange ℂ).toAffine.Point) : p • T = 0 ↔ T ∈ insert 0 s := by
    rw [Finset.mem_insert, hs, addOrderOf_eq_prime_iff]
    by_cases h : T = 0
    · simp [h]
    · simp [h]
  have hfin : {T : (W.baseChange ℂ).toAffine.Point | p • T = 0}.Finite :=
    (insert 0 s).finite_toSet.subset fun T hT => (isOfFinAddOrderInProof_6 T).1 hT
  have hlift (T : (W.baseChange ℂ).toAffine.Point) (hT : p • T = 0) :
      ∃ T' : AlgebraMapCarrier W, p • T' = 0 ∧ Φ T' = T := by
    obtain ⟨T', rfl⟩ := hdesc F ι W p hfin T hT
    exact ⟨T', hΦ (by rw [map_nsmul, hT, map_zero]), rfl⟩
  have hHAIdentity : Nat.card {T : AlgebraMapCarrier W // p • T = 0} = p ^ 2 := by
    let φ (T : {T : AlgebraMapCarrier W // p • T = 0}) :
        {T : (W.baseChange ℂ).toAffine.Point // p • T = 0} :=
      ⟨Φ T, by rw [← map_nsmul, T.2, map_zero]⟩
    have hφ : Function.Bijective φ := by
      refine ⟨fun T T' h => Subtype.ext (hΦ (congrArg Subtype.val h)), fun T => ?_⟩
      obtain ⟨T', hT', hHTHlift⟩ := hlift T T.2
      exact ⟨⟨T', hT'⟩, Subtype.ext hHTHlift⟩
    have h0 : (0 : (W.baseChange ℂ).toAffine.Point) ∉ s := by
      rw [hs, addOrderOf_zero]
      exact hp.one_lt.ne
    rw [Nat.card_congr (Equiv.ofBijective φ hφ), Nat.card_congr (Equiv.subtypeEquivRight isOfFinAddOrderInProof_6),
      Nat.card_eq_finsetCard, Finset.card_insert_of_notMem h0, hcard]
    exact Nat.sub_add_cancel (Nat.one_le_pow _ _ hp.pos)
  obtain ⟨e, he, hrange⟩ := hbasis (AlgebraMapCarrier W) p hHAIdentity
  have hpvImpl (v : Fin 2 → ZMod p) : p • v = 0 := by
    ext i
    simp [nsmul_eq_mul]
  refine ⟨e, ⟨he, hrange⟩, ι.injective ?_⟩
  rw [map_mul, map_pow, map_natCast, map_prod, map_one, ← hprodImpl]
  congr 1
  refine Finset.prod_bij (fun v _ => Φ (e v)) (fun v hvImpl => ?_) (fun v _ w _ h => he (hΦ h))
    (fun T hT => ?_) (fun v _ => (hmapImpl F _ ℂ W ι p (e v)).symm)
  · rw [hs, addOrderOf_eq_prime_iff, ← map_nsmul, ← map_nsmul, hpvImpl, map_zero, map_zero]
    refine ⟨rfl, fun h => (Finset.mem_erase.1 hvImpl).1 (he (hΦ ?_))⟩
    rw [h, map_zero, map_zero]
  · obtain ⟨T', hT', rfl⟩ := hlift T ((isOfFinAddOrderInProof_6 T).2 (Finset.mem_insert_of_mem hT))
    obtain ⟨v, rfl⟩ := hrange T' hT'
    refine ⟨v, Finset.mem_erase.2 ⟨fun hvImpl => ?_, Finset.mem_univ v⟩, rfl⟩
    rw [hvImpl, map_zero, map_zero, hs, addOrderOf_zero] at hT
    exact hp.one_lt.ne hT

end Corollaries
