module
public import P.EllipticGaloisImages.WeierstrassAffinePoints.Subgroup
public import P.EllipticGaloisImages.WeierstrassAffinePoints.HTToAffine

@[expose] public section

namespace Corollaries

open IsDedekindDomain NumberField WeierstrassCurve Module

private theorem zModNeZero_40 (p : ℕ) [Fact p.Prime] (c : Option (ZMod p))
    (k : (ZMod p)ˣ) : (k : ZMod p) • zMod_53 p c ≠ 0 := by
  intro h
  cases c with
  | none => simpa [zMod_53] using congrFun h 1
  | some t => simpa [zMod_53] using congrFun h 0

private theorem bijOnMatrix (p : ℕ) [Fact p.Prime] :
    Set.BijOn (fun matrixInProof_23 : Option (ZMod p) × (ZMod p)ˣ => (matrixInProof_23.2 : ZMod p) • zMod_53 p matrixInProof_23.1)
      Set.univ (Finset.univ.erase (0 : Fin 2 → ZMod p) : Set (Fin 2 → ZMod p)) := by
  refine ⟨fun matrixInProof_23 _ => ?_, fun matrixInProof_23 _ computableInProof_146 _ h => ?_, fun v hvImpl => ?_⟩
  · simpa using zModNeZero_40 p matrixInProof_23.1 matrixInProof_23.2
  · obtain ⟨c, k⟩ := matrixInProof_23
    obtain ⟨c', k'⟩ := computableInProof_146
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    rcases c with _ | t <;> rcases c' with _ | t' <;>
      simp only [zMod_53, Fin.isValue, Pi.smul_apply, Matrix.cons_val_zero, smul_eq_mul, mul_zero,
        mul_one, Matrix.cons_val_one, Matrix.cons_val_fin_one, Prod.mk.injEq, true_and,
        reduceCtorEq, false_and, Units.ne_zero, Option.some.injEq] at h0 h1 ⊢
    · exact Units.ext h1
    · exact k'.ne_zero h0.symm
    · exact ⟨mul_left_cancel₀ k'.ne_zero (h0 ▸ h1), Units.ext h0⟩
  · have hv0Impl : v ≠ 0 := by simpa using hvImpl
    by_cases h0 : v 0 = 0
    · have h1 : v 1 ≠ 0 := by
        intro h1
        exact hv0Impl (funext fun i => by fin_cases i <;> simp [h0, h1])
      refine ⟨(none, Units.mk0  (v 1) h1), Set.mem_univ _, funext fun i => ?_⟩
      fin_cases i <;> simp [zMod_53, h0]
    · refine ⟨(some (v 1 / v    0), Units.mk0 (v 0) h0), Set.mem_univ _, funext fun i => ?_⟩
      fin_cases i <;> simp [zMod_53, mul_div_cancel₀ _ h0]

open Classical in
private theorem zModIff_16 {F : Type} [Field F]
    {W : WeierstrassCurve F} {p : ℕ} [Fact p.Prime] {e : (Fin 2 → ZMod p) →+ AlgebraMapCarrier W}
    (he : InjectiveRangeCondition W p e) (T : AlgebraMapCarrier W) :
    T ∈ (Finset.univ.erase (0 : Fin 2 → ZMod p)).image e ↔ p • T = 0 ∧ T ≠ 0 := by
  constructor
  · intro hT
    obtain ⟨v, hvImpl, rfl⟩ := Finset.mem_image.mp hT
    refine ⟨?_, fun h => Finset.ne_of_mem_erase hvImpl (he.1 (h.trans (map_zero e).symm))⟩
    rw [← map_nsmul, show p • v = 0 from funext fun i => by simp, map_zero]
  · rintro ⟨h1, h2⟩
    obtain ⟨v, rfl⟩ := AddMonoidHom.mem_range.mp (he.2 T h1)
    exact Finset.mem_image.mpr ⟨v, Finset.mem_erase.mpr
      ⟨fun h => h2 (by rw [h, map_zero]), Finset.mem_univ _⟩, rfl⟩

open Classical in
private theorem univErase_12 {F : Type} [Field F]
    {W : WeierstrassCurve F} {p : ℕ} [Fact p.Prime]
    {e e' : (Fin 2 → ZMod p) →+ AlgebraMapCarrier W}
    (he : InjectiveRangeCondition W p e) (heImpl : InjectiveRangeCondition W p e') :
    ∏ v ∈ Finset.univ.erase (0 : Fin 2 → ZMod p), icoTwoCubic _ p (e v) =
      ∏ v ∈ Finset.univ.erase (0 : Fin 2 → ZMod p), icoTwoCubic _ p (e' v) := by
  rw [← Finset.prod_image he.1.injOn, ← Finset.prod_image heImpl.1.injOn]
  congr 1
  ext T
  rw [zModIff_16 he, zModIff_16 heImpl]

open Classical in
private theorem zModIdentity_362 {F : Type} [Field F]
    {W : WeierstrassCurve F} {p : ℕ} [Fact p.Prime] {e : (Fin 2 → ZMod p) →+ AlgebraMapCarrier W}
    (he : InjectiveRangeCondition W p e) :
    ∏ v ∈ Finset.univ.erase (0 : Fin 2 → ZMod p), icoTwoCubic _ p (e v) =
      ∏ c : Option (ZMod p), icoTwoCubic (W.baseChange (AlgebraicClosure F)) p
        (e (zMod_53 p c)) ^ (p - 1) := by
  have hordImpl (u : Fin 2 → ZMod p) (hu : u ≠ 0) : addOrderOf (e u) = p := by
    refine addOrderOf_eq_prime ?_ fun h => hu (he.1 (h.trans (map_zero e).symm))
    rw [← map_nsmul, show p • u = 0 from funext fun i => by simp, map_zero]
  have hk (c : Option (ZMod p)) (k : (ZMod p)ˣ) :
      icoTwoCubic _ p (e ((k : ZMod p) • zMod_53 p c)) = icoTwoCubic _ p (e (zMod_53 p c)) := by
    have hc : zMod_53 p c ≠ 0 := by simpa using zModNeZero_40 p c 1
    refine hTToAffine _ _ p _ _ Fact.out (hordImpl _ hc)
      (hordImpl _ (zModNeZero_40 p c k))
      (AddSubgroup.mem_zmultiples_iff.mpr ⟨(k : ZMod p).val, ?_⟩)
    rw [natCast_zsmul, ← map_nsmul, ← Nat.cast_smul_eq_nsmul (ZMod p), ZMod.natCast_zmod_val]
  have hb := bijOnMatrix p
  rw [← Finset.prod_nbij (s := Finset.univ) (fun matrixInProof_23 => (matrixInProof_23.2 : ZMod p) • zMod_53 p matrixInProof_23.1)
    (fun matrixInProof_23 _ => hb.mapsTo (Set.mem_univ matrixInProof_23)) (by simpa using hb.injOn) (by simpa using hb.surjOn)
    (fun _ _ => rfl), Finset.univ_product_univ.symm, Finset.prod_product]
  simp only [hk, Finset.prod_const, Finset.card_univ, ZMod.card_units]

open Classical in
theorem algebraicClosureEqOne (hTB : FInProof_2) {F : Type} [Field F] [NumberField F]
    (W : WeierstrassCurve F) (p : ℕ) [Fact p.Prime] (hΔ : W.Δ ≠ 0) (hp : 3 ≤ p)
    (e : (Fin 2 → ZMod p) →+ AlgebraMapCarrier W) (he : InjectiveRangeCondition W p e) :
    (p : AlgebraicClosure F) ^ (12 * (p - 1)) * ∏ c : Option (ZMod p),
      icoTwoCubic (W.baseChange (AlgebraicClosure F)) p (e (zMod_53 p c)) ^ (p - 1) = 1 := by
  obtain ⟨e', heImpl, hprodImpl⟩ := hTB F W p hΔ hp
  rw [← zModIdentity_362 he, univErase_12 he heImpl]
  exact hprodImpl

end Corollaries
