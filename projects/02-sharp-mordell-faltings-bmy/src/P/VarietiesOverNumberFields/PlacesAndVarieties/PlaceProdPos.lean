module
public import P.VarietiesOverNumberFields.RegularFunctions.ArithmeticCondition

@[expose] public section

noncomputable section
namespace Arithmetic.CompleteVarieties
open NumberField Module

namespace ArithmeticCondition_307

private def placeInProof_10 {k : Type} [Field k] [NumberField k] : Place k → ℕ
  | .inl _ => 1
  | .inr v => Ideal.absNorm v.maximalIdeal.asIdeal

private lemma placePos {k : Type} [Field k] [NumberField k] (v : Place k) : 0 < placeInProof_10 v := by
  cases v with
  | inl _ => exact one_pos
  | inr v => exact one_pos.trans (NumberField.HeightOneSpectrum.one_lt_absNorm v.maximalIdeal)

private lemma maxNeOne {a : ℝ} (ha : a < 1) : max a a⁻¹ ≠ 1 := by
  rcases le_or_gt a 0 with h | h
  · exact ne_of_lt (max_lt (by linarith) (by linarith [inv_nonpos.mpr h]))
  · exact ne_of_gt (lt_max_of_lt_right ((one_lt_inv₀ h).mpr ha))

private lemma oneBound_13 {F : Type} [Field F] [NumberField F] (w : FinitePlace F) (n : ℕ) :
    w (n : F) ≤ 1 := by
  rw [← FinitePlace.norm_embedding_eq, ← map_natCast (algebraMap (𝓞 F) F) n]
  exact FinitePlace.norm_le_one F _ _

private lemma placeLtOne {k : Type} [Field k] [NumberField k] (S : Finset (Place k)) (v : FinitePlace k)
    (hvImpl : (.inr v : Place k) ∈ S) : Place.norm (.inr v) ((∏ u ∈ S, placeInProof_10 u : ℕ) : k) < 1 := by
  obtain ⟨m, hm⟩ := Finset.dvd_prod_of_mem placeInProof_10 hvImpl
  change v _ < 1
  rw [← FinitePlace.norm_embedding_eq, ← map_natCast (algebraMap (𝓞 k) k), FinitePlace.norm_lt_one_iff_mem, hm,
    Nat.cast_mul]
  exact Ideal.mul_mem_right _ _ (Ideal.absNorm_mem _)

private lemma notPlaceInr {k F : Type} [Field k] [NumberField k] [Field F] [NumberField F] [Algebra k F]
    (w : FinitePlace F) (v : InfinitePlace k) : ¬ Place.LiesOver (.inr w) (.inl v) := by
  intro h
  have hvImpl : Place.norm (.inl v) ((2 : ℕ) : k)⁻¹ < 1 := by
    change v _ ^ v.mult < 1
    rw [map_inv₀, InfinitePlace.map_natCast]
    exact pow_lt_one₀ (by positivity) (by norm_num) InfinitePlace.mult_ne_zero
  have hw := (h _).mpr hvImpl
  change w _ < 1 at hw
  rw [map_inv₀, map_natCast, map_inv₀] at hw
  have h2 : 0 < w ((2 : ℕ) : F) := FinitePlace.pos_iff.mpr (by norm_num)
  have := oneBound_13 w 2
  rw [inv_lt_one₀ h2] at hw
  linarith

end ArithmeticCondition_307

open ArithmeticCondition_307 in
theorem placeProdPos : ArithmeticCondition_307 := by
  classical
  intro hL k _ _ S
  let R : ℕ+ := ⟨∏ v ∈ S, placeInProof_10 v, Finset.prod_pos fun v _ => placePos v⟩
  refine ⟨2 * finrank ℚ k * Real.log ((R : ℕ) : ℝ), fun F _ _ _ T hT => ?_⟩
  obtain ⟨-, hbdImpl, hfin, hsum, -⟩ := hL F
  have houseNonneg : ∀ w : Place F, 0 ≤ Real.log (w.bound R) := fun w => Real.log_nonneg (hbdImpl w R R).1
  have htermImpl : ∀ w ∈ T, w.logNorm ≤ Real.log (w.bound R) := by
    intro w hw
    cases w with
    | inl w => exact houseNonneg _
    | inr w =>
      refine (hbdImpl _ R R).2.2.2 ?_
      obtain ⟨v, hvSImpl, hvImpl⟩ := hT _ hw
      cases v with
      | inl v => exact absurd hvImpl (notPlaceInr w v)
      | inr v =>
        have hlt := (hvImpl _).mpr (placeLtOne S v hvSImpl)
        rw [map_natCast] at hlt
        exact maxNeOne hlt
  have hR : ((R : ℕ) : F) ≠ 0 := Nat.cast_ne_zero.mpr R.ne_zero
  have hsupp : (fun w : Place F => Real.log (w.bound R)).support ⊆ ↑((hfin _ hR).1.toFinset ∪ T) := by
    intro w hw
    refine Finset.mem_coe.mpr (Finset.mem_union_left _ ((Set.Finite.mem_toFinset _).mpr ?_))
    intro h1
    apply hw
    simp [Place.bound, h1]
  calc ∑ w ∈ T, w.logNorm ≤ ∑ w ∈ T, Real.log (w.bound R) := Finset.sum_le_sum htermImpl
    _ ≤ ∑ w ∈ (hfin _ hR).1.toFinset ∪ T, Real.log (w.bound R) :=
        Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_right fun w _ _ => houseNonneg w
    _ = ∑ᶠ w : Place F, Real.log (w.bound R) := (finsum_eq_sum_of_support_subset _ hsupp).symm
    _ = 2 * finrank ℚ k * Real.log ((R : ℕ) : ℝ) * finrank k F := by
        rw [hsum, ← Module.finrank_mul_finrank ℚ k F]
        push_cast
        ring

end Arithmetic.CompleteVarieties
