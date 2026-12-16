module

public import P.EffectiveAbelianVarieties.DerivationValuationBounds.Reduce2
public import Mathlib.Algebra.Polynomial.Derivative

@[expose] public section

noncomputable section
namespace Arithmetic.AbelianHeights.RelativeForm.MapSumLtMemValuationSubringIffTheory
open Polynomial
open scoped NNReal

variable {E N : Type*} [Field E] [Field N] [Algebra E N] [FiniteDimensional E N]
  {w : Valuation N ℝ≥0}

private theorem reduceEqResidue (x : w.valuationSubring) :
    reduce w (x : N) = IsLocalRing.residue _ x := by
  unfold reduce
  split_ifs with h
  · rfl
  · exact absurd ((w.mem_valuationSubring_iff _).1 x.2) h

private theorem oneStrictBound_70 {x : w.valuationSubring}
    (hx : IsLocalRing.residue _ x = 0) : w (x : N) < 1 := by
  rw [← reduceEqResidue] at hx
  exact (reduceIffValuation_2 ((w.mem_valuationSubring_iff _).1 x.2)).1 hx

private theorem subLeOne_7 {x z : N} (hx : w x ≤ 1) (hz : w z ≤ 1) : w (x - z) ≤ 1 :=
  (w.map_sub x z).trans (max_le hx hz)

private theorem coeffIdentity_367 {ι F : Type*} [FunLike F N N] [RingHomClass F N N] (φ : F)
    (S : Finset ι) (a : ι → N) (n : ℕ) :
    φ ((∏ q ∈ S, (X - C (a q))).coeff n) = (∏ q ∈ S, (X - C (φ (a q)))).coeff n := by
  change (φ : N →+* N) _ = _
  rw [← coeff_map, Polynomial.map_prod]
  simp

private theorem volumeIdentity_10 {ι : Type*} (S : Finset ι) (a : ι → N) (ha : ∀ q, w (a q) ≤ 1) :
    ∏ q ∈ S, (X - C (a q)) = (∏ q ∈ S, (X - C (⟨a q, (w.mem_valuationSubring_iff _).2 (ha q)⟩ :
      w.valuationSubring))).map w.valuationSubring.subtype := by
  simp [Polynomial.map_prod]

private theorem prodLeOne_4 {ι : Type*} (S : Finset ι) (a : ι → N)
    (ha : ∀ q, w (a q) ≤ 1) (n : ℕ) : w ((∏ q ∈ S, (X - C (a q))).coeff n) ≤ 1 := by
  rw [volumeIdentity_10 S a ha, coeff_map]
  exact (w.mem_valuationSubring_iff _).1 (Subtype.property _)

private theorem coeffLtOne_2 {ι : Type*} (S : Finset ι) (a b : ι → N)
    (ha : ∀ q, w (a q) ≤ 1) (hb : ∀ q, w (b q) ≤ 1)
    (hab : ∀ q ∈ S, reduce w (a q) = reduce w (b q)) (n : ℕ) :
    w ((∏ q ∈ S, (X - C (a q))).coeff n - (∏ q ∈ S, (X - C (b q))).coeff n) < 1 := by
  rw [volumeIdentity_10 S a ha, volumeIdentity_10 S b hb, coeff_map, coeff_map, ← map_sub,
    ValuationSubring.coe_subtype]
  apply oneStrictBound_70
  rw [map_sub, sub_eq_zero, ← coeff_map, ← coeff_map, Polynomial.map_prod, Polynomial.map_prod]
  refine congrArg (fun P : (DepSubalgebraEndDegreeDepData w)[X] => P.coeff n) (Finset.prod_congr rfl fun q hq => ?_)
  simp only [Polynomial.map_sub, map_X, map_C]
  rw [← reduceEqResidue, ← reduceEqResidue]
  exact congrArg (fun c => X - C c) (hab q hq)

private theorem evalLtOne_4 {ι : Type*} {S : Finset ι} {a : ι → N} {y : N}
    (ha : ∀ q, w (a q) ≤ 1) (hy1 : w y ≤ 1) {q0 : ι} (hq0Impl : q0 ∈ S) (h0 : w (y - a q0) < 1) :
    w ((∏ q ∈ S, (X - C (a q))).eval y) < 1 := by
  classical
  simp only [eval_prod, eval_sub, eval_X, eval_C]
  rw [← Finset.mul_prod_erase S (fun q => y - a q) hq0Impl, map_mul, map_prod]
  exact (mul_le_of_le_one_right zero_le
    (Finset.prod_le_one fun q _ => subLeOne_7 hy1 (ha q))).trans_lt h0

private theorem derivativeEqOne {ι : Type*} {S : Finset ι} {a : ι → N} {y : N}
    (ha : ∀ q, w (a q) ≤ 1) (hy1 : w y ≤ 1) {q0 : ι} (hq0Impl : q0 ∈ S) (h0 : w (y - a q0) < 1)
    (hNeInProof : ∀ q ∈ S, q ≠ q0 → ¬ w (y - a q) < 1) :
    w ((∏ q ∈ S, (X - C (a q))).derivative.eval y) = 1 := by
  classical
  rw [derivative_prod_finset, eval_finsetSum, ← Finset.add_sum_erase S _ hq0Impl]
  simp only [derivative_sub, derivative_X, derivative_C, sub_zero, mul_one, eval_prod, eval_sub,
    eval_X, eval_C]
  have main : w (∏ q ∈ S.erase q0, (y - a q)) = 1 := by
    rw [map_prod]
    refine Finset.prod_eq_one fun q hq => ?_
    exact le_antisymm (subLeOne_7 hy1 (ha q))
      (not_lt.1 (hNeInProof q (Finset.mem_of_mem_erase hq) (Finset.ne_of_mem_erase hq)))
  have sumMemSubmodule_2 : w (∑ q ∈ S.erase q0, ∏ b ∈ S.erase q, (y - a b)) < 1 := by
    refine w.map_sum_lt one_ne_zero fun q hq => ?_
    rw [← Finset.mul_prod_erase (S.erase q) (fun b => y - a b)
      (Finset.mem_erase.2 ⟨(Finset.ne_of_mem_erase hq).symm, hq0Impl⟩), map_mul, map_prod]
    exact (mul_le_of_le_one_right zero_le
      (Finset.prod_le_one fun b _ => subLeOne_7 hy1 (ha b))).trans_lt h0
  rw [w.map_add_eq_of_lt_left (main ▸ sumMemSubmodule_2), main]
theorem coeffEqOne_2 {y : N} (hy1 : w y ≤ 1) (hy : ∀ ι ∈ valuationLtOne_11 E w, ι y = y) :
    ∃ P : N[X], (∀ i, w (P.coeff i) ≤ 1 ∧ (∀ ι ∈ valuationLtOne_11 E w, ι (P.coeff i) = P.coeff i) ∧
      ∀ ρ ∈ mvPowerSeriesIdentity E w, w (ρ (P.coeff i) - P.coeff i) < 1) ∧
      w (P.eval y) < 1 ∧ w (P.derivative.eval y) = 1 := by
  classical
  let F : subgroupOfInProof E w → N := fun q => quotientOutInProof_2 E w q y
  have hF1Impl : ∀ q, w (F q) ≤ 1 := fun q => ((quotientOutMembership q) y).trans_le hy1
  have hFI : ∀ q, ∀ ι ∈ valuationLtOne_11 E w, ι (F q) = F q := fun q => algEquivMulApplyMem hy (quotientOutMembership q)
  let one : subgroupOfInProof E w := QuotientGroup.mk (⟨1, (mvPowerSeriesIdentity E w).one_mem⟩ : mvPowerSeriesIdentity E w)
  have honeImpl : F one = y := (quotientOutIdentity_3 (mvPowerSeriesIdentity E w).one_mem hy).trans (AlgEquiv.one_apply y)
  have : Nonempty (subgroupOfInProof E w) := ⟨one⟩
  let r : subgroupOfInProof E w → DepSubalgebraEndDegreeDepData w := fun q => reduce w (F q)
  have valuationAlgebraMap_5 : ∀ p q, r p = r q ↔ w (F p - F q) < 1 := fun p q =>
    reduceIffValuation (hF1Impl p) (hF1Impl q)
  let selImpl : subgroupOfInProof E w → subgroupOfInProof E w := fun q => Function.invFun r (r q)
  have hInrIdentity : ∀ q, r (selImpl q) = r q := fun q => Function.invFun_eq ⟨q, rfl⟩
  let S : Finset (subgroupOfInProof E w) := Finset.univ.image selImpl
  have hSelEqMemImageOfMem : ∀ q, selImpl q ∈ S := fun q => Finset.mem_image_of_mem _ (Finset.mem_univ _)
  have hS : ∀ q ∈ S, selImpl q = q := by
    intro q hq
    obtain ⟨p, -, rfl⟩ := Finset.mem_image.1 hq
    change Function.invFun r (r (selImpl p)) = Function.invFun r (r p)
    rw [hInrIdentity]
  have hinj : ∀ p ∈ S, ∀ q ∈ S, r p = r q → p = q := by
    intro p hp q hq h
    rw [← hS p hp, ← hS q hq]
    change Function.invFun r (r p) = Function.invFun r (r q)
    rw [h]
  have hq0Impl : selImpl one ∈ S := hSelEqMemImageOfMem one
  have h0 : w (y - F (selImpl one)) < 1 := by
    have h := (valuationAlgebraMap_5 _ _).1 (hInrIdentity one)
    rwa [honeImpl, ← neg_sub, Valuation.map_neg] at h
  have hNeInProof : ∀ q ∈ S, q ≠ selImpl one → ¬ w (y - F q) < 1 := by
    intro q hq hPolynomialDistinct_2 h
    refine hPolynomialDistinct_2 (hinj q hq _ hq0Impl ?_)
    rw [hInrIdentity, valuationAlgebraMap_5, honeImpl, ← neg_sub, Valuation.map_neg]
    exact h
  refine ⟨∏ q ∈ S, (X - C (F q)), fun i => ⟨prodLeOne_4 S F hF1Impl i, fun ι hι => ?_,
    fun ρ hρ => ?_⟩, evalLtOne_4 hF1Impl hy1 hq0Impl h0, derivativeEqOne hF1Impl hy1 hq0Impl h0 hNeInProof⟩
  · rw [coeffIdentity_367]
    simp only [fun q => hFI q ι hι]
  · let ρ' : mvPowerSeriesIdentity E w := ⟨ρ, hρ⟩
    have hReduce_4 : ∀ q, ρ (F q) = F (ρ' • q) := fun q => quotientOutIdentity_2 hρ q hy
    let t : subgroupOfInProof E w → subgroupOfInProof E w := fun q => selImpl (ρ' • q)
    have ht : Set.InjOn t S := by
      intro p hp q hq h
      have h1 := congrArg r h
      change r (selImpl (ρ' • p)) = r (selImpl (ρ' • q)) at h1
      rw [hInrIdentity, hInrIdentity, valuationAlgebraMap_5, ← hReduce_4, ← hReduce_4, ← map_sub, hρ] at h1
      exact hinj p hp q hq ((valuationAlgebraMap_5 p q).2 h1)
    have himage : S.image t = S :=
      Finset.eq_of_subset_of_card_le (Finset.image_subset_iff.2 fun q _ => hSelEqMemImageOfMem _)
        (Finset.card_image_of_injOn ht).ge
    have permInProof_11 : ∏ q ∈ S, (X - C (F (t q))) = ∏ q ∈ S, (X - C (F q)) := by
      rw [← Finset.prod_image (f := fun q => X - C (F q)) ht, himage]
    rw [coeffIdentity_367, ← permInProof_11]
    simp only [hReduce_4]
    exact coeffLtOne_2 S _ _ (fun q => hF1Impl _) (fun q => hF1Impl _)
      (fun q _ => (hInrIdentity (ρ' • q)).symm) i

end Arithmetic.AbelianHeights.RelativeForm.MapSumLtMemValuationSubringIffTheory
