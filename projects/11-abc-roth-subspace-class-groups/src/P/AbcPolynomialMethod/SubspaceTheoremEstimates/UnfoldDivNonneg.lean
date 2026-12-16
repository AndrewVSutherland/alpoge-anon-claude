import P.EffectiveHeightBounds.KappaConstants.FinitePlaceNumberField
section

noncomputable section
namespace ExplicitBounds.SubspaceTheorem
open Arithmetic Arithmetic.Roth Arithmetic.Roth.Subspace
open _root_.NumberField

variable {K : Type} [Field K] [NumberField K]

private theorem finiteNormNonneg {n : ℕ} (v : FinitePlace K) (x : Fin n → K) : 0 ≤ finiteNorm v x :=
  Real.iSup_nonneg fun i => apply_nonneg v (x i)

private theorem finiteNormBound {n : ℕ} (v : FinitePlace K) (x : Fin n → K) (i : Fin n) :
    v (x i) ≤ finiteNorm v x :=
  le_ciSup (Set.finite_range fun i => v (x i)).bddAbove i

private theorem expBound_18 {n : ℕ} (v : FinitePlace K) (y x : Fin n → K) :
    v (y ⬝ᵥ x) ≤ finiteNorm v x * finiteNorm v y := by
  unfold dotProduct
  refine Finset.sum_induction _ (fun z => v z ≤ finiteNorm v x * finiteNorm v y)
    (fun a b ha hb => (v.add_le a b).trans (max_le ha hb))
    (by simpa using mul_nonneg (finiteNormNonneg v x) (finiteNormNonneg v y)) fun i _ => ?_
  rw [map_mul, mul_comm]
  exact mul_le_mul (finiteNormBound v x i) (finiteNormBound v y i) (apply_nonneg v _) (finiteNormNonneg v x)

private theorem logNonneg_40 {n : ℕ} (v : FinitePlace K) (y x : Fin n → K) :
    0 ≤ Real.log (finiteNorm v x * finiteNorm v y / v (y ⬝ᵥ x)) := by
  rcases (apply_nonneg v (y ⬝ᵥ x)).eq_or_lt with h | h
  · rw [← h, div_zero, Real.log_zero]
  · exact Real.log_nonneg ((one_le_div h).2 (expBound_18 v y x))

theorem unfoldDivNonneg : NumberFieldCondition_24 := by
  intro K _ _ n q L x
  unfold finitePlaceMin
  refine div_nonneg (finsum_nonneg fun v => le_min ?_ ?_) (Nat.cast_nonneg _)
  · exact mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg _)
  · exact Finset.sum_nonneg fun j _ => logNonneg_40 v (L j) x

end ExplicitBounds.SubspaceTheorem
