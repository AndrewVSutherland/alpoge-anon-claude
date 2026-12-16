module
public import P.VarietiesOverNumberFields.PlacesAndVarieties.PlaceEqZero

@[expose] public section

noncomputable section
namespace Arithmetic.CompleteVarieties.NumberFieldPlaceCondition
open NumberField Module Arithmetic.CompleteVarieties

variable {F : Type} [Field F] [NumberField F]

private lemma normPos_12 (w : Place F) (N : ℕ+) : 0 < w.norm ((N : ℕ) : F) := by
  have hx : ((N : ℕ) : F) ≠ 0 := Nat.cast_ne_zero.2 N.ne_zero
  rcases w with v | v
  · exact pow_pos (v.pos_iff.2 hx) _
  · exact FinitePlace.pos_iff.2 hx

private lemma logIdentity_167 (w : Place F) (N : ℕ+) :
    Real.log (w.bound N) = |Real.log (w.norm ((N : ℕ) : F))| := by
  have ha := normPos_12 w N
  rw [Place.bound, abs_eq_max_neg, ← Real.log_inv]
  rcases le_total (w.norm ((N : ℕ) : F)) (w.norm ((N : ℕ) : F))⁻¹ with h | h
  · rw [max_eq_right h, max_eq_right (Real.log_le_log ha h)]
  · rw [max_eq_left h, max_eq_left (Real.log_le_log (inv_pos.2 ha) h)]

private lemma logEqMult (v : InfinitePlace F) (N : ℕ+) :
    Real.log (Place.norm (Sum.inl v : Place F) ((N : ℕ) : F)) = v.mult * Real.log (N : ℕ) := by
  simp only [Place.norm, InfinitePlace.map_natCast, Real.log_pow]

private lemma placeLeOne (v : FinitePlace F) (N : ℕ+) : Place.norm (Sum.inr v : Place F) ((N : ℕ) : F) ≤ 1 := by
  simp only [Place.norm]
  rw [← FinitePlace.norm_embedding_eq, FinitePlace.norm_embedding]
  apply HeightOneSpectrum.adicAbv_natCast_le_one

private lemma infinitePlaceEqFinrank_15 (N : ℕ+) :
    ∑ v : InfinitePlace F, Real.log (Place.norm (Sum.inl v : Place F) ((N : ℕ) : F)) =
      finrank ℚ F * Real.log (N : ℕ) := by
  simp only [logEqMult]
  rw [← Finset.sum_mul, ← Nat.cast_sum, InfinitePlace.sum_mult_eq]

theorem placeEqFinrank (N : ℕ+) :
    ∑ᶠ w : Place F, Real.log (w.bound N) = 2 * finrank ℚ F * Real.log (N : ℕ) := by
  have hx : ((N : ℕ) : F) ≠ 0 := Nat.cast_ne_zero.2 N.ne_zero
  have hfin : {v : FinitePlace F | Place.norm (Sum.inr v : Place F) ((N : ℕ) : F) ≠ 1}.Finite :=
    (placeDistinct_5 hx).preimage Sum.inr_injective.injOn
  have hsupp : (fun v : FinitePlace F => Real.log (Place.norm (Sum.inr v : Place F) ((N : ℕ) : F))).support.Finite :=
    hfin.subset fun v hvImpl h => hvImpl (by beta_reduce; rw [h, Real.log_one])
  have hFinitePlaceIdentity_7 : (fun v : FinitePlace F => Real.log (Place.bound (Sum.inr v : Place F) N)).support.Finite :=
    hfin.subset fun v hvImpl h => hvImpl (by beta_reduce; rw [logIdentity_167, h, Real.log_one, abs_zero])
  have hprodImpl := placeEqZero_2 hx
  rw [sumEqInfinitePlace_2 _ hsupp, infinitePlaceEqFinrank_15] at hprodImpl
  have hinl : ∀ v : InfinitePlace F, Real.log (Place.bound (Sum.inl v : Place F) N) =
      Real.log (Place.norm (Sum.inl v : Place F) ((N : ℕ) : F)) := fun v => by
    rw [logIdentity_167, abs_of_nonneg]
    rw [logEqMult]
    exact mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (Nat.one_le_cast.2 N.pos))
  have hinr : ∀ v : FinitePlace F, Real.log (Place.bound (Sum.inr v : Place F) N) =
      -Real.log (Place.norm (Sum.inr v : Place F) ((N : ℕ) : F)) := fun v => by
    rw [logIdentity_167, abs_of_nonpos (Real.log_nonpos (normPos_12 _ N).le (placeLeOne v N))]
  rw [sumEqInfinitePlace_2 _ hFinitePlaceIdentity_7]
  simp only [hinl, hinr, infinitePlaceEqFinrank_15, finsum_neg_distrib]
  linarith
end Arithmetic.CompleteVarieties.NumberFieldPlaceCondition
