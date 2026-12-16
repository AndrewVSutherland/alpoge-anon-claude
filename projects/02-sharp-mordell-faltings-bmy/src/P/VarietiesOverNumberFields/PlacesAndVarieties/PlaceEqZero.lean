module
public import P.VarietiesOverNumberFields.PlacesAndVarieties.Variety

@[expose] public section

noncomputable section
namespace Arithmetic.CompleteVarieties.NumberFieldPlaceCondition
open NumberField Module Arithmetic.CompleteVarieties

variable {F : Type} [Field F] [NumberField F]
theorem sumEqInfinitePlace_2 {M : Type} [AddCommMonoid M] (f : Place F → M) (hf : (fun v : FinitePlace F => f (.inr v)).support.Finite) :
    ∑ᶠ w, f w = ∑ v : InfinitePlace F, f (.inl v) + ∑ᶠ v : FinitePlace F, f (.inr v) := by
  classical
  have hsub : Function.support f ⊆ ((Finset.univ : Finset (InfinitePlace F)).disjSum hf.toFinset : Set (Place F)) := by
    rintro (v | v) hvImpl
    · simp
    · simpa using hvImpl
  rw [finsum_eq_sum_of_support_subset f hsub, Finset.sum_disjSum, finsum_eq_sum_of_support_subset _
    (s := hf.toFinset) (by simp)]

theorem placeDistinct_5 {x : F} (hx : x ≠ 0) : {w : Place F | w.norm x ≠ 1}.Finite := by
  refine ((Set.finite_range (Sum.inl : InfinitePlace F → Place F)).union
    ((FinitePlace.hasFiniteMulSupport hx).image Sum.inr)).subset ?_
  rintro (v | v) hvImpl
  · exact Or.inl ⟨v, rfl⟩
  · exact Or.inr ⟨v, hvImpl, rfl⟩

theorem placeEqZero_2 {x : F} (hx : x ≠ 0) : ∑ᶠ w : Place F, Real.log (w.norm x) = 0 := by
  have hpos : ∀ v : FinitePlace F, 0 < v x := fun v => FinitePlace.pos_iff.2 hx
  have hfin : (fun v : FinitePlace F => Real.log (Place.norm (Sum.inr v) x)).support.Finite := by
    refine (FinitePlace.hasFiniteMulSupport hx).subset fun v hvImpl => ?_
    simp only [Function.mem_support, Function.mem_mulSupport] at hvImpl ⊢
    intro h
    exact hvImpl (by simp [Place.norm, h])
  rw [sumEqInfinitePlace_2 _ hfin]
  simp only [Place.norm]
  rw [← Real.log_finprod hpos, ← Real.log_prod fun v _ => (pow_pos (InfinitePlace.pos_iff.2 hx) _).ne',
    ← Real.log_mul (Finset.prod_pos fun v _ => pow_pos (InfinitePlace.pos_iff.2 hx) _).ne'
      (finprod_ne_zero fun v => (hpos v).ne'), prod_abs_eq_one hx, Real.log_one]
end Arithmetic.CompleteVarieties.NumberFieldPlaceCondition
