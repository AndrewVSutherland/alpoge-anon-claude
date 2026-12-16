import Mathlib.NumberTheory.Height.MvPolynomial
import Mathlib.NumberTheory.Height.NumberField
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal

section

namespace ExplicitBounds.NumberFieldAbc.NumberFieldMvPolynomialCondition_42

open Height MvPolynomial NumberField Module

section Integer

variable {σ : Type*}

theorem succAddLeLe {F : Type*} [Field F] (v : AbsoluteValue F ℝ) (n : ℤ) :
    v (n : F) ≤ |(n : ℝ)| := by
  have hnatImpl : ∀ m : ℕ, v (m : F) ≤ m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      push_cast
      calc v ((m : F) + 1) ≤ v (m : F) + v 1 := v.add_le _ _
        _ ≤ m + 1 := by rw [map_one]; linarith
  rcases Int.eq_nat_or_neg n with ⟨m, rfl | rfl⟩
  · simpa using hnatImpl m
  · simpa using hnatImpl m

end Integer

section Homogenize

variable {ι : Type*}

noncomputable def mvPolynomialInProof_150 (D : ℕ) (b : MvPolynomial ι ℤ) : MvPolynomial (Option ι) ℤ :=
  ∑ s ∈ b.support, monomial (Finsupp.single none (D - s.degree)) (b.coeff s) * rename some
      (monomial s 1)

theorem mvPolynomialIsHomogeneous_4 {D : ℕ} {b : MvPolynomial ι ℤ}
    (hb : ∀ s ∈ b.support, s.degree ≤ D) : (mvPolynomialInProof_150 D b).IsHomogeneous D := by
  refine IsHomogeneous.sum _ _ _ fun s hs => ?_
  have hs' : s.degree ≤ D := hb s hs
  have h := (isHomogeneous_monomial (b.coeff s) (Finsupp.degree_single none (D - s.degree))).mul
    ((isHomogeneous_monomial (1 : ℤ) (rfl : s.degree = s.degree)).rename_isHomogeneous (f := some))
  rwa [Nat.sub_add_cancel hs'] at h

theorem evalIdentity_43 {F : Type*} [CommRing F] (f : ℤ →+* F) (D : ℕ) (b : MvPolynomial ι ℤ)
    (r : ι → F) : eval₂ f (fun o : Option ι => o.elim 1 r) (mvPolynomialInProof_150 D b) =
        eval₂ f r b := by
  conv_rhs => rw [b.as_sum]
  simp only [mvPolynomialInProof_150, eval₂_sum, eval₂_mul, eval₂_rename, eval₂_monomial]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finsupp.prod_single_index (by simp)]
  simp

end Homogenize

section primeAlgebraicNumbers

variable {F : Type*} [Field F]

theorem castRingHomLeSupport {σ : Type*} (v : AbsoluteValue F ℝ) (q : MvPolynomial σ ℤ) :
    ((map (Int.castRingHom F) q).coeff.sum fun _ c => v c) ≤
        ∑ s ∈ q.support, |(q.coeff s : ℝ)| := by
  calc ((map (Int.castRingHom F) q).coeff.sum fun _ c => v c)
      = ∑ s ∈ (map (Int.castRingHom F) q).support, v ((map (Int.castRingHom F) q).coeff s) := rfl
    _ ≤ ∑ s ∈ q.support, v ((map (Int.castRingHom F) q).coeff s) :=
      Finset.sum_le_sum_of_subset_of_nonneg (support_map_subset _ _) fun _ _ _ => v.nonneg _
    _ ≤ ∑ s ∈ q.support, |(q.coeff s : ℝ)| := Finset.sum_le_sum fun s _ => by
      simpa [coeff_map] using succAddLeLe v (q.coeff s)

theorem prodLeOne {α : Type*} {f : α → ℝ} (h0 : ∀ x, 0 ≤ f x) (h1 : ∀ x, f x ≤ 1) :
    ∏ᶠ x, f x ≤ 1 := by
  by_cases hf : (Function.mulSupport f).Finite
  · rw [finprod_eq_prod f hf]
    exact Finset.prod_le_one₀ (fun x _ => h0 x) fun x _ => h1 x
  · rw [finprod_of_infinite_mulSupport hf]

variable [NumberField F]

theorem maxLeFinrank {κ σ : Type*} (h : κ → MvPolynomial σ ℤ) {A : ℝ} (hA : 1 ≤ A)
    (hsum : ∀ j, ∑ s ∈ (h j).support, |((h j).coeff s : ℝ)| ≤ A) :
    max (mulHeightBound fun j => map (Int.castRingHom F) (h j)) 1 ≤ A ^ finrank ℚ F := by
  refine max_le ?_ (one_le_pow₀ hA)
  rw [mulHeightBound_eq, prod_archAbsVal_eq]
  have houseNonneg : ∀ (v : AbsoluteValue F ℝ) j,
      0 ≤ (map (Int.castRingHom F) (h j)).coeff.sum fun _ c => v c :=
    fun v j => Finsupp.sum_nonneg fun _ _ => v.nonneg _
  refine (mul_le_mul ?_ ?_ (finprod_nonneg fun v => Real.iSup_nonneg fun j => le_max_of_le_right
    zero_le_one) (pow_nonneg (by linarith) _)).trans_eq (mul_one _)
  · rw [← InfinitePlace.sum_mult_eq, ← Finset.prod_pow_eq_pow_sum]
    refine Finset.prod_le_prod₀ (fun v _ => pow_nonneg (Real.iSup_nonneg fun j => houseNonneg _ j) _)
      fun v _ => pow_le_pow_left₀ (Real.iSup_nonneg fun j => houseNonneg _ j) ?_ _
    exact Real.iSup_le (fun j => (castRingHomLeSupport _ _).trans (hsum j)) (by linarith)
  · refine prodLeOne (fun v => Real.iSup_nonneg fun j =>
        le_max_of_le_right zero_le_one)
      fun v => Real.iSup_le (fun j => max_le (Real.iSup_le (fun s => ?_) zero_le_one) le_rfl)
          zero_le_one
    rw [coeff_map, eq_intCast]
    exact IsNonarchimedean.apply_intCast_le_one (by simp) (by simp) (fun a => by simp)
      (AdmissibleAbsValues.isNonarchimedean _ v.2)

end primeAlgebraicNumbers

end ExplicitBounds.NumberFieldAbc.NumberFieldMvPolynomialCondition_42
