import P.PointedCurveHeights.PointedCurveNormalForms.ExtensionsNormalForm

noncomputable section

open scoped LaurentSeries
open Classical Polynomial

namespace Arithmetic.MilnorWood.GenusImpl.NormalForms.MetricBallTheory.SubalgebraOrderCondition.OrderMulOrderLeOfCoeffNeZeroTheory
open Arithmetic.MilnorWood.GenusImpl

variable {K : Type} [Field K]

def orderInProof_8 (A : Subalgebra K K⸨X⸩) : Set ℕ := {k | ∃ f ∈ A, f.order = -(k : ℤ)}

def CoeffOrderCondition (A : Subalgebra K K⸨X⸩) (j : ℕ) (e : K⸨X⸩) : Prop :=
  e ∈ A ∧ (∀ n < -(j : ℤ), e.coeff n = 0) ∧ e.coeff (-(j : ℤ)) = 1 ∧
    ∀ i ∈ orderInProof_8 A, i ≠ j → e.coeff (-(i : ℤ)) = 0

theorem orderEqLeadingCoeff_2 {x : K⸨X⸩} {m : ℤ} (hlowImpl : ∀ n < m, x.coeff n = 0)
    (hm : x.coeff m ≠ 0) : x.order = m := by
  have hx : x ≠ 0 := by
    rintro rfl
    exact hm rfl
  refine le_antisymm (HahnSeries.order_le_of_coeff_ne_zero hm) ?_
  by_contra h
  push Not at h
  exact (mt HahnSeries.coeff_order_eq_zero.mp hx) (hlowImpl _ h)

theorem zeroMemOrder (A : Subalgebra K K⸨X⸩) : 0 ∈ orderInProof_8 A := by
  exact ⟨1, A.one_mem, by simp⟩

theorem fNeOrder {A : Subalgebra K K⸨X⸩} {k : ℕ}
    (hk : k ∈ orderInProof_8 A) : ∃ f ∈ A, f ≠ 0 ∧ f.order = -(k : ℤ) := by
  obtain ⟨f, hf, hfo⟩ := hk
  by_cases h0 : f = 0
  · subst h0
    have hk0Impl : (k : ℤ) = 0 := by simpa using hfo.symm
    exact ⟨1, A.one_mem, one_ne_zero, by simp [hk0Impl]⟩
  · exact ⟨f, hf, h0, hfo⟩

theorem addMemOrder {A : Subalgebra K K⸨X⸩} {i j : ℕ} (hi : i ∈ orderInProof_8 A)
    (hj : j ∈ orderInProof_8 A) : i + j ∈ orderInProof_8 A := by
  obtain ⟨f, hf, rEqZero, hfo⟩ := fNeOrder hi
  obtain ⟨h, hh, listHeightLog, hAddNonneg_2⟩ := fNeOrder hj
  refine ⟨f * h, A.mul_mem hf hh, ?_⟩
  rw [HahnSeries.order_mul rEqZero listHeightLog, hfo, hAddNonneg_2]
  push_cast
  ring

theorem xEqZero_27 {A : Subalgebra K K⸨X⸩} (hA : ∀ f ∈ A, f.order ≤ 0)
    {z : K⸨X⸩} (hz : z ∈ A) (N : ℕ) (hlowImpl : ∀ n < -(N : ℤ), z.coeff n = 0)
    (hmid : ∀ i ≤ N, i ∈ orderInProof_8 A → z.coeff (-(i : ℤ)) = 0) : z = 0 := by
  by_contra h0
  have hordImpl := hA z hz
  have hNeInProof : z.coeff z.order ≠ 0 := (mt HahnSeries.coeff_order_eq_zero.mp h0)
  obtain ⟨k, hk⟩ : ∃ k : ℕ, z.order = -(k : ℤ) := ⟨(-z.order).toNat, by omega⟩
  have hkN : k ≤ N := by
    by_contra hlt
    exact hNeInProof (hlowImpl _ (by omega))
  exact hNeInProof (by rw [hk]; exact hmid k hkN ⟨z, hz, hk⟩)

theorem existsStrongInductionOnCoeff (A : Subalgebra K K⸨X⸩) (j : ℕ) (hj : j ∈ orderInProof_8 A) :
    ∃ e, CoeffOrderCondition A j e := by
  induction j using Nat.strong_induction_on with
  | _ j ih =>
  choose! E hE using ih
  obtain ⟨h, submoduleSubfield_5, listHeightLog, hAddNonneg_2⟩ := fNeOrder hj
  have hc : h.coeff (-(j : ℤ)) ≠ 0 := by rw [← hAddNonneg_2]; exact (mt HahnSeries.coeff_order_eq_zero.mp listHeightLog)
  set c := h.coeff (-(j : ℤ))
  have hCoeffIdentity_18 : ∀ n < -(j : ℤ), h.coeff n = 0 := fun n hn =>
    HahnSeries.coeff_eq_zero_of_lt_order (hAddNonneg_2 ▸ hn)
  set T := (Finset.range j).filter (· ∈ orderInProof_8 A)
  have hT : ∀ i ∈ T, i < j ∧ i ∈ orderInProof_8 A := fun i hi => by
    simp only [T, Finset.mem_filter, Finset.mem_range] at hi
    exact hi
  set e := c⁻¹ • h - ∑ i ∈ T, (c⁻¹ * h.coeff (-(i : ℤ))) • E i
  have hcoeff : ∀ n, e.coeff n = c⁻¹ * h.coeff n - ∑ i ∈ T, c⁻¹ * h.coeff (-(i : ℤ)) * (E i).coeff n := by
    intro n
    simp [e, HahnSeries.coeff_sub, HahnSeries.coeff_sum, HahnSeries.coeff_smul]
  have hlowImpl : ∀ n < -(j : ℤ), e.coeff n = 0 := by
    intro n hn
    rw [hcoeff, hCoeffIdentity_18 n hn, mul_zero, zero_sub, neg_eq_zero]
    refine Finset.sum_eq_zero fun i hi => ?_
    rw [(hE i (hT i hi).1 (hT i hi).2).2.1 n (by have := (hT i hi).1; omega), mul_zero]
  refine ⟨e, ?_, hlowImpl, ?_, ?_⟩
  · refine A.sub_mem (aMembership_4 A _ submoduleSubfield_5) (A.sum_mem fun i hi => ?_)
    exact aMembership_4 A _ (hE i (hT i hi).1 (hT i hi).2).1
  · rw [hcoeff, inv_mul_cancel₀ hc]
    rw [Finset.sum_eq_zero fun i hi => by
      rw [(hE i (hT i hi).1 (hT i hi).2).2.2.2 j hj (by have := (hT i hi).1; omega), mul_zero]]
    simp
  · intro i' hi' hNeInProof
    rcases lt_or_gt_of_ne hNeInProof with hlt | hgt
    · have hHiIdentity : i' ∈ T := by simp [T, hlt, hi']
      rw [hcoeff, Finset.sum_eq_single i']
      · rw [(hE i' hlt hi').2.2.1]; ring
      · intro b hb hb'
        rw [(hE b (hT b hb).1 (hT  b hb).2).2.2.2 i' hi' (Ne.symm hb'), mul_zero]
      · intro h; exact absurd hHiIdentity h
    · exact hlowImpl _ (by omega)

theorem vEqRange {A : Subalgebra K K⸨X⸩} (hA : ∀ f ∈ A, f.order ≤ 0)
    {E : ℕ → K⸨X⸩} (hE : ∀ j ∈ orderInProof_8 A, CoeffOrderCondition A j (E j)) {v : K⸨X⸩} (hvImpl : v ∈ A)
    (N : ℕ) (hlowImpl : ∀ n < -(N : ℤ), v.coeff n = 0) :
    v = ∑ j ∈ (Finset.range (N + 1)).filter (· ∈ orderInProof_8 A), v.coeff (-(j : ℤ)) • E j := by
  set F := (Finset.range (N + 1)).filter (· ∈ orderInProof_8 A)
  have hF : ∀ j ∈ F, j ≤ N ∧ j ∈ orderInProof_8 A := fun j hj => by
    simp only [F, Finset.mem_filter, Finset.mem_range] at hj
    exact ⟨by omega, hj.2⟩
  have hcoeff : ∀ n, (v - ∑ j ∈ F, v.coeff (-(j : ℤ)) • E j).coeff n =
      v.coeff n - ∑ j ∈ F, v.coeff (-(j : ℤ)) * (E j).coeff n := by
    intro n
    simp [HahnSeries.coeff_sub, HahnSeries.coeff_sum, HahnSeries.coeff_smul]
  refine (sub_eq_zero.mp (xEqZero_27 hA ?_ N ?_ ?_))
  · exact A.sub_mem hvImpl (A.sum_mem fun j hj => aMembership_4 A _ (hE j (hF j hj).2).1)
  · intro n hn
    rw [hcoeff, hlowImpl n hn, zero_sub, neg_eq_zero]
    refine Finset.sum_eq_zero fun j hj => ?_
    rw [(hE j (hF j hj).2).2.1 n (by have := (hF j hj).1; omega), mul_zero]
  · intro i hi hIABound
    have hIntegrableIdentity_3 : i ∈ F := by simp [F, hIABound]; omega
    rw [hcoeff, Finset.sum_eq_single i]
    · rw [(hE i hIABound).2.2.1]; ring
    · intro b hb hb'
      rw [(hE b (hF b hb).2).2.2.2 i hIABound (Ne.symm hb'), mul_zero]
    · intro h; exact absurd hIntegrableIdentity_3 h

theorem coeffEqZero_36 {A : Subalgebra K K⸨X⸩} (hA : ∀ f ∈ A, f.order ≤ 0)
    {v : K⸨X⸩} (hvImpl : v ∈ A) : ∃ N : ℕ, ∀ n < -(N : ℤ), v.coeff n = 0 := by
  refine ⟨(-v.order).toNat, fun n hn => HahnSeries.coeff_eq_zero_of_lt_order ?_⟩
  have := hA v hvImpl
  omega

theorem kMemOrder {A : Subalgebra K K⸨X⸩} {g : ℕ}
    (hOrderDistinct : {k : ℕ | k ∉ orderInProof_8 A}.encard = g) {k : ℕ} (hk : 2 * g ≤ k) :
    k ∈ orderInProof_8 A := by
  by_contra hkA
  let φ : ℕ → ℕ := fun i => if i ∈ orderInProof_8 A then k - i else i
  have hmaps : ∀ i ∈ Finset.range (g + 1), φ i ∈ {k : ℕ | k ∉ orderInProof_8 A} := by
    intro i hi
    simp only [Finset.mem_range] at hi
    by_cases h : i ∈ orderInProof_8 A
    · have hφ : φ i = k - i := by simp [φ, h]
      rw [Set.mem_ofPred_eq, hφ]
      intro hki
      apply hkA
      have := addMemOrder h            hki
      rwa [Nat.add_sub_cancel' (by omega)] at this
    · have hφ : φ i = i := by simp [φ, h]
      rw [Set.mem_ofPred_eq, hφ]
      exact h
  have hinj : Set.InjOn φ ↑(Finset.range (g + 1)) := by
    intro i hi j hj hij
    simp only [Finset.coe_range, Set.mem_Iio] at hi hj
    by_cases h1 : i ∈ orderInProof_8 A <;> by_cases h2 : j ∈ orderInProof_8 A <;>
      simp only [φ, h1, h2, ↓reduceIte] at hij
    · omega
    · have : i = j := by omega
      subst this
      exact absurd h1 h2
    · have : i = j := by omega
      subst this
      exact absurd h2 h1
    · exact hij
  have hcard : ((Finset.range (g + 1)).image φ).card = g + 1 := by
    rw [Finset.card_image_of_injOn hinj, Finset.card_range]
  have hsub : (↑((Finset.range (g + 1)).image φ) : Set ℕ) ⊆ {k : ℕ | k ∉ orderInProof_8 A} := by
    intro x hx
    simp only [Finset.coe_image, Set.mem_image] at hx
    obtain ⟨i, hi, rfl⟩ := hx
    exact hmaps i hi
  have := Set.encard_le_encard hsub
  rw [Set.encard_coe_eq_coe_finsetCard, hcard, hOrderDistinct] at this
  norm_cast at this
  omega

theorem isAdmissibleEqRange {A : Subalgebra K K⸨X⸩} {g : ℕ} (hA : ∀ f ∈ A, f.order ≤ 0)
    (hOrderDistinct : {k : ℕ | ∀ f ∈ A, f.order ≠ -k}.encard = g) :
    ∃ C : MvPolynomialPolynomialConstBallData K g, C.IsAdmissibleImpl ∧ C.ValuationSubringMvPolynomial ∧ C.ring = A := by
  have hsetImpl : {k : ℕ | ∀ f ∈ A, f.order ≠ -k} = {k : ℕ | k ∉ orderInProof_8 A} := by
    ext k
    simp [orderInProof_8]
  rw [hsetImpl] at hOrderDistinct
  have hbig : ∀ k, 2 * g ≤ k → k ∈ orderInProof_8 A := fun k hk =>
    kMemOrder hOrderDistinct hk
  choose! E hE using existsStrongInductionOnCoeff A
  let S : Finset ℕ := (Finset.range (2 * g)).filter (· ∉ orderInProof_8 A)
  have hS : ∀ j, j ∈ S ↔ j ∉ orderInProof_8 A := by
    intro j
    simp only [S, Finset.mem_filter, Finset.mem_range]
    constructor
    · exact fun h => h.2
    · intro h
      refine ⟨?_, h⟩
      by_contra h'
      exact h (hbig j (by omega))
  have hSset : (↑S : Set ℕ) = {k : ℕ | k ∉ orderInProof_8 A} := by
    ext j
    simp only [Finset.mem_coe, Set.mem_ofPred_eq, hS]
  let C : MvPolynomialPolynomialConstBallData K g := ⟨S, fun j => if j ∈ orderInProof_8 A then E j else 0⟩
  have hfA : ∀ j, C.f j ∈ A := by
    intro j
    simp only [C]
    split_ifs with h
    exacts [(hE j h).1, A.zero_mem]
  have hE0 : E 0 = 1 := by
    have h0 := hE 0 (zeroMemOrder A)
    refine sub_eq_zero.mp (xEqZero_27 hA (sub_mem h0.1 A.one_mem) 0 ?_ ?_)
    · intro n hn
      have hn0Impl : n ≠ 0 := by omega
      rw [HahnSeries.coeff_sub, h0.2.1 n hn, HahnSeries.coeff_one]
      simp [hn0Impl]
    · intro i hi _
      have : i = 0 := by omega
      subst this
      rw [HahnSeries.coeff_sub, h0.2.2.1, HahnSeries.coeff_one]
      simp
  have hspanImpl : ∀ v ∈ A, v ∈ Submodule.span K (Set.range C.f) := by
    intro v hvImpl
    obtain ⟨N, hN⟩ := coeffEqZero_36 hA hvImpl
    rw [vEqRange hA hE hvImpl N hN]
    refine Submodule.sum_mem _ fun j hj => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, ?_⟩)
    have : j ∈ orderInProof_8 A := (Finset.mem_filter.mp hj).2
    simp [C, this]
  have hring : C.ring = A := by
    apply le_antisymm
    · exact Algebra.adjoin_le (by rintro _ ⟨j, rfl⟩; exact hfA j)
    · intro v hvImpl
      refine Submodule.span_induction (p := fun x _ => x ∈ C.ring) (fun x hx => ?_) ?_
        (fun x y _ _ hx hy => C.ring.add_mem hx hy)
        (fun c x _ hx => aMembership_4 C.ring c hx) (hspanImpl v hvImpl)
      · exact Algebra.subset_adjoin hx
      · exact C.ring.zero_mem
  refine ⟨C, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, hring⟩
  · have := hOrderDistinct
    rw [← hSset, Set.encard_coe_eq_coe_finsetCard] at this
    exact_mod_cast this
  · intro i hi
    rw [hS] at hi
    refine ⟨?_, ?_⟩
    · rcases Nat.eq_zero_or_pos i with h | h
      · subst h
        exact absurd (zeroMemOrder A) hi
      · exact h
    · by_contra h
      exact hi (hbig i (by omega))
  · show (if 0 ∈ orderInProof_8 A then E 0 else 0) = 1
    simp only [zeroMemOrder A, ↓reduceIte, hE0]
  · intro j hj
    rw [hS] at hj
    show (if j ∈ orderInProof_8 A then E j else 0) = 0
    simp only [hj, ↓reduceIte]
  · intro j hj i hi
    rw [hS, not_not] at hj hi
    show (if j ∈ orderInProof_8 A then E j else 0).coeff _ = _
    simp only [hj, ↓reduceIte]
    split_ifs with hij
    · subst hij
      exact (hE i hj).2.2.1
    · exact (hE j hj).2.2.2 i hi hij
  · intro i j
    exact hspanImpl _ (A.mul_mem (hfA i) (hfA j))
  · intro j w hw
    show (if j ∈ orderInProof_8 A then E j else 0).coeff (w - j) = 0
    split_ifs with h
    · exact (hE j h).2.1 _ (by omega)
    · simp

end Arithmetic.MilnorWood.GenusImpl.NormalForms.MetricBallTheory.SubalgebraOrderCondition.OrderMulOrderLeOfCoeffNeZeroTheory
