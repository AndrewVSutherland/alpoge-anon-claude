import P.PointedCurveHeights.PointedCurveNormalForms.ExtensionsNormalForm
import P.PointedCurveHeights.PointedCurveNormalForms.CoeffOrderCondition
import P.PointedCurveHeights.PointedCurveNormalForms.AdjoinEqA

noncomputable section

open scoped LaurentSeries
open Classical Polynomial

namespace Arithmetic.MilnorWood.GenusImpl.NormalForms
open Arithmetic.MilnorWood.GenusImpl Arithmetic.MilnorWood.GenusImpl.NormalForms.MetricBallTheory.SubalgebraOrderCondition.OrderMulOrderLeOfCoeffNeZeroTheory Arithmetic.MilnorWood.GenusImpl.NormalForms.MetricBallTheory.SubalgebraOrderCondition.SubModEqZeroOfModEqSingleZeroMulEqTheory

variable {K : Type} [Field K]

private theorem yMemSubmodule_8 {g : ℕ} {C : MvPolynomialPolynomialConstBallData K g} (hC : C.IsAdmissibleImpl) {v : K⸨X⸩}
    (hvImpl : v ∈ C.ring) : v ∈ Submodule.span K (Set.range C.f) := by
  have hleft : ∀ i y, y ∈ Submodule.span K (Set.range C.f) →
      C.f i * y ∈ Submodule.span K (Set.range C.f) := by
    intro i y hy
    induction hy using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨j, rfl⟩ := hz
      exact hC.mul i j
    | zero => simp
    | add z w _ _ hz hw =>
      rw [mul_add]
      exact Submodule.add_mem _ hz hw
    | smul a z _ hz =>
      rw [algebraMapIdentity_7, mul_left_comm, ← algebraMapIdentity_7]
      exact Submodule.smul_mem _ a hz
  have hmul : ∀ x y, x ∈ Submodule.span K (Set.range C.f) → y ∈ Submodule.span K (Set.range C.f) →
      x * y ∈ Submodule.span K (Set.range C.f) := by
    intro x y hx hy
    induction hx using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨i, rfl⟩ := hz
      exact hleft i y hy
    | zero => simp
    | add z w _ _ hz hw =>
      rw [add_mul]
      exact Submodule.add_mem _ hz hw
    | smul a z _ hz =>
      rw [algebraMapIdentity_7, mul_assoc, ← algebraMapIdentity_7]
      exact Submodule.smul_mem _ a hz
  have honeImpl : (1 : K⸨X⸩) ∈ Submodule.span K (Set.range C.f) :=
    Submodule.subset_span ⟨0, hC.one⟩
  induction hvImpl using Algebra.adjoin_induction with
  | mem z hz => exact Submodule.subset_span hz
  | algebraMap r =>
    rw [← mul_one (algebraMap K K⸨X⸩ r), ← algebraMapIdentity_7]
    exact Submodule.smul_mem _ r honeImpl
  | add z w _ _ hz hw => exact Submodule.add_mem _ hz hw
  | mul z w _ _ hz hw => exact hmul z w hz hw

private theorem vEqCoeff {g : ℕ} {C : MvPolynomialPolynomialConstBallData K g} (hC : C.IsAdmissibleImpl) {v : K⸨X⸩}
    (hvImpl : v ∈ Submodule.span K (Set.range C.f)) :
    ∃ F : Finset ℕ, v = ∑ l ∈ F, v.coeff (-(l : ℤ)) • C.f l := by
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hvImpl
  have hcoeff : ∀ l ∉ C.cardLeDistBound, v.coeff (-(l : ℤ)) = c l := by
    intro l hl
    rw [← hc, Finsupp.sum, HahnSeries.coeff_sum]
    simp only [HahnSeries.coeff_smul, smul_eq_mul]
    rw [Finset.sum_eq_single l]
    · rw [hC.mvPolynomialEqCoeff l hl l hl]
      simp
    · intro i _ hilImpl
      by_cases hi : i ∈ C.cardLeDistBound
      · rw [hC.zero i hi]
        simp
      · rw [hC.mvPolynomialEqCoeff i hi l hl]
        simp [Ne.symm hilImpl]
    · intro hl'
      rw [Finsupp.notMem_support_iff.mp hl', zero_mul]
  refine ⟨c.support, ?_⟩
  conv_lhs => rw [← hc]
  rw [Finsupp.sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : i ∈ C.cardLeDistBound
  · rw [hC.zero i hi, smul_zero, smul_zero]
  · rw [hcoeff i hi]

private theorem orderNonpos_4 {g : ℕ} {C : MvPolynomialPolynomialConstBallData K g} (hC : C.IsAdmissibleImpl) {v : K⸨X⸩}
    (hvImpl : v ∈ C.ring) : v.order ≤ 0 := by
  obtain ⟨F, hF⟩ := vEqCoeff hC (yMemSubmodule_8 hC hvImpl)
  by_contra injectivePos_2
  have hpos := not_le.mp injectivePos_2
  have hz : ∀ l : ℕ, v.coeff (-(l : ℤ)) = 0 := fun l =>
    HahnSeries.coeff_eq_zero_of_lt_order (by omega)
  have hv0Impl : v = 0 := by
    rw [hF]
    simp [hz]
  rw [hv0Impl, HahnSeries.order_zero] at hpos
  exact lt_irrefl _ hpos

private theorem coeffEqZero_72 {g : ℕ} {C : MvPolynomialPolynomialConstBallData K g} (hC : C.IsAdmissibleImpl) {l N : ℕ}
    (hl : l ≤ N) (hN : 2 * g ≤ N) : ∀ n < -(N : ℤ), (C.f l).coeff n = 0 := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = -(m : ℤ) := ⟨(-n).toNat, by omega⟩
  by_cases hlg : l ∈ C.cardLeDistBound
  · rw [hC.zero l hlg]
    simp
  · have hm : m ∉ C.cardLeDistBound := fun hm => by
      have := (hC.range m hm).2
      omega
    rw [hC.mvPolynomialEqCoeff l hlg m hm]
    simp only [ite_eq_right_iff, one_ne_zero, imp_false]
    omega

private theorem vMemSubmodule_10 {g : ℕ} {C : MvPolynomialPolynomialConstBallData K g} (hC : C.IsAdmissibleImpl) {v : K⸨X⸩}
    (hvImpl : v ∈ C.ring) {N : ℕ} (hlowImpl : ∀ n < -(N : ℤ), v.coeff n = 0) :
    v ∈ Submodule.span K
      (↑(((Finset.range (N + 1)).filter (· ∉ C.cardLeDistBound)).image C.f) : Set K⸨X⸩) := by
  obtain ⟨F, hF⟩ := vEqCoeff hC (yMemSubmodule_8 hC hvImpl)
  rw [hF]
  refine Submodule.sum_mem _ fun l _ => ?_
  by_cases hl : l ∈ C.cardLeDistBound
  · rw [hC.zero l hl, smul_zero]
    exact Submodule.zero_mem _
  by_cases hGLeLamIdentity : l ≤ N
  · refine Submodule.smul_mem _ _ (Submodule.subset_span (Finset.mem_coe.mpr
      (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hl⟩))))
  · rw [hlowImpl _ (by omega), zero_smul]
    exact Submodule.zero_mem _

private theorem linearIndependentGt_21 (s : Finset ℕ) (v : ℕ → K⸨X⸩)
    (hvImpl : ∀ i ∈ s, ∀ j ∈ s, (v j).coeff (-(i : ℤ)) = if i = j then 1 else 0) :
    LinearIndependent K (fun i : s => v i) := by
  rw [linearIndependent_iff']
  intro t c hsum i hi
  have h := congrArg (fun z : K⸨X⸩ => z.coeff (-(i.1 : ℤ))) hsum
  simp only [HahnSeries.coeff_sum, HahnSeries.coeff_smul, smul_eq_mul, HahnSeries.coeff_zero] at h
  rw [Finset.sum_eq_single i] at h
  · rw [hvImpl i.1 i.2 i.1 i.2] at h
    simpa using h
  · intro j _ hji
    have hNeInProof : i.1 ≠ j.1 := fun h => hji (Subtype.ext h.symm)
    rw [hvImpl i.1 i.2 j.1 j.2]
    simp [hNeInProof]
  · intro h'
    exact absurd hi h'

private theorem cardBound_225 (s t : Finset ℕ) (v w : ℕ → K⸨X⸩)
    (hli : LinearIndependent K (fun i : s => v i))
    (hspImpl : ∀ i ∈ s, v i ∈ Submodule.span K (↑(t.image w) : Set K⸨X⸩)) : s.card ≤ t.card := by
  have h := linearIndependent_le_span_aux' (fun i : s => v i) hli (↑(t.image w) : Set K⸨X⸩)
    (by rintro _ ⟨i, rfl⟩; exact hspImpl i.1 i.2)
  calc s.card = Fintype.card s := (Fintype.card_coe s).symm
    _ ≤ Fintype.card (↑(t.image w) : Set K⸨X⸩) := h
    _ = (t.image w).card := by simp
    _ ≤ t.card := Finset.card_image_le

private theorem rangeEqG_2 {g : ℕ} {C : MvPolynomialPolynomialConstBallData K g} (hC : C.IsAdmissibleImpl)
    {A : Subalgebra K K⸨X⸩} (hCA : C.ring = A) {N : ℕ} (hN : 2 * g ≤ N) :
    ((Finset.range (N + 1)).filter (· ∉ orderInProof_8 A)).card = g := by
  have hA : ∀ f ∈ A, f.order ≤ 0 := fun f hf => orderNonpos_4 hC (hCA ▸ hf)
  choose! E hE using fun j (hj : j ∈ orderInProof_8 A) => existsStrongInductionOnCoeff A j hj
  set P := (Finset.range (N + 1)).filter (· ∈ orderInProof_8 A) with hP
  set Q := (Finset.range (N + 1)).filter (· ∉ C.cardLeDistBound) with hQ
  have hPQ : P.card ≤ Q.card := by
    refine cardBound_225 P Q E C.f ?_ ?_
    · refine linearIndependentGt_21 P E fun i hi j hj => ?_
      have hi' := (Finset.mem_filter.mp hi).2
      have hj' := (Finset.mem_filter.mp hj).2
      by_cases hij : i = j
      · subst hij
        simpa using (hE i hi').2.2.1
      · simpa [hij] using (hE j hj').2.2.2 i hi' hij
    · intro i hi
      have hiN : i < N + 1 := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
      have hi' := (Finset.mem_filter.mp hi).2
      refine vMemSubmodule_10 hC (hCA ▸ (hE i hi').1) fun n hn => ?_
      exact (hE i hi').2.1 n (by omega)
  have hQP : Q.card ≤ P.card := by
    refine cardBound_225 Q P C.f E ?_ ?_
    · exact linearIndependentGt_21 Q C.f fun i hi j hj =>
        hC.mvPolynomialEqCoeff j (Finset.mem_filter.mp hj).2 i (Finset.mem_filter.mp hi).2
    · intro l hl
      have hGLeLamIdentity : l < N + 1 := Finset.mem_range.mp (Finset.mem_filter.mp hl).1
      have hmem : C.f l ∈ A := hCA ▸ Algebra.subset_adjoin ⟨l, rfl⟩
      rw [vEqRange hA hE hmem N (coeffEqZero_72 hC (by omega) hN)]
      refine Submodule.sum_mem _ fun j hj => Submodule.smul_mem _ _ (Submodule.subset_span ?_)
      exact Finset.mem_coe.mpr (Finset.mem_image_of_mem E hj)
  have hOrderDistinct : (Finset.range (N + 1)).filter (· ∈ C.cardLeDistBound) = C.cardLeDistBound := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range, and_iff_right_iff_imp]
    intro hi
    have := (hC.range i hi).2
    omega
  have hCardFilterAddCardFilterNotIdentity_2 := Finset.card_filter_add_card_filter_not (s := Finset.range (N + 1))
    (fun i => i ∈ C.cardLeDistBound)
  have hCardFilterAddCardFilterNotIdentity := Finset.card_filter_add_card_filter_not (s := Finset.range (N + 1))
    (fun i => i ∈ orderInProof_8 A)
  rw [hOrderDistinct, hC.card] at hCardFilterAddCardFilterNotIdentity_2
  simp only [Finset.card_range] at hCardFilterAddCardFilterNotIdentity_2 hCardFilterAddCardFilterNotIdentity
  have hQ' : Q.card = N + 1 - g := by rw [hQ]; omega
  have hP' : P.card = N + 1 - g := by omega
  rw [hP] at hP'
  omega

private theorem kLeMul_3 {g : ℕ} {C : MvPolynomialPolynomialConstBallData K g} (hC : C.IsAdmissibleImpl)
    {A : Subalgebra K K⸨X⸩} (hCA : C.ring = A) {k : ℕ} (hk : k ∉ orderInProof_8 A) : k ≤ 2 * g := by
  by_contra hle
  have hlt : 2 * g < k := Nat.lt_of_not_le hle
  have finsuppSingle_53 := rangeEqG_2 hC hCA (le_refl (2 * g))
  have expInProof_151 := rangeEqG_2 hC hCA hlt.le
  have hsub : (Finset.range (2 * g + 1)).filter (· ∉ orderInProof_8 A) ⊂
      (Finset.range (k + 1)).filter (· ∉ orderInProof_8 A) := by
    rw [Finset.ssubset_iff_of_subset]
    · refine ⟨k, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_range]
        exact ⟨by omega, hk⟩
      · simp only [Finset.mem_filter, Finset.mem_range, not_and]
        intro h
        exact absurd h (by omega)
    · refine Finset.filter_subset_filter _ fun x hx => ?_
      simp only [Finset.mem_range] at hx ⊢
      omega
  have := Finset.card_lt_card hsub
  omega

private theorem orderEqG {g : ℕ} {C : MvPolynomialPolynomialConstBallData K g} (hC : C.IsAdmissibleImpl) {A : Subalgebra K K⸨X⸩}
    (hCA : C.ring = A) : {k : ℕ | ∀ f ∈ A, f.order ≠ -k}.encard = g := by
  have hsetImpl : {k : ℕ | ∀ f ∈ A, f.order ≠ -k} =
      ↑((Finset.range (2 * g + 1)).filter (· ∉ orderInProof_8 A)) := by
    ext k
    simp only [Finset.coe_filter, Finset.mem_range]
    show (∀ f ∈ A, f.order ≠ -(k : ℤ)) ↔ _
    constructor
    · intro h
      have hk : k ∉ orderInProof_8 A := fun ⟨f, hf, hfkImpl⟩ => h f hf hfkImpl
      exact ⟨Nat.lt_succ_of_le (kLeMul_3 hC hCA hk), hk⟩
    · rintro ⟨_, hk⟩ f hf hfkImpl
      exact hk ⟨f, hf, hfkImpl⟩
  rw [hsetImpl, Set.encard_coe_eq_coe_finsetCard, rangeEqG_2 hC hCA (le_refl _)]

theorem orderOrderNonpos : ArithmeticGenusCondition_14 := by
  intro _ K _ g A
  refine ⟨fun hA hOrderDistinct => isAdmissibleEqRange hA hOrderDistinct, fun C hC hCA => ?_⟩
  have hA : ∀ f ∈ A, f.order ≤ 0 := fun f hf => orderNonpos_4 hC (hCA ▸ hf)
  refine ⟨hA, orderEqG hC hCA, fun a y hy ha => ?_⟩
  exact adjoinEqA_2 hA (fun k hk => kLeMul_3 hC hCA hk) y hy ha

end Arithmetic.MilnorWood.GenusImpl.NormalForms
