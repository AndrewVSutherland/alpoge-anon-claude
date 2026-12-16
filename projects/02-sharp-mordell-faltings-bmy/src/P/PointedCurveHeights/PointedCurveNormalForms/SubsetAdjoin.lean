import P.PointedCurveHeights.PointedCurveNormalForms.ExtensionsNormalForm
import P.PointedCurveHeights.PointedCurveNormalForms.Preimage
import P.PointedCurveHeights.PointedCurveNormalForms.AdjoinIdentity
import P.PointedCurveHeights.PointedCurveNormalForms.AddMembership
import P.PointedCurveHeights.PointedCurveNormalForms.SumNeZero

noncomputable section

open scoped LaurentSeries


namespace Arithmetic.MilnorWood.GenusImpl.HSRCoeffSingleOfNeTheory

open NormalForms CoeffNsmulSingleZeroMulEqSmulTheory MvPolynomialTotalDegreeCondition_14

variable {L : Type} [Field L] {g : ℕ}

def subsetAdjoin (C : MvPolynomialPolynomialConstBallData L g) (j : ℕ) : C.ring := ⟨C.f j, Algebra.subset_adjoin ⟨j, rfl⟩⟩

theorem subsetAdjoinIdentity_4 (C : MvPolynomialPolynomialConstBallData L g) {N : ℕ} (t : Fin (4 * g + 1) → Fin (N + 1)) :
    (⟨arithmeticGenus_2 C t, addMemFMembershipMem t⟩ : C.ring) = subsetAdjoin C (4 * g + 1) + ∑ j, ((t j : ℕ) : L) • subsetAdjoin C j := by
  apply Subtype.ext
  simp only [arithmeticGenus_2, subsetAdjoin, Subalgebra.coe_add]
  congr 1
  rw [AddSubmonoidClass.coe_finsetSum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [GenusImpl.algebraMapIdentity_7]
  exact (Algebra.smul_def _ _).symm

theorem addMembershipEqSubsetAdjoin (C : MvPolynomialPolynomialConstBallData L g) {N : ℕ} (u : Fin (4 * g) → Fin (N + 1)) :
    (⟨addMembership_3 C u, addMembershipMembership u⟩ : C.ring) = subsetAdjoin C (4 * g) + ∑ j, ((u j : ℕ) : L) • subsetAdjoin C j := by
  apply Subtype.ext
  simp only [addMembership_3, subsetAdjoin, Subalgebra.coe_add]
  congr 1
  rw [AddSubmonoidClass.coe_finsetSum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [GenusImpl.algebraMapIdentity_7]
  exact (Algebra.smul_def _ _).symm

theorem algebraMapMemIdeal_2 {C : MvPolynomialPolynomialConstBallData L g} (hC : C.IsAdmissibleImpl) (χ : C.ring →ₐ[L] L) (x : C.ring) :
    x - algebraMap L C.ring (χ x) ∈ Ideal.span (Set.range fun j : Fin (4 * g + 2) =>
      subsetAdjoin C j - algebraMap L C.ring (χ (subsetAdjoin C j))) := by
  obtain ⟨x, hx⟩ := x
  have hx' : x ∈ Algebra.adjoin L (C.f '' Set.Iic (4 * g + 1)) := FinsumInductionImageSubsetRangeTheory.adjoinIdentity_4 hC ▸ hx
  induction hx' using Algebra.adjoin_induction with
  | mem x h =>
    obtain ⟨j, hj, rfl⟩ := h
    refine Ideal.subset_span ⟨⟨j, by simp at hj; omega⟩, rfl⟩
  | algebraMap r =>
    have : (⟨algebraMap L L⸨X⸩ r, hx⟩ : C.ring) = algebraMap L C.ring r := rfl
    rw [this, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply, sub_self]
    exact Ideal.zero_mem _
  | add x y hx1 hy1 ihx ihy =>
    have hxr : x ∈ C.ring := FinsumInductionImageSubsetRangeTheory.adjoinIdentity_4 hC ▸ hx1
    have hyr : y ∈ C.ring := FinsumInductionImageSubsetRangeTheory.adjoinIdentity_4 hC ▸ hy1
    have e : (⟨x + y, hx⟩ : C.ring) = ⟨x, hxr⟩ + ⟨y, hyr⟩ := rfl
    rw [e, map_add, map_add, add_sub_add_comm]
    exact Ideal.add_mem _ (ihx hxr) (ihy hyr)
  | mul x y hx1 hy1 ihx ihy =>
    have hxr : x ∈ C.ring := FinsumInductionImageSubsetRangeTheory.adjoinIdentity_4 hC ▸ hx1
    have hyr : y ∈ C.ring := FinsumInductionImageSubsetRangeTheory.adjoinIdentity_4 hC ▸ hy1
    have e : (⟨x * y, hx⟩ : C.ring) = ⟨x, hxr⟩ * ⟨y, hyr⟩ := rfl
    have key : (⟨x, hxr⟩ : C.ring) * ⟨y, hyr⟩ - algebraMap L C.ring (χ (⟨x, hxr⟩ * ⟨y, hyr⟩)) =
        (⟨x, hxr⟩ - algebraMap L C.ring (χ ⟨x, hxr⟩)) * ⟨y, hyr⟩ +
          algebraMap L C.ring (χ ⟨x, hxr⟩) * (⟨y, hyr⟩ - algebraMap L C.ring (χ ⟨y, hyr⟩)) := by
      rw [map_mul, map_mul]; ring
    rw [e, key]
    exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ (ihx hxr)) (Ideal.mul_mem_left _ _ (ihy hyr))

theorem idealSpanEq {C : MvPolynomialPolynomialConstBallData L g} (hC : C.IsAdmissibleImpl) {χ χ' : C.ring →ₐ[L] L}
    (h : ∀ j ≤ 4 * g + 1, χ' (subsetAdjoin C j) = χ (subsetAdjoin C j)) : χ' = χ := by
  ext x
  have hx := algebraMapMemIdeal_2 hC χ x
  have hkerImpl : Ideal.span (Set.range fun j : Fin (4 * g + 2) =>
      subsetAdjoin C j - algebraMap L C.ring (χ (subsetAdjoin C j))) ≤ RingHom.ker χ' := by
    rw [Ideal.span_le]
    rintro _ ⟨j, rfl⟩
    simp [RingHom.mem_ker, h j (by omega)]
  have := hkerImpl hx
  rw [RingHom.mem_ker, map_sub, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply, sub_eq_zero] at this
  exact this

theorem ringHomLeIdeal_3 {C : MvPolynomialPolynomialConstBallData L g} (hC : C.IsAdmissibleImpl) (χ : C.ring →ₐ[L] L) :
    RingHom.ker χ ≤ Ideal.span (Set.range fun j : Fin (4 * g + 2) =>
      subsetAdjoin C j - algebraMap L C.ring (χ (subsetAdjoin C j))) := by
  intro x hx
  have := algebraMapMemIdeal_2 hC χ x
  rwa [RingHom.mem_ker.1 hx, map_zero, sub_zero] at this

theorem algebraMapMemRingHom {A : Type} [CommRing A] [Algebra L A] (χ : A →ₐ[L] L) {y₀ : A}
    (hy₀ : y₀ ∈ RingHom.ker χ) (h : RingHom.ker χ ≤ Ideal.span {y₀} ⊔ RingHom.ker χ ^ 2) {x : A}
    (hx : x ∈ RingHom.ker χ) : ∃ c : L, x - algebraMap L A c * y₀ ∈ RingHom.ker χ ^ 2 := by
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 (h hx)
  obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.1 ha
  refine ⟨χ r, ?_⟩
  have hr : r - algebraMap L A (χ r) ∈ RingHom.ker χ := by simp [RingHom.mem_ker]
  have e : r * y₀ + b - algebraMap L A (χ r) * y₀ = (r - algebraMap L A (χ r)) * y₀ + b := by ring
  rw [e]
  refine Ideal.add_mem _ ?_ hb
  rw [pow_two]
  exact Ideal.mul_mem_mul hr hy₀

theorem ringHomLeIdeal_2 {A : Type} [CommRing A] [Algebra L A] (χ : A →ₐ[L] L) {y₀ w : A}
    (hy₀ : y₀ ∈ RingHom.ker χ) (h : RingHom.ker χ ≤ Ideal.span {y₀} ⊔ RingHom.ker χ ^ 2) {k : L}
    (hk : k ≠ 0) (hw : w - algebraMap L A k * y₀ ∈ RingHom.ker χ ^ 2) :
    RingHom.ker χ ≤ Ideal.span {w} ⊔ RingHom.ker χ ^ 2 := by
  intro x hx
  obtain ⟨c, hc⟩ := algebraMapMemRingHom χ hy₀ h hx
  refine Submodule.mem_sup.2 ⟨algebraMap L A (c / k) * w,
    Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self w), x - algebraMap L A (c / k) * w, ?_, by ring⟩
  have e : x - algebraMap L A (c / k) * w =
      (x - algebraMap L A c * y₀) - algebraMap L A (c / k) * (w - algebraMap L A k * y₀) := by
    rw [mul_sub, ← mul_assoc, ← map_mul, div_mul_cancel₀ c hk]
    ring
  rw [e]
  exact Ideal.sub_mem _ hc (Ideal.mul_mem_left _ _ hw)

theorem coeffConditionAlgebraMap_2 {a : ℕ} (ha : 0 < a) {y : L⸨X⸩} (hy : CoeffCondition_2 a y) (r : L) :
    CoeffCondition_2 a (y - algebraMap L L⸨X⸩ r) := by
  rw [GenusImpl.algebraMapEqHahnSeries]
  refine ⟨?_, fun n hn => ?_⟩
  · rw [HahnSeries.coeff_sub, HahnSeries.coeff_single_of_ne (by omega), sub_zero, hy.1]
  · rw [HahnSeries.coeff_sub, HahnSeries.coeff_single_of_ne (by omega), sub_zero, hy.2 n hn]

theorem yNeOrder_2 {a : ℕ} {y : L⸨X⸩} (hy : CoeffCondition_2 a y) :
    y ≠ 0 ∧ y.order = -(a : ℤ) := by
  have hNeInProof : y ≠ 0 := fun h => by
    have h1 := hy.1
    rw [h, HahnSeries.coeff_zero] at h1
    exact zero_ne_one h1
  refine ⟨hNeInProof, le_antisymm (HahnSeries.order_le_of_coeff_ne_zero (by rw [hy.1]; exact one_ne_zero)) ?_⟩
  by_contra hlt
  push Not at hlt
  exact hNeInProof (HahnSeries.coeff_order_eq_zero.1 (hy.2 _ hlt))

theorem isIntegrallyClosedIffMvPolynomial [IsAlgClosed L] (hSR : CharZeroValuationSubringCondition_2)
    (hAnalyticAtLeMax : IsAlgClosedIsAdmissibleCondition) {C : MvPolynomialPolynomialConstBallData L g} (hC : C.IsAdmissibleImpl) (hg : 0 < g) {N : ℕ}
    (hN : ∀ i j : Fin (N + 1), ((i : ℕ) : L) = ((j : ℕ) : L) → i = j) (hCoeffLeN : 4 * g + 1 ≤ N)
    (F : (Fin (4 * g + 1) → Fin (N + 1)) → (Fin (4 * g) → Fin (N + 1)) → MvPolynomial (Fin 2) L)
    (hF : ∀ t u, MvPolynomialAevalCondition_4 (4 * g + 1) (4 * g) (arithmeticGenus_2 C t) (addMembership_3 C u) (F t u)) :
    IsIntegrallyClosed C.ring ↔ ∀ χ : C.ring →ₐ[L] L, ∃ t u,
      MvPolynomial.eval ![χ ⟨arithmeticGenus_2 C t, addMemFMembershipMem t⟩, χ ⟨addMembership_3 C u, addMembershipMembership u⟩]
        (MvPolynomial.pderiv 1 (F t u)) ≠ 0 := by
  classical
  obtain ⟨h1, h2, h3⟩ := (hAnalyticAtLeMax g).1 L C hC
  have hcop : (4 * g + 1).Coprime (4 * g) := by simp
  have hSR' := fun t u => hSR L g (4 * g + 1) (4 * g) C ⟨arithmeticGenus_2 C t, addMemFMembershipMem t⟩ ⟨addMembership_3 C u, addMembershipMembership u⟩
    (F t u) hC (by omega) (by omega) hcop (coeffCondition_18 hC t) (coeffConditionAddMembership hC u) (hF t u)
  constructor
  swap
  · intro h
    refine h1.2 fun χ => ?_
    obtain ⟨t, u, htu⟩ := h χ
    obtain ⟨-, hk⟩ := ((hSR' t u).2 χ).1 htu
    exact ⟨_, by simp [RingHom.mem_ker], hk⟩
  intro hfinComp χ
  obtain ⟨y₀, hy₀, hkerImpl⟩ := h1.1 hfinComp χ
  set e : ℕ → C.ring := fun j => subsetAdjoin C j - algebraMap L C.ring (χ (subsetAdjoin C j)) with measurableEquivPiFinSuccAbove
  have he : ∀ j, e j ∈ RingHom.ker χ := fun j => by simp [e, RingHom.mem_ker]
  choose c hc using fun j => algebraMapMemRingHom χ hy₀ hkerImpl (he j)
  have hc0 : ∃ j ≤ 4 * g + 1, c j ≠ 0 := by
    by_contra! hallImpl
    apply h2 χ
    refine (ringHomLeIdeal_3 hC χ).trans ?_
    rw [Ideal.span_le]
    rintro _ ⟨j, rfl⟩
    have := hc j
    rw [hallImpl j (by omega), map_zero, zero_mul, sub_zero] at this
    exact this
  obtain ⟨t, ht⟩ := sumNeZero_4 (ι := Unit) hN {()} (by rw [Finset.card_singleton]; omega) (fun _ => c (4 * g + 1))
    (fun _ j => c j) (by
      intro _ _
      by_cases h : c (4 * g + 1) = 0
      · right
        obtain ⟨j, hj, hcj⟩ := hc0
        have hj' : j < 4 * g + 1 := lt_of_le_of_ne hj (by rintro rfl; exact hcj h)
        intro hvImpl
        exact hcj (congrFun hvImpl ⟨j, hj'⟩)
      · exact Or.inl h)
  have hk := ht () (Finset.mem_singleton_self _)
  set k := c (4 * g + 1) + ∑ j : Fin (4 * g + 1), c j * ((t j : ℕ) : L) with taylorInProof
  set y : C.ring := ⟨arithmeticGenus_2 C t, addMemFMembershipMem t⟩ with cardInProof_146
  set w := y - algebraMap L C.ring (χ y) with algebraMapInProof_188
  have hvalImpl : ∀ χ' : C.ring →ₐ[L] L, χ' y = χ' (subsetAdjoin C (4 * g + 1)) +
      ∑ j : Fin (4 * g + 1), ((t j : ℕ) : L) * χ' (subsetAdjoin C j) := by
    intro χ'
    rw [cardInProof_146, subsetAdjoinIdentity_4, map_add, map_sum]
    simp only [map_smul, smul_eq_mul]
  have hwe : w - algebraMap L C.ring k * y₀ = (e (4 * g + 1) - algebraMap L C.ring (c (4 * g + 1)) * y₀) +
      ∑ j : Fin (4 * g + 1), algebraMap L C.ring ((t j : ℕ) : L) * (e j - algebraMap L C.ring (c j) * y₀) := by
    have hsum : ∑ j : Fin (4 * g + 1), algebraMap L C.ring ((t j : ℕ) : L) * (e j - algebraMap L C.ring (c j) * y₀) =
        ∑ j : Fin (4 * g + 1), algebraMap L C.ring ((t j : ℕ) : L) * e j -
          (∑ j : Fin (4 * g + 1), algebraMap L C.ring (c j * ((t j : ℕ) : L))) * y₀ := by
      rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => by rw [map_mul]; ring
    have hwy : w = e (4 * g + 1) + ∑ j : Fin (4 * g + 1), algebraMap L C.ring ((t j : ℕ) : L) * e j := by
      rw [algebraMapInProof_188, hvalImpl χ, cardInProof_146, subsetAdjoinIdentity_4]
      simp only [e, Algebra.smul_def, map_add, map_sum, map_mul, mul_sub, Finset.sum_sub_distrib]
      ring
    rw [hsum, hwy, taylorInProof, map_add, map_sum]
    ring
  have hw : w - algebraMap L C.ring k * y₀ ∈ RingHom.ker χ ^ 2 := by
    rw [hwe]
    exact Ideal.add_mem _ (hc _) (Ideal.sum_mem _ fun j _ => Ideal.mul_mem_left _ _ (hc j))
  have hHSR_2 := ringHomLeIdeal_2 χ hy₀ hkerImpl hk hw
  obtain ⟨hw1, hw2Impl⟩ := yNeOrder_2
    (coeffConditionAlgebraMap_2 (by omega) (coeffCondition_18 hC t) (χ y))
  have hwne : w ≠ 0 := fun h => hw1 (congrArg Subtype.val h)
  have hQ := h3 (4 * g + 1) w hwne hw2Impl
  have hFiniteOfEncardLeCoeIdentity : {χ' : C.ring →ₐ[L] L | χ' w = 0}.Finite := Set.finite_of_encard_le_coe hQ
  set s := hFiniteOfEncardLeCoeIdentity.toFinset.erase χ with hs_defImpl
  have hs : s.card ≤ N := by
    have h4 : hFiniteOfEncardLeCoeIdentity.toFinset.card ≤ 4 * g + 1 := by
      rw [hFiniteOfEncardLeCoeIdentity.encard_eq_coe_toFinset_card] at hQ
      exact_mod_cast hQ
    calc s.card ≤ hFiniteOfEncardLeCoeIdentity.toFinset.card := Finset.card_erase_le
      _ ≤ N := by omega
  have hValuationIdentity_26 : ∀ χ' : C.ring →ₐ[L] L, χ' w = χ' y - χ y := by
    intro χ'
    rw [algebraMapInProof_188, map_sub, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply]
  have hHSR : ∀ (u : Fin (4 * g) → Fin (N + 1)) (χ' : C.ring →ₐ[L] L),
      χ' ⟨addMembership_3 C u, addMembershipMembership u⟩ = χ' (subsetAdjoin C (4 * g)) +
        ∑ j : Fin (4 * g), ((u j : ℕ) : L) * χ' (subsetAdjoin C j) := by
    intro u χ'
    rw [addMembershipEqSubsetAdjoin, map_add, map_sum]
    simp only [map_smul, smul_eq_mul]
  set d : (C.ring →ₐ[L] L) → ℕ → L := fun χ' j => χ' (subsetAdjoin C j) - χ (subsetAdjoin C j) with hSubEqD
  obtain ⟨u, hu⟩ := sumNeZero_4 hN s hs (fun χ' => d χ' (4 * g)) (fun χ' j => d χ' j) (by
    intro χ' hχ'
    by_contra! hzeroImpl
    obtain ⟨h4, hvImpl⟩ := hzeroImpl
    obtain ⟨hNeInProof, hmem⟩ := Finset.mem_erase.1 hχ'
    rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, hValuationIdentity_26, sub_eq_zero] at hmem
    apply hNeInProof
    have hlowImpl : ∀ j ≤ 4 * g, χ' (subsetAdjoin C j) = χ (subsetAdjoin C j) := by
      intro j hj
      rcases lt_or_eq_of_le hj with hj | rfl
      · have := congrFun hvImpl ⟨j, hj⟩
        simpa [d, sub_eq_zero] using this
      · simpa [d, sub_eq_zero] using h4
    apply idealSpanEq hC
    intro j hj
    rcases lt_or_eq_of_le hj with hj | rfl
    · exact hlowImpl j (by omega)
    · rw [hvalImpl χ', hvalImpl χ] at hmem
      have hsum : ∑ j : Fin (4 * g + 1), ((t j : ℕ) : L) * χ' (subsetAdjoin C j) =
          ∑ j : Fin (4 * g + 1), ((t j : ℕ) : L) * χ (subsetAdjoin C j) :=
        Finset.sum_congr rfl fun j _ => by rw [hlowImpl j (by omega)]
      rw [hsum] at hmem
      exact add_right_cancel hmem)
  have huniq : ∀ χ' : C.ring →ₐ[L] L, χ' y = χ y →
      χ' ⟨addMembership_3 C u, addMembershipMembership u⟩ = χ ⟨addMembership_3 C u, addMembershipMembership u⟩ → χ' = χ := by
    intro χ' hy' hz'
    by_contra hNeInProof
    have hmem : χ' ∈ s := Finset.mem_erase.2 ⟨hNeInProof, by
      rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, hValuationIdentity_26, hy', sub_self]⟩
    apply hu χ' hmem
    rw [hHSR u χ', hHSR u χ] at hz'
    have hsum : ∑ j : Fin (4 * g), (χ' (subsetAdjoin C j) - χ (subsetAdjoin C j)) * ((u j : ℕ) : L) =
        ∑ j : Fin (4 * g), ((u j : ℕ) : L) * χ' (subsetAdjoin C j) -
          ∑ j : Fin (4 * g), ((u j : ℕ) : L) * χ (subsetAdjoin C j) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    show χ' (subsetAdjoin C (4 * g)) - χ (subsetAdjoin C (4 * g)) +
      ∑ j : Fin (4 * g), (χ' (subsetAdjoin C j) - χ (subsetAdjoin C j)) * ((u j : ℕ) : L) = 0
    rw [hsum]
    linear_combination hz'
  exact ⟨t, u, ((hSR' t u).2 χ).2 ⟨huniq, hHSR_2⟩⟩

end Arithmetic.MilnorWood.GenusImpl.HSRCoeffSingleOfNeTheory
