module

public import P.DiophantineApplications.RationalDistanceSets.CorollariesCondition4

public section

namespace Corollaries.RationalDistanceSets

open NumberField Module MvPolynomial Corollaries.ModelValuationSubringFieldAdjoinData Arithmetic.V.EffectiveForm

private lemma coeffEqSupport_7 {σ : Type} (P : MvPolynomial σ ℤ)
    {s : Finset (σ →₀ ℕ)} (h : P.support ⊆ s) :
    ∑ a ∈ s, (P.coeff a).natAbs = ∑ a ∈ P.support, (P.coeff a).natAbs :=
  (Finset.sum_subset h fun a _ ha => by simp [notMem_support_iff.mp ha]).symm

private lemma supportBound_3 {σ : Type} (P Q : MvPolynomial σ ℤ) :
    ∑ a ∈ (P + Q).support, ((P + Q).coeff a).natAbs ≤
      ∑ a ∈ P.support, (P.coeff a).natAbs + ∑ a ∈ Q.support, (Q.coeff a).natAbs := by
  classical
  rw [← coeffEqSupport_7 P (Finset.subset_union_left (s₂ := Q.support)),
    ← coeffEqSupport_7 Q (Finset.subset_union_right (s₁ := P.support)),
    ← coeffEqSupport_7 (P + Q) support_add, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun a _ => by simpa using Int.natAbs_add_le (P.coeff a) (Q.coeff a)

private lemma mvPolynomialEqOne_6 {σ : Type} (i : σ) :
    ∑ a ∈ (X i : MvPolynomial σ ℤ).support, ((X i : MvPolynomial σ ℤ).coeff a).natAbs = 1 := by
  classical
  simp [support_X, coeff_X]

private lemma supportIdentity_16 {σ : Type} (P : MvPolynomial σ ℤ) :
    ∑ a ∈ (-P).support, ((-P).coeff a).natAbs = ∑ a ∈ P.support, (P.coeff a).natAbs := by
  simp [support_neg]

private abbrev CorollariesCarrier (M : ℕ) : Type :=
  ((Fin M ⊕ Fin M) ⊕ (Fin M × Fin M ⊕ Fin M × Fin M)) ⊕ Unit ⊕ Fin M

private noncomputable def mvPolynomialInProof_738 {M : ℕ} (a : Fin M) : MvPolynomial (CorollariesCarrier M) ℤ :=
  X (.inr (.inr a)) - X (.inr (.inl ())) + X (.inl (.inl (.inl a)))

private lemma boundedDegreeMvPolynomial_84 {M g : ℕ} (hg : 2 ≤ g) (a : Fin M) :
    Bounded g (mvPolynomialInProof_738 a) := by
  refine ⟨?_, ?_⟩
  · refine (totalDegree_add _ _).trans
      (max_le ((totalDegree_sub _ _).trans (max_le ?_ ?_)) ?_) <;>
      simp only [totalDegree_X] <;> omega
  · calc _ ≤ 3 := by
          refine (supportBound_3 _ _).trans ?_
          rw [sub_eq_add_neg]
          refine (Nat.add_le_add_right (supportBound_3 _ _) _).trans ?_
          simp only [supportIdentity_16, mvPolynomialEqOne_6]
          norm_num
      _ ≤ 2 ^ 2 := by norm_num
      _ ≤ 2 ^ g := Nat.pow_le_pow_right two_pos hg

private lemma endConditionGtOne {K : Type} [Field K] {M : ℕ} (e e' : Fin M → K) (x : K) :
    EndCondition mvPolynomialInProof_738 (elimInProof_61 e e') (finrankIdentityDep e x) fun _ _ => 1 := by
  refine ⟨fun a => ?_, ?_, fun _ _ => by simp, fun _ a => ?_⟩
  · simp [mvPolynomialInProof_738, elimInProof_61, finrankIdentityDep]
  · convert one_ne_zero (α := K)
    convert Matrix.det_one (n := Fin M) (R := K)
    ext i j
    simp [mvPolynomialInProof_738, pderiv_X, Pi.single_apply, Matrix.one_apply]
  · simp [mvPolynomialInProof_738, pderiv_X, Pi.single_apply]

private lemma evalNeZero {K : Type} [Field K] {N : ℕ} {S : Set K}
    (hS : (N : ℕ∞) < S.encard) (H : MvPolynomial Unit K) (hH : H ≠ 0) (hdegImpl : H.totalDegree ≤ N) :
    ∃ x ∈ S, eval (fun _ => x) H ≠ 0 := by
  obtain ⟨S', hHSIdentity_2, hS'⟩ := Set.exists_subset_encard_eq (Order.add_one_le_of_lt hS)
  have hfin : S'.Finite := Set.finite_of_encard_eq_coe hS'
  by_contra! h
  refine hH (eq_zero_of_eval_zero_at_prod_finset H (fun _ => hfin.toFinset) (fun _ => ?_)
    fun y hy => ?_)
  · have hcard : hfin.toFinset.card = N + 1 := by
      rw [← Nat.cast_inj (R := ℕ∞), ← Set.Finite.encard_eq_coe_toFinset_card, hS']
      rfl
    rw [hcard]
    exact Nat.lt_succ_of_le ((degreeOf_le_totalDegree H _).trans hdegImpl)
  · have hy' : y = fun _ => y () := funext fun _ => rfl
    rw [hy']
    exact h _ (hHSIdentity_2 ((Set.Finite.mem_toFinset hfin).mp (hy ())))

theorem rangeHSdef : CharZeroIsAlgClosedCondition_30 := by
  intro G g M K _ _ e e' T hG hg hK hT
  classical
  set S := T \ Set.range e with hSdef
  have hrange : (Set.range e).encard ≤ M := by
    have : Set.range e = ((Finset.univ.image e : Finset K) : Set K) := by simp
    rw [this, Set.encard_coe_eq_coe_finsetCard, Nat.cast_le]
    exact Finset.card_image_le.trans (by simp)
  have hS : ((G g : ℕ) : ℕ∞) < S.encard := by
    by_contra! h
    have : T.encard ≤ ((G g + M : ℕ) : ℕ∞) := by
      calc T.encard ≤ (S ∪ Set.range e).encard := Set.encard_le_encard (by simp [hSdef])
        _ ≤ S.encard + (Set.range e).encard := Set.encard_union_le _ _
        _ ≤ _ := by push_cast; exact add_le_add h hrange
    exact absurd hT (not_lt.mpr this)
  obtain ⟨p, hp, finsuppSingle_53⟩ := hG g _ Unit (Fin M) mvPolynomialInProof_738
    (by simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_prod, Fintype.card_unit]
        nlinarith)
    (fun a => boundedDegreeMvPolynomial_84 (by nlinarith) a) K hK (elimInProof_61 e e')
    ((fun x => (finrankIdentityDep e x, fun _ _ => (1 : K))) '' S)
    (by rintro _ ⟨x, _, rfl⟩; exact endConditionGtOne e e' x)
    (fun H hH hdegImpl => by
      obtain ⟨x, hx, hNeInProof⟩ := evalNeZero hS H hH hdegImpl
      exact ⟨_, ⟨x, hx, rfl⟩, hNeInProof⟩)
  obtain ⟨x, ⟨hxTImpl, hxe⟩, rfl⟩ := hp
  exact ⟨x, hxTImpl, fun a h => hxe ⟨a, h.symm⟩, finsuppSingle_53⟩

end Corollaries.RationalDistanceSets
