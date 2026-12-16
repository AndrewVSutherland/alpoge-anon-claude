import P.MilnorWoodMethod.RootMonodromy.BirationalData
import P.MilnorWoodMethod.BoundedCocycles.SwapIdentitySwap
import P.MilnorWoodMethod.BoundedCocycles.HstepPerm

namespace Arithmetic.MilnorWood.RootMonodromy.MapUnionFilterEqTheory

open Arithmetic.MilnorWood.Order Arithmetic.MilnorWood.TranspositionSystems Equiv

variable {d : ℕ}

theorem toMonoidHomPresentedGroupEq {π : Perm (Fin d)} {φ φ' : MulAut (DualNumberInProof d)} (h : RedAlgebraMapMapAlgebraMapOnFunData π φ) (h' : RedAlgebraMapMapAlgebraMapOnFunData π φ') :
    φ = φ' := by
  have : φ.toMonoidHom = φ'.toMonoidHom := PresentedGroup.ext fun i => (h i).trans (h' i).symm
  exact MulEquiv.ext fun g => DFunLike.congr_fun this g

theorem permInProof_4 : RedAlgebraMapMapAlgebraMapOnFunData (1 : Perm (Fin d)) 1 := by
  intro p
  have : (Finset.univ.filter fun q => (1 : Perm (Fin d)) p < q ∧ (1 : Perm (Fin d))⁻¹ q < p) = ∅ :=
    Finset.filter_eq_empty_iff.2 fun q _ h => lt_asymm h.1 (by simpa using h.2)
  rw [this]
  simp [cardLeAdd, matrixNeNatAbs]

private theorem xLtY_2 {a b x y : Fin d} (hab : (b : ℕ) = a + 1) (h : swap a b x < swap a b y)
    (hNeInProof : ¬(x = b ∧ y = a)) : x < y := by
  rw [swap_apply_def, swap_apply_def] at h
  split_ifs at h <;> simp only [Fin.lt_def, Fin.ext_iff] at * <;> omega

private theorem toEmbeddingIdentity (π : Perm (Fin d)) : ∃ φ : MulAut (DualNumberInProof d), RedAlgebraMapMapAlgebraMapOnFunData π φ ∧
    ∀ P : Finset (Fin d), (∀ p ∈ P, ∀ q ∉ P, q < p → π q < π p) →
      φ (cardLeAdd P) = cardLeAdd (P.map π.toEmbedding) := by
  refine hstepPerm d (fun π => ∃ φ : MulAut (DualNumberInProof d), RedAlgebraMapMapAlgebraMapOnFunData π φ ∧
    ∀ P : Finset (Fin d), (∀ p ∈ P, ∀ q ∉ P, q < p → π q < π p) →
      φ (cardLeAdd P) = cardLeAdd (P.map π.toEmbedding)) ⟨1, permInProof_4, fun P _ => ?_⟩ ?_ π
  · have hP : P.map (1 : Perm (Fin d)).toEmbedding = P := by
      ext x
      simp only [Finset.mem_map_equiv]
      exact Iff.rfl
    rw [hP]
    rfl
  · rintro π a b hab hlt ⟨ψ, hψ, hConstantCoeffEqRescale⟩
    obtain ⟨φ, hφ⟩ := (swapIdentitySwap d a b).1 hab
    refine ⟨φ * ψ, ((swapIdentitySwap d a b).2 φ hφ).2 π ψ hlt hψ, fun P hP => ?_⟩
    have hValuationEqBy_13 : ∀ p ∈ P, ∀ q ∉ P, q < p → π q < π p := fun p hp q hq hqp => by
      refine xLtY_2 hab (hP p hp q hq hqp) ?_
      rintro ⟨h1, h2⟩
      have e1 : q = π⁻¹ b := by rw [← h1]; simp
      have e2 : p = π⁻¹ a := by rw [← h2]; simp
      rw [e1, e2] at hqp
      exact lt_asymm hqp hlt
    have hba : b ∈ P.map π.toEmbedding → a ∈ P.map π.toEmbedding := by
      intro hb
      rw [Finset.mem_map_equiv] at hb ⊢
      by_contra ha
      have := hP _ hb _ ha hlt
      simp [Perm.mul_apply] at this
      rw [Fin.lt_def] at this
      omega
    rw [MulAut.mul_apply, hConstantCoeffEqRescale P hValuationEqBy_13, ((swapIdentitySwap d a b).2 φ hφ).1 _ hba, Finset.map_map]
    rfl

theorem existsMulAutDualNumber (π : Perm (Fin d)) : ∃ φ : MulAut (DualNumberInProof d), RedAlgebraMapMapAlgebraMapOnFunData π φ :=
  (toEmbeddingIdentity π).imp fun _ h => h.1

theorem toEmbeddingIdentity_4 {π : Perm (Fin d)} {φ : MulAut (DualNumberInProof d)} (h : RedAlgebraMapMapAlgebraMapOnFunData π φ) (P : Finset (Fin d))
    (hP : ∀ p ∈ P, ∀ q ∉ P, q < p → π q < π p) : φ (cardLeAdd P) = cardLeAdd (P.map π.toEmbedding) := by
  obtain ⟨ψ, hψ, hc⟩ := toEmbeddingIdentity π
  rw [toMonoidHomPresentedGroupEq h hψ]
  exact hc P hP

theorem liftHlift_2 {π π' : Perm (Fin d)} {φ φ' : MulAut (DualNumberInProof d)} (h : RedAlgebraMapMapAlgebraMapOnFunData π φ) (h' : RedAlgebraMapMapAlgebraMapOnFunData π' φ')
    (haddImpl : ArithmeticOrderCondition π π') : RedAlgebraMapMapAlgebraMapOnFunData (π' * π) (φ' * φ) := by
  choose lift hlift using existsMulAutDualNumber (d := d)
  have key : ∀ π' : Perm (Fin d), ∀ π, ArithmeticOrderCondition π π' → ∀ ψ, RedAlgebraMapMapAlgebraMapOnFunData π ψ → RedAlgebraMapMapAlgebraMapOnFunData (π' * π) (lift π' * ψ) := by
    refine hstepPerm d (fun π' => ∀ π, ArithmeticOrderCondition π π' → ∀ ψ, RedAlgebraMapMapAlgebraMapOnFunData π ψ → RedAlgebraMapMapAlgebraMapOnFunData (π' * π) (lift π' * ψ))
      ?_ ?_
    · intro π _ ψ hψ
      rw [toMonoidHomPresentedGroupEq (hlift 1) permInProof_4]
      simpa using hψ
    · rintro π' a b hab hlt IH π haddImpl ψ hψ
      obtain ⟨φ, hφ⟩ := (swapIdentitySwap d a b).1 hab
      have h1 : lift (swap a b * π') = φ * lift π' :=
        toMonoidHomPresentedGroupEq (hlift _) (((swapIdentitySwap d a b).2 φ hφ).2 π' _ hlt (hlift π'))
      have hIntegralAddIdentity : ArithmeticOrderCondition π π' := fun p q hpq hinv => by
        refine xLtY_2 hab (by simpa [Perm.mul_apply] using haddImpl p q hpq hinv) ?_
        rintro ⟨h1, h2⟩
        have e1 : π q = π'⁻¹ b := by rw [← h1]; simp
        have e2 : π p = π'⁻¹ a := by rw [← h2]; simp
        rw [e1, e2] at hinv
        exact lt_asymm hinv hlt
      have hlt' : (π' * π)⁻¹ a < (π' * π)⁻¹ b := by
        rcases lt_trichotomy ((π' * π)⁻¹ a) ((π' * π)⁻¹ b) with h | h | h
        · exact h
        · have := (π' * π)⁻¹.injective h
          rw [this] at hab
          omega
        · exfalso
          have := haddImpl _ _ h (by simpa [mul_inv_rev, Perm.mul_apply] using hlt)
          simp [mul_inv_rev, Perm.mul_apply] at this
          rw [Fin.lt_def] at this
          omega
      rw [h1, mul_assoc, mul_assoc]
      exact ((swapIdentitySwap d a b).2 φ hφ).2 _ _ hlt' (IH π hIntegralAddIdentity ψ hψ)
  rw [toMonoidHomPresentedGroupEq h' (hlift π')]
  exact key π' π haddImpl φ h

private theorem pairwiseEqFilter_3 {P Q : Finset (Fin d)} (h : ∀ p ∈ P, ∀ q ∈ Q, p < q) :
    ∀ l : List (Fin d), l.Pairwise (· < ·) →
      l.filter (· ∈ P ∪ Q) = l.filter (· ∈ P) ++ l.filter (· ∈ Q)
  | [], _ => rfl
  | a :: t, hl => by
    rw [List.pairwise_cons] at hl
    have ih := pairwiseEqFilter_3 h t hl.2
    by_cases ha : a ∈ P
    · have fixInProof_2 : a ∉ Q := fun hq => lt_irrefl a (h a ha a hq)
      simp only [List.filter_cons, ha, fixInProof_2, Finset.mem_union, true_or, decide_true, ite_true, decide_false,
        Bool.false_eq_true, ite_false, List.cons_append, List.cons.injEq, true_and]
      simpa using ih
    · by_cases hb : a ∈ Q
      · have hnil : t.filter (· ∈ P) = [] := by
          rw [List.filter_eq_nil_iff]
          intro x hx hxP
          have := h x (by simpa using hxP) a hb
          exact lt_asymm this (hl.1 x hx)
        simp only [List.filter_cons, ha, hb, Finset.mem_union, or_true, decide_true, ite_true,
          decide_false, Bool.false_eq_true, ite_false, hnil, List.nil_append, List.cons.injEq, true_and]
        simpa [hnil] using ih
      · simp only [List.filter_cons, ha, hb, Finset.mem_union, or_self, decide_false, Bool.false_eq_true,
          ite_false]
        simpa using ih

theorem unionEqMul {P Q : Finset (Fin d)} (h : ∀ p ∈ P, ∀ q ∈ Q, p < q) :
    cardLeAdd (P ∪ Q) = cardLeAdd P * cardLeAdd Q := by
  simp only [cardLeAdd, matrixNeNatAbs]
  rw [pairwiseEqFilter_3 h _ (List.pairwise_lt_finRange d), List.map_append, List.prod_append]

theorem genIdentity_26 (i : Fin d) : cardLeAdd {i} = gen i := by
  have h : (List.finRange d).filter (· ∈ ({i} : Finset (Fin d))) = [i] := by
    simp only [Finset.mem_singleton]
    rw [List.filter_eq, List.count_eq_one_of_mem (List.nodup_finRange d) (List.mem_finRange i)]
    rfl
  simp only [cardLeAdd, matrixNeNatAbs, h, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]

theorem colInProof_2 {col : Fin d → ℕ} (hcol : Monotone col) {ρ : Perm (Fin d)}
    (h1 : ∀ i j, col i < col j → ρ i < ρ j) (h2 : ∀ i j, col i = col j → i < j → ρ j < ρ i)
    {φ φ' : MulAut (DualNumberInProof d)} (hφ : RedAlgebraMapMapAlgebraMapOnFunData ρ φ) (hφ' : RedAlgebraMapMapAlgebraMapOnFunData ρ⁻¹ φ') (n : ℕ) :
    GenColCondition col n ((φ' * φ) ^ n) := by
  have hlowImpl : ∀ a k, col k ≠ col a → ρ k < ρ a → k < a := by
    intro a k hNeInProof hlt
    rcases lt_or_gt_of_ne hNeInProof with h | h
    · by_contra hka
      exact absurd (hcol (not_lt.1 hka)) (not_le.2 h)
    · exact absurd (h1 a k h) (not_lt.2 hlt.le)
  have hColIdentity_5 : ∀ p q, col q ≠ col p → q < p → col q < col p := fun p q hNeInProof hqp =>
    lt_of_le_of_ne (hcol hqp.le) hNeInProof
  have hB : ∀ i j, j ∈ elimEqMatrix col i ↔ col j = col i := fun i j => by simp [elimEqMatrix]
  have hToEmbeddingIdentity_2 : ∀ P : Finset (Fin d), (P.map ρ.toEmbedding).map (ρ⁻¹ : Perm (Fin d)).toEmbedding = P := by
    intro P
    ext x
    simp [Finset.mem_map_equiv, Perm.inv_def]
  have key : ∀ i (J : Finset (Fin d)), J ⊆ elimEqMatrix col i → (∀ a ∈ J, ∀ b ∈ elimEqMatrix col i, b < a → b ∈ J) →
      (φ' * φ) (cardLeAdd J) = (cardLeAdd (elimEqMatrix col i))⁻¹ * cardLeAdd J * cardLeAdd (elimEqMatrix col i) ∧
        (φ' * φ) (cardLeAdd (elimEqMatrix col i)) = cardLeAdd (elimEqMatrix col i) := by
    intro i J hJB hJImpl
    set B := elimEqMatrix col i with hBdefImpl
    set J' := B \ J with hJ'
    have hmemB : ∀ j, j ∈ B ↔ col j = col i := hB i
    have hInlIdentity_15 : ∀ a ∈ J, ∀ b ∈ J', a < b := by
      intro a ha b hb
      rw [Finset.mem_sdiff] at hb
      rcases lt_trichotomy a b with h | h | h
      · exact h
      · exact absurd (h ▸ ha) hb.2
      · exact absurd (hJImpl a ha b hb.1 h) hb.2
    have hBLeSubmoduleSystem : B = J ∪ J' := (Finset.union_sdiff_of_subset hJB).symm
    have hsplit : cardLeAdd B = cardLeAdd J * cardLeAdd J' := by rw [hBLeSubmoduleSystem]; exact unionEqMul hInlIdentity_15
    have e1 : φ (cardLeAdd J) = cardLeAdd (J.map ρ.toEmbedding) := toEmbeddingIdentity_4 hφ J fun p hp q hq hqp => by
      have hpB := (hmemB p).1 (hJB hp)
      have coeffInProof_55 : ¬col q = col i := fun h => hq (hJImpl p hp q ((hmemB q).2 h) hqp)
      exact h1 q p (hColIdentity_5 p q (fun h => coeffInProof_55 (h.trans hpB)) hqp)
    have e4 : φ (cardLeAdd B) = cardLeAdd (B.map ρ.toEmbedding) := toEmbeddingIdentity_4 hφ B fun p hp q hq hqp => by
      have hpB := (hmemB p).1 hp
      have coeffInProof_55 : ¬col q = col i := fun h => hq ((hmemB q).2 h)
      exact h1 q p (hColIdentity_5 p q (fun h => coeffInProof_55 (h.trans hpB)) hqp)
    have e2 : cardLeAdd (B.map ρ.toEmbedding) = cardLeAdd (J'.map ρ.toEmbedding) * cardLeAdd (J.map ρ.toEmbedding) := by
      rw [hBLeSubmoduleSystem, Finset.map_union, Finset.union_comm]
      refine unionEqMul ?_
      rintro _ hx _ hy
      obtain ⟨a, ha, rfl⟩ := Finset.mem_map.1 hx
      obtain ⟨b, hb, rfl⟩ := Finset.mem_map.1 hy
      have hab := hInlIdentity_15 b hb a ha
      have hca : col a = col i := (hmemB a).1 (Finset.mem_sdiff.1 ha).1
      have hcb : col b = col i := (hmemB b).1 (hJB hb)
      simpa using h2 b a (hcb.trans hca.symm) hab
    have e3Impl : φ' (cardLeAdd (J'.map ρ.toEmbedding)) = cardLeAdd J' := by
      rw [toEmbeddingIdentity_4 hφ' _ ?_, hToEmbeddingIdentity_2]
      rintro _ hp q hq hqp
      obtain ⟨a, ha, rfl⟩ := Finset.mem_map.1 hp
      obtain ⟨k, rfl⟩ := ρ.surjective q
      have hk : k ∉ J' := fun hk => hq (Finset.mem_map.2 ⟨k, hk, rfl⟩)
      simp only [Equiv.toEmbedding_apply] at hqp ⊢
      simp only [Perm.inv_def, Equiv.symm_apply_apply]
      by_cases hKLePow : k ∈ B
      · have hKLeJ : k ∈ J := by
          by_contra h
          exact hk (Finset.mem_sdiff.2 ⟨hKLePow, h⟩)
        exact hInlIdentity_15 k hKLeJ a ha
      · have hca : col a = col i := (hmemB a).1 (Finset.mem_sdiff.1 ha).1
        exact hlowImpl a k (fun h => hKLePow ((hmemB k).2 (h.trans hca))) hqp
    have hToEmbeddingIdentity : φ' (cardLeAdd (B.map ρ.toEmbedding)) = cardLeAdd B := by
      rw [toEmbeddingIdentity_4 hφ' _ ?_, hToEmbeddingIdentity_2]
      rintro _ hp q hq hqp
      obtain ⟨a, ha, rfl⟩ := Finset.mem_map.1 hp
      obtain ⟨k, rfl⟩ := ρ.surjective q
      have hKLePow : k ∉ B := fun hk => hq (Finset.mem_map.2 ⟨k, hk, rfl⟩)
      simp only [Equiv.toEmbedding_apply] at hqp ⊢
      simp only [Perm.inv_def, Equiv.symm_apply_apply]
      have hca : col a = col i := (hmemB a).1 ha
      exact hlowImpl a k (fun h => hKLePow ((hmemB k).2 (h.trans hca))) hqp
    have finiteIndexInProof_19 : cardLeAdd (J.map ρ.toEmbedding) = (cardLeAdd (J'.map ρ.toEmbedding))⁻¹ * cardLeAdd (B.map ρ.toEmbedding) := by
      rw [e2]; group
    refine ⟨?_, ?_⟩
    · rw [MulAut.mul_apply, e1, finiteIndexInProof_19, map_mul, map_inv, e3Impl, hToEmbeddingIdentity, hsplit]
      group
    · rw [MulAut.mul_apply, e4, hToEmbeddingIdentity]
  have hgen : ∀ i, (φ' * φ) (gen i) = (cardLeAdd (elimEqMatrix col i))⁻¹ * gen i * cardLeAdd (elimEqMatrix col i) ∧
      (φ' * φ) (cardLeAdd (elimEqMatrix col i)) = cardLeAdd (elimEqMatrix col i) := by
    intro i
    set LamAlgebraicNumbersCondition := (elimEqMatrix col i).filter (· < i)
    set NumberFieldIsCMCondition := (elimEqMatrix col i).filter (· ≤ i)
    have hi : i ∈ elimEqMatrix col i := (hB i i).2 rfl
    have hJ2 : NumberFieldIsCMCondition = LamAlgebraicNumbersCondition ∪ {i} := by
      ext j
      simp only [LamAlgebraicNumbersCondition, NumberFieldIsCMCondition, Finset.mem_filter, Finset.mem_union, Finset.mem_singleton]
      constructor
      · rintro ⟨hj, hji⟩
        rcases lt_or_eq_of_le hji with h | h
        · exact Or.inl ⟨hj, h⟩
        · exact Or.inr h
      · rintro (⟨hj, h⟩ | rfl)
        · exact ⟨hj, h.le⟩
        · exact ⟨hi, le_rfl⟩
    have hc2Impl : cardLeAdd NumberFieldIsCMCondition = cardLeAdd LamAlgebraicNumbersCondition * gen i := by
      rw [hJ2, unionEqMul, genIdentity_26]
      intro p hp q hq
      rw [Finset.mem_singleton] at hq
      subst hq
      exact (Finset.mem_filter.1 hp).2
    have k1Impl := key i LamAlgebraicNumbersCondition (Finset.filter_subset _ _) fun a ha b hb hba =>
      Finset.mem_filter.2 ⟨hb, hba.trans (Finset.mem_filter.1 ha).2⟩
    have k2Impl := key i NumberFieldIsCMCondition (Finset.filter_subset _ _) fun a ha b hb hba =>
      Finset.mem_filter.2 ⟨hb, hba.le.trans (Finset.mem_filter.1 ha).2⟩
    have hg : gen i = (cardLeAdd LamAlgebraicNumbersCondition)⁻¹ * cardLeAdd NumberFieldIsCMCondition := by rw [hc2Impl]; group
    refine ⟨?_, k1Impl.2⟩
    rw [hg, map_mul, map_inv, k1Impl.1, k2Impl.1]
    group
  intro i
  obtain ⟨hg, hC⟩ := hgen i
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', MulAut.mul_apply, ih, map_mul, map_mul, map_inv, map_pow, hC, hg]
    group

end Arithmetic.MilnorWood.RootMonodromy.MapUnionFilterEqTheory
