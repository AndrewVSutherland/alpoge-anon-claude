import P.MilnorWoodMethod.BoundedCocycles.BirationalData

namespace Arithmetic.MilnorWood.Order

open Equiv

variable {d : ℕ}

private lemma genEqOrder (i : Fin d) : gen i * gen i = 1 := by
  show PresentedGroup.mk _ (FreeGroup.of i) * PresentedGroup.mk _ (FreeGroup.of i) = 1
  rw [← map_mul]
  exact PresentedGroup.one_of_mem ⟨i, rfl⟩

private lemma genEqX_2 (i : Fin d) (g : DualNumberInProof d) : gen i * (gen i * g) = g := by
  rw [← mul_assoc, genEqOrder, one_mul]

private lemma genIdentity_10 (i : Fin d) : (gen i)⁻¹ = gen i :=
  inv_eq_of_mul_eq_one_right (genEqOrder i)

private lemma oneIdentity_66 : matrixNeNatAbs ([] : List (Fin d)) = 1 := rfl

private lemma genIdentity_3 (x : Fin d) (l : List (Fin d)) : matrixNeNatAbs (x :: l) = gen x * matrixNeNatAbs l := by
  simp [matrixNeNatAbs]

private lemma mulIdentity_80 (l l' : List (Fin d)) : matrixNeNatAbs (l ++ l') = matrixNeNatAbs l * matrixNeNatAbs l' := by
  simp [matrixNeNatAbs]

private def dualNumber_34 (f : Fin d → DualNumberInProof d) (hf : ∀ i, f i * f i = 1) : DualNumberInProof d →* DualNumberInProof d :=
  PresentedGroup.toGroup (f := f) (by rintro _ ⟨i, rfl⟩; simpa using hf i)

private lemma dualNumberIdentity_8 (f : Fin d → DualNumberInProof d) (hf : ∀ i, f i * f i = 1) (i : Fin d) :
    dualNumber_34 f hf (gen i) = f i :=
  PresentedGroup.toGroup.of _

private lemma hom_ext_of_comp_eq {φ ψ : DualNumberInProof d →* DualNumberInProof d} (h : ∀ i, φ (gen i) = ψ (gen i)) : φ = ψ :=
  PresentedGroup.ext h

private lemma nilConsEq_9 (φ : MulAut (DualNumberInProof d)) (l : List (Fin d)) (h : ∀ x ∈ l, φ (gen x) = gen x) :
    φ (matrixNeNatAbs l) = matrixNeNatAbs l := by
  induction l with
  | nil => simp [oneIdentity_66]
  | cons x l ih =>
    rw [genIdentity_3, map_mul, h x (by simp), ih fun y hy => h y (by simp [hy])]

private lemma finRangeIdentity_4 {a b : Fin d} (hab : (b : ℕ) = a + 1) :
    ∃ l₁ l₂ : List (Fin d), List.finRange d = l₁ ++ a :: b :: l₂ ∧ (∀ x ∈ l₁, x < a) ∧
      ∀ y ∈ l₂, b < y := by
  have hb := b.isLt
  obtain ⟨l₁, l₂, e⟩ : ∃ l₁ l₂, List.finRange d = l₁ ++ a :: b :: l₂ := by
    have e := (List.take_append_drop a (List.finRange d)).symm
    rw [List.drop_eq_getElem_cons (by simp only [List.length_finRange]; omega),
      List.drop_eq_getElem_cons (by simp only [List.length_finRange]; omega)] at e
    have h₁ : (List.finRange d)[(a : ℕ)]'(by simp only [List.length_finRange]; omega) = a :=
      Fin.ext (by simp)
    have h₂ : (List.finRange d)[(a : ℕ) + 1]'(by simp only [List.length_finRange]; omega) = b :=
      Fin.ext (by simp [hab])
    simp only [h₁, h₂] at e
    exact ⟨_, _, e⟩
  have hp := List.pairwise_lt_finRange d
  rw [e] at hp
  simp only [List.pairwise_append, List.pairwise_cons] at hp
  exact ⟨l₁, l₂, e, fun x hx => hp.2.2 x hx a (by simp), fun y hy => hp.2.1.2.1 y hy⟩

private def dualNumber_33 (a b i : Fin d) : DualNumberInProof d :=
  if i = a then gen b else if i = b then gen b * gen a * gen b else gen i

private def dualNumber_28 (a b i : Fin d) : DualNumberInProof d :=
  if i = a then gen a * gen b * gen a else if i = b then gen a else gen i

private lemma genEqOne_4 (x y : Fin d) : gen x * gen y * gen x * (gen x * gen y * gen x) = 1 := by
  simp only [mul_assoc, genEqX_2, genEqOrder]

private lemma dualNumberEqOne_3 (a b i : Fin d) :
    dualNumber_33 a b i * dualNumber_33 a b i = 1 := by
  unfold dualNumber_33; split_ifs <;> simp only [genEqOrder, genEqOne_4]

private lemma dualNumberEqOne_2 (a b i : Fin d) :
    dualNumber_28 a b i * dualNumber_28 a b i = 1 := by
  unfold dualNumber_28; split_ifs <;> simp only [genEqOrder, genEqOne_4]

private lemma aNeB {a b : Fin d} (hab : (b : ℕ) = a + 1) : a ≠ b := fun h => by
  rw [h] at hab; omega

private lemma aLtB_20 {a b : Fin d} (hab : (b : ℕ) = a + 1) : a < b :=
  Fin.lt_def.2 (by omega)

private lemma existsDualNumberGen {a b : Fin d} (hab : (b : ℕ) = a + 1) : ∃ φ, EquivSwapCondition a b φ := by
  have hNeInProof := aNeB hab
  let f := dualNumber_34 (dualNumber_33 a b) (dualNumberEqOne_3 a b)
  let g := dualNumber_34 (dualNumber_28 a b) (dualNumberEqOne_2 a b)
  have hf : ∀ i, f (gen i) = dualNumber_33 a b i := dualNumberIdentity_8 _ _
  have hg : ∀ i, g (gen i) = dualNumber_28 a b i := dualNumberIdentity_8 _ _
  have hgf : g.comp f = MonoidHom.id _ := hom_ext_of_comp_eq fun i => by
    simp only [MonoidHom.comp_apply, MonoidHom.id_apply, hf, dualNumber_33]
    split_ifs with h₁ h₂
    · simp [hg, dualNumber_28, hNeInProof.symm, h₁]
    · simp [hg, dualNumber_28, hNeInProof.symm, h₂, mul_assoc, genEqX_2, genEqOrder]
    · simp [hg, dualNumber_28, h₁, h₂]
  have hfg : f.comp g = MonoidHom.id _ := hom_ext_of_comp_eq fun i => by
    simp only [MonoidHom.comp_apply, MonoidHom.id_apply, hg, dualNumber_28]
    split_ifs with h₁ h₂
    · simp [hf, dualNumber_33, hNeInProof.symm, h₁, mul_assoc, genEqX_2, genEqOrder]
    · simp [hf, dualNumber_33, h₂]
    · simp [hf, dualNumber_33, h₁, h₂]
  refine ⟨f.toMulEquiv g hgf hfg, hab, ?_, ?_, ?_⟩
  · show f (gen a) = _
    simp [hf, dualNumber_33]
  · show f (gen b) = _
    simp [hf, dualNumber_33, hNeInProof.symm]
  · intro i h₁ h₂
    show f (gen i) = _
    simp [hf, dualNumber_33, h₁, h₂]

private lemma filterIdentity_42 {l₁ l₂ : List (Fin d)} {a b : Fin d}
    (e : List.finRange d = l₁ ++ a :: b :: l₂) (P : Finset (Fin d)) :
    cardLeAdd P = matrixNeNatAbs (l₁.filter (· ∈ P)) *
      ((if a ∈ P then gen a else 1) * ((if b ∈ P then gen b else 1) * matrixNeNatAbs (l₂.filter (· ∈ P)))) := by
  rw [cardLeAdd, e, List.filter_append, mulIdentity_80, List.filter_cons, List.filter_cons]
  by_cases ha : a ∈ P <;> by_cases hb : b ∈ P <;> simp [ha, hb, genIdentity_3]

private lemma swapIff_2 {a b x : Fin d} {P : Finset (Fin d)} :
    x ∈ P.map (swap a b).toEmbedding ↔ swap a b x ∈ P := by
  simp [Finset.mem_map_equiv]

private lemma swapIdentity_21 {a b : Fin d} (hab : (b : ℕ) = a + 1) {φ : MulAut (DualNumberInProof d)}
    (hφ : EquivSwapCondition a b φ) (P : Finset (Fin d)) (hP : b ∈ P → a ∈ P) :
    φ (cardLeAdd P) = cardLeAdd (P.map (swap a b).toEmbedding) := by
  obtain ⟨l₁, l₂, e, h₁, h₂⟩ := finRangeIdentity_4 hab
  have hlt := aLtB_20 hab
  have hValueNeZero_3 : ∀ x ∈ l₁, x ≠ a ∧ x ≠ b := fun x hx => ⟨(h₁ x hx).ne, ((h₁ x hx).trans hlt).ne⟩
  have hValueNeZero_6 : ∀ y ∈ l₂, y ≠ a ∧ y ≠ b := fun y hy => ⟨(hlt.trans (h₂ y hy)).ne', (h₂ y hy).ne'⟩
  have fix : ∀ l : List (Fin d), (∀ x ∈ l, x ≠ a ∧ x ≠ b) → ∀ Q : Finset (Fin d),
      φ (matrixNeNatAbs (l.filter (· ∈ Q))) = matrixNeNatAbs (l.filter (· ∈ Q)) := fun l hl Q =>
    nilConsEq_9 φ _ fun x hx => hφ.2.2.2 x (hl x (List.mem_of_mem_filter hx)).1
      (hl x (List.mem_of_mem_filter hx)).2
  have statement_eq_proof_type : ∀ l : List (Fin d), (∀ x ∈ l, x ≠ a ∧ x ≠ b) →
      l.filter (· ∈ P.map (swap a b).toEmbedding) = l.filter (· ∈ P) := fun l hl =>
    List.filter_congr fun x hx => by
      simp [swap_apply_of_ne_of_ne (hl x hx).1 (hl x hx).2]
  rw [filterIdentity_42 e, filterIdentity_42 e, map_mul, map_mul, map_mul, fix l₁ hValueNeZero_3,
    fix l₂ hValueNeZero_6, statement_eq_proof_type l₁ hValueNeZero_3, statement_eq_proof_type l₂ hValueNeZero_6]
  simp only [swapIff_2, swap_apply_left, swap_apply_right]
  by_cases ha : a ∈ P <;> by_cases hb : b ∈ P
  · simp [ha, hb, hφ.2.1, hφ.2.2.1, mul_assoc, genEqX_2]
  · simp [ha, hb, hφ.2.1]
  · exact absurd (hP hb) ha
  · simp [ha, hb]

private lemma swapIdentity_18 (a b : Fin d) (π : Perm (Fin d)) (q : Fin d) :
    (swap a b * π)⁻¹ q = π⁻¹ (swap a b q) := by
  rw [mul_inv_rev, swap_inv, Perm.mul_apply]

private lemma swapIff_3 {a b c q : Fin d} (hab : (b : ℕ) = a + 1) (hc : c ≠ b)
    (hq : ¬(c = a ∧ q = a)) : swap a b c < q ↔ c < swap a b q := by
  rw [swap_apply_def, swap_apply_def]
  split_ifs <;> simp only [Fin.lt_def, ← Fin.val_inj, not_and] at * <;> omega

private lemma swapIdentity_17 {a b : Fin d} (hab : (b : ℕ) = a + 1) {π : Perm (Fin d)}
    (hπ : π⁻¹ a < π⁻¹ b) {p : Fin d} (hp : π p ≠ b) :
    ({q | (swap a b * π) p < q ∧ (swap a b * π)⁻¹ q < p} : Finset (Fin d)) =
      ({q | π p < q ∧ π⁻¹ q < p} : Finset (Fin d)).map (swap a b).toEmbedding := by
  ext q
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, swapIff_2, Perm.mul_apply,
    swapIdentity_18]
  refine and_congr_left fun hq => swapIff_3 hab hp fun h => ?_
  have hpa : p = π⁻¹ a := by rw [← h.1]; simp
  rw [h.2, swap_apply_left, hpa] at hq
  exact lt_asymm hπ hq

private lemma swapEqGen {a b : Fin d} (hab : (b : ℕ) = a + 1) {π : Perm (Fin d)}
    (hπ : π⁻¹ a < π⁻¹ b) {p : Fin d} (hp : π p = b) :
    cardLeAdd ({q | (swap a b * π) p < q ∧ (swap a b * π)⁻¹ q < p} : Finset (Fin d)) =
      gen b * cardLeAdd (({q | π p < q ∧ π⁻¹ q < p} : Finset (Fin d)).map (swap a b).toEmbedding) := by
  obtain ⟨l₁, l₂, e, h₁, h₂⟩ := finRangeIdentity_4 hab
  have hlt := aLtB_20 hab
  have hpb : p = π⁻¹ b := by rw [← hp]; simp
  have hap : π⁻¹ a < p := hpb ▸ hπ
  rw [filterIdentity_42 e, filterIdentity_42 e]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, swapIff_2, Perm.mul_apply,
    swapIdentity_18, hp, swap_apply_left, swap_apply_right, lt_irrefl, false_and, ite_false,
    hlt.not_gt, ← hpb, hap, hlt, and_self, ite_true, one_mul]
  have e₁ : l₁.filter (fun x => decide (a < x ∧ π⁻¹ (swap a b x) < p)) = [] :=
    List.filter_eq_nil_iff.2 fun x hx h => ((h₁ x hx).not_gt (of_decide_eq_true h).1)
  have e₂ : l₁.filter (fun x => decide (b < swap a b x ∧ π⁻¹ (swap a b x) < p)) = [] :=
    List.filter_eq_nil_iff.2 fun x hx h => by
      rw [swap_apply_of_ne_of_ne (h₁ x hx).ne ((h₁ x hx).trans hlt).ne] at h
      exact ((h₁ x hx).trans hlt).not_gt (of_decide_eq_true h).1
  have e₃ : l₂.filter (fun x => decide (a < x ∧ π⁻¹ (swap a b x) < p)) =
      l₂.filter (fun x => decide (b < swap a b x ∧ π⁻¹ (swap a b x) < p)) :=
    List.filter_congr fun y hy => by
      rw [swap_apply_of_ne_of_ne (hlt.trans (h₂ y hy)).ne' (h₂ y hy).ne']
      simp [h₂ y hy, hlt.trans (h₂ y hy)]
  rw [e₁, e₂, e₃, oneIdentity_66, one_mul, one_mul]

private lemma swapInProof_4 {a b : Fin d} (hab : (b : ℕ) = a + 1) {φ : MulAut (DualNumberInProof d)}
    (hφ : EquivSwapCondition a b φ) {π : Perm (Fin d)} {ψ : MulAut (DualNumberInProof d)} (hπ : π⁻¹ a < π⁻¹ b)
    (hψ : RedAlgebraMapMapAlgebraMapOnFunData π ψ) : RedAlgebraMapMapAlgebraMapOnFunData (swap a b * π) (φ * ψ) := by
  intro p
  have hS : b ∈ ({q | π p < q ∧ π⁻¹ q < p} : Finset (Fin d)) →
      a ∈ ({q | π p < q ∧ π⁻¹ q < p} : Finset (Fin d)) := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rintro ⟨h₁, h₂⟩
    have h₃ := hπ.trans h₂
    have hpa : π p ≠ a := fun h => by
      rw [← h] at h₃; simp at h₃
    refine ⟨?_, h₃⟩
    have := Fin.val_ne_of_ne hpa
    rw [Fin.lt_def] at h₁ ⊢
    omega
  rw [MulAut.mul_apply, hψ p, map_mul, map_mul, map_inv, swapIdentity_21 hab hφ _ hS]
  by_cases hp : π p = b
  · rw [swapEqGen hab hπ hp, Perm.mul_apply, hp, swap_apply_right, hφ.2.2.1, mul_inv_rev,
      genIdentity_10]
    simp only [mul_assoc]
  · rw [swapIdentity_17 hab hπ hp, Perm.mul_apply]
    by_cases ha : π p = a
    · rw [ha, swap_apply_left, hφ.2.1]
    · rw [swap_apply_of_ne_of_ne ha hp, hφ.2.2.2 _ ha hp]

theorem swapIdentitySwap : SwapToEmbeddingCondition := fun _ _ _ =>
  ⟨existsDualNumberGen, fun _ hφ => ⟨swapIdentity_21 hφ.1 hφ, fun _ _ hπ hψ => swapInProof_4 hφ.1 hφ hπ hψ⟩⟩

end Arithmetic.MilnorWood.Order
