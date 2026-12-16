module

public import P.EffectiveHeightBounds.EffectiveElimination.Equations

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

open MvPolynomial

namespace MvPolynomialOthersDegreeOfListData

variable {n : ℕ} (s : MvPolynomialOthersDegreeOfListData n)

private theorem lamEqP (lam : Fin n → ℤ) (f : MvPolynomial (Fin n) ℤ) :
    mvPolynomialInProof_262 lam (rename Fin.castSucc f) = f := by
  unfold mvPolynomialInProof_262
  rw [aeval_rename]
  have : (Fin.lastCases (∑ l, C (lam l) * X l) X ∘ Fin.castSucc :
      Fin n → MvPolynomial (Fin n) ℤ) = X := by
    funext x
    simp
  rw [this, aeval_X_left_apply]

private theorem lastIdentity_5 (leadingVars : ∀ v ∈ s.leading.vars, s.LastOthersCondition v)
    (remainderVars : ∀ v ∈ s.remainder.vars, s.OthersCastSuccCondition v) :
    ∀ v ∈ s.mvPolynomialInProof_165.vars, s.OthersCastSuccCondition v := by
  classical
  intro v hvImpl
  have hv' := vars_add_subset _ _ hvImpl
  rcases Finset.mem_union.mp hv' with h1 | h1
  · rcases Finset.mem_union.mp (vars_mul _ _ h1) with h2 | h2
    · exact (leadingVars v h2).2
    · have h3 := vars_pow _ _ h2
      rw [vars_X] at h3
      rw [Finset.mem_singleton.mp h3]
      intro x _ hx
      exact (Fin.castSucc_lt_last x).ne' hx
  · exact remainderVars v h1

end MvPolynomialOthersDegreeOfListData

theorem mvPolynomialRename_11 : OfListCondition_5 := by
  classical
  intro hgateInProof hdInProof n P s hs f hf
  obtain ⟨⟨-, leadingVars, remainderVars, hLeading_3, hLeading_2, hLeading, -, -⟩, hG, hO, -, -, -, hminImpl⟩ := hs
  set f' : MvPolynomial (Fin (n + 1)) ℤ := rename Fin.castSucc f with hf'
  set J : Ideal (MvPolynomial (Fin (n + 1)) ℤ) := P.comap (mvPolynomialInProof_262 s.mvPolynomialInProof_60)
  have hspanImpl : Ideal.span s.equations ≤ J := by
    rw [Ideal.span_le]
    intro e he
    rcases he with rfl | ⟨x, hx, rfl⟩
    · exact hG
    · exact hO x hx
  have loopInProof : f' ∈ J := by
    change mvPolynomialInProof_262 s.mvPolynomialInProof_60 f' ∈ P
    rw [hf', MvPolynomialOthersDegreeOfListData.lamEqP]
    exact hf
  let X' : Finset (Fin (n + 1)) := s.others.map Fin.castSuccEmb
  let h : Fin (n + 1) → MvPolynomial (Fin (n + 1)) ℤ := Fin.lastCases 0 s.aevalDistinct_3
  have hX' : ∀ v, v ∈ X' ↔ ∃ x ∈ s.others, v = x.castSucc := by
    intro v
    simp only [X', Finset.mem_map, Fin.castSuccEmb_apply]
    exact ⟨fun ⟨x, hx, e⟩ => ⟨x, hx, e.symm⟩, fun ⟨x, hx, e⟩ => ⟨x, hx, e.symm⟩⟩
  have hδ : ∀ v ∈ s.denominator.vars, v ∉ X' := by
    intro v hvImpl hvX
    obtain ⟨x, hx, rfl⟩ := (hX' v).mp hvX
    exact (hLeading_2 _ hvImpl).2 x hx rfl
  have hh : ∀ x ∈ X', ∀ v ∈ (h x).vars, v ∉ X' := by
    intro x hx v hvImpl hvX
    obtain ⟨x₀, hx₀, rfl⟩ := (hX' x).mp hx
    obtain ⟨y, hy, rfl⟩ := (hX' v).mp hvX
    simp only [h, Fin.lastCases_castSucc] at hvImpl
    exact hLeading x₀ hx₀ _ hvImpl y hy rfl
  set t : ℕ := s.denominator.totalDegree + ∑ x ∈ X', (h x).totalDegree
  obtain ⟨q₁, e, hDenominator_3, -, -, hq₁⟩ := hgateInProof (Fin (n + 1)) ℤ X' s.denominator h t hδ hh
    (Nat.le_add_right _ _)
    (fun x hx => le_add_left (Finset.single_le_sum (f := fun x => (h x).totalDegree)
      (fun _ _ => Nat.zero_le _) hx)) f'
  have hsum : ∑ x ∈ X', e x * (s.denominator * X x - h x) ∈ Ideal.span s.equations := by
    refine Ideal.sum_mem _ fun x hx => Ideal.mul_mem_left _ _ ?_
    obtain ⟨x₀, hx₀, rfl⟩ := (hX' x).mp hx
    apply Ideal.subset_span
    have : s.denominator * X x₀.castSucc - h x₀.castSucc = s.mvPolynomialInProof_270 x₀ := by
      simp [h, MvPolynomialOthersDegreeOfListData.mvPolynomialInProof_270]
    rw [this]
    exact Set.mem_insert_of_mem _ (Set.mem_image_of_mem _ hx₀)
  set u : ℕ := s.leading.totalDegree + s.mvPolynomialInProof_165.totalDegree
  obtain ⟨Q, r, hdivImpl, hLastLeading, -, -, -, hRMembership_2⟩ := hdInProof (Fin (n + 1)) ℤ (Fin.last n) s.leading
    s.remainder s.degree u hLeading_3 (fun v hvImpl => (leadingVars v hvImpl).1) (Nat.le_add_right _ _)
    (Nat.le_add_left _ _) q₁
  have hGdef : s.leading * X (Fin.last n) ^ s.degree + s.remainder = s.mvPolynomialInProof_165 := rfl
  rw [hGdef] at hdivImpl hRMembership_2
  have hMvPolynomialIdentity_27 : s.mvPolynomialInProof_165 ∈ Ideal.span s.equations :=
    Ideal.subset_span (Set.mem_insert _ _)
  have hByIdentity_671 : q₁ ∈ J := by
    have : q₁ = s.denominator ^ f'.totalDegree * f' -
        ∑ x ∈ X', e x * (s.denominator * X x - h x) := by
      rw [← hq₁]; ring
    rw [this]
    exact J.sub_mem (J.mul_mem_left _ loopInProof) (hspanImpl hsum)
  have hRLeJ_2 : r ∈ J := by
    have : r = s.leading ^ (q₁.totalDegree + 1) * q₁ - Q * s.mvPolynomialInProof_165 := by
      rw [hdivImpl]; ring
    rw [this]
    exact J.sub_mem (J.mul_mem_left _ hByIdentity_671) (J.mul_mem_left _ (hspanImpl hMvPolynomialIdentity_27))
  have hr0 : r = 0 := by
    refine hminImpl r ?_ hLastLeading hRLeJ_2
    intro v hvImpl
    rcases hRMembership_2 v hvImpl with h1 | h1
    · intro x hx hvx
      exact hDenominator_3 v h1 ((hX' v).mpr ⟨x, hx, hvx⟩)
    · exact s.lastIdentity_5 leadingVars remainderVars v h1
  rw [hr0, add_zero] at hdivImpl
  set k₁ : ℕ := q₁.totalDegree + 1
  set m : ℕ := f'.totalDegree
  have hmainImpl : s.leading ^ k₁ * s.denominator ^ m * f' ∈ Ideal.span s.equations := by
    have : s.leading ^ k₁ * s.denominator ^ m * f' = Q * s.mvPolynomialInProof_165 +
        s.leading ^ k₁ * ∑ x ∈ X', e x * (s.denominator * X x - h x) := by
      rw [← hdivImpl, ← hq₁]; ring
    rw [this]
    exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ hMvPolynomialIdentity_27) (Ideal.mul_mem_left _ _ hsum)
  refine ⟨k₁ + m, ?_⟩
  have : (s.leading * s.denominator) ^ (k₁ + m) * f' =
      s.leading ^ m * s.denominator ^ k₁ * (s.leading ^ k₁ * s.denominator ^ m * f') := by
    ring
  rw [this]
  exact Ideal.mul_mem_left _ _ hmainImpl

end Arithmetic.AbelianHeights
