import P.MilnorWoodMethod.BoundedCocycles.BirationalData

namespace Arithmetic.MilnorWood.Order

open Equiv

variable {d : ℕ}

private lemma toMonoidHomPresentedGroupEq {π : Perm (Fin d)} {φ φ' : MulAut (DualNumberInProof d)} (h : RedAlgebraMapMapAlgebraMapOnFunData π φ) (h' : RedAlgebraMapMapAlgebraMapOnFunData π φ') :
    φ = φ' := by
  have : φ.toMonoidHom = φ'.toMonoidHom := PresentedGroup.ext fun i => (h i).trans (h' i).symm
  exact MulEquiv.ext fun g => DFunLike.congr_fun this g

private lemma permInProof_4 : RedAlgebraMapMapAlgebraMapOnFunData (1 : Perm (Fin d)) 1 := by
  intro p
  have : (Finset.univ.filter fun q => (1 : Perm (Fin d)) p < q ∧ (1 : Perm (Fin d))⁻¹ q < p) = ∅ :=
    Finset.filter_eq_empty_iff.2 fun q _ h => lt_asymm h.1 (by simpa using h.2)
  rw [this]
  simp [cardLeAdd, matrixNeNatAbs]

private lemma xLtY_2 {a b x y : Fin d} (hab : (b : ℕ) = a + 1) (h : swap a b x < swap a b y)
    (hNeInProof : ¬(x = b ∧ y = a)) : x < y := by
  rw [swap_apply_def, swap_apply_def] at h
  split_ifs at h <;> simp only [Fin.lt_def, Fin.ext_iff] at * <;> omega

theorem permMulAut_2 : ArithmeticOrderCondition_10 := by
  intro hTopInProof_2 hIndepIdentity_14 overIndep_2 d
  have hex : ∀ π : Perm (Fin d), ∃ φ : MulAut (DualNumberInProof d), RedAlgebraMapMapAlgebraMapOnFunData π φ ∧ (∀ g, epsilonInProof (φ g) = epsilonInProof g) ∧
      ∀ P : Finset (Fin d), (∀ p ∈ P, ∀ q ∉ P, q < p → π q < π p) →
        φ (cardLeAdd P) = cardLeAdd (P.map π.toEmbedding) := by
    refine overIndep_2 d _ ⟨1, permInProof_4, fun g => rfl, fun P _ => ?_⟩ ?_
    · have hP : P.map (1 : Perm (Fin d)).toEmbedding = P := by
        ext x
        simp only [Finset.mem_map_equiv]
        exact Iff.rfl
      rw [hP]
      rfl
    · rintro π a b hab hlt ⟨ψ, hψ, hTendstoIdentity_4, hConstantCoeffEqRescale⟩
      obtain ⟨φ, hφ⟩ := (hTopInProof_2 d a b).1 hab
      refine ⟨φ * ψ, ((hTopInProof_2 d a b).2 φ hφ).2 π ψ hlt hψ, fun g => ?_, fun P hP => ?_⟩
      · rw [MulAut.mul_apply, hIndepIdentity_14 d a b φ hφ, hTendstoIdentity_4]
      · have hValuationEqBy_13 : ∀ p ∈ P, ∀ q ∉ P, q < p → π q < π p := fun p hp q hq hqp => by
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
        rw [MulAut.mul_apply, hConstantCoeffEqRescale P hValuationEqBy_13, ((hTopInProof_2 d a b).2 φ hφ).1 _ hba, Finset.map_map]
        rfl
  choose lift hlift hLinearIndependentEqBy_2 liftHlift_3 using hex
  refine ⟨lift, ?_, hLinearIndependentEqBy_2, liftHlift_3⟩
  have key : ∀ π' : Perm (Fin d), ∀ π, ArithmeticOrderCondition π π' → ∀ ψ, RedAlgebraMapMapAlgebraMapOnFunData π ψ → RedAlgebraMapMapAlgebraMapOnFunData (π' * π) (lift π' * ψ) := by
    refine overIndep_2 d (fun π' => ∀ π, ArithmeticOrderCondition π π' → ∀ ψ, RedAlgebraMapMapAlgebraMapOnFunData π ψ → RedAlgebraMapMapAlgebraMapOnFunData (π' * π) (lift π' * ψ)) ?_ ?_
    · intro π _ ψ hψ
      rw [toMonoidHomPresentedGroupEq (hlift 1) permInProof_4]
      simpa using hψ
    · rintro π' a b hab hlt IH π haddImpl ψ hψ
      obtain ⟨φ, hφ⟩ := (hTopInProof_2 d a b).1 hab
      have h1 : lift (swap a b * π') = φ * lift π' :=
        toMonoidHomPresentedGroupEq (hlift _) (((hTopInProof_2 d a b).2 φ hφ).2 π' _ hlt (hlift π'))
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
      exact ((hTopInProof_2 d a b).2 φ hφ).2 _ _ hlt' (IH π hIntegralAddIdentity ψ hψ)
  intro π π' h
  exact toMonoidHomPresentedGroupEq (hlift _) (key π' π h (lift π) (hlift π))

end Arithmetic.MilnorWood.Order
