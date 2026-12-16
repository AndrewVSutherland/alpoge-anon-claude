import P.ArithmeticHyperbolicity.LogGeneralType.ArithmeticHyperbolicCondition

open MvPolynomial Arithmetic.V.SchemeSetting

namespace Arithmetic.Hyperbolic

def CharZeroIntermediateFieldCondition_56 : Prop := ∀ (F : Type) [Field F] [CharZero F] (X : ProjVariety F), (⊤ : IntermediateField ℚ F).FG →
  {x : Projectivization F (Fin (X.M + 1) → F) | X.IsPointInProof x.rep ∧ ¬ ∃ (I : Ideal (MvPolynomial (Fin (X.M + 1)) F))
    (_ : I.IsPrime) (hI : ∀ p ∈ I, ∀ d, homogeneousComponent d p ∈ I) (hr : ∃ b, MvPolynomial.X b ∉ I) (n : ℕ),
      X.ideal ≤ I ∧ (∀ p ∈ I, aeval x.rep p = 0) ∧ 0 < n ∧ HasTrdeg F (ProjVariety.mk X.M I hI hr).functionFieldInProof n ∧
        BombieriLang.IndependentRatiosValuationSubring_2 F (ProjVariety.mk X.M I hI hr).functionFieldInProof}.Finite

theorem componentMvPolynomial (dense : BombieriLang.CharZeroFiniteDimensionalCondition_9) (component : ProjectivizationInfiniteCondition) : CharZeroIntermediateFieldCondition_56 := by
  intro F _ _ X hF
  by_contra hinf
  obtain ⟨V, hM, n, Q, hn, htrImpl, hQ, hg⟩ := component F X.M _ hinf
  obtain ⟨M, I, hI, hr⟩ := V
  obtain rfl : M = X.M := hM
  have hiff : ∀ (g : MvPolynomial (Fin (X.M + 1)) F) (e : ℕ), g.IsHomogeneous e →
      ((∀ x ∈ Q, aeval x.rep g = 0) ↔ g ∈ I) := by
    intro g e he
    simpa using (hg g e he).1
  have hptImpl : ∀ x ∈ Q, ∀ p ∈ I, aeval x.rep p = 0 := by
    intro x hx p hp
    rw [← sum_homogeneousComponent p, map_sum]
    exact Finset.sum_eq_zero fun d _ =>
      (hiff _ d (homogeneousComponent_isHomogeneous d p)).2 (hI p hp d) x hx
  have hle : X.ideal ≤ I := by
    intro p hp
    rw [← sum_homogeneousComponent p]
    exact Ideal.sum_mem _ fun d _ => (hiff _ d (homogeneousComponent_isHomogeneous d p)).1
      fun x hx => (hQ hx).1.2 _ (X.homogeneous p hp d)
  obtain ⟨x, hx⟩ := (hg 0 0 (isHomogeneous_zero _ _ _)).2.2.nonempty
  refine (hQ hx).2 ⟨I, inferInstance, hI, hr, n, hle, hptImpl x hx, hn, htrImpl, dense F _ F hF ?_⟩
  rintro ⟨G, e, he, hG, hz⟩
  exact hG ((hiff G e he).1 fun y hy => hz y.rep ⟨y.rep_nonzero, hptImpl y hy⟩)

end Arithmetic.Hyperbolic
