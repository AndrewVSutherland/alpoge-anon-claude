import P.EffectiveFaltingsCosets.GroupSchemeLogForms.SubgroupOfCondition2
import P.EffectiveFaltingsCosets.GroupSchemeLogForms.MvPolynomialAevalIdentity

namespace AbelianSetting

namespace SpaceIsOpenCondition_5

open CategoryTheory AlgebraicGeometry MvPolynomial AbelianVariety

variable {K : Ground} {A : AbelianVariety K} {r : ℕ}

theorem rangeIffAeval_2 (c : A.Charts (r + 1)) (q : MvPolynomial (Fin (r + 1)) K) (m : ℕ) (hq : q.IsHomogeneous m) :
    ∃ Z : Set A.X.left, IsClosed Z ∧ ∀ P y, c.EtaleCoordinates_2 P y → (Set.range P.left ⊆ Z ↔ aeval y q = 0) := by
  classical
  let V : A.X.left.Opens := ⨆ j, A.X.left.basicOpen (c.polynomialMvPolynomial_11 j q)
  refine ⟨(V : Set A.X.left)ᶜ, V.isOpen.isClosed_compl, ?_⟩
  rintro P y ⟨j₀, h₀, minimalPeriodInProof, hy⟩
  obtain ⟨x₀⟩ : Nonempty (Spec (.of Algebraic)) := inferInstanceAs (Nonempty (PrimeSpectrum Algebraic))
  have hsub : Subsingleton (Spec (.of Algebraic)) := inferInstanceAs (Subsingleton (PrimeSpectrum Algebraic))
  have htop : ∀ W : A.X.left.Opens, ⊤ ≤ P.left ⁻¹ᵁ W ↔ P.left x₀ ∈ W := fun W =>
    ⟨fun H => H (Set.mem_univ x₀), fun H x _ => Subsingleton.elim x₀ x ▸ H⟩
  have hrange : Set.range P.left ⊆ (V : Set A.X.left)ᶜ ↔ P.left x₀ ∉ V :=
    ⟨fun H => H ⟨x₀, rfl⟩, fun H _ ⟨x, hx⟩ => hx ▸ Subsingleton.elim x₀ x ▸ H⟩
  have hvalImpl : ∀ j (h : ⊤ ≤ P.left ⁻¹ᵁ c.domain j),
      aeval y q = y j ^ m * value P.left _ (c.polynomialMvPolynomial_11 j q) := by
    intro j h
    have hyw : y = fun i => y j * value P.left _ (c.ratio j i) := funext fun i => by
      rw [hy i, hy j, c.ratio_mul Algebraic P.left j j₀ i h h₀, _root_.mul_assoc]
    rw [c.valueEqEval_3 P h]
    conv_lhs => rw [hyw]
    rw [aeval_def, GroundAbelianVarietyCondition_2.mvPolynomialIdentity_27 _ hq]
  rw [hrange]
  simp only [V, TopologicalSpace.Opens.mem_iSup, not_exists]
  constructor
  · intro H
    have hn := H j₀
    rw [← htop, basicOpenIffIsUnit h₀, isUnit_iff_ne_zero, not_not] at hn
    rw [hvalImpl j₀ h₀, hn, mul_zero]
  · intro H j hj
    have hdj : ⊤ ≤ P.left ⁻¹ᵁ c.domain j := (htop _).2 (A.X.left.basicOpen_le _ hj)
    have hu := (basicOpenIffIsUnit hdj _).1 ((htop _).2 hj)
    have hyjImpl : y j ≠ 0 := by
      rw [hy j]
      exact mul_ne_zero minimalPeriodInProof.ne_zero ((c.domainIffIsUnit h₀ j).1 hdj).ne_zero
    rw [hvalImpl j hdj] at H
    exact hu.ne_zero ((mul_eq_zero.1 H).resolve_left (pow_ne_zero _ hyjImpl))

end SpaceIsOpenCondition_5

end AbelianSetting
