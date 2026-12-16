import P.IntegralShimuraModels.AutomorphicGradedModel.FibCountable

set_option autoImplicit false
noncomputable section
namespace PureShimura.Top.LieFibTheory
open MvPolynomial Module Matrix PureShimura.L PureShimura.AdelicGaloisAction PureShimura.AdelicGaloisAction.CountGeneralPositionCondition
open SiegelModularVarieties (IdealIndRenameBindData)
open SiegelModularVarieties.F (AlgebraicNumbersImpl)

variable {D D' : Dt} {α : Matrix (Fin D'.n) (Fin D.n) ℚ} {z : MatrixMvPolynomialCondition D'.n ℝ}
theorem evalDistinctEqComapSubmodule (fib : IdealMvPolynomialCondition_3) (lieClosure : F.LieClosureCondition) (pd : divisorsImageImage) (lp : SubMembershipMemPtsCondition) (canonicalHeights_4 : TypCondition) (sp : MvPolynomialSubgroupCondition) (natDegreeEqQ : PtsFullCondition) (C : D.BaseBaseIsAlgebraicYData) (C' : D'.BaseBaseIsAlgebraicYData)
    (lie : ∀ x, α * ad D.L ℚ x = ad D'.L ℚ (α *ᵥ x) * α)
    (cenImpl : ad D'.L ℝ z * matrixInProof_4 α = 0 ∧ D'.aevalEqPolynomial (D'.subDep z) = ⊥) (mem : ∀ y ∈ D.X, matrixInProof_4 α *ᵥ y + z ∈ D'.X) :
    ∃ c : ℕ, ∀ y ∈ D.X, ∀ (k : dualNumber) η, FiniteDimensional ℚ k → 0 ≤ η → HsImpl k η (C.θ 3 y) → ∃ k' : dualNumber, k ≤ k' ∧
      FiniteDimensional ℚ k' ∧ finrank ℚ k' ≤ c * finrank ℚ k ∧ HsImpl k' (c * (η + 1)) (C'.θ 3 (matrixInProof_4 α *ᵥ y + z)) := by
  obtain ⟨E, e, valuationLtOne_3⟩ := pd D D'
  obtain ⟨U, -, -, hU⟩ := (sp D).1
  obtain ⟨G, grImpl⟩ := (canonicalHeights_4 D D' E e valuationLtOne_3).1 U α
  have hSubmoduleIff := ((canonicalHeights_4 D D' E e valuationLtOne_3).2.2 U α G grImpl).2.1
  obtain ⟨y₁, -, cm⟩ := closure_nonempty_iff.1 ⟨_, (lieClosure D).2.2 ⊤ D.y₀
    ⟨mem_connectedComponentIn D.mem, fun _ _ _ _ => trivial, yMemSubmodule⟩⟩
  obtain ⟨valuationBound_23, pderivGt⟩ := matrixSubalgebra lie cenImpl cm (mem _ cm.1) (hU _ cm.1).1
  obtain ⟨⟨⟨T, t1, t2⟩, -⟩, differentiableOnGtEval⟩ := natDegreeEqQ D D' E e valuationLtOne_3 C C' 3 U α G y₁ _ three_pos dvd_rfl pderivGt grImpl
  replace differentiableOnGtEval := differentiableOnGtEval cm valuationBound_23
  have f1 := detLogIff (z := z) e lp valuationLtOne_3 hSubmoduleIff y₁
  have f2 : ∀ y ∈ D.X, degreeOfEqMinpoly e y (matrixInProof_4 α *ᵥ y + z) ∈ fixedFieldMemIcc (E.subMembership 3) (E.submoduleSubmodule G (degreeOfEqMinpoly e y₁ (matrixInProof_4 α *ᵥ y₁ + z))) := fun y hy => by
    refine TorCondition.xInclusion _ _ ⟨(valuationLtOne_3.2.1 _ _).2 ⟨hy, mem y hy⟩, ?_⟩
    rw [submoduleLePow, hSubmoduleIff, add_sub_add_right_eq_sub, mulVec_sub]
    exact ⟨sub_mem (hU y hy).2.1 (hU _ cm.1).2.1, rfl⟩
  generalize fixedFieldMemIcc (E.subMembership 3) (E.submoduleSubmodule G (degreeOfEqMinpoly e y₁ (matrixInProof_4 α *ᵥ y₁ + z))) = W at t2 differentiableOnGtEval f1 f2
  replace t2 : ∀ τ, τ ∈ W ↔ τ ∈ E.X ∧ ∀ f ∈ T, f τ = 0 := fun τ => by rw [t2]; rfl
  obtain ⟨π, π', p1, p2, p3Impl⟩ : ∃ (π : MatrixMvPolynomialCondition E.n ℝ → MatrixMvPolynomialCondition D.n ℝ) (π' : MatrixMvPolynomialCondition E.n ℝ → MatrixMvPolynomialCondition D'.n ℝ), (∀ x x', π (degreeOfEqMinpoly e x x') = x ∧
      π' (degreeOfEqMinpoly e x x') = x') ∧ (∀ w, degreeOfEqMinpoly e (π w) (π' w) = w) ∧
        intermediateFieldIdentity e (C.θ 3) (C'.θ 3) = fun w => mvPolynomialPolynomial_3 (C.θ 3 (π w)) (C'.θ 3 (π' w)) :=
    ⟨fun w i => w (e (.inl i)), fun w i => w (e (.inr i)), fun x x' => ⟨inlIdentity_8 e x x', inrIdentity_3 e x x'⟩, inlEqW e, inlIdentity_62 e _ _⟩
  rw [p3Impl] at differentiableOnGtEval t1
  have hW : ∀ τ ∈ W, π τ ∈ D.X ∧ π' τ ∈ D'.X := fun τ h => (valuationLtOne_3.2.1 _ _).1 (by rw [p2]; exact ((t2 τ).1 h).1)
  obtain ⟨c, hc⟩ := sMemEval fib (C.base 3 three_pos dvd_rfl).1.model (C'.base 3 three_pos dvd_rfl).1.model hW differentiableOnGtEval fun x hx => by
    refine (f1 x).mono ?_
    rintro x' ⟨h1, h2⟩
    refine Set.mem_setOf.2 ((t2 (degreeOfEqMinpoly e x x')).2 ⟨(valuationLtOne_3.2.1 x x').2 ⟨hx, h1⟩, fun f hf => ?_⟩)
    have b := fun τ b => ((t2 τ).1 b).2 f hf
    obtain ⟨k, P, a, -, rfl⟩ := t1 hf
    simp only [p1]
    exact h2 k P a b
  refine ⟨c, fun y hy => ?_⟩
  simpa only [p1] using hc _ (f2 y hy)

open IntermediateField in
theorem kLeFinrank (fib : IdealMvPolynomialCondition_3) (lieClosure : F.LieClosureCondition) (pd : divisorsImageImage) (lp : SubMembershipMemPtsCondition) (canonicalHeights_4 : TypCondition) (sp : MvPolynomialSubgroupCondition) (natDegreeEqQ : PtsFullCondition) (C : D.BaseBaseIsAlgebraicYData) (C' : D'.BaseBaseIsAlgebraicYData)
    (lie : ∀ x, α * ad D.L ℚ x = ad D'.L ℚ (α *ᵥ x) * α)
    (cenImpl : ad D'.L ℝ z * matrixInProof_4 α = 0 ∧ D'.aevalEqPolynomial (D'.subDep z) = ⊥) (mem : ∀ y ∈ D.X, matrixInProof_4 α *ᵥ y + z ∈ D'.X) :
    ∃ c : ℕ, ∀ y k η, C.subalgebraInProof k y → C.DerivationMvPolynomialCondition k y η → ∃ k', k ≤ k' ∧ finrank ℚ k' ≤ c * finrank ℚ k ∧
      C'.subalgebraInProof k' (matrixInProof_4 α *ᵥ y + z) ∧ C'.DerivationMvPolynomialCondition k' (matrixInProof_4 α *ᵥ y + z) (c * (η + 1)) := by
  obtain ⟨c, hc⟩ := evalDistinctEqComapSubmodule fib lieClosure pd lp canonicalHeights_4 sp natDegreeEqQ C C' lie cenImpl mem
  have hζ := (C'.base 3 three_pos dvd_rfl).2
  have := adjoin.finiteDimensional hζ.isIntegral
  refine ⟨c * finrank ℚ ℚ⟮C'.ζ 3⟯, fun y k η ⟨hy, fkImpl, _, _⟩ ⟨h0, s, s0, hs⟩ => ?_⟩
  have h1 := add_nonneg h0 zero_le_one
  obtain ⟨k', b1Impl, b2Impl, b3Impl, s', s1, b4Impl⟩ := hc y hy (ℚ⟮C'.ζ 3⟯ ⊔ k) η inferInstance h0 ⟨s, s0, fun i => ⟨le_sup_right (b := k) (hs i).1, (hs i).2⟩⟩
  have l : c ≤ c * finrank ℚ ℚ⟮C'.ζ 3⟯ := Nat.le_mul_of_pos_right c finrank_pos
  refine ⟨k', le_sup_right.trans b1Impl, b3Impl.trans ((Nat.mul_le_mul_left c (finrank_sup_le _ _)).trans_eq (mul_assoc _ _ _).symm),
    ⟨mem y hy, b2Impl, b1Impl (le_sup_left (b := k) (mem_adjoin_simple_self _ _)), fun i j => ?_⟩,
      mul_nonneg (Nat.cast_nonneg _) h1, s', s1, fun i => ⟨(b4Impl i).1, (b4Impl i).2.1, fun σ => ((b4Impl i).2.2 σ).trans
        (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (Nat.cast_le.2 l) h1))⟩⟩
  rw [← mul_div_mul_left _ _ s1]
  exact div_mem (b4Impl i).1 (b4Impl j).1

theorem ringHomEqSupport (fib : IdealMvPolynomialCondition_3) (lieClosure : F.LieClosureCondition) (pd : divisorsImageImage) (lp : SubMembershipMemPtsCondition) (canonicalHeights_4 : TypCondition) (sp : MvPolynomialSubgroupCondition) (natDegreeEqQ : PtsFullCondition) : SubalgebraFinrankCondition :=
  fun _ _ C C' _ _ h => kLeFinrank fib lieClosure pd lp canonicalHeights_4 sp natDegreeEqQ C C' h.lie h.cenImpl h.mem

end PureShimura.Top.LieFibTheory
