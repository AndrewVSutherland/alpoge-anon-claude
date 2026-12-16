import P.PureShimuraVarieties.ProjectiveEmbeddings.StatementEqProofType
import P.PureShimuraVarieties.ProjectiveEmbeddings.AMemAlgebraicClosure

set_option autoImplicit false
noncomputable section
namespace PureShimura.ProjectiveEmbedding.CommuteDiagonalDiagonalMapTheory
open Set SiegelModularVarieties.F SubdomainZilberPink.DiffContDiffOnDifferentiableOnData SiegelModularVarieties.AlgebraicIndependentEquivCardinalTheory
open MvPolynomial (C eval isHomogeneous_X isHomogeneous_C_mul_X)

variable {A κ B : Type} {Y V : Set A} {θ : A → κ → ℂ} {c δ w : ℕ}
theorem mvPolynomialLeFinrank (h : FormsNcardCondition θ c V) (f : A → B) (k : ∀ p ∈ V, ∀ q ∈ V, SiegelModularVarieties.IdealIndRenameBindData (θ p) (θ q) → f p = f q) : (f '' V).encard ≤ c := by
  obtain ⟨s, l, b⟩ := exists_subset_bijOn V f
  rw [← b.image_eq, b.injOn.encard_image]
  by_contra n
  obtain ⟨t, u, e⟩ := exists_subset_encard_eq (Order.add_one_le_of_lt (not_le.1 n))
  lift t to Finset A using finite_of_encard_eq_coe (k := c + 1) e
  have := h t (u.trans l) fun p a q d r => b.injOn (u a) (u d) (k p (l (u a)) q (l (u d)) r)
  rw [encard_coe_eq_coe_finsetCard] at e
  norm_cast at e; omega
theorem ringHomBound (ne : ∀ x ∈ Y, θ x ≠ 0) (h : CutOutInWeightImpl Y θ δ V) (c₀ : κ) (j : Fin w → κ) (t : Fin w → ℂ) :
    CutOutInWeightImpl Y θ (δ + 1) {x ∈ V | ∀ i, θ x (j i) = t i * θ x c₀} := by
  obtain ⟨T, h, rfl⟩ := h
  refine ⟨{Q | ∃ o, (∃ P ∈ T, Q = P * .X o) ∨ ∃ i, Q = .X o ^ δ * (.X (j i) - C (t i) * .X c₀)}, ?_, Subset.antisymm ?_ fun x ⟨m, u⟩ => ?_⟩
  · rintro _ ⟨o, ⟨P, m, rfl⟩ | ⟨i, rfl⟩⟩
    exacts [(h P m).mul (isHomogeneous_X ℂ o), (MvPolynomial.isHomogeneous_X_pow o δ).mul ((isHomogeneous_X ℂ _).sub (isHomogeneous_C_mul_X _ _))]
  · rintro x ⟨⟨m, u⟩, v⟩
    refine ⟨m, ?_⟩
    rintro _ ⟨o, ⟨P, m, rfl⟩ | ⟨i, rfl⟩⟩
    exacts [by simp [u P m], by simp [v i]]
  obtain ⟨o, (z : θ x o ≠ 0)⟩ := Function.ne_iff.1 (ne x m)
  exact ⟨⟨m, fun P k => by simpa [z] using u _ ⟨o, .inl ⟨P, k, rfl⟩⟩⟩, fun i => by simpa [z, sub_eq_zero] using u _ ⟨o, .inr ⟨i, rfl⟩⟩⟩

theorem isHomogeneousEqEval_3 : SubmoduleMatrixSubgroupCondition_3 := fun aut mulIdentityAddIdentity n1 kroneckerMapEqTrace k3 p2 p3Impl mulVecAddMulVecSmul A κ _ X θ 𝒯 subMembershipSubalgebra sp EncArrTopEncData ζ M S h δ => by
  classical
  obtain ⟨c, h⟩ := h (δ + 1)
  refine ⟨Fintype.card (Σ w : Fin (SiegelModularVarieties.F.dim X (isHomogeneousIdentity θ) X + 1), κ × (Fin w → κ)) * c, fun V v => ?_⟩
  obtain ⟨-, -, -, finsuppAntidiagIffDegree, N⟩ := n1 A X (isHomogeneousIdentity θ) (kroneckerMapEqTrace A κ X θ 𝒯 M).1
  have comapIffValuation : SiegelModularVarieties.F.ClosedImpl X (isHomogeneousIdentity θ) V := let ⟨T, a, e⟩ := v; ⟨(fun P x => eval (θ x) P) '' T, by
    rintro _ ⟨P, m, rfl⟩; exact ⟨δ, P, a P m, fun _ => trivial, rfl⟩, by simp only [e, forall_mem_image]⟩
  obtain ⟨s, T, hT, e⟩ := ((k3 A κ X θ).1 V comapIffValuation).1
  obtain ⟨K, toSubringInProof, isNonarchimedeanFactorial, hToSubringFlipCondition, flipCondition⟩ : ∃ K : Subfield ℂ, Countable K ∧ IsAlgClosed K ∧ ζ ∈ K ∧ Subfield.closure (s : Set ℂ) ≤ K := by
    have := countableSubfield (insert ζ s)
    have l : ∀ x ∈ insert ζ s, x ∈ (algebraicClosure (Subfield.closure ((insert ζ s : Finset ℂ) : Set ℂ)) ℂ).toSubfield := fun x u =>
      mem_algebraicClosure_iff.2 (isAlgebraic_algebraMap (⟨x, Subfield.subset_closure u⟩ : Subfield.closure _))
    exact ⟨_, countableAlgebraicClosure _, isAlgClosedAlgebraicClosure _, l ζ (Finset.mem_insert_self _ _),
      Subfield.closure_le.2 fun x u => l x (Finset.mem_insert_of_mem u)⟩
  replace hT : T ⊆ mvPolynomialIsHomogeneous_3 θ K := fun f u => let ⟨k, P, a, b, d⟩ := hT u; ⟨k, P, a, fun m => flipCondition (b m), d⟩
  obtain ⟨-, a3, b3Impl⟩ := p3Impl A κ X θ 𝒯 subMembershipSubalgebra sp EncArrTopEncData ζ M S
  have b2Impl := (p2 A κ X θ 𝒯 M).2 (S.sub X S.top).2 K isNonarchimedeanFactorial
  have matrixIdentity_5 : ∀ p ∈ X, p ∈ SiegelModularVarieties.F.detLog X θ K p := fun p u => ⟨u, fun _ _ h => h⟩
  choose t ht using (aut K toSubringInProof).2
  refine logLeFinrank (S := fun i => SiegelModularVarieties.F.detLog X θ K '' {p ∈ {x ∈ V | ∀ l, θ x (i.2.2 l) = t i.1 l * θ x i.2.1} |
    ¬ SiegelModularVarieties.F.ClosedConditionDimCondition X θ sp {x ∈ V | ∀ l, θ x (i.2.2 l) = t i.1 l * θ x i.2.1} p}) (fun i => mvPolynomialLeFinrank (h _ (ringHomBound M.ne v _ _ _)) _ fun p a q b r =>
      (((b3Impl (.refl ℂ) rfl).2 p q ⟨wSubsetX comapIffValuation a.1.1, wSubsetX comapIffValuation b.1.1, r⟩).2 K fun _ _ => rfl).1.symm) fun W w => ?_
  obtain ⟨p, m, l⟩ := (p2 A κ X θ 𝒯 M).1 W K w.1 (countable_coe_iff.1 toSubringInProof)
  have pxImpl := wSubsetX w.1.1 m
  have lw : SiegelModularVarieties.F.detLog X θ K p = W := by_contra fun n => by
    have lt : W ⊂ SiegelModularVarieties.F.detLog X θ K p := lt_of_le_of_ne l (Ne.symm n)
    have h1 := w.2.2 _ (b2Impl p pxImpl).1 lt fun x u => e.superset ⟨u.1, fun f k => u.2 f (hT k) ((e.subset (w.2.1 m)).2 f k)⟩
    have h4 := (N W w.1).2 _ (b2Impl p pxImpl).1 lt
    rw [(a3 K isNonarchimedeanFactorial p pxImpl).2 W m l, (a3 K isNonarchimedeanFactorial p pxImpl).2 _ (matrixIdentity_5 p pxImpl) subset_rfl] at h1
    omega
  obtain ⟨c₀, (c0 : θ p c₀ ≠ 0)⟩ := Function.ne_iff.1 (M.ne p pxImpl)
  obtain ⟨j, hj⟩ := (((b2Impl p pxImpl).2 c₀ c0).2 (SiegelModularVarieties.F.dim X (isHomogeneousIdentity θ) W)).1 (by rw [lw])
  obtain ⟨σ, hKEquiv, hToSubring⟩ := (mulIdentityAddIdentity K toSubringInProof).1 _ _ _ hj (ht _)
  obtain ⟨q, cjImpl, -⟩ := S.overSpec σ (hKEquiv ζ hToSubringFlipCondition) p pxImpl
  obtain ⟨a, a0, pr⟩ := cjImpl.2.2
  have hθ : ∀ c, θ q c = a * σ (θ p c) := fun c => by simpa using congrFun pr c
  have c1 : θ q c₀ ≠ 0 := by rw [hθ]; exact mul_ne_zero a0 ((map_ne_zero σ).2 c0)
  have tiImpl : ∀ i, SiegelModularVarieties.F.totalDegreeEqAeval θ c₀ q (j i) = t _ i := fun i => Eq.trans (by
    simp only [Function.comp, SiegelModularVarieties.F.totalDegreeEqAeval, hθ, map_div₀]; exact mul_div_mul_left _ _ a0) (hToSubring i)
  obtain rfl : SiegelModularVarieties.F.detLog X θ K q = W := (((b3Impl σ (hKEquiv ζ hToSubringFlipCondition)).2 p q cjImpl).2 K hKEquiv).1.trans lw
  have matrixCons := mulVecAddMulVecSmul A κ X θ 𝒯 subMembershipSubalgebra sp EncArrTopEncData ζ M S K toSubringInProof isNonarchimedeanFactorial V ⟨T, hT, e⟩ q cjImpl.2.1 w c₀ j c1 ((funext tiImpl : SiegelModularVarieties.F.totalDegreeEqAeval θ c₀ q ∘ j = _) ▸ ht _)
  simp only [tiImpl] at matrixCons
  exact ⟨⟨⟨_, Nat.lt_succ_of_le (finsuppAntidiagIffDegree _ X (wSubsetX w.1.1))⟩, c₀, j⟩, q, ⟨⟨w.2.1 (matrixIdentity_5 q cjImpl.2.1), fun i =>
    tiImpl i ▸ (div_mul_cancel₀ _ c1).symm⟩, matrixCons⟩, rfl⟩

end PureShimura.ProjectiveEmbedding.CommuteDiagonalDiagonalMapTheory
