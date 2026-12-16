import P.SiegelThetaBounds.ThetaMapImages.NatAbsDvdMemAlgebraicClosureIff

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace PureShimuraBounds.IdealMvPolynomialCondition_6
open MvPolynomial SiegelModularVarieties.IntegralClosureBounds.hMap_9 PureShimura.H PureShimura.H.MonicScaleRootsIffCoeffScaleRootsTheory
open SiegelOptimalBounds hiding matrixInProof_46
open SiegelModularVarieties.IntegralClosureBounds hiding PbImpl mvPolynomialInProof_87 mvPolynomialIdentity_57 mvPolynomialMemA
attribute [local irreducible] SiegelOptimalBounds.E
variable {κ L : Type} [Fintype κ] [Field L] [CharZero L] [IsAlgClosed L] {r m X Z N : ℕ} {T : Fin r → L} {ξ : Fin m → L}
  {ev : subringInProof_12 T →+* ℂ} {S : Fin m → ℂ}

theorem detLeCard {K L : Type} [Field K] [Field L] [Algebra K L] {E : IntermediateField K L} [FiniteDimensional K E]
    {a : L} (ha : a ∈ E) : (minpoly K a).natDegree ≤ Module.finrank K E := by
  have := minpoly.natDegree_le (A := K) (⟨a, ha⟩ : E)
  rwa [IntermediateField.minpoly_eq] at this
theorem addBound_122 (hX : SiegelOptimalBounds.ContainsSpecialLinearImpl X) : (X + 1) * X ≤ E 1 X := expIdentity_5 hX
theorem mulLeFinrank_2 (hT : IsTranscendenceBasis ℚ T) (i : Fin m) :
    asIdealEqP T (N * ξ i) ≤ Module.finrank (submoduleMatrix_5 T) (IntermediateField.adjoin (submoduleMatrix_5 T) (Set.range ξ)) := by
  have := hT.isAlgebraic_field
  have := finiteDimensionalIntermediateField_2 (K := submoduleMatrix_5 T) ξ
  have q := IntermediateField.subset_adjoin (submoduleMatrix_5 T) _ (Set.mem_range_self (f := ξ) i)
  generalize IntermediateField.adjoin (submoduleMatrix_5 T) (Set.range ξ) = F at *
  exact detLeCard (K := submoduleMatrix_5 T) (E := F) (F.mul_mem (F.natCast_mem N) q)
theorem subringInProof_399 (hX : SiegelOptimalBounds.ContainsSpecialLinearImpl X) (M : ModelInProof S X Z T ξ ev N) (i : Fin m) : subringInProof_5 T (N * ξ i) (E 1 X) :=
  subringInProof_5.mono (subringTotalDegree (T := T) (a := N * ξ i) (Y := X) M.basis (M.hs i) (le_trans (mulLeFinrank_2 M.basis i) M.rank)) (addBound_122 hX)
theorem matrixIdentity_948 (M : ModelInProof S X Z T ξ ev N) (e : κ ≃ Fin m) (i : Fin r) : ∃ f : MvPolynomial κ ℤ, hMap_9.matrixInProof_9 f X ∧ aeval (fun i => ξ (e i)) f = T i :=
  let ⟨f, a, b⟩ := M.poly i
  ⟨rename e.symm f, matrixRename _ a, by
    rw [aeval_rename, show (fun i => ξ (e i)) ∘ e.symm = ξ from _root_.funext fun i => congrArg ξ (e.apply_symm_apply i), b]⟩
theorem addBound_669 {k c R : ℕ} (l : c ≤ R) (h : X ≤ E ((k + 7 + c + 2) * c) R) : E 1 X ≤ E ((k + R + 9) * (R + 1)) R := by
  have := Nat.mul_le_mul (show k + 7 + c + 2 ≤ k + R + 9 by omega) l
  refine (stepIffWIdentityLe 1 h).trans ((addIdentity_3 _ _ _).trans_le (monotoneNatOfLeSuccXBoundLe ?_ _))
  rw [mul_add_one]; omega
theorem aEqZero_34 {k : ℕ} (hX : SiegelOptimalBounds.ContainsSpecialLinearImpl X) (M : ModelInProof S X (E (k + 7) X) T ξ ev N) {i : ℕ} (l : i ≤ k + 5) (a : L)
    (h : subringInProof_5 T a (E i (E 1 X))) : val ev a = 0 → a = 0 :=
  existsInjectiveTrdeg ((hX.E 1).E i) (indepInProof_23 M.indep (by rw [addIdentity_3, addIdentity_3]; exact monotoneNatOfLeSuccXBoundLe (by omega) _)) a h
theorem existsMatrixMembershipMvPolynomial {s : κ → ℂ} {ξ : κ → L} (hX : SiegelOptimalBounds.ContainsSpecialLinearImpl X) (hT : IsTranscendenceBasis ℚ T) (inlInr_2 : 0 < N) (submoduleMatrix : N ≤ X) (r1 : r ≤ X)
    (c : Fintype.card κ ≤ X) (int : ∀ i, subringInProof_5 T (N * ξ i) X) (mNePolynomial : ∀ i, ∃ f : MvPolynomial κ ℤ, hMap_9.matrixInProof_9 f X ∧ aeval ξ f = T i)
    (v : (fun i => val ev (ξ i)) = s) (g : ∀ a, subringInProof_5 T a Z → val ev a = 0 → a = 0)
    (g' : ∀ a, subringInProof_5 T a (E 1 (E 1 (E 1 (E 1 X)))) → val ev a = 0 → a = 0) : ∃ G pt, G.n = r ∧ FilterExpCondition_3 s G pt X Z := by
  obtain ⟨j, hj⟩ := matrixMembership_6 hT ev
  subst v
  have p1 : ∀ i, (N : L) * T i ∈ (mvPolynomialInProof_8 ξ).range := fun i => let ⟨f, _, b⟩ := mNePolynomial i; mul_mem (natCast_mem _ _) ⟨f, b⟩
  have p2 : ∀ i, subringInProof_5 ξ (T i) X := fun i => by
    obtain ⟨f, a, b⟩ := mNePolynomial i
    rw [← b]; exact adjoinIffIdeal hX a
  have rel : ∀ f : MvPolynomial κ ℤ, hMap_9.matrixInProof_9 f X → aeval (fun i => val ev (ξ i)) f = 0 → aeval ξ f = 0 := fun f =>
    centerInvariant hX (fun a h => g' a (((h.up 1).up 1).up 1)) c inlInr_2 submoduleMatrix int
  have alg : ∀ P : MvPolynomial κ ℂ, matrixInProof_9 X P → eval (fun i => val ev (ξ i)) P = 0 → eval (fun i => j (ξ i)) P = 0 := fun P =>
    algk hX c inlInr_2 submoduleMatrix int g' hj
  exact ⟨⟨r, L, j, T, ξ, N, hT, inlInr_2, fun i => (int i).inrFIff, p1⟩, ev, rfl, ⟨r1, submoduleMatrix⟩, int, p2, fun _ => rfl, g, rel, alg⟩

theorem completionIdentity : OrderIntermediateFieldCondition := by
  intro κ _ s k R hR c
  replace hR : SiegelOptimalBounds.ContainsSpecialLinearImpl R := hR
  obtain ⟨e⟩ : Nonempty (κ ≃ Fin (Fintype.card κ)) := ⟨Fintype.equivFin κ⟩
  obtain ⟨r, X, L, _, _, _, T, ξ, ev, N, zMod_10, hCompletionIdentityElim, IsAlgClosedIntegralCondition, M⟩ := subringLeModel _ (k + 7) (s ∘ e.symm) R hR
  have h₀ := hR.mono hCompletionIdentityElim
  have b : 2 ^ X ≤ E 1 X := integralBoundEqMin h₀ (Le.pow (j := 97) .ackBound (.subInProof_2 le_rfl))
  have l := hCompletionIdentityElim.trans (rBound 1 X)
  have SubPairwiseCondition : E 1 (E 1 (E 1 (E 1 (E 1 X)))) = E 4 (E 1 X) := by simp only [addIdentity_3]
  obtain ⟨G, pt, q, g⟩ := existsMatrixMembershipMvPolynomial (s := s) (ξ := fun i => ξ (e i)) (ev := ev) (h₀.E 1) M.basis M.pos (M.le.trans b) (zMod_10.trans (c.trans l))
    (c.trans l) (fun i => subringInProof_399 h₀ M (e i)) (fun i => (matrixIdentity_948 M e i).imp fun _ h => ⟨matrixInProof_46 h.1 (rBound 1 X), h.2⟩)
    (_root_.funext fun i => (M.optionEquivLeftEqAeval (e i)).trans (congrArg s (e.symm_apply_apply i))) (aEqZero_34 h₀ M (Nat.le_add_right k 5))
    fun a h => aEqZero_34 h₀ M (i := 4) (by omega) a (h.mono SubPairwiseCondition.le)
  exact ⟨G, pt, _, l, addBound_669 c IsAlgClosedIntegralCondition, q.le.trans (zMod_10.trans c), g⟩

end PureShimuraBounds.IdealMvPolynomialCondition_6
