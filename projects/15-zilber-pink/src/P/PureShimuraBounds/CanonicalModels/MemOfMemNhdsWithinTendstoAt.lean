import P.PureShimuraBounds.CanonicalModels.MulLinearMapOfReal
import P.PureShimuraBounds.CanonicalModels.MonotoneIterateOfIdLeVal
import P.PureShimuraBounds.PolydiscPointCounting.AckAckThree
import P.PureShimuraBounds.ZariskiClosureBounds.AffineHeight

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.CanonicalModels.LeOfAddLeLeftIffOfFalseTheory
open PureShimura Matrix Complex PureShimura.L PureShimura.InvariantKernel.A PureShimura.FixedLocusForms.MatrixPosDefCondition Function
open W (IsStarProjectionCondition PrimeMatrixCondition existsFderivContDiff aevalIff_2)
open InvariantKernel (isAlgebraicIff mvPowerSeries_2 MatrixZModCondition ModelClosedConditionCondition)
open AutomorphicForms (adjoinEqA BasisAevalIdentityCondition)
open AutomorphicForms.P (mvPolynomialEqSum arithmeticActionMembership)
open ValInvImpTheory (powIdentity_2 coeffEqSupport finrankEqSubmodule evalGtIdentity traceEqZero)
variable {F : ℕ → ℕ} {R B a k : ℕ} {D D' : Dt} {α : Matrix (Fin D'.n) (Fin D.n) ℚ} {y : MatrixMvPolynomialCondition D.n ℝ}

theorem factorialMemSubring {σ τ : Type} {α : Matrix σ τ ℚ} (h : subalgebraInProof_3 R α) (i j) : (R.factorial : ℚ) * α i j ∈ (⊥ : Subring ℚ) := by
  obtain ⟨k, e⟩ := Nat.dvd_factorial (α i j).den_pos
    ((K.ForAllDataInProof.denIsIntegral R (α i j) (K.OptMemAlgebraicClosureIffTheory.algebraMapIff_2 (Rat.castHom ℂ) (h i j))).2.2.2.2.2.2 _ rfl).1
  exact Subring.mem_bot.2 ⟨k * (α i j).num, by rw [e, Int.cast_mul, ← Rat.den_mul_eq_num]; push_cast; ring⟩
theorem sumLeCard_6 {K ι : Type} [Field K] [Fintype ι] {f : ι → K} (b : ContainsSpecialLinearImpl R) (c : Fintype.card ι ≤ R) (h : ∀ i, IsAlgebraicSubringCondition R (f i)) :
    IsAlgebraicSubringCondition (A 1 R) (∑ i, f i) := impOfNatLe (AckLeAckLtAckRightTheory.sumMembership_3 c fun i _ => h i) (AckLeAckLtAckRightTheory.powBoundUnfold b)
theorem containsSpecialLinearSubalgebra {K ι : Type} [Field K] [Fintype ι] {f : ι → K} (b : ContainsSpecialLinearImpl R) (c : Fintype.card ι ≤ R) (h : ∀ i, IsAlgebraicSubringCondition R (f i)) :
    IsAlgebraicSubringCondition (A 1 R) (∏ i, f i) := impOfNatLe (AckLeAckLtAckRightTheory.prodIffFilter c fun i _ => h i) (AckLeAckLtAckRightTheory.powBoundUnfold b)
theorem mulIdentityCast (b : ContainsSpecialLinearImpl R) (n : D.n ≤ R) (h : subalgebraInProof_3 R α) (s : MvPolynomialMatrixCondition ℝ R y) : MvPolynomialMatrixCondition ℝ (A 2 R) (matrixInProof_4 α *ᵥ y) := fun j =>
  sumLeCard_6 (R := A 1 R) (ValInvImpTheory.factorialBound b) (powIdentity_2 ((Fintype.card_fin _).trans_le n)) fun i => impOfNatLe (AckLeAckLtAckRightTheory.subringCard_2
    (K.OptMemAlgebraicClosureIffTheory.algebraMapIff_2 (Rat.castHom ℝ) (h j.1 i)) (s (i, ())) (le_trans (by norm_num) b)) (AckLeAckLtAckRightTheory.powBoundUnfold b)
theorem toFSubmoduleCompletion (g : submoduleCompletion F) {j : ℕ} (h : a ≤ A j (F (F (F B)))) (l : j ≤ 9 := by omega) : a ≤ casesZero F B :=
  (h.trans (monotoneIterateOfIdLeLtAckRightLe_2 l _)).trans ((g.le _).trans (matrixEqTrace g (j := 4) (k := 99) (by omega) B))
theorem toF (g : submoduleCompletion F) {j : ℕ} (h : a ≤ A j B) (l : j ≤ 9 := by omega) : a ≤ F B := (h.trans (monotoneIterateOfIdLeLtAckRightLe_2 l _)).trans (g.le _)
theorem valueNeZero_274 (psImpl : AutomorphicForms.submoduleInProof_10) {κ : Type} [Fintype κ] {u : MatrixMvPolynomialCondition D.n ℝ → κ → ℂ} (h : TrdegOverCondition D k u) (hy : y ∈ D.X) : u y ≠ 0 := fun z => by
  obtain ⟨g, O, o, -, t⟩ := psImpl D 3 three_pos dvd_rfl y hy
  obtain ⟨E, e1, e2, -⟩ := t 1 (AutomorphicForms.P.subalgebraInProof_6 D).one_mem
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 (e1.and ((e2.tendsto_at (mem_of_mem_nhdsWithin hy o)).eventually_ne one_ne_zero))
  obtain ⟨p, q⟩ := hN (k * (N + 1)) (N.le_succ.trans (Nat.le_mul_of_pos_left _ h.1))
  obtain ⟨C, c⟩ := h.2 _ _ p.1
  exact left_ne_zero_of_mul q (by simpa [z] using c y hy)

end PureShimuraBounds.CanonicalModels.LeOfAddLeLeftIffOfFalseTheory
