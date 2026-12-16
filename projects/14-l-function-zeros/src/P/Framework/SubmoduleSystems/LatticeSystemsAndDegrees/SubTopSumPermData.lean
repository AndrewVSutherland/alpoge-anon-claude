module

public import P.Framework.SubmoduleSystems.LatticeSystemsAndDegrees.ArakelovDegree
public import P.Framework.SubmoduleSystems.LatticeSystemsAndDegrees.SIdentity

@[expose] public section

open scoped BigOperators
noncomputable section
namespace ArithmeticProofFramework
namespace ArithmeticGaussianGeometry
open SubmoduleSystem.Sub
variable {A : ArithmeticGaussianGeometry} {ι κ : Type} [Fintype ι] [Fintype κ]

private theorem arithmeticActionIdentity_15 (e : ι ≃ κ) (y : ι → A.M.W) :
    ArithmeticProofFramework.arithmeticAction A.M.W (reindexMatrix ℚ e) y = fun k => y (e.symm k) :=
  arithmeticActionIdentity_10 _ _ (fun k => by simp [reindexMatrix]) (fun k i hi => by
    simp only [reindexMatrix, ite_eq_right_iff, one_ne_zero]; rintro rfl; simp at hi) y
private theorem arithmeticActionCastRingHom (x : κ → A.M.W) :
    ArithmeticProofFramework.arithmeticAction A.M.W (intMatrixCast ℚ (inclRightMatrix ι κ)) x = Sum.elim (0 : ι → A.M.W) x := by
  classical
  funext j; cases j <;> simp [arithmeticActionEqSum, inclRightMatrix]
private theorem arithmeticActionEqInl (z : ι ⊕ κ → A.M.W) :
    ArithmeticProofFramework.arithmeticAction A.M.W (intMatrixCast ℚ (projLeftMatrix ι κ)) z = fun i => z (.inl i) := by
  classical
  funext i; simp [arithmeticActionEqSum, projLeftMatrix]
private theorem iffSub {e : ι ≃ κ} {S : A.M.Sub ι} {x : κ → A.M.W} :
    x ∈ (reindexSubspace e S).1 ↔ (fun i => x (e i)) ∈ S.1 := by
  rw [show reindexSubspace e S = SubmoduleSystem.Sub.map (reindexMatrix ℚ e) S from rfl, SubmoduleSystem.Sub.specIffTop]
  refine ⟨fun ⟨y, hy, h⟩ => ?_, fun h => ⟨_, h, ?_⟩⟩ <;> simp only [arithmeticActionIdentity_15] at * <;> subst_vars
  · simpa using hy
  · simp
private theorem flatIffElim {S : A.M.Sub (ι ⊕ κ)} {x : κ → A.M.W} :
    x ∈ (flat S).1 ↔ Sum.elim (0 : ι → A.M.W) x ∈ S.1 := by
  rw [← arithmeticActionCastRingHom]; rfl
private theorem castRingHomIffElim {S : A.M.Sub (ι ⊕ κ)} {x : ι → A.M.W} :
    x ∈ (firstProjection S).1 ↔ ∃ z ∈ S.1, (fun i => z (.inl i)) = x := by
  exact SubmoduleSystem.Sub.specIffTop.trans (by simp only [arithmeticActionEqInl])

private def matrixInProof_662 [DecidableEq ι] (t : Matrix κ ι ℤ) : Matrix (κ ⊕ ι) ι ℤ := Matrix.fromRows t 1
private def matrixInProof_521 [DecidableEq ι] [DecidableEq κ] (t : Matrix κ ι ℤ) : Matrix (κ ⊕ ι) (ι ⊕ κ) ℤ :=
  Matrix.fromBlocks t (-1) 1 0

omit [Fintype κ] in
private theorem injectiveMatrix_22 [DecidableEq ι] (t : Matrix κ ι ℤ) :
    Function.Injective (matrixInProof_662 t).mulVec := by
  intro v w h
  funext i
  simpa [matrixInProof_662, Matrix.fromRows_mulVec] using congrFun h (.inr i)
private theorem injectiveMatrix_25 [DecidableEq ι] [DecidableEq κ] (t : Matrix κ ι ℤ) :
    Function.Injective (matrixInProof_521 t).mulVec := by
  intro v w h
  have h1 : ∀ i, v (.inl i) = w (.inl i) := fun i => by
    simpa [matrixInProof_521, Matrix.fromBlocks_mulVec] using congrFun h (.inr i)
  have e : v ∘ Sum.inl = w ∘ Sum.inl := funext h1
  funext j
  cases j with
  | inl i => exact h1 i
  | inr k => simpa [matrixInProof_521, Matrix.fromBlocks_mulVec, Matrix.neg_mulVec, e] using congrFun h (.inl k)
omit [Fintype ι] in
private theorem matrixEqOne_10 [DecidableEq ι] : intMatrixCast ℚ (1 : Matrix ι ι ℤ) = 1 := by
  ext i j; simp [Matrix.one_apply]
omit [Fintype κ] in
private theorem arithmeticActionEqElim_3 [DecidableEq ι] (t : Matrix κ ι ℤ) (x : ι → A.M.W) :
    ArithmeticProofFramework.arithmeticAction A.M.W (intMatrixCast ℚ (matrixInProof_662 t)) x = Sum.elim (ArithmeticProofFramework.arithmeticAction A.M.W (intMatrixCast ℚ t) x) x := by
  funext j; cases j <;> simp [arithmeticActionEqSum, matrixInProof_662, Matrix.one_apply]
private theorem arithmeticActionEqElim_5 [DecidableEq ι] [DecidableEq κ] (t : Matrix κ ι ℤ) (x : ι ⊕ κ → A.M.W) :
    ArithmeticProofFramework.arithmeticAction A.M.W (intMatrixCast ℚ (matrixInProof_521 t)) x =
      Sum.elim (ArithmeticProofFramework.arithmeticAction A.M.W (intMatrixCast ℚ t) (fun i => x (.inl i)) - fun k => x (.inr k))
        fun i => x (.inl i) := by
  funext j
  cases j <;> simp [arithmeticActionEqSum, matrixInProof_521, Fintype.sum_sum_type, Matrix.one_apply, sub_eq_add_neg]
private theorem elimEqEvalDistinct [DecidableEq ι] (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
    firstProjection (rationalImage (matrixInProof_662 t) S) = rationalImage t S := by
  exact aEqB fun x => by simp [arithmeticActionEqElim_3, arithmeticActionEqInl]
private theorem flatEqSubmoduleSystem [DecidableEq ι] [DecidableEq κ] (t : Matrix κ ι ℤ) (S : A.M.Sub ι)
    (S' : A.M.Sub κ) :
    flat (rationalImage (matrixInProof_521 t) (directSumSubspace S S')) = S ⊓ SubmoduleSystem.Sub.comap (intMatrixCast ℚ t) S' := by
  refine aEqB fun x => ?_
  simp only [arithmeticActionCastRingHom, SubmoduleSystem.Sub.specIffTop, arithmeticActionEqElim_5, SubmoduleSystem.Sub.iffIff, SubmoduleSystem.Sub.submoduleSystemIffArithmeticAction,
    SubmoduleSystem.Sub.directSumSubmodulesIffInl]
  constructor
  · rintro ⟨z, ⟨h1, h2⟩, e⟩
    obtain ⟨e1, rfl⟩ := Sum.elim_eq_iff.1 e
    exact ⟨h1, by rwa [sub_eq_zero.1 e1]⟩
  · rintro ⟨h1, h2⟩
    exact ⟨Sum.elim x (ArithmeticProofFramework.arithmeticAction A.M.W (intMatrixCast ℚ t) x), ⟨h1, h2⟩, by simp⟩
private theorem evalDistinctIdentity_11 [DecidableEq ι] (S S' : A.M.Sub ι) :
    rationalImage (Matrix.fromCols 1 1) (directSumSubspace S S') = S ⊔ S' := by
  have h (z : ι ⊕ ι → A.M.W) : ArithmeticProofFramework.arithmeticAction A.M.W (intMatrixCast ℚ (Matrix.fromCols 1 1)) z =
      (fun i => z (.inl i)) + fun i => z (.inr i) := by
    funext i; simp [arithmeticActionEqSum, Fintype.sum_sum_type, Matrix.one_apply]
  refine aEqB fun x => ?_
  simp only [SubmoduleSystem.Sub.specIffTop, SubmoduleSystem.Sub.directSumSubmodulesIffInl, SubmoduleSystem.Sub.addIff_3, h]
  constructor
  · rintro ⟨z, ⟨h1, h2⟩, rfl⟩; exact ⟨_, h1, _, h2, rfl⟩
  · rintro ⟨y, hy, w, hw, rfl⟩; exact ⟨Sum.elim y w, ⟨hy, hw⟩, rfl⟩
private theorem isUnitIdentity_4 (t : Matrix κ ι ℚ) :
    ∃ (c : ℚ) (t' : Matrix κ ι ℤ), IsUnit c ∧ t = c • intMatrixCast ℚ t' := by
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ)
    fun p : κ × ι => t p.1 p.2
  choose t' ht' using fun p => RingHom.mem_rangeS.1 (hb p)
  have hb0Impl : ((b : ℤ) : ℚ) ≠ 0 := by exact_mod_cast nonZeroDivisors.coe_ne_zero b
  refine ⟨((b : ℤ) : ℚ)⁻¹, fun k i => t' (k, i), isUnit_iff_ne_zero.2 (inv_ne_zero hb0Impl), ?_⟩
  ext k i
  have h := ht' (k, i)
  simp only [algebraMap_int_eq, eq_intCast, zsmul_eq_mul] at h
  show t k i = _ * ((t' (k, i) : ℤ) : ℚ)
  rw [h, inv_mul_cancel_left₀ hb0Impl]

structure SubTopSumPermData (Q : ∀ (ι : Type) [Fintype ι], A.M.Sub ι → Prop) : Prop where
  top : Q Unit ⊤
  sum : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] {S : A.M.Sub ι} {S' : A.M.Sub κ}, Q ι S → Q κ S' →
    Q (ι ⊕ κ) (directSumSubspace S S')
  perm : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (e : ι ≃ κ) {S : A.M.Sub ι}, Q ι S → Q κ (reindexSubspace e S)
  evalDistinct : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (g : Matrix κ ι ℤ) {S : A.M.Sub ι},
    Function.Injective g.mulVec → Q ι S → Q κ (rationalImage g S)
  flat : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] {S : A.M.Sub (ι ⊕ κ)}, Q (ι ⊕ κ) S → Q κ (flat S)
  elimInProof_3 : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] {S : A.M.Sub (ι ⊕ κ)}, Q (ι ⊕ κ) S → Q ι (firstProjection S)

namespace SubTopSumPermData
variable {Q : ∀ (ι : Type) [Fintype ι], A.M.Sub ι → Prop} (hQ : SubTopSumPermData Q)
include hQ

theorem flatPerm [IsEmpty κ] (S : A.M.Sub κ) : Q κ S := by
  convert hQ.flat (hQ.perm (Equiv.sumEmpty Unit κ).symm hQ.top)
  exact SubmoduleSystem.Sub.sIdentity_2 _ _
theorem evalDistinctMatrix (ι : Type) [Fintype ι] : Q ι ⊥ := by
  convert hQ.evalDistinct (0 : Matrix ι Empty ℤ) (fun _ _ _ => Subsingleton.elim _ _) (hQ.flatPerm ⊥)
  exact (SubmoduleSystem.Sub.subEqBot_2 _).symm
theorem subIffOfTrue (e : ι ≃ κ) (h : Q ι ⊤) : Q κ ⊤ := by
  convert hQ.perm e h
  exact aEqB fun x => iff_of_true (SubmoduleSystem.Sub.xMemSub x) (iffSub.2 (SubmoduleSystem.Sub.xMemSub _))
theorem coneInProof_10 (ι : Type) [Fintype ι] : Q ι ⊤ := by
  refine hQ.subIffOfTrue (Fintype.equivFin ι).symm ?_
  generalize Fintype.card ι = n
  induction n with
  | zero => exact hQ.flatPerm ⊤
  | succ n ih =>
    refine hQ.subIffOfTrue finSumFinEquiv ?_
    simpa [ArithmeticGaussianGeometry.directSumSubspace] using hQ.sum ih (hQ.subIffOfTrue (Equiv.ofUnique Unit (Fin 1)) hQ.top)
theorem evalDistinct_15 (t : Matrix κ ι ℤ) {S : A.M.Sub ι} (h : Q ι S) : Q κ (ArithmeticGaussianGeometry.rationalImage t S) := by
  classical
  rw [← elimEqEvalDistinct]
  exact hQ.elimInProof_3 (hQ.evalDistinct _ (injectiveMatrix_22 t) h)
theorem submoduleSystemSub_4 (t : Matrix κ ι ℤ) {S : A.M.Sub ι} {S' : A.M.Sub κ} (h : Q ι S)
    (h' : Q κ S') :
    Q ι (S ⊓ SubmoduleSystem.Sub.comap (intMatrixCast ℚ t) S') := by
  classical
  rw [← flatEqSubmoduleSystem]
  exact hQ.flat (hQ.evalDistinct _ (injectiveMatrix_25 t) (hQ.sum h h'))
theorem genBot {𝒰 : Set (A.M.Sub Unit)} (h𝒰 : ∀ U ∈ 𝒰, Q Unit U) {S : A.M.Sub ι}
    (h : SubmoduleSystem.GeneratedBy 𝒰 ι S) :
    Q ι S := by
  classical
  induction h with
  | gen hU => exact h𝒰 _ hU
  | bot ι => exact hQ.evalDistinctMatrix ι
  | inf _ _ a b => simpa [matrixEqOne_10] using hQ.submoduleSystemSub_4 1 a b
  | sup _ _ a b => rw [← evalDistinctIdentity_11]; exact hQ.evalDistinct_15 _ (hQ.sum a b)
  | map t _ a =>
    obtain ⟨c, t', hc, rfl⟩ := isUnitIdentity_4 t
    rw [SubmoduleSystem.Sub.smulMemMapSmulEq hc]; exact hQ.evalDistinct_15 t' a
  | comap t _ b =>
    obtain ⟨c, t', hc, rfl⟩ := isUnitIdentity_4 t
    simpa [SubmoduleSystem.Sub.comapSubmoduleIdentity_6 hc] using hQ.submoduleSystemSub_4 t' (hQ.coneInProof_10 _) b
end SubTopSumPermData

end ArithmeticGaussianGeometry
end ArithmeticProofFramework
