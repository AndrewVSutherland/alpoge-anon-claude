module
public import P.Framework.BinaryFormFiltrations.SaturatedFamilies.SatTendstoAtTopCiSup
public import P.Framework.BinaryFormFiltrations.SaturatedFamilies.TruncComapEq

@[expose] public section

open Polynomial Topology
open scoped BigOperators
noncomputable section
namespace ArithmeticProofFramework
namespace BinaryForms
namespace ComapEqTruncTheory
open SubmoduleSystem.Sub FiniteMassSubmoduleSystem
open Filter (Tendsto atTop)
variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K} (𝔟 : SaturatedFamily M)

theorem iffAndSelf {N : FiniteMassSubmoduleSystem.{0} K} {𝔞 : SaturatedFamily N} {𝔟 : SaturatedFamily M} (h : ∀ e, rank (𝔞.b e) = rank (𝔟.b e)) :
    𝔞.rank = 𝔟.rank ∧ (𝔞.HasFiniteDegree ↔ 𝔟.HasFiniteDegree) ∧ 𝔞.degree = 𝔟.degree := by
  simp only [SaturatedFamily.HasFiniteDegree, SaturatedFamily.degree, SaturatedFamily.rank, h, and_self]

theorem tendstoGtAtTop_23 (q : ℕ) : Tendsto (fun e => rank (𝔟.b (e + q)) - rank (𝔟.b e)) atTop (𝓝 (q * 𝔟.rank)) := by
  have h := tendsto_finsetSum (Finset.range q) fun i _ => 𝔟.tendstoGtAtTop_21.comp (Filter.tendsto_add_atTop_nat i)
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h
  exact h.congr fun e => Finset.sum_range_sub (fun i => rank (𝔟.b (e + i))) q

def evalEqZero_34 (q : ℕ) : M.Sub (Fin q) := ⨆ e, (𝔟.b e).map (trunc K q e)
theorem monotoneGtTrunc (q : ℕ) : Monotone fun e => (𝔟.b e).map (trunc K q e) := by
  intro e e' h
  have hp : (1 : K[X]).natDegree + e ≤ e' := by simpa using h
  calc (𝔟.b e).map (trunc K q e) = ((𝔟.b e).map (polyMulMatrix 1 e e')).map (trunc K q e') := by
        rw [SubmoduleSystem.Sub.hIdentity, truncIdentity_4 hp, powerSeriesIdentity_4]
    _ ≤ _ := SubmoduleSystem.Sub.monoIdentity _ (eqZeroOrPosSubsingletonLe (mkEqZeroBotLe 𝔟.sat) fun j hj => by simp; omega)
theorem leISupOfLeNatDegreeLe (p : K[X]) (e q : ℕ) : (𝔟.b e).map (polyMulMatrix p e q) ≤ evalEqZero_34 𝔟 q := by
  rw [← truncIdentity_4 (le_refl (p.natDegree + e)) q, ← SubmoduleSystem.Sub.hIdentity]
  exact (SubmoduleSystem.Sub.monoIdentity _ (eqZeroOrPosSubsingletonLe (mkEqZeroBotLe 𝔟.sat) fun j hj => by omega)).trans
    (le_iSup (fun e => (𝔟.b e).map (trunc K q e)) _)

theorem mulIdentity_670 (q : ℕ) : rank (evalEqZero_34 𝔟 q) = q * 𝔟.rank := by
  have h := (CompleteRankLattice.tendstoGtAtTop_7 (monotoneGtTrunc 𝔟 q)).comp (Filter.tendsto_add_atTop_nat q)
  refine tendsto_nhds_unique h ((tendstoGtAtTop_23 𝔟 q).congr fun e => ?_)
  rw [comapSubmoduleInfCommEq (comapSubmoduleEqBot_5 q e) (comapSubmoduleEqSub_3 q e) (𝔟.b (e + q)),
    (FamDegNatDegreeTruncData.polynomialMvPolynomial_16 𝔟.sat q).comap_eq e _ rfl]
  exact add_sub_cancel_right _ _
theorem truncIdentity_6 {q q' : ℕ} (h : q ≤ q') : (evalEqZero_34 𝔟 q').map (trunc K q q') = evalEqZero_34 𝔟 q := by
  simp only [evalEqZero_34, FiniteMassSubmoduleSystem.submoduleSystemEqSub, SubmoduleSystem.Sub.hIdentity, truncIdentity_3 h]
theorem powBoundInProof_388 (r : K[X]) {i q n : ℕ} (hn : n ≤ q + i) :
    (evalEqZero_34 𝔟 q).map (polyMulMatrix (r * X ^ i) q n) ≤ evalEqZero_34 𝔟 n := by
  simp only [evalEqZero_34, FiniteMassSubmoduleSystem.submoduleSystemEqSub, SubmoduleSystem.Sub.hIdentity, truncEqPow r hn]
  exact iSup_le fun e => leISupOfLeNatDegreeLe 𝔟 _ e n
theorem powBoundLeReflLe (r : K[X]) (q : ℕ) : (evalEqZero_34 𝔟 q).map (polyMulMatrix r q q) ≤ evalEqZero_34 𝔟 q := by
  simpa using powBoundInProof_388 𝔟 r (i := 0) (q := q) (n := q) (by omega)

theorem comapSubmoduleIdentity_45 (q i : ℕ) : (evalEqZero_34 𝔟 (q + i)).comap (polyMulMatrix (X ^ i) q (q + i)) = evalEqZero_34 𝔟 q := by
  have hle : evalEqZero_34 𝔟 q ≤ (evalEqZero_34 𝔟 (q + i)).comap (polyMulMatrix (X ^ i) q (q + i)) :=
    SubmoduleSystem.Sub.comapSubmoduleIff.1 (by simpa using powBoundInProof_388 𝔟 1 (i := i) (q := q) le_rfl)
  refine (aEqB_9 hle ?_).symm
  have h := comapSubmoduleInfCommEq (comapSubmoduleEqBot_5 i q) (comapSubmoduleEqSub_3 i q) (evalEqZero_34 𝔟 (q + i))
  rw [truncIdentity_6 𝔟 (Nat.le_add_left i q)] at h
  push_cast [mulIdentity_670] at h ⊢
  linarith

variable {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0)
include hg
theorem matrixIdentity_708 (e : ℕ) : (symPowMatrix g e)⁻¹ = symPowMatrix g⁻¹ e :=
  Matrix.inv_eq_left_inv <| by
    rw [← matrixIdentity_16, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hg), matrixEqOne_3]
theorem comapSubmoduleEqMatrix {e : ℕ} (A : M.Sub (Fin e)) : A.comap (symPowMatrix g e) = A.map (symPowMatrix g⁻¹ e) := by
  rw [comapSubmoduleIdentity_24 (matrixNeZero_2 hg e), matrixIdentity_708 hg]
theorem famGtComapSubmodule_2 : GradedFamily.IsSaturated fun e => (𝔟.b e).comap (symPowMatrix g e) := by
  simp only [comapSubmoduleEqMatrix hg]
  exact 𝔟.sat.algebraMapInProof_7 (Matrix.GeneralLinearGroup.mkOfDetNeZero g⁻¹ (by simpa using hg))

def chartImpl : SaturatedFamily M := ⟨_, famGtComapSubmodule_2 𝔟 hg⟩
theorem elimIdentity_2 (q : ℕ) : 𝔟.supportMemIdeal g q = evalEqZero_34 (chartImpl 𝔟 hg) q := rfl
private theorem chartIdentity_10 (e : ℕ) : rank ((chartImpl 𝔟 hg).b e) = rank (𝔟.b e) := by
  rw [show (chartImpl 𝔟 hg).b e = _ from comapSubmoduleEqMatrix hg (𝔟.b e)]
  exact subInfBotEq (comapSubmoduleEqBot_2 (matrixNeZero_2 (by simpa using hg) e)) _
theorem chartIdentity_4 : (chartImpl 𝔟 hg).rank = 𝔟.rank := (iffAndSelf (chartIdentity_10 𝔟 hg)).1
theorem mulIdentity_17 (q : ℕ) : rank (𝔟.supportMemIdeal g q) = q * 𝔟.rank := by
  rw [elimIdentity_2 𝔟 hg, mulIdentity_670, chartIdentity_4]
theorem comapSubmoduleIdentity_19 (q : ℕ) {e : ℕ} (A : M.Sub (Fin e)) :
    A.map (matrixInProof_66 g q e) = (A.comap (symPowMatrix g e)).map (trunc K q e) := by
  rw [comapSubmoduleEqMatrix hg, SubmoduleSystem.Sub.hIdentity, ← matrixIdentity_708 hg]
  rfl
omit hg in
private theorem matrixEqDet_34 (c : K) (e : ℕ) :
    monomialRow (c • onePointMatrix g) e * symPowMatrix g e = (c * g.det) ^ (e - 1) • (coordImpl K 1 0 * trunc K 1 e) := by
  rw [matrixIdentity_38]
  ext _ i
  rcases i with ⟨_ | i, hi⟩ <;> simp [monomialRow, coordImpl, trunc, Matrix.mul_apply, onePointMatrix, Matrix.det_fin_two]
  · ring
  · left
    ring
omit hg in
theorem matrixEqDet_17 (e : ℕ) : monomialRow (onePointMatrix g) e * symPowMatrix g e = g.det ^ (e - 1) • (coordImpl K 1 0 * trunc K 1 e) := by
  simpa using matrixEqDet_34 (g := g) 1 e
theorem coordIdentity : (𝔟.supportMemIdeal g 1).map (coordImpl K 1 0) = 𝔟.fiber (onePointMatrix g) := by
  rw [← 𝔟.matrixMatrixIdentityEq _ (inv_ne_zero hg)]
  simp only [SaturatedFamily.supportMemIdeal, SaturatedFamily.fiber, FiniteMassSubmoduleSystem.submoduleSystemEqSub, SubmoduleSystem.Sub.hIdentity, comapSubmoduleEqMatrix hg]
  refine iSup_congr fun e => congrArg (fun t => (𝔟.b e).map t) ?_
  have h := matrixEqDet_34 (g := g) g.det⁻¹ e
  rw [inv_mul_cancel₀ hg, one_pow, one_smul] at h
  rw [← matrixIdentity_708 hg, ← Matrix.mul_assoc, ← h,
    Matrix.mul_nonsing_inv_cancel_right _ _ (isUnit_iff_ne_zero.2 (matrixNeZero_2 hg e))]
omit hg in
theorem truncLe {m n : ℕ} (t : Matrix (Fin m) (Fin n) K) (S : M.Sub Unit) :
    (piSubspace fun _ => S).map t ≤ piSubspace fun _ => S := by
  intro y hy
  obtain ⟨x, hx, rfl⟩ := SubmoduleSystem.Sub.specIffTop.1 hy
  refine (iffEquivIdentity _ _).2 fun j => ?_
  convert Submodule.sum_mem (t := .univ) _ fun i _ =>
    Submodule.smul_mem _ (t j i) ((iffEquivIdentity _ _).1 hx i) using 1
  ext
  simp [arithmeticActionEqSum]
theorem constIdentity (S : M.Sub Unit) (q : ℕ) : (SaturatedFamily.const S).supportMemIdeal g q = piSubspace fun _ => S := by
  have hle : (SaturatedFamily.const S).supportMemIdeal g q ≤ piSubspace fun _ => S := iSup_le fun e =>
    (SubmoduleSystem.Sub.monoIdentity _ (by rw [comapSubmoduleEqMatrix hg]; exact truncLe _ _)).trans (truncLe _ _)
  refine aEqB_9 hle ?_
  simp [mulIdentity_17 _ hg, sumIdentity_7, SaturatedFamily.constIdentity_3]

end ComapEqTruncTheory
end BinaryForms
end ArithmeticProofFramework
