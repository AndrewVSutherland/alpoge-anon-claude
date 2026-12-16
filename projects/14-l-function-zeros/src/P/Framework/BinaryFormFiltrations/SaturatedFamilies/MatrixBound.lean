module
public import P.Framework.BinaryFormFiltrations.SaturatedFamilies.MonotoneLeTopLe

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
open RadialMetricAction IsCompleteCAT0
namespace BinaryForms
variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K}
open SubmoduleSystem SubmoduleSystem.Sub

private theorem arithmeticActionToF (q : ℕ) (x : Fin (q + 1) → M.W) :
    arithmeticAction M.W (coordImpl K (q + 1) 0) x = fun _ => x 0 := by
  funext u
  simp [arithmeticActionEqSum, coordImpl]
private theorem coordIdentity_14 (q : ℕ) : coordImpl K (q + 1) 0 = coordImpl K 1 0 * trunc K 1 (q + 1) := by
  ext u j
  simp [coordImpl, trunc, Matrix.mul_apply, eq_comm]

namespace SaturatedFamily
variable (𝔟 : SaturatedFamily M) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0)
include hg

theorem addBound_426 (q : ℕ) (X : ℕ → M.Sub Unit) : 𝔟.truncInProof g (q + 1) X ≤
    FiniteMassSubmoduleSystem.rank (M := M) (𝔟.fiber (onePointMatrix g) ⊓ X 0) + 𝔟.truncInProof g q fun i => X (i + 1) := by
  set Y : ℕ → M.Sub Unit := fun i => if i = 0 then ⊥ else X i
  have hkerImpl : 𝔟.supportMemIdeal g (q + 1) ⊓ piSubspace (fun i : Fin (q + 1) => X i) ⊓ (⊥ : M.Sub Unit).comap (coordImpl K (q + 1) 0) =
      𝔟.supportMemIdeal g (q + 1) ⊓ piSubspace fun i : Fin (q + 1) => Y i := by
    refine Sub.ext fun x => ?_
    simp only [subMatrixEq, Submodule.mem_inf, SubmoduleSystem.Sub.submoduleSystemIffArithmeticAction, arithmeticActionToF, SubmoduleSystem.Sub.subIff_3, iffEquivIdentity,
      Fin.forall_fin_succ, Y]
    aesop
  have hY : FiniteMassSubmoduleSystem.rank (M := M) (𝔟.supportMemIdeal g (q + 1) ⊓ piSubspace fun i : Fin (q + 1) => Y i) = 𝔟.truncInProof g q fun i => X (i + 1) :=
    (𝔟.addIdentity_150 hg (X := Y) (by simp [Y])).trans (by simp [Y])
  have hmapImpl : (𝔟.supportMemIdeal g (q + 1) ⊓ piSubspace fun i : Fin (q + 1) => X i).map (coordImpl K (q + 1) 0) ≤
      𝔟.fiber (onePointMatrix g) ⊓ X 0 := by
    refine le_inf ((Sub.monoIdentity _ inf_le_left).trans_eq ?_) ?_
    · rw [coordIdentity_14, ← Sub.hIdentity, 𝔟.truncIdentity hg (by omega), 𝔟.coordIdentity hg]
    · rintro _ ⟨x, hx, rfl⟩
      rw [arithmeticActionToF]
      exact (iffEquivIdentity _ x).1 hx.2 0
  rw [truncInProof, FiniteMassSubmoduleSystem.rank_eq_rank_map_add_rank_inf_ker (coordImpl K (q + 1) 0), hkerImpl, hY]
  gcongr
  exact FiniteMassSubmoduleSystem.strictMono_rank.monotone hmapImpl

theorem sumBound_128 (q : ℕ) (X : ℕ → M.Sub Unit) :
    𝔟.truncInProof g q X ≤ ∑ i : Fin q, FiniteMassSubmoduleSystem.rank (M := M) (𝔟.fiber (onePointMatrix g) ⊓ X i) := by
  induction q generalizing X with
  | zero => simp [valueEqZero_173]
  | succ q ih =>
    rw [Fin.sum_univ_succ]
    exact (𝔟.addBound_426 hg q X).trans (by simpa using ih _)

theorem mulIdentityEq_4 : FiniteMassSubmoduleSystem.rank (𝔟.fiber (onePointMatrix g)) = 𝔟.rank := by
  refine 𝔟.tendstoNhdsUniqueEq fun h => hg ?_
  simp_all [onePointMatrix, Matrix.det_fin_two]

theorem sumIdentity_382 (q : ℕ) {X : ℕ → M.Sub Unit} (hX : ∀ i, X i = ⊥ ∨ ∀ j ≥ i, X j = ⊤) :
    𝔟.truncInProof g q X = ∑ i : Fin q, FiniteMassSubmoduleSystem.rank (M := M) (𝔟.fiber (onePointMatrix g) ⊓ X i) := by
  induction q generalizing X with
  | zero => simp [𝔟.valueEqZero_173]
  | succ q ih =>
    rcases hX 0 with h0 | htop
    · rw [𝔟.addIdentity_150 hg h0, ih fun i => (hX (i + 1)).imp id fun h j hj => h (j + 1) (by omega),
        Fin.sum_univ_succ]
      simp [h0, FiniteMassSubmoduleSystem.rank_bot]
    · obtain rfl : X = fun _ => ⊤ := funext fun j => htop j j.zero_le
      simpa [𝔟.valueEqZero_173, 𝔟.mulIdentityEq_4 hg] using
        𝔟.addIdentity_177 hg (q := 0) (X := fun _ => ⊤) (fun _ _ => rfl) (q + 1)

theorem matrixBound_138 (z : M.F) (q : ℕ) : 𝔟.matrixInProof_209 g z q ≤ conePairing (L2Filtration.ofLatticeElement (𝔟.fiber (onePointMatrix g))) z * q := by
  set S := 𝔟.fiber (onePointMatrix g)
  have hc (y : M.F) (a : ℝ) : (const S).stepInProof_5 g q y a = ∑ i : Fin q, FiniteMassSubmoduleSystem.rank (M := M) (S ⊓ y.step (a - i)) := by
    rw [stepInProof_5, truncInProof, constIdentity S hg, submoduleSystemSubGt, sumIdentity_7]
  have h0 (a : ℝ) : 𝔟.stepInProof_5 g q 0 a = (const S).stepInProof_5 g q 0 a := by
    rw [hc, stepInProof_5, 𝔟.sumIdentity_382 hg]
    intro i
    simp only [L2Filtration.stepEqBot]
    by_cases h : a - i ≤ 0
    · exact .inr fun j hj => ite_eq_left (by linarith [(Nat.cast_le (α := ℝ)).2 hj])
    · exact .inl (ite_eq_right h)
  rw [← constEqMatrix_3 hg S, integrableEqStep_2, integrableEqStep_2]
  refine integral_mono (𝔟.integrableGtStep_11 g q z 0) ((const S).integrableGtStep_11 g q z 0) fun a => ?_
  rw [h0, hc z]
  gcongr
  exact 𝔟.sumBound_128 hg q _

theorem matrixBound_3 (z : M.F) : 𝔟.isIntegralToSubring g z ≤ conePairing (L2Filtration.ofLatticeElement (𝔟.fiber (onePointMatrix g))) z :=
  le_of_tendsto (𝔟.tendstoGtMatrix_3 hg z) (eventually_atTop.2 ⟨1, fun q hq =>
    (div_le_iff₀ (by exact_mod_cast hq)).2 (𝔟.matrixBound_138 hg z q)⟩)

end SaturatedFamily
end BinaryForms
end ArithmeticProofFramework
