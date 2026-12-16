module
public import P.Framework.BinaryFormFiltrations.SaturatedFamilies.SaturatedFiltration
public import P.Framework.ArakelovDegreeBounds.FiltrationHeights.SubInfBotEq

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
open RadialMetricAction IsCompleteCAT0
namespace BinaryForms
variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K}
open SubmoduleSystem SubmoduleSystem.Sub

theorem arithmeticActionEqCastLE (q e : ℕ) (x : Fin e → M.W) (i : Fin q) :
    arithmeticAction M.W (trunc K q e) x i = if h : (i : ℕ) < e then x ⟨i, h⟩ else 0 := by
  rw [arithmeticActionEqSum]
  split_ifs with h
  · rw [Fintype.sum_eq_single ⟨i, h⟩ fun j hj => ?_] <;> simp [trunc]
    exact fun e => absurd (Fin.ext e.symm) hj
  · exact Finset.sum_eq_zero fun j _ => by simp [trunc, show (i : ℕ) ≠ j by omega]

theorem arithmeticActionCons (q : ℕ) (x : Fin q → M.W) :
    arithmeticAction M.W (polyMulMatrix (X ^ 1 : K[X]) q (q + 1)) x = Fin.cons 0 x := by
  funext r
  refine Fin.cases ?_ (fun r => ?_) r <;>
    simp [arithmeticActionEqSum, polyMulMatrix, Polynomial.coeff_X_pow, Fin.val_eq_val]

namespace SaturatedFamily
variable (𝔟 : SaturatedFamily M) {g : Matrix (Fin 2) (Fin 2) K}

def truncInProof (g : Matrix (Fin 2) (Fin 2) K) (q : ℕ) (X : ℕ → M.Sub Unit) : ℝ :=
  FiniteMassSubmoduleSystem.rank (M := M) (𝔟.supportMemIdeal g q ⊓ piSubspace fun i : Fin q => X i)

theorem valueEqZero_173 (X : ℕ → M.Sub Unit) : 𝔟.truncInProof g 0 X = 0 := by
  rw [truncInProof, SubmoduleSystem.Sub.sIdentity_2 (_ ⊓ _) ⊤, FiniteMassSubmoduleSystem.rank_top_eq_card_mul_mass]
  simp

theorem addIdentity_212 (hg : g.det ≠ 0) {q : ℕ} {X : ℕ → M.Sub Unit} (h : X q = ⊤) :
    𝔟.truncInProof g (q + 1) X = 𝔟.truncInProof g q X + 𝔟.rank := by
  have hD : (piSubspace fun i : Fin (q + 1) => X i) =
      (piSubspace fun i : Fin q => X i).comap (trunc K q (q + 1)) := by
    refine SubmoduleSystem.Sub.aEqB fun x => ?_
    rw [SubmoduleSystem.Sub.submoduleSystemIffArithmeticAction, iffEquivIdentity, iffEquivIdentity, Fin.forall_fin_succ']
    simp [arithmeticActionEqCastLE, h]
    rfl
  have hJImpl := FiniteMassSubmoduleSystem.rank_eq_rank_map_add_rank_inf_ker (trunc K q (q + 1)) (𝔟.supportMemIdeal g (q + 1))
  rw [𝔟.truncIdentity hg q.le_succ, 𝔟.mulIdentity_17 hg, 𝔟.mulIdentity_17 hg] at hJImpl
  unfold truncInProof
  rw [hD, FiniteMassSubmoduleSystem.rank_eq_rank_map_add_rank_inf_ker (trunc K q (q + 1)) (𝔟.supportMemIdeal g (q + 1) ⊓ _), SubmoduleSystem.Sub.comapSubmoduleIdentity_2,
    𝔟.truncIdentity hg q.le_succ, inf_assoc, ← SubmoduleSystem.Sub.comapSubmoduleIdentity_3, inf_bot_eq]
  push_cast at hJImpl
  linarith

theorem addIdentity_150 (hg : g.det ≠ 0) {q : ℕ} {X : ℕ → M.Sub Unit} (h : X 0 = ⊥) :
    𝔟.truncInProof g (q + 1) X = 𝔟.truncInProof g q fun i => X (i + 1) := by
  have hinj : SubmoduleSystem.Sub.comap (polyMulMatrix (Polynomial.X ^ 1 : K[X]) q (q + 1)) (⊥ : M.Sub (Fin (q + 1))) =
      ⊥ :=
    eq_bot_iff.2 fun x hx => SubmoduleSystem.Sub.subIff_3.2 <| funext fun i => by
      simpa only [arithmeticActionCons, Fin.cons_succ, Pi.zero_apply] using congrFun (SubmoduleSystem.Sub.subIff_3.1 hx) i.succ
  have hD : (piSubspace fun i : Fin q => X (i + 1)) =
      (piSubspace fun i : Fin (q + 1) => X i).comap (polyMulMatrix (Polynomial.X ^ 1 : K[X]) q (q + 1)) := by
    refine SubmoduleSystem.Sub.aEqB fun x => ?_
    rw [SubmoduleSystem.Sub.submoduleSystemIffArithmeticAction, iffEquivIdentity, iffEquivIdentity, arithmeticActionCons, Fin.forall_fin_succ]
    simp
    exact fun _ => (X 0).1.zero_mem
  have hle : (piSubspace fun i : Fin (q + 1) => X i) ≤
      SubmoduleSystem.Sub.map (polyMulMatrix (Polynomial.X ^ 1 : K[X]) q (q + 1)) ⊤ := fun y hy => by
    have h0 : (fun _ : Unit => y 0) = 0 := by simpa [h, SubmoduleSystem.Sub.subIff_3] using (iffEquivIdentity _ _).1 hy 0
    replace h0 : y 0 = 0 := congrFun h0 ()
    exact ⟨Fin.tail y, SubmoduleSystem.Sub.xMemSub _, by rw [arithmeticActionCons, ← h0, Fin.cons_self_tail]⟩
  unfold truncInProof
  rw [hD, ← 𝔟.comapSubmoduleIdentity_12 hg q 1, ← SubmoduleSystem.Sub.comapSubmoduleIdentity_3, ← FiniteMassSubmoduleSystem.subInfBotEq hinj,
    SubmoduleSystem.Sub.comapSubmoduleEqSub, inf_eq_right.2 (inf_le_right.trans hle)]

theorem addIdentity_177 (hg : g.det ≠ 0) {q : ℕ} {X : ℕ → M.Sub Unit} (h : ∀ i ≥ q, X i = ⊤) (n : ℕ) :
    𝔟.truncInProof g (q + n) X = 𝔟.truncInProof g q X + n * 𝔟.rank := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← add_assoc, 𝔟.addIdentity_212 hg (h _ (by omega)), ih]
    push_cast
    ring

theorem addIdentity_246 (hg : g.det ≠ 0) (q : ℕ) {n : ℕ} {X : ℕ → M.Sub Unit} (h : ∀ i < n, X i = ⊥) :
    𝔟.truncInProof g (q + n) X = 𝔟.truncInProof g q fun i => X (i + n) := by
  induction n generalizing X with
  | zero => rfl
  | succ n ih =>
    rw [← add_assoc, 𝔟.addIdentity_150 hg (h 0 (by omega)), ih fun i hi => h _ (by omega)]
    simp only [add_assoc]

theorem arithmeticActionCoordEq (hg : g.det ≠ 0) (X : ℕ → M.Sub Unit) :
    𝔟.truncInProof g 1 X = FiniteMassSubmoduleSystem.rank (M := M) (𝔟.fiber (onePointMatrix g) ⊓ X 0) := by
  have hact (x : Fin 1 → M.W) : arithmeticAction M.W (coordImpl K 1 0) x = fun _ => x 0 := by
    funext u
    simp [arithmeticActionEqSum, coordImpl]
  have hinj : SubmoduleSystem.Sub.comap (coordImpl K 1 0) (⊥ : M.Sub Unit) = ⊥ := eq_bot_iff.2 fun x hx =>
    SubmoduleSystem.Sub.subIff_3.2 (funext fun i => by
      simpa [hact, Subsingleton.elim i 0] using congrFun (SubmoduleSystem.Sub.subIff_3.1 hx) ())
  have hD : (piSubspace fun i : Fin 1 => X i) = (X 0).comap (coordImpl K 1 0) :=
    SubmoduleSystem.Sub.aEqB fun x => by simp [iffEquivIdentity, hact, Fin.forall_fin_one]
  unfold truncInProof
  rw [← FiniteMassSubmoduleSystem.subInfBotEq hinj, hD, SubmoduleSystem.Sub.comapSubmoduleIdentity_2, 𝔟.coordIdentity hg]

end SaturatedFamily
end BinaryForms
end ArithmeticProofFramework
