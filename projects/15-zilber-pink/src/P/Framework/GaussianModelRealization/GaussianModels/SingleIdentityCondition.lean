module

public import P.Framework.GaussianModelRealization.GaussianModels.BinaryGaussianModel
public import P.Framework.ArakelovDegreeBounds.FiltrationHeights.SubInfBotEq

@[expose] public section

noncomputable section
namespace ArithmeticProofFramework.FlatRealization.KernelsElementsTheory
open SubmoduleSystem SubmoduleSystem.Sub FiniteMassSubmoduleSystem
universe u

variable {R : Type} [CommRing R] {ι ι' κ μ : Type} [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype μ]

section Elements
variable {M : SubmoduleSystem.{u} R}

theorem iffAndCongrSwap {S : M.Sub ι} {T : M.Sub κ} {x : ι × κ → M.W} :
    x ∈ (S.rectProd T).1 ↔ (∀ k, (fun i => x (i, k)) ∈ S.1) ∧ ∀ i, (fun k => x (i, k)) ∈ T.1 := by
  classical
  have h : arithmeticAction M.W (fun (p : κ × ι) (q : ι × κ) => if p = q.swap then (1 : R) else 0) x =
      fun p => x p.swap :=
    arithmeticActionIdentity_10 Prod.swap _ (fun _ => by simp) (fun p q h => by
      rw [ite_eq_right_iff]; rintro rfl; simp at h) x
  exact and_congr submoduleSystemIff (submoduleSystemIffArithmeticAction.trans (h ▸ submoduleSystemIff))

theorem comapSubmoduleIdentity_47 (S : M.Sub ι) (T : M.Sub κ) :
    T.rectProd S = (S.rectProd T).comap (selImpl R (Equiv.prodComm ι κ)) :=
  aEqB fun x => by rw [comapSubmoduleIff_2, iffAndCongrSwap, iffAndCongrSwap]; exact and_comm

theorem subEqBot_14 (T : M.Sub κ) : (⊥ : M.Sub ι).rectProd T = ⊥ :=
  aEqB fun x => by
    simp only [iffAndCongrSwap, subIff_3]
    refine ⟨fun h => funext fun p => congrFun (h.1 p.2) p.1, ?_⟩
    rintro rfl
    exact ⟨fun _ => rfl, fun _ => T.1.zero_mem⟩

open Classical in
def matrixInProof_653 (κ : Type) (t : Matrix ι' ι R) : Matrix (ι' × κ) (ι × κ) R :=
  fun p q => if p.2 = q.2 then t p.1 q.1 else 0

omit [Fintype ι'] in
theorem arithmeticActionIdentity_98 (t : Matrix ι' ι R) (x : ι × κ → M.W) (p : ι' × κ) :
    arithmeticAction M.W (matrixInProof_653 κ t) x p = arithmeticAction M.W t (fun i => x (i, p.2)) p.1 := by
  classical
  rw [arithmeticActionEqSum, arithmeticActionEqSum, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [matrixInProof_653, ite_smul, zero_smul]
  exact (Finset.sum_eq_single p.2 (fun b _ hb => ite_eq_right_iff.2 fun h => (hb h.symm).elim)
    (by simp)).trans (ite_eq_left_iff.2 fun h => (h rfl).elim)

theorem matrixIdentity_685 (s : Matrix μ ι' R) (t : Matrix ι' ι R) (X : M.Sub (ι × κ)) :
    (X.map (matrixInProof_653 κ t)).map (matrixInProof_653 κ s) = X.map (matrixInProof_653 κ (s * t)) := by
  have h (y : ι × κ → M.W) :
      arithmeticAction M.W (matrixInProof_653 κ s * matrixInProof_653 κ t) y = arithmeticAction M.W (matrixInProof_653 κ (s * t)) y := by
    funext p; simp only [arithmeticActionIdentity, arithmeticActionIdentity_98]
  rw [hIdentity]
  exact aEqB fun y => by simp only [specIffTop, h]

theorem matrixBound_47 (t : Matrix ι' ι R) (S : M.Sub ι) (T : M.Sub κ) :
    (S.rectProd T).map (matrixInProof_653 κ t) ≤ (S.map t).rectProd T := by
  rw [iffIffConst]
  intro y hy
  obtain ⟨x, hx, rfl⟩ := specIffTop.1 hy
  rw [iffAndCongrSwap] at hx ⊢
  refine ⟨fun k => specIffTop.2 ⟨_, hx.1 k, funext fun j => (arithmeticActionIdentity_98 t x (j, k)).symm⟩,
    fun j => ?_⟩
  have e : (fun k => arithmeticAction M.W (matrixInProof_653 κ t) x (j, k)) = ∑ i, t j i • fun k => x (i, k) := by
    funext k; rw [arithmeticActionIdentity_98, arithmeticActionEqSum]; simp [Finset.sum_apply]
  rw [e]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hx.2 i)

theorem comapSubmoduleIdentity_35 (t : Matrix ι' ι R) (S : M.Sub ι) (T : M.Sub κ) :
    S.rectProd T ⊓ comap (matrixInProof_653 κ t) ⊥ = (S ⊓ comap t ⊥).rectProd T :=
  aEqB fun x => by
    have h : arithmeticAction M.W (matrixInProof_653 κ t) x = 0 ↔ ∀ k, arithmeticAction M.W t (fun i => x (i, k)) = 0 := by
      simp only [funext_iff, Prod.forall, arithmeticActionIdentity_98, Pi.zero_apply]
      exact forall_comm
    simp only [iffIff, iffAndCongrSwap, submoduleSystemIffArithmeticAction, subIff_3, h, forall_and]
    tauto

theorem matrixEqComapSubmodule_4 [DecidableEq μ] [DecidableEq ι'] (k : Matrix μ ι R)
    (p : Matrix ι' ι R) (n : M.Sub ι) :
    n.map (Matrix.fromRows k p) ⊓ comap (Matrix.fromCols (1 : Matrix μ μ R) (0 : Matrix μ ι' R)) ⊥ =
      ((n ⊓ comap k ⊥).map p).map (Matrix.fromRows (0 : Matrix μ ι' R) (1 : Matrix ι' ι' R)) := by
  rw [← comapSubmoduleIdentity_2, comapEqV, Matrix.fromCols_mul_fromRows, hIdentity, Matrix.fromRows_mul,
    Matrix.one_mul, Matrix.one_mul, Matrix.zero_mul, add_zero]
  refine aEqB fun y => ?_
  simp only [specIffTop]
  refine exists_congr fun x => and_congr_right fun hx => ?_
  rw [arithmeticActionEqElim, arithmeticActionEqElim, subIff_3.1 (submoduleSystemIffArithmeticAction.1 (iffIff.1 hx).2), arithmeticActionEqZero]

theorem comapSubmoduleIdentity_62 (k : Matrix μ ι R) (p : Matrix ι' ι R) (n : M.Sub ι) :
    n ⊓ comap k ⊥ ⊓ comap p ⊥ = n ⊓ comap (Matrix.fromRows k p) ⊥ :=
  aEqB fun x => by
    simp [arithmeticActionEqElim, funext_iff, Sum.forall, and_assoc]

theorem comapSubmodule_12 [DecidableEq ι'] :
    comap (M := M) (Matrix.fromRows (0 : Matrix μ ι' R) (1 : Matrix ι' ι' R)) ⊥ = ⊥ :=
  aEqB fun x => by
    simp [arithmeticActionEqElim, funext_iff, Sum.forall]

end Elements

section absSubNonpos
variable {M : FiniteMassSubmoduleSystem.{u} R}

theorem singleIdentity_32 (S : M.Sub ι) (T : M.Sub κ) :
    rank (M := M) (T.rectProd S) = rank (M := M) (S.rectProd T) := by
  rw [comapSubmoduleIdentity_47]; exact comapSubmoduleSel _ _

def SingleIdentityCondition (T : M.Sub κ) (S : M.Sub ι) : Prop := rank (M := M) (S.rectProd T) = rank S * rank T

theorem matrixComapSubmodule_2 (t : Matrix ι' ι R) (S : M.Sub ι) (T : M.Sub κ) :
    rank (M := M) (S.rectProd T) =
      rank (M := M) ((S.rectProd T).map (matrixInProof_653 κ t)) + rank (M := M) ((S ⊓ comap t ⊥).rectProd T) := by
  rw [← comapSubmoduleIdentity_35]; exact rank_eq_rank_map_add_rank_inf_ker _ _

variable {T : M.Sub κ}

theorem matrixInProof_512 (t : Matrix ι' ι R) {S : M.Sub ι} (hS : SingleIdentityCondition T S)
    (hK : SingleIdentityCondition T (S ⊓ comap t ⊥)) :
    rank (M := M) ((S.rectProd T).map (matrixInProof_653 κ t)) = rank (M := M) (S.map t) * rank T := by
  have h := congrArg (· * rank T) (rank_eq_rank_map_add_rank_inf_ker (M := M) t S)
  simp only [KernelsElementsTheory.SingleIdentityCondition] at hS hK h
  linarith [matrixComapSubmodule_2 t S T]

theorem comapSubmoduleImage (π : Matrix μ ι' R) (q : Matrix ι' ι R) {n : M.Sub ι} (hn : SingleIdentityCondition T n)
    (hK : SingleIdentityCondition T (n ⊓ comap (π * q) ⊥)) (hq : SingleIdentityCondition T (n.map q)) :
    rank (M := M) ((n.map q ⊓ comap π ⊥).rectProd T) ≤ rank (M := M) (n.map q ⊓ comap π ⊥) * rank T := by
  have h1 := matrixInProof_512 (π * q) hn hK
  rw [← matrixIdentity_685] at h1
  have h2 := strictMono_rank.monotone (monoIdentity (matrixInProof_653 κ π) (matrixBound_47 q n T))
  have h3 := congrArg (· * rank T) (rank_eq_rank_map_add_rank_inf_ker (M := M) π (n.map q))
  simp only [KernelsElementsTheory.SingleIdentityCondition, hIdentity] at hq h3
  linarith [matrixComapSubmodule_2 π (n.map q) T]

theorem comapSubmodule_8 {n : M.Sub ι}
    (submoduleInProof_155 : ∀ {ρ : Type} [Fintype ρ] (t : Matrix ρ ι R), SingleIdentityCondition T (n.map t))
    (kernels : ∀ {ρ : Type} [Fintype ρ] (t : Matrix ρ ι R), SingleIdentityCondition T (n ⊓ comap t ⊥))
    (k : Matrix μ ι R) (p : Matrix ι' ι R) : SingleIdentityCondition T ((n ⊓ comap k ⊥).map p) := by
  classical
  set X := (n ⊓ comap k ⊥).map p
  have hn : SingleIdentityCondition T n := by simpa [Sub.matrixEqS] using submoduleInProof_155 (1 : Matrix ι ι R)
  have hK := kernels (Matrix.fromRows k p)
  rw [← comapSubmoduleIdentity_62] at hK
  have ge := strictMono_rank.monotone (matrixBound_47 p (n ⊓ comap k ⊥) T)
  rw [matrixInProof_512 p (kernels k) hK] at ge
  have le := comapSubmoduleImage (Matrix.fromCols (1 : Matrix μ μ R) (0 : Matrix μ ι' R))
    (Matrix.fromRows k p) hn (by simpa [Matrix.fromCols_mul_fromRows] using kernels k)
    (submoduleInProof_155 _)
  rw [matrixEqComapSubmodule_4, subInfBotEq comapSubmodule_12] at le
  have e := matrixComapSubmodule_2 (M := M) (Matrix.fromRows (0 : Matrix μ ι' R) (1 : Matrix ι' ι' R)) X T
  rw [comapSubmodule_12, inf_bot_eq, subEqBot_14, FiniteMassSubmoduleSystem.rank_bot, add_zero] at e
  have m := strictMono_rank.monotone
    (matrixBound_47 (Matrix.fromRows (0 : Matrix μ ι' R) (1 : Matrix ι' ι' R)) X T)
  exact le_antisymm (by linarith) ge

end absSubNonpos

end ArithmeticProofFramework.FlatRealization.KernelsElementsTheory
