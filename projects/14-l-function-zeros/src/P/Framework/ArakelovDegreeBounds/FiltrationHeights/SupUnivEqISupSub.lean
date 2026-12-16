module
public import P.Framework.GaussianModelRealization.GaussianModels.BinaryGaussianModel
import P.Framework.ArakelovDegreeBounds.FiltrationHeights.SubInfBotEq
import P.Framework.ArakelovDegreeBounds.FiltrationHeights.SubBound

@[expose] public section

open scoped BigOperators Kronecker
noncomputable section
namespace ArithmeticProofFramework
namespace BinaryForms
namespace KroneckerWordTheory
open SubmoduleSystem.Sub FiniteMassSubmoduleSystem
variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K}
variable {ι κ ι' κ' : Type} [Fintype ι] [Fintype κ] [Fintype ι'] [Fintype κ']

theorem iffAndCongrSwap {S : M.Sub ι} {T : M.Sub κ} {x : ι × κ → M.W} :
    x ∈ (S.rectProd T).1 ↔ (∀ k, (fun i => x (i, k)) ∈ S.1) ∧ ∀ i, (fun k => x (i, k)) ∈ T.1 := by
  rw [SubmoduleSystem.Sub.rectProd, subMatrixEq, Submodule.mem_inf, submoduleSystemIff]
  refine and_congr Iff.rfl (submoduleSystemIffArithmeticAction.trans (submoduleSystemIff.trans (forall_congr' fun i => ?_)))
  refine iff_of_eq (congrArg (· ∈ T.1) (funext fun k => ?_))
  show ∑ q : ι × κ, _ • x q = x (i, k)
  rw [Finset.sum_eq_single (i, k) (fun q _ hq => by aesop (add simp Prod.ext_iff)) (by simp)]
  simp

theorem singleIdentityBound_3 {S S' : M.Sub ι} {T T' : M.Sub κ} (h : S ≤ S') (h' : T ≤ T') : S.rectProd T ≤ S'.rectProd T' :=
  fun _ hx => iffAndCongrSwap.2 ⟨fun k => h ((iffAndCongrSwap.1 hx).1 k), fun i => h' ((iffAndCongrSwap.1 hx).2 i)⟩

theorem singleIdentityIdentity_13 (S S' : M.Sub ι) (T : M.Sub κ) : (S ⊓ S').rectProd T = S.rectProd T ⊓ S'.rectProd T := by
  ext x
  simp [iffAndCongrSwap, forall_and]
  tauto

theorem subEqBot_14 (T : M.Sub κ) : (⊥ : M.Sub ι).rectProd T = ⊥ :=
  bot_unique fun _ hx => (Submodule.mem_bot K).2 <| funext fun p =>
    congrFun ((Submodule.mem_bot K).1 ((iffAndCongrSwap.1 hx).1 p.2)) p.1

theorem singleIdentityIdentity_9 (S : M.Sub ι) (T : M.Sub κ) : T.rectProd S = (S.rectProd T).comap (selImpl K (Equiv.prodComm ι κ)) := by
  ext x
  rw [comapSubmoduleIff_2, iffAndCongrSwap, iffAndCongrSwap]
  exact And.comm

theorem singleIdentityIff_2 {S : M.Sub ι} {T : M.Sub κ} {B : M.Sub (ι × κ)} :
    T.rectProd S ≤ B.comap (selImpl K (Equiv.prodComm ι κ)) ↔ S.rectProd T ≤ B := by
  refine ⟨fun h x hx => ?_, fun h => (singleIdentityIdentity_9 S T).trans_le (monotoneSetoid _ h)⟩
  have := comapSubmoduleIff_2.1 (h (show x ∘ Prod.swap ∈ (T.rectProd S).1 from iffAndCongrSwap.2 (iffAndCongrSwap.1 hx).symm))
  exact this

omit [Fintype ι'] [Fintype κ'] in
theorem arithmeticActionIdentity_86 (t : Matrix ι' ι K) (t' : Matrix κ' κ K) (x : ι × κ → M.W) (k' : κ') :
    (fun i' => arithmeticAction M.W (t ⊗ₖ t') x (i', k')) = arithmeticAction M.W t (∑ k, t' k' k • fun i => x (i, k)) := by
  funext i'
  simp [arithmeticActionEqSum, Fintype.sum_prod_type, Finset.smul_sum, mul_smul]

omit [Fintype ι'] [Fintype κ'] in
theorem arithmeticActionIdentity_113 (t : Matrix ι' ι K) (t' : Matrix κ' κ K) (x : ι × κ → M.W) (i' : ι') :
    (fun k' => arithmeticAction M.W (t ⊗ₖ t') x (i', k')) = arithmeticAction M.W t' (∑ i, t i' i • fun k => x (i, k)) := by
  funext k'
  simp [arithmeticActionEqSum, Fintype.sum_prod_type, Finset.smul_sum, mul_smul, smul_comm (t _ _)]
  exact Finset.sum_comm

theorem matrixBound_47 (S : M.Sub ι) (T : M.Sub κ) (t : Matrix ι' ι K) (t' : Matrix κ' κ K) :
    (S.rectProd T).map (t ⊗ₖ t') ≤ (S.map t).rectProd (T.map t') := by
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨hc, hr⟩ := iffAndCongrSwap.1 hx
  refine iffAndCongrSwap.2 ⟨fun k' => ?_, fun i' => ?_⟩
  · rw [arithmeticActionIdentity_86]
    exact specIffTop.2 ⟨_, Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (hc k), rfl⟩
  · rw [arithmeticActionIdentity_113]
    exact specIffTop.2 ⟨_, Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hr i), rfl⟩

theorem comapSubmoduleLeSingleIdentity (S : M.Sub ι') (T : M.Sub κ') (t : Matrix ι' ι K) (t' : Matrix κ' κ K) :
    (S.comap t).rectProd (T.comap t') ≤ (S.rectProd T).comap (t ⊗ₖ t') :=
  comapSubmoduleIff.1 <| (matrixBound_47 _ _ t t').trans <|
    singleIdentityBound_3 ((galoisConnectionSub_2 t).l_u_le S) ((galoisConnectionSub_2 t').l_u_le T)

theorem comapSubmoduleIdentity_35 [DecidableEq κ] (S : M.Sub ι) (T : M.Sub κ) (t : Matrix ι' ι K) :
    S.rectProd T ⊓ comap (t ⊗ₖ (1 : Matrix κ κ K)) ⊥ = (S ⊓ comap t ⊥).rectProd T := by
  ext x
  have hcol : ∀ k, arithmeticAction M.W t (fun i => x (i, k)) = fun i' => arithmeticAction M.W (t ⊗ₖ (1 : Matrix κ κ K)) x (i', k) :=
    fun k => by simp [arithmeticActionIdentity_86, Matrix.one_apply]
  simp only [subMatrixEq, Submodule.mem_inf, iffAndCongrSwap, submoduleSystemIffArithmeticAction, subEqBot_3, Submodule.mem_bot, hcol,
    funext_iff, Prod.forall, Pi.zero_apply, forall_and]
  tauto

private theorem singleIdentityIdentity_15 [DecidableEq ι] (S : M.Sub ι) (T : M.Sub κ) (t : Matrix κ' κ K) :
    S.rectProd T ⊓ comap ((1 : Matrix ι ι K) ⊗ₖ t) ⊥ = S.rectProd (T ⊓ comap t ⊥) := by
  ext x
  have mulLeAdd : ∀ i, arithmeticAction M.W t (fun k => x (i, k)) = fun k' => arithmeticAction M.W ((1 : Matrix ι ι K) ⊗ₖ t) x (i, k') :=
    fun i => by simp [arithmeticActionIdentity_113, Matrix.one_apply]
  simp only [subMatrixEq, Submodule.mem_inf, iffAndCongrSwap, submoduleSystemIffArithmeticAction, subEqBot_3, Submodule.mem_bot, mulLeAdd,
    funext_iff, Prod.forall, Pi.zero_apply, forall_and]
  tauto

def SubSubmoduleSystemCondition (𝒰 𝒰' : Set (M.Sub Unit)) : Prop :=
  ∀ ⦃ι κ : Type⦄ [Fintype ι] [Fintype κ] (S : M.Sub ι) (T : M.Sub κ), SubmoduleSystem.GeneratedBy 𝒰 ι S → SubmoduleSystem.GeneratedBy 𝒰' κ T →
    rank (M := M) (S.rectProd T) = rank S * rank T

namespace SubSubmoduleSystemCondition
variable {𝒰 𝒰' : Set (M.Sub Unit)} (h : SubSubmoduleSystemCondition 𝒰 𝒰')
include h

theorem symm : SubSubmoduleSystemCondition 𝒰' 𝒰 := fun _ _ _ _ S T hS hT => by
  rw [singleIdentityIdentity_9 T S, comapSubmoduleSel, h T S hT hS, mul_comm]

theorem singleIdentityIdentity_7 [DecidableEq κ] {S : M.Sub ι} {T : M.Sub κ} (hS : SubmoduleSystem.GeneratedBy 𝒰 ι S) (hT : SubmoduleSystem.GeneratedBy 𝒰' κ T)
    (t : Matrix ι' ι K) : (S.rectProd T).map (t ⊗ₖ (1 : Matrix κ κ K)) = (S.map t).rectProd T := by
  refine aEqB_4 ((matrixBound_47 S T t 1).trans_eq (by simp)) ?_
  have e₁ := rank_eq_rank_map_add_rank_inf_ker (t ⊗ₖ (1 : Matrix κ κ K)) (S.rectProd T)
  rw [comapSubmoduleIdentity_35, h S T hS hT, h _ T (hS.inf ((SubmoduleSystem.GeneratedBy.bot ι').comap t)) hT] at e₁
  rw [h _ T (hS.map t) hT]
  linear_combination e₁ - rank T * rank_eq_rank_map_add_rank_inf_ker t S

theorem singleIdentityIdentity_6 [DecidableEq ι] {S : M.Sub ι} {T : M.Sub κ} (hS : SubmoduleSystem.GeneratedBy 𝒰 ι S) (hT : SubmoduleSystem.GeneratedBy 𝒰' κ T)
    (t : Matrix κ' κ K) : (S.rectProd T).map ((1 : Matrix ι ι K) ⊗ₖ t) = S.rectProd (T.map t) := by
  refine aEqB_4 ((matrixBound_47 S T 1 t).trans_eq (by simp)) ?_
  have e₁ := rank_eq_rank_map_add_rank_inf_ker ((1 : Matrix ι ι K) ⊗ₖ t) (S.rectProd T)
  rw [singleIdentityIdentity_15, h S T hS hT, h S _ hS (hT.inf ((SubmoduleSystem.GeneratedBy.bot κ').comap t))] at e₁
  rw [h S _ hS (hT.map t)]
  linear_combination e₁ - rank S * rank_eq_rank_map_add_rank_inf_ker t T

theorem singleIdentityIdentity_4 {S : M.Sub ι} {T : M.Sub κ} (hS : SubmoduleSystem.GeneratedBy 𝒰 ι S) (hT : SubmoduleSystem.GeneratedBy 𝒰' κ T) (t : Matrix ι' ι K)
    (t' : Matrix κ' κ K) : (S.rectProd T).map (t ⊗ₖ t') = (S.map t).rectProd (T.map t') := by
  classical
  rw [← Matrix.mul_one t, ← Matrix.one_mul t', Matrix.mul_kronecker_mul, ← hIdentity,
    h.singleIdentityIdentity_6 hS hT, h.singleIdentityIdentity_7 hS (hT.map t'), Matrix.mul_one, Matrix.one_mul]

theorem singleIdentityIdentity_12 {S S' : M.Sub ι} {T : M.Sub κ} (hS : SubmoduleSystem.GeneratedBy 𝒰 ι S) (hS' : SubmoduleSystem.GeneratedBy 𝒰 ι S')
    (hT : SubmoduleSystem.GeneratedBy 𝒰' κ T) : (S ⊔ S').rectProd T = S.rectProd T ⊔ S'.rectProd T := by
  refine (aEqB_4 (sup_le (singleIdentityBound_3 le_sup_left le_rfl) (singleIdentityBound_3 le_sup_right le_rfl)) ?_).symm
  have e₁ := rank_sup_add_rank_inf (S.rectProd T) (S'.rectProd T)
  rw [← singleIdentityIdentity_13, h S T hS hT, h S' T hS' hT, h _ T (hS.inf hS') hT] at e₁
  rw [h _ T (hS.sup hS') hT]
  linear_combination rank T * rank_sup_add_rank_inf S S' - e₁

theorem submoduleSystemLeSingleIdentity_2 {J : Type} [Fintype J] {S : J → M.Sub ι} {T : M.Sub κ} (hS : ∀ j, SubmoduleSystem.GeneratedBy 𝒰 ι (S j))
    (hT : SubmoduleSystem.GeneratedBy 𝒰' κ T) : SubmoduleSystem.Sub.rectProd (⨆ j, S j : M.Sub ι) T ≤ (⨆ j, (S j).rectProd T : M.Sub (ι × κ)) := by
  classical
  suffices ∀ s : Finset J, (s.sup S).rectProd T ≤ s.sup fun j => (S j).rectProd T by
    simpa only [Finset.sup_univ_eq_iSup] using this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp [subEqBot_14]
  | insert j s _ ih =>
    rw [Finset.sup_insert, Finset.sup_insert, h.singleIdentityIdentity_12 (hS j) (.subringMemSup s fun j _ => hS j) hT]
    exact sup_le_sup_left ih _

theorem submoduleSystemLeB {J J' : Type} [Fintype J] [Fintype J'] {S : J → M.Sub ι} {T : J' → M.Sub κ}
    (hS : ∀ j, SubmoduleSystem.GeneratedBy 𝒰 ι (S j)) (hT : ∀ j, SubmoduleSystem.GeneratedBy 𝒰' κ (T j)) {B : M.Sub (ι × κ)}
    (hB : ∀ j j', (S j).rectProd (T j') ≤ B) : SubmoduleSystem.Sub.rectProd (⨆ j, S j : M.Sub ι) (⨆ j, T j : M.Sub κ) ≤ B := by
  have hT' : SubmoduleSystem.GeneratedBy 𝒰' κ (⨆ j, T j : M.Sub κ) :=
    Finset.sup_univ_eq_iSup T ▸ .subringMemSup _ fun j _ => hT j
  refine (h.submoduleSystemLeSingleIdentity_2 hS hT').trans (iSup_le fun j => singleIdentityIff_2.1 ?_)
  exact (h.symm.submoduleSystemLeSingleIdentity_2 hT (hS j)).trans (iSup_le fun j' => singleIdentityIff_2.2 (hB j j'))
end SubSubmoduleSystemCondition

end KroneckerWordTheory
end BinaryForms
end ArithmeticProofFramework
