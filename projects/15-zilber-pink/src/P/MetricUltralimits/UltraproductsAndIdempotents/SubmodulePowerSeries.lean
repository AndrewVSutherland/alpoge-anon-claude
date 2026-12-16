module

public import P.MetricUltralimits.UltraproductsAndIdempotents.FoundationsLemmas
import P.Framework.ArakelovDegreeBounds.FiltrationHeights.Matrix2

@[expose] public section

open scoped BigOperators
noncomputable section
namespace ArithmeticProofFramework.PrimePowerModules.WittCellGeometry.EvalApplyInjectiveMapQTheory
open FiniteMassSubmoduleSystem SubmoduleSystem Matrix
variable {K : Type} [Field K] {ι : Type} [Fintype ι]

structure OrthonormalCondition (b : Submodule K (ι → K)) {r : ℕ} (t : Matrix ι (Fin r) K)
    (s : Matrix (Fin r) ι K) : Prop where
  left_inv : s * t = 1
  wMembership_3 : ∀ j, (fun i => t i j) ∈ b
  fix : ∀ v ∈ b, t *ᵥ s *ᵥ v = v

theorem existsMatrixFinrank_2 (b : Submodule K (ι → K)) :
    ∃ (t : Matrix ι (Fin (Module.finrank K b)) K)
      (s : Matrix (Fin (Module.finrank K b)) ι K), OrthonormalCondition b t s := by
  classical
  let T := b.subtype ∘ₗ (Module.finBasis K b).equivFun.symm.toLinearMap
  obtain ⟨S, hS⟩ := T.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 (b.injective_subtype.comp (LinearEquiv.injective _)))
  refine ⟨T.toMatrix', S.toMatrix', ⟨?_, fun j => ?_, fun v hvImpl => ?_⟩⟩
  · rw [← LinearMap.toMatrix'_comp, hS, LinearMap.toMatrix'_id]
  · simp only [LinearMap.toMatrix'_apply]
    exact ((Module.finBasis K b).equivFun.symm _).2
  · obtain ⟨c, rfl⟩ : ∃ c, T c = v :=
      ⟨(Module.finBasis K b).equivFun ⟨v, hvImpl⟩, by simp [T]⟩
    rw [LinearMap.toMatrix'_mulVec, LinearMap.toMatrix'_mulVec, ← LinearMap.comp_apply S, hS]
    rfl

section Action
variable {W : Type} [AddCommGroup W] [Module K W] {κ : Type}

theorem arithmeticActionIdentity_27 (t : Matrix κ ι K) (v : ι → K) (w : W) :
    arithmeticAction W t (fun i => v i • w) = fun k => (t *ᵥ v) k • w := by
  funext k; simp [arithmeticActionEqSum, mulVec, dotProduct, Finset.sum_smul, mul_smul]

theorem arithmeticActionIdentity_85 (l : Module.Dual K W) (t : Matrix κ ι K) (x : ι → W) :
    (fun k => l (arithmeticAction W t x k)) = t *ᵥ fun i => l (x i) := by
  funext k; simp [arithmeticActionEqSum, mulVec, dotProduct]
end Action

variable {M : FiniteMassSubmoduleSystem.{0} K} {b : Submodule K (ι → K)} {r : ℕ} {t : Matrix ι (Fin r) K}
  {s : Matrix (Fin r) ι K}

abbrev submodulePowerSeries (b : Submodule K (ι → K)) (U : M.Sub Unit) : Submodule K (ι → M.toSubmoduleSystem.W) :=
  Submodule.span K
    {x | ∃ v ∈ b, ∃ w : M.toSubmoduleSystem.W, (fun _ : Unit => w) ∈ U.1 ∧ x = fun i => v i • w}

theorem OrthonormalCondition.leAntisymmSubmoduleEq (h : OrthonormalCondition b t s) (U : M.Sub Unit) :
    ((U.pow (Fin r)).map t).1 = submodulePowerSeries b U := by
  refine le_antisymm ?_ (Submodule.span_le.2 ?_)
  · rintro _ ⟨y, hy, rfl⟩
    rw [show arithmeticAction _ t y = ∑ j, fun i => t i j • y j by funext; simp [arithmeticActionEqSum]]
    exact sum_mem fun j _ =>
      Submodule.subset_span ⟨_, h.wMembership_3 j, y j, Sub.aevalMemSubmodule_3.1 hy j, rfl⟩
  · rintro _ ⟨v, hvImpl, w, hw, rfl⟩
    exact ⟨fun j => (s *ᵥ v) j • w, Sub.aevalMemSubmodule_3.2 fun j => U.1.smul_mem _ hw,
      by rw [arithmeticActionIdentity_27, h.fix v hvImpl]⟩

theorem OrthonormalCondition.subEqMul_2 (h : OrthonormalCondition b t s) (U : M.Sub Unit) :
    FiniteMassSubmoduleSystem.rank ((U.pow (Fin r)).map t : M.Sub ι) = r * FiniteMassSubmoduleSystem.rank U := by
  have hk : SubmoduleSystem.Sub.comap t (⊥ : M.Sub ι) = ⊥ := bot_unique fun x hx => by
    rw [Sub.subEqBot_3, Submodule.mem_bot, ← arithmeticActionEqEval (R := K) x, ← h.left_inv, arithmeticActionIdentity,
      (Submodule.mem_bot K).1 hx, map_zero]
  have e := rank_eq_rank_map_add_rank_inf_ker t (U.pow (Fin r))
  rw [hk, inf_bot_eq, FiniteMassSubmoduleSystem.rank_bot, add_zero, subEqCard_2, Fintype.card_fin] at e
  exact e.symm

theorem dualIff_2 {U : M.Sub Unit} {x : ι → M.toSubmoduleSystem.W} :
    x ∈ submodulePowerSeries b U ↔
      x ∈ (U.pow ι).1 ∧ ∀ l : Module.Dual K M.toSubmoduleSystem.W, (fun i => l (x i)) ∈ b := by
  obtain ⟨t, s, h⟩ := existsMatrixFinrank_2 b
  rw [← h.leAntisymmSubmoduleEq U]
  constructor
  · rintro ⟨y, hy, rfl⟩
    refine ⟨Sub.arithmeticActionSumMemLe t U ⟨y, hy, rfl⟩, fun l => ?_⟩
    rw [arithmeticActionIdentity_85, show t *ᵥ _ = ∑ j, (l (y j)) • fun i => t i j by
      funext; simp [mulVec, dotProduct, mul_comm]]
    exact b.sum_mem fun j _ => b.smul_mem _ (h.wMembership_3 j)
  · rintro ⟨hx, hl⟩
    refine ⟨arithmeticAction _ s x, Sub.arithmeticActionSumMemLe s U ⟨x, hx, rfl⟩, funext fun i => ?_⟩
    refine Module.eval_apply_injective K (LinearMap.ext fun l => ?_)
    have e := congrFun (arithmeticActionIdentity_85 l t (arithmeticAction _ s x)) i
    simp only [Module.Dual.eval_apply] at e ⊢
    rw [e, arithmeticActionIdentity_85, h.fix _ (hl l)]

end ArithmeticProofFramework.PrimePowerModules.WittCellGeometry.EvalApplyInjectiveMapQTheory
