module
public import P.Framework.DyadicCycleBound.SumProductFormulas.CenterInvariant
public import P.Framework.DyadicCycleBound.SumProductFormulas.StarCastGtConditionMono
public import P.Framework.DyadicCycleBound.SumProductFormulas.AlgebraMapIdentity

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound
open Finset hPowIdentity_7 Classical
open MulUnusedSectionVarsTheory (zMod)
open W (F)
open Comp (CompCondition normedFieldEqNorm valuationLeOne kIdentity powStrictBound injectiveInProof sumIdentity)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

lemma StarCastGtCondition.elim [Val] {ι κ I : Type} {T s α : ℕ} [Fintype κ] {Φ : I → (zMod T → ι ⊕ κ → F) → submoduleInProof_3}
    {Ψ : I → (zMod T → ι → F) → submoduleInProof_3} (h : StarCastGtCondition s α Φ) (G : I → (zMod T → ι → F) → zMod T → κ → F)
    (e : ∀ i x b, Φ i (fun g => Sum.elim (x g) (b g)) = adjoinEqTop (b = G i x) * Ψ i x) : StarCastGtCondition (card κ + s) α Ψ :=
  h.mprInProof.mono le_rfl le_rfl fun i x => by simp only [e]; exact sumIdentity_4 (G i x) fun _ => Ψ i x

namespace AtTopCondition
variable (𝓛 : MatrixSubmoduleSrcData)

abbrev EvalBallCondition := (𝓛.matrixSubmodule ⊕ Fin 𝓛.matrixInProof_10) × zMod (𝓛.l + 1)
abbrev matrixSubmoduleZMod := Fin 𝓛.k₀ ⊕ 𝓛.matrixSubmodule_4 × zMod (𝓛.l + 1)
abbrev matrixSubmoduleZMod_3 := Fin (𝓛.H + 1 + 1) × 𝓛.matrixSubmodule × zMod 𝓛.l
abbrev Ci := Fin (𝓛.H + 1) × 𝓛.Cc ⊕ 𝓛.matrixSubmodule × Fin 𝓛.b ⊕ Fin 𝓛.SubmoduleMatrixCondition
abbrev subringInProof_9 := (EvalBallCondition 𝓛 ⊕ matrixSubmoduleZMod 𝓛 ⊕ matrixSubmoduleZMod_3 𝓛) ⊕ Ci 𝓛

variable {𝓛}

def submoduleCard_2 (p : ShapeKindData 𝓛) (g : zMod 𝓛.T) : Ci 𝓛 → F :=
  Sum.elim (fun k => p.valuationBound_20 k.1 g k.2) (Sum.elim (fun k => p.centerInvariant (g, k.1) k.2)
    fun r => adjoinEqTop (p.matrixSubmoduleSubmodule (g, .inr (.inl (r, false))) ≠ none))
def inlCons (s : F) (w : zMod 𝓛.T → EvalBallCondition 𝓛 → F) : 𝓛.subringMvPolynomial := fun g k => w g (.inl k.1, Fin.cons s k.2)
def submoduleInProof_297 (w : zMod 𝓛.T → EvalBallCondition 𝓛 → F) (a : zMod 𝓛.T × Fin 𝓛.matrixInProof_10) : submoduleInProof_6 (𝓛.l + 1) := fun j => w a.1 (.inr a.2, j)
def intermediateFieldIdentity (u : zMod 𝓛.T → matrixSubmoduleZMod_3 𝓛 → F) (e : Fin (𝓛.H + 1 + 1)) : 𝓛.subringMvPolynomial := fun g k => u g (e, k)
def argInl (p : ShapeKindData 𝓛) (w : zMod 𝓛.T → EvalBallCondition 𝓛 → F) (γ : 𝓛.subalgebraInProof_8) (u : zMod 𝓛.T → matrixSubmoduleZMod_3 𝓛 → F) (g : zMod 𝓛.T) : subringInProof_9 𝓛 → F :=
  Sum.elim (Sum.elim (w g) (Sum.elim (γ g) (u g))) (submoduleCard_2 p g)

def matrixSubmoduleSubring (s : F) (e : Fin (𝓛.H + 1 + 1)) : 𝓛.matrixSubmodule × Fin 𝓛.b ⊕ (𝓛.matrixSubmodule ⊕ 𝓛.matrixSubmodule ⊕ Fin 𝓛.ratFuncSubmodule) × zMod 𝓛.l → subringInProof_9 𝓛 :=
  Sum.elim (fun k => .inr (.inr (.inl k))) fun k => .inl (k.1.elim (fun q => .inl (.inl q, Fin.cons s k.2))
    (Sum.elim (fun q => .inr (.inr (e, q, k.2))) fun r => .inr (.inl (.inr (.inl r, Fin.cons s k.2)))))

lemma argInlEqSubmodule [V : Val] {c : ℕ} (hn : 𝓛.MatrixSubmoduleSubmoduleCondition_2 c) (hb : 𝓛.H + 1 ≤ 2 ^ 𝓛.b) (s : F) (e : Fin (𝓛.H + 1 + 1)) :
    ∃ Θ : (zMod 𝓛.T → subringInProof_9 𝓛 → F) → submoduleInProof_3, subalgebraInProof_7 (c * card 𝓛.matrixSubmodule * (2 ^ 𝓛.l + (𝓛.T + 1) ^ 4)) Θ ∧
      ∀ p : ShapeKindData 𝓛, p.SubringLamCondition → ∀ w γ u, Θ (argInl p w γ u) = p.submoduleInProof_164 s γ (inlCons s w) (intermediateFieldIdentity u e) := by
  obtain ⟨Θ, hΘ, hvImpl⟩ := hn (zMod 𝓛.l)
  refine ⟨fun x => Θ fun g k => x g (matrixSubmoduleSubring s e k), submoduleArg (subalgebraInProof_7.lift (by let _ : Val := Val.aevalEqZero_2; exact argRelGt hΘ fun k => CompCondition.existsArithmeticAbelianHeights (matrixSubmoduleSubring s e k)))
    (by simp) fun x => rfl, fun p ok w γ u => ?_⟩
  have hk : (fun (o : zMod 𝓛.T × 𝓛.matrixSubmodule) t => argInl p w γ u o.1 (matrixSubmoduleSubring s e (.inl (o.2, t)))) = p.centerInvariant := rfl
  have hk' (o : zMod 𝓛.T × 𝓛.matrixSubmodule) : (fun t => argInl p w γ u o.1 (matrixSubmoduleSubring s e (.inl (o.2, t)))) = p.centerInvariant o := rfl
  show Θ (fun g k => argInl p w γ u g (matrixSubmoduleSubring s e k)) = _
  rw [hvImpl _ (fun c' => by simp only [hk']; exact ShapeKindData.matrixSubmoduleLePow hb ok c') (fun o => by rw [hk']; exact ShapeKindData.centerInvariantLtAdd hb ok o)]
  rw [hk]
  refine propextExactsEq (forall_congr' fun g => ?_)
  simp only [Sum.forall, forall_and]
  exact and_congr forall_comm forall_comm

lemma submoduleIdentity_80 [V : Val] : ∃ Θ : (zMod 𝓛.T → subringInProof_9 𝓛 → F) → submoduleInProof_3, subalgebraInProof_7 (2 ^ (𝓛.l + 1) * (𝓛.SubmoduleMatrixCondition + 𝓛.matrixInProof_10)) Θ ∧
    ∀ (p : ShapeKindData 𝓛) w γ u, Θ (argInl p w γ u) = p.submoduleInProof_168 γ (submoduleInProof_297 w) := by
  let P : zMod (𝓛.l + 1) × (Fin 𝓛.SubmoduleMatrixCondition ⊕ Fin 𝓛.matrixInProof_10) → (subringInProof_9 𝓛 → F) → Prop := fun j y => j.2.elim
    (fun r => y (.inr (.inr (.inr r))) ≠ 1 → y (.inl (.inr (.inl (.inr (.inr (.inl r), j.1))))) = 0)
    fun a => y (.inl (.inr (.inl (.inr (.inr (.inr a), j.1))))) = y (.inl (.inl (.inr a, j.1)))
  have hP : submoduleInProof_14 (2 ^ (𝓛.l + 1) * (𝓛.SubmoduleMatrixCondition + 𝓛.matrixInProof_10)) fun y => adjoinEqTop (∀ j, P j y) := by
    refine submoduleInProof_27 (submoduleGt (s := 1) fun j => ?_) (by simp)
    rcases j with ⟨j, r | a⟩
    · exact submoduleGt_2 (CompCondition.existsArithmeticAbelianHeights _) (CompCondition.existsArithmeticAbelianHeights _) (CompCondition.existsArithmeticAbelianHeights (Sum.inr (Sum.inr (Sum.inr r)))) fun a b _ => a ≠ 1 → b = 0
    · exact submoduleGt_2 (CompCondition.existsArithmeticAbelianHeights _) (CompCondition.existsArithmeticAbelianHeights _) (CompCondition.existsArithmeticAbelianHeights (Sum.inl (Sum.inl (Sum.inr a, j)))) fun a b _ => a = b
  refine ⟨fun x => ∏ g, adjoinEqTop (∀ j, P j (x g)),
    submoduleArg (prodGt_3 (submoduleGt_5 hP fun i => ((0 : zMod 𝓛.T), i))) le_rfl fun x => by simp only [add_zero], ?_⟩
  intro p w γ u
  have h1 (q : Prop) : (adjoinEqTop q : F) ≠ 1 ↔ ¬ q := by by_cases hq : q <;> simp [oneIdentity_2, valueEqZero_9, hq]
  dsimp only
  rw [prodIdentity]
  refine propextExactsEq (forall_congr' fun g => ?_)
  simp only [Prod.forall, Sum.forall, P, argInl, submoduleCard_2, submoduleInProof_297, Sum.elim_inl, Sum.elim_inr, h1, ne_eq, not_not, forall_and]

def submonoidEndSubring (c : Fin (𝓛.H + 1)) : 𝓛.submonoidEnd_2 ⊕ Bool × 𝓛.subalgebraValuationSubring → subringInProof_9 𝓛 :=
  Sum.elim (Sum.elim (fun k => .inr (.inl (c, k))) (Sum.elim (fun k => .inl (.inr (.inl (.inr k))))
      fun k => .inl (.inr (.inr (cond k.1 c.succ c.castSucc, (c, k.2.1), k.2.2)))))
    fun k => .inl (.inr (.inr (cond k.1 c.succ c.castSucc, (c.succAbove k.2.1, k.2.2.1), k.2.2.2)))

lemma argInlEqCastSucc (p : ShapeKindData 𝓛) (w γ u) (c : Fin (𝓛.H + 1)) : (fun g i => argInl p w γ u g (submonoidEndSubring c i)) =
    algebraicIndependentAlgebraic (p.comapIffValuation c (γ, (𝓛.toFunSuccAbove c (intermediateFieldIdentity u c.castSucc)).1, (𝓛.toFunSuccAbove c (intermediateFieldIdentity u c.succ)).1))
      (𝓛.toFunSuccAbove c (intermediateFieldIdentity u c.castSucc)).2 (𝓛.toFunSuccAbove c (intermediateFieldIdentity u c.succ)).2 := by
  funext g i
  rcases i with (k | k | ⟨_ | _, k⟩) | ⟨_ | _, k⟩ <;> rfl

end AtTopCondition

end
end ArithmeticProofFramework.DyadicCycleBound
