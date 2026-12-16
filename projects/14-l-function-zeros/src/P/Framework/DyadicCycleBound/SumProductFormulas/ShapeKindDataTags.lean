module
public import P.Framework.DyadicCycleBound.SumProductFormulas.SrcIsLeft
public import P.Framework.DyadicCycleBound.SumProductFormulas.DifferentialEqAevalAeval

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

lemma sumIdentity_362 {Y B : Type} [Fintype Y] [Fintype B] (s : Y → B) (r : B → Y) (h : ∀ y, r (s y) = y) (f : Y → submoduleInProof_3) :
    ∑ b, adjoinEqTop (b = s (r b)) * f (r b) = ∑ y, f y := by
  symm
  refine Fintype.sum_of_injective s (fun a b e => by simpa [h] using congrArg r e) _ _ (fun b hb => ?_) (fun y => ?_)
  · rw [valueEqZero_9 (fun e => hb ⟨_, e.symm⟩), zero_mul]
  · rw [h, oneIdentity_2 rfl, one_mul]

namespace ShapeKindData
variable {𝓛 : MatrixSubmoduleSrcData} {p : ShapeKindData 𝓛} {w : zMod 𝓛.T × (𝓛.matrixSubmodule ⊕ Fin 𝓛.matrixInProof_10) → submoduleInProof_6 (𝓛.l + 1)}

lemma submoduleEqInr (s : F) (γ : 𝓛.subalgebraInProof_8) (sg : 𝓛.subringMvPolynomial) :
    p.submoduleInProof_164 s γ (fun g k => w (g, .inl k.1) (Fin.cons s k.2)) sg = adjoinEqTop (sg = p.matrixEqAeval_2 w s) *
      adjoinEqTop (∀ g j r, γ g (.inr (.inl r, Fin.cons s j)) = p.matrixSubmodule_8 w (Fin.cons s j) (g, .inr r)) := by
  rw [mulIdentity_11]; apply propextExactsEq
  simp only [funext_iff, matrixEqAeval_2, matrixSubmodule_8, Prod.forall]
  exact ⟨fun h => ⟨fun g a b j => (h g j).1 a b, fun g j r => (h g j).2 r⟩,
    fun h g j => ⟨fun a b => h.1 g a b j, fun r => h.2 g j r⟩⟩

def tags (β : zMod 𝓛.T → 𝓛.matrixSubmodule_4 × zMod (𝓛.l + 1) → F) (t : zMod 𝓛.T × Fin 𝓛.SubmoduleMatrixCondition) : submoduleInProof_6 (𝓛.l + 1) :=
  fun j => β t.1 (.inr (.inl t.2), j)

lemma tagsIdentity (κ : zMod 𝓛.T → Fin 𝓛.k₀ → F) (β : zMod 𝓛.T → 𝓛.matrixSubmodule_4 × zMod (𝓛.l + 1) → F) :
    p.submoduleInProof_168 (fun g => Sum.elim (κ g) (β g)) (fun a => w (a.1, .inr a.2)) *
      (adjoinEqTop (∀ g j r, β g (.inl r, Fin.cons 0 j) = p.matrixSubmodule_8 w (Fin.cons 0 j) (g, .inr r)) *
        adjoinEqTop (∀ g j r, β g (.inl r, Fin.cons 1 j) = p.matrixSubmodule_8 w (Fin.cons 1 j) (g, .inr r))) =
    adjoinEqTop (β = p.limUnderAtTop w (tags β)) * adjoinEqTop (∀ t, p.matrixSubmoduleSubmodule (t.1, .inr (.inl (t.2, false))) = none → tags β t = 0) := by
  simp only [submoduleInProof_168, mulIdentity_11]
  apply propextExactsEq
  constructor
  · rintro ⟨hb, h0, h1⟩
    refine ⟨funext fun g => funext fun ⟨k, j⟩ => ?_, fun t ht => funext fun j => (hb t.1 j).1 t.2 ht⟩
    rcases k with r | r | a
    · show β g (.inl r, j) = p.matrixSubmodule_8 w j (g, .inr r)
      rw [← Fin.cons_self_tail j]
      rcases @aIdentity_3 Val.aevalEqZero_2 (j 0) with h | h <;> rw [h]
      exacts [h0 _ _ _, h1 _ _ _]
    · rfl
    · exact (hb g j).2 a
  · rintro ⟨hβ, ht⟩
    refine ⟨fun g j => ⟨fun r hr => congrFun (ht (g, r) hr) j, fun a => ?_⟩, fun g j r => ?_, fun g j r => ?_⟩ <;>
      exact (congrFun (congrFun hβ g) _).trans rfl

lemma submoduleEqProd_2 (hp : p.SubringLamCondition) (hψ : p.InjCenterInvariantInjectiveIsLeft) (E : (𝓛.submoduleInProof_38 → F) → submoduleInProof_3) {y : zMod 𝓛.T × Fin 𝓛.SubmoduleMatrixCondition → submoduleInProof_6 (𝓛.l + 1)}
    {γ : 𝓛.subalgebraInProof_8} (hγ : ∀ g k, γ g (.inr k) = p.limUnderAtTop w y g k) :
    ∏ c, 𝓛.oneLeValuation (submoduleInProof_98 E) (p.comapIffValuation c (γ, (𝓛.toFunSuccAbove c (p.matrixEqAeval_2 w 0)).1, (𝓛.toFunSuccAbove c (p.matrixEqAeval_2 w 1)).1)) =
      ∏ j, E (p.subInProof w y j) := by
  simp only [submoduleSrcGt hp hψ hγ, submoduleInProof_98]
  rw [Fintype.prod_prod_type]; simp only [Fintype.prod_prod_type]
  exact Finset.prod_comm

lemma submoduleGtElim_3 (hp : p.SubringLamCondition) (hψ : p.InjCenterInvariantInjectiveIsLeft) (E : (𝓛.submoduleInProof_38 → F) → submoduleInProof_3) (κ : zMod 𝓛.T → Fin 𝓛.k₀ → F) :
    ∑ β : zMod 𝓛.T → 𝓛.matrixSubmodule_4 × zMod (𝓛.l + 1) → F, ∑ sg : Fin (𝓛.H + 2) → 𝓛.subringMvPolynomial,
      p.submoduleInProof_168 (fun g => Sum.elim (κ g) (β g)) (fun a => w (a.1, .inr a.2)) *
        p.submoduleInProof_164 0 (fun g => Sum.elim (κ g) (β g)) (fun g k => w (g, .inl k.1) (Fin.cons 0 k.2)) (sg 0) *
        p.submoduleInProof_164 1 (fun g => Sum.elim (κ g) (β g)) (fun g k => w (g, .inl k.1) (Fin.cons 1 k.2)) (sg (.last _)) *
        ∏ c : Fin (𝓛.H + 1), 𝓛.oneLeValuation (submoduleInProof_98 E) (p.comapIffValuation c (fun g => Sum.elim (κ g) (β g),
            (𝓛.toFunSuccAbove c (sg c.castSucc)).1, (𝓛.toFunSuccAbove c (sg c.succ)).1)) *
          adjoinEqTop ((𝓛.toFunSuccAbove c (sg c.castSucc)).2 = (𝓛.toFunSuccAbove c (sg c.succ)).2) = p.val E w := by
  change _ = ∑ y, adjoinEqTop (∀ t, p.matrixSubmoduleSubmodule (t.1, .inr (.inl (t.2, false))) = none → y t = 0) * ∏ j, E (p.subInProof w y j)
  rw [← sumIdentity_362 (p.limUnderAtTop w) tags (fun y => rfl)
    (fun y => adjoinEqTop (∀ t, p.matrixSubmoduleSubmodule (t.1, .inr (.inl (t.2, false))) = none → y t = 0) * ∏ j, E (p.subInProof w y j))]
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [← mul_assoc, ← tagsIdentity κ β]
  trans ∑ sg : Fin (𝓛.H + 2) → 𝓛.subringMvPolynomial, (p.submoduleInProof_168 (fun g => Sum.elim (κ g) (β g)) (fun a => w (a.1, .inr a.2)) *
      (adjoinEqTop (∀ g j r, β g (.inl r, Fin.cons 0 j) = p.matrixSubmodule_8 w (Fin.cons 0 j) (g, .inr r)) *
        adjoinEqTop (∀ g j r, β g (.inl r, Fin.cons 1 j) = p.matrixSubmodule_8 w (Fin.cons 1 j) (g, .inr r)))) *
      (adjoinEqTop (sg 0 = p.matrixEqAeval_2 w 0) * adjoinEqTop (sg (.last _) = p.matrixEqAeval_2 w 1) *
        ∏ c : Fin (𝓛.H + 1), 𝓛.oneLeValuation (submoduleInProof_98 E) (p.comapIffValuation c (fun g => Sum.elim (κ g) (β g),
            (𝓛.toFunSuccAbove c (sg c.castSucc)).1, (𝓛.toFunSuccAbove c (sg c.succ)).1)) *
          adjoinEqTop ((𝓛.toFunSuccAbove c (sg c.castSucc)).2 = (𝓛.toFunSuccAbove c (sg c.succ)).2))
  · refine Finset.sum_congr rfl fun sg _ => ?_
    rw [submoduleEqInr, submoduleEqInr]; simp only [Sum.elim_inr]; ring
  rw [← Finset.mul_sum, 𝓛.lastEqProd (p.matrixEqAeval_2 w 0) (p.matrixEqAeval_2 w 1)
    (fun c o o' => 𝓛.oneLeValuation (submoduleInProof_98 E) (p.comapIffValuation c (fun g => Sum.elim (κ g) (β g), o, o'))), tagsIdentity κ β]
  by_cases h : β = p.limUnderAtTop w (tags β)
  · rw [submoduleEqProd_2 hp hψ E (fun g k => congrFun (congrFun h g) k)]
  · rw [valueEqZero_9 h]; ring
end ShapeKindData

end
end ArithmeticProofFramework.DyadicCycleBound
