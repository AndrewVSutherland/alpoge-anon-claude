module

public import P.Framework.DyadicCycleBound.SumProductFormulas.CenterInvariant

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

namespace MatrixSubmoduleSrcData
variable (𝓛 : MatrixSubmoduleSrcData)

def differentialEqAevalAeval (A B : 𝓛.subringMvPolynomial) (t : Fin (𝓛.H + 2)) : 𝓛.subringMvPolynomial :=
  fun g p => if p.1.1.val < t.val then B g p else A g p

lemma iffExistsSuccAboveEqSuccAbove (c : Fin (𝓛.H + 1)) (s s' : 𝓛.subringMvPolynomial) :
    (𝓛.toFunSuccAbove c s).2 = (𝓛.toFunSuccAbove c s').2 ↔ ∀ g p, p.1.1 ≠ c → s g p = s' g p := by
  simp only [toFunSuccAbove, Equiv.coe_fn_mk]
  constructor
  · rintro h g ⟨⟨d, q⟩, j⟩ hd
    obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hd
    exact congrFun (congrFun h g) (k, q, j)
  · intro h
    funext g ⟨k, q, j⟩
    exact h g _ (Fin.succAbove_ne c k)

lemma lastIff (A B : 𝓛.subringMvPolynomial) (sg : Fin (𝓛.H + 2) → 𝓛.subringMvPolynomial) :
    ((sg 0 = A ∧ sg (.last _) = B) ∧
      ∀ c : Fin (𝓛.H + 1), (𝓛.toFunSuccAbove c (sg c.castSucc)).2 = (𝓛.toFunSuccAbove c (sg c.succ)).2) ↔
    sg = 𝓛.differentialEqAevalAeval A B := by
  constructor
  · rintro ⟨⟨h0, hl⟩, hf⟩
    have hf' := fun c => (𝓛.iffExistsSuccAboveEqSuccAbove c _ _).1 (hf c)
    funext t g p
    have hA : ∀ t : Fin (𝓛.H + 2), t.val ≤ p.1.1.val → sg t g p = A g p := by
      intro t
      induction t using Fin.induction with
      | zero => intro _; rw [h0]
      | succ c ih =>
        intro ht
        have hc : p.1.1 ≠ c := by intro e; rw [e] at ht; simp at ht
        rw [← hf' c g p hc]; exact ih (by simp at ht ⊢; omega)
    have hB : ∀ t : Fin (𝓛.H + 2), p.1.1.val < t.val → sg t g p = B g p := by
      intro t
      induction t using Fin.reverseInduction with
      | last => intro _; rw [hl]
      | cast c ih =>
        intro ht
        have hc : p.1.1 ≠ c := by intro e; rw [e] at ht; simp at ht
        rw [hf' c g p hc]; exact ih (by simp at ht ⊢; omega)
    simp only [differentialEqAevalAeval]
    split_ifs with ht
    exacts [hB t ht, hA t (not_lt.1 ht)]
  · rintro rfl
    refine ⟨⟨?_, ?_⟩, fun c => (𝓛.iffExistsSuccAboveEqSuccAbove c _ _).2 fun g p hp => ?_⟩
    · funext g p; simp [differentialEqAevalAeval]
    · funext g p; exact if_pos p.1.1.isLt
    · have := Fin.val_ne_of_ne hp
      simp only [differentialEqAevalAeval, Fin.coe_castSucc, Fin.val_succ]
      split_ifs <;> first | rfl | omega

lemma lastEqProd (A B : 𝓛.subringMvPolynomial) (G : Fin (𝓛.H + 1) → 𝓛.subalgebraMatrixSubmodule → 𝓛.subalgebraMatrixSubmodule → submoduleInProof_3) :
    ∑ sg : Fin (𝓛.H + 2) → 𝓛.subringMvPolynomial, adjoinEqTop (sg 0 = A) * adjoinEqTop (sg (.last _) = B) *
      ∏ c : Fin (𝓛.H + 1), G c (𝓛.toFunSuccAbove c (sg c.castSucc)).1 (𝓛.toFunSuccAbove c (sg c.succ)).1 *
        adjoinEqTop ((𝓛.toFunSuccAbove c (sg c.castSucc)).2 = (𝓛.toFunSuccAbove c (sg c.succ)).2) =
      ∏ c, G c (𝓛.toFunSuccAbove c A).1 (𝓛.toFunSuccAbove c B).1 := by
  conv_lhs => enter [2, sg]; rw [prod_mul_distrib, prodIdentity, ← mul_assoc, mul_right_comm,
    mulIdentity_11, mulIdentity_11, propextExactsEq (𝓛.lastIff A B sg)]
  rw [sumIdentity_4]
  refine prod_congr rfl fun c _ => congrArg₂ (G c) ?_ ?_ <;> funext g p <;> simp [toFunSuccAbove, differentialEqAevalAeval]
end MatrixSubmoduleSrcData

end
end ArithmeticProofFramework.DyadicCycleBound
