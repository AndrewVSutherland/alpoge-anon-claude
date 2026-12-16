module
public import P.Framework.DyadicCycleBound.EqualityGadgets.CondFail

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound.FailCompTheory
open Finset hPowIdentity_7 Classical
open MulUnusedSectionVarsTheory (zMod)
open W (F)
open Comp (CompCondition normedFieldEqNorm valuationLeOne kIdentity powStrictBound injectiveInProof sumIdentity)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

variable {H G Bl matrixInProof_2 L Y P : Type} [Fintype H] [Fintype G] [Fintype Bl] [Fintype matrixInProof_2] [Fintype L] [Fintype Y]
  [Fintype P] {κ : ℕ}

def evalEqZero_2 (fl : G → Equiv.Perm H) (v : H) (p : Bool × G) : H × G := (cond p.1 ((fl p.2)⁻¹ v) v, p.2)

structure MatrixSubmoduleGoodFailData (H G matrixInProof_2 L Y : Type) where
  TotalDegreeValuationSubringCondition_2 : ((dualNumber ⊕ matrixInProof_2) ⊕ H × L → F) → submoduleInProof_3
  artinLSeriesFilter : H → ((dualNumber ⊕ matrixInProof_2) ⊕ L ⊕ (Bool × G) × Y → F) → submoduleInProof_3
  good : ∀ c y, c fail ≠ 1 → TotalDegreeValuationSubringCondition_2 (Sum.elim c y) = 1

variable (T : MatrixSubmoduleGoodFailData H G matrixInProof_2 L Y) (fl : G → Equiv.Perm H)

def MatrixSubmoduleGoodFailData.detEqFromCols (c : dualNumber ⊕ matrixInProof_2 → F) (x : H × L → F) (u : (H × G) × Y → F) : submoduleInProof_3 :=
  T.TotalDegreeValuationSubringCondition_2 (Sum.elim c x) * ∏ v, T.artinLSeriesFilter v (Sum.elim c (Sum.elim (fun l => x (v, l)) fun p => u (evalEqZero_2 fl v p.1, p.2)))
def MatrixSubmoduleGoodFailData.inlGt (κ : ℕ) (s : addMonoidAlgebra) (X : Bl → H × L → F) : submoduleInProof_3 :=
  ∑ c : Bl → dualNumber ⊕ matrixInProof_2 → F, adjoinEqTop (ElimCondCardCondition κ s c) * ∏ b, ∑ u, T.detEqFromCols fl (c b) (X b) u

def MatrixSubmoduleGoodFailData.zMod_3 (c : Bl → dualNumber ⊕ matrixInProof_2 → F) (sl : Fin (2 * κ) → H × L → F) : submoduleInProof_3 :=
  ∑ y : Bl × H × L → F, adjoinEqTop ((∀ q : Bl × H × L, c q.1 fail ≠ 1 → y q = 0) ∧
    ∀ i : Fin (2 * κ), sl i = submoduleGtAct (fun b => c b fail = 1) (fun b p => y (b, p)) i) *
      ∏ b, T.TotalDegreeValuationSubringCondition_2 (Sum.elim (c b) fun p => y (b, p))

lemma MatrixSubmoduleGoodFailData.zMod_171 {c : Bl → dualNumber ⊕ matrixInProof_2 → F} (h : ElimCondCardCondition κ none c) (X : Bl → H × L → F) :
    T.zMod_3 (κ := κ) c (fun i => submoduleGtAct (fun b => c b fail = 1) X i) = ∏ b, T.TotalDegreeValuationSubringCondition_2 (Sum.elim (c b) (X b)) := by
  classical
  let _ : Val := Val.aevalEqZero_2
  have key : ∀ y : Bl × H × L → F, ((∀ q : Bl × H × L, c q.1 fail ≠ 1 → y q = 0) ∧
      ∀ i : Fin (2 * κ), submoduleGtAct (fun b => c b fail = 1) X i = submoduleGtAct (fun b => c b fail = 1) (fun b p => y (b, p)) i) ↔
      y = fun q => if c q.1 fail = 1 then X q.1 q.2 else 0 := by
    intro y
    constructor
    · rintro ⟨h0, hp⟩
      funext q
      obtain ⟨b, p⟩ := q
      by_cases hb : c b fail = 1
      · have hi := hp ⟨finrankLeMinpoly (fun b => c b fail = 1) b, (cardLtCardEquivFinLt (S := fun b => c b fail = 1) hb).trans_le (by convert h.failLeMul)⟩
        simp only [difPosDifNegEq (S := fun b => c b fail = 1) hb] at hi
        simp [hb, hi]
      · simp [hb, h0 (b, p) hb]
    · rintro rfl
      refine ⟨fun q hq => by simp [hq], fun i => funext fun p => ?_⟩
      rw [unfoldExtendIffEq, unfoldExtendIffEq]
      exact congrFun (unfoldExactsEq_2 fun j hj => by simp [hj]) _
  simp only [MatrixSubmoduleGoodFailData.zMod_3, key, sumIdentity_4]
  refine Finset.prod_congr rfl fun b _ => ?_
  by_cases hb : c b fail = 1
  · simp [hb]
  · rw [T.good _ _ hb, T.good _ _ hb]

abbrev MatrixSubmoduleSrcData (κ : ℕ) (H Bl matrixInProof_2 L P : Type) := Bl × (dualNumber ⊕ matrixInProof_2) ⊕ Fin (2 * κ) × H × L ↪ P

variable (e : MatrixSubmoduleSrcData κ H Bl matrixInProof_2 L P)
def MatrixSubmoduleGoodFailData.pNeNatDegree (Θ : P → F) : submoduleInProof_3 :=
  adjoinEqTop (∀ p, (¬ ∃ a, e a = p) → Θ p = 0) * (adjoinEqTop (ElimCondCardCondition κ none fun b k => Θ (e (.inl (b, k)))) *
    T.zMod_3 (fun b k => Θ (e (.inl (b, k)))) fun i p => Θ (e (.inr (i, p))))
def MatrixSubmoduleGoodFailData.existsIdealMvPolynomial (v : H) (Θ : P → F) (x : Bl → L → F) (w : Bl → (Bool × G) × Y → F) : submoduleInProof_3 :=
  adjoinEqTop (∀ i : Fin (2 * κ), (fun l => Θ (e (.inr (i, v, l)))) = submoduleGtAct (fun b => Θ (e (.inl (b, fail))) = 1) x i) *
    ∏ b, T.artinLSeriesFilter v (Sum.elim (fun k => Θ (e (.inl (b, k)))) (Sum.elim (x b) (w b)))

lemma MatrixSubmoduleGoodFailData.ring (X : Bl → H × L → F) :
    ∑ u : Bl → (H × G) × Y → F, ∑ Θ : P → F, T.pNeNatDegree e Θ *
      ∏ v, T.existsIdealMvPolynomial e v Θ (fun b l => X b (v, l)) (fun b p => u b (evalEqZero_2 fl v p.1, p.2)) = T.inlGt fl κ none X := by
  classical
  let _ : Val := Val.aevalEqZero_2
  let Ψ : (Bl → dualNumber ⊕ matrixInProof_2 → F) → (Fin (2 * κ) → H × L → F) → submoduleInProof_3 := fun c sl =>
    adjoinEqTop (sl = fun i : Fin (2 * κ) => submoduleGtAct (fun b => c b fail = 1) X i) * (adjoinEqTop (ElimCondCardCondition κ none c) * (T.zMod_3 c sl *
      ∏ b, ∑ w : (H × G) × Y → F, ∏ v,
        T.artinLSeriesFilter v (Sum.elim (c b) (Sum.elim (fun l => X b (v, l)) fun p => w (evalEqZero_2 fl v p.1, p.2)))))
  have hS : ∀ (S : Bl → Prop) (sl : Fin (2 * κ) → H × L → F),
      (∀ v : H, ∀ i : Fin (2 * κ), (fun l => sl i (v, l)) = submoduleGtAct S (fun b l => X b (v, l)) i) ↔
        sl = fun i : Fin (2 * κ) => submoduleGtAct S X i := by
    intro S sl
    simp only [funext_iff, unfoldExtendIffEq, Prod.forall]
    exact ⟨fun h i v l => h v i l, fun h v i l => h i v l⟩
  have hU : ∀ c : Bl → dualNumber ⊕ matrixInProof_2 → F, (∑ u : Bl → (H × G) × Y → F, ∏ v, ∏ b,
      T.artinLSeriesFilter v (Sum.elim (c b) (Sum.elim (fun l => X b (v, l)) fun p => u b (evalEqZero_2 fl v p.1, p.2)))) =
      ∏ b, ∑ w : (H × G) × Y → F, ∏ v,
        T.artinLSeriesFilter v (Sum.elim (c b) (Sum.elim (fun l => X b (v, l)) fun p => w (evalEqZero_2 fl v p.1, p.2))) := fun c =>
    (Finset.sum_congr rfl fun u _ => Finset.prod_comm).trans
      (sumIdentity_8 (X := fun _ : Bl => (H × G) × Y → F) fun b w => ∏ v,
        T.artinLSeriesFilter v (Sum.elim (c b) (Sum.elim (fun l => X b (v, l)) fun p => w (evalEqZero_2 fl v p.1, p.2))))
  have hA : ∀ Θ : P → F, ∑ u : Bl → (H × G) × Y → F, T.pNeNatDegree e Θ *
      ∏ v, T.existsIdealMvPolynomial e v Θ (fun b l => X b (v, l)) (fun b p => u b (evalEqZero_2 fl v p.1, p.2)) =
      adjoinEqTop (∀ p, (¬ ∃ a, e a = p) → Θ p = 0) *
        Ψ (fun b k => Θ (e (.inl (b, k)))) fun i p => Θ (e (.inr (i, p))) := by
    intro Θ
    rw [← Finset.mul_sum]
    simp only [MatrixSubmoduleGoodFailData.existsIdealMvPolynomial, Finset.prod_mul_distrib, prodIdentity]
    rw [← Finset.mul_sum, hU (fun b k => Θ (e (.inl (b, k)))),
      propextExactsEq (hS (fun b => Θ (e (.inl (b, fail))) = 1) fun i p => Θ (e (.inr (i, p))))]
    simp only [Ψ, MatrixSubmoduleGoodFailData.pNeNatDegree]
    ring
  have hD : ∀ c : Bl → dualNumber ⊕ matrixInProof_2 → F, ∑ sl, Ψ c sl = adjoinEqTop (ElimCondCardCondition κ none c) * ∏ b, ∑ u, T.detEqFromCols fl (c b) (X b) u := by
    intro c
    simp only [Ψ, sumIdentity_4]
    by_cases h : ElimCondCardCondition κ none c
    · rw [T.zMod_171 h X]
      congr 1
      simp only [MatrixSubmoduleGoodFailData.detEqFromCols, ← Finset.mul_sum, Finset.prod_mul_distrib]
    · rw [valueEqZero_9 h, zero_mul, zero_mul]
  rw [Finset.sum_comm]
  calc _ = ∑ Θ : P → F, adjoinEqTop (∀ p, (¬ ∃ a, e a = p) → Θ p = 0) *
        Ψ (fun b k => Θ (e (.inl (b, k)))) (fun i p => Θ (e (.inr (i, p)))) :=
        Finset.sum_congr rfl fun Θ _ => hA Θ
    _ = ∑ a : Bl × (dualNumber ⊕ matrixInProof_2) ⊕ Fin (2 * κ) × H × L → F,
        Ψ (fun b k => a (.inl (b, k))) (fun i p => a (.inr (i, p))) :=
        rangeIdentity_6 (0 : F) e e.injective fun a => Ψ (fun b k => a (.inl (b, k))) fun i p => a (.inr (i, p))
    _ = ∑ c' : Bl × (dualNumber ⊕ matrixInProof_2) → F, ∑ sl' : Fin (2 * κ) × H × L → F,
        Ψ (fun b k => c' (b, k)) (fun i p => sl' (i, p)) := inlEqSum _
    _ = ∑ c' : Bl × (dualNumber ⊕ matrixInProof_2) → F, ∑ sl, Ψ (fun b k => c' (b, k)) sl :=
        Finset.sum_congr rfl fun c' _ => sumIdentity_10 fun sl => Ψ (fun b k => c' (b, k)) sl
    _ = ∑ c, ∑ sl, Ψ c sl := sumIdentity_10 fun c => ∑ sl, Ψ c sl
    _ = T.inlGt fl κ none X := Finset.sum_congr rfl fun c _ => hD c

def submonoidMatrix (fl : G → Equiv.Perm H) : Prop := ∀ Q : H → Prop, (∀ v i, Q (fl i v) ↔ Q v) → ∀ v v', Q v → Q v'

lemma prodEqSum_5 {Z : Type} [Fintype Z] [Nonempty H] {fl : G → Equiv.Perm H} (h : submonoidMatrix fl) (i₀ : G) (f : H → Z → submoduleInProof_3) :
    ∑ θ : H × G → Z, ∏ v, (adjoinEqTop (∀ p, θ (evalEqZero_2 fl v p) = θ (evalEqZero_2 fl v (false, i₀))) * f v (θ (evalEqZero_2 fl v (false, i₀)))) =
      ∑ y, ∏ v, f v y := by
  classical
  obtain ⟨v₀⟩ := ‹Nonempty H›
  symm
  refine Fintype.sum_of_injective (fun y _ => y) (fun a b h => congrFun h (v₀, i₀)) _ _ ?_ ?_
  · intro θ hθ
    by_contra hNeInProof
    apply hθ
    have hvImpl : ∀ v p, θ (evalEqZero_2 fl v p) = θ (evalEqZero_2 fl v (false, i₀)) := fun v =>
      prodIdentityIndep (left_ne_zero_of_mul (Finset.prod_ne_zero_iff.1 hNeInProof v (Finset.mem_univ _)))
    have he : ∀ v i, θ (v, i) = θ (v, i₀) := fun v i => hvImpl v (false, i)
    have hq : ∀ v, θ (v, i₀) = θ (v₀, i₀) := by
      refine fun v => h (fun w => θ (w, i₀) = θ (v₀, i₀)) (fun v i => ?_) v₀ v rfl
      have h1 := hvImpl (fl i v) (true, i)
      simp only [evalEqZero_2, Bool.cond_true, Bool.cond_false, Equiv.Perm.inv_def, Equiv.symm_apply_apply] at h1
      rw [← h1, he v i]
    refine ⟨θ (v₀, i₀), funext fun q => ?_⟩
    obtain ⟨v, i⟩ := q
    rw [he v i, hq v]
  · intro y
    simp [oneIdentity_2]

end
end ArithmeticProofFramework.DyadicCycleBound.FailCompTheory
