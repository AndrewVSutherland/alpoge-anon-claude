module

public import P.Framework.DyadicCycleBound.MatchingTransfer.InlInr

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound.CompValTheory
open Finset hPowIdentity_7 Classical
open W (F)
open Comp (CompCondition)
open Fintype (card)
set_option linter.unusedSectionVars false
noncomputable section
variable [Val]

variable {x w D i s s' : ℕ} {J submoduleSubmonoidEnd T T' ι : Type} [Fintype J] [Fintype submoduleSubmonoidEnd] [Fintype T] [Fintype T']
  {A : matrixAddSubgroup x w} {IsOpenIsConnectedCondition : addSubgroupSubmodule J submoduleSubmonoidEnd T x w} (etaleLam : submoduleSubmonoidEnd ↪ T) (em : intermediateFieldMatrix x ↪ Fin w)
  (e : (Option (dEqAdd x) ⊕ intermediateFieldInProof_6 x) ⊕ T ↪ T')

lemma submoduleGt_85 (r : Bool × addSubgroupInProof x w → ι) : submoduleInProof_14 (x * w) fun z : ι → F => submoduleInProof_94 fun q => z (r q) :=
  (submoduleGt fun k => submoduleGt_2 (CompCondition.existsArithmeticAbelianHeights (r (false, k))) (CompCondition.existsArithmeticAbelianHeights (r (true, k))) (CompCondition.existsArithmeticAbelianHeights (r (false, k)))
    fun a b _ => a = b).mono (by simp) fun _ => rfl

lemma submoduleCard_16 (hA : ∀ b, submoduleInProof_14 s (A b)) (c : Bool ⊕ submoduleSubmonoidEnd → ι) (u : matrixInProof_45 x w → ι) (σ : submoduleInProof_7 x w → ι)
    (y : addSubgroupInProof x w → ι) (t : Bool × addSubgroupInProof x w → ι) :
    submoduleInProof_14 (200 * (s + x * w + card (matrixInProof_45 x w) + card (submoduleInProof_7 x w))) fun z : ι → F =>
      existsMatrixTrace A (fun k => z (c k)) (fun k => z (u k)) (fun k => z (σ k)) (fun k => z (y k))
        fun k => z (t k) := by
  have h0 {Q : Type} [Fintype Q] (f : Q → ι) : submoduleInProof_14 (card Q) fun z => adjoinEqTop (∀ q, z (f q) = 0) :=
    (submoduleGt fun q => submoduleGt_2 (CompCondition.existsArithmeticAbelianHeights (f q)) (CompCondition.existsArithmeticAbelianHeights (f q)) (CompCondition.existsArithmeticAbelianHeights (f q))
      fun a _ _ => a = 0).mono (by simp) fun _ => rfl
  have hB (b) : submoduleInProof_14 s fun z => A b (Sum.elim (fun k => z (u k))
      (Sum.elim (Sum.elim (fun k => z (y k)) fun k => z (σ k)) fun k => z (t k))) :=
    (hA b).comp (by rintro (_ | (_ | _) | _) <;> exact CompCondition.existsArithmeticAbelianHeights _)
  refine (submoduleIdentity_8 (CompCondition.existsArithmeticAbelianHeights (c (.inl true))) (submoduleIdentity_8 (CompCondition.existsArithmeticAbelianHeights (c (.inl false))) (hB false)
    ((hB true).mul (submoduleGt_85 t))) (((h0 u).depGt (h0 σ)).mul (submoduleGt_85 t))).mono (by omega) fun z => ?_
  simp only [existsMatrixTrace, funext_iff, Pi.zero_apply]

lemma submoduleGt_92 {Q : Type} [Fintype Q] (f : Q → ι) {g : (ι → F) → Q → F}
    (h : ∀ q, (∀ z, g z q = 0) ∨ ∃ a b, ∀ z, g z q = z a * z b) :
    submoduleInProof_14 (card Q) fun z => adjoinEqTop ((fun q => z (f q)) = g z) :=
  (submoduleGt (p := fun q z => z (f q) = g z q) fun q => (h q).elim
    (fun h => (submoduleGt_2 (CompCondition.existsArithmeticAbelianHeights (f q)) (CompCondition.existsArithmeticAbelianHeights (f q)) (CompCondition.existsArithmeticAbelianHeights (f q)) fun a _ _ => a = 0).mono
      le_rfl fun z => by rw [h z])
    fun ⟨a, b, h⟩ => (submoduleGt_2 (CompCondition.existsArithmeticAbelianHeights (f q)) (CompCondition.existsArithmeticAbelianHeights a) (CompCondition.existsArithmeticAbelianHeights b) fun p r t => p = r * t).mono
      le_rfl fun z => by rw [h z]).mono (by simp) fun _ => propextExactsEq funext_iff.symm

lemma submoduleCard_9 (hA : ∀ b, submoduleInProof_14 s (A b)) (hL : ∀ κ, submoduleInProof_14 s' (IsOpenIsConnectedCondition κ)) :
    submoduleInProof_14 (card (Bool × dualNumber J x) + (card (Bool × dualNumber J x) +
      (card J * (200 * (s + x * w + card (matrixInProof_45 x w) + card (submoduleInProof_7 x w))) + card (intermediateFieldInProof_6 x) * s')))
      (pImpl A IsOpenIsConnectedCondition) := by
  refine submoduleInProof_40 ((submoduleGt_92 (fun q => .inr (.inr q)) ?_).mul
    ((submoduleGt_92 (fun q => .inl (.inr (.inr q))) ?_).mul ((submoduleGtProd fun j => submoduleCard_16 hA _ _ _ _ _).mul
      (submoduleGtProd fun κ => (hL κ.2).comp ?_)))) fun z => rfl
  all_goals first
    | rintro ⟨_, _ | _⟩ <;> first | exact .inl fun _ => rfl | exact .inr ⟨_, _, fun _ => rfl⟩
    | rintro ((⟨_, (_ | _) | _⟩ | _) | _) <;> exact CompCondition.existsArithmeticAbelianHeights _

lemma addLeCard_9 (hA : ∀ b y, CoeffSupportCondition i (i + 1) (A b y) ∧ idealEqLog D (A b y) ≤ 2 ^ (2 * s))
    (hL : ∀ κ y, CoeffSupportCondition (i + 1) (i + 1 + 1) (IsOpenIsConnectedCondition κ y) ∧ idealEqLog D (IsOpenIsConnectedCondition κ y) ≤ 2 ^ s')
    (z : addSubgroupInProof_5 J submoduleSubmonoidEnd T x w → F) :
    CoeffSupportCondition i (i + 2) (pImpl A IsOpenIsConnectedCondition z) ∧ idealEqLog D (pImpl A IsOpenIsConnectedCondition z) ≤ 2 ^ (card J * (2 * s) + card (intermediateFieldInProof_6 x) * s') := by
  have e (p) (a : submoduleInProof_3) : idealEqLog D (adjoinEqTop p * a) ≤ idealEqLog D a :=
    mulLeCard.trans (mul_le_of_le_one_left (valueNonneg ..) (oneBound_3 p))
  unfold pImpl InjInjectiveCatData submoduleInProof_165
  constructor
  · refine (SignTypeExactsCondition.adjoinEqTop _).epImpl.mul ((SignTypeExactsCondition.adjoinEqTop _).epImpl.mul (CoeffSupportCondition.mul ?_ ?_))
    · exact (polynomialLeCard_4 hA _ _).1.mono le_rfl (by omega)
    · exact CoeffSupportCondition.inlMemInr fun κ _ => (hL κ.2 _).1.mono (by omega) (by omega)
  · refine (e _ _).trans ((e _ _).trans (mulLeCard.trans ?_))
    rw [pow_add]
    refine mul_le_mul (polynomialLeCard_4 hA _ _).2 ?_ (valueNonneg ..) (by positivity)
    exact prodLeCard_2 fun κ => (hL κ.2 _).2

lemma rangeInclusionGt (q : idealInProof_4 J x × ((Bool ⊕ T') ⊕ Fin w)) :
    CompCondition fun z : addSubgroupInProof_5 J submoduleSubmonoidEnd T x w → F => rangeInclusion etaleLam em e z q := by
  have : Nonempty (addSubgroupInProof_5 J submoduleSubmonoidEnd T x w) := ⟨.inl (.inl (.inl (q.1.elim (·.2) (·.2.1), .inl (.inl true))))⟩
  refine detBoundGt e _ (fun p => ?_) q
  rcases p with ⟨⟨_ | _, _⟩ | _, ((_ | _) | _) | _⟩ <;>
    first | exact CompCondition.existsArithmeticAbelianHeights _ | exact CompCondition.diteTrueDiteFalseGt (fun _ => CompCondition.existsArithmeticAbelianHeights _) fun _ => CompCondition.const _

end
end ArithmeticProofFramework.DyadicCycleBound.CompValTheory
