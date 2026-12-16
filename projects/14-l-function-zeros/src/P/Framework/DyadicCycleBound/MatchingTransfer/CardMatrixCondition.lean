module

public import P.Framework.DyadicCycleBound.MatchingTransfer.Transfer
import P.Framework.DyadicCycleBound.MatchingTransfer.RangeInclusionGt
import P.Framework.DyadicCycleBound.MatchingTransfer.RangeRenamingElimCondition
import P.Framework.DyadicCycleBound.MatchingTransfer.FilterLeDist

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
variable [Val]

abbrev submoduleInProof_16 (J submoduleSubmonoidEnd : Type) (x w : ℕ) := J × ((Bool ⊕ submoduleSubmonoidEnd) ⊕ addSubgroupInProof x w) ⊕ Bool × J × addSubgroupInProof x w

def CardMatrixCondition (D i : ℕ) (p : AddMonoidAlgebraData) (x w s C : ℕ) : Prop :=
  ∀ (J submoduleSubmonoidEnd : Type) [Fintype J] [Fintype submoduleSubmonoidEnd] (N k τ : ℕ),
  card J ≤ N → N ≤ 2 ^ k → card submoduleSubmonoidEnd ≤ τ → 2 * k ≤ τ → C * (τ + 1) ≤ w →
  ∃ (A₁ A₂ J' dualNumber matrixInProof_2 : Type) (_ : Fintype A₁) (_ : Fintype A₂) (_ : Fintype J') (_ : Fintype dualNumber)
    (_ : Fintype matrixInProof_2)
    (F₁ : (submoduleInProof_16 J submoduleSubmonoidEnd x w → F) → (A₁ → F) → submoduleInProof_3) (IsOpenIsConnectedCondition : ((submoduleInProof_16 J submoduleSubmonoidEnd x w ⊕ A₁) ⊕ A₂ → F) → submoduleInProof_3)
    (r : ((submoduleInProof_16 J submoduleSubmonoidEnd x w ⊕ A₁) ⊕ A₂ → F) → J' × ((Bool ⊕ Fin (τ + C)) ⊕ Fin w) → F)
    (f₁ : Bool → dualNumber → A₁) (f₂ : Bool → dualNumber → A₂) (nm : ((submoduleInProof_16 J submoduleSubmonoidEnd x w ⊕ A₁) ⊕ A₂ → F) → matrixInProof_2 → F),
    card A₁ + card A₂ ≤ C * N * w ∧ card J' ≤ 100 * (x + 2) ^ 2 * N ∧
    card dualNumber ≤ C * N ∧ card matrixInProof_2 ≤ C * N * (τ + 1) ∧
    submoduleInProof_14 (C * N * (s + w)) IsOpenIsConnectedCondition ∧ (∀ z, CoeffSupportCondition i (i + 2) (IsOpenIsConnectedCondition z) ∧ idealEqLog D (IsOpenIsConnectedCondition z) ≤ 2 ^ (C * N * (s + w))) ∧
    (∀ j, CompCondition (r · j)) ∧
    FilterExpCondition_2 D i p N (C * N * w) (fun z : submoduleInProof_16 J submoduleSubmonoidEnd x w → F => PrImpl (fun j => z (.inl j)) *
      adjoinEqTop (∀ j, z (.inr (false, j)) = z (.inr (true, j)))) F₁
      (fun _ a c => wt fun j => a (f₁ c j)) ∧
    FilterExpCondition_2 D (i + 1) p (C * N) (C * N * (s + w)) (fun z : (submoduleInProof_16 J submoduleSubmonoidEnd x w → F) × (A₁ → F) => F₁ z.1 z.2)
      (fun z a => IsOpenIsConnectedCondition (Sum.elim (Sum.elim z.1 z.2) a) * PrImpl (r (Sum.elim (Sum.elim z.1 z.2) a)))
      (fun _ a c => wt fun j => a (f₂ c j)) ∧
    (∀ z z', nm z = nm z' → (∀ j, r z (j, .inl (.inl true)) = r z' (j, .inl (.inl true))) ∧
      ∀ c j, z (.inl (.inr (f₁ c j))) = z' (.inl (.inr (f₁ c j))) ∧
        z (.inr (f₂ c j)) = z' (.inr (f₂ c j))) ∧
    ∀ ν, ∃ b : Bool → ℝ, (∀ h, CutOutInWeightImpl (Sum.elim (fun _ => false) fun q : Bool × J × addSubgroupInProof x w => q.1 == h)
        (b h)
        fun z : submoduleInProof_16 J submoduleSubmonoidEnd x w → F => ∑ a₁, ∑ a₂, adjoinEqTop (nm (Sum.elim (Sum.elim z a₁) a₂) = ν) *
          (IsOpenIsConnectedCondition (Sum.elim (Sum.elim z a₁) a₂) * PrImpl (r (Sum.elim (Sum.elim z a₁) a₂)))) ∧
      ∀ z, nm z = ν → IsOpenIsConnectedCondition z * PrImpl (r z) ≠ 0 → b false + b true ≤ 2 * (card J * (x * w)) + 9 * N * w -
        wt (fun j => r z (j, .inl (.inl true))) * w / 4 + 2 * (x + 2) * w *
          ∑ c, (wt (fun j => z (.inl (.inr (f₁ c j)))) + wt fun j => z (.inr (f₂ c j)) : ℕ)

open CompValTheory in
theorem existsVal (x C₁ : ℕ) : ∃ C, ∀ (V : Val) (D i : ℕ) (p : AddMonoidAlgebraData) (w s : ℕ), AddSubgroupSubmoduleCondition_3 D i p x w s →
    (∀ x' ≤ x + 1, FlipClosedCondition D (i + 1) p (x + 1) x' w s (2 * (x + 2)) C₁) → CardMatrixCondition D i p x w s C := by
  refine ⟨2000 * (x + 2) ^ 2 * (C₁ + 1),
    fun V D i p w s hR hT J submoduleSubmonoidEnd _ _ N k τ hJImpl integerInProof_15 hAevalGt_2 hAevalDistinct_4 hw => ?_⟩
  have hcomapImpl : 3 * x + 8 + C₁ ≤ 2000 * (x + 2) ^ 2 * (C₁ + 1) := by
    nlinarith [Nat.zero_le (x ^ 2 * C₁), Nat.zero_le (x * C₁)]
  have submoduleMatrix_8 : 100 * (x + 2) ^ 2 ≤ 2000 * (x + 2) ^ 2 * (C₁ + 1) := by
    nlinarith [Nat.zero_le ((x + 2) ^ 2 * C₁)]
  set C := 2000 * (x + 2) ^ 2 * (C₁ + 1)
  have hC3 : 5 * (x + 2) ≤ C := by nlinarith [addLePow_25 (x := x)]
  have hw2Impl : C + τ ≤ w := by nlinarith [Nat.le_mul_of_pos_left τ (show 0 < C by omega)]
  have pointsInProof_16 : 3 * x + 7 ≤ w := by omega
  obtain ⟨A, hPCImpl, hA, h0, h1, h2, h3⟩ := hR
  choose IsOpenIsConnectedCondition hpc heightLeFinrank hc using fun κ : Fin (x + 2) => hT κ (Nat.le_of_lt_succ κ.2) J submoduleSubmonoidEnd N k τ hJImpl integerInProof_15
    hAevalGt_2 hAevalDistinct_4 ((Nat.mul_le_mul_right (τ + 1) (by omega : C₁ ≤ C)).trans hw)
  have argumentInProof_3 : RangeRenamingCutOutInWeightCondition IsOpenIsConnectedCondition (N * w / (2 * (x + 2)) : ℝ) := fun κ c v α =>
    ((hc κ c v).2.2.2 α).mono (by push_cast [mvPolynomialInProof_4]; linarith)
  obtain ⟨etaleLam⟩ : Nonempty (submoduleSubmonoidEnd ↪ Fin (τ + C₁)) :=
    Function.Embedding.nonempty_of_card_le (by simp; omega)
  obtain ⟨em⟩ : Nonempty (intermediateFieldMatrix x ↪ Fin w) := Function.Embedding.nonempty_of_card_le (by simp; omega)
  obtain ⟨e⟩ : Nonempty ((Option (dEqAdd x) ⊕ intermediateFieldInProof_6 x) ⊕ Fin (τ + C₁) ↪ Fin (τ + C)) :=
    Function.Embedding.nonempty_of_card_le (by simp; omega)
  refine ⟨submoduleMatrix_10 J x w, submoduleMatrix_4 J _ x w, idealInProof_4 J x, dualNumber J x, matrixInProof_2 J submoduleSubmonoidEnd x, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, hcoordEachInl A, pImpl A IsOpenIsConnectedCondition, rangeInclusion etaleLam em e, (.inr <| Prod.mk · ·),
    (.inr <| Prod.mk · ·), fun z q => z (matrixAddSubgroup_2 q), (cardLePow_25 hJImpl pointsInProof_16 (by omega)).trans (by gcongr),
    cardLePow_26 hJImpl, (cardLeAdd_7 hJImpl).trans (by gcongr), (cardLePow_23 hJImpl hAevalGt_2).trans (by gcongr),
    submoduleInProof_27 (submoduleCard_9 hPCImpl hpc) (cardLePow hJImpl pointsInProof_16), fun z => (addLeCard_9 hA heightLeFinrank z).imp_right
      (·.trans (pow_le_pow_right₀ one_le_two (filterLeDist_2 hJImpl).1)),
    rangeInclusionGt etaleLam em e, (inlGt_3 h0 h1 h2).mono hJImpl (Nat.zero_le _), (elimGt_18 IsOpenIsConnectedCondition etaleLam em e h1 hA
      fun κ c v => (hc κ c v).1).mono (by rw [cardEqAdd_4]; nlinarith) (filterLeDist_2 hJImpl).2,
    rangeInclusionEqInl etaleLam em e, fun ν => ⟨_,
      fun h => elimGt_20 IsOpenIsConnectedCondition etaleLam em e h0 h1 h3 argumentInProof_3 (fun κ c v => (hc κ c v).2.2.1) ν h,
      fun z hz hNeInProof => ?_⟩⟩
  subst hz
  have hb := cardBound_101 etaleLam em e h1 (fun κ c v => (hc κ c v).2.1) hJImpl hNeInProof
  rw [Fintype.sum_bool] at hb
  exact (add_comm _ _).trans_le hb

end
end ArithmeticProofFramework.DyadicCycleBound
