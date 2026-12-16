module

public import P.Framework.DyadicCycleBound.MatchingTransfer.HcoordEach
import P.Framework.DyadicCycleBound.MatchingTransfer.SlotsIdle

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound.CompValTheory
open Finset hPowIdentity_7 Classical
open W (F)
open Comp (CompCondition)
open Fintype (card)
set_option linter.unusedSectionVars false
noncomputable section
variable [Val]

variable {x w D i s u m : ℕ} {p : AddMonoidAlgebraData} {J submoduleSubmonoidEnd T : Type} [Fintype J] [Fintype submoduleSubmonoidEnd] [Fintype T]
  (A : matrixAddSubgroup x w) (IsOpenIsConnectedCondition : addSubgroupSubmodule J submoduleSubmonoidEnd T x w) (etaleLam : submoduleSubmonoidEnd ↪ T) (em : intermediateFieldMatrix x ↪ Fin w) (c : J → Bool ⊕ submoduleSubmonoidEnd → F)
  (y : J → addSubgroupInProof x w → F) (t : J → Bool × addSubgroupInProof x w → F)

def polynomialInProof_2 (u : J → matrixInProof_45 x w → F) (σ : J → submoduleInProof_7 x w → F) : submoduleInProof_3 := ∏ j, existsMatrixTrace A (c j) (u j) (σ j) (y j) (t j)
def InjInjectiveCatData (u : J → matrixInProof_45 x w → F) (σ : J → submoduleInProof_7 x w → F) (Y : intermediateFieldInProof_6 x → submoduleInProof_75 J T x w → F) : submoduleInProof_3 :=
  polynomialInProof_2 A c y t u σ * ∏ κ, algebraicIndependentEqZero IsOpenIsConnectedCondition c (fun j k => u j (.inl k)) σ κ (Y κ)
def IsLeftCondition (u : J → matrixInProof_45 x w → F) (Y : intermediateFieldInProof_6 x → submoduleInProof_75 J T x w → F) : submoduleInProof_3 :=
  (∏ o, PrImpl (finiteDimensionalNeIsIntegral etaleLam em c u o)) * ∏ κ, PrImpl (Y κ)
def RangeRenamingAddSubgroupCondition (D i : ℕ) (p : AddMonoidAlgebraData) (u m : ℕ) : Prop := ∀ (κ : Fin (x + 2)) (c : J × (Bool ⊕ submoduleSubmonoidEnd) → F),
  rangeRenaming (fun j k => c (j, k)) → FilterExpCondition_2 D i p u m
    (fun z : J × addSubgroupInProof κ w → F =>
      adjoinEqTop (∀ a b, InlInrCondition (fun j k => c (j, k)) a b → ∀ k, z (a, k) = z (b, k)))
    (fun z y => IsOpenIsConnectedCondition κ (Sum.elim (Sum.elim c z) y) * PrImpl y) fun _ y => traceLePow_2 y

variable {A c y t}
lemma valueEqZero_219 (h1 : ElimCondition A) {u σ} (h : polynomialInProof_2 A c y t u σ ≠ 0) (j : J) :
    ActInrCondition (c j (.inl true)) (fun k => u j (.inl k)) ∧
    (∀ r i, u j (.inl (.inl r)) = 0 → u j (.inr (r, i)) = 0) ∧
    ∀ h c i, u j (.inl (.inr (h, c))) = 0 → σ j (h, ⟨c, i⟩) = 0 :=
  valueEqZero_7 h1 fun e => h (prod_eq_zero (mem_univ j) e)

lemma etaleLamEqRangeRenaming (h1 : ElimCondition A) (u σ Y) : InjInjectiveCatData A IsOpenIsConnectedCondition c y t u σ Y * IsLeftCondition etaleLam em c u Y =
    adjoinEqTop (rangeRenaming c ∧ ∀ j, u j = u (fderivIdentityInl c j)) * polynomialInProof_2 A c y t u σ *
      ∏ κ, algebraicIndependentEqZero IsOpenIsConnectedCondition c (fun j k => u j (.inl k)) σ κ (Y κ) * PrImpl (Y κ) := by
  by_cases h : polynomialInProof_2 A c y t u σ = 0
  · simp [InjInjectiveCatData, h]
  rw [InjInjectiveCatData, IsLeftCondition, etaleLamEqRangeRenaming_2 etaleLam em fun j => ⟨(valueEqZero_219 h1 h j).1, (valueEqZero_219 h1 h j).2.1⟩,
    prod_mul_distrib]
  ring

lemma mulLeR_3 {a : submoduleInProof_3} {r : ℝ} (h : idealEqLog D a ≤ r) (q : Prop) : idealEqLog D (a * adjoinEqTop q) ≤ r := by
  rw [mul_comm]
  exact HeightTransferImpl.mulBoundInProof_38.trans h
lemma prodLeCard_2 {I : Type} [Fintype I] {f : I → submoduleInProof_3} {n : ℕ} (h : ∀ j, idealEqLog D (f j) ≤ 2 ^ n) :
    idealEqLog D (∏ j, f j) ≤ 2 ^ (card I * n) :=
  HeightTransferImpl.prodLeCard_2 h

lemma polynomialLeCard_4 (hA : ∀ b y, CoeffSupportCondition i (i + 1) (A b y) ∧ idealEqLog D (A b y) ≤ 2 ^ (2 * s)) (u σ) :
    CoeffSupportCondition i (i + 1) (polynomialInProof_2 A c y t u σ) ∧ idealEqLog D (polynomialInProof_2 A c y t u σ) ≤ 2 ^ (card J * (2 * s)) := by
  have h j : CoeffSupportCondition i (i + 1) (existsMatrixTrace A (c j) (u j) (σ j) (y j) (t j)) ∧
      idealEqLog D (existsMatrixTrace A (c j) (u j) (σ j) (y j) (t j)) ≤ 2 ^ (2 * s) := by
    unfold existsMatrixTrace submoduleInProof_94
    split_ifs
    · exact hA _ _
    · exact ⟨(hA _ _).1.mul (SignTypeExactsCondition.adjoinEqTop _).epImpl, mulLeR_3 (hA _ _).2 _⟩
    · rw [mulIdentity_11]
      exact ⟨(SignTypeExactsCondition.adjoinEqTop _).epImpl, (oneBound_3 _).trans (one_le_pow₀ one_le_two)⟩
  exact ⟨CoeffSupportCondition.inlMemInr fun j _ => (h j).1, prodLeCard_2 fun j => (h j).2⟩

lemma rangeRenamingGt (h1 : ElimCondition A) (hA : ∀ b y, CoeffSupportCondition i (i + 1) (A b y) ∧ idealEqLog D (A b y) ≤ 2 ^ (2 * s))
    (h3 : RangeRenamingAddSubgroupCondition IsOpenIsConnectedCondition D (i + 1) p u m) (U : J → matrixInProof_45 x w → F) (σ : J → submoduleInProof_7 x w → F) :
    FilterExpCondition_2 D (i + 1) p (card (intermediateFieldInProof_6 x) * u) (card J * (2 * s) + card (intermediateFieldInProof_6 x) * m)
      (fun _ : Unit => adjoinEqTop (rangeRenaming c ∧ ∀ j, U j = U (fderivIdentityInl c j)) * polynomialInProof_2 A c y t U σ *
        adjoinEqTop (∀ j, σ j = σ (fderivIdentityInl c j)))
      (fun _ (Y : intermediateFieldInProof_6 x → submoduleInProof_75 J T x w → F) => adjoinEqTop (rangeRenaming c ∧ ∀ j, U j = U (fderivIdentityInl c j)) * polynomialInProof_2 A c y t U σ *
        ∏ κ, algebraicIndependentEqZero IsOpenIsConnectedCondition c (fun j k => U j (.inl k)) σ κ (Y κ) * PrImpl (Y κ))
      fun _ Y b => ∑ κ, traceLePow_2 (Y κ) b := by
  by_cases h0 : adjoinEqTop (rangeRenaming c ∧ ∀ j, U j = U (fderivIdentityInl c j)) * polynomialInProof_2 A c y t U σ = 0
  · exact constAevalIff (fun _ => by rw [h0, zero_mul]) fun _ _ => by rw [h0, zero_mul]
  have hvImpl := prodIdentityIndep (left_ne_zero_of_mul h0)
  have hi := fderivIdentity_4 c hvImpl.1
  have z := valueEqZero_219 h1 (right_ne_zero_of_mul h0)
  have e j : (fun k => U j (.inl k)) = fun k => U (fderivIdentityInl c j) (.inl k) := by rw [hvImpl.2 j]
  rw [propextExactsEq (intermediateFieldIff_2 hi (fun j => (z j).1) (fun j => (z j).2.2) e), ← prodIdentity]
  exact addGtMul_2 (FilterExpCondition_2.inlMemInr fun κ : intermediateFieldInProof_6 x => constAevalIffGt (h3 κ.2 _ (iffRangeRenamingMatrix (L := Unit) hi
      (fun j => (z j).1) e κ).1) fun q => σ q.1 (κ.1, ⟨κ.2, q.2⟩)) _
    (fun _ => (SignTypeExactsCondition.adjoinEqTop _).epImpl.mul ((polynomialLeCard_4 hA U σ).1.mono (Nat.zero_le _) le_rfl))
    fun _ => HeightTransferImpl.mulBoundInProof_38.trans (polynomialLeCard_4 hA U σ).2

lemma cardGtSum (h1 : ElimCondition A) (hA : ∀ b y, CoeffSupportCondition i (i + 1) (A b y) ∧ idealEqLog D (A b y) ≤ 2 ^ (2 * s))
    (h3 : RangeRenamingAddSubgroupCondition IsOpenIsConnectedCondition D (i + 1) p u m) (v : J → matrixInProof_45 x w ⊕ submoduleInProof_7 x w → F) :
    FilterExpCondition_2 D (i + 1) p (card (intermediateFieldInProof_6 x) * u) (card J * (2 * s) + card (intermediateFieldInProof_6 x) * m)
      (fun _ : Unit => hcoordEach A c y t v)
      (fun _ Y => InjInjectiveCatData A IsOpenIsConnectedCondition c y t (fun j k => v j (.inl k)) (fun j k => v j (.inr k)) Y *
        IsLeftCondition etaleLam em c (fun j k => v j (.inl k)) Y) fun _ Y b => ∑ κ, traceLePow_2 (Y κ) b := by
  refine (rangeRenamingGt IsOpenIsConnectedCondition h1 hA h3 (fun j k => v j (.inl k)) fun j k => v j (.inr k)).congr
    (fun _ => ?_) fun _ _ => sum_congr rfl fun Y _ => congrArg _ (etaleLamEqRangeRenaming IsOpenIsConnectedCondition etaleLam em h1 _ _ Y)
  simp only [hcoordEach, polynomialInProof_2, ← mulIdentity_11, funext_iff, Sum.forall, forall_and]
  ring

end
end ArithmeticProofFramework.DyadicCycleBound.CompValTheory
