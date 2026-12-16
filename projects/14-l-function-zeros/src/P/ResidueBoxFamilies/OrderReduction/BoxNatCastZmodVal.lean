module

public import P.ResidueBoxFamilies.OrderReduction.BoxValCastOfLt
import P.GaloisReductionEstimates.PrimeDigitCones.LocLocGt

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.BoxShearEstimates

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations

open Classical

def o₁ (sc : UltrafilterTendstoAtTopRepData) : ℝ := ResidueFamilyEstimates.oneInProof sc 5

variable {σ : Type} [Fintype σ] [DecidableEq σ]

def ofApply (h η : ℝ) (P : σ → MatrixInProof) : σ → ℕ → ℝ → ℝ≥0 := fun α => (P α).of_applyInProof h η

def matrixInProof_194 (θ : ℝ≥0) (P : σ → MatrixInProof) : σ → MatrixInProof := fun α j k => P α j k - θ

def matrixInProof_131 (θ : ℝ≥0) (P : σ → MatrixInProof) : σ → MatrixInProof := fun α j k => min (P α j k) θ

def matrixInProof_119 (c : ℝ≥0) (P : σ → MatrixInProof) : σ → MatrixInProof := fun α j k => c * P α j k

def AevalCondition_5 (P : σ → MatrixInProof) (α : σ) : Prop := ∀ j k, P α j k = 0

def aevalCondition_3 (P : σ → MatrixInProof) (q q₂ : σ → ℕ) : σ → ℕ := fun α => if AevalCondition_5 P α then q₂ α else q α

def boxInProof_24 (P : σ → MatrixInProof) {q q₂ : σ → ℕ} (V : Box (aevalCondition_3 P q q₂) × Box q) : Box q := fun α =>
  if AevalCondition_5 P α then V.2 α else ((V.1 α).val : ZMod (q α))

namespace IcoSubsetIcoTsubAddMinTheory

theorem cardCongrSubtypeEquiv {A B C : Type} [Fintype A] [Fintype B] [Fintype C] (e : A ≃ B) {f : B → C}
    (hf : SubmoduleCondition_3 f) : SubmoduleCondition_3 fun a => f (e a) := by
  intro c
  rw [Nat.card_congr (e.subtypeEquiv (p := fun a => f (e a) = c) (q := fun b => f b = c) fun _ => Iff.rfl),
    Fintype.card_congr e]
  exact hf c

theorem cardCongrEquivGt {A B C : Type} [Fintype A] [Fintype B] [Fintype C] {f : A → B} {h : B → C}
    (hh : Function.Bijective h) (hf : SubmoduleCondition_3 f) : SubmoduleCondition_3 fun a => h (f a) := by
  intro c
  obtain ⟨b, rfl⟩ := hh.2 c
  rw [Nat.card_congr (Equiv.subtypeEquivRight fun a => hh.1.eq_iff), ← Fintype.card_of_bijective hh]
  exact hf b

def zModAevalCondition (P : σ → MatrixInProof) (q q₂ : σ → ℕ) (α : σ) : ZMod (aevalCondition_3 P q q₂ α) × ZMod (q α) → ZMod (q α) :=
  fun differentiableOnIdentity => if AevalCondition_5 P α then differentiableOnIdentity.2 else ((differentiableOnIdentity.1.val : ℕ) : ZMod (q α))

theorem aevalConditionIfPos (P : σ → MatrixInProof) (q q₂ : σ → ℕ) [∀ α, NeZero (q α)] [∀ α, NeZero (q₂ α)]
    [∀ α, NeZero (aevalCondition_3 P q q₂ α)] (α : σ) : SubmoduleCondition_3 (zModAevalCondition P q q₂ α) := by
  by_cases h : AevalCondition_5 P α
  · have e : zModAevalCondition P q q₂ α = Prod.snd := by
      funext differentiableOnIdentity
      simp only [zModAevalCondition, if_pos h]
    rw [e]
    exact FamilyOperations.toFunInvFunMap
  · have hq : aevalCondition_3 P q q₂ α = q α := if_neg h
    have e : zModAevalCondition P q q₂ α = fun differentiableOnIdentity => ((differentiableOnIdentity.1.val : ℕ) : ZMod (q α)) := by
      funext differentiableOnIdentity
      simp only [zModAevalCondition, if_neg h]
    have hb : Function.Bijective fun a : ZMod (aevalCondition_3 P q q₂ α) => ((a.val : ℕ) : ZMod (q α)) := by
      rw [Fintype.bijective_iff_injective_and_card]
      refine ⟨fun a b hab => ?_, by simp only [ZMod.card, hq]⟩
      apply ZMod.val_injective
      have := congrArg ZMod.val hab
      simp only at this
      rwa [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt ((ZMod.val_lt a).trans_eq hq),
        Nat.mod_eq_of_lt ((ZMod.val_lt b).trans_eq hq)] at this
    rw [e]
    exact cardCongrEquivGt (f := Prod.fst) hb FamilyOperations.toFunInvFunMap_2

end IcoSubsetIcoTsubAddMinTheory

theorem boxInProof_26 (P : σ → MatrixInProof) {q q₂ : σ → ℕ} [∀ α, NeZero (q α)] [∀ α, NeZero (q₂ α)]
    [∀ α, NeZero (aevalCondition_3 P q q₂ α)] : SubmoduleCondition_3 (boxInProof_24 (q := q) (q₂ := q₂) P) :=
  IcoSubsetIcoTsubAddMinTheory.cardCongrSubtypeEquiv
    (Equiv.arrowProdEquivProdArrow σ (fun α => ZMod (aevalCondition_3 P q q₂ α)) fun α => ZMod (q α)).symm
    (equivSubtypeEquivRightGt (f := fun α => IcoSubsetIcoTsubAddMinTheory.zModAevalCondition P q q₂ α) fun α => IcoSubsetIcoTsubAddMinTheory.aevalConditionIfPos P q q₂ α)

def famBox_13 {w : ZeroFreeHalfPlane.PairMemDomUpperData} (P : σ → MatrixInProof) {q : σ → ℕ} (q₂ : σ → ℕ) [∀ α, NeZero (q α)]
    [∀ α, NeZero (q₂ α)] [∀ α, NeZero (aevalCondition_3 P q q₂ α)] (y : FamImpl w (Box q)) :
    FamImpl w (Box (aevalCondition_3 P q q₂)) :=
  push (comapSubmodule (boxInProof_24 P) (boxInProof_26 P) y)

def boxInProof_19 {σ' σ'' : Type} (d : σ' ⊕ σ'' ≃ σ) {q : σ → ℕ}
    (V : Box (fun a : σ' => q (d (Sum.inl a))) × Box (fun b : σ'' => q (d (Sum.inr b)))) : Box q :=
  fun α =>
    match d.symm α with
    | Sum.inl a => ((V.1 a).val : ZMod (q α))
    | Sum.inr b => ((V.2 b).val : ZMod (q α))

theorem boxInProof_15 {σ' σ'' : Type} [Fintype σ'] [DecidableEq σ'] [Fintype σ''] [DecidableEq σ'']
    (d : σ' ⊕ σ'' ≃ σ) {q : σ → ℕ} [∀ α, NeZero (q α)] : SubmoduleCondition_3 (boxInProof_19 d (q := q)) := by
  have hi : Function.Injective (boxInProof_19 d (q := q)) := by
    intro V V' h
    refine Prod.ext (funext fun a => ?_) (funext fun b => ?_)
    · have := congrFun h (d (Sum.inl a))
      simp only [boxInProof_19, Equiv.symm_apply_apply, ZMod.natCast_zmod_val] at this
      exact this
    · have := congrFun h (d (Sum.inr b))
      simp only [boxInProof_19, Equiv.symm_apply_apply, ZMod.natCast_zmod_val] at this
      exact this
  have hs : Function.Surjective (boxInProof_19 d (q := q)) := by
    intro Z
    refine ⟨(fun a => Z (d (Sum.inl a)), fun b => Z (d (Sum.inr b))), funext fun α => ?_⟩
    obtain ⟨s, rfl⟩ := d.surjective α
    cases s with
    | inl a => simp only [boxInProof_19, Equiv.symm_apply_apply, ZMod.natCast_zmod_val]
    | inr b => simp only [boxInProof_19, Equiv.symm_apply_apply, ZMod.natCast_zmod_val]
  exact FamilyOperations.uniqueApplySymmApply (Equiv.ofBijective _ ⟨hi, hs⟩)

def famZMod_12 {w : ZeroFreeHalfPlane.PairMemDomUpperData} {σ' σ'' : Type} [Fintype σ'] [DecidableEq σ'] [Fintype σ''] [DecidableEq σ'']
    (d : σ' ⊕ σ'' ≃ σ) {q : σ → ℕ} [∀ α, NeZero (q α)] (y : FamImpl w (Box q)) :
    FamImpl w (Box fun a : σ' => q (d (Sum.inl a))) :=
  push (comapSubmodule (boxInProof_19 d) (boxInProof_15 d) y)

def boxInProof_3 (N : ℕ) {q : σ → ℕ} (X : Box fun p : Fin N × σ => q p.2) : Fin N → Box q :=
  fun i α => X (i, α)

theorem boxInProof_12 (N : ℕ) {q : σ → ℕ} [∀ α, NeZero (q α)] : SubmoduleCondition_3 (boxInProof_3 N (q := q)) := by
  have hi : Function.Injective (boxInProof_3 N (q := q)) := fun X X' h => funext fun p => congrFun (congrFun h p.1) p.2
  have hs : Function.Surjective (boxInProof_3 N (q := q)) := fun Y => ⟨fun p => Y p.1 p.2, rfl⟩
  exact FamilyOperations.uniqueApplySymmApply (Equiv.ofBijective _ ⟨hi, hs⟩)

def famBox_9 {w : ZeroFreeHalfPlane.PairMemDomUpperData} (N : ℕ) {q : σ → ℕ} [∀ α, NeZero (q α)] (y : FamImpl w (Box q)) :
    FamImpl w (Box fun p : Fin N × σ => q p.2) :=
  comapSubmodule (boxInProof_3 N) (boxInProof_12 N) (FamImpl.productSubmodules fun _ : Fin N => y)

end ArtinLSeries.BoxShearEstimates
