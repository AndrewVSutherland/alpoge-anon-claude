import P.EffectiveAbelianVarieties.ThetaCharacteristics.FoundationsLemmas
import P.EffectiveAbelianVarieties.ThetaCharacteristics.IsPrimitiveRootCondition
import P.EffectiveAbelianVarieties.ThetaCharacteristics.FinFunctionFinEquivPiFinset
import P.EffectiveAbelianVarieties.ThetaCharacteristics.Submodule
import P.EffectiveAbelianVarieties.ThetaCharacteristics.PadicAlgClCondition2
import P.EffectiveAbelianVarieties.ThetaCharacteristics.ExistsPrime
import P.EffectiveAbelianVarieties.ThetaCharacteristics.XMemRange
import P.EffectiveAbelianVarieties.ThetaCharacteristics.SurjectiveIffValuation2
import P.EffectiveAbelianVarieties.ThetaCharacteristics.RingAut
import P.EffectiveAbelianVarieties.ThetaCharacteristics.InlIdentity
import P.EffectiveAbelianVarieties.ThetaCharacteristics.AlgebraicNumbersIdentity
import P.EffectiveAbelianVarieties.ThetaCharacteristics.NormLeBoundedContinuousFunction

namespace rangeFilter.U

open AlgebraicNumberSetting
open ThetaCharacteristics.InrInlCondition (padicAlgCl normLeBoundedContinuousFunction encodableDecode encodableDecodeEqB isSaturatedIff isSaturatedIffGt)
variable {A B : Type} [Primcodable A] [Primcodable B] [Primcodable AlgebraicNumbers] (e : primeAlgebraicNumbers)

abbrev IsAlgebraicSubringCondition_2 (A : Type) := A → ∀ (l : ℕ) [Fact l.Prime], padicAlgCl l → Prop

abbrev primePadicAlgCl_2 (A : Type) := A → ∀ (l : ℕ) [Fact l.Prime], padicAlgCl l → PadicAlgCl l

def logDet (P : IsAlgebraicSubringCondition_2 A) : Prop :=
  ∃ Q : primePadicAlgCl_3 A, ComputableEncodeBoundCondition Q ∧ ∀ a l [Fact l.Prime] V, P a l V ↔ Q a l (normLeBoundedContinuousFunction (e l) V)

def matrixInProof_24 (F : primePadicAlgCl_2 A) : Prop :=
  ∃ G : primePadicAlgCl (A × ℕ), ComputableEncodeBoundCondition_2 G ∧ ∀ a k l [Fact l.Prime] V,
    F a l (fun s => V (s + k)) = G (a, k) l (normLeBoundedContinuousFunction (e l) V)

variable {e} {P Q : IsAlgebraicSubringCondition_2 A} {F G : primePadicAlgCl_2 A}
namespace matrixInProof_24

theorem existsArithmeticAbelianHeights (s : ℕ) {i : A → ℕ} (hi : Computable i) : matrixInProof_24 e fun a _ _ V => V s (i a) :=
  ⟨_, ComputableEncodeBoundCondition_2.existsArithmeticAbelianHeights (i := fun x : A × ℕ => Nat.pair (s + x.2 + 1) (i x.1)) (by fun_prop),
    fun a k l _ V => by simp [normLeBoundedContinuousFunction]⟩

theorem const {c : A → AlgebraicNumbers} (hc : Computable c) : matrixInProof_24 e fun a l _ _ => e l (c a) :=
  ⟨_, ComputableEncodeBoundCondition_2.existsArithmeticAbelianHeights (i := fun x : A × ℕ => Nat.pair 0 (Encodable.encode (c x.1))) (by fun_prop),
    fun a k l _ V => by simp [normLeBoundedContinuousFunction, encodableDecodeEqB]⟩

theorem aevalIff : matrixInProof_24 e fun (_ : A) _ _ _ => 0 := ⟨_, ComputableEncodeBoundCondition_2.aevalIff, fun _ _ _ _ _ => rfl⟩

theorem mul (h : matrixInProof_24 e F) (h' : matrixInProof_24 e G) : matrixInProof_24 e fun a l _ V => F a l V * G a l V := by
  obtain ⟨f, hf, h⟩ := h
  obtain ⟨g, hg, h'⟩ := h'
  exact ⟨_, hf.mul hg, fun a k l _ V => by simp only [h, h']⟩

theorem instRangeSum {F : primePadicAlgCl_2 (A × B)} (h : matrixInProof_24 e F) {L : A → List B}
    (hL : Computable L) : matrixInProof_24 e fun a l _ V => ((L a).map fun b => F (a, b) l V).sum := by
  obtain ⟨f, hf, h⟩ := h
  exact ⟨_, ComputableEncodeBoundCondition_2.instRangeSum (hf.comp (g := fun x : (A × ℕ) × B => ((x.1.1, x.2), x.1.2))
    (by fun_prop)) (l := fun x => L x.1) (by fun_prop), fun a k l _ V => by simp only [h]⟩

theorem prodGt_6 {F : primePadicAlgCl_2 (A × B)} (h : matrixInProof_24 e F) {L : A → List B}
    (hL : Computable L) : matrixInProof_24 e fun a l _ V => ((L a).map fun b => F (a, b) l V).prod := by
  obtain ⟨f, hf, h⟩ := h
  exact ⟨_, ComputableEncodeBoundCondition_2.prodGt_6 (hf.comp (g := fun x : (A × ℕ) × B => ((x.1.1, x.2), x.1.2))
    (by fun_prop)) (l := fun x => L x.1) (by fun_prop), fun a k l _ V => by simp only [h]⟩

theorem eq (h : matrixInProof_24 e F) (h' : matrixInProof_24 e G) : logDet e fun a l _ V => F a l V = G a l V := by
  obtain ⟨f, hf, h⟩ := h
  obtain ⟨g, hg, h'⟩ := h'
  exact ⟨_, (hf.eq hg).index (g := fun a : A => (a, 0)) (by fun_prop), fun a l _ V => by
    rw [← h, ← h']; rfl⟩

end matrixInProof_24

namespace logDet

theorem computableInProof_5 (h : logDet e P) (h' : ∀ a l [Fact l.Prime] V, P a l V ↔ Q a l V) : logDet e Q := by
  obtain ⟨g, hg, h⟩ := h
  exact ⟨g, hg, fun a l _ V => (h' _ _ _).symm.trans (h a l V)⟩

theorem comp (h : logDet e P) {g : B → A} (hg : Computable g) : logDet e fun b l _ V => P (g b) l V := by
  obtain ⟨f, hf, h⟩ := h
  exact ⟨_, hf.index hg, fun a l _ V => h _ l V⟩

theorem negDotProduct (h : logDet e P) : logDet e fun a l _ V => ¬ P a l V := by
  obtain ⟨f, hf, h⟩ := h
  exact ⟨_, hf.negDotProduct, fun a l _ V => by simp only [h]⟩

theorem depGt (h : logDet e P) (h' : logDet e Q) : logDet e fun a l _ V => P a l V ∧ Q a l V := by
  obtain ⟨f, hf, h⟩ := h
  obtain ⟨g, hg, h'⟩ := h'
  exact ⟨_, hf.depGt hg, fun a l _ V => by simp only [h, h']⟩

theorem instMaxInProof (h : logDet e P) (h' : logDet e Q) : logDet e fun a l _ V => P a l V → Q a l V :=
  (h.depGt h'.negDotProduct).negDotProduct.computableInProof_5 fun _ _ _ _ => by tauto

theorem const {q : A → Prop} (hq : ComputablePred q) : logDet e fun a _ _ _ => q a :=
  ⟨_, ComputableEncodeBoundCondition.const hq, fun _ _ _ _ => Iff.rfl⟩

theorem foldrAndMem {R : A → IsAlgebraicSubringCondition_2 B} {L : A → List B} (hL : Computable L)
    (h : logDet e fun (x : A × B) l _ V => R x.1 x.2 l V) :
    logDet e fun a l _ V => ∀ b ∈ L a, R a b l V := by
  obtain ⟨f, hf, h⟩ := h
  exact ⟨_, hf.foldrAndMem hL, fun a l _ V => forall₂_congr fun b _ => h (a, b) l V⟩

theorem computableMem {R : A → IsAlgebraicSubringCondition_2 B} {L : A → List B} (hL : Computable L)
    (h : logDet e fun (x : A × B) l _ V => R x.1 x.2 l V) : logDet e fun a l _ V => ∃ b ∈ L a, R a b l V :=
  (foldrAndMem (R := fun a b l _ V => ¬ R a b l V) hL h.negDotProduct).negDotProduct.computableInProof_5 fun _ _ _ _ => by simp

theorem memRangeRangeLt {R : A → IsAlgebraicSubringCondition_2 ℕ} {n : A → ℕ} (hn : Computable n)
    (h : logDet e fun (x : A × ℕ) l _ V => R x.1 x.2 l V) : logDet e fun a l _ V => ∀ b < n a, R a b l V :=
  (foldrAndMem (affineHeightIdeal.computableGtRange hn) h).computableInProof_5 fun _ _ _ _ => by simp

theorem computableLt {R : A → IsAlgebraicSubringCondition_2 ℕ} {n : A → ℕ} (hn : Computable n)
    (h : logDet e fun (x : A × ℕ) l _ V => R x.1 x.2 l V) : logDet e fun a l _ V => ∃ b < n a, R a b l V :=
  (computableMem (affineHeightIdeal.computableGtRange hn) h).computableInProof_5 fun _ _ _ _ => by simp

theorem ex {R : A → ∀ (l : ℕ) [Fact l.Prime], (ℕ → PadicAlgCl l) → padicAlgCl l → Prop}
    (h : logDet e fun a l _ V => R a l (V 0) fun s => V (s + 1)) :
    logDet e fun a l _ V => ∃ w, R a l w V := by
  obtain ⟨_, ⟨φ, hφ, h0⟩, h⟩ := h
  have h1 : ComputableEncodeBoundCondition fun a p _ v => (φ a).IsSaturatedImpl p v := ⟨φ, hφ, fun _ _ _ _ => Iff.rfl⟩
  let r : A → ℕ → ℕ := fun a i => if i.unpair.1 = 1 then i.unpair.2 else (φ a).encodeBound_2 + 1 +
    if i.unpair.1 = 0 then i else Nat.pair (i.unpair.1 - 1) i.unpair.2
  have hr : Computable fun x : A × ℕ => r x.1 x.2 :=
    affineHeightIdeal.computableGt_2 (affineHeightIdeal.computablePredIdentity (by fun_prop) (by fun_prop)) (by fun_prop) (affineHeightIdeal.add (affineHeightIdeal.succImpl (hφ.comp Computable.fst))
      (affineHeightIdeal.computableGt_2 (affineHeightIdeal.computablePredIdentity (by fun_prop) (by fun_prop)) (by fun_prop) (by fun_prop)))
  refine ⟨_, (isSaturatedIffGt h1 hr).padicAlgClIdentity_2 (affineHeightIdeal.succImpl hφ), fun a l _ V => ?_⟩
  have key : ∀ (w : ℕ → PadicAlgCl l) (wl : List (PadicAlgCl l)), wl.length = (φ a).encodeBound_2 + 1 →
      (∀ i ≤ (φ a).encodeBound_2, wl.getD i 0 = w i) →
      (R a l w V ↔ (φ a).IsSaturatedImpl l fun i => eNNRealIdentity wl (normLeBoundedContinuousFunction (e l) V) (r a i)) := by
    intro w wl h2 h3
    refine ((h a l fun s => Nat.casesOn s w V).trans (h0 _ _ _)).trans (isSaturatedIff _ fun i hi => ?_)
    have h4 := (Nat.unpair_right_le i).trans hi
    simp only [r]
    rcases h5 : i.unpair.1 with _ | _ | s
    · simp only [zero_ne_one, if_false, if_true, addIdentity_51 h2, normLeBoundedContinuousFunction, h5]
      rfl
    · rw [if_pos (by rfl), computableEq _ (by omega), ← List.getD_eq_getElem _ 0, h3 _ h4]
      simp only [normLeBoundedContinuousFunction, h5]
      rfl
    · rw [if_neg (by omega), if_neg (by omega), addIdentity_51 h2]
      simp [normLeBoundedContinuousFunction, h5]
  constructor
  · rintro ⟨w, hw⟩
    refine ⟨(List.range ((φ a).encodeBound_2 + 1)).map w, by simp, (key w _ (by simp) fun i hi => ?_).mp hw⟩
    rw [List.getD_eq_getElem _ _ (by simpa using Nat.lt_succ_of_le hi)]
    simp
  · rintro ⟨wl, h2, h3⟩
    exact ⟨_, (key (fun i => wl.getD i 0) wl h2 fun _ _ => rfl).mpr h3⟩

theorem all {R : A → ∀ (l : ℕ) [Fact l.Prime], (ℕ → PadicAlgCl l) → padicAlgCl l → Prop}
    (h : logDet e fun a l _ V => R a l (V 0) fun s => V (s + 1)) :
    logDet e fun a l _ V => ∀ w, R a l w V :=
  (ex (R := fun a l _ w V => ¬ R a l w V) h.negDotProduct).negDotProduct.computableInProof_5 fun _ _ _ _ => by simp

theorem computablePredGtPrime (he : ComputableAlgebraicNumbersSatData e) (h : logDet e P) :
    ComputablePred fun x : A × ℕ => ∃ _ : Fact x.2.Prime, P x.1 x.2 fun _ _ => 0 := by
  obtain ⟨_, ⟨φ, hφ, h0⟩, h⟩ := h
  have h1 : ComputableEncodeBoundCondition fun a p _ v => (φ a).IsSaturatedImpl p v := ⟨φ, hφ, fun _ _ _ _ => Iff.rfl⟩
  refine (affineHeightIdeal.computablePredGt (h1.computablePredGtPrime_4 he) (g := fun x : A × ℕ => (x.1, x.2,
    (List.range ((φ x.1).encodeBound_2 + 1)).map fun i => if i.unpair.1 = 0 then encodableDecode AlgebraicNumbers i.unpair.2 else 0))
    (Computable.fst.pair (Computable.snd.pair (affineHeightIdeal.map (affineHeightIdeal.computableGtRange (affineHeightIdeal.succImpl (hφ.comp Computable.fst)))
      (affineHeightIdeal.computableGt_2 (affineHeightIdeal.computablePredIdentity (by fun_prop) (by fun_prop)) (by fun_prop) (by fun_prop)))))).of_eq
    fun x => ?_
  obtain ⟨a, l⟩ := x
  refine exists_congr fun _ => ?_
  refine (isSaturatedIff _ fun i hi => ?_).trans ((h a l fun _ _ => 0).trans (h0 _ _ _)).symm
  rw [List.getD_eq_getElem _ _ (by simpa using Nat.lt_succ_of_le hi)]
  simp only [List.getElem_map, List.getElem_range, normLeBoundedContinuousFunction]
  rcases i.unpair.1 with _ | s <;> simp

end logDet

end rangeFilter.U
