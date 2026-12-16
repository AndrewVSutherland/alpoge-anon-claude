import P.EffectiveAbelianVarieties.ThetaCharacteristics.ComputableAlgebraicNumbersSatData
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
import P.EffectiveAbelianVarieties.ThetaCharacteristics.ComputablePadicAlgCl

namespace AlgebraicNumberSetting

variable {A : Type} [Primcodable A] {P Q : A → ∀ (p : ℕ) [Fact p.Prime], (ℕ → PadicAlgCl p) → Prop}

def eNNRealIdentity {Ω : Type} (w : List Ω) (v : ℕ → Ω) (i : ℕ) : Ω := w.getD i (v (i - w.length))

theorem bIdentity_5 {Ω : Type} (v : ℕ → Ω) : eNNRealIdentity [] v = v := by
  funext i; simp [eNNRealIdentity]

theorem casesOnIdentity {Ω : Type} (x : Ω) (w : List Ω) (v : ℕ → Ω) :
    eNNRealIdentity (x :: w) v = fun i => Nat.casesOn i x (eNNRealIdentity w v) := by
  funext i; cases i <;> simp [eNNRealIdentity]

theorem computableEq {Ω : Type} {w : List Ω} (v : ℕ → Ω) {i : ℕ} (h : i < w.length) :
    eNNRealIdentity w v i = w[i] := by
  simp [eNNRealIdentity, h]

theorem addIdentity_51 {Ω : Type} {w : List Ω} {n : ℕ} (h : w.length = n) (v : ℕ → Ω) (i : ℕ) :
    eNNRealIdentity w v (n + i) = v i := by
  subst h; simp [eNNRealIdentity]

theorem ComputableEncodeBoundCondition.computableInProof_5 (h : ComputableEncodeBoundCondition P) (e : ∀ a p [Fact p.Prime] v, P a p v ↔ Q a p v) :
    ComputableEncodeBoundCondition Q := by
  obtain ⟨φ, hφ, h⟩ := h
  exact ⟨φ, hφ, fun a p _ v => (e a p v).symm.trans (h a p v)⟩

theorem ComputableEncodeBoundCondition.negDotProduct (h : ComputableEncodeBoundCondition P) : ComputableEncodeBoundCondition fun a p _ v => ¬ P a p v := by
  obtain ⟨φ, hφ, h⟩ := h
  exact ⟨fun a => .not (φ a), affineHeightIdeal.computableGtPair (Computable.const 3) hφ,
    fun a p _ v => by simp only [h, BaseIntNotPairCases.IsSaturatedImpl]⟩

theorem ComputableEncodeBoundCondition.depGt (h : ComputableEncodeBoundCondition P) (h' : ComputableEncodeBoundCondition Q) :
    ComputableEncodeBoundCondition fun a p _ v => P a p v ∧ Q a p v := by
  obtain ⟨φ, hφ, h⟩ := h
  obtain ⟨ψ, hψ, h'⟩ := h'
  exact ⟨fun a => .and (φ a) (ψ a), affineHeightIdeal.computableGtPair (Computable.const 4) (affineHeightIdeal.computableGtPair hφ hψ),
    fun a p _ v => by simp only [h, h', BaseIntNotPairCases.IsSaturatedImpl]⟩

theorem ComputableEncodeBoundCondition.comp {B : Type} [Primcodable B] (h : ComputableEncodeBoundCondition P) {g : B → A}
    (hg : Computable g) {l : B → List ℕ} (hl : Computable l) :
    ComputableEncodeBoundCondition fun b p _ v => P (g b) p fun i => v ((l b).getD i 0) := by
  obtain ⟨φ, hφ, h⟩ := h
  exact ⟨fun b => .supportEqAlgebraMap (l b) (φ (g b)),
    affineHeightIdeal.computableGtPair (Computable.const 6) (affineHeightIdeal.computableGtPair (affineHeightIdeal.computableGtEncodable hl) (hφ.comp hg)),
    fun a p _ v => by simp only [h, BaseIntNotPairCases.IsSaturatedImpl]⟩

theorem ComputableEncodeBoundCondition.index {B : Type} [Primcodable B] (h : ComputableEncodeBoundCondition P) {g : B → A}
    (hg : Computable g) : ComputableEncodeBoundCondition fun b p _ v => P (g b) p v := by
  obtain ⟨φ, hφ, h⟩ := h
  exact ⟨fun b => φ (g b), hφ.comp hg, fun a p _ v => h _ p v⟩

theorem ComputableEncodeBoundCondition.const {q : A → Prop} (hq : ComputablePred q) :
    ComputableEncodeBoundCondition fun a _ _ _ => q a := by
  classical
  exact ((ComputableEncodeBoundCondition_2.computableGt_2 hq ComputableEncodeBoundCondition_2.aevalIff ComputableEncodeBoundCondition_2.ackMembership).eq ComputableEncodeBoundCondition_2.aevalIff).computableInProof_5 fun a p _ v => by
    by_cases h : q a <;> simp [h]

theorem isSaturatedIffPadicAlgCl (p : ℕ) [Fact p.Prime] (n : ℕ) (φ : BaseIntNotPairCases) (v : ℕ → PadicAlgCl p) :
    (BaseIntNotPairCases.ex^[n] φ).IsSaturatedImpl p v ↔ ∃ w : List (PadicAlgCl p), w.length = n ∧ φ.IsSaturatedImpl p (eNNRealIdentity w v) := by
  induction n generalizing φ with
  | zero => simp [bIdentity_5]
  | succ n ih =>
    rw [Function.iterate_succ_apply, ih]
    constructor
    · rintro ⟨w, hw, x, hx⟩
      exact ⟨x :: w, by simp [hw], by rwa [casesOnIdentity]⟩
    · rintro ⟨_ | ⟨x, w⟩, hw, hx⟩
      · simp at hw
      · exact ⟨w, by simpa using hw, x, by rwa [casesOnIdentity] at hx⟩

theorem ComputableEncodeBoundCondition.padicAlgClIdentity_2 (h : ComputableEncodeBoundCondition P) {n : A → ℕ} (hn : Computable n) :
    ComputableEncodeBoundCondition fun a p _ v => ∃ w : List (PadicAlgCl p), w.length = n a ∧ P a p (eNNRealIdentity w v) := by
  obtain ⟨φ, hφ, h⟩ := h
  refine ⟨fun a => BaseIntNotPairCases.ex^[n a] (φ a), (affineHeightIdeal.iterate (h := fun _ c => Nat.pair 5 c)
    (affineHeightIdeal.computableGtPair (Computable.const 5) Computable.snd) hn hφ).of_eq fun a => ?_,
    fun a p _ v => by simp only [h, isSaturatedIffPadicAlgCl]⟩
  beta_reduce
  induction n a with
  | zero => rfl
  | succ n ih => simp only [Function.iterate_succ_apply', ih, BaseIntNotPairCases.encodeBound_2]

theorem ComputableEncodeBoundCondition.foldrAndMem {B : Type} [Primcodable B]
    {R : A × B → ∀ (p : ℕ) [Fact p.Prime], (ℕ → PadicAlgCl p) → Prop} (h : ComputableEncodeBoundCondition R)
    {l : A → List B} (hl : Computable l) :
    ComputableEncodeBoundCondition fun a p _ v => ∀ b ∈ l a, R (a, b) p v := by
  obtain ⟨φ, hφ, h⟩ := h
  refine ⟨fun a => (l a).foldr (fun b s => .and (φ (a, b)) s) (.eq (.nat 0) (.nat 0)),
    (affineHeightIdeal.foldr hl (h := fun a b s => Nat.pair 4 (Nat.pair (φ (a, b)).encodeBound_2 s))
      (s := fun _ => (BaseIntNotPairCases.eq (.nat 0) (.nat 0)).encodeBound_2)
      (affineHeightIdeal.computableGtPair (Computable.const 4) (affineHeightIdeal.computableGtPair
        (hφ.comp (Computable.fst.pair (affineHeightIdeal.computableGt Computable.snd))) (affineHeightIdeal.snd Computable.snd)))
      (Computable.const _)).of_eq fun a => ?_, fun a p _ v => ?_⟩
  · beta_reduce
    induction l a with
    | nil => rfl
    | cons b l ih => rw [List.foldr_cons, ih]; rfl
  · beta_reduce
    induction l a with
    | nil => simp [BaseIntNotPairCases.IsSaturatedImpl]
    | cons b l ih => rw [List.forall_mem_cons, ih, h]; rfl

theorem ComputableEncodeBoundCondition.computablePredGtPrime_4 [Primcodable AlgebraicNumbers] {e : primeAlgebraicNumbers} (he : ComputableAlgebraicNumbersSatData e) (h : ComputableEncodeBoundCondition P) :
    ComputablePred fun x : A × ℕ × List AlgebraicNumbers =>
      ∃ _ : Fact x.2.1.Prime, P x.1 x.2.1 fun i => e x.2.1 (x.2.2.getD i 0) := by
  obtain ⟨φ, hφ, h⟩ := h
  refine (affineHeightIdeal.computablePredGt he.sat (g := fun x : A × ℕ × List AlgebraicNumbers => ((x.2.1, (φ x.1).encodeBound_2), x.2.2))
    (((affineHeightIdeal.computableGt Computable.snd).pair (hφ.comp Computable.fst)).pair (affineHeightIdeal.snd Computable.snd))).of_eq
    fun x => ⟨?_, ?_⟩
  · rintro ⟨hp, ψ, e, hs⟩
    exact ⟨hp, (h _ _ _).2 (BaseIntNotPairCases.injectiveEncodeBound e ▸ hs)⟩
  · rintro ⟨hp, hs⟩
    exact ⟨hp, _, rfl, (h _ _ _).1 hs⟩

end AlgebraicNumberSetting
