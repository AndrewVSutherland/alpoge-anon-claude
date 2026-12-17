module

public import P.Framework.DyadicCycleBound.EqualityGadgets.SideRow
public import P.Framework.DyadicCycleBound.EqualityGadgets.NormLeSingle

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound.LevelReduction
open Finset hPowIdentity_7 Classical
open MulUnusedSectionVarsTheory (zMod)
open W (F)
open Comp (CompCondition)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

variable {l : ℕ} {Λ Λ' : Type}

def submoduleInProof_381 (V : Val) (φ : @MatrixOverCondition V) (u : @NumberFieldFinrankCondition_4 V → submoduleInProof_6 l) : submoduleInProof_3 := ∏ p, @MatrixOverCondition.ev V φ fun r => u r p

def RelativeInequalityAtSubmodule (𝓜 : IntermediateFieldBaseSubmoduleSum l) (V : Val) : Prop := ∀ φ : @MatrixOverCondition V, 𝓜.IsShiftedBaseInstance (@NumberFieldFinrankCondition_4 V) (submoduleInProof_381 V φ)

lemma relativeInequalityAtGtElim {𝓜 : IntermediateFieldBaseSubmoduleSum l} {f : (Λ → submoduleInProof_6 l) → submoduleInProof_3} (h : 𝓜.IsShiftedBaseInstance Λ f) (r : Λ → Option Λ')
    (t : Λ → zMod l) :
    𝓜.IsShiftedBaseInstance Λ' fun a => f fun i p => (r i).elim 0 a (p + t i) := by
  obtain ⟨k, arg, sh, hf⟩ := h
  refine ⟨k, fun x => (arg x).bind r, fun x => sh x + (arg x).elim 0 t, fun a => ?_⟩
  simp only [hf]
  congr 1
  funext x p
  cases arg x <;> simp [add_assoc]

lemma relativeInequalityAtBase (𝓜 : IntermediateFieldBaseSubmoduleSum l) (k : 𝓜.intermediateFieldInProof_6) : 𝓜.IsShiftedBaseInstance (𝓜.NumberFieldFinrankCondition_4 k) (𝓜.base k) :=
  ⟨k, some, 0, fun a => by simp⟩

lemma submoduleInProof_353 (V : Val) (φ : @MatrixOverCondition V) : @submoduleBinaryPolynomial V _ l (2 ^ l) (submoduleInProof_381 V φ) := by
  letI := V
  refine ⟨Empty, zMod l, inferInstance, inferInstance, fun c t => .inl (t, c), fun _ => φ,
    by simp, by simp, fun x => ?_⟩
  simp [submoduleInProof_381]

lemma RelativeInequalityAtSubmodule.starIdentity {𝓜 : IntermediateFieldBaseSubmoduleSum l} {V : Val} (h : RelativeInequalityAtSubmodule 𝓜 V) (q : F → F → Prop) (i j : Option Λ) :
    𝓜.IsShiftedBaseInstance Λ fun a => adjoinEqTop (∀ p, q (i.elim 0 a p) (j.elim 0 a p)) := by
  convert relativeInequalityAtGtElim (h (.inl fun w => if q (w 0) (w 1) then 1 else 0))
    (Sum.elim ![i, j, none] fun _ => none) 0 using 2 with a
  simp only [submoduleInProof_381, MatrixOverCondition.ev, Sum.elim_inl, ← prodIdentity]
  congr 1
  funext p
  split_ifs <;> simp_all

def RelativeInequalityAtCondition_3 (𝓜 : IntermediateFieldBaseSubmoduleSum l) (D finsuppAntidiagIffDegree i : ℕ) (Λ : Type) (f : (Λ → submoduleInProof_6 l) → submoduleInProof_3) : Prop :=
  (f = 1 ∨ 𝓜.IsShiftedBaseInstance Λ f) ∧ (∀ a, CoeffSupportCondition 0 i (f a)) ∧ ∀ a, idealEqLog D (f a) ≤ 2 ^ finsuppAntidiagIffDegree

section
variable {𝓜 : IntermediateFieldBaseSubmoduleSum l} {D finsuppAntidiagIffDegree i : ℕ} {V : Val}
lemma RelativeInequalityAtCondition_3.supportEqAlgebraMap {f : (Λ → submoduleInProof_6 l) → submoduleInProof_3} (h : RelativeInequalityAtCondition_3 𝓜 D finsuppAntidiagIffDegree i Λ f) (r : Λ → Option Λ') :
    RelativeInequalityAtCondition_3 𝓜 D finsuppAntidiagIffDegree i Λ' fun a => f fun j => (r j).elim 0 a :=
  ⟨h.1.imp (fun e => by subst e; rfl) fun h' => by simpa using relativeInequalityAtGtElim h' r 0,
    fun _ => h.2.1 _, fun _ => h.2.2 _⟩
lemma RelativeInequalityAtCondition_3.iccBound {f : (Λ → submoduleInProof_6 l) → submoduleInProof_3} (h : f = 1 ∨ 𝓜.IsShiftedBaseInstance Λ f) (hs : ∀ a, SignTypeExactsCondition (f a)) :
    RelativeInequalityAtCondition_3 𝓜 D finsuppAntidiagIffDegree i Λ f :=
  ⟨h, fun a => (hs a).epImpl, fun a => (hs a).filterLeB.trans (one_le_pow₀ one_le_two)⟩
lemma RelativeInequalityAtCondition_3.ackMembership : RelativeInequalityAtCondition_3 𝓜 D finsuppAntidiagIffDegree i Λ 1 := .iccBound (.inl rfl) fun _ => SignTypeExactsCondition.ackMembership
lemma RelativeInequalityAtCondition_3.eq (h : RelativeInequalityAtSubmodule 𝓜 V) (j k : Λ) : RelativeInequalityAtCondition_3 𝓜 D finsuppAntidiagIffDegree i Λ fun a => adjoinEqTop (a j = a k) :=
  .iccBound (.inr (by simpa [← funext_iff] using h.starIdentity (· = ·) (some j) (some k))) fun _ => .adjoinEqTop _
lemma RelativeInequalityAtCondition_3.coeffEqSupport (h : RelativeInequalityAtSubmodule 𝓜 V) (c : submoduleInProof_3) (hc : c = 0 ∨ c = 1) : RelativeInequalityAtCondition_3 𝓜 D finsuppAntidiagIffDegree i Λ fun _ => c := by
  rcases hc with rfl | rfl
  · exact .iccBound (.inr (by simpa using h.starIdentity (fun _ _ => False) none none)) fun _ => ⟨0, by simp⟩
  · exact RelativeInequalityAtCondition_3.ackMembership
lemma RelativeInequalityAtCondition_3.mono {i'} {f : (Λ → submoduleInProof_6 l) → submoduleInProof_3} (e : i ≤ i') (h : RelativeInequalityAtCondition_3 𝓜 D finsuppAntidiagIffDegree i Λ f) :
    RelativeInequalityAtCondition_3 𝓜 D finsuppAntidiagIffDegree i' Λ f :=
  ⟨h.1, fun a => (h.2.1 a).mono le_rfl e, h.2.2⟩
lemma RelativeInequalityAtCondition_3.cardEqAlgebraMap (h : RelativeInequalityAtSubmodule 𝓜 V) (hV : V.SubringLamCondition D 0 i) (hm : 2 * 2 ^ l ≤ finsuppAntidiagIffDegree) (φ : @MatrixOverCondition V)
    (r : @NumberFieldFinrankCondition_4 V → Λ) (t : @NumberFieldFinrankCondition_4 V → zMod l) :
    RelativeInequalityAtCondition_3 𝓜 D finsuppAntidiagIffDegree i Λ fun a => submoduleInProof_381 V φ fun j p => a (r j) (p + t j) := by
  letI := V
  exact ⟨.inr (by simpa using relativeInequalityAtGtElim (h φ) (some ∘ r) t),
    fun a => submoduleInProof_14.epImpl (submoduleInProof_353 V φ) hV fun x => a (r x.1) (x.2 + t x.1),
    fun a => (submoduleInProof_14.filterLeB (submoduleInProof_353 V φ) hV fun x => a (r x.1) (x.2 + t x.1)).trans
      (pow_le_pow_right₀ one_le_two hm)⟩
lemma cardLePow_51 : card (submoduleInProof_6 l) ≤ 2 ^ 2 ^ l := by
  simp
end

abbrev relativeInequalityAtMono {𝓜 : IntermediateFieldBaseSubmoduleSum l} {V : Val} (h : RelativeInequalityAtSubmodule 𝓜 V) (D finsuppAntidiagIffDegree : ℕ) : ZeroRelativeInequalityAtSubmodule_2 where
  W := submoduleInProof_6 l
  RelativeInequalityAt := RelativeInequalityAtCondition_3 𝓜 D finsuppAntidiagIffDegree
  supportEqAlgebraMap := RelativeInequalityAtCondition_3.supportEqAlgebraMap
  eq := RelativeInequalityAtCondition_3.eq h
  coeffEqSupport := RelativeInequalityAtCondition_3.coeffEqSupport h
  mono := RelativeInequalityAtCondition_3.mono
  D := D
  finsuppAntidiagIffDegree := finsuppAntidiagIffDegree
  lw := 2 ^ l
  epImpl h := h.2.1
  idealEqLog h := h.2.2
  card := cardLePow_51

section
variable {H G : Type} [Fintype H] [Fintype G] {β ld : ℕ}
abbrev subgroupZModInl (H : Type) := (Bool × (Bool ⊕ Bool) × Bool) ⊕ H × addMonoidAlgebra × H
def subgroupZMod (H G : Type) [Fintype H] (β ld : ℕ) : subgroupZModInl H → Type
  | .inl k => Bool × Fin 4 ⊕ Fin (elimRow k.1 k.2.1)
  | .inr k => Bool × Fin β ⊕ (Bool × G) × Fin (elimCard_5 (card H) β ld k.2.1)
instance : ∀ k, Fintype (subgroupZMod H G β ld k)
  | .inl _ => inferInstanceAs (Fintype (_ ⊕ _))
  | .inr _ => inferInstanceAs (Fintype (_ ⊕ _))
def subgroupZModSubmodule_3 (A : IsCompactIsOpenCondition (submoduleInProof_6 l)) (B : H → LogHeightCondition (submoduleInProof_6 l) H G β ld) : ∀ k, (subgroupZMod H G β ld k → submoduleInProof_6 l) → submoduleInProof_3
  | .inl k => A k.1 k.2.1 k.2.2
  | .inr k => B k.1 k.2.1 k.2.2
lemma cardBound_192 (k : subgroupZModInl H) :
    card (subgroupZMod H G β ld k) ≤ 16 + (2 * β + 2 * card G * (ld + 1 + 2 * β * card H)) := by
  rcases k with k | k
  · have : ∀ a b, elimRow a b ≤ 8 := by decide
    show card (Bool × Fin 4 ⊕ Fin (elimRow k.1 k.2.1)) ≤ _
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
    exact Nat.le_add_right_of_le (by have := this k.1 k.2.1; omega)
  · have : elimCard_5 (card H) β ld k.2.1 ≤ ld + 1 + 2 * β * card H := by
      cases k.2.1 <;> simp [elimCard_5]
    show card (Bool × Fin β ⊕ (Bool × G) × Fin (elimCard_5 (card H) β ld k.2.1)) ≤ _
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
    nlinarith

def aevalEqZero (V : Val) {J : Type} [Fintype J] (A : J → IsCompactIsOpenCondition (submoduleInProof_6 l)) (B : J → H → LogHeightCondition (submoduleInProof_6 l) H G β ld) :
    IntermediateFieldBaseSubmoduleSum l where
  intermediateFieldInProof_6 := @MatrixOverCondition V ⊕ J × subgroupZModInl H
  NumberFieldFinrankCondition_4 := Sum.elim (fun _ => @NumberFieldFinrankCondition_4 V) fun k => subgroupZMod H G β ld k.2
  i2Impl := fun
    | .inl _ => inferInstanceAs (Fintype (@NumberFieldFinrankCondition_4 V))
    | .inr k => inferInstanceAs (Fintype (subgroupZMod H G β ld k.2))
  base := fun | .inl φ => submoduleInProof_381 V φ | .inr k => subgroupZModSubmodule_3 (A k.1) (B k.1) k.2
end

theorem existsCardIntermediateField {H G : Type} [Fintype H] [Fintype G] [AddCommGroup H]
    (fl : G → Equiv.Perm H) (β ld : ℕ)
    {vanishingIdealMvPolynomial V : Val} {D i₀ s m : ℕ} {p : AddMonoidAlgebraData} (hD : 0 < D) (hle : vanishingIdealMvPolynomial.Le V) (hs : 2 ^ l ≤ s)
    (hg : ∀ j, i₀ ≤ j → j < i₀ + m →
      @RowSideCondition V D j p l s ∧ @SubmoduleCondition_16 V D j p l s _ _ _ _ _ fl β ld) :
    ∃ (𝓜 : IntermediateFieldBaseSubmoduleSum l) (h : RelativeInequalityAtSubmodule 𝓜 vanishingIdealMvPolynomial), card 𝓜.intermediateFieldInProof_6 ≤ card (@MatrixOverCondition vanishingIdealMvPolynomial) + m * (16 + 3 * card H ^ 2) ∧
      (∀ k, card (𝓜.NumberFieldFinrankCondition_4 k) ≤ vanishingIdealMvPolynomial.a + (16 + (2 * β + 2 * card G * (ld + 1 + 2 * β * card H)))) ∧
      (∀ k, @submoduleBinaryPolynomial V _ _ s (𝓜.base k)) ∧
      ∀ D' ≥ D, ∀ j, i₀ ≤ j → j < i₀ + m →
        submoduleZModIdentity (relativeInequalityAtMono h D' (2 * s)) p j ∧ RelativeInequalityAtEquivCondition (relativeInequalityAtMono h D' (2 * s)) p j fl β ld := by
  letI := V
  choose hX hR using fun j : Fin m => hg (i₀ + j) (by omega) (by omega)
  choose A hA1 hA2 using hX
  choose B hB1 hB2 using hR
  let 𝓜 := aevalEqZero vanishingIdealMvPolynomial A B
  have h : RelativeInequalityAtSubmodule 𝓜 vanishingIdealMvPolynomial := fun φ => relativeInequalityAtBase 𝓜 (.inl φ)
  have key : ∀ D' ≥ D, ∀ (j : Fin m) (k : subgroupZModInl H),
      (∀ a, CoeffSupportCondition (i₀ + j) (i₀ + j + 1) (subgroupZModSubmodule_3 (A j) (B j) k a) ∧
        idealEqLog D (subgroupZModSubmodule_3 (A j) (B j) k a) ≤ 2 ^ (2 * s)) →
      RelativeInequalityAtCondition_3 𝓜 D' (2 * s) (i₀ + j + 1) _ (subgroupZModSubmodule_3 (A j) (B j) k) := fun D' hD' j k hk =>
    ⟨.inr (relativeInequalityAtBase 𝓜 (.inr (j, k))), fun a => (hk a).1.mono (Nat.zero_le _) le_rfl,
      fun a => (unfoldFinsuppLe hD hD' _).trans (hk a).2⟩
  refine ⟨𝓜, h, ?_, ?_, ?_, ?_⟩
  · show card (@MatrixOverCondition vanishingIdealMvPolynomial ⊕ Fin m × subgroupZModInl H) ≤ _
    simp [addMonoidAlgebra, sq]
    ring_nf
    rfl
  · rintro (φ | k)
    · show card (Fin 3 ⊕ Fin vanishingIdealMvPolynomial.a) ≤ _
      simp
      omega
    · exact (cardBound_192 k.2).trans (Nat.le_add_left _ _)
  · rintro (φ | ⟨j, (k | k)⟩)
    · exact (submoduleInProof_14.lift' hle (submoduleInProof_353 vanishingIdealMvPolynomial φ)).mono hs fun _ => rfl
    · exact (hA2 j _ _ _).1
    · exact (hB2 j _ _ _).1
  · intro D' hD' j h1 h2
    obtain ⟨j, rfl⟩ : ∃ j' : Fin m, j = i₀ + j' := ⟨⟨j - i₀, by omega⟩, by simp; omega⟩
    refine ⟨?_, fun q => ?_⟩
    · obtain ⟨ψ, hCoeffEqU, hContDiffAtIdentity_2⟩ := hA1 j
      exact ⟨A j, ⟨ψ, fun x => (hCoeffEqU x).normLeSingle hD hD', hContDiffAtIdentity_2⟩, fun row st side =>
        key D' hD' j (.inl (row, st, side)) (hA2 j row st side).2⟩
    · exact ⟨B j q, fun x => (hB1 j q x).normLeSingle hD hD', fun st v =>
        key D' hD' j (.inr (q, st, v)) (hB2 j q st v).2⟩

end
end ArithmeticProofFramework.DyadicCycleBound.LevelReduction
