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
import P.EffectiveAbelianVarieties.ThetaCharacteristics.Const
import P.EffectiveAbelianVarieties.QuasiPeriodicFunctions.SpecMap2

namespace ThetaCharacteristics.InrInlCondition

open AlgebraicNumberSetting

theorem evalIdentity_37 {Ω : Type} [Field Ω] {v v' : ℕ → Ω} (t : VarNatNegPairCases)
    (h : ∀ i ≤ t.encodeBound_2, v i = v' i) : t.eval v = t.eval v' := by
  induction t with
  | var i => exact h i (Nat.right_le_pair _ _)
  | nat n => rfl
  | add a b ia ib =>
    simp only [VarNatNegPairCases.eval]
    rw [ia fun i hi => h i (hi.trans ((Nat.left_le_pair _ _).trans (Nat.right_le_pair _ _))),
      ib fun i hi => h i (hi.trans ((Nat.right_le_pair _ _).trans (Nat.right_le_pair _ _)))]
  | mul a b ia ib =>
    simp only [VarNatNegPairCases.eval]
    rw [ia fun i hi => h i (hi.trans ((Nat.left_le_pair _ _).trans (Nat.right_le_pair _ _))),
      ib fun i hi => h i (hi.trans ((Nat.right_le_pair _ _).trans (Nat.right_le_pair _ _)))]
  | neg a ia =>
    simp only [VarNatNegPairCases.eval]
    rw [ia fun i hi => h i (hi.trans (Nat.right_le_pair _ _))]
  | inv a ia =>
    simp only [VarNatNegPairCases.eval]
    rw [ia fun i hi => h i (hi.trans (Nat.right_le_pair _ _))]

theorem getDLeEncodable (L : List ℕ) (i : ℕ) : L.getD i 0 ≤ Encodable.encode L := by
  induction L generalizing i with
  | nil => simp
  | cons a L ih =>
    rw [Encodable.encode_list_cons]
    cases i with
    | zero => exact (Nat.left_le_pair _ _).trans (Nat.le_succ _)
    | succ i => exact ((ih i).trans (Nat.right_le_pair _ _)).trans (Nat.le_succ _)

theorem isSaturatedIff {p : ℕ} [Fact p.Prime] (φ : BaseIntNotPairCases) {v v' : ℕ → PadicAlgCl p}
    (h : ∀ i ≤ φ.encodeBound_2, v i = v' i) : φ.IsSaturatedImpl p v ↔ φ.IsSaturatedImpl p v' := by
  have l := @Nat.left_le_pair
  have r := @Nat.right_le_pair
  induction φ generalizing v v' with
  | eq a b =>
    simp only [BaseIntNotPairCases.IsSaturatedImpl]
    rw [evalIdentity_37 a fun i hi => h i (hi.trans ((l _ _).trans (r _ _))),
      evalIdentity_37 b fun i hi => h i (hi.trans ((r _ _).trans (r _ _)))]
  | base a => simp only [BaseIntNotPairCases.IsSaturatedImpl]; rw [evalIdentity_37 a fun i hi => h i (hi.trans (r _ _))]
  | int a => simp only [BaseIntNotPairCases.IsSaturatedImpl]; rw [evalIdentity_37 a fun i hi => h i (hi.trans (r _ _))]
  | not φ ih => exact not_congr (ih fun i hi => h i (hi.trans (r _ _)))
  | and φ ψ i1Impl i2Impl =>
    exact and_congr (i1Impl fun i hi => h i (hi.trans ((l _ _).trans (r _ _))))
      (i2Impl fun i hi => h i (hi.trans ((r _ _).trans (r _ _))))
  | ex φ ih =>
    refine exists_congr fun x => ih fun i hi => ?_
    cases i with
    | zero => rfl
    | succ i => exact h i ((Nat.le_succ i).trans (hi.trans (r _ _)))
  | supportEqAlgebraMap L φ _ =>
    simp only [BaseIntNotPairCases.IsSaturatedImpl]
    rw [show (fun i => v (L.getD i 0)) = fun i => v' (L.getD i 0) from
      funext fun i => h _ ((getDLeEncodable L i).trans ((l _ _).trans (r _ _)))]

variable {A B : Type} [Primcodable A] [Primcodable B]

theorem isSaturatedIffGt {Q : primePadicAlgCl_3 A} (h : ComputableEncodeBoundCondition Q) {r : A → ℕ → ℕ}
    (hr : Computable fun x : A × ℕ => r x.1 x.2) :
    ComputableEncodeBoundCondition fun a p _ v => Q a p fun i => v (r a i) := by
  obtain ⟨φ, hφ, h⟩ := h
  have h0 : ComputableEncodeBoundCondition fun a p _ v => (φ a).IsSaturatedImpl p v := ⟨φ, hφ, fun _ _ _ _ => Iff.rfl⟩
  refine (h0.comp Computable.id (l := fun a => (List.range ((φ a).encodeBound_2 + 1)).map (r a))
    (affineHeightIdeal.map (affineHeightIdeal.computableGtRange (affineHeightIdeal.succImpl hφ)) hr)).computableInProof_5 fun a p _ v => ?_
  rw [h]
  refine isSaturatedIff _ fun i hi => ?_
  rw [List.getD_eq_getElem _ _ (by simpa using Nat.lt_succ_of_le hi)]
  simp

def encodableDecode (B : Type) [Primcodable B] [Inhabited B] (n : ℕ) : B :=
  (Encodable.decode n : Option B).getD default

theorem encodableDecodeEqB [Inhabited B] (b : B) : encodableDecode B (Encodable.encode b) = b := by simp [encodableDecode]

@[fun_prop] theorem computableGtEncodableDecode [Inhabited B] {f : A → ℕ} (hf : Computable f) :
    Computable fun a => encodableDecode B (f a) :=
  Computable.option_getD (Computable.decode.comp hf) (Computable.const _)

variable {l : ℕ} [Fact l.Prime] [Primcodable AlgebraicNumbers] (e : AlgebraicNumbers →+* PadicAlgCl l)

abbrev padicAlgCl (l : ℕ) [Fact l.Prime] := ℕ → ℕ → PadicAlgCl l

noncomputable def normLeBoundedContinuousFunction (V : padicAlgCl l) (n : ℕ) : PadicAlgCl l :=
  Nat.casesOn n.unpair.1 (e (encodableDecode AlgebraicNumbers n.unpair.2)) fun s => V s n.unpair.2

variable {e} {P Q : A → padicAlgCl l → Prop} {F G : A → padicAlgCl l → PadicAlgCl l}
  {Z Z' : A → padicAlgCl l → List (PadicAlgCl l)}
end ThetaCharacteristics.InrInlCondition
