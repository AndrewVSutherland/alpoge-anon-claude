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
import P.EffectiveAbelianVarieties.ThetaCharacteristics.EffectiveForm
import P.EffectiveAbelianVarieties.QuasiPeriodicFunctions.ComputablePredComputable

namespace AlgebraicNumberSetting.affineHeightIdeal

variable {α β : Type} [Primcodable α] [Primcodable β]

theorem matrixIdentity_54 {r : α → β → Prop} (hr : ComputablePred fun x : α × β => r x.1 x.2)
    (h : ∀ a, ∃ b, r a b) : ∃ f : α → β, Computable f ∧ ∀ a, r a (f a) := by
  classical
  let P : α → ℕ → Prop := fun a n => ∃ b ∈ (Encodable.decode n : Option β).toList, r a b
  have hP : ComputablePred fun x : α × ℕ => P x.1 x.2 :=
    computablePredGt_4 (r := fun (x : α × ℕ) b => r x.1 b) (computablePredGt hr (g := fun y : (α × ℕ) × β => (y.1.1, y.2))
      (by fun_prop))
      (Primrec.optionToList.to_comp.comp (Computable.decode.comp Computable.snd))
  have ex : ∀ a, ∃ n, P a n := fun a => by
    obtain ⟨b, hb⟩ := h a
    exact ⟨Encodable.encode b, b, by simp, hb⟩
  choose f h1 h2 using fun a => Nat.find_spec (ex a)
  refine ⟨f, Computable.option_some_iff.1
    ((Computable.decode.comp (Computable.find hP ex)).of_eq fun a => ?_), h2⟩
  simpa using h1 a

class PrimcodableAlgebraicNumbersClass [Primcodable AlgebraicNumbers] : Prop where
  add : Computable₂ fun a b : AlgebraicNumbers => a + b
  mul : Computable₂ fun a b : AlgebraicNumbers => a * b

variable [Primcodable AlgebraicNumbers]

structure _root_.AlgebraicNumberSetting.ComputableAlgebraicNumbersSatData (e : primeAlgebraicNumbers) : Prop where
  add : Computable₂ fun a b : AlgebraicNumbers => a + b
  mul : Computable₂ fun a b : AlgebraicNumbers => a * b
  sat : ComputablePred fun x : (ℕ × ℕ) × List AlgebraicNumbers => ∃ (_ : Fact x.1.1.Prime) (φ : BaseIntNotPairCases),
    φ.encodeBound_2 = x.1.2 ∧ φ.IsSaturatedImpl x.1.1 fun i => e x.1.1 (x.2.getD i 0)

theorem _root_.AlgebraicNumberSetting.ComputableAlgebraicNumbersSatData.rootSubalgebraMatrix {e : primeAlgebraicNumbers} (he : ComputableAlgebraicNumbersSatData e) : PrimcodableAlgebraicNumbersClass := ⟨he.add, he.mul⟩

variable [PrimcodableAlgebraicNumbersClass] {f g : α → AlgebraicNumbers}

@[fun_prop] theorem computableGtAdd_2 (hf : Computable f) (hg : Computable g) : Computable fun a => f a + g a :=
  PrimcodableAlgebraicNumbersClass.add.comp hf hg

@[fun_prop] theorem computableGtMul_2 (hf : Computable f) (hg : Computable g) : Computable fun a => f a * g a :=
  PrimcodableAlgebraicNumbersClass.mul.comp hf hg

@[fun_prop] theorem computableGt_4 (hf : Computable f) : Computable fun a => (f a)⁻¹ := by
  obtain ⟨i, h1, h2⟩ := matrixIdentity_54 (r := fun a b : AlgebraicNumbers => a * b = 1 ∨ a = 0 ∧ b = 0)
    (computablePredGt_5 (computablePredIdentity (by fun_prop) (by fun_prop))
      (computablePredGt_2 (computablePredIdentity (by fun_prop) (by fun_prop)) (computablePredIdentity (by fun_prop) (by fun_prop))))
    fun a => ⟨a⁻¹, by by_cases h : a = 0 <;> simp [h]⟩
  refine (h1.comp hf).of_eq fun a => ?_
  rcases h2 (f a) with h | h
  · exact eq_inv_of_mul_eq_one_right h
  · rw [h.2, h.1, inv_zero]

@[fun_prop] theorem computableGtPow_6 (hf : Computable f) {n : α → ℕ} (hn : Computable n) :
    Computable fun a => f a ^ n a :=
  (iterate (h := fun a x => f a * x) (by fun_prop) hn (const 1)).of_eq fun a => by simp

@[fun_prop] theorem computableGtSum_3 {l : α → List AlgebraicNumbers} (hl : Computable l) : Computable fun a => (l a).sum :=
  (foldr hl (h := fun _ b s => b + s) (s := fun _ => 0) (by fun_prop) (by fun_prop)).of_eq
    fun a => by induction l a <;> simp [*]

end AlgebraicNumberSetting.affineHeightIdeal
