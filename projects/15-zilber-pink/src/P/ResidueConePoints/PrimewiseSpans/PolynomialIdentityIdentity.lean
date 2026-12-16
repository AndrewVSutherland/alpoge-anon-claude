module
public import P.ResidueConePoints.PrimewiseSpans.InlIdentity
public import P.ResidueConePoints.PrimewiseSpans.DistEqCone
public import P.ResidueConePoints.PrimewiseSpans.MeasurableConditionCardCondition
public import P.ResidueConePoints.PrimewiseSpans.DistLeLog
public import P.ResidueConePoints.ProfileSpans.ValuePos
public import P.GaloisPrimeEstimates.ScaleParameters.ValCastOfLtReal
public import P.Framework.SubmoduleSystems.CAT0Geometry.TendstoLimUnderEqGe2

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroFreeHalfPlane
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction

variable {σ : Type} [Fintype σ] [DecidableEq σ]

theorem measurableCondition_3 (n : ℕ) : MeasurableCondition n 0 :=
  ⟨fun _ => measurable_const, ⟨0, fun _ _ => le_rfl⟩, fun _ _ => le_rfl, fun _ _ => rfl⟩

private theorem unfoldMeasureRealMonoLe {A B : MixedSampleSpace → Prop} (h : ∀ o, A o → B o) : eventProbability A ≤ eventProbability B :=
  measureReal_mono fun o ho => h o ho

theorem posGt {τ : Type} [Fintype τ] [DecidableEq τ] {m : ℕ} [NeZero m] {i : τ → σ}
    (hi : Function.Injective i) {E : σ → MixedSampleSpace → ZMod m} (hE : IsUniformLocal fun o α => E α o) :
    IsUniformLocal fun o β => E (i β) o := by
  let f : (σ → ZMod m) →+ (τ → ZMod m) :=
    { toFun := fun x β => x (i β), map_zero' := rfl, map_add' := fun _ _ => rfl }
  have hf : Function.Surjective f := fun y =>
    ⟨Function.extend i y 0, funext fun β => hi.extend_apply y 0 β⟩
  exact hE.comp (cardEqFintypeCardCardSubtype f hf)

theorem quantitativeInProof_10 {m : ℕ} [NeZero m] {E : σ → MixedSampleSpace → ZMod m} (hE : IsUniformLocal fun o α => E α o) (α : σ) :
    IsUniformLocal (E α) :=
  (iffCardSubmoduleIndep.mp hE).1 α

theorem polynomialIdentityEqZMod {P : Nat.Primes} {j n : ℕ} (hjn : j ≤ n) (x : ZMod ((P : ℕ) ^ n)) :
    lowDigits (P : ℕ) j x = ZMod.castHom (pow_dvd_pow (P : ℕ) hjn) (ZMod ((P : ℕ) ^ j)) x := by
  rw [ZMod.castHom_apply, ZMod.cast_eq_val]; rfl

theorem polynomialIdentityEqZMod_3 {P : Nat.Primes} {j n : ℕ} (hjn : j ≤ n) (z : ℤ) :
    lowDigits (P : ℕ) j ((z : ZMod ((P : ℕ) ^ n))) = (z : ZMod ((P : ℕ) ^ j)) := by
  rw [polynomialIdentityEqZMod hjn, map_intCast]

theorem polynomialIdentity_4 {P : Nat.Primes} {j n : ℕ} (hjn : j ≤ n) {E : σ → MixedSampleSpace → ZMod ((P : ℕ) ^ n)}
    (hE : IsUniformLocal fun o α => E α o) : IsUniformLocal fun o α => lowDigits (P : ℕ) j (E α o) := by
  let g := ZMod.castHom (pow_dvd_pow (P : ℕ) hjn) (ZMod ((P : ℕ) ^ j))
  let f : (σ → ZMod ((P : ℕ) ^ n)) →+ (σ → ZMod ((P : ℕ) ^ j)) :=
    { toFun := fun x α => g (x α), map_zero' := by ext; simp, map_add' := fun _ _ => by ext; simp }
  have hf : Function.Surjective f := fun y =>
    ⟨fun α => (ZMod.ringHom_surjective g (y α)).choose,
      funext fun α => (ZMod.ringHom_surjective g (y α)).choose_spec⟩
  have := hE.comp (cardEqFintypeCardCardSubtype f hf)
  have e : (fun o α => lowDigits (P : ℕ) j (E α o)) = f ∘ fun o α => E α o := by
    funext o α; exact polynomialIdentityEqZMod hjn _
  rw [e]; exact this

theorem SubmoduleCondition_2.polynomialIdentity {P : Nat.Primes} {j n : ℕ} (hjn : j ≤ n) {t : ℝ} {E : σ → MixedSampleSpace → ZMod ((P : ℕ) ^ n)}
    {V : σ → MixedSampleSpace → ℤ} (h : SubmoduleCondition_2 t E V) : SubmoduleCondition_2 t (fun α o => lowDigits (P : ℕ) j (E α o)) V := by
  refine ⟨polynomialIdentity_4 hjn h.1, fun α => le_trans ?_ (h.2 α)⟩
  refine unfoldMeasureRealMonoLe fun o hA hB => hA ?_
  simp only [submoduleInProof_2] at hB ⊢
  rw [hB]; exact polynomialIdentityEqZMod_3 hjn _

theorem PairMemDomUpperData.polynomialIdentityIdentity_11 (w : PairMemDomUpperData) (P : Nat.Primes) {j n : ℕ} (hjn : j ≤ n) {a : σ → ℕ → ℝ → ℝ≥0}
    (ha : ∀ α, MeasurableCondition j (a α)) {E : σ → MixedSampleSpace → ZMod ((P : ℕ) ^ n)} (hE : IsUniformLocal fun o α => E α o) :
    w.lNeCard P n a E = w.lNeCard P j a (fun α o => lowDigits (P : ℕ) j (E α o)) := by
  unfold PairMemDomUpperData.lNeCard
  congr 1
  funext α
  unfold PairMemDomUpperData.coneImpl
  split_ifs with h
  · exact congrArg _ (Cone.submoduleMatrixEqSpanRange (w.sys P h) (ha α) hjn (quantitativeInProof_10 hE α)).2
  · rfl

end ZeroFreeHalfPlane
