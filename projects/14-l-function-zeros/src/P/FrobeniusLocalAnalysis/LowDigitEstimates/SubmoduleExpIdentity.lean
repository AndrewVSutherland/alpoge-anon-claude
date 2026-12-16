module

public import P.FrobeniusLocalAnalysis.LowDigitEstimates.ToExtNeZero

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinLSeries.LocalResolutionData.ReduceCtorEqCastEqValTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction IsCompleteCAT0 ZeroFreeHalfPlane ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

def expIdentity_219 {D μ : Type} (q : Option μ → ℕ) (v : ∀ i, expIdentity D (q i)) : ∀ i, expIdentity D (q i)
  | none => v none
  | some k => v (some k) + fun j => (((v none j).val : ℕ) : ZMod (q (some k)))

def expIdentity_224 {D μ : Type} (q : Option μ → ℕ) (v : ∀ i, expIdentity D (q i)) : ∀ i, expIdentity D (q i)
  | none => v none
  | some k => v (some k) - fun j => (((v none j).val : ℕ) : ZMod (q (some k)))

def zMod_26 (D : Type) {μ : Type} (q : Option μ → ℕ) : (∀ i, expIdentity D (q i)) ≃ (∀ i, expIdentity D (q i)) where
  toFun := expIdentity_219 q
  invFun := expIdentity_224 q
  left_inv v := by
    funext i
    cases i with
    | none => rfl
    | some k => simp [expIdentity_219, expIdentity_224]
  right_inv v := by
    funext i
    cases i with
    | none => rfl
    | some k => simp [expIdentity_219, expIdentity_224]

def submoduleExpIdentity_25 (E : LocalResolutionData L) {μ : Type} {q : Option μ → ℕ} (V : ∀ i, MixedSampleSpace → expIdentity E.w.D (q i)) :
    ∀ i, MixedSampleSpace → expIdentity E.w.D (q i)
  | none => V none
  | some k => E.coeffIdentity (V (some k)) (V none)

theorem submoduleIndepZMod (E : LocalResolutionData L) {μ : Type} [Fintype μ] [DecidableEq μ] {q : Option μ → ℕ}
    [∀ i, NeZero (q i)] {V : ∀ i, MixedSampleSpace → expIdentity E.w.D (q i)} (hV : E.LocalResolutionDataCondition V) : E.LocalResolutionDataCondition (submoduleExpIdentity_25 E V) := by
  have h := ExportDependsOnTheory.submoduleIndep hV (zMod_26 E.w.D q)
  have he : (fun o i => submoduleExpIdentity_25 E V i o) = fun o => zMod_26 E.w.D q (fun i => V i o) := by
    funext o i
    cases i with
    | none => rfl
    | some k => rfl
  unfold LocalResolutionData.LocalResolutionDataCondition
  rw [he]
  exact h

theorem finrankBoundEqZMod (E : LocalResolutionData L) (r : ℕ) {q : ℕ} (X : MixedSampleSpace → expIdentity E.w.D q) (o : MixedSampleSpace) (j : E.w.D) :
    E.finrankBound r X o j = (((X o j).val : ℕ) : ZMod (E.P ^ r)) := by
  simp only [LocalResolutionData.finrankBound, expIdentity_2, QuantitativeImpl.PairMemDomUpperData.submoduleInProof_5]
  rw [ZeroFreeHalfPlane.Field.lieLeNorm, Module.Basis.repr_sum_self, Int.cast_natCast]

theorem finrankBoundIdentity_32 (E : LocalResolutionData L) {μ : Type} {q : Option μ → ℕ} [∀ i, NeZero (q i)]
    (V : ∀ i, MixedSampleSpace → expIdentity E.w.D (q i)) (r : ℕ) (k : μ) (hq : E.P ^ r ∣ q (some k)) (o : MixedSampleSpace) :
    E.finrankBound r (submoduleExpIdentity_25 E V (some k)) o = E.finrankBound r (V (some k)) o + E.finrankBound r (V none) o := by
  funext j
  simp only [finrankBoundEqZMod, Pi.add_apply]
  have hc : ∀ a : ZMod (q (some k)), ((a.val : ℕ) : ZMod (E.P ^ r)) = ZMod.castHom hq (ZMod (E.P ^ r)) a := by
    intro a
    rw [ZMod.castHom_apply, ZMod.cast_eq_val]
  rw [hc, hc, show submoduleExpIdentity_25 E V (some k) o j = V (some k) o j + (((V none o j).val : ℕ) : ZMod (q (some k)))
    from rfl, map_add, map_natCast]

theorem finrankBoundIdentity_18 (E : LocalResolutionData L) {μ : Type} [Fintype μ] [DecidableEq μ] {q : Option μ → ℕ}
    (X : ∀ i, MixedSampleSpace → expIdentity E.w.D (q i)) (r : ℕ) (o : MixedSampleSpace) :
    E.submoduleExpIdentity_6 (matrixInProof_183 μ) r X none o = E.finrankBound r (X none) o := by
  simp only [LocalResolutionData.submoduleExpIdentity_6, LocalResolutionData.matrixInProof_183]
  rw [Finset.sum_eq_single none]
  · simp
  · intro b _ hb
    simp [Ne.symm hb]
  · simp

theorem finrankBoundIdentity_23 (E : LocalResolutionData L) {μ : Type} [Fintype μ] [DecidableEq μ] {q : Option μ → ℕ}
    (X : ∀ i, MixedSampleSpace → expIdentity E.w.D (q i)) (r : ℕ) (k : μ) (o : MixedSampleSpace) :
    E.submoduleExpIdentity_6 (matrixInProof_183 μ) r X (some k) o = E.finrankBound r (X (some k)) o + E.finrankBound r (X none) o := by
  simp only [LocalResolutionData.submoduleExpIdentity_6, LocalResolutionData.matrixInProof_183]
  rw [Fintype.sum_option]
  simp only [reduceCtorEq, false_or, ne_eq, not_false_eq_true, true_and, ite_true, one_smul, Option.some.injEq]
  rw [Finset.sum_eq_single k]
  · simp [add_comm]
  · intro b _ hb
    simp [Ne.symm hb]
  · simp

theorem unfoldMeasureRealMonoLe_3 {A B : MixedSampleSpace → Prop} (h : ∀ o, A o → B o) : eventProbability A ≤ eventProbability B :=
  measureReal_mono (fun o ho => h o ho)

theorem addBound_10 (A B : MixedSampleSpace → Prop) : eventProbability (fun o => A o ∨ B o) ≤ eventProbability A + eventProbability B :=
  measureReal_union_le _ _

end ArtinLSeries.LocalResolutionData.ReduceCtorEqCastEqValTheory

end
