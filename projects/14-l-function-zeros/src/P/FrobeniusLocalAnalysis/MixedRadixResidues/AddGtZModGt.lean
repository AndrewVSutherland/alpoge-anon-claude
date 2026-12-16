module

public import P.FrobeniusLocalAnalysis.MixedRadixResidues.SubmoduleExpIdentity
public import P.FrobeniusLocalAnalysis.LowDigitEstimates.DistLePow4
public import P.FrobeniusLocalAnalysis.IntegralBasisDigits.InfinitePlaceLeCard
public import P.FrobeniusLocalAnalysis.LowDigitEstimates.ZModLePow
public import P.GaloisPrimeEstimates.ResidueMeasureConditions.QBound
public import P.Framework.PrimePowerFiltrations.LiftingModels.EqvPerm

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinLSeries.LocalResolutionData
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction IsCompleteCAT0 ZeroFreeHalfPlane ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace IsGaloisNeZeroTheory_3

theorem cardBound_190 (E : LocalResolutionData L) (hc : 1 ≤ E.matrixInProof_11) (hZT : E.Z ≤ E.sc.T) :
    (Fintype.card E.w.D : ℝ) / (E.Υ : ℝ) ≤ E.sc.τ / 8 := by
  have hT : (100 : ℝ) ≤ E.sc.T := E.sc.tEqLeSelfPowLe
  have hArithmeticActionMemSubmodule : E.g.β⁻¹ ≤ E.sc.τ := E.logBound.1.1.2
  have hPowBound_72 : E.sc.T ^ E.matrixInProof_11 ≤ E.g.β := E.logBound.1.2.2.2.1
  have hLoBound_3 : (E.g.β * E.sc.T) ^ E.matrixInProof_11 ≤ E.sc.lo := E.logBound.1.2.2.2.2.1
  have hAddBound_15 : 1 ≤ E.g.β := le_trans (one_le_pow₀ (by linarith)) hPowBound_72
  have logInProof_149 : E.g.β * E.sc.T ≤ E.sc.lo :=
    le_trans (le_self_pow₀ (by nlinarith) (by omega)) hLoBound_3
  have hOneBound_29 : E.sc.lo ^ 2 ≤ (E.Υ : ℝ) := by
    have := E.hPowBound_9
    unfold LocalResolutionData.Υ
    push_cast
    exact this
  have hZImpl : (100 : ℝ) ≤ E.Z := E.hZBound
  have hd : (Fintype.card E.w.D : ℝ) ≤ E.Z := by
    have h1 : Fintype.card E.w.D < 5 ^ Fintype.card E.w.D := Nat.lt_pow_self (by norm_num)
    have h2 : (5 : ℝ) ^ Fintype.card E.w.D ≤ ((E.p.1.P : ℕ) : ℝ) ^ Fintype.card E.w.D :=
      pow_le_pow_left₀ (by norm_num) (by exact_mod_cast E.mBound) _
    have h3 : (Fintype.card E.w.D : ℝ) < 5 ^ Fintype.card E.w.D := by exact_mod_cast h1
    linarith [E.pow_le]
  have filterInProof_54 : 0 < E.g.β := by linarith
  have inlInProof_57 : 0 ≤ E.sc.τ := le_trans (inv_pos.2 filterInProof_54).le hArithmeticActionMemSubmodule
  have hlo : 0 < E.sc.lo := by nlinarith
  have hPowEqPowPos_13 : (0 : ℝ) < (E.Υ : ℝ) := lt_of_lt_of_le (by positivity) hOneBound_29
  have h1 : E.g.β⁻¹ * (E.g.β * E.sc.T) ^ 2 ≤ E.sc.τ * (E.Υ : ℝ) :=
    mul_le_mul hArithmeticActionMemSubmodule (le_trans (pow_le_pow_left₀ (by positivity) logInProof_149 2) hOneBound_29) (by positivity) inlInProof_57
  have h2 : E.g.β⁻¹ * (E.g.β * E.sc.T) ^ 2 = (E.g.β⁻¹ * E.g.β) * E.g.β * E.sc.T ^ 2 := by ring
  rw [inv_mul_cancel₀ filterInProof_54.ne', one_mul] at h2
  have h3 : E.sc.T ^ 2 ≤ E.g.β * E.sc.T ^ 2 := le_mul_of_one_le_left (by positivity) hAddBound_15
  rw [div_le_div_iff₀ hPowEqPowPos_13 (by norm_num)]
  nlinarith

theorem zModReprGt (E : LocalResolutionData L) {q q' : ℕ} (X : MixedSampleSpace → expIdentity E.w.D q) (Y : MixedSampleSpace → expIdentity E.w.D q') :
    computableGtSub X Y = E.w.submoduleSubfieldZMod 1 X ((fun y => -lieLeNorm (E.w.linearIndependentMemSubmodule 1) y) ∘ Y) := by
  funext o j
  show X o j - (((Y o j).val : ℕ) : ZMod q) =
    X o j + (((E.w.linearIndependentMemSubmodule 1).repr (-lieLeNorm (E.w.linearIndependentMemSubmodule 1) (Y o)) j : ℤ) : ZMod q)
  rw [map_neg, Finsupp.neg_apply, E.w.reprIdentity_5 1]
  push_cast
  ring

theorem qBound_8 (E : LocalResolutionData L) {q : ℕ} [NeZero q] (y : expIdentity E.w.D q) :
    univSup_2 (E.w.linearIndependentMemSubmodule 1) (-lieLeNorm (E.w.linearIndependentMemSubmodule 1) y) ≤ q := by
  unfold univSup_2
  refine Finset.sup_le fun j _ => ?_
  rw [map_neg, Finsupp.neg_apply, E.w.reprIdentity_5 1, Int.natAbs_neg, Int.natAbs_natCast]
  exact (ZMod.val_lt _).le

theorem indepIffMono {ι D : Type} [Fintype ι] [DecidableEq ι] [Fintype D] [DecidableEq D] {q q' : ι → ℕ}
    [∀ i, NeZero (q i)] [∀ i, NeZero (q' i)] {X : ∀ i, MixedSampleSpace → expIdentity D (q i)} {Y : ∀ i, MixedSampleSpace → expIdentity D (q' i)}
    (h : IsUniformLocal (fun ω => ((fun i => X i ω), (fun i => Y i ω)))) (i : ι) : IsUniformLocal (pairVariables (X i) (Y i)) := by
  obtain ⟨hX, hY, hXY⟩ := indepIff.1 (show IsUniformLocal (pairVariables (fun ω i => X i ω) (fun ω i => Y i ω)) from h)
  exact indepIff.2 ⟨(iffCardSubmoduleIndep.1 hX).1 i, (iffCardSubmoduleIndep.1 hY).1 i,
    hXY.mono (fun ω ω' e => congrFun e i) (fun ω ω' e => congrFun e i)⟩

theorem addGtZModGt {ι D : Type} [Fintype ι] [DecidableEq ι] [Fintype D] [DecidableEq D] {q q' : ι → ℕ}
    [∀ i, NeZero (q i)] [∀ i, NeZero (q' i)] {X : ∀ i, MixedSampleSpace → expIdentity D (q i)} {Y : ∀ i, MixedSampleSpace → expIdentity D (q' i)}
    (h : IsUniformLocal (fun ω => ((fun i => X i ω), (fun i => Y i ω)))) :
    IsUniformLocal (pairVariables (fun ω i => computableGtSub (X i) (Y i) ω) (fun ω i => Y i ω)) := by
  have h' := IsUniformLocal.addGt (show IsUniformLocal (pairVariables (fun ω i => X i ω) (fun ω i => Y i ω)) from h)
    (fun y i j => -(((y i j).val : ℕ) : ZMod (q i)))
  have e : (fun ω i => computableGtSub (X i) (Y i) ω) =
      fun ω => (fun i => X i ω) + (fun y i j => -(((y i j).val : ℕ) : ZMod (q i))) (fun i => Y i ω) := by
    funext ω i j
    simp only [computableGtSub, Pi.add_apply, sub_eq_add_neg]
  rw [e]
  exact h'

end IsGaloisNeZeroTheory_3

end ArtinLSeries.LocalResolutionData

end
