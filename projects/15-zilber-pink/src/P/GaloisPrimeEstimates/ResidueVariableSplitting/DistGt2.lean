module
public import P.GaloisPrimeEstimates.ScaleParameters.RangeIoi
public import P.GaloisPrimeEstimates.ScaleParameters.ResDistSmul
public import P.EntropyEstimates.ScaleWindowEstimates.BinEntropyLeMul
public import P.ResidueConePoints.ProfileSpans.ValuePos
public import P.GaloisPrimeEstimates.ScaleParameters.ValCastOfLtReal

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroFreeHalfPlane
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.RadialMetricAction

variable (w : PairMemDomUpperData) {sc : UltrafilterTendstoAtTopRepData}

theorem PairMemDomUpperData.matrixNonneg_9 (P : Nat.Primes) {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : MeasurableCondition n a)
    {E : MixedSampleSpace → ZMod ((P : ℕ) ^ n)} (hE : IsUniformLocal E) {Γ : Type} {Z : MixedSampleSpace → Γ} (hZImpl : Loc Z) :
    0 ≤ conePairing (w.coneImpl P n a E) (entropyFiltration (w.A.res P) Z) := by
  unfold PairMemDomUpperData.coneImpl
  split_ifs with h
  · rw [← (w.core P).rangeStepEq hZImpl, ((w.core P).isometryDistEqEq_2 _ _).1]
    exact ZeroFreeHalfPlane.Cone.valuePos_11 (w.sys P h) ha hE ((submoduleMatrix_3 hZImpl).impMono hZImpl)
  · simp

theorem PairMemDomUpperData.AtTopMeasureCondition.existsSubmoduleZMod_4 {q : ℕ} [NeZero q] {a : ℕ → ℝ → ℝ≥0} (J : w.AtTopMeasureCondition sc q a) {X : MixedSampleSpace → ZMod q}
    (hX : IsUniformLocal X) {P : Nat.Primes} (hP : P ∈ sc.ω.S) :
    ∃ E : MixedSampleSpace → ZMod ((P : ℕ) ^ sc.n), ZModCondition_2 sc.τ E (lieLeNorm X) := by
  haveI : NeZero ((P : ℕ) ^ sc.n) := ⟨pow_ne_zero _ P.2.ne_zero⟩
  obtain ⟨E, hE⟩ := zModLePow (m := (P : ℕ) ^ sc.n) hX
  refine ⟨E, hE.mono ?_⟩
  have hq : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hPY : (P : ℝ) ≤ sc.Y := (sc.existsComputableEffectiveCase P hP).2
  have hP0 : (0 : ℝ) ≤ P := by positivity
  have hSumMemRange : ((P : ℕ) ^ sc.n : ℕ) ≤ sc.Y ^ sc.n := by
    push_cast
    exact pow_le_pow_left₀ hP0 hPY _
  have prodMulDistribHprod := J.hat
  have hτ := sc.valuePos_2
  rw [div_le_iff₀ hq]
  have hY0Impl : 0 ≤ sc.Y ^ sc.n := le_trans (by positivity) hSumMemRange
  push_cast at hSumMemRange ⊢
  nlinarith

theorem PairMemDomUpperData.powLeMatrix_2 {x x' : w.A.M.F} {R R' B B' e e' δ S K η ε : ℝ} (hx : w.IsHomogeneousSubalgebraCondition x R B e)
    (hx' : w.IsHomogeneousSubalgebraCondition x' R' B' e') (hδ : 0 < δ) (hS : R + 2 * δ ≤ S) (hS' : R' + 2 * δ ≤ S) (hK : 0 < K)
    (ω : TotalDegreeRegularCondition) (h : ω.EvalGtNcardCondition ε fun P => dist (w.A.reduceFiltration P x) (w.A.reduceFiltration P x') ≤ η)
    (hε : ε + (B + B' + 2000 * S * (2 * S / δ)) / (K * ω.Λ) < 1) :
    (radius x ^ 2 + radius x' ^ 2 - (η + 2 * (e + e' + 4 * δ) + √(8 * S * K)) ^ 2) / 2 ≤ conePairing x x' := by
  have hd := w.distLeSqrt hx hx' hδ hS hS' hK ω h hε
  have hsq : dist x x' ^ 2 ≤ (η + 2 * (e + e' + 4 * δ) + √(8 * S * K)) ^ 2 :=
    pow_le_pow_left₀ dist_nonneg hd 2
  show _ ≤ (radius x ^ 2 + radius x' ^ 2 - dist x x' ^ 2) / 2
  linarith

theorem PairMemDomUpperData.AtTopMeasureCondition.distGt_2 {q : ℕ} [NeZero q] {a : ℕ → ℝ → ℝ≥0} (J : w.AtTopMeasureCondition sc q a)
    {X : MixedSampleSpace → ZMod q} (hX : IsUniformLocal X) {Γ : Type} {Z : MixedSampleSpace → Γ} (hZImpl : Loc Z) :
    sc.ω.EvalGtNcardCondition sc.e fun P => dist (w.A.reduceFiltration P (J.Y X)) (w.A.reduceFiltration P (entropyFiltration w.A.toGaussianGeometry Z)) ≤
      sc.e + √((radius (J.Y X) + sc.e) ^ 2 + H Z) := by
  have hN : sc.ω.EvalGtNcardCondition sc.e _ := J.names X hX
  refine TotalDegreeRegularCondition.EvalGtNcardCondition.mono _ hN le_rfl ?_
  intro P hP hQ
  obtain ⟨E, hE⟩ := J.existsSubmoduleZMod_4 w hX hP
  have h1 := hQ E hE
  rw [resIdentity_4 P hZImpl]
  have hpos := w.matrixNonneg_9 P J.of_applyInProof hE.valuationIdentity_2 hZImpl
  have hAddBound_16 : radius (entropyFiltration (w.A.res P) Z) ^ 2 = H Z := radius_sq_entropyFiltration_eq_entropy hZImpl
  have hr : radius (w.A.reduceFiltration P (J.Y X)) = radius (J.Y X) := ArithmeticGaussianGeometry.resIdentity_3 P _
  have hnc : radius (w.coneImpl P sc.n a E) ≤ radius (J.Y X) + sc.e := by
    have htriImpl := dist_triangle (w.coneImpl P sc.n a E) (w.A.reduceFiltration P (J.Y X)) 0
    have h1Impl : dist (w.coneImpl P sc.n a E) (w.A.reduceFiltration P (J.Y X)) ≤ sc.e := by rw [dist_comm]; exact h1
    have hc0 : radius (w.coneImpl P sc.n a E) = dist (w.coneImpl P sc.n a E) 0 := rfl
    have hr0 : radius (w.A.reduceFiltration P (J.Y X)) = dist (w.A.reduceFiltration P (J.Y X)) 0 := rfl
    linarith
  have hdc : dist (w.coneImpl P sc.n a E) (entropyFiltration (w.A.res P) Z) ≤ √((radius (J.Y X) + sc.e) ^ 2 + H Z) := by
    apply Real.le_sqrt_of_sq_le
    rw [integrableOnEqIoi]
    have h0 := valueNonneg (w.coneImpl P sc.n a E)
    nlinarith
  calc dist (w.A.reduceFiltration P (J.Y X)) (entropyFiltration (w.A.res P) Z)
      ≤ dist (w.A.reduceFiltration P (J.Y X)) (w.coneImpl P sc.n a E) + dist (w.coneImpl P sc.n a E) (entropyFiltration (w.A.res P) Z) :=
        dist_triangle _ _ _
    _ ≤ sc.e + √((radius (J.Y X) + sc.e) ^ 2 + H Z) := add_le_add h1 hdc

end ZeroFreeHalfPlane
