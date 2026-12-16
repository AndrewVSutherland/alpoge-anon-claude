module
public import P.GaloisPrimeEstimates.ResidueMeasureConditions.SubmoduleZModCondition
public import P.GaloisPrimeEstimates.ResidueMeasureConditions.ValCastOfLtReal
public import P.GaloisPrimeEstimates.ResidueMeasureConditions.AttachDifNeg
public import P.GaloisPrimeEstimates.ModulusChanges.AttachHS
public import P.GaloisPrimeEstimates.ResidueVariableSplitting.DistGt2

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : PairMemDomUpperData L) {sc : UltrafilterTendstoAtTopRepData}

theorem PairMemDomUpperData.matrixNonneg_9 (P : Nat.Primes) {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : MeasurableCondition n a)
    {E : MixedSampleSpace → ZMod ((P : ℕ) ^ n)} (hE : IsUniformLocal E) {Γ : Type} {Z : MixedSampleSpace → Γ} (hZImpl : Loc Z) :
    0 ≤ conePairing (w.derivationInProof.coneImpl P n a E) (entropyFiltration (w.A.res P) Z) := by
  exact w.derivationInProof.matrixNonneg_9 P ha hE hZImpl

theorem PairMemDomUpperData.AtTopMeasureCondition.existsSubmoduleZMod_4 {β : L ≃ₐ[ℚ] L} {q : ℕ} [NeZero q] {a : ℕ → ℝ → ℝ≥0} (J : w.AtTopMeasureCondition sc β q a)
    {X : MixedSampleSpace → expIdentity w.D q} (hX : IsUniformLocal X) {P : Nat.Primes} (hP : P ∈ sc.ω.S) :
    ∃ E : MixedSampleSpace → ZMod ((P : ℕ) ^ sc.n), w.DigitsCondition P sc.n sc.τ E (w.submoduleInProof_5 β X) := by
  haveI : NeZero ((P : ℕ) ^ sc.n) := ⟨pow_ne_zero _ P.2.ne_zero⟩
  obtain ⟨E, hE⟩ := w.zModLePow (J.subalgebraInProof_10 hP) (n := sc.n) (β := β) hX
  refine ⟨E, hE.mono ?_⟩
  have hq : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hPY : (P : ℝ) ≤ sc.Y := (sc.existsComputableEffectiveCase P hP).2
  have hP0 : (0 : ℝ) ≤ P := by positivity
  have hSumMemRange : ((P : ℕ) ^ sc.n : ℕ) ≤ sc.Y ^ sc.n := by
    push_cast
    exact pow_le_pow_left₀ hP0 hPY _
  have prodMulDistribHprod := J.hat
  have hd : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast w.oneLeCard
  rw [div_le_iff₀ hq]
  have hY0Impl : 0 ≤ sc.Y ^ sc.n := le_trans (by positivity) hSumMemRange
  push_cast at hSumMemRange ⊢
  nlinarith

theorem PairMemDomUpperData.powLeMatrix_2 {x x' : w.W.M.F} {R R' B B' e e' δ S K η ε : ℝ} (hx : w.IsHomogeneousSubalgebraCondition x R B e)
    (hx' : w.IsHomogeneousSubalgebraCondition x' R' B' e') (hδ : 0 < δ) (hS : R + 2 * δ ≤ S) (hS' : R' + 2 * δ ≤ S) (hK : 0 < K)
    (ω : TotalDegreeRegularCondition) (hω : w.subalgebraInProof ω) (h : ω.EvalGtNcardCondition ε fun P => dist (w.polynomialIdentity P x) (w.polynomialIdentity P x') ≤ η)
    (hε : ε + (Fintype.card w.D : ℝ) * (B + B' + w.algebraMapInProof * S * (2 * S / δ)) / (K * ω.Λ) < 1) :
    (radius x ^ 2 + radius x' ^ 2 - (η + 2 * (e + e' + 4 * δ) + √(8 * S * K)) ^ 2) / 2 ≤ conePairing x x' := by
  have hd := w.distLeSqrt hx hx' hδ hS hS' hK ω hω h hε
  have hsq : dist x x' ^ 2 ≤ (η + 2 * (e + e' + 4 * δ) + √(8 * S * K)) ^ 2 :=
    pow_le_pow_left₀ dist_nonneg hd 2
  show _ ≤ (radius x ^ 2 + radius x' ^ 2 - dist x x' ^ 2) / 2
  linarith

theorem PairMemDomUpperData.AtTopMeasureCondition.distGt_2 {β : L ≃ₐ[ℚ] L} {q : ℕ} [NeZero q] {a : ℕ → ℝ → ℝ≥0}
    (J : w.AtTopMeasureCondition sc β q a) {X : MixedSampleSpace → expIdentity w.D q} (hX : IsUniformLocal X) {Γ : Type} {Z : MixedSampleSpace → Γ} (hZImpl : Loc Z) :
    sc.ω.EvalGtNcardCondition sc.e fun P => dist (w.polynomialIdentity P (J.Y X)) (w.polynomialIdentity P (entropyFiltration w.W Z)) ≤
      sc.e + √((radius (J.Y X) + sc.e) ^ 2 + H Z) := by
  have hN : sc.ω.EvalGtNcardCondition sc.e _ := J.names X hX
  refine TotalDegreeRegularCondition.EvalGtNcardCondition.mono _ hN le_rfl ?_
  intro P hP hQ
  have hSp : P ∈ w.submoduleAddSubmonoid := J.subalgebraInProof_10 hP
  obtain ⟨E, hE⟩ := J.existsSubmoduleZMod_4 w hX hP
  obtain ⟨c, h1, hpos⟩ : ∃ c : (w.A.res P).M.F,
      dist (w.polynomialIdentity P (J.Y X)) c ≤ sc.e ∧ 0 ≤ conePairing c (entropyFiltration (w.A.res P) Z) :=
    ⟨w.derivationInProof.coneImpl P sc.n a E, hQ E hE, w.matrixNonneg_9 P J.of_applyInProof hE.valuationIdentity_2 hZImpl⟩
  rw [w.polynomialIdentityEqRes_2 hSp hZImpl]
  have hAddBound_16 : radius (entropyFiltration (w.A.res P) Z) ^ 2 = H Z := radius_sq_entropyFiltration_eq_entropy hZImpl
  have hr : radius (w.polynomialIdentity P (J.Y X)) = radius (J.Y X) := (w.polynomialIdentityIdentity_4 hSp (J.Y X)).2
  have hnc : radius c ≤ radius (J.Y X) + sc.e := by
    have htriImpl := dist_triangle c (w.polynomialIdentity P (J.Y X)) 0
    have h1Impl : dist c (w.polynomialIdentity P (J.Y X)) ≤ sc.e := by rw [dist_comm]; exact h1
    have hc0 : radius c = dist c 0 := rfl
    have hr0 : radius (w.polynomialIdentity P (J.Y X)) = dist (w.polynomialIdentity P (J.Y X)) 0 := rfl
    linarith
  have hdc : dist c (entropyFiltration (w.A.res P) Z) ≤ √((radius (J.Y X) + sc.e) ^ 2 + H Z) := by
    apply Real.le_sqrt_of_sq_le
    rw [integrableOnEqIoi]
    have h0 := valueNonneg c
    nlinarith
  calc dist (w.polynomialIdentity P (J.Y X)) (entropyFiltration (w.A.res P) Z)
      ≤ dist (w.polynomialIdentity P (J.Y X)) c + dist c (entropyFiltration (w.A.res P) Z) := dist_triangle _ _ _
    _ ≤ sc.e + √((radius (J.Y X) + sc.e) ^ 2 + H Z) := add_le_add h1 hdc

end ZeroFreeHalfPlane.Field.QuantitativeImpl
