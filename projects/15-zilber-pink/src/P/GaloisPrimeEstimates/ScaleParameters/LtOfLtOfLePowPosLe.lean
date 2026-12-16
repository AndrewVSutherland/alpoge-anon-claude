module
public import P.GaloisPrimeEstimates.ScaleParameters.TowerConstants
public import P.GaloisPrimeEstimates.ScaleParameters.DistHS
public import P.ResidueConePoints.ProfileSpans.SpanRangeIdentity
public import P.Framework.PointHyperplaneModels.EmbeddingsAndLimits.Setoid

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroFreeHalfPlane
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.RadialMetricAction

variable (w : PairMemDomUpperData)

theorem unfoldMeasureRealMonoLe {A B : MixedSampleSpace → Prop} (h : ∀ ω, A ω → B ω) : eventProbability A ≤ eventProbability B := by
  unfold eventProbability
  exact measureReal_mono (fun ω hω => h ω hω) (measure_ne_top _ _)

theorem PairMemDomUpperData.coneIdentity_20 {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : MeasurableCondition n a) (ha1Impl : ∀ m μ, a m μ ≤ 1)
    (P : Nat.Primes) {Δ : Type} {V : MixedSampleSpace → Δ} (hV : Loc V) {E : MixedSampleSpace → ZMod ((P : ℕ) ^ n)} (hE : IsUniformLocal E)
    (hi : Indep E V) (κ : Δ → ZMod ((P : ℕ) ^ n)) :
    w.coneImpl P n a (fun ω => E ω + κ (V ω)) ⊞₂ entropyFiltration (w.A.res P) V = w.coneImpl P n a E ⊞₂ entropyFiltration (w.A.res P) V := by
  unfold PairMemDomUpperData.coneImpl
  split_ifs with h7
  · rw [← (w.core P).rangeStepEq hV, ← (w.core P).coneIdentityMatrixEq, ← (w.core P).coneIdentityMatrixEq]
    congr 1
    have h := Cone.spanRangeIdentity_3 (w.sys P h7) κ ha (ϱ := 1) (fun μ _ => ha1Impl 0 μ) hE hi
    simpa only [one_smul] using h
  · rfl

theorem PairMemDomUpperData.addGtDist {x x' : w.A.M.F} {R R' B B' e e' δ S K : ℝ} (hx : w.IsHomogeneousSubalgebraCondition x R B e)
    (hx' : w.IsHomogeneousSubalgebraCondition x' R' B' e') (hδ : 0 < δ) (hS : R + 2 * δ ≤ S) (hS' : R' + 2 * δ ≤ S) (hK : 0 < K)
    (ω : TotalDegreeRegularCondition) :
    ω.EvalGtNcardCondition ((B + B' + 2000 * S * (2 * S / δ)) / (K * ω.Λ)) fun P =>
      dist (w.A.reduceFiltration P (x ⊞₂ x')) (w.A.reduceFiltration P x ⊞₂ w.A.reduceFiltration P x') ≤ 2 * (e + e' + 4 * δ) + √(8 * S * K) := by
  obtain ⟨y, z, hy, hz, -, -, -, hDepGtIdentity⟩ := w.cardPos_3 hx hx' hδ hS hS'
  refine (hDepGtIdentity ω K hK).mono ω le_rfl fun P _ hP => ?_
  have h1 : dist (w.A.reduceFiltration P (x ⊞₂ x')) (w.A.reduceFiltration P (y ⊞₂ z)) ≤ e + e' + 4 * δ := by
    refine (w.distBound_9 P _ _).trans ((distBound _ _ _ _).trans ?_)
    rw [dist_comm x y, dist_comm x' z]
    linarith
  have h2 : dist (w.A.reduceFiltration P (y ⊞₂ z)) (w.A.reduceFiltration P y ⊞₂ w.A.reduceFiltration P z) ≤ √(8 * S * K) :=
    (le_abs_self _).trans (Real.abs_le_sqrt hP.1)
  have h3 : dist (w.A.reduceFiltration P y ⊞₂ w.A.reduceFiltration P z) (w.A.reduceFiltration P x ⊞₂ w.A.reduceFiltration P x') ≤ e + e' + 4 * δ := by
    refine (distBound _ _ _ _).trans ?_
    have := w.distBound_9 P y x
    have := w.distBound_9 P z x'
    linarith
  calc _ ≤ _ := dist_triangle4 _ (w.A.reduceFiltration P (y ⊞₂ z)) (w.A.reduceFiltration P y ⊞₂ w.A.reduceFiltration P z) _
    _ ≤ _ := by linarith

theorem ltOfLtOfLePowPosLe {X Λ A : ℝ} (hX : 10 ^ 4 ≤ X) (hA : A ≤ 10 ^ 13 * X ^ 9) (hΛ : X ^ 20 ≤ Λ) :
    A / Λ ≤ 1 / 10 := by
  have hClosedBallMembership : 0 < X := lt_of_lt_of_le (by norm_num) hX
  have hValueNonneg_23 : 0 < Λ := lt_of_lt_of_le (pow_pos hClosedBallMembership 20) hΛ
  have h11Impl : (10 : ℝ) ^ 14 ≤ X ^ 11 := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hX 11)
  rw [div_le_iff₀ hValueNonneg_23]
  have : 10 * A ≤ X ^ 20 := by
    calc 10 * A ≤ 10 * (10 ^ 13 * X ^ 9) := by linarith
      _ = 10 ^ 14 * X ^ 9 := by ring
      _ ≤ X ^ 11 * X ^ 9 := mul_le_mul_of_nonneg_right h11Impl (by positivity)
      _ = X ^ 20 := by ring
  linarith

end ZeroFreeHalfPlane
