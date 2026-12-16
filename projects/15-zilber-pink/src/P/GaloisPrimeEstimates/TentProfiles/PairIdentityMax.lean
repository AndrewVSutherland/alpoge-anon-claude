module
public import P.GaloisPrimeEstimates.PiecewiseProfileBounds.Max
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import P.GaloisPrimeEstimates.PiecewiseProfileBounds.BoundCondition

@[expose] public section

noncomputable section
namespace ZeroFreeHalfPlane.MaxLeMaxAntitoneTheory

theorem pairIdentityNonneg (γ e : ℝ) (N i : ℕ) : 0 ≤ pairIdentity_3 γ e N i :=
  BoundCondition.pairIdentityNonneg γ e N i

theorem antitonePairIdentity {γ e : ℝ} (he : 0 ≤ e) (N : ℕ) : Antitone (pairIdentity_3 γ e N) :=
  BoundCondition.antitonePairIdentity he N

theorem pairIdentityBound_5 {γ e : ℝ} (he : 0 ≤ e) (N i : ℕ) : pairIdentity_3 γ e N i ≤ pairIdentity_3 γ e N (i + 1) + max γ 0 :=
  BoundCondition.pairIdentityBound_5 he N i

theorem pairIdentityBound {γ e : ℝ} (hγ : γ ≤ 1) (he : 0 ≤ e) (N i : ℕ) : pairIdentity_3 γ e N i ≤ N / 4 :=
  BoundCondition.pairIdentityBound hγ he N i

theorem pairIdentityEqZero_4 {γ e : ℝ} (hγ : γ ≤ 0) (he : 0 ≤ e) (N : ℕ) : pairIdentity_3 γ e N = 0 :=
  BoundCondition.pairIdentityEqZero_4 hγ he N

theorem measurableGtPairIdentity {γ : ℝ → ℝ} (hγ : Measurable γ) (e : ℝ) (N i : ℕ) :
    Measurable fun μ => pairIdentity_3 (γ μ) e N i :=
  BoundCondition.measurableGtPairIdentity hγ e N i

theorem pairIdentityBound_7 {γ e : ℝ} (hγ : 0 ≤ γ) (he : 0 ≤ e) (N i : ℕ) :
    γ * pairIdentity_3 1 0 N i - e * N ≤ pairIdentity_3 γ e N i ∧ pairIdentity_3 γ e N i ≤ γ * pairIdentity_3 1 0 N i :=
  BoundCondition.pairIdentityBound_7 hγ he N i

theorem pairIdentityBound_6 (j : ℕ) {i : ℕ} (hi : i < j) :
    1 / 2 ≤ pairIdentity_3 1 0 ((4 * j + 2) ^ 3) i - pairIdentity_3 1 0 ((4 * j + 2) ^ 3) (i + 1) :=
  BoundCondition.pairIdentityBound_6 j hi

theorem pairIdentityMax {γ γ' e : ℝ} (he : 0 ≤ e) (N i : ℕ) :
    |pairIdentity_3 γ e N i - pairIdentity_3 γ' e N i| ≤ N / 4 * |max γ 0 - max γ' 0| :=
  BoundCondition.pairIdentityMax he N i

end ZeroFreeHalfPlane.MaxLeMaxAntitoneTheory
