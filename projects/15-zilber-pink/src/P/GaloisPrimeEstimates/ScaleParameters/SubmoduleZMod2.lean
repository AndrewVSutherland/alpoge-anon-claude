module
public import P.GaloisPrimeEstimates.ResidueVariableSplitting.MatrixLeLog
public import P.GaloisPrimeEstimates.ScaleParameters.ResDistSmul
public import P.GaloisPrimeEstimates.DigitExpansions.MatrixBound
public import P.GaloisPrimeEstimates.ResidueVariableSplitting.MatrixEqZero

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace ZeroFreeHalfPlane
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.RadialMetricAction

def submoduleZMod_69 {q : ℕ} (P Ω v : ℕ) (X : MixedSampleSpace → ZMod q) : MixedSampleSpace → ZMod P × ZMod v :=
  pairVariables (submoduleInProof_2 P (lieLeNorm X)) (submoduleZMod_21 Ω v X)

variable (w : PairMemDomUpperData) {σ : Type} [Fintype σ] [DecidableEq σ] {q Ω v : σ → ℕ} [∀ α, NeZero (q α)]
  [∀ α, NeZero (v α)]

theorem distLeValuationSubring (hq : ∀ α, q α = Ω α * v α) {X : ∀ α, MixedSampleSpace → ZMod (q α)}
    (hX : IsUniformLocal fun ω α => X α ω) (P : Nat.Primes) (s : σ → ℝ≥0) {valuationSubringInProof_6 z : ℝ} (hs : ∀ α, (s α : ℝ) ≤ valuationSubringInProof_6)
    (hz : ∀ α, Real.log (q α) ≤ z) :
    dist ((w.A.pl P).isUnitIffEval (normLeBoundedContinuousFunction w.A.toGaussianGeometry (fun α => submoduleZMod_69 P (Ω α) (v α) (X α)) s)) L2Point.o ^ 2 ≤
      valuationSubringInProof_6 ^ 2 * Fintype.card σ * z := by
  have hI : MutuallyIndependent fun α => submoduleZMod_69 P (Ω α) (v α) (X α) := submoduleGt_18 (P : ℕ) hX
  have hXLeExp : ∀ α, IsUniformLocal (X α) := (iffCardSubmoduleIndep.1 hX).1
  rw [(w.A.pl P).distIdentity_5, yIdentity_5 (valueEqZero_96 (A := w.A) hI.1 s), ← matrixEqPow,
    matrixEqAdd w.A.toGaussianGeometry ⟨2, by norm_num, by norm_num⟩ hI hI.1]
  have hH : ∀ α, H (submoduleZMod_69 P (Ω α) (v α) (X α)) ≤ z := by
    intro α
    have h1 : H (submoduleZMod_69 P (Ω α) (v α) (X α)) ≤ H (X α) :=
      logIdentityCardBoundLe (hXLeExp α).1 (fun ω ω' h => by simp [submoduleZMod_69, pairVariables, submoduleInProof_2, lieLeNorm, submoduleZMod_21, h])
    have h2 : H (X α) ≤ Real.log (q α) := by
      have h3 := logBound_3 (hXLeExp α).1
      rwa [ZMod.card] at h3
    exact h1.trans (h2.trans (hz α))
  calc ∑ α, (s α : ℝ) * s α * H (submoduleZMod_69 P (Ω α) (v α) (X α)) ≤ ∑ _α : σ, valuationSubringInProof_6 ^ 2 * z := by
        refine Finset.sum_le_sum fun α _ => ?_
        have hs0 : (0 : ℝ) ≤ s α := (s α).2
        have hH0 := valueNonneg_20 (submoduleZMod_69 P (Ω α) (v α) (X α))
        have hss : (s α : ℝ) * s α ≤ valuationSubringInProof_6 ^ 2 := by nlinarith [hs α]
        calc (s α : ℝ) * s α * H (submoduleZMod_69 P (Ω α) (v α) (X α))
            ≤ valuationSubringInProof_6 ^ 2 * H (submoduleZMod_69 P (Ω α) (v α) (X α)) := mul_le_mul_of_nonneg_right hss hH0
          _ ≤ valuationSubringInProof_6 ^ 2 * z := mul_le_mul_of_nonneg_left (hH α) (sq_nonneg _)
    _ = valuationSubringInProof_6 ^ 2 * Fintype.card σ * z := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

theorem logLeSubmoduleZMod (hq : ∀ α, q α = Ω α * v α) {X : ∀ α, MixedSampleSpace → ZMod (q α)}
    (hX : IsUniformLocal fun ω α => X α ω) (P : Nat.Primes) (s : σ → ℝ≥0) (r : ℝ≥0) :
    r * ∑ α, (s α : ℝ) * Real.log (v α) ≤
      (w.A.pl P).b (r • entropyFiltration w.A.toGaussianGeometry (fun ω α => submoduleZMod_21 (Ω α) (v α) (X α) ω))
        ((w.A.pl P).isUnitIffEval (normLeBoundedContinuousFunction w.A.toGaussianGeometry (fun α => submoduleZMod_69 P (Ω α) (v α) (X α)) s)) := by
  have hI : MutuallyIndependent fun α => submoduleZMod_69 P (Ω α) (v α) (X α) := submoduleGt_18 (P : ℕ) hX
  have hXLeExp : ∀ α, IsUniformLocal (X α) := (iffCardSubmoduleIndep.1 hX).1
  have ratFunc_84 : MutuallyIndependent fun α => submoduleZMod_21 (Ω α) (v α) (X α) :=
    locLocGt hI (fun α (p : ZMod (P : ℕ) × ZMod (v α)) => p.2)
  have hFV : entropyFiltration w.A.toGaussianGeometry (fun ω α => submoduleZMod_21 (Ω α) (v α) (X α) ω) =
      boxSum Finset.univ fun β => (1 : ℝ≥0) • entropyFiltration w.A.toGaussianGeometry (submoduleZMod_21 (Ω β) (v β) (X β)) :=
    (yIdentity w.A.toGaussianGeometry ratFunc_84 ratFunc_84.1).symm
  have hSubmoduleEqNormIdentity : (entropyFiltration w.A.toGaussianGeometry (fun ω α => submoduleZMod_21 (Ω α) (v α) (X α) ω)).firstMoment = 0 := by
    rw [← yIdentity w.A.toGaussianGeometry ratFunc_84 ratFunc_84.1]
    exact valueEqZero_96 ratFunc_84.1 1
  have hkeyImpl : ∀ α, Real.log (v α) ≤ conePairing (entropyFiltration w.A.toGaussianGeometry (fun ω α => submoduleZMod_21 (Ω α) (v α) (X α) ω))
      (entropyFiltration w.A.toGaussianGeometry (submoduleZMod_69 P (Ω α) (v α) (X α))) := by
    intro α
    rw [hFV, matrixIdentity]
    refine le_trans ?_ (matrixBound_2 _ Finset.univ _)
    rw [Finset.sum_eq_single α]
    · rw [one_smul, conePairing_eq_entropy_of_isDeterminedBy (Z' := submoduleZMod_21 (Ω α) (v α) (X α)) (hI.1 α) (fun ω ω' h => congrArg Prod.snd h),
        logIdentity_4 (zMod_54 (hq α) (hXLeExp α)), ZMod.card]
    · intro β _ hβ
      rw [one_smul, matrixIdentity]
      exact matrixEqZero_55 w.A.toGaussianGeometry hI hβ Prod.snd
    · intro h
      exact absurd (Finset.mem_univ α) h
  have hb := (w.A.pl P).natAbsEqMul r 0 (entropyFiltration w.A.toGaussianGeometry fun ω α => submoduleZMod_21 (Ω α) (v α) (X α) ω)
    ((w.A.pl P).isUnitIffEval (normLeBoundedContinuousFunction w.A.toGaussianGeometry (fun α => submoduleZMod_69 P (Ω α) (v α) (X α)) s))
  rw [L2Filtration.natAbsEqX] at hb
  rw [hb]
  refine mul_le_mul_of_nonneg_left ?_ r.2
  have hbnImpl := ((w.A.pl P).matrixEqDist (entropyFiltration w.A.toGaussianGeometry fun ω α => submoduleZMod_21 (Ω α) (v α) (X α) ω)
    (normLeBoundedContinuousFunction w.A.toGaussianGeometry (fun α => submoduleZMod_69 P (Ω α) (v α) (X α)) s)).1
  rw [yIdentity_5 hSubmoduleEqNormIdentity, yIdentity_5 (valueEqZero_96 (A := w.A) hI.1 s)] at hbnImpl
  refine le_trans ?_ hbnImpl
  unfold normLeBoundedContinuousFunction
  refine le_trans ?_ (matrixBound_2 _ _ _)
  refine Finset.sum_le_sum fun α _ => ?_
  rw [matrixIdentity_2]
  exact mul_le_mul_of_nonneg_left (hkeyImpl α) (s α).2

theorem submoduleZModLeValuationSubring {X : ∀ α, MixedSampleSpace → ZMod (q α)} (P : Nat.Primes) (s t : σ → ℝ≥0) (valuationSubringInProof_6 : ℝ≥0)
    (hst : s = valuationSubringInProof_6 • t) (y : w.A.M.F) {K : ℝ}
    (hK : conePairing (w.A.reduceFiltration P y).shiftByNegFirstMoment (w.A.reduceFiltration P (normLeBoundedContinuousFunction w.A.toGaussianGeometry (fun α => submoduleZMod_69 P (Ω α) (v α) (X α)) t)).shiftByNegFirstMoment
      ≤ K) :
    (w.A.pl P).b y ((w.A.pl P).isUnitIffEval (normLeBoundedContinuousFunction w.A.toGaussianGeometry (fun α => submoduleZMod_69 P (Ω α) (v α) (X α)) s)) ≤
      valuationSubringInProof_6 * K + 2 * radius y.shiftByNegFirstMoment := by
  have hs : normLeBoundedContinuousFunction w.A.toGaussianGeometry (fun α => submoduleZMod_69 P (Ω α) (v α) (X α)) s =
      valuationSubringInProof_6 • normLeBoundedContinuousFunction w.A.toGaussianGeometry (fun α => submoduleZMod_69 P (Ω α) (v α) (X α)) t := by
    rw [hst, spanIdentitySmulApplyEq]
  rw [hs]
  calc _ ≤ valuationSubringInProof_6 * conePairing (w.A.reduceFiltration P y).shiftByNegFirstMoment
          (w.A.reduceFiltration P (normLeBoundedContinuousFunction w.A.toGaussianGeometry (fun α => submoduleZMod_69 P (Ω α) (v α) (X α)) t)).shiftByNegFirstMoment + 2 * radius y.shiftByNegFirstMoment :=
        matrixBound_21 (supIdem w.A) P y _ valuationSubringInProof_6
    _ ≤ valuationSubringInProof_6 * K + 2 * radius y.shiftByNegFirstMoment := by gcongr

theorem spanLeLog (hq : ∀ α, q α = Ω α * v α) (S : ∀ α, (MixedSampleSpace → ZMod (q α)) → w.A.M.F) (hS : ∀ α, Eqv (S α))
    (hS0 : ∀ α X, IsUniformLocal X → (S α X).firstMoment = 0) {X : ∀ α, MixedSampleSpace → ZMod (q α)} (hX : IsUniformLocal fun ω α => X α ω)
    (P : Nat.Primes) (s t : σ → ℝ≥0) (valuationSubringInProof_6 : ℝ≥0) (hst : s = valuationSubringInProof_6 • t) (ht : ∀ α, t α ≤ 1) (r : ℕ) (hr : 1 ≤ r)
    {T τ σ₀ κ₁ κ₂ : ℝ} (hT : ∀ α, Real.log ((P : ℕ) * q α) ≤ T) (hτ : ∀ α, (P : ℝ) / Ω α ≤ τ)
    (hLe_55 : τ ≤ 1 / 4) (hnorm : ∀ α, radius (S α (X α)) ≤ 2 * √T)
    (hshift : ∀ α (Δ : Type) [Fintype Δ] (Z : MixedSampleSpace → Δ) (κ : Δ → ℤ), Indep (X α) Z → Loc Z →
      H Z ≤ (2 * r : ℕ) * Real.log P → (∀ c, 0 ≤ κ c ∧ κ c < P) →
      dist (S α (mvPolynomialPolynomial_2 (X α) (κ ∘ Z)) ⊞₂ entropyFiltration w.A.toGaussianGeometry Z) (S α (X α) ⊞₂ entropyFiltration w.A.toGaussianGeometry Z) ≤ σ₀)
    (hpos : ∀ α (Δ : Type) (Z : MixedSampleSpace → Δ), Loc Z → H Z ≤ T → -κ₁ ≤ conePairing (S α (X α)) (entropyFiltration w.A.toGaussianGeometry Z))
    (submoduleZMod_126 : ∀ α, conePairing (S α (X α)) (entropyFiltration w.A.toGaussianGeometry (submoduleZMod_21 (Ω α) (v α) (X α))) ≤ κ₂) :
    (w.A.pl P).b (boxSum Finset.univ (fun α => S α (X α)) ⊞₂
          ((2 * r : ℕ) : ℝ≥0) • entropyFiltration w.A.toGaussianGeometry (fun ω α => submoduleZMod_21 (Ω α) (v α) (X α) ω))
        ((w.A.pl P).isUnitIffEval (normLeBoundedContinuousFunction w.A.toGaussianGeometry (fun α => submoduleZMod_69 P (Ω α) (v α) (X α)) s)) ≤
      ∑ α, (s α : ℝ) * (Real.log P + (2 * r : ℕ) * Real.log (v α)) +
        valuationSubringInProof_6 * (Fintype.card σ * (κ₂ + 2 * κ₁ + 4 * T / (2 * r : ℕ) +
          10 * (2 * r : ℕ) * T * (σ₀ + 2 * binEntropyBound (2 * τ) T))) +
        2 * radius (boxSum Finset.univ (fun α => S α (X α)) ⊞₂
          ((2 * r : ℕ) : ℝ≥0) • entropyFiltration w.A.toGaussianGeometry (fun ω α => submoduleZMod_21 (Ω α) (v α) (X α) ω)).shiftByNegFirstMoment := by
  have hXLeExp : ∀ α, IsUniformLocal (X α) := (iffCardSubmoduleIndep.1 hX).1
  have hI : MutuallyIndependent fun α => submoduleZMod_69 P (Ω α) (v α) (X α) := submoduleGt_18 (P : ℕ) hX
  have ratFunc_84 : MutuallyIndependent fun α => submoduleZMod_21 (Ω α) (v α) (X α) :=
    locLocGt hI (fun α (p : ZMod (P : ℕ) × ZMod (v α)) => p.2)
  have hcap := matrixLeLog_3 w hq S hS hS0 hX P t ht (2 * r) (by omega) hT hτ hLe_55 hnorm hshift hpos submoduleZMod_126
  have hy0 : (boxSum Finset.univ (fun α => S α (X α)) ⊞₂
      ((2 * r : ℕ) : ℝ≥0) • entropyFiltration w.A.toGaussianGeometry (fun ω α => submoduleZMod_21 (Ω α) (v α) (X α) ω)).firstMoment = 0 := by
    rw [L2Filtration.addIdentity, ZeroFreeHalfPlane.spanEqZero_2, L2Filtration.mulIdentity_2, ← yIdentity w.A.toGaussianGeometry ratFunc_84 ratFunc_84.1,
      valueEqZero_96 ratFunc_84.1 1, Finset.sum_eq_zero fun α _ => hS0 α (X α) (hXLeExp α)]
    simp
  have hK := submoduleZModLeValuationSubring w (X := X) P s t valuationSubringInProof_6 hst
    (boxSum Finset.univ (fun α => S α (X α)) ⊞₂
      ((2 * r : ℕ) : ℝ≥0) • entropyFiltration w.A.toGaussianGeometry (fun ω α => submoduleZMod_21 (Ω α) (v α) (X α) ω))
    (K := ∑ α, (t α : ℝ) * (Real.log P + (2 * r : ℕ) * Real.log (v α)) +
        Fintype.card σ * (κ₂ + 2 * κ₁ + 4 * T / (2 * r : ℕ) +
          10 * (2 * r : ℕ) * T * (σ₀ + 2 * binEntropyBound (2 * τ) T))) (by
      rw [← ArithmeticProofFramework.ResidueGeometry.Lift.resIdentity_6, ← ArithmeticProofFramework.ResidueGeometry.Lift.resIdentity_6, yIdentity_5 hy0, yIdentity_5 (valueEqZero_96 (A := w.A) hI.1 t),
        resIdentity_25 w P hI hI.1 t]
      exact hcap)
  refine hK.trans (le_of_eq ?_)
  have hs' : ∀ α, (s α : ℝ) = valuationSubringInProof_6 * t α := fun α => by rw [hst]; simp [Pi.smul_apply, smul_eq_mul]
  simp only [hs']
  rw [mul_add, Finset.mul_sum]
  simp only [mul_assoc]

end ZeroFreeHalfPlane
