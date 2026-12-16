module
public import P.GaloisReductionEstimates.CoordinateRenamings.MatrixBound3
public import P.GaloisReductionEstimates.RationalBoxSums.IsRatLeSuppLog
public import P.Framework.PrimePowerFiltrations.EquivariantRules.IsCenteredEquivariant

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open scoped NNReal BigOperators NumberField
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl
open ArithmeticProofFramework RadialMetricAction ArithmeticProofFramework.ResidueGeometry ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : PairMemDomUpperData L)

def quantitativeInProof_17 (Ps : Finset (valuationSubringInProof L)) (x : valuationSubringInProof L → w.W.M.F) : w.CharZeroInjectiveCondition :=
  ⟨Ps, fun p => (w.surjectiveIffValuation p).isUnitIffEval (x p), fun p => ((w.surjectiveIffValuation p).integralIdentityIdentity (x p) 0).2.1⟩

theorem algebraMapLog {N : ℕ} (hN : 1 ≤ N) (Ps : Finset (valuationSubringInProof L)) (ν : w.CharZeroInjectiveCondition) (hν : ν.supp = Ps)
    {R D ε' ζ δ : ℝ} (hR : 1 ≤ R) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (γ ϱ : valuationSubringInProof L → ℝ) (hValueNonneg_43 : ∀ p ∈ Ps, 0 ≤ ϱ p)
    (b y : Fin N → w.W.M.F) (hy : ∀ i, w.IsRat (y i) R D)
    (hyb : dist (boxSum Finset.univ y) (boxSum Finset.univ b) ≤ √N * ε')
    (hb : radius (boxSum Finset.univ b) ≤ √N * ζ)
    (x : valuationSubringInProof L → w.W.M.F) (hx0 : ∀ p, IsPolarToInvariants (x p))
    (hxb : ∀ p ∈ Ps, ∀ i, γ p - ε' * ϱ p ≤ (w.surjectiveIffValuation p).b (y i) ((w.surjectiveIffValuation p).isUnitIffEval (x p)))
    (hxn : ∀ p ∈ Ps, radius (x p) ≤ 3 * N * ϱ p)
    (distInProof_17 : ∀ p ∈ Ps, dist ((w.surjectiveIffValuation p).isUnitIffEval (x p)) (ν.n p) ≤ ϱ p) :
    let S : ℝ := N * (R + 2)
    let powLeAdd : ℝ := N * w.algebraMapInProof * S * Real.log (2 * S / δ)
    ∃ v : w.W.M.F, w.IsRat v (2 * S) (N * D + powLeAdd) ∧
      dist v (boxSum Finset.univ b) ≤ √N * ε' + 4 * N * δ ∧
      w.suppLog ν v ≤ N * D - ∑ p ∈ Ps, w.logCard p *
        (N * (γ p - ε' * ϱ p) - (√N * (ζ + ε') + 16 * N ^ 2 * δ) * ϱ p) + powLeAdd := by
  intro S powLeAdd
  obtain ⟨v, aevalPderiv_4, hValuationPolynomial, rationalInProof_3⟩ := isRatLeSuppLog_2 w (s := (Finset.univ : Finset (Fin N))) (N := N) (by simp) y
    (fun i _ => (hy i).mean) (R := R) (δ := δ) (S := S) (E := 4 * N * δ) (fun _ => D) (fun _ => 0)
    (fun i _ => ⟨y i, hy i, by simp⟩) hδ hδ1 hR rfl (by simp)
  have hSLeMul_2 : ∑ _i ∈ (Finset.univ : Finset (Fin N)), D = N * D := by simp
  refine ⟨v, ?_, ?_, ?_⟩
  · simpa [hSLeMul_2] using aevalPderiv_4
  · calc dist v (boxSum Finset.univ b)
        ≤ dist v (boxSum Finset.univ y) + dist (boxSum Finset.univ y) (boxSum Finset.univ b) := dist_triangle _ _ _
      _ ≤ 4 * N * δ + √N * ε' := add_le_add hValuationPolynomial hyb
      _ = √N * ε' + 4 * N * δ := by ring
  · have submoduleZMod_125 : radius v ≤ √N * ε' + 4 * N * δ + √N * ζ := by
      have h1 : dist v 0 ≤ dist v (boxSum Finset.univ b) + dist (boxSum Finset.univ b) 0 := dist_triangle _ _ _
      have h2 : dist v (boxSum Finset.univ b) ≤ dist v (boxSum Finset.univ y) + dist (boxSum Finset.univ y) (boxSum Finset.univ b) :=
        dist_triangle _ _ _
      show dist v 0 ≤ _
      have hb' : dist (boxSum Finset.univ b) 0 ≤ √N * ζ := hb
      linarith
    have h1 := rationalInProof_3 (quantitativeInProof_17 w Ps x)
    have hv0Impl : v.firstMoment = 0 := aevalPderiv_4.mean
    have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
    have hValueNonneg : 0 ≤ δ := hδ.le
    have hP : ∀ P ∈ Ps,
        w.logCard P * (w.surjectiveIffValuation P).b v ((w.surjectiveIffValuation P).isUnitIffEval (x P)) - w.logCard P * (w.surjectiveIffValuation P).b v (ν.n P)
          - ∑ i, w.logCard P * (w.surjectiveIffValuation P).b (y i) ((w.surjectiveIffValuation P).isUnitIffEval (x P))
          + 4 * N * δ * (w.logCard P * radius (x P))
        ≤ -(w.logCard P * (N * (γ P - ε' * ϱ P) - (√N * (ζ + ε') + 16 * N ^ 2 * δ) * ϱ P)) := by
      intro P hPs
      have hl : 0 ≤ w.logCard P := div_nonneg (Real.log_nonneg (by exact_mod_cast (P.1.P.2.one_lt).le)) (Nat.cast_nonneg _)
      have hlip := subLeDist_4 (w.surjectiveIffValuation P) hv0Impl ((w.surjectiveIffValuation P).integralIdentityIdentity (x P) 0).2.1 (ν.integralIdentity P)
      have hLamBound_3 := hValueNonneg_43 P hPs
      have hac : (w.surjectiveIffValuation P).b v ((w.surjectiveIffValuation P).isUnitIffEval (x P)) - (w.surjectiveIffValuation P).b v (ν.n P)
          ≤ (√N * ε' + 4 * N * δ + √N * ζ) * ϱ P := by
        have := (abs_le.mp hlip).2
        have h3 : radius v * dist ((w.surjectiveIffValuation P).isUnitIffEval (x P)) (ν.n P) ≤ (√N * ε' + 4 * N * δ + √N * ζ) * ϱ P :=
          mul_le_mul submoduleZMod_125 (distInProof_17 P hPs) dist_nonneg (le_trans (valueNonneg v) submoduleZMod_125)
        linarith
      have hysImpl : (N : ℝ) * (γ P - ε' * ϱ P) ≤ ∑ i, (w.surjectiveIffValuation P).b (y i) ((w.surjectiveIffValuation P).isUnitIffEval (x P)) := by
        have := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin N))) fun i _ => hxb P hPs i
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
        linarith
      have hxs : 4 * N * δ * radius (x P) ≤ 4 * N * δ * (3 * N * ϱ P) :=
        mul_le_mul_of_nonneg_left (hxn P hPs) (by positivity)
      have hsq : √N * (ε' + ζ) = √N * ε' + √N * ζ := by ring
      have hNN : (N : ℝ) * δ * ϱ P ≤ N ^ 2 * δ * ϱ P := by
        have : (N : ℝ) ≤ N ^ 2 := by nlinarith
        have h0 : 0 ≤ δ * ϱ P := mul_nonneg hValueNonneg hLamBound_3
        nlinarith
      have hbrImpl : (w.surjectiveIffValuation P).b v ((w.surjectiveIffValuation P).isUnitIffEval (x P)) - (w.surjectiveIffValuation P).b v (ν.n P)
          - ∑ i, (w.surjectiveIffValuation P).b (y i) ((w.surjectiveIffValuation P).isUnitIffEval (x P)) + 4 * N * δ * radius (x P)
          + (N * (γ P - ε' * ϱ P) - (√N * (ζ + ε') + 16 * N ^ 2 * δ) * ϱ P) ≤ 0 := by
        nlinarith
      have := mul_nonpos_of_nonneg_of_nonpos hl hbrImpl
      rw [← Finset.mul_sum]
      linarith [this]
    have hsum := Finset.sum_le_sum hP
    simp only [SubmoduleMaskElimMaskData.suppLog, boundedDegreeMembership, SubmoduleMaskElimMaskData.suppLog_2, quantitativeInProof_17] at h1
    rw [SubmoduleMaskElimMaskData.suppLog, hν]
    have hsMem : ∀ P, dist ((w.surjectiveIffValuation P).isUnitIffEval (x P)) L2Point.o = radius (x P) := fun P => by
      rw [(w.surjectiveIffValuation P).distIdentity_5 (x P), xIdentity_3 (hx0 P).eNNRealLeBall]
    simp only [hsMem] at h1
    have hswap : ∑ i : Fin N, (D - ∑ P ∈ Ps, w.logCard P * (w.surjectiveIffValuation P).b (y i) ((w.surjectiveIffValuation P).isUnitIffEval (x P)))
        = N * D - ∑ P ∈ Ps, ∑ i, w.logCard P * (w.surjectiveIffValuation P).b (y i) ((w.surjectiveIffValuation P).isUnitIffEval (x P)) := by
      rw [Finset.sum_sub_distrib, Finset.sum_comm]; simp
    rw [hswap] at h1
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_neg_distrib] at hsum
    linarith


end ZeroFreeHalfPlane.Field.QuantitativeImpl
