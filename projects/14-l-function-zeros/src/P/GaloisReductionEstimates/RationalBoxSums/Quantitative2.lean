module

public import P.GaloisReductionEstimates.CoordinateRenamings.MatrixBound4
public import P.GaloisPrimeEstimates.ScaleParameters.IsRatLeSuppLog
public import P.Framework.PrimePowerFiltrations.EquivariantRules.IsCenteredEquivariant

@[expose] public section

noncomputable section
open scoped NNReal BigOperators
namespace ZeroFreeHalfPlane
open ArithmeticProofFramework RadialMetricAction ArithmeticProofFramework.ResidueGeometry

variable (w : PairMemDomUpperData)

def quantitativeInProof_17 (Ps : Finset Nat.Primes) (x : Nat.Primes → w.A.M.F) : ArithmeticGaussianGeometry.CharZeroInjectiveCondition w.A :=
  ⟨Ps, fun P => (w.A.pl P).isUnitIffEval (x P), fun P => ((w.A.pl P).integralIdentityIdentity (x P) 0).2.1⟩

theorem algebraMapLog {N : ℕ} (hN : 1 ≤ N) (Ps : Finset Nat.Primes) (ν : ArithmeticGaussianGeometry.CharZeroInjectiveCondition w.A) (hν : ν.supp = Ps)
    {R D ε' ζ δ : ℝ} (hR : 1 ≤ R) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (γ ϱ : Nat.Primes → ℝ) (hValueNonneg_43 : ∀ P ∈ Ps, 0 ≤ ϱ P)
    (b y : Fin N → w.A.M.F) (hy : ∀ i, IsRat w.d (y i) R D)
    (hyb : dist (boxSum Finset.univ y) (boxSum Finset.univ b) ≤ √N * ε')
    (hb : radius (boxSum Finset.univ b) ≤ √N * ζ)
    (x : Nat.Primes → w.A.M.F) (hx0 : ∀ P, (x P).firstMoment = 0)
    (hxb : ∀ P ∈ Ps, ∀ i, γ P - ε' * ϱ P ≤ (w.A.pl P).b (y i) ((w.A.pl P).isUnitIffEval (x P)))
    (hxn : ∀ P ∈ Ps, radius (x P) ≤ 3 * N * ϱ P)
    (distInProof_17 : ∀ P ∈ Ps, dist ((w.A.pl P).isUnitIffEval (x P)) (ν.n P) ≤ ϱ P) :
    let S : ℝ := N * (R + 2)
    let powLeAdd : ℝ := N * 2000 * S * Real.log (2 * S / δ)
    ∃ v : w.A.M.F, IsRat w.d v (2 * S) (N * D + powLeAdd) ∧
      dist v (boxSum Finset.univ b) ≤ √N * ε' + 4 * N * δ ∧
      w.d.suppLog ν v ≤ N * D - ∑ P ∈ Ps, Real.log P *
        (N * (γ P - ε' * ϱ P) - (√N * (ζ + ε') + 16 * N ^ 2 * δ) * ϱ P) + powLeAdd := by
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
        Real.log P * (w.A.pl P).b v ((w.A.pl P).isUnitIffEval (x P)) - Real.log P * (w.A.pl P).b v (ν.n P)
          - ∑ i, Real.log P * (w.A.pl P).b (y i) ((w.A.pl P).isUnitIffEval (x P))
          + 4 * N * δ * (Real.log P * radius (x P))
        ≤ -(Real.log P * (N * (γ P - ε' * ϱ P) - (√N * (ζ + ε') + 16 * N ^ 2 * δ) * ϱ P)) := by
      intro P hPs
      have hl : 0 ≤ Real.log P := Real.log_nonneg (by exact_mod_cast (P.2.one_lt).le)
      have hlip := subLeDist_4 (w.A.pl P) hv0Impl ((w.A.pl P).integralIdentityIdentity (x P) 0).2.1 (ν.integralIdentity P)
      have hLamBound_3 := hValueNonneg_43 P hPs
      have hac : (w.A.pl P).b v ((w.A.pl P).isUnitIffEval (x P)) - (w.A.pl P).b v (ν.n P)
          ≤ (√N * ε' + 4 * N * δ + √N * ζ) * ϱ P := by
        have := (abs_le.mp hlip).2
        have h3 : radius v * dist ((w.A.pl P).isUnitIffEval (x P)) (ν.n P) ≤ (√N * ε' + 4 * N * δ + √N * ζ) * ϱ P :=
          mul_le_mul submoduleZMod_125 (distInProof_17 P hPs) dist_nonneg (le_trans (valueNonneg v) submoduleZMod_125)
        linarith
      have hysImpl : (N : ℝ) * (γ P - ε' * ϱ P) ≤ ∑ i, (w.A.pl P).b (y i) ((w.A.pl P).isUnitIffEval (x P)) := by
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
      have hbrImpl : (w.A.pl P).b v ((w.A.pl P).isUnitIffEval (x P)) - (w.A.pl P).b v (ν.n P)
          - ∑ i, (w.A.pl P).b (y i) ((w.A.pl P).isUnitIffEval (x P)) + 4 * N * δ * radius (x P)
          + (N * (γ P - ε' * ϱ P) - (√N * (ζ + ε') + 16 * N ^ 2 * δ) * ϱ P) ≤ 0 := by
        nlinarith
      have := mul_nonpos_of_nonneg_of_nonpos hl hbrImpl
      rw [← Finset.mul_sum]
      linarith [this]
    have hsum := Finset.sum_le_sum hP
    simp only [ArakelovDegree.suppLog, boundedDegreeMembership, suppLog_2, quantitativeInProof_17] at h1
    rw [ArakelovDegree.suppLog, hν]
    have hsMem : ∀ P, dist ((w.A.pl P).isUnitIffEval (x P)) L2Point.o = radius (x P) := fun P => by
      rw [(w.A.pl P).distIdentity_5 (x P), xIdentity_3 (hx0 P)]
    simp only [hsMem] at h1
    have hswap : ∑ i : Fin N, (D - ∑ P ∈ Ps, Real.log P * (w.A.pl P).b (y i) ((w.A.pl P).isUnitIffEval (x P)))
        = N * D - ∑ P ∈ Ps, ∑ i, Real.log P * (w.A.pl P).b (y i) ((w.A.pl P).isUnitIffEval (x P)) := by
      rw [Finset.sum_sub_distrib, Finset.sum_comm]; simp
    rw [hswap] at h1
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_neg_distrib] at hsum
    linarith

end ZeroFreeHalfPlane
