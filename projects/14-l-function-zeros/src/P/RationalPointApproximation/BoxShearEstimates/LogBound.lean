module

public import P.BinaryFormInterpolation.NodeTaylorMatrices.LogBound
public import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.UnivFilterCondition
public import P.GaussianGeometryEstimates.BoundedFiltrationIntegrals.IsRat

@[expose] public section

noncomputable section
open scoped NNReal
namespace ZeroFreeHalfPlane
open ArithmeticProofFramework RadialMetricAction ResidueGeometry

theorem logBound_78 {A : ArithmeticGaussianGeometry} (d : ArakelovDegree A) {k : ℕ} (hk : 1 ≤ k) (E : ArithmeticGaussianGeometry.SupportMonomialDataMatrixDegData A k)
    (h₀ : E.subalgebraMvPolynomial (0, 1)) {u : A.M.F} {R : ℝ} {ρ : ℕ} (hρ : 1 ≤ ρ) (primeInProof : A.IsFiniteStepGenerated u) (hu : StepCondition u R)
    (hlo : ∀ v a, (u.shift (-(ρ : ℝ))).step a ≤ (E.z v).step a)
    (hhi : ∀ v a, (E.z v).step a ≤ (u.shift (ρ : ℝ)).step a) :
    d.D (E.ringHomBound (0, 1)) ≤ ∑ v, d.D (E.z v) + 60 * ((k : ℝ) * ρ) ^ 2 * Real.log (2 * E.H) +
      80 * k * (R + 4 * ρ) * Real.log (24 * k * ρ) := by
  classical
  have hR0Impl : 0 ≤ R := by
    by_contra hneg
    push_neg at hneg
    have h1 : u.step (-R) = ⊥ := hu.2 (-R) (by linarith)
    have htbImpl : (⊤ : A.M.Sub Unit) = ⊥ := hu.1.symm.trans h1
    have hm1 := subEqOne A
    rw [totalRank, htbImpl, CompleteRankLattice.val_bot] at hm1
    norm_num at hm1
  have algebraMapInProof_148 : (1 : ℝ) ≤ ρ := by exact_mod_cast hρ
  have kInProof : (0 : ℝ) < ρ := by linarith
  have hk1Impl : (1 : ℝ) ≤ k := by exact_mod_cast hk
  set c : ℕ := ⌈R / ρ⌉₊ with hc
  have hcR : R ≤ (c : ℝ) * ρ := by
    have := Nat.le_ceil (R / ρ)
    rw [div_le_iff₀ kInProof] at this
    linarith
  have hMatrixEqLeTrans_3 : (c : ℝ) * ρ < R + ρ := by
    have := Nat.ceil_lt_add_one (div_nonneg hR0Impl kInProof.le)
    have h2 : (c : ℝ) < R / ρ + 1 := this
    have h3 : (c : ℝ) * ρ < (R / ρ + 1) * ρ := mul_lt_mul_of_pos_right h2 kInProof
    rwa [add_mul, div_mul_cancel₀ R kInProof.ne', one_mul] at h3
  have hW : PrimeNeZeroCondition_2 E (fun _ => ρ) (fun j : ℤ => u.step ((j : ℝ) * ρ)) :=
    { anti := fun i j hij => u.anti (by
        have : (i : ℝ) ≤ j := by exact_mod_cast hij
        exact mul_le_mul_of_nonneg_right this kInProof.le)
      word := fun j => primeInProof.2 _
      pos := fun _ => hρ
      le := fun v j => by
        have h := hlo v ((j : ℝ) * ρ)
        simp only [L2Filtration.natAbsEqStep] at h
        have e : ((j + 1 : ℤ) : ℝ) * (ρ : ℝ) = (j : ℝ) * ρ - -(ρ : ℝ) := by push_cast; ring
        simpa only [e] using h
      ge := fun v j => by
        have h := hhi v ((j : ℝ) * ρ)
        simp only [L2Filtration.natAbsEqStep] at h
        have e : ((j - 1 : ℤ) : ℝ) * (ρ : ℝ) = (j : ℝ) * ρ - (ρ : ℝ) := by push_cast; ring
        simpa only [e] using h }
  have hm : ∀ v, BinaryForms.IsIntegerStepWithin (E.z v) ((c + 1) * (fun _ : Fin k => ρ) v) := by
    intro v
    refine ⟨(E.int v).1, ?_, ?_⟩
    · apply top_unique
      have h := hlo v (-(((c + 1) * ρ : ℕ) : ℝ))
      simp only [L2Filtration.natAbsEqStep] at h
      refine le_trans ?_ h
      rw [← hu.1]
      apply u.anti
      push_cast
      nlinarith
    · apply le_bot_iff.mp
      have h := hhi v ((((c + 1) * ρ : ℕ) : ℝ) + 1)
      simp only [L2Filtration.natAbsEqStep] at h
      refine le_trans h (le_of_eq (hu.2 _ ?_))
      push_cast
      nlinarith
  have key := logBound_364 d hk E h₀ hW hm
  have hsum : ((∑ _v : Fin k, ρ : ℕ) : ℝ) = (k : ℝ) * ρ := by
    simp [Finset.sum_const, Finset.card_univ]
  simp only [hsum] at key
  refine key.trans ?_
  have hL : 0 ≤ Real.log (24 * k * ρ) := Real.log_nonneg (by nlinarith)
  have differentiableOnEqExp : Real.log (24 * ((k : ℝ) * ρ)) = Real.log (24 * k * ρ) := by ring_nf
  rw [differentiableOnEqExp]
  have hmainImpl : ((c + 1 : ℕ) + 2 : ℝ) * ((k : ℝ) * ρ) ≤ (k : ℝ) * (R + 4 * ρ) := by
    push_cast
    nlinarith
  have := mul_le_mul_of_nonneg_right hmainImpl hL
  nlinarith

end ZeroFreeHalfPlane
