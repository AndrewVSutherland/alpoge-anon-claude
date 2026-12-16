module

public import P.BinaryFormInterpolation.NodeTaylorMatrices.SubmoduleSystemIdentity
public import P.BinaryFormInterpolation.NodeTaylorMatrices.DegBound
public import P.Framework.ArakelovDegreeBounds.MapDegreeDefects.AddBound
public import P.Framework.BinaryFormFiltrations.SaturatedFamilies.IntegralFinsetSumMeasureBotUnique
public import P.Framework.BinaryFormFiltrations.SaturatedFamilies.DirectedE
public import P.Framework.ArakelovDegreeBounds.FiltrationHeights.Matrix2
public import P.Framework.SubmoduleSystems.LatticeSystemsAndDegrees.RelBound
public import P.Framework.ArakelovDegreeBounds.FiltrationHeights.SubBound
public import P.GaloisGaussianGeometry.BaseGeometryExistence.HdiagDiagonal
public import P.Framework.GaussianModels.StepRankIntegrals.MatrixEqInl
public import P.Framework.SubmoduleSystems.LatticeSystemsAndDegrees.FromRowsFromCols

@[expose] public section

noncomputable section
open scoped NNReal
namespace ZeroFreeHalfPlane.ValuationSubringOverCondition_2
open ArithmeticProofFramework RadialMetricAction ResidueGeometry

variable {A : ArithmeticGaussianGeometry} {k : ℕ}

theorem submoduleSystemFin_2 (E : ArithmeticGaussianGeometry.SupportMonomialDataMatrixDegData A k) (s : Fin k → ℕ) (n : ℤ) (e : ℕ) : A.IsStepGenerated (subInProof_20 E s n e) :=
  ArithmeticGaussianGeometry.submoduleSystemSub fun v => ArithmeticGaussianGeometry.subInProof_16 _ (ArithmeticGaussianGeometry.submoduleSystem fun _ => (E.fin v).2 _)

theorem supportMonomialEqOne_4 (g : Matrix (Fin 2) (Fin 2) ℚ) (hg : g.det ≠ 0) (e : ℕ) :
    BinaryForms.symPowMatrix g e * BinaryForms.symPowMatrix g⁻¹ e = 1 := by
  rw [← BinaryForms.matrixIdentity_16, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hg), BinaryForms.matrixEqOne_3]

theorem submoduleSystemBound_19 (E : ArithmeticGaussianGeometry.SupportMonomialDataMatrixDegData A k) (v : Fin k) (a : ℤ) (e : ℕ) {U : A.M.Sub Unit}
    (hU : ∀ i : Fin e, U ≤ (E.z v).step ((a : ℝ) - (i : ℕ))) : SubmoduleSystem.Sub.pow (Fin e) U ≤ subInProof_26 E v a e := by
  rw [← SubmoduleSystem.Sub.powEqObj (supportMonomialEqOne_4 (E.g v) (E.det v) e) U]
  refine SubmoduleSystem.Sub.monoIdentity _ ?_
  rw [← BinaryForms.ValCastSuccValSuccTheory.univSub]
  exact BinaryForms.subTopUniqueLe hU

theorem matrixIdentity_165 {ι : Type} [Fintype ι] [DecidableEq ι] (q : ℤ) :
    intMatrixCast ℚ (q • (1 : Matrix ι ι ℤ)) = (q : ℚ) • (1 : Matrix ι ι ℚ) := by
  ext i j
  simp only [intMatrixCast, Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  split_ifs <;> simp

theorem oneBound_4 (hk : 1 ≤ k) (E : ArithmeticGaussianGeometry.SupportMonomialDataMatrixDegData A k) : 1 ≤ E.H := by
  by_contra h
  have hH : E.H = 0 := by omega
  have hb := E.bound ⟨0, hk⟩
  rw [hH] at hb
  have hz : E.existsIsUnitFactorial ⟨0, hk⟩ = 0 := by
    ext i j
    have hij : (E.existsIsUnitFactorial ⟨0, hk⟩ i j).natAbs ≤ maxEntryNatAbs (E.existsIsUnitFactorial ⟨0, hk⟩) :=
      Finset.le_sup (f := fun p : Fin 2 × Fin 2 => (E.existsIsUnitFactorial ⟨0, hk⟩ p.1 p.2).natAbs) (Finset.mem_univ (i, j))
    exact Int.natAbs_eq_zero.mp (by omega)
  have h1 := E.one ⟨0, hk⟩
  rw [hz, Matrix.det_zero] at h1
  exact zero_ne_one h1

theorem oneLeSum_5 (hk : 1 ≤ k) (E : ArithmeticGaussianGeometry.SupportMonomialDataMatrixDegData A k) {s : Fin k → ℕ} {W : ℤ → A.M.Sub Unit}
    (hW : PrimeNeZeroCondition_2 E s W) : 1 ≤ ∑ v, s v :=
  (hW.pos ⟨0, hk⟩).trans (Finset.single_le_sum (fun v _ => Nat.zero_le (s v)) (Finset.mem_univ _))


theorem supportMonomialLeSum (hk : 1 ≤ k) (E : ArithmeticGaussianGeometry.SupportMonomialDataMatrixDegData A k) {s : Fin k → ℕ} {W : ℤ → A.M.Sub Unit}
    (hW : PrimeNeZeroCondition_2 E s W) (n : ℤ) :
    FiniteMassSubmoduleSystem.rank (ArithmeticGaussianGeometry.directSumSubspace (subInProof_20 E s n (2 * ∑ v, s v + 1))
        (BinaryForms.piSubspace fun p : (Σ v, Fin (s v)) => (E.z p.1).step (((n + 1 : ℤ) : ℝ) * s p.1 - p.2))) ≤
      ((2 * ∑ v, s v + 1 + ∑ v, s v : ℕ) : ℝ) * FiniteMassSubmoduleSystem.rank (W (n - 3)) := by
  have hstepImpl : ∀ p : (Σ v, Fin (s v)), (E.z p.1).step (((n + 1 : ℤ) : ℝ) * s p.1 - p.2) ≤ W (n - 3) := by
    intro p
    have h1 : (E.z p.1).step (((n + 1 : ℤ) : ℝ) * s p.1 - p.2) ≤ (E.z p.1).step ((n : ℝ) * s p.1) := by
      refine (E.z p.1).anti ?_
      have hp : ((p.2 : ℕ) : ℝ) + 1 ≤ s p.1 := by exact_mod_cast p.2.isLt
      push_cast
      linarith
    exact h1.trans ((hW.ge p.1 n).trans (hW.anti (by omega)))
  rw [ArithmeticGaussianGeometry.directSumSubspace, FiniteMassSubmoduleSystem.rank_directSum, BinaryForms.sumIdentity_7]
  have h1 := sumBound_131 E hW hk n
  have h2 : ∑ p : (Σ v, Fin (s v)), FiniteMassSubmoduleSystem.rank ((E.z p.1).step (((n + 1 : ℤ) : ℝ) * s p.1 - p.2)) ≤
      ∑ _p : (Σ v, Fin (s v)), FiniteMassSubmoduleSystem.rank (W (n - 3)) :=
    Finset.sum_le_sum fun p _ => FiniteMassSubmoduleSystem.powLePowLeftSuccLeSuccLe (hstepImpl p)
  have h3 : ∑ _p : (Σ v, Fin (s v)), FiniteMassSubmoduleSystem.rank (W (n - 3)) = (∑ v, s v : ℕ) * FiniteMassSubmoduleSystem.rank (W (n - 3)) := by
    simp [Finset.sum_const, Fintype.card_sigma]
  push_cast at h1 h2 h3 ⊢
  linarith

theorem degBoundInProof_15 (d : ArakelovDegree A) (hk : 1 ≤ k) (E : ArithmeticGaussianGeometry.SupportMonomialDataMatrixDegData A k) (h₀ : E.subalgebraMvPolynomial (0, 1)) {s : Fin k → ℕ}
    {W : ℤ → A.M.Sub Unit} (hW : PrimeNeZeroCondition_2 E s W) (n : ℤ) :
    d.deg (subInProof_20 E s n (2 * ∑ v, s v + 1)) +
        ∑ p : (Σ v, Fin (s v)), d.deg ((E.z p.1).step (((n + 1 : ℤ) : ℝ) * s p.1 - p.2)) -
        12 * ((∑ v, s v : ℕ) : ℝ) ^ 2 * Real.log (2 * E.H) * (FiniteMassSubmoduleSystem.rank (W (n - 3)) - FiniteMassSubmoduleSystem.rank (W (n + 2))) -
        36 * ((∑ v, s v : ℕ) : ℝ) * Real.log (24 * (∑ v, s v : ℕ)) ≤
      d.deg (subInProof_20 E s (n + 1) (2 * ∑ v, s v + 1 + ∑ v, s v)) := by
  have hOneLeSqrtIdentity := oneLeSum_5 hk E hW
  have expInProof_149 := oneBound_4 hk E
  obtain ⟨subalgebraInProof_8, hinj, hN, monicInProof_33⟩ := injectiveEqSum_2 hk E h₀ hW n (e := 2 * ∑ v, s v + 1) le_rfl
  set Z := BinaryForms.piSubspace fun p : (Σ v, Fin (s v)) => (E.z p.1).step (((n + 1 : ℤ) : ℝ) * s p.1 - p.2) with hZImpl
  have hPointIdentity : ∀ p : (Σ v, Fin (s v)), A.IsStepGenerated ((E.z p.1).step (((n + 1 : ℤ) : ℝ) * s p.1 - p.2)) :=
    fun p => (E.fin p.1).2 _
  have hSEqRange : A.IsStepGenerated (ArithmeticGaussianGeometry.directSumSubspace (subInProof_20 E s n (2 * ∑ v, s v + 1)) Z) :=
    ArithmeticGaussianGeometry.submoduleSystemDirectSumSubmodules (submoduleSystemFin_2 E s n _) (ArithmeticGaussianGeometry.submoduleSystem hPointIdentity)
  have hSubmoduleSystemEqBy : A.IsStepGenerated (SubmoduleSystem.Sub.pow (Fin (2 * ∑ v, s v + 1) ⊕ (Σ v, Fin (s v))) (W (n + 2))) := by
    rw [← BinaryForms.ValCastSuccValSuccTheory.univSub]
    exact ArithmeticGaussianGeometry.submoduleSystem fun _ => hW.word _
  have hle : SubmoduleSystem.Sub.pow (Fin (2 * ∑ v, s v + 1) ⊕ (Σ v, Fin (s v))) (W (n + 2)) ≤
      ArithmeticGaussianGeometry.directSumSubspace (subInProof_20 E s n (2 * ∑ v, s v + 1)) Z := by
    rw [SubmoduleSystem.Sub.directSumSubmodulesIdentity_2]
    refine SubmoduleSystem.Sub.directSumSubmodulesBound (le_iInf fun v => submoduleSystemBound_19 E v _ _ fun i => ?_) ?_
    · have h1 : W (n + 2) ≤ W (n + 1) := hW.anti (by omega)
      have h2 := hW.le v n
      have h3 : (E.z v).step ((n : ℝ) * s v) ≤ (E.z v).step (((n * s v : ℤ) : ℝ) - (i : ℕ)) :=
        (E.z v).anti (by push_cast; linarith [(Nat.cast_nonneg (i : ℕ) : (0 : ℝ) ≤ (i : ℕ))])
      exact h1.trans (h2.trans h3)
    · rw [← BinaryForms.ValCastSuccValSuccTheory.univSub]
      refine BinaryForms.subTopUniqueLe fun p => ?_
      have h2 := hW.le p.1 (n + 1)
      rw [show n + 1 + 1 = n + 2 by ring] at h2
      refine h2.trans ((E.z p.1).anti ?_)
      linarith [(Nat.cast_nonneg (p.2 : ℕ) : (0 : ℝ) ≤ (p.2 : ℕ))]
  have hN' : StepLogCondition_2 (intMatrixCast ℚ subalgebraInProof_8) (((2 * E.H) ^ (3 * ∑ v, s v) : ℕ) : ℝ) := by
    rw [show 2 * ∑ v, s v + 1 + ∑ v, s v - 1 = 3 * ∑ v, s v by omega] at hN
    push_cast
    exact hN
  have hN1 : 1 ≤ (2 * E.H) ^ (3 * ∑ v, s v) := Nat.one_le_pow _ _ (by omega)
  have hrel := degBoundInProof_6 d hSEqRange hSubmoduleSystemEqBy hle subalgebraInProof_8 hinj hN1 hN'
  rw [monicInProof_33] at hrel
  have hcard : Fintype.card (Fin (2 * ∑ v, s v + 1) ⊕ (Σ v, Fin (s v))) = 2 * ∑ v, s v + 1 + ∑ v, s v := by
    simp [Fintype.card_sum, Fintype.card_sigma]
  have hEvalDistinctIdentity_4 : FiniteMassSubmoduleSystem.rank (ArithmeticGaussianGeometry.rationalImage subalgebraInProof_8 (SubmoduleSystem.Sub.pow (Fin (2 * ∑ v, s v + 1) ⊕ (Σ v, Fin (s v))) (W (n + 2)))) =
      FiniteMassSubmoduleSystem.rank (SubmoduleSystem.Sub.pow (Fin (2 * ∑ v, s v + 1) ⊕ (Σ v, Fin (s v))) (W (n + 2))) := by
    obtain ⟨s', q, hq, hs'⟩ := mulEqFactorial_2 hinj
    have hq' : (q : ℚ) ≠ 0 := by exact_mod_cast hq
    refine FromColsISupSumTheory.addZero (s := ((q : ℚ)⁻¹) • intMatrixCast ℚ s') ?_ _
    rw [Matrix.smul_mul, ← InfAssocFromRowsTheory.mulIdentity_45, hs', matrixIdentity_165, smul_smul, inv_mul_cancel₀ hq', one_smul]
  have himgImpl : ArithmeticGaussianGeometry.rationalImage subalgebraInProof_8 (SubmoduleSystem.Sub.pow (Fin (2 * ∑ v, s v + 1) ⊕ (Σ v, Fin (s v))) (W (n + 2))) =
      SubmoduleSystem.Sub.pow (Fin (2 * ∑ v, s v + 1 + ∑ v, s v)) (W (n + 2)) := by
    refine FiniteMassSubmoduleSystem.aEqB_4 (SubmoduleSystem.Sub.arithmeticActionSumMemLe _ _) ?_
    rw [hEvalDistinctIdentity_4, FiniteMassSubmoduleSystem.subEqCard_2, FiniteMassSubmoduleSystem.subEqCard_2, hcard, Fintype.card_fin]
  have coeffInProof_54 : d.deg (ArithmeticGaussianGeometry.rationalImage subalgebraInProof_8 (SubmoduleSystem.Sub.pow (Fin (2 * ∑ v, s v + 1) ⊕ (Σ v, Fin (s v))) (W (n + 2)))) =
      d.deg (SubmoduleSystem.Sub.pow (Fin (2 * ∑ v, s v + 1) ⊕ (Σ v, Fin (s v))) (W (n + 2))) := by
    rw [himgImpl, ← BinaryForms.ValCastSuccValSuccTheory.univSub, ← BinaryForms.ValCastSuccValSuccTheory.univSub,
      d.degIdentity_3 fun _ => hW.word _, d.degIdentity_3 fun _ => hW.word _]
    simp [Finset.sum_const, hcard]
  have hDegIdentity_3 : d.deg (ArithmeticGaussianGeometry.directSumSubspace (subInProof_20 E s n (2 * ∑ v, s v + 1)) Z) =
      d.deg (subInProof_20 E s n (2 * ∑ v, s v + 1)) +
        ∑ p : (Σ v, Fin (s v)), d.deg ((E.z p.1).step (((n + 1 : ℤ) : ℝ) * s p.1 - p.2)) := by
    rw [d.directSum _ _ (submoduleSystemFin_2 E s n _) (ArithmeticGaussianGeometry.submoduleSystem hPointIdentity), d.degIdentity_3 hPointIdentity]
  have hLogEqMulZero : FiniteMassSubmoduleSystem.rank (ArithmeticGaussianGeometry.directSumSubspace (subInProof_20 E s n (2 * ∑ v, s v + 1)) Z) ≤
      ((2 * ∑ v, s v + 1 + ∑ v, s v : ℕ) : ℝ) * FiniteMassSubmoduleSystem.rank (W (n - 3)) := supportMonomialLeSum hk E hW n
  have hSubmoduleSystemIdentity : FiniteMassSubmoduleSystem.rank (SubmoduleSystem.Sub.pow (Fin (2 * ∑ v, s v + 1) ⊕ (Σ v, Fin (s v))) (W (n + 2))) =
      ((2 * ∑ v, s v + 1 + ∑ v, s v : ℕ) : ℝ) * FiniteMassSubmoduleSystem.rank (W (n + 2)) := by
    rw [FiniteMassSubmoduleSystem.subEqCard_2, hcard]
  have hLogBound_38 : Real.log (((2 * E.H) ^ (3 * ∑ v, s v) : ℕ) : ℝ) = (3 * ∑ v, s v : ℕ) * Real.log (2 * E.H) := by
    rw [Nat.cast_pow, Real.log_pow]
    norm_num
  have hLogNonneg : 0 ≤ Real.log (2 * (E.H : ℝ)) :=
    Real.log_nonneg (by have h : (1 : ℝ) ≤ E.H := (by exact_mod_cast expInProof_149); linarith)
  have hΔ : 0 ≤ FiniteMassSubmoduleSystem.rank (W (n - 3)) - FiniteMassSubmoduleSystem.rank (W (n + 2)) :=
    sub_nonneg.2 (FiniteMassSubmoduleSystem.powLePowLeftSuccLeSuccLe (hW.anti (by omega)))
  have hmgImpl : 3 * lamBinEntropy (Fintype.card (Fin (2 * ∑ v, s v + 1) ⊕ (Σ v, Fin (s v))) +
      2 * Fintype.card (Fin (2 * ∑ v, s v + 1 + ∑ v, s v))) ≤
      36 * ((∑ v, s v : ℕ) : ℝ) * Real.log (24 * (∑ v, s v : ℕ)) := by
    rw [hcard, Fintype.card_fin]
    have h1 : lamBinEntropy (2 * ∑ v, s v + 1 + ∑ v, s v + 2 * (2 * ∑ v, s v + 1 + ∑ v, s v)) ≤ lamBinEntropy (12 * ∑ v, s v) :=
      monotoneInProof_4 (by omega)
    have h2 : lamBinEntropy (12 * ∑ v, s v) = 12 * ((∑ v, s v : ℕ) : ℝ) * Real.log (24 * (∑ v, s v : ℕ)) := by
      unfold lamBinEntropy
      push_cast
      ring_nf
    linarith
  have hprodImpl : (FiniteMassSubmoduleSystem.rank (ArithmeticGaussianGeometry.directSumSubspace (subInProof_20 E s n (2 * ∑ v, s v + 1)) Z) -
      FiniteMassSubmoduleSystem.rank (SubmoduleSystem.Sub.pow (Fin (2 * ∑ v, s v + 1) ⊕ (Σ v, Fin (s v))) (W (n + 2)))) *
        Real.log (((2 * E.H) ^ (3 * ∑ v, s v) : ℕ) : ℝ) ≤
      12 * ((∑ v, s v : ℕ) : ℝ) ^ 2 * Real.log (2 * E.H) * (FiniteMassSubmoduleSystem.rank (W (n - 3)) - FiniteMassSubmoduleSystem.rank (W (n + 2))) := by
    rw [hLogBound_38, hSubmoduleSystemIdentity]
    have hsg : (1 : ℝ) ≤ (∑ v, s v : ℕ) := by exact_mod_cast hOneLeSqrtIdentity
    have hl : FiniteMassSubmoduleSystem.rank (ArithmeticGaussianGeometry.directSumSubspace (subInProof_20 E s n (2 * ∑ v, s v + 1)) Z) -
        ((2 * ∑ v, s v + 1 + ∑ v, s v : ℕ) : ℝ) * FiniteMassSubmoduleSystem.rank (W (n + 2)) ≤
        ((2 * ∑ v, s v + 1 + ∑ v, s v : ℕ) : ℝ) * (FiniteMassSubmoduleSystem.rank (W (n - 3)) - FiniteMassSubmoduleSystem.rank (W (n + 2))) := by
      linarith
    have hc : (0 : ℝ) ≤ ((3 * ∑ v, s v : ℕ) : ℝ) * Real.log (2 * E.H) := by positivity
    calc _ ≤ ((2 * ∑ v, s v + 1 + ∑ v, s v : ℕ) : ℝ) * (FiniteMassSubmoduleSystem.rank (W (n - 3)) - FiniteMassSubmoduleSystem.rank (W (n + 2))) *
          (((3 * ∑ v, s v : ℕ) : ℝ) * Real.log (2 * E.H)) := mul_le_mul_of_nonneg_right hl hc
      _ ≤ _ := by
        have hS : (1 : ℝ) ≤ ∑ v, (s v : ℝ) := by exact_mod_cast hOneLeSqrtIdentity
        push_cast
        nlinarith [mul_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ ∑ v, (s v : ℝ)) (mul_nonneg hLogNonneg hΔ))
          (by linarith : (0 : ℝ) ≤ ∑ v, (s v : ℝ) - 1), mul_nonneg hLogNonneg hΔ]
  rw [coeffInProof_54, hDegIdentity_3] at hrel
  have hP := hprodImpl
  have hM := hmgImpl
  linarith

end ZeroFreeHalfPlane.ValuationSubringOverCondition_2
