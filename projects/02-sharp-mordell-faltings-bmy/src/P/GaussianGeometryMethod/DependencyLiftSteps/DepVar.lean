import P.GaussianGeometryMethod.DependencyLiftSteps.BirationalData
import P.GaussianGeometryMethod.DependencyLiftSteps.MulBound
import P.LocalDegreesAtPrimes.LipschitzStepBounds.HUSupAtomDeg
import P.RationalPointApproximation.Ultralimits.DepFrames

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.BoundedDegreeImpl
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction NumberField modularFormCard
open Arithmetic.E (submoduleInProof_16 LocMeasureCondition subalgebraMvPolynomial submoduleInProof_21 ZModCondition)
open Arithmetic.E.RuleSystemTransfer (eNNRealIdentity topBot SubmoduleLiftCondition depInProof_3 DepCondition_2)
open Arithmetic.G (FamElimInrDepNilData matrixInProof_2)

variable {ι : Type} [Finite ι] [DecidableEq ι]

private theorem sumBound_64 {n : ℕ} {dep : ι → ℕ} (hDepPos_3 : ∀ l, dep l ≤ n) (κ : ℝ)
    (hκ : 0 ≤ κ) (s t : FamElimInrDepNilData dep → ℝ≥0) (β : FamElimInrDepNilData dep) (hβ : 1 / 2 ≤ s β ∨ 1 / 2 ≤ t β) :
    κ / 4 ≤ ∑ x, ∑ y, (G.wt (n := n) dep s t x : ℝ) * cardEqT (matrixInProof_2 dep) n κ x y * G.wt dep s t y := by
  have hnn : ∀ x y, 0 ≤ (G.wt (n := n) dep s t x : ℝ) * cardEqT (matrixInProof_2 dep) n κ x y * G.wt dep s t y := by
    intro x y
    have : 0 ≤ cardEqT (matrixInProof_2 dep) n κ x y := by
      unfold cardEqT
      split_ifs <;> positivity
    positivity
  have hj : G.FamElimInrDepNilData.matrixDep β < n := G.nStrictBound_2 hDepPos_3 β
  have key : ∀ (b : Bool) (u : ℝ≥0), 1 / 2 ≤ u → (u = if b then t β else s β) →
      κ / 4 ≤ ∑ x, ∑ y, (G.wt (n := n) dep s t x : ℝ) * cardEqT (matrixInProof_2 dep) n κ x y * G.wt dep s t y := by
    intro b u hu hubImpl
    set x₀ : matrixInProof_2 dep × Fin n := ((β, b), ⟨G.FamElimInrDepNilData.matrixDep β, hj⟩)
    have hw : (G.wt (n := n) dep s t x₀ : ℝ) = u := by
      cases b <;> simp [x₀, G.wt, hubImpl]
    have hg : cardEqT (matrixInProof_2 dep) n κ x₀ x₀ = ((G.FamElimInrDepNilData.matrixDep β : ℕ) + 1) * κ := by
      simp [cardEqT, x₀]
    have hu' : (1 / 2 : ℝ) ≤ u := by exact_mod_cast hu
    have hj1 : (1 : ℝ) ≤ (G.FamElimInrDepNilData.matrixDep β : ℕ) + 1 := by
      linarith [(Nat.cast_nonneg _ : (0 : ℝ) ≤ (G.FamElimInrDepNilData.matrixDep β : ℕ))]
    calc κ / 4 ≤ (u : ℝ) * (((G.FamElimInrDepNilData.matrixDep β : ℕ) + 1) * κ) * u := by
          have h1 : κ ≤ ((G.FamElimInrDepNilData.matrixDep β : ℕ) + 1) * κ := le_mul_of_one_le_left hκ hj1
          nlinarith [mul_le_mul hu' hu' (by norm_num) (by linarith)]
      _ = (G.wt (n := n) dep s t x₀ : ℝ) * cardEqT (matrixInProof_2 dep) n κ x₀ x₀ * G.wt dep s t x₀ := by
          rw [hw, hg]
      _ ≤ ∑ y, (G.wt (n := n) dep s t x₀ : ℝ) * cardEqT (matrixInProof_2 dep) n κ x₀ y * G.wt dep s t y :=
          Finset.single_le_sum (fun y _ => hnn x₀ y) (Finset.mem_univ _)
      _ ≤ _ := Finset.single_le_sum (f := fun x => ∑ y, (G.wt (n := n) dep s t x : ℝ) *
            cardEqT (matrixInProof_2 dep) n κ x y * G.wt dep s t y)
            (fun x _ => Finset.sum_nonneg fun y _ => hnn x y)
            (Finset.mem_univ _)
  rcases hβ with h | h
  · exact key false (s β) h rfl
  · exact key true (t β) h rfl

private theorem stepBoundInProof_17 {L : Type*} [CompleteRankLattice L] (w : L2Filtration L) (x x' : ℝ) :
    RealValuedLattice.rankDistance (w.step x) (w.step x') ≤ |RealValuedLattice.val (w.step x) - RealValuedLattice.val (w.step x')| := by
  rcases le_total x x' with h | h
  · rw [RealValuedLattice.supCommInfCommEq, RealValuedLattice.subIdentity_3 (w.anti h)]
    exact le_abs_self _
  · rw [RealValuedLattice.subIdentity_3 (w.anti h), abs_sub_comm]
    exact le_abs_self _

theorem depVar : DepConditionCondition_15 := by
  intro depInProof_142 _ _ varArithmeticFamBox A n ι _ _ K dep τ a hK hS N c z s t y l b h hN hw hy hl
  obtain ⟨-, -, -, -, -, -, -, -, -, -, cardInProof_125, hNV, hNS, -⟩ := Arithmetic.E.BoundCondition.hUSupAtomDeg
  obtain ⟨hyInProof_3, hunitInProof_4⟩ := hy
  obtain ⟨hWEqPolynomial, hdegImpl⟩ := (varArithmeticFamBox K hK).step c y l hyInProof_3
  have hlam := hK.lamStrictBound
  refine ⟨hWEqPolynomial, ?_, ?_⟩
  · have hmarkedImpl : (100 : ℝ) ≤ K.D₀ := by
      have := hK.powLeF (i := 0) (j := 60) (by norm_num)
      rw [pow_zero, mul_one] at this
      exact this.trans (hK.powBoundInProof_9.trans hK.low.2.2.1)
    push_cast
    linarith
  refine (depInProof_142 K.S).mono hunitInProof_4 (by push_cast; nlinarith [hK.valueNonneg_10]) fun P hP hPR E hE => ?_
  obtain ⟨hF, hT⟩ := hPR
  have hEImpl : ZModCondition ((P.1 : ℕ) ^ n) a.F E ((90 : ℕ) * K.π) := by exact_mod_cast hE
  have hdy := hT E hEImpl
  have hU : IsUniformLocal (fun ω α => E α ω) := hE.1
  have hJImpl := (K.S.cont P hP).matrixNeZero
  set w := K.S.mvPolynomialEqAeval (matrixDep_4 K dep z) (G.wt dep s t) P E with starInProof_8
  have hsmImpl : K.S.mvPolynomialEqAeval (matrixDep_4 K dep z) ((N : ℝ≥0) • G.wt dep s t) P E = (N : ℝ≥0) • w :=
    hJImpl.smul E _ _ _ hU hF
  have hNpos : (0 : ℝ≥0) < N := by exact_mod_cast hN
  set y' : A.M.F := (N : ℝ≥0)⁻¹ • y with depInProof_148
  have hd : dist (A.resInProof P y') w ≤ K.erImpl 52 := by
    have hw' : w = (N : ℝ≥0)⁻¹ • ((N : ℝ≥0) • w) := (inv_smul_smul₀ hNpos.ne' w).symm
    rw [depInProof_148, SubmoduleMaskElimMaskData.resIdentity, hw', ← hsmImpl, RadialMetricAction.distIdentity]
    calc (((N : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) *
          dist (A.resInProof P y) (K.S.mvPolynomialEqAeval (matrixDep_4 K dep z) ((N : ℝ≥0) • G.wt dep s t) P E)
        ≤ (((N : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) * (N * K.erImpl 52) :=
          mul_le_mul_of_nonneg_left hdy (by positivity)
      _ = K.erImpl 52 := by
        have : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
        push_cast
        field_simp
  have hnorm : w.rankMeasure = ProbabilityTheory.gaussianReal 0 (radius w ^ 2).toNNReal :=
    hJImpl.normal E _ _ hU hF
  set v : ℝ≥0 := (radius w ^ 2).toNNReal with hvdef
  have hvImpl : K.lam ^ 2 / 12 ≤ (v : ℝ) := by
    have transvectionInProof_6 : radius w ^ 2 =
        ∑ x, ∑ y, (G.wt (n := n) dep s t x : ℝ) * cardEqT (matrixInProof_2 dep) n K.S.κ x y * G.wt dep s t y := by
      rw [← RadialMetricAction.matrixEqPow]
      exact hJImpl.gram E _ _ _ hU hF
    obtain ⟨β, hβ⟩ := hw.2
    have hq4 := sumBound_64 (fun l => (hS.hDepPos l).2) K.S.κ K.S.hValueNonneg_3 s t β hβ
    rw [hvdef, Real.coe_toNNReal _ (sq_nonneg _), transvectionInProof_6]
    obtain ⟨k1Impl, -⟩ := hK.zilberPinkHeightsIdentity
    linarith
  have hv0Impl : (0 : ℝ) < v := lt_of_lt_of_le (by positivity) hvImpl
  have hValuationEqZeroLtIff_3 : 0 < v := by exact_mod_cast hv0Impl
  have hsq : K.lam / 2 ≤ Real.sqrt v * Real.sqrt (2 * Real.pi) := by
    rw [← Real.sqrt_mul hv0Impl.le]
    apply Real.le_sqrt_of_sq_le
    nlinarith [Real.pi_gt_three]
  have hSqrtEqSqrtNonneg : K.lam / 2 ≤ Real.sqrt (2 * Real.pi * v) := by
    rw [mul_comm (2 * Real.pi), Real.sqrt_mul hv0Impl.le]
    exact hsq
  have hstepImpl : y'.step ((l : ℝ) / N) = y.step l := by
    rw [depInProof_148, L2Filtration.stepBoundInProof (inv_ne_zero hNpos.ne')]
    congr 1
    have : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
    push_cast
    field_simp
  have hr := hK.valuePos_4 35
  have hR := hNS _ (A.resInProof P y') w v (K.erImpl 52) (K.erImpl 35) ((l : ℝ) / N) hValuationEqZeroLtIff_3 hr hnorm hd
  rw [SubmoduleMaskElimMaskData.resEqRed, hstepImpl] at hR
  have hshift : RealValuedLattice.rankDistance (w.step ((l : ℝ) / N)) (w.step b) ≤ 2 * h / K.lam := by
    refine (stepBoundInProof_17 w _ _).trans ?_
    rw [hNV _ w v hValuationEqZeroLtIff_3 hnorm, hNV _ w v hValuationEqZeroLtIff_3 hnorm]
    refine (cardInProof_125 _ _ _ (Real.sqrt_pos.2 hv0Impl)).trans ?_
    have hh : 0 ≤ h := (abs_nonneg _).trans hl
    rw [div_le_div_iff₀ (lt_of_lt_of_le (by positivity) hsq) hlam]
    nlinarith [mul_le_mul_of_nonneg_left hsq hh, mul_le_mul_of_nonneg_right hl hlam.le]
  have infinitePlaceInProof_41 : K.erImpl 52 / K.erImpl 35 = 1 / (K.Q : ℝ) ^ 17 := by
    rw [div_eq_div_iff hr.ne' (hK.powStrictBound_2 17).ne',
      ← hK.powIdentity_4 (a := 17) (i := 35) (j := 52) rfl]
    ring
  have hsq2 : 2 * (K.erImpl 52 / K.erImpl 35) ^ 2 = 2 / (K.Q : ℝ) ^ 34 := by
    rw [infinitePlaceInProof_41, div_pow, one_pow, ← pow_mul]
    ring
  have hradImpl : 2 * K.erImpl 35 / Real.sqrt (2 * Real.pi * v) ≤ 4 / (K.Q : ℝ) ^ 35 := by
    rw [div_le_div_iff₀ (lt_of_lt_of_le (by positivity) hSqrtEqSqrtNonneg) (hK.powStrictBound_2 35)]
    have h1 := hK.powIdentity_4 (a := 35) (i := 0) (j := 35) rfl
    rw [RealDepData.LamLowDepData.lamIdentity_3] at h1
    linarith
  have finsuppSingle_53 : 2 / (K.Q : ℝ) ^ 34 + 4 / (K.Q : ℝ) ^ 35 ≤ 1 / (K.Q : ℝ) ^ 32 := by
    have h32 := hK.powStrictBound_2 32
    have hMaxEqBy_6 : (K.Q : ℝ) ^ 34 = (K.Q : ℝ) ^ 2 * (K.Q : ℝ) ^ 32 := by ring
    have hPowIdentity_73 : (K.Q : ℝ) ^ 35 = (K.Q : ℝ) ^ 3 * (K.Q : ℝ) ^ 32 := by ring
    have hQ2Impl : (10000 : ℝ) ≤ (K.Q : ℝ) ^ 2 :=
      calc (10000 : ℝ) = 100 * 100 := by norm_num
        _ ≤ (K.Q : ℝ) * K.Q := mul_le_mul hK.leTransOnePosLe hK.leTransOnePosLe (by norm_num) hK.starPos.le
        _ = (K.Q : ℝ) ^ 2 := by ring
    have hPowBound_80 : (1000000 : ℝ) ≤ (K.Q : ℝ) ^ 3 :=
      calc (1000000 : ℝ) = 10000 * 100 := by norm_num
        _ ≤ (K.Q : ℝ) ^ 2 * K.Q := mul_le_mul hQ2Impl hK.leTransOnePosLe (by norm_num) (by positivity)
        _ = (K.Q : ℝ) ^ 3 := by ring
    rw [hMaxEqBy_6, hPowIdentity_73, ← div_div, ← div_div, ← add_div]
    refine div_le_div_of_nonneg_right ?_ h32.le
    have : 2 / (K.Q : ℝ) ^ 2 ≤ 2 / 10000 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) hQ2Impl
    have : 4 / (K.Q : ℝ) ^ 3 ≤ 4 / 1000000 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) hPowBound_80
    linarith
  change RealValuedLattice.rankDistance (A.polynomialIdentity P (y.step l)) (w.step b) ≤ 1 / (K.Q : ℝ) ^ 32 + 2 * h / K.lam
  calc RealValuedLattice.rankDistance (A.polynomialIdentity P (y.step l)) (w.step b)
      ≤ RealValuedLattice.rankDistance (A.polynomialIdentity P (y.step l)) (w.step ((l : ℝ) / N)) +
          RealValuedLattice.rankDistance (w.step ((l : ℝ) / N)) (w.step b) :=
        RealValuedLattice.relBound_4 _ _ _
    _ ≤ 1 / (K.Q : ℝ) ^ 32 + 2 * h / K.lam := by linarith

end Arithmetic.AllDegreesForm.GaussianGeometryMethod.BoundedDegreeImpl
