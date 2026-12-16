import P.GaussianGeometryMethod.DependencyMatrices.BirationalData
import P.GaussianGeometryMethod.DependencyMatrices.MulBound
import P.RationalPointApproximation.Ultralimits.DepFrames

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.RuleSystemTransfer
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction Arithmetic.E.InlCondition Arithmetic.E.ValuationSubringMvPolynomial
open Arithmetic.G (FamElimInrDepNilData matrixInProof_2)

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem zModConditionGtDep (hH : NeZeroSubmoduleCondition_8) {dep : ι → ℕ} (N : ℕ) [NeZero N] (z : ι → ℤ) (F : matrixInProof_2 dep → submoduleInProof_16)
    (E : matrixInProof_2 dep → MixedSampleSpace → ZMod N) (p : ℝ) (hE : ZModCondition N F E p) :
    ZModCondition N (G.finrankIdentity dep z F) (fun α ω => G.matrixDep_7 (dep := dep) (fun l => (z l : ZMod N)) (fun α => E α ω) α) p :=
  hH N F E p (G.finrankIdentity dep z F) (G.matrixDep_7 fun l => (z l : ZMod N)) hE (G.surjectiveDep _) fun ω => by
    funext ⟨β, b⟩
    cases b <;> simp [G.matrixDep_7, G.finrankIdentity]

theorem unitIdentity_2 {dep : ι → ℕ} {N q : ℕ} (hq : IsUnit (q : ZMod N)) (PrimrecConstCondition : ι → ℕ) (z : ι → ℤ)
    (E : matrixInProof_2 dep → MixedSampleSpace → ZMod N) :
    valuationEqAeval_2 q PrimrecConstCondition z E = fun α ω => ((if α.2 then hq.unit ^ PrimrecConstCondition (G.FamElimInrDepNilData.submatrixIdentity α.1) else 1 : (ZMod N)ˣ) : ZMod N) *
      G.matrixDep_7 (dep := dep) (fun l => (z l : ZMod N)) (fun α => E α ω) α := by
  funext ⟨β, b⟩ ω
  cases b <;> simp [valuationEqAeval_2, G.matrixDep_7, G.finrankIdentity]

theorem sumBound_64 {n : ℕ} {dep : ι → ℕ} (hDepPos_3 : ∀ l, dep l ≤ n) (κ : ℝ) (hκ : 0 ≤ κ)
    (s t : FamElimInrDepNilData dep → ℝ≥0) (β : FamElimInrDepNilData dep) (hβ : 1 / 2 ≤ s β ∨ 1 / 2 ≤ t β) :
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
    calc κ / 4 ≤ (u : ℝ) * (((G.FamElimInrDepNilData.matrixDep β : ℕ) + 1) * κ) * u := by
          have h1 : κ ≤ ((G.FamElimInrDepNilData.matrixDep β : ℕ) + 1) * κ := le_mul_of_one_le_left hκ (by linarith [(Nat.cast_nonneg _ : (0 : ℝ) ≤ (G.FamElimInrDepNilData.matrixDep β : ℕ))])
          nlinarith [mul_le_mul hu' hu' (by norm_num) (by linarith)]
      _ = (G.wt (n := n) dep s t x₀ : ℝ) * cardEqT (matrixInProof_2 dep) n κ x₀ x₀ * G.wt dep s t x₀ := by rw [hw, hg]
      _ ≤ ∑ y, (G.wt (n := n) dep s t x₀ : ℝ) * cardEqT (matrixInProof_2 dep) n κ x₀ y * G.wt dep s t y :=
          Finset.single_le_sum (fun y _ => hnn x₀ y) (Finset.mem_univ _)
      _ ≤ _ := Finset.single_le_sum (f := fun x => ∑ y, (G.wt (n := n) dep s t x : ℝ) * cardEqT (matrixInProof_2 dep) n κ x y *
            G.wt dep s t y) (fun x _ => Finset.sum_nonneg fun y _ => hnn x y) (Finset.mem_univ _)
  rcases hβ with h | h
  · exact key false (s β) h rfl
  · exact key true (t β) h rfl

theorem stepBoundInProof_17 {L : Type*} [CompleteRankLattice L] (w : L2Filtration L) (x x' : ℝ) :
    RealValuedLattice.rankDistance (w.step x) (w.step x') ≤ |RealValuedLattice.val (w.step x) - RealValuedLattice.val (w.step x')| := by
  rcases le_total x x' with h | h
  · rw [RealValuedLattice.supCommInfCommEq, RealValuedLattice.subIdentity_3 (w.anti h)]
    exact le_abs_self _
  · rw [RealValuedLattice.subIdentity_3 (w.anti h), abs_sub_comm]
    exact le_abs_self _

theorem depVar : DepConditionCondition_15 := by
  intro varArithmetic lieEqProd varArithmeticFamBox famBox_6 A d n ι _ _ K dep τ a hK hS N c z s t y l b h hN hw hy hl
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hH, -⟩ := varArithmetic.var
  obtain ⟨-, -, -, -, -, -, -, -, -, cardInProof_125, hNV, -, realInProof_33⟩ := varArithmetic.steps
  have hM := varArithmeticFamBox K hK
  have hG := lieEqProd K dep τ hK hS
  obtain ⟨hyInProof_3, B, hB, hT⟩ := hy
  obtain ⟨hWEqPolynomial, hdegImpl⟩ := hM.step c y l hyInProof_3
  have hlam := hK.lamStrictBound
  have hQ := hK.starPos
  unfold DepPrimesMatrixDepData.submoduleInProof_47 PrimesPminLogPminData.EvalGtNcardCondition
  refine ⟨hWEqPolynomial, ?_, insert a.q B, ?_, fun P hP logHeightInProof_8 => ?_⟩
  · have hmarkedImpl : (100 : ℝ) ≤ K.D₀ := by
      have := hK.powLeF (i := 0) (j := 60) (by norm_num)
      rw [pow_zero, mul_one] at this
      exact this.trans (hK.powBoundInProof_9.trans hK.low.2.2.1)
    push_cast
    linarith
  · calc ((insert a.q B).card : ℝ) ≤ B.card + 1 := by exact_mod_cast Finset.card_insert_le _ _
      _ ≤ c * K.μ + 1 := by linarith
      _ ≤ ((c + 2 : ℕ) : ℝ) * K.μ := by push_cast; nlinarith [hK.oneBound_22]
  rw [Finset.mem_insert, not_or] at logHeightInProof_8
  refine ⟨logHeightInProof_8.1, fun E hE => ?_⟩
  set E' : matrixInProof_2 dep → MixedSampleSpace → ZMod ((P : ℕ) ^ n) := fun α ω => G.matrixDep_7 (dep := dep) (fun l => (z l : ZMod ((P : ℕ) ^ n))) (fun α => E α ω) α with matrixDep_18
  have hEImpl : ZModCondition ((P : ℕ) ^ n) (G.finrankIdentity dep z a.F) E' (90 * K.π) := zModConditionGtDep hH _ z a.F E _ hE
  have hdy : dist (A.reduceFiltration P y) (K.S.ζ P E' ((N : ℝ≥0) • G.wt dep s t)) ≤ N * K.erImpl 52 :=
    hT P hP logHeightInProof_8.2 E' (by exact_mod_cast hEImpl)
  have hNeInProof : (a.q : ℕ) ≠ (P : ℕ) := fun e => logHeightInProof_8.1 (Subtype.ext e.symm)
  have hq : IsUnit ((a.q : ℕ) : ZMod ((P : ℕ) ^ n)) :=
    (ZMod.isUnit_iff_coprime _ _).2 (Nat.Coprime.pow_right _ ((Nat.coprime_primes a.q.2 P.2).2 hNeInProof))
  have hDifferentiableAtIdentity : IsUniformLocal fun ω α => valuationEqAeval_2 (a.q : ℕ) a.PrimrecConstCondition z E α ω := (famBox_6 _ _ a.PrimrecConstCondition z E hq).1 hE.1
  have hunit : K.S.ζ P (valuationEqAeval_2 (a.q : ℕ) a.PrimrecConstCondition z E) (G.wt dep s t) = K.S.ζ P E' (G.wt dep s t) := by
    rw [unitIdentity_2 hq]
    exact K.S.unit P hP E' _ _ hEImpl.1
  set w := K.S.ζ' P (valuationEqAeval_2 (a.q : ℕ) a.PrimrecConstCondition z E) (G.wt dep s t) with starInProof_8
  have valuationAlgebraMap_5 : dist w (K.S.ζ P E' (G.wt dep s t)) ≤ K.S.eXImpl * ∑ x, (G.wt (n := n) dep s t x : ℝ) := by
    rw [← hunit]
    exact K.S.isOpenMemTarget P hP _ _ hDifferentiableAtIdentity
  have hNpos : (0 : ℝ≥0) < N := by exact_mod_cast hN
  set y' : A.M.F := (N : ℝ≥0)⁻¹ • y with depInProof_148
  have hzs : K.S.ζ P E' (G.wt dep s t) = (N : ℝ≥0)⁻¹ • K.S.ζ P E' ((N : ℝ≥0) • G.wt dep s t) := by
    rw [← (K.S.lamInProof_3 P hP).smul E' _ _ hEImpl.1, inv_smul_smul₀ hNpos.ne']
  have hd1Impl : dist (A.reduceFiltration P y') (K.S.ζ P E' (G.wt dep s t)) ≤ K.erImpl 52 := by
    rw [hzs, depInProof_148, ArithmeticGaussianGeometry.resIdentity, RadialMetricAction.distIdentity]
    calc (((N : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) * dist (A.reduceFiltration P y) (K.S.ζ P E' ((N : ℝ≥0) • G.wt dep s t))
        ≤ (((N : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) * (N * K.erImpl 52) := mul_le_mul_of_nonneg_left hdy (by positivity)
      _ = K.erImpl 52 := by
        have : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
        push_cast
        field_simp
  set e := K.erImpl 52 + K.S.eXImpl * ∑ x, (G.wt (n := n) dep s t x : ℝ) with hedef
  have hd2Impl : dist (A.reduceFiltration P y') w ≤ e := by
    calc dist (A.reduceFiltration P y') w ≤ dist (A.reduceFiltration P y') (K.S.ζ P E' (G.wt dep s t)) + dist (K.S.ζ P E' (G.wt dep s t)) w :=
          dist_triangle _ _ _
      _ ≤ e := by rw [dist_comm] at valuationAlgebraMap_5; linarith
  have hex := K.S.exact P hP
  have hnorm : w.rankMeasure = ProbabilityTheory.gaussianReal 0 (radius w ^ 2).toNNReal := hex.normal _ _ hDifferentiableAtIdentity
  set v : ℝ≥0 := (radius w ^ 2).toNNReal with hvdef
  have hvImpl : K.lam ^ 2 / 12 ≤ (v : ℝ) := by
    obtain ⟨κ₁, l₁, hz⟩ := hex.zeta
    have transvectionInProof_6 : radius w ^ 2 = ∑ x, ∑ y, (G.wt (n := n) dep s t x : ℝ) * cardEqT (matrixInProof_2 dep) n K.S.κ' x y * G.wt dep s t y := by
      rw [← RadialMetricAction.matrixEqPow]
      exact hz.gram _ _ _ hDifferentiableAtIdentity
    obtain ⟨β, hβ⟩ := hw.2
    have hq4 := sumBound_64 (fun l => (hS.hDepPos l).2) K.S.κ' (K.S.hValueNonneg_3.trans hK.zilberPinkHeightsIdentity.2.1) s t β hβ
    rw [hvdef, Real.coe_toNNReal _ (sq_nonneg _), transvectionInProof_6]
    obtain ⟨k1Impl, k2Impl, -⟩ := hK.zilberPinkHeightsIdentity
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
  have hR := realInProof_33 A P y' w v e (K.erImpl 35) ((l : ℝ) / N) hValuationEqZeroLtIff_3 hr hnorm hd2Impl
  rw [hstepImpl] at hR
  have hshift : RealValuedLattice.rankDistance (w.step ((l : ℝ) / N)) (w.step b) ≤ 2 * h / K.lam := by
    refine (stepBoundInProof_17 w _ _).trans ?_
    rw [hNV _ w v hValuationEqZeroLtIff_3 hnorm, hNV _ w v hValuationEqZeroLtIff_3 hnorm]
    refine (cardInProof_125 _ _ _ (Real.sqrt_pos.2 hv0Impl)).trans ?_
    have hh : 0 ≤ h := (abs_nonneg _).trans hl
    rw [div_le_div_iff₀ (lt_of_lt_of_le (by positivity) hsq) hlam]
    nlinarith [mul_le_mul_of_nonneg_left hsq hh, mul_le_mul_of_nonneg_right hl hlam.le]
  have he : e ≤ 2 * K.erImpl 52 := by
    have hs := (hG.depInProof_13 1 s t hw.1).2
    have relIndexInProof_2 : 100 * K.erImpl 60 ≤ K.erImpl 52 := hK.mulBoundInProof_6 (by norm_num)
    have hQ1Impl := hK.leTransOnePosLe_2
    have hX : K.S.eXImpl * (K.Q : ℝ) ≤ K.erImpl 60 := by
      refine le_trans ?_ hK.eXImpl.2
      have : (K.Q : ℝ) ≤ (K.Q : ℝ) ^ 2 := by nlinarith
      exact mul_le_mul_of_nonneg_left this hK.eXImpl.1
    have : K.S.eXImpl * ∑ x, (G.wt (n := n) dep s t x : ℝ) ≤ K.S.eXImpl * (2 * K.Q) := mul_le_mul_of_nonneg_left hs hK.eXImpl.1
    rw [hedef]
    linarith [(hK.valuePos_4 60).le]
  have infinitePlaceInProof_41 : e / K.erImpl 35 ≤ 2 / (K.Q : ℝ) ^ 17 := by
    rw [div_le_div_iff₀ hr (hK.powStrictBound_2 17)]
    have := hK.powIdentity_4 (a := 17) (i := 35) (j := 52) rfl
    have h2 := mul_le_mul_of_nonneg_right he (hK.powStrictBound_2 17).le
    linarith
  have hsq2 : 2 * (e / K.erImpl 35) ^ 2 ≤ 8 / (K.Q : ℝ) ^ 34 := by
    have he0 : 0 ≤ e / K.erImpl 35 := div_nonneg (le_trans dist_nonneg hd2Impl) hr.le
    have h1 := pow_le_pow_left₀ he0 infinitePlaceInProof_41 2
    have h2 : (2 / (K.Q : ℝ) ^ 17) ^ 2 = 4 / (K.Q : ℝ) ^ 34 := by rw [div_pow, ← pow_mul]; norm_num
    rw [h2] at h1
    have h3 : 8 / (K.Q : ℝ) ^ 34 = 2 * (4 / (K.Q : ℝ) ^ 34) := by ring
    rw [h3]
    linarith
  have hradImpl : 2 * K.erImpl 35 / Real.sqrt (2 * Real.pi * v) ≤ 4 / (K.Q : ℝ) ^ 35 := by
    rw [div_le_div_iff₀ (lt_of_lt_of_le (by positivity) hSqrtEqSqrtNonneg) (hK.powStrictBound_2 35)]
    have h1 := hK.powIdentity_4 (a := 35) (i := 0) (j := 35) rfl
    rw [RealDepData.LamLowDepData.lamIdentity_3] at h1
    linarith
  have finsuppSingle_53 : 8 / (K.Q : ℝ) ^ 34 + 4 / (K.Q : ℝ) ^ 35 ≤ 1 / (K.Q : ℝ) ^ 32 := by
    have h32 := hK.powStrictBound_2 32
    have hMaxEqBy_6 : (K.Q : ℝ) ^ 34 = (K.Q : ℝ) ^ 2 * (K.Q : ℝ) ^ 32 := by ring
    have hPowIdentity_73 : (K.Q : ℝ) ^ 35 = (K.Q : ℝ) ^ 3 * (K.Q : ℝ) ^ 32 := by ring
    have hQ2Impl : (10000 : ℝ) ≤ (K.Q : ℝ) ^ 2 :=
      calc (10000 : ℝ) = 100 * 100 := by norm_num
        _ ≤ (K.Q : ℝ) * K.Q := mul_le_mul hK.leTransOnePosLe hK.leTransOnePosLe (by norm_num) hQ.le
        _ = (K.Q : ℝ) ^ 2 := by ring
    have hPowBound_80 : (1000000 : ℝ) ≤ (K.Q : ℝ) ^ 3 :=
      calc (1000000 : ℝ) = 10000 * 100 := by norm_num
        _ ≤ (K.Q : ℝ) ^ 2 * K.Q := mul_le_mul hQ2Impl hK.leTransOnePosLe (by norm_num) (by positivity)
        _ = (K.Q : ℝ) ^ 3 := by ring
    rw [hMaxEqBy_6, hPowIdentity_73, ← div_div, ← div_div, ← add_div]
    refine div_le_div_of_nonneg_right ?_ h32.le
    have : 8 / (K.Q : ℝ) ^ 2 ≤ 8 / 10000 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hQ2Impl
    have : 4 / (K.Q : ℝ) ^ 3 ≤ 4 / 1000000 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hPowBound_80
    linarith
  show RealValuedLattice.rankDistance (A.red P (y.step l)) (w.step b) ≤ 1 / (K.Q : ℝ) ^ 32 + 2 * h / K.lam
  calc RealValuedLattice.rankDistance (A.red P (y.step l)) (w.step b)
      ≤ RealValuedLattice.rankDistance (A.red P (y.step l)) (w.step ((l : ℝ) / N)) + RealValuedLattice.rankDistance (w.step ((l : ℝ) / N)) (w.step b) :=
        RealValuedLattice.relBound_4 _ _ _
    _ ≤ 1 / (K.Q : ℝ) ^ 32 + 2 * h / K.lam := by linarith

end Arithmetic.E.RuleSystemTransfer
