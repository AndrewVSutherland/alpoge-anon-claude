import P.GaussianGeometryMethod.DependencyLiftSteps.BirationalData
import P.GaussianGeometryMethod.DependencyLiftSteps.MulBound
import P.LocalDegreesAtPrimes.LipschitzStepBounds.HUSupAtomDeg
import P.RationalPointApproximation.Ultralimits.DepFrames

section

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

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.BoundedDegreeImpl
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction NumberField modularFormCard

private theorem addBound_39 {L : Type*} [Lattice L] [RealValuedLattice L] (a a' b b' : L) :
    RealValuedLattice.rankDistance (a ⊔ a') (b ⊔ b') ≤ RealValuedLattice.rankDistance a b + RealValuedLattice.rankDistance a' b' := by
  have right := RealValuedLattice.relIdentityAddLeAddLe_2 a' b' b
  rw [sup_comm a', sup_comm b'] at right
  linarith [RealValuedLattice.relBound_4 (a ⊔ a') (b ⊔ a') (b ⊔ b'), RealValuedLattice.relIdentityAddLeAddLe_2 a b a']

private theorem addBound_31 {L : Type*} [Lattice L] [RealValuedLattice L] (a a' b b' : L) :
    RealValuedLattice.rankDistance (a ⊓ a') (b ⊓ b') ≤ RealValuedLattice.rankDistance a b + RealValuedLattice.rankDistance a' b' := by
  have right := RealValuedLattice.relIdentityAddLeAddLe a' b' b
  rw [inf_comm a', inf_comm b'] at right
  linarith [RealValuedLattice.relBound_4 (a ⊓ a') (b ⊓ a') (b ⊓ b'), RealValuedLattice.relIdentityAddLeAddLe a b a']

private theorem powBoundInProof_309 {A : SubmoduleMaskElimMaskData} {n : ℕ} {K : RealDepData A n} (hK : K.LamLowDepData) {c c' : ℕ} {X : ℝ}
    (hX : X ≤ ((c : ℝ) + c') * K.D₀) (hcc : c + c' ≤ K.Q ^ 9) :
    2 * X / (1 / (K.Q : ℝ) ^ 60) ≤ K.μ := by
  have hMaxEqLeMaxLeft : (c : ℝ) + c' ≤ (K.Q : ℝ) ^ 9 := by exact_mod_cast hcc
  have hD := hK.valuePos_12
  have hq := hK.powStrictBound_2 60
  have h9Impl := hK.powLeF (i := 9) (j := 20) (by norm_num)
  have hLeIffValLeVal := (hK.powStrictBound_2 9).le
  have e1 : (K.Q : ℝ) ^ 20 * K.D₀ ≤ K.μ / (K.Q : ℝ) ^ 60 :=
    calc (K.Q : ℝ) ^ 20 * K.D₀ ≤ K.S.η * K.μ := hK.powLeMul_9
      _ ≤ 1 / (K.Q : ℝ) ^ 60 * K.μ := mul_le_mul_of_nonneg_right hK.tr.2 hK.valueNonneg_10
      _ = K.μ / (K.Q : ℝ) ^ 60 := by ring
  have e2 : (K.Q : ℝ) ^ 20 * K.D₀ * (K.Q : ℝ) ^ 60 ≤ K.μ := (le_div_iff₀ hq).1 e1
  have e3Impl : 2 * X ≤ (K.Q : ℝ) ^ 20 * K.D₀ := by
    have e4 : 2 * (((c : ℝ) + c') * K.D₀) ≤ (K.Q : ℝ) ^ 20 * K.D₀ := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (by linarith) hD.le
    linarith
  rw [div_div_eq_mul_div, div_one]
  exact (mul_le_mul_of_nonneg_right e3Impl hq.le).trans e2

theorem varArithmeticDep_9 : DepConditionCondition_19 := by
  intro finishInProof A n ι _ _ K dep τ a hK _ T T' U U' ϱ realInProof_38 c c' hT
  have algebraMapGt := finishInProof K.S
  obtain ⟨hTMembership_2, natDegreeLeIffCoeffEqZeroCoeffEq, addMembership⟩ := hT
  have hD := hK.valuePos_12
  have hμ := hK.valueNonneg_10
  refine ⟨fun hLamBound_3 hc => ?_, fun hT' hcc => ?_⟩
  · have hc' : (c : ℝ) ≤ c' := by exact_mod_cast hc
    exact ⟨hTMembership_2, natDegreeLeIffCoeffEqZeroCoeffEq.trans (mul_le_mul_of_nonneg_right hc' hD.le),
      algebraMapGt.mono addMembership (mul_le_mul_of_nonneg_right hc' hμ) fun P _ hP E hE => (hP E hE).trans hLamBound_3⟩
  obtain ⟨hHTInProof_2, hHTInProof_3, hHTInProof⟩ := hT'
  obtain ⟨hsum, hsup, hinf, bsup, hBsupBGt⟩ := K.S.bGt.box.sup T T' hTMembership_2 hHTInProof_2
  have hε : (0 : ℝ) < 1 / (K.Q : ℝ) ^ 60 := by
    have := hK.powStrictBound_2 60
    positivity
  have hX : 4 - A.asIdealEqP T - A.asIdealEqP T' ≤ ((c : ℝ) + c') * K.D₀ := by linarith
  have hcountImpl := powBoundInProof_309 hK hX hcc
  have count : (c : ℝ) * K.μ + c' * K.μ + 2 * (4 - A.asIdealEqP T - A.asIdealEqP T') / (1 / (K.Q : ℝ) ^ 60) ≤
      ((c + c' + 1 : ℕ) : ℝ) * K.μ := by
    push_cast
    linarith
  have hAndIdentity_2 := algebraMapGt.and (algebraMapGt.and addMembership hHTInProof) (algebraMapGt.hMulGt bsup hsum hε)
  have hAndIdentity := algebraMapGt.and (algebraMapGt.and addMembership hHTInProof) (algebraMapGt.hMulGt hBsupBGt hsum hε)
  refine ⟨⟨SubmoduleMaskElimMaskData.submoduleSystemSup hTMembership_2 hHTInProof_2, ?_, algebraMapGt.mono hAndIdentity_2 count fun P _ hP E hE => ?_⟩,
    ⟨SubmoduleMaskElimMaskData.submoduleSystemInf hTMembership_2 hHTInProof_2, ?_, algebraMapGt.mono hAndIdentity count fun P _ hP E hE => ?_⟩⟩
  · push_cast
    linarith
  · linarith [addBound_39 (A.polynomialIdentity P T) (A.polynomialIdentity P T') (U P E) (U' P E),
      RealValuedLattice.relBound_4 (A.polynomialIdentity P (T ⊔ T')) (A.polynomialIdentity P T ⊔ A.polynomialIdentity P T') (U P E ⊔ U' P E),
      hP.1.1 E hE, hP.1.2 E hE, hP.2]
  · push_cast
    linarith
  · linarith [addBound_31 (A.polynomialIdentity P T) (A.polynomialIdentity P T') (U P E) (U' P E),
      RealValuedLattice.relBound_4 (A.polynomialIdentity P (T ⊓ T')) (A.polynomialIdentity P T ⊓ A.polynomialIdentity P T') (U P E ⊓ U' P E),
      hP.1.1 E hE, hP.1.2 E hE, hP.2]

end Arithmetic.AllDegreesForm.GaussianGeometryMethod.BoundedDegreeImpl

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.BoundedDegreeImpl
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction NumberField modularFormCard
open Arithmetic.E (submoduleInProof_16 LocMeasureCondition subalgebraMvPolynomial submoduleInProof_21 ZModCondition)
open Arithmetic.E.RuleSystemTransfer (eNNRealIdentity DepCondition_2)
open Arithmetic.G (FamElimInrDepNilData matrixInProof_2)

variable {A : SubmoduleMaskElimMaskData} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : RealDepData A n}
  {dep : ι → ℕ} {τ : ι → ℝ≥0}

private theorem depGe (hR : ArithmeticCondition_7) (hF : DepMatrixDepCondition) {a : DepPrimesMatrixDepData K dep τ} (hK : K.LamLowDepData)
    (V : a.DepSubMembershipFinDepData) {g : subgroupEquiv} {z : ι → K.C → ℤ} {s t : FamElimInrDepNilData dep → ℝ≥0} (hst : ∀ β, s β ≤ 1 ∧ t β ≤ 1)
    (hoff : subalgebraMvPolynomial (submoduleInProof_21 g a.F) (eNNRealIdentity (matrixDep_3 K dep z) a.F) K.π) :
    K.subsemiringMvPolynomial a.F (matrixDep_4 K dep z) (((1 : ℕ) : ℝ≥0) • G.wt dep s t) (g • V.x s t) ((1 : ℕ) * K.erImpl 52)
      90 1 := by
  obtain ⟨h₀, -, -, hpullImpl, -⟩ := (hF K).2 dep z 0
  rw [h₀, zero_add] at hpullImpl
  have hoff' : subalgebraMvPolynomial (submoduleInProof_21 g a.F) (eNNRealIdentity (matrixDep_3 K dep z) a.F) (((1 : ℕ) : ℝ) * K.π) := by
    rwa [Nat.cast_one, one_mul]
  have h₁ := (hR K hK a.F (K.mvPolynomialIffEval (matrixInProof_2 dep))).carry a.F (matrixDep_3 K dep z) (matrixDep_4 K dep z) g
    (G.wt dep s t) (V.x s t) (K.erImpl 60) 99 1 1 a.hElimGt.1 hoff' hpullImpl (V.rep s t hst).2.1
  have h₂ := (hR K hK a.F (matrixDep_4 K dep z)).mono _ _ _ _ _ 90 _ 1 h₁
    (hK.powLePowOfLeOneInvPosLe (i := 52) (j := 60) (by norm_num)) (by norm_num) le_rfl
  simpa using h₂

private theorem stepSpecialisesElim (hS : DepCondition_7) {a : DepPrimesMatrixDepData K dep τ} (hK : K.LamLowDepData)
    (depInProof_133 : DepTauCardDepData K dep τ) (V : a.DepSubMembershipFinDepData) {g : subgroupEquiv} {z : ι → K.C → ℤ} {s t : FamElimInrDepNilData dep → ℝ≥0} (l : ℤ)
    (hw : DepCondition_2 s t)
    (h : K.subsemiringMvPolynomial a.F (matrixDep_4 K dep z) (((1 : ℕ) : ℝ≥0) • G.wt dep s t) (g • V.x s t)
      ((1 : ℕ) * K.erImpl 52) 90 1) :
    a.submoduleInProof_47 (A.cardPos_2 g ((V.x s t).step l)) (specialisesElim K z s t l) (1 / (K.Q : ℝ) ^ 32) 3 := by
  have h₁ := hS a hK depInProof_133 1 1 z s t (g • V.x s t) l (l : ℝ) 0 one_pos hw h (by simp)
  have e : (1 / (K.Q : ℝ) ^ 32 + 2 * 0 / K.lam) = 1 / (K.Q : ℝ) ^ 32 := by simp
  rw [e] at h₁
  exact h₁

theorem depSubgroupEquiv : DepConditionCondition_21 := by
  intro hR hF hP hS hO A n ι _ _ K dep τ a hK depInProof_133 V
  have existsMatrixFull : ∀ (g : subgroupEquiv) z s t (l : ℤ), DepCondition_2 s t →
      subalgebraMvPolynomial (submoduleInProof_21 g a.F) (eNNRealIdentity (matrixDep_3 K dep z) a.F) K.π →
      a.submoduleInProof_47 (A.cardPos_2 g ((V.x s t).step l)) (specialisesElim K z s t l) (1 / (K.Q : ℝ) ^ 32) 3 ∧
      (s ≤ t → a.submoduleInProof_47 (A.cardPos_2 g ((V.x s t).step l)) (specialisesElim K 0 s t l) (1 / (K.Q : ℝ) ^ 32) 3) := by
    intro g z s t l hw hoff
    have hrp := depGe hR hF hK V hw.1 hoff
    refine ⟨stepSpecialisesElim hS hK depInProof_133 V l hw hrp, fun hle => stepSpecialisesElim hS hK depInProof_133 V l hw ?_⟩
    exact hP K hK a.F z 0 s t _ _ _ _ _ (fun β => Or.inl (hle β)) hrp
  have hadm : ∀ x, a.SubringLamCondition x → ExpLogCondition K a.q a.PrimrecConstCondition 2 x.y := fun x hx l I =>
    (hx.1 l I).trans (by gcongr; norm_num)
  refine ⟨existsMatrixFull, fun x hx => ⟨(existsMatrixFull (a.mv x.y) x.y x.s x.t _ hx.2 (a.submoduleMatrixDep x.y (hadm x hx))).1,
    ?_⟩⟩
  have hrp := depGe hR hF hK V hx.2.1 (a.submoduleMatrixDep x.y (hadm x hx))
  have hIcoInclusion := V.subInProof x.s x.t x.β
  have hb : |((V.subMembership x.s x.t x.β : ℤ) : ℝ) / ((1 : ℕ) : ℝ) - x.β * K.sig| ≤ 2 * K.erImpl 4 := by
    rw [Nat.cast_one, div_one, abs_le]
    constructor <;> linarith [hIcoInclusion.1, hIcoInclusion.2]
  have h₁ := hS a hK depInProof_133 1 1 x.y x.s x.t _ _ _ _ one_pos hx.2 hrp hb
  have e : 2 * (2 * K.erImpl 4) / K.lam = 4 / (K.Q : ℝ) ^ 4 := by
    rw [RealDepData.LamLowDepData.lamIdentity_4]
    field_simp [hK.lamStrictBound.ne', (hK.powStrictBound_2 4).ne']
    ring
  have h32 : 1 / (K.Q : ℝ) ^ 32 ≤ 1 / (K.Q : ℝ) ^ 4 :=
    one_div_le_one_div_of_le (hK.powStrictBound_2 4) (hK.relLe (by norm_num))
  have hle : 1 / (K.Q : ℝ) ^ 32 + 2 * (2 * K.erImpl 4) / K.lam ≤ 5 / (K.Q : ℝ) ^ 4 := by
    rw [e]
    have : 1 / (K.Q : ℝ) ^ 4 + 4 / (K.Q : ℝ) ^ 4 = 5 / (K.Q : ℝ) ^ 4 := by ring
    linarith
  exact (hO a hK depInProof_133 _ (V.val x) _ (V.valuationBound_2 x) _ _ _ _ h₁).1 hle le_rfl

end Arithmetic.AllDegreesForm.GaussianGeometryMethod.BoundedDegreeImpl

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.BoundedDegreeImpl
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction

namespace DepCondition_9

theorem oneBound_65 (A : SubmoduleMaskElimMaskData) (T : A.M.Sub Unit) : radius (L2Filtration.ofLatticeElement T).shiftByNegFirstMoment ≤ 1 := by
  have hm : ArithmeticProofFramework.totalRank (A.M.Sub Unit) = 1 := A.eNNRealLeMetric
  have h₁ := L2Filtration.rBound_2 hm (L2Filtration.ofLatticeElement T)
  have h₂ : radius (L2Filtration.ofLatticeElement T) ^ 2 ≤ 1 := (L2Filtration.powIdentity_5 T).trans_le ((L2Filtration.leTopOrdNonnegLe T).trans_eq hm)
  exact h₁.trans ((sq_le_one_iff₀ (valueNonneg _)).1 h₂)

theorem mulLeMulOfNonnegRight_3 {A : SubmoduleMaskElimMaskData} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : RealDepData A n}
    {dep : ι → ℕ} {τ : ι → ℝ≥0} (a : DepPrimesMatrixDepData K dep τ) {z : ι → K.C → ℤ} (hz : a.IntegralIdentityLogCondition z) :
    ExpLogCondition K a.q a.PrimrecConstCondition 2 z := fun l I =>
  (hz l I).trans (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))

end DepCondition_9

open DepCondition_9

theorem depBGt : DepConditionCondition_18 := by
  intro finishInProof_2 arithmeticCondition liouvilleInProof_6 liouvilleInProof_10 A n ι _ _ K dep τ a hK hS V z x hz hx heightLeFinrank
  have bGt := arithmeticCondition K hK
  have existsUnivIdentityConvLhs := finishInProof_2 K.S a.F
  obtain ⟨injectiveWord, hdegImpl, hLevelFrame⟩ := liouvilleInProof_10 a hK hS V x hx heightLeFinrank
  have hEvalIdentity_23 : K.SubmoduleSubmoduleConditionCondition (((1 : ℕ) : ℝ≥0) • L2Filtration.ofLatticeElement (x.eval V.val)) :=
    (bGt.ind 1 _ 0 injectiveWord hdegImpl hK.matrixZModEqPow (bGt.mono 0 1 0 bGt.zero zero_le_one)).1
  have algebraMapInProof_147 := bGt.mv (a.mv z)⁻¹ _ hEvalIdentity_23.1
  have hmid := algebraMapInProof_147.2.2.2.2 hEvalIdentity_23
  have hinv := ((liouvilleInProof_6 K).2 dep z 0).2.2.1
  have carrierInProof_18 := ((liouvilleInProof_6 K).2 dep (-z) 0).2.2.2.1.1
  have hIndepIdentity_12 : K.S.NatDegreeBoundedDegreeCondition_2 a.F (((1 : ℕ) : ℝ≥0) • L2Filtration.ofLatticeElement (x.eval V.val))
      (((1 : ℕ) : ℝ) / (K.Q : ℝ) ^ 15) (10 * K.π + K.π) ((K.Q : ℝ) ^ 10 * K.μ) :=
    existsUnivIdentityConvLhs.mono _ _ _ _ _ _ _ (hLevelFrame 1) le_rfl (by linarith [hK.arithmeticOrder.1])
      (mul_le_mul_of_nonneg_right (hK.relLe (by norm_num)) hK.valueNonneg_10)
  have hsh := existsUnivIdentityConvLhs.move (matrixDep_3 K dep z) (matrixDep_3 K dep (-z)) (a.mv z) _ _ _ _ _ a.hElimGt.1
    (a.submoduleMatrixDep z (mulLeMulOfNonnegRight_3 a hz)) carrierInProof_18 hinv hIndepIdentity_12
  have htop := a.top _ _ hmid (by positivity) hsh
  have hvol : (A.natDegreeNeEval_2 a.q).integralIdentity (a.mv z • a.Λ) = 0 := (A.integralIdentityIdentity_3 a.q (a.mv z) a.Λ).1.trans a.integralIdentity
  have h₃ := K.S.bGt.twist.ind a.q (a.mv z • a.Λ) (x.eval V.val) ((1 : ℕ) : ℝ≥0) hvol
  have h₁ := (K.S.bGt.twist.inv a.q (a.mv z) a.Λ).2 _ hmid.1
  rw [smul_inv_smul, h₃] at h₁
  have hΨ : a.matrixDep_2 z (x.eval V.val) =
      -A.logInProof_2 a.q a.Λ ((a.mv z)⁻¹ • ((1 : ℕ) : ℝ≥0) • L2Filtration.ofLatticeElement (x.eval V.val)) := by
    rw [← h₁]
    simp [DepPrimesMatrixDepData.matrixDep_2]
  have hn : radius ((a.mv z)⁻¹ • ((1 : ℕ) : ℝ≥0) • L2Filtration.ofLatticeElement (x.eval V.val)).shiftByNegFirstMoment ≤ 1 := by
    rw [algebraMapInProof_147.2.1, L2Filtration.eqOrNeFieldSimpEq, valuationIdentity_3]
    simpa using oneBound_65 A (x.eval V.val)
  have hJImpl := hK.valuePos_3
  have e₁ : K.erImpl 10 * K.J * radius ((a.mv z)⁻¹ • ((1 : ℕ) : ℝ≥0) • L2Filtration.ofLatticeElement (x.eval V.val)).shiftByNegFirstMoment ≤
      K.erImpl 10 * K.J := mul_le_of_le_one_right (mul_nonneg (hK.valuePos_4 10).le hJImpl.le) hn
  have e₂ : (K.Q : ℝ) ^ 11 * K.lam * K.J * (((1 : ℕ) : ℝ) / (K.Q : ℝ) ^ 15) = K.erImpl 4 * K.J := by
    have := hK.powStrictBound_2 15
    have := hK.powStrictBound_2 4
    simp only [RealDepData.erImpl, RealDepData.lam, Nat.cast_one]
    field_simp
  have e₃ : K.erImpl 10 + K.erImpl 4 + K.erImpl 40 ≤ K.erImpl 2 := by
    linarith [hK.powLePowOfLeOneInvPosLe (i := 3) (j := 10) (by norm_num), hK.powLePowOfLeOneInvPosLe (i := 3) (j := 4) (by norm_num),
      hK.powLePowOfLeOneInvPosLe (i := 3) (j := 40) (by norm_num), hK.mulBoundInProof_6 (i := 2) (j := 3) (by norm_num),
      hK.valuePos_4 3]
  have e₄ := mul_le_mul_of_nonneg_right e₃ hJImpl.le
  rw [hΨ]
  linarith

end Arithmetic.AllDegreesForm.GaussianGeometryMethod.BoundedDegreeImpl

end

end
