import P.GaussianGeometryMethod.DependencyLiftSteps.BirationalData
import P.GaussianGeometryMethod.DependencyLiftSteps.MulBound
import P.Framework.SubmoduleSystems.MeasuredSystems.DirectedPartialSups
import P.GaussianGeometryMethod.UltralimitSequences.DistLePow
import P.GaussianGeometryMethod.DependencyLiftSteps.RangeInclusionLtMul

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.BoundedDegreeImpl
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction NumberField modularFormCard
open Arithmetic.E (submoduleInProof_16 LocMeasureCondition subalgebraMvPolynomial submoduleInProof_21 ZModCondition)
open Arithmetic.E.RuleSystemTransfer (eNNRealIdentity topBot SubmoduleLiftCondition depInProof_3 DepCondition_2)
open Arithmetic.G (FamElimInrDepNilData matrixInProof_2)

namespace ToBlocksCondition

private theorem existsDepSubmatrixIdentity {ι : Type} {dep : ι → ℕ} {l : ι} (hl : dep l = 1) :
    ∃ b₀ : FamElimInrDepNilData dep, G.FamElimInrDepNilData.submatrixIdentity b₀ = l ∧ G.FamElimInrDepNilData.matrixDep b₀ = 0 ∧ ∀ β : FamElimInrDepNilData dep, G.FamElimInrDepNilData.submatrixIdentity β = l → β = b₀ := by
  refine ⟨⟨(l, 0), by change 0 < dep l; omega⟩, rfl, rfl, ?_⟩
  rintro ⟨⟨l', j⟩, hj⟩ hβ
  have hl' : l' = l := hβ
  subst hl'
  have hj' : j < dep l' := hj
  have hj0 : j = 0 := by omega
  subst hj0
  rfl

private theorem depInProof_47 {n o : ℕ} (ho : o < n) (i : ℕ) :
    (depInProof_3 (n := n) o i : Fin n → ℝ≥0) = infInProof ⟨o, ho⟩ i := by
  funext j
  unfold depInProof_3 infInProof
  by_cases h1 : (j : ℕ) = o <;> by_cases h2 : (j : ℕ) < o <;> simp [h1, h2, Fin.ext_iff, Fin.lt_def]

variable {A : SubmoduleMaskElimMaskData} {n : ℕ}

private theorem addNePadicValRat (K : RealDepData A n) (c d : K.C → ℤ) : K.val (c + d) = K.val c + K.val d := by
  simp [RealDepData.val, add_mul, Finset.sum_add_distrib]

private theorem valueEqZero_2 (K : RealDepData A n) : K.val (0 : K.C → ℤ) = 0 := by
  simp [RealDepData.val]

private theorem singleIdentity_48 (K : RealDepData A n) (m : ℤ) : K.val (Pi.single (∅ : K.C) m) = (m : A.idealMvPowerSeries) := by
  simp [RealDepData.val, Pi.single_apply, K.hMonEqOne]

private theorem matrixEqMatrixDep {ι : Type} [DecidableEq ι] (K : RealDepData A n) {dep : ι → ℕ} {l : ι}
    {b₀ : FamElimInrDepNilData dep} (hb₀ : G.FamElimInrDepNilData.submatrixIdentity b₀ = l) (huniq : ∀ β : FamElimInrDepNilData dep, G.FamElimInrDepNilData.submatrixIdentity β = l → β = b₀)
    (z z' : ι → K.C → ℤ) (c : A.idealMvPowerSeries) (hoff : ∀ l', l' ≠ l → z' l' = z l')
    (hvalImpl : K.val (z' l) = K.val (z l) + c) :
    matrixInProof_31 (fun _ : Unit => ((b₀, false) : matrixInProof_2 dep)) (fun _ => (b₀, true)) (fun _ => c)
      (matrixDep_4 K dep z) = matrixDep_4 K dep z' := by
  funext x x'
  obtain ⟨β, e⟩ := x
  cases e with
  | true => simp [matrixInProof_31, matrixDep_4, G.finrankIdentity]
  | false =>
    by_cases hβ : β = b₀
    · subst hβ
      simp only [matrixInProof_31, matrixDep_4, G.finrankIdentity, hb₀, hvalImpl, Finset.univ_unique, Finset.sum_singleton,
        ite_true, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    · have hl : G.FamElimInrDepNilData.submatrixIdentity β ≠ l := fun h => hβ (huniq β h)
      have hNeInProof : ((b₀, false) : matrixInProof_2 dep) ≠ (β, false) := fun h => hβ (Prod.mk.inj h).1.symm
      simp [matrixInProof_31, matrixDep_4, G.finrankIdentity, hNeInProof, hoff _ hl]

private theorem relLeOne (X Y : A.M.Sub Unit) : RealValuedLattice.rel X Y ≤ 1 := by
  have mass : ArithmeticProofFramework.totalRank (A.M.Sub Unit) = 1 := A.eNNRealLeMetric
  have h₁ := CompleteRankLattice.leTopOrdNonnegLe X
  have h₂ := CompleteRankLattice.padicValRatNonneg (X ⊓ Y)
  rw [RealValuedLattice.rel]
  linarith

private theorem addBound_359 (house : NumberFieldExpCondition_2) (K : RealDepData A n) (hN : K.LamLowDepData) (c : K.C → ℤ) (X : ℝ)
    (hX : ∀ I, 0 ≤ X - K.existsMvPolynomialAeval I) (hc : ∀ I, |(c I : ℝ)| ≤ Real.exp (X - K.existsMvPolynomialAeval I)) :
    varLocalHeight (K.val c) ≤ X + 2 * (K.J / K.Q) + 1 := by
  have isCoprimeIdeal_4 : 0 ≤ K.J / K.Q := div_nonneg hN.valuePos_3.le hN.starPos.le
  have hClosedBallMembership : 0 ≤ X := by linarith [hX ∅, (hN.valueNonneg_291 ∅).1]
  have htermImpl : ∀ I, varLocalHeight ((c I : A.idealMvPowerSeries) * K.mon I) ≤ X + K.J / K.Q := fun I => by
    have h₁ := (house ((c I : ℤ) : A.idealMvPowerSeries) (K.mon I)).2.2.1
    have h₂ := (house (0 : A.idealMvPowerSeries) 0).2.2.2.2.2.2.1 (c I) (X - K.existsMvPolynomialAeval I) (hX I) (hc I)
    have h₃ := hN.field.2.2 I
    linarith
  have hsum := ((house (0 : A.idealMvPowerSeries) 0).2.2.2.2.2.2.2.2 (fun I => (c I : A.idealMvPowerSeries) * K.mon I)
    (X + K.J / K.Q) (add_nonneg hClosedBallMembership isCoprimeIdeal_4) htermImpl).1
  have hcard : Real.log (Fintype.card K.C + 1) ≤ K.J / K.Q + 1 := by
    rw [Fintype.card_finset, Fintype.card_fin]
    have h2 : (2 : ℝ) ≤ Real.exp 1 := by have := Real.exp_one_gt_d9; linarith
    have hpowImpl : ((2 ^ K.r : ℕ) : ℝ) + 1 ≤ Real.exp (K.r + 1) := by
      push_cast
      have h1 : (1 : ℝ) ≤ 2 ^ K.r := one_le_pow₀ (by norm_num)
      calc (2 : ℝ) ^ K.r + 1 ≤ 2 ^ (K.r + 1) := by rw [pow_succ]; linarith
        _ ≤ Real.exp 1 ^ (K.r + 1) := pow_le_pow_left₀ (by norm_num) h2 _
        _ = Real.exp (K.r + 1) := by rw [← Real.exp_nat_mul, mul_one]; push_cast; rfl
    have := (Real.log_le_iff_le_exp (by positivity)).2 hpowImpl
    have hr := hN.field.2.1
    linarith
  simp only [RealDepData.val]
  linarith

private theorem lenLeMul {K : RealDepData A n} (hN : K.LamLowDepData) {len G lieSubalgebraLieSpan r : ℝ}
    (hlen : len ≤ G * lieSubalgebraLieSpan * r) (hG0Impl : 0 ≤ G) (hGLeLam : G ≤ K.Q * K.lam) (hValueNonneg_92 : 0 ≤ lieSubalgebraLieSpan)
    (hlu : lieSubalgebraLieSpan ≤ K.realInProof_2) (hr : r ≤ 1) : len ≤ 3 * K.erImpl 2 * K.J := by
  have hIdealEqBy := hN.valuePos_3
  have maxNonnegative_9 : K.realInProof_2 ≤ K.J / (K.Q : ℝ) ^ 60 := by linarith [hN.logDetEqMax.2.1, hN.logDetEqMax.2.2.1]
  have e : K.Q * K.lam * (K.J / (K.Q : ℝ) ^ 60) = K.erImpl 59 * K.J := by
    rw [RealDepData.LamLowDepData.lamIdentity_4]
    have := (hN.powStrictBound_2 59).ne'
    field_simp
  have h₁ : G * lieSubalgebraLieSpan * r ≤ G * K.realInProof_2 := by
    have := mul_le_mul_of_nonneg_left hlu hG0Impl
    have h0 : 0 ≤ G * lieSubalgebraLieSpan := mul_nonneg hG0Impl hValueNonneg_92
    nlinarith
  have h₂ : G * K.realInProof_2 ≤ K.Q * K.lam * (K.J / (K.Q : ℝ) ^ 60) :=
    mul_le_mul hGLeLam maxNonnegative_9 (by linarith [hN.logDetEqMax.1]) (mul_nonneg hN.starPos.le hN.lamStrictBound.le)
  have h₃ := mul_le_mul_of_nonneg_right (hN.powLePowOfLeOneInvPosLe (i := 2) (j := 59) (by norm_num)) hIdealEqBy.le
  have h₄ := mul_pos (hN.valuePos_4 2) hIdealEqBy
  linarith

private theorem midLeMul {K : RealDepData A n} (hN : K.LamLowDepData) {mid Lw rangeNatDegree_2 logDet hg lamBinEntropy : ℝ}
    (hk : (1 : ℝ) ≤ K.k) (h0 : 0 ≤ mid) (hL : K.k * K.erImpl 4 ≤ Lw)
    (hAlgebraMapLeT : Lw * mid ≤ K.k * rangeNatDegree_2 - logDet + lamBinEntropy) (hHL : K.k * (hg - 3 * K.erImpl 9 * K.lam * K.J) ≤ logDet)
    (hDx : rangeNatDegree_2 ≤ hg + K.erImpl 60 * K.lam * K.J) (hmgImpl : lamBinEntropy ≤ K.J) : mid ≤ 5 * K.erImpl 5 * K.J := by
  have hValueEqZero_15 : (0 : ℝ) < K.k := one_pos.trans_le hk
  have hIdealEqBy := hN.valuePos_3
  have hprodImpl : K.erImpl 4 * K.erImpl 5 = K.erImpl 9 * K.lam := RealDepData.LamLowDepData.mulEqLam 4 5
  have hKBound_5 : K.J ≤ K.k * K.erImpl 9 * K.lam * K.J := by
    have h₂ : (1 : ℝ) ≤ K.k * K.erImpl 9 * K.lam :=
      one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hk
        (hN.oneBound_7 (by norm_num))) hN.lamBound_3
    exact le_mul_of_one_le_left hIdealEqBy.le h₂
  have relIndexInProof_2 : (K.k : ℝ) * (K.erImpl 60 * K.lam * K.J) ≤ K.k * (K.erImpl 9 * K.lam * K.J) := by
    have h₁ := hN.powLePowOfLeOneInvPosLe (i := 9) (j := 60) (by norm_num)
    have h₂ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h₁ hN.lamStrictBound.le) hIdealEqBy.le
    exact mul_le_mul_of_nonneg_left h₂ hValueEqZero_15.le
  have hValueEqZero_19 := mul_le_mul_of_nonneg_left hDx hValueEqZero_15.le
  have primeFactorsInProof_7 : (K.k : ℝ) * K.erImpl 4 * mid ≤ Lw * mid := mul_le_mul_of_nonneg_right hL h0
  have key : (K.k : ℝ) * K.erImpl 4 * mid ≤ (K.k : ℝ) * K.erImpl 4 * (5 * K.erImpl 5 * K.J) := by
    have e : (K.k : ℝ) * K.erImpl 4 * (5 * K.erImpl 5 * K.J) = 5 * (K.k * K.erImpl 9 * K.lam * K.J) := by
      rw [show (K.k : ℝ) * K.erImpl 4 * (5 * K.erImpl 5 * K.J) = 5 * (K.k * (K.erImpl 4 * K.erImpl 5) * K.J) by
        ring, hprodImpl]
      ring
    rw [e]
    linarith
  exact le_of_mul_le_mul_left key (mul_pos hValueEqZero_15 (hN.valuePos_4 4))

private theorem primrecSuccNonneg_7 {K : RealDepData A n} (hN : K.LamLowDepData)
    {hValuationIdentityIdentity_6 shapeInProof_4 shapeInProof_3 shapeInProof_2 shapeInProof_5 G r₁ r₂ d₁ d₂ : ℝ} (t₁ : hValuationIdentityIdentity_6 ≤ shapeInProof_4 + shapeInProof_3) (t₂ : shapeInProof_3 ≤ shapeInProof_2 + shapeInProof_5)
    (l₁ : shapeInProof_4 ≤ G * r₁) (l₂ : shapeInProof_5 ≤ G * r₂) (hmid : shapeInProof_2 ≤ 5 * K.erImpl 5 * K.J)
    (hG : G ≤ K.Q * K.lam * (3 * K.J)) (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂) (hd₁ : r₁ ≤ d₁)
    (hd₂ : r₂ ≤ d₂)
    (dA : d₁ ≤ 2 * (1 / (K.Q : ℝ) ^ 32 + (1 / (K.Q : ℝ) ^ 32 + 2 * (2 * K.erImpl 4) / K.lam) +
      1 / (K.Q : ℝ) ^ 60))
    (dBImpl : d₂ ≤ 2 * (1 / (K.Q : ℝ) ^ 32 + 2 * (5 * K.erImpl 4) / K.lam + 1 / (K.Q : ℝ) ^ 32 +
      1 / (K.Q : ℝ) ^ 60)) : hValuationIdentityIdentity_6 ≤ 3 * K.erImpl 2 * K.J := by
  have hIdealEqBy := hN.valuePos_3
  have hw : (1 : ℝ) / (K.Q : ℝ) ^ 32 ≤ 1 / (K.Q : ℝ) ^ 4 / 100 := by
    have := hN.powBoundInProof_20 (x := 1) zero_le_one (i := 4) (j := 32) (by norm_num)
    linarith
  have hw' : (1 : ℝ) / (K.Q : ℝ) ^ 60 ≤ 1 / (K.Q : ℝ) ^ 4 / 100 := by
    have := hN.powBoundInProof_20 (x := 1) zero_le_one (i := 4) (j := 60) (by norm_num)
    linarith
  have hq4 := (hN.powStrictBound_2 4).ne'
  have hAlgebraMapNeZero := hN.lamStrictBound.ne'
  have hr₁' : 2 * (2 * K.erImpl 4) / K.lam = 4 * (1 / (K.Q : ℝ) ^ 4) := by
    rw [RealDepData.LamLowDepData.lamIdentity_4]
    field_simp
    ring
  have hr₂' : 2 * (5 * K.erImpl 4) / K.lam = 10 * (1 / (K.Q : ℝ) ^ 4) := by
    rw [RealDepData.LamLowDepData.lamIdentity_4]
    field_simp
    ring
  rw [hr₁'] at dA
  rw [hr₂'] at dBImpl
  have hw0 : (0 : ℝ) ≤ 1 / (K.Q : ℝ) ^ 4 := by positivity
  have hsum : r₁ + r₂ ≤ 30 * (1 / (K.Q : ℝ) ^ 4) := by linarith
  have realInProof_73 : 0 ≤ K.Q * K.lam * (3 * K.J) := by
    have := hN.starPos
    have := hN.lamStrictBound
    positivity
  have h₂ := mul_le_mul hG hsum (add_nonneg hr₁ hr₂) realInProof_73
  have e : K.Q * K.lam * (3 * K.J) * (30 * (1 / (K.Q : ℝ) ^ 4)) = 90 * K.erImpl 3 * K.J := by
    rw [RealDepData.LamLowDepData.lamIdentity_4]
    have := (hN.powStrictBound_2 3).ne'
    field_simp
    ring
  have hfin : 90 * K.erImpl 3 * K.J + 5 * K.erImpl 5 * K.J ≤ 3 * K.erImpl 2 * K.J := by
    have h₁ := mul_le_mul_of_nonneg_right (hN.mulBoundInProof_6 (i := 2) (j := 3) (by norm_num)) hIdealEqBy.le
    have h₃ := mul_le_mul_of_nonneg_right (hN.mulBoundInProof_6 (i := 2) (j := 5) (by norm_num)) hIdealEqBy.le
    have h₄ := mul_pos (hN.valuePos_4 2) hIdealEqBy
    linarith
  linarith

end ToBlocksCondition

theorem varArithmeticDep_8 : DepConditionLiouvilleCondition_6 := by
  intro house arithmeticCondition liouvilleInProof_2 liouvilleInProof_6 liouvilleInProof_9 liouvilleInProof_29 liouvilleInProof_19 liouvilleInProof_20 liouvilleInProof_8 liouvilleInProof_7 A n ι
    _ _ K dep τ a hN shape V z l u G₀ g b s hz hDepPos_3 hvImpl hu depShape hgQImpl hG₁ hG₂ hs
  obtain ⟨b₀, hSigInProof_3, hSigInProof_4, hSigInProof_5⟩ := ToBlocksCondition.existsDepSubmatrixIdentity hDepPos_3
  have hsbImpl : ∀ β, s β = if β = b₀ then 1 else 0 := by
    intro β
    rw [hs β]
    by_cases hβ : β = b₀
    · subst hβ
      simp [hSigInProof_3]
    · have hFalseIdentity_2 : G.FamElimInrDepNilData.submatrixIdentity β ≠ l := fun h => hβ (hSigInProof_5 β h)
      simp [hβ, hFalseIdentity_2]
  have hwk : ∀ β, s β ≤ 1 ∧ (0 : FamElimInrDepNilData dep → ℝ≥0) β ≤ 1 := by
    intro β
    rw [hsbImpl β]
    constructor
    · split_ifs <;> simp
    · simp
  have hInlIdentity_28 : DepCondition_2 s (0 : FamElimInrDepNilData dep → ℝ≥0) := ⟨hwk, b₀, Or.inl (by rw [hsbImpl b₀]; simp)⟩
  have mk := arithmeticCondition K hN
  obtain ⟨-, hframe⟩ := liouvilleInProof_6 K
  have bGt := K.S.bGt
  obtain ⟨hFilterGt, hRep_4, hDx, -, -⟩ := V.rep s 0 hwk
  have hloc : ∀ α, ArithmeticProofFramework.ResidueGeometry.Loc (a.F α) := a.hElimGt.1
  have hQPos := hN.starPos
  have hIdealEqBy := hN.valuePos_3
  have hk2Impl : 2 ≤ K.k := by
    have h₁ := hN.nodes.1
    have h₂ := hN.powBoundInProof_13 (i := 0) (j := 122) (by norm_num)
    simp at h₂
    omega
  have hkInProof : 0 < K.k := by omega
  have hValueEqZero_15 : (0 : ℝ) < K.k := by exact_mod_cast hkInProof
  have hExpEqNodes : (K.k : ℝ) ≤ Real.exp K.realInProof_2 := hN.nodes.2.2.2.2.1
  have hRealEqBy_4 : K.realInProof_2 ≤ K.J / (K.Q : ℝ) ^ 12 := by
    have := div_le_div_of_nonneg_left hIdealEqBy.le (hN.powStrictBound_2 12)
      (hN.relLe (i := 12) (j := 60) (by norm_num))
    linarith [hN.logDetEqMax.2.1, hN.logDetEqMax.2.2.1]
  have hsigImpl : K.sig ≤ K.lam := by linarith [hN.lamLeSig.2, hN.lamStrictBound]
  have hSigPosIdentity := hN.sigPosInProof
  have hGLeLam : (G₀ : ℝ) ≤ K.Q * K.lam := hG₁.trans (mul_le_mul hgQImpl hsigImpl hSigPosIdentity.le hQPos.le)
  have hu0 : u ≠ 0 := by
    rintro rfl
    exact hvImpl (zero_dvd_iff.1 hu)
  have huG : u ^ G₀ ≠ 0 := pow_ne_zero _ hu0
  have hBGtIdentity_8 := bGt.len.le a.q (u ^ G₀)
  have hSubInProof : ∀ X Y : A.M.Sub Unit,
      A.B.indepConditionNorm a.q (u ^ G₀) X Y ≤ G₀ * normFinrank u * RealValuedLattice.rel X Y := by
    intro X Y
    rw [← depShape]
    exact (hBGtIdentity_8 X Y huG).2
  have hadm2 : ∀ z' : ι → K.C → ℤ, a.IntegralIdentityLogCondition z' → ExpLogCondition K a.q a.PrimrecConstCondition 2 z' := fun z' h l' I =>
    (h l' I).trans (by gcongr; norm_num)
  have hValueNonneg_92 : 0 ≤ normFinrank u := (house u 0).1
  have hCastPosIdentity : (0 : ℝ) < ((a.q : ℕ) : ℝ) := by exact_mod_cast a.q.2.pos
  have hValuationEqBy_5 : 3 * K.x ≤ a.PrimrecConstCondition l * Real.log ((a.q : ℕ) : ℝ) := by
    by_contra hlt'
    have hlt := not_le.1 hlt'
    apply hvImpl
    have h0 : z l = 0 := by
      funext I
      have h₁ := hz l I
      rw [← Real.exp_log (pow_pos hCastPosIdentity (a.PrimrecConstCondition l)), Real.log_pow] at h₁
      exact hN.zEqZero_2 hlt (by norm_num) h₁
    rw [h0]
    exact ToBlocksCondition.valueEqZero_2 K
  have hLogBoundEqPow : K.logBound (a.PrimrecConstCondition l * Real.log ((a.q : ℕ) : ℝ)) ∅ = K.J / (K.Q : ℝ) ^ 12 := by
    rw [RealDepData.logBound, if_pos hValuationEqBy_5, RealDepData.existsMvPolynomialAeval, if_pos rfl, sub_zero]
  let toSubmoduleInProof : Fin K.k → ι → K.C → ℤ := fun v => z + Pi.single l (Pi.single ∅ ((v : ℤ) + 1))
  let ValuationSubringRelativeInequality : Fin K.k → ℤ := fun v => (v : ℤ) + 1
  have inlInr : ∀ v, ValuationSubringRelativeInequality v ≠ 0 := fun v => by simp only [ValuationSubringRelativeInequality]; omega
  by_cases elimNode : ∃ v, -K.val (z l) = ((ValuationSubringRelativeInequality v : ℤ) : A.idealMvPowerSeries)
  ·
    obtain ⟨v, hv'⟩ := elimNode
    have hval' : K.val (z l) = ((-(ValuationSubringRelativeInequality v) : ℤ) : A.idealMvPowerSeries) := by rw [Int.cast_neg, ← hv', neg_neg]
    have finsuppSingle_53 : normFinrank u ≤ K.realInProof_2 := by
      have h₁ := (house u (K.val (z l))).2.2.2.2.2.1 hvImpl hu
      have h₂ := (house (K.val (z l)) 0).2.1
      have h₃ := (house (0 : A.idealMvPowerSeries) 0).2.2.2.2.2.2.1 (-(ValuationSubringRelativeInequality v)) K.realInProof_2 (by linarith [hN.logDetEqMax.1]) (by
        have hv1 : ((v : ℕ) : ℝ) + 1 ≤ K.k := by exact_mod_cast v.2
        simp only [ValuationSubringRelativeInequality]
        push_cast
        rw [abs_neg, abs_of_nonneg (by positivity)]
        linarith)
      rw [hval'] at h₁ h₂
      linarith
    exact ToBlocksCondition.lenLeMul hN (hSubInProof _ _) (Nat.cast_nonneg G₀) hGLeLam hValueNonneg_92 finsuppSingle_53
      (ToBlocksCondition.relLeOne _ _)
  simp only [not_exists] at elimNode
  have hzvImpl : ∀ v, ExpLogCondition K a.q a.PrimrecConstCondition 2 (toSubmoduleInProof v) := by
    intro v l' I
    have h₁ := hz l' I
    have hq1Impl : (1 : ℝ) ≤ ((a.q : ℕ) : ℝ) ^ a.PrimrecConstCondition l' :=
      one_le_pow₀ (by exact_mod_cast a.q.2.one_lt.le)
    have he1 : Real.exp K.realInProof_2 ≤ Real.exp (K.J / (K.Q : ℝ) ^ 12) := Real.exp_le_exp.2 hRealEqBy_4
    have hB : (0 : ℝ) ≤ Real.exp (K.J / (K.Q : ℝ) ^ 12) := (Real.exp_pos _).le
    have hv1 : ((v : ℕ) : ℝ) + 1 ≤ K.k := by exact_mod_cast v.2
    have hsingle : |((Pi.single l (Pi.single (∅ : K.C) ((v : ℤ) + 1)) : ι → K.C → ℤ) l' I : ℝ)| ≤
        ((a.q : ℕ) : ℝ) ^ a.PrimrecConstCondition l' * Real.exp (K.logBound (a.PrimrecConstCondition l' * Real.log ((a.q : ℕ) : ℝ)) I) := by
      by_cases hl' : l' = l
      · subst hl'
        by_cases hI : I = ∅
        · subst hI
          rw [hLogBoundEqPow]
          simp only [Pi.single_eq_same]
          push_cast
          rw [abs_of_nonneg (by positivity)]
          nlinarith
        · rw [Pi.single_eq_same, Pi.single_eq_of_ne hI, Int.cast_zero, abs_zero]
          positivity
      · rw [Pi.single_eq_of_ne hl', Pi.zero_apply, Int.cast_zero, abs_zero]
        positivity
    simp only [Nat.cast_one, one_mul] at h₁
    calc |((toSubmoduleInProof v l' I : ℤ) : ℝ)| ≤ |((z l' I : ℤ) : ℝ)| +
          |((Pi.single l (Pi.single (∅ : K.C) ((v : ℤ) + 1)) : ι → K.C → ℤ) l' I : ℝ)| := by
          simp only [toSubmoduleInProof, Pi.add_apply]
          push_cast
          exact abs_add_le _ _
      _ ≤ 2 * (((a.q : ℕ) : ℝ) ^ a.PrimrecConstCondition l' * Real.exp (K.logBound (a.PrimrecConstCondition l' * Real.log ((a.q : ℕ) : ℝ)) I)) := by
        linarith
  have hToSubmoduleEqAdd : ∀ v, K.val (toSubmoduleInProof v l) = K.val (z l) + ((ValuationSubringRelativeInequality v : ℤ) : A.idealMvPowerSeries) := by
    intro v
    simp only [toSubmoduleInProof, ValuationSubringRelativeInequality, Pi.add_apply, Pi.single_eq_same]
    rw [ToBlocksCondition.addNePadicValRat, ToBlocksCondition.singleIdentity_48]
  have hpullImpl : ∀ v, subalgebraMvPolynomial (submoduleInProof_21 (a.mv (toSubmoduleInProof v)) a.F) (eNNRealIdentity (matrixDep_3 K dep (toSubmoduleInProof v)) a.F) K.π ∧
      TopBotCondition (matrixDep_3 K dep (toSubmoduleInProof v)) (K.mvPolynomialIffEval (matrixInProof_2 dep))
        (matrixInProof_31 (fun _ : Unit => ((b₀, false) : matrixInProof_2 dep)) (fun _ => (b₀, true))
          (fun _ => ((ValuationSubringRelativeInequality v : ℤ) : A.idealMvPowerSeries)) (matrixDep_4 K dep z)) := by
    intro v
    refine ⟨a.submoduleMatrixDep _ (hzvImpl v), ?_⟩
    have hp := (hframe dep (toSubmoduleInProof v) 0).2.2.2.1
    rw [(hframe dep 0 0).1, zero_add] at hp
    rwa [ToBlocksCondition.matrixEqMatrixDep K hSigInProof_3 hSigInProof_5 z (toSubmoduleInProof v) _ (fun l' hl' => by
      simp [toSubmoduleInProof, Pi.single_eq_of_ne hl']) (hToSubmoduleEqAdd v)]
  have hilImpl : SubMembershipCondition (fun j : Fin n => G.wt dep s 0 (((b₀, false) : matrixInProof_2 dep), j))
      (fun j : Fin n => G.wt dep s 0 (((b₀, true) : matrixInProof_2 dep), j)) := by
    have ho : G.FamElimInrDepNilData.matrixDep b₀ < n := by rw [hSigInProof_4]; exact hN.nStrictBound
    have e₁ : (fun j : Fin n => G.wt dep s 0 (((b₀, false) : matrixInProof_2 dep), j)) =
        depInProof_3 (G.FamElimInrDepNilData.matrixDep b₀) (0 + 1) := by
      funext j
      simp [G.wt, depInProof_3, hSigInProof_4, hsbImpl]
    have e₀ : (fun j : Fin n => G.wt dep s 0 (((b₀, true) : matrixInProof_2 dep), j)) =
        depInProof_3 (G.FamElimInrDepNilData.matrixDep b₀) 0 := by
      funext j
      simp [G.wt, depInProof_3, hSigInProof_4]
    rw [e₁, e₀, ToBlocksCondition.depInProof_47 ho, ToBlocksCondition.depInProof_47 ho]
    exact leSelfAddLtOrGe _ 0
  obtain ⟨C, hCD, hLiouvilleMatrix⟩ := liouvilleInProof_29 K hN a.F (K.mvPolynomialIffEval (matrixInProof_2 dep)) (matrixDep_4 K dep z) (b₀, false)
    (b₀, true) (G.wt dep s 0) (V.x s 0) ValuationSubringRelativeInequality (fun v => a.mv (toSubmoduleInProof v)) (fun v => matrixDep_3 K dep (toSubmoduleInProof v))
    hloc (by simp) hilImpl (fun v w h => by simpa [ValuationSubringRelativeInequality, Fin.ext_iff] using h)
    (fun v => by
      have := v.2
      simp only [ValuationSubringRelativeInequality]
      rw [abs_of_nonneg (by positivity)]
      omega)
    hFilterGt hRep_4 (fun P => (hframe dep z z).2.2.2.2.1 P) hpullImpl
  have hUnfoldIdentity_3 : varLocalHeight (0 : A.idealMvPowerSeries) ≤ 3 * K.J := by
    have := (house (0 : A.idealMvPowerSeries) 0).2.2.2.2.2.2.1 0 0 le_rfl (by simp)
    simp only [Int.cast_zero] at this
    linarith
  have hShape_2 : ∀ v, (0 : A.idealMvPowerSeries) ≠ ((ValuationSubringRelativeInequality v : ℤ) : A.idealMvPowerSeries) := fun v h => by
    have h' : ((ValuationSubringRelativeInequality v : ℤ) : A.idealMvPowerSeries) = 0 := h.symm
    exact inlInr v (by exact_mod_cast h')
  have logInProof_150 : 0 ≤ Real.log ((a.q : ℕ) : ℝ) := Real.log_natCast_nonneg _
  have hMulEqBy_89 : varLocalHeight (K.val (z l)) ≤ 3 * K.J := by
    have hX : ∀ I, 0 ≤ a.PrimrecConstCondition l * Real.log ((a.q : ℕ) : ℝ) + K.J / (K.Q : ℝ) ^ 12 - K.existsMvPolynomialAeval I :=
      fun I => by linarith [(hN.valueNonneg_291 I).2, hN.logDetEqMax.2.2.2.2.2, div_pos hIdealEqBy (hN.powStrictBound_2 12)]
    have hb := ToBlocksCondition.addBound_359 house K hN (z l) _ hX (fun I => by
      have h₁ := hz l I
      simp only [Nat.cast_one, one_mul] at h₁
      rw [RealDepData.logBound, if_pos hValuationEqBy_5] at h₁
      rwa [add_sub_assoc, Real.exp_add, ← Real.log_pow, Real.exp_log (pow_pos hCastPosIdentity _)])
    have h₁ := (a.valuationBound l).2
    have h₂ : K.J / K.Q ≤ K.J / 100 := div_le_div_of_nonneg_left hIdealEqBy.le (by norm_num) hN.leTransOnePosLe
    have h₃ : K.J / (K.Q : ℝ) ^ 12 ≤ K.J / K.Q :=
      div_le_div_of_nonneg_left hIdealEqBy.le hQPos
        (by simpa using hN.relLe (i := 1) (j := 12) (by norm_num))
    have h₄ : (1 : ℝ) ≤ K.J / 100 := by
      rw [le_div_iff₀ (by norm_num)]
      have := hN.powBoundInProof_9
      have := hN.powLeF (i := 1) (j := 60) (by norm_num)
      nlinarith [hN.leTransOnePosLe]
    linarith
  have logNumberField_4 : normFinrank u ≤ 3 * K.J := by
    have h₁ := (house u (K.val (z l))).2.2.2.2.2.1 hvImpl hu
    have h₂ := (house (K.val (z l)) 0).2.1
    linarith
  have hAddZeroIdentity_3 := ToBlocksCondition.matrixEqMatrixDep K hSigInProof_3 hSigInProof_5 z z 0 (fun _ _ => rfl) (by rw [add_zero])
  have hUpdateIdentity_3 := ToBlocksCondition.matrixEqMatrixDep K hSigInProof_3 hSigInProof_5 z (Function.update z l 0) (-K.val (z l))
    (fun l' hl' => Function.update_of_ne hl' _ _) (by
      rw [Function.update_self, ToBlocksCondition.valueEqZero_2, add_neg_cancel])
  have hlhs : varLocalHeight (-K.val (z l)) ≤ 3 * K.J := by
    rw [(house (K.val (z l)) 0).2.2.2.2.1]
    exact hMulEqBy_89
  have hFinrankIdentityGeDep := hLiouvilleMatrix 0 hUnfoldIdentity_3 hShape_2
  rw [hAddZeroIdentity_3] at hFinrankIdentityGeDep
  have hFrameGeDep := hLiouvilleMatrix (-K.val (z l)) hlhs elimNode
  rw [hUpdateIdentity_3] at hFrameGeDep
  have hcondImpl : ∀ β, s β ≤ (0 : FamElimInrDepNilData dep → ℝ≥0) β ∨
      Function.update z l 0 (G.FamElimInrDepNilData.submatrixIdentity β) = (0 : ι → K.C → ℤ) (G.FamElimInrDepNilData.submatrixIdentity β) := by
    intro β
    by_cases hβ : G.FamElimInrDepNilData.submatrixIdentity β = l
    · right
      rw [hβ]
      simp
    · left
      rw [hs β]
      simp [hβ]
  have hDepEqBy_2 := liouvilleInProof_9 K hN a.F (Function.update z l 0) 0 s 0 _ _ _ _ _ hcondImpl hFrameGeDep
  have rk := liouvilleInProof_2 K hN a.F (matrixDep_4 K dep z)
  have finrankIntermediateField := liouvilleInProof_2 K hN a.F (K.mvPolynomialIffEval (matrixInProof_2 dep))
  have bMemV := liouvilleInProof_2 K hN a.F (matrixDep_4 K dep 0)
  have hHframeIdentity := (hframe dep (-z) z).2.2.2.1
  rw [add_neg_cancel, (hframe dep 0 0).1] at hHframeIdentity
  have hback := rk.back (matrixDep_3 K dep z) (matrixDep_3 K dep (-z)) (K.mvPolynomialIffEval (matrixInProof_2 dep)) (a.mv z) _ _ _ 98 _ hloc
    (a.submoduleMatrixDep z (hadm2 z hz)) ((hframe dep z z).2.2.1) hHframeIdentity hFinrankIdentityGeDep
  have hExpPosIdentity_2 : (K.k : ℝ) * (2 * K.erImpl 60) ≤ K.k * K.erImpl 50 := by
    have h₁ := hN.mulBoundInProof_6 (i := 50) (j := 60) (by norm_num)
    have h₂ := hN.valuePos_4 60
    exact mul_le_mul_of_nonneg_left (by linarith) hValueEqZero_15.le
  have hMulEqBy_21 : (K.k : ℝ) * (2 * K.erImpl 60) ≤ K.k * K.erImpl 52 := by
    have h₁ := hN.mulBoundInProof_6 (i := 52) (j := 60) (by norm_num)
    have h₂ := hN.valuePos_4 60
    exact mul_le_mul_of_nonneg_left (by linarith) hValueEqZero_15.le
  have hAevalNeZero_4 : 2 ≤ K.Q ^ 10 := by
    have := hN.powBoundInProof_13 (i := 0) (j := 10) (by norm_num)
    simp at this
    omega
  have hHL := liouvilleInProof_19 a hN shape K.k s 0 ((a.mv z)⁻¹ • C.ringHomBound 0) hkInProof hwk
    (finrankIntermediateField.mono _ _ _ _ _ _ _ _ hback hExpPosIdentity_2 (by norm_num) hAevalNeZero_4)
  rw [(mk.mv (a.mv z)⁻¹ (C.ringHomBound 0) hFinrankIdentityGeDep.1.1).1] at hHL
  have hce := hN.mulBoundInProof_13
  obtain ⟨c, hc₁, hc₂, hAlgebraMapLeT⟩ := bGt.aevalEqAlgebraMap.level C a.q (-K.val (z l)) u G₀ (K.k * ⌈K.erImpl 4⌉₊)
    ((K.k : ℤ) * V.subMembership s 0 b - ((K.k * ⌈K.erImpl 4⌉₊ : ℕ) : ℤ)) hk2Impl (neg_ne_zero.2 hvImpl)
    (dvd_neg.2 hu) inlInr elimNode (Nat.mul_pos hkInProof hce.2.2.1)
  have hSLeMul_2 : ∑ v, A.D (a.mv (toSubmoduleInProof v) • V.x s 0) = K.k * A.D (V.x s 0) := hCD
  simp only [hSLeMul_2] at hAlgebraMapLeT
  have hMaxEqLeTrans_3 : (K.k : ℤ) * V.subMembership s 0 b - (K.k : ℤ) * (⌈K.erImpl 4⌉₊ : ℤ) < c := by
    push_cast at hc₁
    linarith
  have hMaxEqLeTrans_4 : c ≤ (K.k : ℤ) * V.subMembership s 0 b := by
    push_cast at hc₂
    linarith
  have hLevelEqBy_2 : (K.k : ℝ) * (V.subMembership s 0 b : ℝ) - (K.k : ℝ) * (⌈K.erImpl 4⌉₊ : ℝ) < c := by
    exact_mod_cast hMaxEqLeTrans_3
  have hLevelEqBy : (c : ℝ) ≤ (K.k : ℝ) * (V.subMembership s 0 b : ℝ) := by exact_mod_cast hMaxEqLeTrans_4
  have hAevalIdentity_42 : -(⌈K.erImpl 4⌉₊ : ℝ) ≤ (c : ℝ) / K.k - V.subMembership s 0 b ∧
      (c : ℝ) / K.k - V.subMembership s 0 b ≤ 0 := by
    have e : (c : ℝ) / K.k - V.subMembership s 0 b = ((c : ℝ) - K.k * V.subMembership s 0 b) / K.k := by
      field_simp
    rw [e]
    constructor
    · rw [le_div_iff₀ hValueEqZero_15]
      linarith
    · rw [div_le_iff₀ hValueEqZero_15]
      linarith
  have hSubMembershipEqBy : |(c : ℝ) / K.k - V.subMembership s 0 b| ≤ 2 * K.erImpl 4 := by
    rw [abs_le]
    constructor <;> linarith [hAevalIdentity_42.1, hAevalIdentity_42.2, hce.2.1]
  have hw₁ := V.subInProof s 0 b
  have hw₂ := V.subInProof s 0 (b - g)
  have hSigIdentity : (((c - (G₀ : ℤ) * (K.k : ℤ) : ℤ)) : ℝ) = (c : ℝ) - G₀ * K.k := by
    push_cast
    ring
  have hSigEqBy : |(((c - (G₀ : ℤ) * (K.k : ℤ) : ℤ)) : ℝ) / K.k - V.subMembership s 0 (b - g)| ≤
      5 * K.erImpl 4 := by
    have e : (((c - (G₀ : ℤ) * (K.k : ℤ) : ℤ)) : ℝ) / K.k = (c : ℝ) / K.k - G₀ := by
      rw [hSigIdentity]
      field_simp
    rw [e, abs_le]
    have hb : (b - g) * K.sig = b * K.sig - g * K.sig := by ring
    have h4 := hN.oneBound_7 (i := 4) (by norm_num)
    constructor <;> linarith [hAevalIdentity_42.1, hAevalIdentity_42.2, hw₁.1, hw₁.2, hw₂.1, hw₂.2, hce.2.1]
  have ts₁ := liouvilleInProof_20 a hN shape K.k 2 z s 0 (C.ringHomBound 0) c (V.subMembership s 0 b) (2 * K.erImpl 4) hkInProof hInlIdentity_28
    (rk.mono _ _ _ _ _ _ _ _ hFinrankIdentityGeDep hMulEqBy_21 (by norm_num) le_rfl) hSubMembershipEqBy
  have ts₂ := liouvilleInProof_20 a hN shape K.k 2 0 s 0 (C.ringHomBound (-K.val (z l))) (c - (G₀ : ℤ) * (K.k : ℤ))
    (V.subMembership s 0 (b - g)) (5 * K.erImpl 4) hkInProof hInlIdentity_28
    (bMemV.mono _ _ _ _ _ _ _ _ hDepEqBy_2 hMulEqBy_21 (by norm_num) le_rfl) hSigEqBy
  rw [hSigIdentity] at ts₂
  have hadm0 : a.IntegralIdentityLogCondition 0 := fun l' I => by
    simp only [Pi.zero_apply, Int.cast_zero, abs_zero]
    positivity
  have hShapeIdentity_2 := ((liouvilleInProof_7 a hN shape V).2 ⟨z, s, 0, b⟩ ⟨hz, hInlIdentity_28⟩).1
  have hShapeIdentity := ((liouvilleInProof_7 a hN shape V).2 ⟨0, s, 0, b - g⟩ ⟨hadm0, hInlIdentity_28⟩).1
  have hPowEqBy_38 : 3 + (2 + 2) ≤ K.Q ^ 9 ∧ (2 + 2) + 3 ≤ K.Q ^ 9 := by
    have := hN.powBoundInProof_13 (i := 0) (j := 9) (by norm_num)
    simp at this
    omega
  have dA := (liouvilleInProof_8 a hN shape).2 _ _ _ _ _ _ _ hShapeIdentity_2 ts₁ hPowEqBy_38.1
  have dBImpl := (liouvilleInProof_8 a hN shape).2 _ _ _ _ _ _ _ ts₂ hShapeIdentity hPowEqBy_38.2
  have hmid := ToBlocksCondition.midLeMul hN (by exact_mod_cast hkInProof) (hBGtIdentity_8 _ _ huG).1
    (by push_cast; exact mul_le_mul_of_nonneg_left hce.1 hValueEqZero_15.le) hAlgebraMapLeT hHL hDx
    hN.nodes.2.2.2.2.2.1
  have hLamIdentity_34 : (G₀ : ℝ) * normFinrank u ≤ K.Q * K.lam * (3 * K.J) :=
    mul_le_mul hGLeLam logNumberField_4 hValueNonneg_92 (mul_nonneg hQPos.le hN.lamStrictBound.le)
  have hd₁ := RealValuedLattice.relBound_10 (V.val ⟨z, s, 0, b⟩) ((C.ringHomBound 0).step c)
  have hd₂ := RealValuedLattice.relBound_10 ((C.ringHomBound (-K.val (z l))).step ((c : ℝ) - G₀ * K.k))
    (V.val ⟨0, s, 0, b - g⟩)
  exact ToBlocksCondition.primrecSuccNonneg_7 hN (bGt.len.triImpl _ _ _ _ _ huG) (bGt.len.triImpl _ _ _ _ _ huG)
    (hSubInProof _ _) (hSubInProof _ _) hmid hLamIdentity_34 (RealValuedLattice.relNonneg _ _) (RealValuedLattice.relNonneg _ _) hd₁ hd₂
    dA dBImpl

end Arithmetic.AllDegreesForm.GaussianGeometryMethod.BoundedDegreeImpl
