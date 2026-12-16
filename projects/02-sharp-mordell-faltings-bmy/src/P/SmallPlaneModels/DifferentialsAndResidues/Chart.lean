module
public import P.SmallPlaneModels.DifferentialsAndResidues.ValuationEqOne
public import P.SmallPlaneModels.DifferentialsAndResidues.ValuationCondition2
public import P.SmallPlaneModels.DifferentialsAndResidues.RedIdentity
public import P.SmallPlaneModels.DifferentialsAndResidues.ValuationSubring

@[expose] public section

noncomputable section

open AlgebraicFunctionFields.V FunctionFieldDifferentials Polynomial Arithmetic.CurveReduction.TruncatedWittVectorCarrier
open scoped WithZero Polynomial.Bivariate

namespace Arithmetic.CurveReduction

variable {p : ℕ} [Fact p.Prime] {k K A : Type} [Field k] [IsAlgClosed k] [Field K] [Algebra k K] [submoduleInProof_4 k K]
  [CharP K p] [CommRing A] [Algebra (TruncatedWittVectorCarrier p k) A] {σ : DepTauCardDepData} {x : σ.EqnNumUnitIrredCases → TruncatedWittVectorCarrier p k}
  {M : RedCoordAlgebraMapRedData p k K A} {z : A}

namespace DepTauCardDepData

abbrev onePointSubfield_2 {ι : Type} (x : ι → TruncatedWittVectorCarrier p k) : ι → k := fun l => toFunCoeff (x l)

def aevalAevalInProof_3 (x : σ.EqnNumUnitIrredCases → TruncatedWittVectorCarrier p k) (u z : A) (a : σ.Γ × Fin 3) : A :=
  aevalAeval u z (chartSize_2 x (σ.s a.1 a.2))

structure CoreCoreAevalEqZeroAevalAevalData (x : σ.EqnNumUnitIrredCases → TruncatedWittVectorCarrier p k) (M : RedCoordAlgebraMapRedData p k K A) (z : A) : Prop where
  core : Core x
  aeval_eq_zero : aevalAeval M.coord z (polynomialMvPolynomial_12 x) = 0
  cardBoundCount : DepConstantFamilyCondition (onePointSubfield_2 x) M.algebraMapIdentity (M.red z)

omit [IsAlgClosed k] in
theorem aevalAevalEq (x : σ.EqnNumUnitIrredCases → TruncatedWittVectorCarrier p k) (c : σ.Γ) :
    natDegreeMapLeArithmetic (kerEqIdeal x c) = kerEqIdeal (onePointSubfield_2 x) c := (mapRingHomIdentity_4 toFunCoeff x c).symm

omit [IsAlgClosed k] in
theorem aevalAevalEq_2 (x : σ.EqnNumUnitIrredCases → TruncatedWittVectorCarrier p k) (c : σ.Γ) (s : σ.mvPowerSeries_2) :
    natDegreeMapLeArithmetic (polynomialMvPolynomial_4 x c s) = polynomialMvPolynomial_4 (onePointSubfield_2 x) c s := (mapRingHomIdentity_6 toFunCoeff x c s).symm

omit [IsAlgClosed k] [CharP K p] [submoduleInProof_4 k K] in
private theorem redEqAevalAeval_2 (c : σ.Γ) (j : Fin 3) :
    M.red (aevalAevalInProof_3 x M.coord z (c, j)) =
      aevalAeval M.algebraMapIdentity (M.red z) (chartSize_2 (onePointSubfield_2 x) (σ.s c j)) := by
  rw [aevalAevalInProof_3, M.redEqAevalAeval, aevalAevalEq_2]

omit [IsAlgClosed k] [CharP K p] [submoduleInProof_4 k K] in
private theorem redEqAevalAeval_3 (c : σ.Γ) :
    M.red (aevalAeval M.coord z (σ.derivativeInProof_3 (kerEqIdeal x) (chartSize_2 x) c)) =
      aevalAeval M.algebraMapIdentity (M.red z) (σ.derivativeInProof_3 (kerEqIdeal (onePointSubfield_2 x)) (chartSize_2 (onePointSubfield_2 x)) c) := by
  have e1 : (fun c => (kerEqIdeal x c).map (mapRingHom toFunCoeff)) = kerEqIdeal (onePointSubfield_2 x) :=
    funext fun c => (mapRingHomIdentity_4 toFunCoeff x c).symm
  have e2 : (fun s => (chartSize_2 x s).map (mapRingHom toFunCoeff)) = chartSize_2 (onePointSubfield_2 x) :=
    funext fun s => (mapRingHomIdentity_6 toFunCoeff x σ.chartSize s).symm
  rw [M.redEqAevalAeval, natDegreeMapLeArithmetic, ← mapRingHomIdentity_3, e1, e2]

private theorem mulIdentity_949 {R : Type} [CommRing R] {e s n n₀ u g t : R} (he : e = n * t)
    (hs : s = n₀ * t) (hu : n₀ * u = g) : e * g = n * u * s := by
  rw [he, hs, ← hu]
  ring

omit [IsAlgClosed k] [submoduleInProof_4 k K] in
theorem Core.redIdentity_19 (h : Core x) {ξ υ : K} (hA : DepConstantFamilyCondition (onePointSubfield_2 x) ξ υ) :
    ∃ (A : Type) (_ : CommRing A) (_ : Algebra (TruncatedWittVectorCarrier p k) A) (M : RedCoordAlgebraMapRedData p k K A) (z : A),
      M.algebraMapIdentity = ξ ∧ M.red z = υ ∧ CoreCoreAevalEqZeroAevalAevalData x M z := by
  obtain ⟨hplImpl, -, hy⟩ := hA.toGenIndexLocRedData.chartMonic.aevalAevalNeZero
  have e := aevalAevalEq x σ.chartSize
  obtain ⟨A, _, _, M, z, hb, hz, h0⟩ := redIdentity_15 (G := polynomialMvPolynomial_12 x) (x := ξ) (y := υ)
    (by rw [e]; exact hplImpl.aeval_eq_zero) (by rw [e]; exact hy)
  refine ⟨A, inferInstance, inferInstance, M, z, hb, hz, h, h0, ?_⟩
  rw [hb, hz]
  exact hA

namespace CoreCoreAevalEqZeroAevalAevalData

variable (h : CoreCoreAevalEqZeroAevalAevalData x M z)
include h

omit [CharP K p] [IsAlgClosed k] [submoduleInProof_4 k K] in
theorem mvPolynomialInProof_17 : CoeffSubfieldCondition k M.algebraMapIdentity :=
  h.cardBoundCount.toGenIndexLocRedData.chartMonic.aevalAevalNeZero.2.1

omit [CharP K p] [IsAlgClosed k] [submoduleInProof_4 k K] in
theorem redNeZero_2 (c : σ.Γ) : M.red (aevalAevalInProof_3 x M.coord z (c, 0)) ≠ 0 := by
  rw [redEqAevalAeval_2]
  intro e
  apply h.cardBoundCount.toGenIndexLocRedData.chartMonic.ne_zero c
  simp only [chartSize_3, chartSize_4, aevalAevalDerivative, e, zero_div]

omit [CharP K p] [IsAlgClosed k] [submoduleInProof_4 k K] in
theorem isUnitAevalAeval (c : σ.Γ) : IsUnit (aevalAevalInProof_3 x M.coord z (c, 0)) :=
  M.redIsUnit _ (h.redNeZero_2 c)

omit [CharP K p] [IsAlgClosed k] [submoduleInProof_4 k K] in
theorem isUnitAevalAeval_2 (c : σ.Γ) :
    IsUnit (aevalAeval M.coord z (σ.derivativeInProof_3 (kerEqIdeal x) (chartSize_2 x) c)) := by
  refine M.redIsUnit _ ?_
  rw [redEqAevalAeval_3]
  intro e
  apply (h.cardBoundCount.toGenIndexLocRedData.chartImpl c).valueNeZero_119
  rw [← h.cardBoundCount.toGenIndexLocRedData.chartMonic.mulIdentity_175 c, chartSize_4, aevalAevalDerivative, map_mul, e, mul_zero, zero_div]

omit [CharP K p] [IsAlgClosed k] [submoduleInProof_4 k K] in
theorem aevalAevalIdentity_34 (c : σ.Γ) (j : Fin 3) :
    aevalAevalInProof_3 x M.coord z (c, j) * Ring.inverse (aevalAevalInProof_3 x M.coord z (c, 0)) *
      aevalAeval M.coord z (chartSize_2 x (σ.s c 0)) = aevalAeval M.coord z (chartSize_2 x (σ.s c j)) := by
  rw [mul_assoc, show aevalAeval M.coord z (chartSize_2 x (σ.s c 0)) = aevalAevalInProof_3 x M.coord z (c, 0) from rfl,
    Ring.inverse_mul_cancel _ (h.isUnitAevalAeval c), mul_one]
  rfl

omit [CharP K p] [IsAlgClosed k] [submoduleInProof_4 k K] in
theorem redIdentity_32 (c : σ.Γ) (j : Fin 3) :
    M.red (aevalAevalInProof_3 x M.coord z (c, j) * Ring.inverse (aevalAevalInProof_3 x M.coord z (c, 0))) =
      σ.chartSize_3 M.algebraMapIdentity (M.red z) (kerEqIdeal (onePointSubfield_2 x)) (chartSize_2 (onePointSubfield_2 x)) c j /
        σ.chartSize_3 M.algebraMapIdentity (M.red z) (kerEqIdeal (onePointSubfield_2 x)) (chartSize_2 (onePointSubfield_2 x)) c 0 := by
  have hy := h.cardBoundCount.toGenIndexLocRedData.chartMonic.aevalAevalNeZero.2.2
  rw [map_mul, M.redIdentity_8, redEqAevalAeval_2, redEqAevalAeval_2, ← div_eq_mul_inv]
  simp only [chartSize_3, chartSize_4, aevalAevalDerivative]
  rw [div_div_div_cancel_right₀ (pow_ne_zero _ hy)]

def chartImpl (h : CoreCoreAevalEqZeroAevalAevalData x M z) (c : σ.Γ) : MonicMonicAevalEqZeroAevalAevalData M (aevalAevalInProof_3 x M.coord z) where
  x := aevalAevalInProof_3 x M.coord z (c, 1) * Ring.inverse (aevalAevalInProof_3 x M.coord z (c, 0))
  y := aevalAevalInProof_3 x M.coord z (c, 2) * Ring.inverse (aevalAevalInProof_3 x M.coord z (c, 0))
  s := aevalAevalInProof_3 x M.coord z (c, 0)
  G := kerEqIdeal x c
  Q a := polynomialMvPolynomial_4 x c (σ.s a.1 a.2) * arithmeticGtUnit x c
  N := 4 * σ.irredInProof + 1
  monic := monicInProof x c
  aeval_eq_zero := (h.core.aevalAevalEqIsUnit h.aeval_eq_zero (h.aevalAevalIdentity_34 c 1) (h.aevalAevalIdentity_34 c 2)
    (h.isUnitAevalAeval c) (h.isUnitAevalAeval_2 c)).1
  inlDualMem := Submodule.subset_span ⟨(c, 0), rfl⟩
  hMulMemSubmodule := by
    rw [mul_assoc, Ring.inverse_mul_cancel _ (h.isUnitAevalAeval c), mul_one]
    exact Submodule.subset_span ⟨(c, 1), rfl⟩
  hRedNeZero_3 := h.redNeZero_2 c
  aevalAevalIdentity_7 := by
    obtain ⟨-, -, hU, κ, -, hκ⟩ := h.core.aevalAevalEqIsUnit h.aeval_eq_zero (h.aevalAevalIdentity_34 c 1)
      (h.aevalAevalIdentity_34 c 2) (h.isUnitAevalAeval c) (h.isUnitAevalAeval_2 c)
    intro a
    have ha := hκ (σ.s a.1 a.2)
    have hs := hκ (σ.s c 0)
    rw [σ.hEqInProof_3] at ha hs
    rw [map_mul]
    exact mulIdentity_949 ha hs hU
  intermediateFieldEqTop := by
    rw [h.redIdentity_32 c 1, h.redIdentity_32 c 2]
    exact (h.cardBoundCount.toGenIndexLocRedData.chartMonic.finsuppEqAdd c).intermediateFieldEqTop
  mvPolynomialInProof_17 := by
    rw [h.redIdentity_32 c 1]
    exact h.cardBoundCount.toGenIndexLocRedData.chartMonic.mvPolynomialInProof_17 c

omit [CharP K p] [IsAlgClosed k] [submoduleInProof_4 k K] in
theorem chartIdentity_6 (c : σ.Γ) : (h.chartImpl c).G = kerEqIdeal x c := rfl

omit [CharP K p] [IsAlgClosed k] [submoduleInProof_4 k K] in
theorem redIdentity_11 (c : σ.Γ) : M.red (h.chartImpl c).x =
    σ.toAffinePoint_4 M.algebraMapIdentity (M.red z) (kerEqIdeal (onePointSubfield_2 x)) (chartSize_2 (onePointSubfield_2 x)) c :=
  h.redIdentity_32 c 1

omit [CharP K p] [IsAlgClosed k] [submoduleInProof_4 k K] in
theorem redIdentity_12 (c : σ.Γ) : M.red (h.chartImpl c).y =
    σ.toAffinePoint_5 M.algebraMapIdentity (M.red z) (kerEqIdeal (onePointSubfield_2 x)) (chartSize_2 (onePointSubfield_2 x)) c :=
  h.redIdentity_32 c 2

omit [CharP K p] [IsAlgClosed k] [submoduleInProof_4 k K] in
theorem chartEqCoord : (h.chartImpl σ.chartSize).x = M.coord ∧ (h.chartImpl σ.chartSize).y = z := by
  have ev : ∀ {B B' : (TruncatedWittVectorCarrier p k)[X][Y]}, polynomialMvPolynomial_12 x ∣ B - B' →
      aevalAeval M.coord z B = aevalAeval M.coord z B' := fun ⟨r, hr⟩ => by
    rw [← sub_eq_zero, ← map_sub, hr, map_mul, h.aeval_eq_zero, zero_mul]
  have hu := h.isUnitAevalAeval σ.chartSize
  have e1 := ev h.core.hChartSizeDivisibility
  have e2 := ev h.core.famMatrix_2
  rw [map_mul, aevalAeval_C, aeval_X] at e1
  rw [map_mul, aevalAeval_Y] at e2
  constructor
  · show aevalAeval M.coord z (chartSize_2 x (σ.s σ.chartSize 1)) *
      Ring.inverse (aevalAeval M.coord z (chartSize_2 x (σ.s σ.chartSize 0))) = M.coord
    rw [e1, mul_assoc, Ring.mul_inverse_cancel (aevalAeval M.coord z (chartSize_2 x (σ.s σ.chartSize 0))) hu, mul_one]
  · show aevalAeval M.coord z (chartSize_2 x (σ.s σ.chartSize 2)) *
      Ring.inverse (aevalAeval M.coord z (chartSize_2 x (σ.s σ.chartSize 0))) = z
    rw [e2, mul_assoc, Ring.mul_inverse_cancel (aevalAeval M.coord z (chartSize_2 x (σ.s σ.chartSize 0))) hu, mul_one]

omit [CharP K p] [IsAlgClosed k] [submoduleInProof_4 k K] in
theorem finitePlaceIffField (c : σ.Γ) (P : valuationSubringInProof k K) : (h.chartImpl c).ValuationCondition P ↔
    σ.EtaCondition M.algebraMapIdentity (M.red z) (kerEqIdeal (onePointSubfield_2 x)) (chartSize_2 (onePointSubfield_2 x)) c P := by
  rw [MonicMonicAevalEqZeroAevalAevalData.ValuationCondition, h.redIdentity_11, h.redIdentity_12, h.chartIdentity_6, aevalAevalEq]

omit [CharP K p] [IsAlgClosed k] [submoduleInProof_4 k K] in
theorem aevalAevalEqEvalEval (c : σ.Γ) : ∃ κ : A, IsUnit κ ∧ ∀ s, aevalAeval M.coord z (chartSize_2 x s) =
    aevalAeval (h.chartImpl c).x (h.chartImpl c).y (polynomialMvPolynomial_4 x c s) * κ ^ σ.wt s := by
  obtain ⟨-, -, -, κ, hκ, hvImpl⟩ := h.core.aevalAevalEqIsUnit h.aeval_eq_zero (h.aevalAevalIdentity_34 c 1)
    (h.aevalAevalIdentity_34 c 2) (h.isUnitAevalAeval c) (h.isUnitAevalAeval_2 c)
  exact ⟨κ, hκ, hvImpl⟩

omit [CharP K p] [IsAlgClosed k] [submoduleInProof_4 k K] in
theorem chartEqAevalAeval (c c' : σ.Γ) :
    (h.chartImpl c').x * aevalAeval (h.chartImpl c).x (h.chartImpl c).y (polynomialMvPolynomial_4 x c (σ.s c' 0)) =
      aevalAeval (h.chartImpl c).x (h.chartImpl c).y (polynomialMvPolynomial_4 x c (σ.s c' 1)) := by
  obtain ⟨κ, hκ, hvImpl⟩ := h.aevalAevalEqEvalEval c
  have h0 := hvImpl (σ.s c' 0)
  have h1 := hvImpl (σ.s c' 1)
  rw [σ.hEqInProof_3] at h0 h1
  refine (hκ.pow 4).mul_right_cancel ?_
  rw [mul_assoc, ← h0, ← h1]
  exact h.aevalAevalIdentity_34 c' 1

omit [CharP K p] [IsAlgClosed k] [submoduleInProof_4 k K] in
theorem jLeFinrank (P : valuationSubringInProof k K) : ∃ c, (h.chartImpl c).ValuationCondition P := by
  rcases h.cardBoundCount.toGenIndexLocRedData.cover P with hP | hP
  · exact ⟨_, (h.finitePlaceIffField _ P).2 hP⟩
  · exact ⟨_, (h.finitePlaceIffField _ P).2 hP⟩

theorem aevalAevalCoord (P : valuationSubringInProof k K) : M.SubalgebraRedCondition (aevalAevalInProof_3 x M.coord z) P := by
  obtain ⟨c, hc⟩ := h.jLeFinrank P
  exact hc.aevalAevalCoord h.mvPolynomialInProof_17

theorem coordInProof_9 : Nonempty (LiftValuationSubringLiftIsRegular M (aevalAevalInProof_3 x M.coord z)) :=
  Arithmetic.CurveReduction.coordInProof_9 fun P => by
    obtain ⟨c, hc⟩ := h.jLeFinrank P
    exact hc.existsLift_3

end CoreCoreAevalEqZeroAevalAevalData

end DepTauCardDepData

end Arithmetic.CurveReduction
