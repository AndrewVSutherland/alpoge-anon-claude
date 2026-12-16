module
public import P.ResidueConePoints.ProfileLinks.IntegrableLeDoubleFactorial
public import P.GaloisReductionEstimates.LiftingModels.MatrixSubmoduleZMod
public import P.Framework.PrimePowerFiltrations.EquivariantRules.DistBound
public import P.PrimeDigitModels.StableGLModPrimePower.Subfield
public import P.PrimeDigitModels.DigitModelConstruction.SpanUnivGtAdd

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace ZeroFreeHalfPlane.Cone.MeasurableConstEqvTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.PrimePowerModules RadialMetricAction IsCompleteCAT0

variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} [W.IsDense] {D : PrimeDigitModel W} (S : PrimePowerFiltrationSystem D)
  {n : ℕ} {a b c e : ℕ → ℝ → ℝ≥0} {E : MixedSampleSpace → ZMod (p ^ n)}

variable {σ : Type} [Fintype σ] [DecidableEq σ] {A : σ → ℕ → ℝ → ℝ≥0} {F : MixedSampleSpace → σ → ZMod (p ^ n)}

omit [Fact p.Prime] in
theorem measurableConditionGtSub (ha : MeasurableCondition n a) (θ : ℝ≥0) : MeasurableCondition n fun i μ => a i μ - θ := by
  obtain ⟨hm, ⟨B, hB⟩, hmono, hzeroImpl⟩ := ha
  refine ⟨fun m => (hm m).sub measurable_const, ⟨B, fun m μ => tsub_le_self.trans (hB m μ)⟩,
    fun m μ => tsub_le_tsub_right (hmono m μ) θ, fun m hm' => ?_⟩
  funext μ
  simp [hzeroImpl m hm']

omit [Fact p.Prime] in
theorem subIdentity_180 (γ : ℝ → ℝ≥0) (θ : ℝ≥0) :
    ZeroFreeHalfPlane.aevalEqRange p (fun μ => γ μ - θ) = fun μ => ZeroFreeHalfPlane.aevalEqRange p γ μ - θ := by
  funext μ
  by_cases h : μ ∈ windowRange p <;> simp [ZeroFreeHalfPlane.aevalEqRange, Set.indicator, h]

theorem indicatorMeasurableSetIoo (ha : MeasurableCondition n a) (i : ℕ) : IsBoundedWeight p (ZeroFreeHalfPlane.aevalEqRange p (a i)) := by
  obtain ⟨hm, ⟨B, hB⟩, -, -⟩ := ha
  refine ⟨(hm i).indicator measurableSet_Ioo, ⟨B, ?_⟩⟩
  rintro _ ⟨μ, -, rfl⟩
  exact (Set.indicator_le_self _ _ μ).trans (hB i μ)

theorem submoduleMatrixGt {Γ : Type} {Z : MixedSampleSpace → Γ} {x y : W.M.F} (hx : IsFixedByStabilizer Z x) (hy : IsFixedByStabilizer Z y) : IsFixedByStabilizer Z (x ⊞₂ y) :=
  fun g hg => by rw [isometrySmulLipschitzWithEq, hx g hg, hy g hg]

omit [W.IsDense] in
theorem matrixEqZero_2 (x : W.M.F) : conePairing (0 : W.M.F) x = 0 := by
  simp [conePairing, radius, dist_comm]


theorem submoduleInjective {j : ℕ} : IsDeterminedBy (LevelLift.submoduleZMod_6 p j 0) (LevelLift.submoduleZMod_9 p j 0 1) := fun _ _ h => congrArg Prod.fst h

theorem submoduleInjective_2 {j : ℕ} : IsDeterminedBy (LevelLift.submoduleZMod_6 p j 1) (LevelLift.submoduleZMod_9 p j 0 1) := fun _ _ h => congrArg Prod.snd h

theorem eNNRealOfRealZeroGt {j : ℕ} {a c : ℕ → ℝ → ℝ≥0} (ha : MeasurableCondition (j + 1) a) (hc : MeasurableCondition (j + 1) c) :
    ResidueGeometry.IsAsymptotic (LevelLift.matrixSubmoduleZMod_2 W j)
      (spanRange S (j + 1) a (LevelLift.submoduleZMod_6 p j 0) ⊞₂ spanRange S (j + 1) c (LevelLift.submoduleZMod_6 p j 1))
      (digitFiltration D (j + 1) (fun i => ZeroFreeHalfPlane.aevalEqRange p (a i)) (LevelLift.submoduleZMod_6 p j 0) ⊞₂
        digitFiltration D (j + 1) (fun i => ZeroFreeHalfPlane.aevalEqRange p (c i)) (LevelLift.submoduleZMod_6 p j 1)) := by
  have g0Impl := LevelLift.generalPositionSubmoduleZMod_2 (p := p) (j := j) 0
  have g1 := LevelLift.generalPositionSubmoduleZMod_2 (p := p) (j := j) 1
  have mulVecMulVecMulVecSmulMem : LevelLift.GeneralPositionImpl (LevelLift.flatInProof p j 0 1) (LevelLift.submoduleZMod_9 p j 0 1) := LevelLift.generalPositionSubmoduleZMod (by norm_num)
  have hd : Disjoint ({LevelLift.oneLeMulOfOneLeOfOneLe_2 p j 0} : Finset MixedAlphabetIndex) {LevelLift.oneLeMulOfOneLeOfOneLe_2 p j 1} := by
    rw [Finset.disjoint_singleton]
    exact fun h => absurd (LevelLift.iffInjectivePrime.1 h) (by norm_num)
  have hLinearMapKer : Indep (LevelLift.submoduleZMod_6 p j 0) (LevelLift.submoduleZMod_6 p j 1) := g0Impl.pEqZero g1 hd
  have powBoundInProof_48 : Indep (LevelLift.submoduleZMod_6 p j 1) (LevelLift.submoduleZMod_6 p j 0) := g1.pEqZero g0Impl hd.symm
  have u0 := g0Impl.valuationIdentity_2
  have u1 := g1.valuationIdentity_2
  obtain ⟨Ξ, hyInProof_2, R⟩ := LevelLift.existsSubmoduleZModSubgroupZMod W j 2
  have ny := spanRange_5 (D := D) (j := j + 1) (indicatorMeasurableSetIoo ha)
  have hMetricIdentity_4 := spanRange_5 (D := D) (j := j + 1) (indicatorMeasurableSetIoo hc)
  have fx : IsFixedByStabilizer (LevelLift.submoduleZMod_6 p j 0) (spanRange S (j + 1) a (LevelLift.submoduleZMod_6 p j 0)) := (spanRange_4 S ha).eqv.aevalEqU u0
  have fx' : IsFixedByStabilizer (LevelLift.submoduleZMod_6 p j 1) (spanRange S (j + 1) c (LevelLift.submoduleZMod_6 p j 1)) := (spanRange_4 S hc).eqv.aevalEqU u1
  have xEqZero := ny.eqv.aevalEqU u0
  have closeInProof := hMetricIdentity_4.eqv.aevalEqU u1
  have xNeZeroIsHomogeneousXNotMem := LevelLift.matrixConditionMatrix (W := W) u0
  have injectiveNeSubmatrix := LevelLift.matrixConditionMatrix (W := W) u1
  have xEqY_8 : IsFixedByStabilizer (LevelLift.submoduleZMod_6 p j 1) (0 : W.M.F) := fun g _ => valueEqZero_4 g
  have n0 : ResidueGeometry.IsAsymptotic Ξ (spanRange S (j + 1) a (LevelLift.submoduleZMod_6 p j 0))
      (digitFiltration D (j + 1) (fun i => ZeroFreeHalfPlane.aevalEqRange p (a i)) (LevelLift.submoduleZMod_6 p j 0)) := by
    have h := matrixGt_8 S ha u0
    unfold ResidueGeometry.IsAsymptotic at h ⊢
    rw [R.two 0 (by norm_num) 1 (by norm_num) (by norm_num) _ _ (mulVecMulVecMulVecSmulMem.renamingZIdentity (fx.mono submoduleInjective))
      (mulVecMulVecMulVecSmulMem.renamingZIdentity (xEqZero.mono submoduleInjective)), boxMidIdentityEq, ResidueGeometry.iInfCongrConeEq powBoundInProof_48 injectiveNeSubmatrix.1 injectiveNeSubmatrix.2 xNeZeroIsHomogeneousXNotMem.2 fx xEqZero]
    exact h
  have n1 : ResidueGeometry.IsAsymptotic Ξ (spanRange S (j + 1) c (LevelLift.submoduleZMod_6 p j 1))
      (digitFiltration D (j + 1) (fun i => ZeroFreeHalfPlane.aevalEqRange p (c i)) (LevelLift.submoduleZMod_6 p j 1)) := by
    have h := matrixGt_8 S hc u1
    unfold ResidueGeometry.IsAsymptotic at h ⊢
    rw [R.two 0 (by norm_num) 1 (by norm_num) (by norm_num) _ _ (mulVecMulVecMulVecSmulMem.renamingZIdentity (fx'.mono submoduleInjective_2))
      (mulVecMulVecMulVecSmulMem.renamingZIdentity (closeInProof.mono submoduleInjective_2)), ResidueGeometry.iInfCongrConeEq hLinearMapKer xNeZeroIsHomogeneousXNotMem.1 xNeZeroIsHomogeneousXNotMem.2 injectiveNeSubmatrix.2 fx' closeInProof]
    exact h
  have mvPolynomialInProof := R.zMod_3 D _ (indicatorMeasurableSetIoo ha) _ u0 fun i _ ω ω' h => by simpa using congrFun h 0
  have k1Impl := R.zMod_3 D _ (indicatorMeasurableSetIoo hc) _ u1 fun i _ ω ω' h => by simpa using congrFun h 1
  have hMatrixGtSubmoduleZMod : conePairing (digitFiltration D (j + 1) (fun i => ZeroFreeHalfPlane.aevalEqRange p (a i)) (LevelLift.submoduleZMod_6 p j 0))
      (digitFiltration D (j + 1) (fun i => ZeroFreeHalfPlane.aevalEqRange p (c i)) (LevelLift.submoduleZMod_6 p j 1)) = 0 := by
    have h := LevelLift.matrixIdentity_27 hLinearMapKer (ny.isCentered _ u0) xEqZero xEqY_8 closeInProof
    rwa [boxEqTop, matrixEqZero_2] at h
  have hMatrixIdentity_86 : conePairing (spanRange S (j + 1) a (LevelLift.submoduleZMod_6 p j 0)) (spanRange S (j + 1) c (LevelLift.submoduleZMod_6 p j 1)) = 0 := by
    have h := LevelLift.matrixIdentity_27 hLinearMapKer ((spanRange_4 S ha).isCentered _ u0) fx xEqY_8 fx'
    rwa [boxEqTop, matrixEqZero_2] at h
  have hn := (matrixInProof_107 R.topInProof mvPolynomialInProof k1Impl n0 n1).2 (by rw [hMatrixIdentity_86, hMatrixGtSubmoduleZMod])
  unfold ResidueGeometry.IsAsymptotic at hn ⊢
  rw [R.two 0 (by norm_num) 1 (by norm_num) (by norm_num) _ _
    (mulVecMulVecMulVecSmulMem.renamingZIdentity (submoduleMatrixGt (fx.mono submoduleInjective) (fx'.mono submoduleInjective_2)))
    (mulVecMulVecMulVecSmulMem.renamingZIdentity (submoduleMatrixGt (xEqZero.mono submoduleInjective) (closeInProof.mono submoduleInjective_2)))] at hn
  exact hn

theorem spanUnivIdentity_2 (n : ℕ) (a c : ℕ → ℝ → ℝ≥0) (E₀ E₁ : MixedSampleSpace → ZMod (p ^ n)) :
    lNeCard S n ![a, c] (fun ω => ![E₀ ω, E₁ ω]) = spanRange S n a E₀ ⊞₂ spanRange S n c E₁ := by
  unfold lNeCard
  rw [LevelLift.spanIdentity_6]
  rfl

theorem coordGtFinCasesGt {E₀ E₁ : MixedSampleSpace → ZMod (p ^ n)} (h : IsUniformLocal (pairVariables E₀ E₁)) : IsUniformLocal fun ω => ![E₀ ω, E₁ ω] := by
  have h' := (ResidueGeometry.coordGt_2 (E₁ := E₀) (E₂ := E₁)).2 h
  convert h' using 2 with ω
  funext α
  fin_cases α <;> rfl

include S in
theorem mulEqSub_7 (ha : MeasurableCondition n a) (θ : ℝ≥0) :
    cardEqT p n a (fun i μ => a i μ - θ) - θ * eNNRealLeMetric p n (fun i μ => a i μ - θ) =
      cardEqT p n (fun i μ => a i μ - θ) (fun i μ => a i μ - θ) := by
  have hp : 3 ≤ p := le_trans (by norm_num) S.seven_le
  obtain ⟨hfin, hm, -⟩ := D.isFiniteMeasureEqReal
  unfold cardEqT eNNRealLeMetric
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hi := indicatorMeasurableSetIoo (p := p) ha i
  have hs : IsBoundedWeight p fun μ => ZeroFreeHalfPlane.aevalEqRange p (a i) μ - θ := hi.intermediateFieldGt measurable_const
  simp only [subIdentity_180, weightInner, weightMass]
  rw [← D.measureIdentity_2 hp, ← integral_const_mul, ← integral_sub]
  · congr 1
    funext μ
    rcases le_total (ZeroFreeHalfPlane.aevalEqRange p (a i) μ) θ with h | h
    · simp [tsub_eq_zero_of_le h]
    · rw [NNReal.coe_sub h]
      ring
  · simpa using (hi.mul hs).integrableInProof (m := D.m) hm
  · simpa using (hs.integrableInProof (m := D.m) hm).const_mul (θ : ℝ)

theorem spanRangeIdentity_22 {j : ℕ} {a c : ℕ → ℝ → ℝ≥0} (ha : MeasurableCondition (j + 1) a) (hc : MeasurableCondition (j + 1) c) (θ : ℝ≥0) :
    ResidueGeometry.aevalEqRange W θ (spanRange S (j + 1) a (LevelLift.submoduleZMod_6 p j 0) ⊞₂ spanRange S (j + 1) c (LevelLift.submoduleZMod_6 p j 1)) =
      spanRange S (j + 1) (fun i μ => a i μ - θ) (LevelLift.submoduleZMod_6 p j 0) ⊞₂
        spanRange S (j + 1) (fun i μ => c i μ - θ) (LevelLift.submoduleZMod_6 p j 1) := by
  have g0Impl := LevelLift.generalPositionSubmoduleZMod_2 (p := p) (j := j) 0
  have g1 := LevelLift.generalPositionSubmoduleZMod_2 (p := p) (j := j) 1
  have mulVecMulVecMulVecSmulMem : LevelLift.GeneralPositionImpl (LevelLift.flatInProof p j 0 1) (LevelLift.submoduleZMod_9 p j 0 1) := LevelLift.generalPositionSubmoduleZMod (by norm_num)
  have symbolInProof_5 : Disjoint ({LevelLift.oneLeMulOfOneLeOfOneLe_2 p j 0} : Finset MixedAlphabetIndex) {LevelLift.oneLeMulOfOneLeOfOneLe_2 p j 1} := by
    rw [Finset.disjoint_singleton]
    exact fun h => absurd (LevelLift.iffInjectivePrime.1 h) (by norm_num)
  have hLinearMapKer : Indep (LevelLift.submoduleZMod_6 p j 0) (LevelLift.submoduleZMod_6 p j 1) := g0Impl.pEqZero g1 symbolInProof_5
  have u0 := g0Impl.valuationIdentity_2
  have u1 := g1.valuationIdentity_2
  have hp : 3 ≤ p := le_trans (by norm_num) S.seven_le
  have ha' := measurableConditionGtSub ha θ
  have hc' := measurableConditionGtSub hc θ
  have hA : ∀ α, MeasurableCondition (j + 1) (![a, c] α) := Fin.forall_fin_two.2 ⟨ha, hc⟩
  have hA' : ∀ α, MeasurableCondition (j + 1) (![fun i μ => a i μ - θ, fun i μ => c i μ - θ] α) := Fin.forall_fin_two.2 ⟨ha', hc'⟩
  have hF := coordGtFinCasesGt (n := j + 1) mulVecMulVecMulVecSmulMem.valuationIdentity_2
  have hu : IsFixedByStabilizer (LevelLift.submoduleZMod_9 p j 0 1)
      (spanRange S (j + 1) a (LevelLift.submoduleZMod_6 p j 0) ⊞₂ spanRange S (j + 1) c (LevelLift.submoduleZMod_6 p j 1)) :=
    submoduleMatrixGt (((spanRange_4 S ha).eqv.aevalEqU u0).mono submoduleInjective) (((spanRange_4 S hc).eqv.aevalEqU u1).mono submoduleInjective_2)
  have hvImpl : IsFixedByStabilizer (LevelLift.submoduleZMod_9 p j 0 1) (spanRange S (j + 1) (fun i μ => a i μ - θ) (LevelLift.submoduleZMod_6 p j 0) ⊞₂
      spanRange S (j + 1) (fun i μ => c i μ - θ) (LevelLift.submoduleZMod_6 p j 1)) :=
    submoduleMatrixGt (((spanRange_4 S ha').eqv.aevalEqU u0).mono submoduleInjective) (((spanRange_4 S hc').eqv.aevalEqU u1).mono submoduleInjective_2)
  set u := spanRange S (j + 1) a (LevelLift.submoduleZMod_6 p j 0) ⊞₂ spanRange S (j + 1) c (LevelLift.submoduleZMod_6 p j 1) with starProjectionInProof
  set v := spanRange S (j + 1) (fun i μ => a i μ - θ) (LevelLift.submoduleZMod_6 p j 0) ⊞₂
      spanRange S (j + 1) (fun i μ => c i μ - θ) (LevelLift.submoduleZMod_6 p j 1) with gramSchmidtNormedInProof_2
  have hAddBound_18 : ∀ i : ℕ, ∃ B : FamElimInrDepNilData, B.Is (LevelLift.submoduleZMod_9 p j 0 1) ∧ LevelLift.submoduleZModMatrix j θ u i = u ⊞₂ θ • B.existsCharZeroIsAlgClosed W := by
    intro i
    have idealIdentity : LevelLift.GeneralPositionImpl (LevelLift.flatInProof p j (2 * i + 2) (2 * i + 3)) (LevelLift.submoduleZMod_9 p j (2 * i + 2) (2 * i + 3)) :=
      LevelLift.generalPositionSubmoduleZMod (by omega)
    have hd : Disjoint (LevelLift.flatInProof p j 0 1) (LevelLift.flatInProof p j (2 * i + 2) (2 * i + 3)) :=
      LevelLift.disjointInProof_3 ⟨by omega, by omega, by omega, by omega⟩
    obtain ⟨B, hB, hneg⟩ := (LevelLift.unionIdentity_3 (W := W) mulVecMulVecMulVecSmulMem idealIdentity hd).1
    exact ⟨B, hB, by rw [hneg]; rfl⟩
  have hK := submoduleMatrixIsClosed (X := W.M.F) (LevelLift.submoduleZMod_9 p j 0 1)
  have hXEqAlgebraMap : ∀ i, ResidueGeometry.aevalEqRange W θ u = projFixedByStabilizer (LevelLift.submoduleZMod_9 p j 0 1) (LevelLift.submoduleZModMatrix j θ u i) := by
    intro i
    obtain ⟨B, hB, hs⟩ := hAddBound_18 i
    rw [hs]
    exact iocIdentity hB hu θ
  have hMatrixEqBy_17 : ∀ i, radius (ResidueGeometry.aevalEqRange W θ u) ^ 2 ≤ conePairing (LevelLift.submoduleZModMatrix j θ u (0 + i)) (ResidueGeometry.aevalEqRange W θ u) := by
    intro i
    have h : conePairing (LevelLift.submoduleZModMatrix j θ u (0 + i)) (projFixedByStabilizer (LevelLift.submoduleZMod_9 p j 0 1) (LevelLift.submoduleZModMatrix j θ u (0 + i))) =
        radius (projFixedByStabilizer (LevelLift.submoduleZMod_9 p j 0 1) (LevelLift.submoduleZModMatrix j θ u (0 + i))) ^ 2 :=
      (projIdentity hK.1 hK.2 (LevelLift.submoduleZModMatrix j θ u (0 + i))).2.1
    rw [hXEqAlgebraMap (0 + i)]
    exact h.ge
  set ξ := digitFiltration D (j + 1) ((fun i => ZeroFreeHalfPlane.aevalEqRange p (a i)) - fun _ _ => θ) (LevelLift.submoduleZMod_6 p j 0) ⊞₂
      digitFiltration D (j + 1) ((fun i => ZeroFreeHalfPlane.aevalEqRange p (c i)) - fun _ _ => θ) (LevelLift.submoduleZMod_6 p j 1) with hξ
  obtain ⟨C, hC⟩ := LevelLift.logHeightLeFinrank_3 D hp (indicatorMeasurableSetIoo (p := p) ha) (indicatorMeasurableSetIoo (p := p) hc) θ hu
    (eNNRealOfRealZeroGt S ha hc) hξ
  have hupImpl : ∀ N : ℕ, radius (ResidueGeometry.aevalEqRange W θ u) ^ 2 ≤ radius ξ ^ 2 + C / (N + 1) := by
    intro N
    obtain ⟨r, -, hr, -⟩ := hC 0 N
    have h1 := LevelLift.cLeMatrix (u := fun i => LevelLift.submoduleZModMatrix j θ u (0 + i)) hMatrixEqBy_17 N
    have h2 := (le_abs_self _).trans
      (matrixLeMul (grpOver (fun i => LevelLift.submoduleZModMatrix j θ u (0 + i)) N) (ResidueGeometry.aevalEqRange W θ u))
    have hn0Impl : 0 ≤ radius (ResidueGeometry.aevalEqRange W θ u) := dist_nonneg
    have hb0Impl : 0 ≤ radius (grpOver (fun i => LevelLift.submoduleZModMatrix j θ u (0 + i)) N) := dist_nonneg
    have hb : radius (ResidueGeometry.aevalEqRange W θ u) ≤ radius (grpOver (fun i => LevelLift.submoduleZModMatrix j θ u (0 + i)) N) := by
      nlinarith
    nlinarith [sq_nonneg r, mul_self_le_mul_self hn0Impl hb]
  have hle : radius (ResidueGeometry.aevalEqRange W θ u) ^ 2 ≤ radius ξ ^ 2 := by
    have ht : Tendsto (fun N : ℕ => radius ξ ^ 2 + C * (1 / ((N : ℝ) + 1))) atTop (𝓝 (radius ξ ^ 2 + C * 0)) :=
      tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul C)
    rw [mul_zero, add_zero] at ht
    exact ge_of_tendsto' ht fun N => by rw [mul_one_div]; exact hupImpl N
  have hCardLePow_3 : ∀ i, IsBoundedWeight p (((fun i => ZeroFreeHalfPlane.aevalEqRange p (a i)) - fun _ _ => θ : ℕ → ℝ → ℝ≥0) i) :=
    fun i => (indicatorMeasurableSetIoo ha i).intermediateFieldGt measurable_const
  have naturalInProof_45 : ∀ i, IsBoundedWeight p (((fun i => ZeroFreeHalfPlane.aevalEqRange p (c i)) - fun _ _ => θ : ℕ → ℝ → ℝ≥0) i) :=
    fun i => (indicatorMeasurableSetIoo hc i).intermediateFieldGt measurable_const
  have hvv : radius v ^ 2 = cardEqT p (j + 1) (fun i μ => a i μ - θ) (fun i μ => a i μ - θ) +
      cardEqT p (j + 1) (fun i μ => c i μ - θ) (fun i μ => c i μ - θ) := by
    rw [← matrixEqPow, gramSchmidtNormedInProof_2, ← spanUnivIdentity_2 S (j + 1) _ _ (LevelLift.submoduleZMod_6 p j 0) (LevelLift.submoduleZMod_6 p j 1), matrixEqSum S hA' hA' hF,
      Fin.sum_univ_two]
    rfl
  have hToPairIdentity : radius ξ ^ 2 = radius v ^ 2 := by
    rw [hvv, ← matrixEqPow, hξ, (LevelLift.addEqMatrix D hCardLePow_3 naturalInProof_45 hCardLePow_3 naturalInProof_45 mulVecMulVecMulVecSmulMem.valuationIdentity_2).2,
      (spanRangeIdentity (D := D) hCardLePow_3 hCardLePow_3 0 u0).2.2, (spanRangeIdentity (D := D) naturalInProof_45 naturalInProof_45 0 u1).2.2, D.measureIdentity_2 hp]
    simp only [cardEqT, weightInner, subIdentity_180, Pi.sub_apply]
  obtain ⟨B, hB, hs⟩ := hAddBound_18 0
  have htop : B.top W = entropyFiltration W (LevelLift.submoduleZMod_9 p j 0 1) := by
    unfold FamElimInrDepNilData.top entropyFiltration
    rw [show B.existsArithmeticAbelianHeights = Setoid.ker (LevelLift.submoduleZMod_9 p j 0 1) from Eq.symm hB]
  have hsum : B.top W ⊞₂ B.existsCharZeroIsAlgClosed W = 0 := by
    rw [boxMidIdentityEq]
    exact LevelLift.topEqZero B
  have hip : conePairing (LevelLift.submoduleZModMatrix j θ u 0) v = conePairing u v - θ * conePairing (B.top W) v := by
    rw [hs]
    exact UnionSdiffOfSubsetDisjointSdiffTheory.matrixIdentity_304 hsum (LevelLift.topInProof_4 (LevelLift.subringInProof_29 hB hu))
      (LevelLift.topInProof_4 (LevelLift.subringInProof_29 hB hvImpl)) θ
  have huv : conePairing u v = cardEqT p (j + 1) a (fun i μ => a i μ - θ) + cardEqT p (j + 1) c (fun i μ => c i μ - θ) := by
    rw [starProjectionInProof, gramSchmidtNormedInProof_2, ← spanUnivIdentity_2 S (j + 1) a c (LevelLift.submoduleZMod_6 p j 0) (LevelLift.submoduleZMod_6 p j 1),
      ← spanUnivIdentity_2 S (j + 1) _ _ (LevelLift.submoduleZMod_6 p j 0) (LevelLift.submoduleZMod_6 p j 1), matrixEqSum S hA hA' hF, Fin.sum_univ_two]
    rfl
  have hVolumeIdentity : conePairing (B.top W) v = eNNRealLeMetric p (j + 1) (fun i μ => a i μ - θ) + eNNRealLeMetric p (j + 1) (fun i μ => c i μ - θ) := by
    obtain ⟨ℒ, hfl, hmem, -, hYIdentity_2⟩ :=
      S.matrixEqZero_5 (n := j + 1) (E := ![LevelLift.submoduleZMod_6 p j 0, LevelLift.submoduleZMod_6 p j 1]) (ResidueGeometry.coordGt_2.2 mulVecMulVecMulVecSmulMem.valuationIdentity_2)
    have hF0 : entropyFiltration W (LevelLift.submoduleZMod_6 p j 0) ∈ ℒ := hmem 0 _ (Cone.gen (Or.inr (Or.inr rfl)))
    have hF1Impl : entropyFiltration W (LevelLift.submoduleZMod_6 p j 1) ∈ ℒ := hmem 1 _ (Cone.gen (Or.inr (Or.inr rfl)))
    have hP0 := hmem 0 _ (coneSpanRange S ha' (E := LevelLift.submoduleZMod_6 p j 0))
    have hP1 := hmem 1 _ (coneSpanRange S hc' (E := LevelLift.submoduleZMod_6 p j 1))
    have hAddNeOff : conePairing (entropyFiltration W (LevelLift.submoduleZMod_6 p j 0)) (spanRange S (j + 1) (fun i μ => c i μ - θ) (LevelLift.submoduleZMod_6 p j 1)) = 0 :=
      hYIdentity_2 0 1 _ _ (by decide) (Cone.gen (Or.inr (Or.inr rfl))) (coneSpanRange S hc')
    have powBoundInProof_69 : conePairing (entropyFiltration W (LevelLift.submoduleZMod_6 p j 1)) (spanRange S (j + 1) (fun i μ => a i μ - θ) (LevelLift.submoduleZMod_6 p j 0)) = 0 :=
      hYIdentity_2 1 0 _ _ (by decide) (Cone.gen (Or.inr (Or.inr rfl))) (coneSpanRange S ha')
    have e1 := hfl.add _ hF0 _ hF1Impl _ (hfl.box _ hP0 _ hP1)
    have e2 := hfl.add _ hP0 _ hP1 _ hF0
    have e3Impl := hfl.add _ hP0 _ hP1 _ hF1Impl
    rw [htop, show LevelLift.submoduleZMod_9 p j 0 1 = pairVariables (LevelLift.submoduleZMod_6 p j 0) (LevelLift.submoduleZMod_6 p j 1) from rfl, (entropyFiltration_pair_and_orthogonal_of_indep hLinearMapKer).1, gramSchmidtNormedInProof_2,
      matrixIdentity (entropyFiltration W (LevelLift.submoduleZMod_6 p j 0) ⊞₂ entropyFiltration W (LevelLift.submoduleZMod_6 p j 1)), e1, matrixIdentity _ (entropyFiltration W (LevelLift.submoduleZMod_6 p j 0)), e2,
      matrixIdentity _ (entropyFiltration W (LevelLift.submoduleZMod_6 p j 1)), e3Impl, matrixIdentity_119 S ha' u0, matrixIdentity_119 S hc' u1, hAddNeOff, powBoundInProof_69]
    ring
  have hlowImpl : conePairing (LevelLift.submoduleZModMatrix j θ u 0) v = radius v ^ 2 := by
    rw [hip, huv, hVolumeIdentity, hvv]
    have ga := mulEqSub_7 S ha θ
    have gc := mulEqSub_7 S hc θ
    linarith
  have hd : dist v (projFixedByStabilizer (LevelLift.submoduleZMod_9 p j 0 1) (LevelLift.submoduleZModMatrix j θ u 0)) ^ 2 ≤
      radius (projFixedByStabilizer (LevelLift.submoduleZMod_9 p j 0 1) (LevelLift.submoduleZModMatrix j θ u 0)) ^ 2 - (2 * conePairing (LevelLift.submoduleZModMatrix j θ u 0) v - radius v ^ 2) :=
    (projIdentity hK.1 hK.2 (LevelLift.submoduleZModMatrix j θ u 0)).2.2.2.2 v hvImpl
  rw [← hXEqAlgebraMap 0, hlowImpl] at hd
  have h2 : dist v (ResidueGeometry.aevalEqRange W θ u) ^ 2 = 0 := le_antisymm (by nlinarith) (sq_nonneg _)
  exact (dist_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 h2)).symm

end ZeroFreeHalfPlane.Cone.MeasurableConstEqvTheory
