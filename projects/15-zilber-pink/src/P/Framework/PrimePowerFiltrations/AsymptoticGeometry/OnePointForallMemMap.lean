module

public import P.Framework.PrimePowerFiltrations.AsymptoticGeometry.WeightedProjectiveModel

public import P.Framework.PrimePowerFiltrations.AsymptoticGeometry.CommuteMvPolynomialCondition

@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

noncomputable section

namespace ArithmeticProofFramework.ResidueGeometry.OnePointMeasurableRealToNNRealTheory

open RadialMetricAction IsCompleteCAT0

variable {p : ℕ} [Fact p.Prime] {M : FiniteMassSubmoduleSystem.{0} (PrimeFieldClosure p)}

section Curves

variable (N : Finset (OnePoint (ZMod p))) {z z' : OnePoint (ZMod p) → M.F} (s : OnePoint (ZMod p))

@[simp] theorem invFunEqU (v : OnePoint (ZMod p)) :
    Function.invFun (onePointEmbedding (K := PrimeFieldClosure p) p) (onePointEmbedding p v) = v :=
  Function.leftInverse_invFun (onePointEmbedding (K := PrimeFieldClosure p) p).injective v

theorem memMapInvFunEq (h : ∀ v ∈ N, z v = z' v) : fibZMod p N z s = fibZMod p N z' s := by
  unfold fibZMod
  refine rangeConditionOnePointEq p _ _ _ _ fun v hvImpl => ?_
  obtain ⟨u, hu, rfl⟩ := Finset.mem_map.1 hvImpl
  simpa only [invFunEqU] using h u hu

theorem distBound_33 : dist (fibZMod p N z s) (fibZMod p N z' s) ≤ ∑ v ∈ N, dist (z v) (z' v) := by
  unfold fibZMod; refine (distBound_8 p _ _ _ _).trans_eq ?_; simp only [Finset.sum_map, invFunEqU]

theorem valueEqZero_38 : fibZMod p N (fun _ => (0 : M.F)) s = 0 := by unfold fibZMod; exact valueEqZero_45 p _ _

theorem forallMemMapCardIdentityEq (s') : radius (fibZMod p N z s) = radius (fibZMod p N z s') := by unfold fibZMod; exact sqEqSqValueNonnegEq p _ _ _ _

variable {n n' : M.F} (hn : L2Filtration.IsOpposite n n') (hk : ∀ v ∈ N, IdealIndRenameBindData n n' (z v))

include hn hk

theorem invFunCard : IdealIndRenameBindData n n' (fibZMod p N z s) := by
  refine (hn.sEqStep _).1 (onePointLab p _ _ _ hn fun v hvImpl => ?_)
  obtain ⟨u, hu, rfl⟩ := Finset.mem_map.1 hvImpl
  rw [invFunEqU]; exact (hn.sEqStep _).2 (hk u hu)

theorem cardIdentity_36 (c : ℝ≥0) :
    fibZMod p N (fun v => z v ⊞₂ c • n) s = fibZMod p N z s ⊞₂ (N.card * c) • n := by
  unfold fibZMod
  rw [sumIdentity_6 p _ _ _ hn (fun v hvImpl => ?_) (fun _ => c), Finset.sum_const, Finset.card_map,
    nsmul_eq_mul]
  obtain ⟨u, hu, rfl⟩ := Finset.mem_map.1 hvImpl
  rw [invFunEqU]; exact (hn.sEqStep _).2 (hk u hu)

end Curves

section PrimeNeZeroCondition

variable {s t : OnePoint (ZMod p)}

theorem valueEqZero_139 (s : OnePoint (ZMod p)) : pointCovector s (pointVector s) = 0 := by
  cases s <;> simp [pointCovector, pointVector, finsuppLapplyIdentity_2]

theorem valueNeZero_72 (h : s ≠ t) : pointCovector s (pointVector t) ≠ 0 := by
  cases s <;> cases t <;> simp_all [pointCovector, pointVector, finsuppLapplyIdentity_2, sub_eq_zero, eq_comm]

theorem linearIndependentZMod_5 (h : s ≠ t) : LinearIndependent (ZMod p) ![pointVector s, pointVector t] := by
  refine LinearIndependent.pair_iff.2 fun a b hab => ⟨?_, ?_⟩
  · simpa [valueEqZero_139, valueNeZero_72 h.symm] using congrArg (pointCovector t) hab
  · simpa [valueEqZero_139, valueNeZero_72 h] using congrArg (pointCovector s) hab

theorem linearIndependentZMod_10 (h : s ≠ t) : LinearIndependent (ZMod p) ![pointCovector s, pointCovector t] := by
  refine LinearIndependent.pair_iff.2 fun a b hab => ⟨?_, ?_⟩
  · simpa [valueEqZero_139, valueNeZero_72 h] using LinearMap.congr_fun hab (pointVector t)
  · simpa [valueEqZero_139, valueNeZero_72 h.symm] using LinearMap.congr_fun hab (pointVector s)

end PrimeNeZeroCondition

private theorem leAntisymmMatrixNonpos {n n' y : M.F} (hn : L2Filtration.IsOpposite n n') (h1 : 0 ≤ conePairing y n)
    (h2 : 0 ≤ conePairing y n') : IdealIndRenameBindData n n' y := by
  have := hn.matrixNonpos y; unfold IdealIndRenameBindData; linarith

variable (B : WeightedProjectiveModel p M)

abbrev natDegreeNeEval (γ : ℝ → ℝ≥0) (s : OnePoint (ZMod p)) : M.F := B.F γ (pointVector s)

abbrev hyp (γ : ℝ → ℝ≥0) (s : OnePoint (ZMod p)) : M.F := B.H γ (pointCovector s)

def V (γ : ℝ → ℝ≥0) : M.F := B.F γ (e p 0) ⊞₂ B.F γ (e p 1)

def V' (γ : ℝ → ℝ≥0) : M.F := B.H γ (coordFunctional p 0) ⊞₂ B.H γ (coordFunctional p 1)

def setoidInProof (γ : ℝ → ℝ≥0) (s : OnePoint (ZMod p)) : M.F := (1 / 2 : ℝ≥0) • (natDegreeNeEval B γ s ⊞₂ hyp B γ s)

abbrev matrixIdentityMass (x : B.M₀.F) : M.F := FiniteMassSubmoduleSystem.mapFiltration B.φ (B.rank_app Unit) x

private theorem coneIdentityEq (x y : B.M₀.F) : matrixIdentityMass B (x ⊞₂ y) = matrixIdentityMass B x ⊞₂ matrixIdentityMass B y :=
  FiniteMassSubmoduleSystem.coneIdentity _ _ x y

private theorem coneIdentityEq_2 (t : ℝ≥0) (x : B.M₀.F) : matrixIdentityMass B (t • x) = t • matrixIdentityMass B x :=
  FiniteMassSubmoduleSystem.coneIdentity_2 _ _ t x

include B in
theorem matrixIdentity_7 : M.mass = 1 := WeightedProjectiveModel.matrixEqRange B

variable {γ γ' : ℝ → ℝ≥0} (hγ : IsBoundedWeight p γ) (hγ' : IsBoundedWeight p γ') {s t : OnePoint (ZMod p)}

include hγ

theorem diteEqLeftConstEq_2 (d) : B.F γ d = matrixIdentityMass B ((B.B.ofWeight ⟨γ, hγ⟩).F d) := by
  unfold WeightedProjectiveModel.F; exact dite_eq_left hγ

theorem diteEqLeftConstEq (φ) : B.H γ φ = matrixIdentityMass B ((B.B.ofWeight ⟨γ, hγ⟩).H φ) := by
  unfold WeightedProjectiveModel.H; exact dite_eq_left hγ

theorem submoduleIdentityEqvEq : V B γ = matrixIdentityMass B (B.B.ofWeight ⟨γ, hγ⟩).V := by
  rw [V, diteEqLeftConstEq_2 B hγ, diteEqLeftConstEq_2 B hγ, ← coneIdentityEq]; rfl

theorem setoidEq : V' B γ = matrixIdentityMass B (B.B.ofWeight ⟨γ, hγ⟩).V' := by
  rw [V', diteEqLeftConstEq B hγ, diteEqLeftConstEq B hγ, ← coneIdentityEq]; rfl

theorem setoidIdentity_16 (s) : setoidInProof B γ s = matrixIdentityMass B ((B.B.ofWeight ⟨γ, hγ⟩).pointFiltration s) := by
  rw [setoidInProof, PointHyperplaneModel.pointFiltration, coneIdentityEq_2, coneIdentityEq, ← diteEqLeftConstEq_2 B hγ, ← diteEqLeftConstEq B hγ]

theorem zeroNeOneSub : L2Filtration.IsOpposite (V B γ) (V' B γ) := by
  rw [submoduleIdentityEqvEq B hγ, setoidEq B hγ]; exact FiniteMassSubmoduleSystem.coneInProof_5 _ _ (PointHyperplaneModel.zeroNeOneSub _)

theorem setoidInProof_14 (h : s ≠ t) : L2Filtration.IsOpposite (setoidInProof B γ s) (setoidInProof B γ t) := by
  rw [setoidIdentity_16 B hγ, setoidIdentity_16 B hγ]; exact FiniteMassSubmoduleSystem.coneInProof_5 _ _ (PointHyperplaneModel.setoidInProof_4 _ h)

theorem setoidIdentity_2 (s) : setoidInProof B γ s ⊞₂ (1 / 2 : ℝ≥0) • V B γ = natDegreeNeEval B γ s ∧
    setoidInProof B γ s ⊞₂ (1 / 2 : ℝ≥0) • V' B γ = hyp B γ s := by
  rw [setoidIdentity_16 B hγ, submoduleIdentityEqvEq B hγ, setoidEq B hγ, natDegreeNeEval, hyp, diteEqLeftConstEq_2 B hγ, diteEqLeftConstEq B hγ, ← coneIdentityEq_2, ← coneIdentityEq,
    ← coneIdentityEq_2, ← coneIdentityEq, (PointHyperplaneModel.setoidIdentity_2 _ s).1, (PointHyperplaneModel.setoidIdentity_2 _ s).2]
  exact ⟨rfl, rfl⟩

include hγ' in
theorem setoidInProof_7 (s) : IdealIndRenameBindData (V B γ) (V' B γ) (setoidInProof B γ' s) ∧ IdealIndRenameBindData (V B γ) (V' B γ) (natDegreeNeEval B γ' s) ∧
    IdealIndRenameBindData (V B γ) (V' B γ) (hyp B γ' s) := by
  obtain ⟨h1, h2, h3⟩ := (B.B.topBoxCondition ⟨γ', hγ'⟩ ⟨γ, hγ⟩).setoidInProof_5 s
  have k : ∀ {a}, L2Filtration.PairingsCancelOnSteps (B.B.ofWeight ⟨γ, hγ⟩).V (B.B.ofWeight ⟨γ, hγ⟩).V' a →
      IdealIndRenameBindData (V B γ) (V' B γ) (matrixIdentityMass B a) := fun h => ((zeroNeOneSub B hγ).sEqStep _).1 <| by
    rw [submoduleIdentityEqvEq B hγ, setoidEq B hγ]; exact (coneInProof_4 B.φ (B.rank_app Unit)).2 h
  rw [setoidIdentity_16 B hγ', natDegreeNeEval, hyp, diteEqLeftConstEq_2 B hγ', diteEqLeftConstEq B hγ']
  exact ⟨k h1, k h2, k h3⟩

theorem setoidMembershipSetoidEq (h : s ≠ t) :
    V B γ = natDegreeNeEval B γ s ⊞₂ natDegreeNeEval B γ t ∧ V' B γ = hyp B γ s ⊞₂ hyp B γ t := by
  have pr := fun u => (setoidInProof_7 B hγ hγ u).1
  have hz : setoidInProof B γ s ⊞₂ setoidInProof B γ t = 0 := setoidInProof_14 B hγ h
  constructor
  · rw [← (setoidIdentity_2 B hγ s).1, ← (setoidIdentity_2 B hγ t).1, addIdentity_130 (V B γ) _ _
      (IdealIndRenameBindData.matrixIdentity_15 (zeroNeOneSub B hγ) (pr s) (pr t)), hz, xIdentity, add_halves, one_smul]
  · rw [← (setoidIdentity_2 B hγ s).2, ← (setoidIdentity_2 B hγ t).2, addIdentity_130 (V' B γ) _ _
      (IdealIndRenameBindData.matrixIdentity_15 ((boxMidIdentityEq _ _).trans (zeroNeOneSub B hγ)) (pr s).symm (pr t).symm), hz,
      xIdentity, add_halves, one_smul]

section Products

open Classical

include hγ'

theorem matrixEqIntegral_4 (s t) :
    conePairing (natDegreeNeEval B γ s) (natDegreeNeEval B γ' t) = if s = t then ∫ μ, (γ μ * γ' μ : ℝ) ∂B.m else 0 := by
  split_ifs with hst
  · subst hst; exact WeightedProjectiveModel.matrixEqIntegral B hγ hγ' (valueNeZero_5 s)
  · exact WeightedProjectiveModel.matrixEqZero_7 B hγ hγ' (linearIndependentZMod_5 hst)

theorem matrixEqIntegral_6 (s t) :
    conePairing (natDegreeNeEval B γ s) (hyp B γ' t) = if s = t then 0 else -∫ μ, (γ μ * γ' μ : ℝ) ∂B.m := by
  split_ifs with hst
  · subst hst; exact WeightedProjectiveModel.matrixEqZero_13 B hγ hγ' (linearMapZeroApply s) (valueNeZero_5 s) (valueEqZero_139 s)
  · exact WeightedProjectiveModel.matrixEqIntegral_2 B hγ hγ' (linearMapZeroApply t) (valueNeZero_72 (Ne.symm hst))

theorem matrixEqIntegral_5 (s t) :
    conePairing (hyp B γ s) (hyp B γ' t) = if s = t then ∫ μ, (γ μ * γ' μ : ℝ) ∂B.m else 0 := by
  split_ifs with hst
  · subst hst; exact WeightedProjectiveModel.matrixEqIntegral_3 B hγ hγ' (linearMapZeroApply s)
  · exact WeightedProjectiveModel.matrixEqZero_48 B hγ hγ' (linearMapZeroApply s) (linearMapZeroApply t) (linearIndependentZMod_10 hst)

theorem matrixIdentity_327 (h0 : ∀ μ, γ μ * γ' μ = 0) (s t) : conePairing (natDegreeNeEval B γ s) (natDegreeNeEval B γ' t) = 0 ∧
    conePairing (natDegreeNeEval B γ s) (hyp B γ' t) = 0 ∧ conePairing (hyp B γ s) (hyp B γ' t) = 0 := by
  have hint : ∫ μ, (γ μ * γ' μ : ℝ) ∂B.m = 0 := by simp [← NNReal.coe_mul, h0]
  rw [matrixEqIntegral_4 B hγ hγ', matrixEqIntegral_6 B hγ hγ', matrixEqIntegral_5 B hγ hγ', hint, neg_zero]
  exact ⟨ite_self 0, ite_self 0, ite_self 0⟩

end Products

omit hγ in
def ElimInrCondition_2 (γ : ℝ → ℝ≥0) (y : M.F) : Prop := ∀ s, 0 ≤ conePairing y (natDegreeNeEval B γ s) ∧ 0 ≤ conePairing y (hyp B γ s)

variable {B} {y y' : M.F}

theorem matrixIdentityBox (h : B.SuccCondition y) : ElimInrCondition_2 B γ y := fun s =>
  ⟨le_of_eq ((WeightedProjectiveModel.SuccCondition.coneAckMembershipNe h hγ).1 _ (valueNeZero_5 s)).symm,
    le_of_eq ((WeightedProjectiveModel.SuccCondition.coneAckMembershipNe h hγ).2.1 _ (linearMapZeroApply s)).symm⟩

include hγ' in
theorem matrixIdentityBox_2 (h0 : ∀ μ, γ μ * γ' μ = 0) (s) : ElimInrCondition_2 B γ' (natDegreeNeEval B γ s) := fun t =>
  ⟨le_of_eq (matrixIdentity_327 B hγ hγ' h0 s t).1.symm,
    le_of_eq (matrixIdentity_327 B hγ hγ' h0 s t).2.1.symm⟩

omit hγ in
theorem ElimInrCondition_2.box (h : ElimInrCondition_2 B γ y) (h' : ElimInrCondition_2 B γ y') : ElimInrCondition_2 B γ (y ⊞₂ y') := fun s => by
  rw [matrixIdentity, matrixIdentity _ (hyp B γ s)]
  exact ⟨matrixNonneg_5 (by rw [matrixIdentity]; exact (h s).1) (by rw [matrixIdentity]; exact (h' s).1),
    matrixNonneg_5 (by rw [matrixIdentity]; exact (h s).2) (by rw [matrixIdentity]; exact (h' s).2)⟩

omit hγ in
private theorem matrixNonneg_51 (h : ElimInrCondition_2 B γ y) (s : OnePoint (ZMod p)) : 0 ≤ conePairing y (setoidInProof B γ s) := by
  rw [setoidInProof, matrixIdentity_2]; exact mul_nonneg (by positivity) (matrixNonneg_5 (h s).1 (h s).2)

omit hγ in
private theorem subfieldZMod_2 :
    onePointEmbedding (K := PrimeFieldClosure p) p ((0 : ZMod p) : OnePoint (ZMod p)) = ((0 : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p)) := by
  simp [onePointEmbedding]

omit hγ in
private theorem subfieldZMod_3 :
    onePointEmbedding (K := PrimeFieldClosure p) p ((1 : ZMod p) : OnePoint (ZMod p)) = ((1 : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p)) := by
  simp [onePointEmbedding]

omit hγ in
private theorem subfieldOnePoint_3 :
    onePointEmbedding (K := PrimeFieldClosure p) p OnePoint.infty = (OnePoint.infty : OnePoint (PrimeFieldClosure p)) := rfl

theorem ElimInrCondition_2.setoidInProof_7 (h : ElimInrCondition_2 B γ y) : IdealIndRenameBindData (V B γ) (V' B γ) y := by
  obtain ⟨hV, hV'⟩ := setoidMembershipSetoidEq B hγ (OnePoint.coe_ne_infty (0 : ZMod p))
  refine leAntisymmMatrixNonpos (zeroNeOneSub B hγ) ?_ ?_
  · rw [hV]; exact matrixNonneg_5 (h _).1 (h _).1
  · rw [hV']; exact matrixNonneg_5 (h _).2 (h _).2

theorem ElimInrCondition_2.topSetoid (h : ElimInrCondition_2 B γ y) (hst : t ≠ s) : IdealIndRenameBindData (natDegreeNeEval B γ s) (hyp B γ t) y :=
  leAntisymmMatrixNonpos (WeightedProjectiveModel.topInProof B hγ (linearMapZeroApply t) (valueNeZero_72 hst)) (h s).1 (h t).2

theorem ElimInrCondition_2.setoidInProof_9 (h : ElimInrCondition_2 B γ y) (hst : s ≠ t) : L2Filtration.PairingsCancelOnSteps (setoidInProof B γ s) (setoidInProof B γ t) y :=
  (setoidInProof_14 B hγ hst).iffStepAddComm.2
    (leAntisymmMatrixNonpos (setoidInProof_14 B hγ hst) (matrixNonneg_51 h s) (matrixNonneg_51 h t))

open Classical in
theorem setoidGt {I : Set ℝ} (hI : γ = I.indicator Real.toNNReal) :
    OnePointTopPlaceData p fun v => setoidInProof B γ (Function.invFun (onePointEmbedding p) v) := by
  refine ⟨fun s s' h => by simpa only [invFunEqU] using setoidInProof_14 B hγ h, fun s => ?_⟩
  have hT : ({((0 : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p)), ((1 : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p)), OnePoint.infty} :
      Finset (OnePoint (PrimeFieldClosure p))) = Finset.map (onePointEmbedding p)
        {((0 : ZMod p) : OnePoint (ZMod p)), ((1 : ZMod p) : OnePoint (ZMod p)),
          OnePoint.infty} := by
    simp [onePointEmbedding]
  have h3 := PointHyperplaneModel.IsStarExtremal.aevalIdentity_8 B.mass (B.B.isStarExtremal_indicator I ⟨γ, hγ⟩ fun μ => congrFun hI μ) _
    (Finset.card_eq_three.2 ⟨_, _, _, by simp, OnePoint.coe_ne_infty 0, OnePoint.coe_ne_infty 1,
      rfl⟩) s
  rw [hT, invFunEqU, setoidIdentity_16 B hγ, ← h3]
  simp only [setoidIdentity_16 B hγ]
  exact appRangeCondition p _ _ _ B.φ (B.rank_app Unit)

theorem ElimInrCondition_2.setoidGt_2 (h : ElimInrCondition_2 B γ y) : OnePointInftyCondition (fun v => setoidInProof B γ (Function.invFun (onePointEmbedding p) v)) y := by
  have h01Impl : ((0 : ZMod p) : OnePoint (ZMod p)) ≠ ((1 : ZMod p) : OnePoint (ZMod p)) :=
    fun e => zero_ne_one (OnePoint.coe_injective e)
  simp only [OnePointInftyCondition, ← subfieldZMod_2, ← subfieldZMod_3, ← subfieldOnePoint_3, invFunEqU]
  exact ⟨h.setoidInProof_9 hγ h01Impl, h.setoidInProof_9 hγ (OnePoint.coe_ne_infty 0),
    h.setoidInProof_9 hγ (OnePoint.coe_ne_infty 1)⟩

omit hγ in
theorem elimHyEq {n n' : M.F} (hn : L2Filtration.IsOpposite n n') (hy : IdealIndRenameBindData n n' y) (hy' : IdealIndRenameBindData n n' y')
    (c : ℝ≥0) : y ⊞₂ c • n ⊞₂ y' = y ⊞₂ y' ⊞₂ c • n := by
  rw [boxMidIdentityEq y y', IdealIndRenameBindData.elimInProof (valueEqZero_12 hn c) (hy'.stepCondition c) (hy.stepCondition c), boxMidIdentityEq y']

theorem cardIdentity_65 {I : Set ℝ} (hI : γ = I.indicator Real.toNNReal) (ω : ℝ≥0)
    (N : Finset (OnePoint (ZMod p))) {y : OnePoint (ZMod p) → M.F} (hy : ∀ v ∈ N, ElimInrCondition_2 B γ (y v))
    (s) : fibZMod p N (fun v => ω • natDegreeNeEval B γ v ⊞₂ y v) s =
      ((N.card * ω - onePointZMod_10 N ω) / 2) • V B γ ⊞₂ onePointZMod_10 N ω • natDegreeNeEval B γ (existsMatrixTrace N ω s) ⊞₂ fibZMod p N y s := by
  have topInProof := zeroNeOneSub B hγ
  have lieInProof_7 := fun v => (setoidInProof_7 B hγ hγ v).1
  have step1Impl : ∀ v ∈ N, ω • natDegreeNeEval B γ v ⊞₂ y v = (ω • setoidInProof B γ v ⊞₂ y v) ⊞₂ (ω * (1 / 2)) • V B γ :=
    fun v hvImpl => by
      rw [← (setoidIdentity_2 B hγ v).1, boxIdentity, smul_smul]
      exact elimHyEq topInProof ((lieInProof_7 v).smul ω) ((hy v hvImpl).setoidInProof_7 hγ) _
  have step2Impl : fibZMod p N (fun v => ω • setoidInProof B γ v ⊞₂ y v) s =
      onePointZMod_10 N ω • setoidInProof B γ (existsMatrixTrace N ω s) ⊞₂ fibZMod p N y s := by
    have := hLMonoFibreGt p (matrixIdentity_7 B) (setoidGt hγ hI) N
      (fun v => y (Function.invFun (onePointEmbedding p) v))
      (fun v hvImpl => by rw [invFunEqU]; exact (hy v hvImpl).setoidGt_2 hγ) (fun _ => ω) (fun _ => ω)
      (fun _ _ => rfl) s
    rwa [invFunEqU] at this
  have hd : onePointZMod_10 N ω ≤ N.card * ω := by
    simpa [Finset.sum_const, nsmul_eq_mul] using sumBound_6 N (fun _ => ω)
  have hk : onePointZMod_10 N ω * (1 / 2) + (N.card * ω - onePointZMod_10 N ω) / 2 = N.card * (ω * (1 / 2)) := by
    apply NNReal.eq; push_cast [NNReal.coe_sub hd]; ring
  rw [memMapInvFunEq N s step1Impl,
    cardIdentity_36 N s topInProof (fun v hvImpl => IdealIndRenameBindData.box topInProof ((lieInProof_7 v).smul ω) ((hy v hvImpl).setoidInProof_7 hγ)), step2Impl,
    ← (setoidIdentity_2 B hγ _).1, boxIdentity, smul_smul, boxMidIdentityEq _ (_ • setoidInProof B γ _ ⊞₂ _),
    (((lieInProof_7 _).smul _).addIdentity_25 topInProof _ _).1, hk,
    elimHyEq topInProof ((lieInProof_7 _).smul _) (invFunCard N s topInProof fun v hvImpl => (hy v hvImpl).setoidInProof_7 hγ)]

end ArithmeticProofFramework.ResidueGeometry.OnePointMeasurableRealToNNRealTheory
