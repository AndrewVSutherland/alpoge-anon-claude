module

public import P.Framework.PointHyperplaneModels.CellDecompositions.OnePointZMod

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry
open RadialMetricAction IsCompleteCAT0
open BinaryForms
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime]
variable {M : FiniteMassSubmoduleSystem.{0} K} {a : Action (eventuallyFixingGL p) M}
open PointHyperplaneModel
namespace PerfectRingInftyTheory
def adjoinIdentity (u w : FpSpace p) (s : OnePoint (ZMod p)) : FpSpace p := s.elim w fun t => u + t • w
theorem adjoinIdentityIdentity_6 (v : FpSpace p) : onePointZMod_17 v = adjoinIdentity (e p 0) (zMod_14 succSuccInjective v) := by
  funext s; cases s <;> rfl
theorem repIdentity_8 : pointVector = adjoinIdentity (e p 0) (e p 1) := by funext s; cases s <;> rfl
theorem repIdentityZModEq : onePointZMod_17 (e p 0) = pointVector := by funext s; cases s <;> simp [onePointZMod_17, pointVector]
theorem zModIdentity_16 : pointVector ((0 : ZMod p) : OnePoint (ZMod p)) = e p 0 := by simp [pointVector]
theorem adjoinIdentityIdentity_3 (g : eventuallyFixingGL p) (u w : FpSpace p) (s) :
    g.1 (adjoinIdentity u w s) = adjoinIdentity (g.1 u) (g.1 w) s := by
  cases s <;> simp [adjoinIdentity]
theorem zModEqZero_8 (v : FpSpace p) : coordFunctional p 0 (zMod_14 succSuccInjective v) = 0 := by
  simp only [coordFunctional, zMod_14, Finsupp.lapply_apply, Finsupp.lmapDomain_apply]
  exact Finsupp.mapDomain_of_notMem_range _ _ (by simp [succSuccInjective])
theorem valueNeZero_146 {v : FpSpace p} (hvImpl : v ≠ 0) (s) : onePointZMod_17 v s ≠ 0 := by
  cases s with
  | infty => exact fun h => hvImpl (injectiveInProof_8 succSuccInjective (h.trans (map_zero _).symm))
  | coe t => exact fun h => by simpa [onePointZMod_17, zModEqZero_8] using congrArg (coordFunctional p 0) h
theorem uIdentity_9 {u : FpSpace p} {i : ℕ} (h : coordFunctional p i u = 1) :
    ∃ g : eventuallyFixingGL p, g.1 (e p 0) = u := by
  obtain ⟨g, hg⟩ := eventuallyFixingGL.derivationIdentity (n := 1) ![u] ![coordFunctional p i]
    (fun j => by fin_cases j; exact eventuallyGtAtTopMono i)
    (fun j k => by fin_cases j; fin_cases k; simpa using h)
  exact ⟨g, by simpa using (hg 0).1⟩
theorem existsInftyUIdentity (s : OnePoint (ZMod p)) : ∃ g : eventuallyFixingGL p, g.1 (e p 0) = pointVector s := by
  cases s with
  | infty => exact uIdentity_9 (i := 1) (by simp [pointVector])
  | coe t => exact uIdentity_9 (i := 0) (by simp [pointVector])
theorem existsDerivationIdentity {u w : FpSpace p} {i k : ℕ} (h₁ : coordFunctional p i u = 1) (h₂ : coordFunctional p i w = 0)
    (h₃ : coordFunctional p k u = 0) (h₄ : coordFunctional p k w = 1) :
    ∃ g : eventuallyFixingGL p, g.1 (e p 0) = u ∧ g.1 (e p 1) = w := by
  obtain ⟨g, hg⟩ := eventuallyFixingGL.derivationIdentity (n := 2) ![u, w] ![coordFunctional p i, coordFunctional p k]
    (fun j => by fin_cases j <;> exact eventuallyGtAtTopMono _)
    (fun j l => by fin_cases j <;> fin_cases l <;> simp [h₁, h₂, h₃, h₄])
  exact ⟨g, by simpa using (hg 0).1, by simpa using (hg 1).1⟩
private theorem rangeNotMem_4 : (0 : ℕ) ∉ Set.range succSuccInjective := by
  rintro ⟨n, hn⟩; simp at hn
theorem inftyEq_2 (g : eventuallyFixingGL p) (v : FpSpace p) (s) :
    (valuationEqOne_7 p succSuccInjective g).1 (onePointZMod_17 v s) = onePointZMod_17 (g.1 v) s := by
  cases s <;> simp [onePointZMod_17, zModIdentity_22, subgroupZModRangeEq succSuccInjective g rangeNotMem_4]
theorem sDistinct_6 (s : OnePoint (ZMod p)) : ∃ t u, s ≠ t ∧ s ≠ u ∧ t ≠ u := by
  cases s with
  | infty => exact ⟨(0 : ZMod p), (1 : ZMod p), by simp, by simp, by simp⟩
  | coe r => exact ⟨OnePoint.infty, (r + 1 : ZMod p), by simp, by simp, by simp⟩
theorem onePointIdentity_14 {r : ZMod p} (hr : r ≠ 0) : ∃ γ : GL (Fin 2) (ZMod p),
    γ • (OnePoint.infty : OnePoint (ZMod p)) = OnePoint.infty ∧
      ∀ s : ZMod p, γ • (s : OnePoint (ZMod p)) = (r * s : ZMod p) := by
  refine ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero !![r, 0; 0, 1] (by simpa using hr), ?_,
    fun s => ?_⟩ <;> simp [OnePoint.smul_infty_eq_ite, OnePoint.smul_some_eq_ite,
      Matrix.GeneralLinearGroup.mkOfDetNeZero]
theorem onePointEqZMod_3 : ∃ γ : GL (Fin 2) (ZMod p),
    γ • (OnePoint.infty : OnePoint (ZMod p)) = (0 : ZMod p) ∧
      γ • ((0 : ZMod p) : OnePoint (ZMod p)) = OnePoint.infty ∧
      ∀ s : ZMod p, s ≠ 0 → γ • (s : OnePoint (ZMod p)) = (s⁻¹ : ZMod p) := by
  refine ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero !![0, 1; 1, 0] (by simp), ?_, ?_,
    fun s hs => ?_⟩ <;> simp [OnePoint.smul_infty_eq_ite, OnePoint.smul_some_eq_ite,
      Matrix.GeneralLinearGroup.mkOfDetNeZero, *]
theorem zModIdentity_3 (s : OnePoint (ZMod p)) : ∃ (g : eventuallyFixingGL p) (γ : GL (Fin 2) (ZMod p)),
    γ • ((0 : ZMod p) : OnePoint (ZMod p)) = s ∧
      ∀ (Y : PointHyperplaneModel a) c, a.smul g (Y.F (pointVector c)) = Y.F (pointVector (γ • c)) := by
  obtain ⟨t, u, h₁, h₂, h₃⟩ := sDistinct_6 ((0 : ZMod p) : OnePoint (ZMod p))
  obtain ⟨t', u', h₁', h₂', h₃'⟩ := sDistinct_6 s
  obtain ⟨g, γ, π, hs, -, -, hπ, -, hg⟩ := eventuallyFixingGL.finsuppLapplyIdentity_6 h₁ h₂ h₃ h₁' h₂' h₃'
  refine ⟨g, γ, by rw [← hπ, hs], fun Y c => ?_⟩
  obtain ⟨r, hr, hgcImpl⟩ := (hg c).1
  rw [Y.smul_F g _ (valueNeZero_5 c), hgcImpl, Y.F_smul r _ hr, hπ]
variable (X : PointHyperplaneModel a)
theorem equivSwapEq (g : eventuallyFixingGL p) : a.smul (valuationEqOne_7 p succSuccInjective g) (X.f 0) = X.f 0 := by
  rw [X.smul_F _ _ (valueNeZero_3 0), subgroupZModRangeEq succSuccInjective g rangeNotMem_4]
theorem equivSwapEq_2 (g : eventuallyFixingGL p) : a.smul (valuationEqOne_7 p succSuccInjective g) (X.h 0) = X.h 0 :=
  (X.smul_H _ _ (eventuallyGtAtTopMono 0)).trans (congrArg X.H (finsuppLapplyIdentity_5 succSuccInjective g rangeNotMem_4))
theorem equivIdentity_2 (i k n : ℕ) : a.smul (subgroupZMod_5 p i k) (X.f n) = X.f (Equiv.swap i k n) :=
  (X.smul_F _ _ (valueNeZero_3 n)).trans (congrArg X.F (subgroupZMod_9 _ _ n))
theorem equivIdentity_3 (i k n : ℕ) : a.smul (subgroupZMod_5 p i k) (X.h n) = X.h (Equiv.swap i k n) :=
  (X.smul_H _ _ (eventuallyGtAtTopMono n)).trans (congrArg X.H (subgroupZMod_10 _ _ n))
theorem inftyRootEq {r : ZMod p} (hr : r ≠ 0) {γ : GL (Fin 2) (ZMod p)}
    (h₁ : γ • (OnePoint.infty : OnePoint (ZMod p)) = OnePoint.infty)
    (h₂ : ∀ s : ZMod p, γ • (s : OnePoint (ZMod p)) = (r * s : ZMod p)) (v : FpSpace p) (s) :
    X.F (onePointZMod_17 (r • v) s) = X.F (onePointZMod_17 v (γ • s)) := by
  induction s using OnePoint.rec with
  | infty => rw [h₁]; simpa only [onePointZMod_17, map_smul] using X.F_smul r _ hr
  | coe t => rw [h₂ t]; simp only [onePointZMod_17, map_smul, _root_.smul_smul, mul_comm t r]
private theorem subgroupZModEqZMod_4 (s : ZMod p) :
    (subgroupZMod_5 p 0 1).1 (injectiveMono_2 (pointCovector (s : OnePoint (ZMod p)))) =
      (-1 : ZMod p) • pointVector ((-s : ZMod p) : OnePoint (ZMod p)) := by
  have hw : pointCovector (s : OnePoint (ZMod p)) = finsuppLinearCombination (s • e p 0 + (-1 : ZMod p) • e p 1) := by
    rw [addIdentity_67, finsuppLapplyIfCongrEq, finsuppLapplyIfCongrEq, finsuppLapplyIdentity_3, finsuppLapplyIdentity_3]
    simp only [pointCovector, neg_one_smul, sub_eq_add_neg]
  have hNeInProof : s • e p 0 + (-1 : ZMod p) • e p 1 ≠ 0 := fun h => by
    simpa [e] using congrArg (fun v : FpSpace p => v 1) h
  rw [hw, injectiveMonoEqU hNeInProof]
  simp only [subgroupZMod_5, map_add, map_smul, subgroupZMod_9, Equiv.swap_apply_left, Equiv.swap_apply_right,
    pointVector]
  module
private theorem subgroupZModEqZMod_5 (s : ZMod p) :
    toLinearMapOnePoint (subgroupZMod_5 p 0 1) (finsuppLinearCombination (pointVector (s : OnePoint (ZMod p)))) =
      (-1 : ZMod p) • pointCovector ((-s : ZMod p) : OnePoint (ZMod p)) := by
  have hvImpl : finsuppLinearCombination (pointVector (s : OnePoint (ZMod p))) = coordFunctional p 0 + s • coordFunctional p 1 := by
    simp only [pointVector, addIdentity_67, finsuppLapplyIfCongrEq, finsuppLapplyIdentity_3]
  rw [hvImpl]
  simp only [toLinearMapOnePoint, LinearMap.add_comp, LinearMap.smul_comp]
  have h0 := subgroupZMod_10 (p := p) (Equiv.swap 0 1) (equivEqN 0 1) 0
  have h1 := subgroupZMod_10 (p := p) (Equiv.swap 0 1) (equivEqN 0 1) 1
  simp only [toLinearMapOnePoint, Equiv.swap_apply_left, Equiv.swap_apply_right] at h0 h1
  simp only [subgroupZMod_5, h0, h1, pointCovector]
  module
theorem evalIdentityEqSetoid_2 {γ : GL (Fin 2) (ZMod p)}
    (h₁ : γ • (OnePoint.infty : OnePoint (ZMod p)) = OnePoint.infty)
    (h₂ : ∀ s : ZMod p, γ • (s : OnePoint (ZMod p)) = (-1 * s : ZMod p)) (s) :
    a.smul (subgroupZMod_5 p 0 1) (X.evalIdentity_3.pointFiltration s) = X.pointFiltration (γ • s) := by
  have hfil : ∀ (x y : M.F) (t : ℝ≥0), a.smul (subgroupZMod_5 p 0 1) (t • (x ⊞₂ y)) =
      t • (a.smul (subgroupZMod_5 p 0 1) x ⊞₂ a.smul (subgroupZMod_5 p 0 1) y) := by
    intros; simp only [Action.smul, coneIdentity_2, coneIdentity]
  have carrierInProof_20 : ∀ φ, IsNonzeroFinitelySupported p φ →
      a.smul (subgroupZMod_5 p 0 1) (X.H φ) = X.H (toLinearMapOnePoint (subgroupZMod_5 p 0 1) φ) := fun φ hφ => X.smul_H _ φ hφ
  simp only [PointHyperplaneModel.pointFiltration]
  rw [evalIdentityIdentity_12 X, evalIdentityIdentity_20 X (linearMapZeroApply s), hfil, carrierInProof_20 _ (injectiveMono (valueNeZero_5 s)),
    X.smul_F _ _ (injectiveMonoNeZero (linearMapZeroApply s)), boxMidIdentityEq]
  induction s using OnePoint.rec with
  | infty =>
    simp only [h₁, pointCovector, pointVector, injectiveMonoIdentity, finsuppLapplyIdentity_3, subgroupZMod_5, subgroupZMod_9, subgroupZMod_10,
      Equiv.swap_apply_left, Equiv.swap_apply_right]
  | coe t =>
    rw [h₂ t, neg_one_mul, subgroupZModEqZMod_4, subgroupZModEqZMod_5, X.F_smul _ _ (by simp),
      X.H_smul _ _ (by simp)]
theorem eqOrNeInr_2 (i : ℕ) : X.IsBalancedAt 0 (X.f i) := by
  refine X.topConstSmul.impTopSmulEq (eventuallyGtAtTopMono 0) (by simp) (valueNeZero_3 i) ?_
  rcases eq_or_ne i 0 with rfl | hi
  · exact Or.inr ⟨1, by simp⟩
  · exact Or.inl (by simp [finsuppLapplyIdentity_2, Ne.symm hi])
theorem eqOrNeInr (i : ℕ) : X.IsBalancedAt 0 (X.h i) := by
  refine X.topConstSmul.impTopLeftNeZeroOfSmul (eventuallyGtAtTopMono 0) (by simp) (eventuallyGtAtTopMono i) ?_
  rcases eq_or_ne i 0 with rfl | hi
  · exact Or.inr ⟨1, by simp⟩
  · exact Or.inl (by simp [finsuppLapplyIdentity_2, hi])
theorem topBox_3 (i : ℕ) : IdealIndRenameBindData (X.f 0) (X.h 0) (X.f i) := X.antipodal.iffStepAddComm.1 (eqOrNeInr_2 X i)
theorem topBox_4 (i : ℕ) : IdealIndRenameBindData (X.f 0) (X.h 0) (X.h i) := X.antipodal.iffStepAddComm.1 (eqOrNeInr X i)
theorem topBox_2 : X.IsBalancedAt 0 X.V := X.antipodal.stepInProof (eqOrNeInr_2 X 0) (eqOrNeInr_2 X 1)
theorem topBox : X.IsBalancedAt 0 X.V' := X.antipodal.stepInProof (eqOrNeInr X 0) (eqOrNeInr X 1)
theorem zModOnePoint_3 (s) : L2Filtration.PairingsCancelOnSteps X.V X.V' (X.F (pointVector s)) := (X.topConstSmul.setoidInProof_5 s).2.1
theorem zModOnePoint_4 : IdealIndRenameBindData X.V X.V' (X.f 0) :=
  X.zeroNeOneSub.iffStepAddComm.1 (by simpa only [zModIdentity_16] using zModOnePoint_3 X (0 : ZMod p))
theorem onePointInfty_8 : IdealIndRenameBindData X.V X.V' (X.h 0) :=
  X.zeroNeOneSub.iffStepAddComm.1 (X.topConstSmul.setoidInProof_5 OnePoint.infty).2.2
theorem topTopBoxEq : X.f 1 = X.h 0 ⊞₂ X.V := by
  have h := X.antipodal.xIdentity_4 (eqOrNeInr_2 X 1)
  rw [boxMidIdentityEq (X.f 1) (X.f 0), boxMidIdentityEq (X.f 0 ⊞₂ X.f 1) (X.h 0)] at h
  exact h.symm
theorem topTopBoxEq_2 : X.h 1 = X.f 0 ⊞₂ X.V' := by
  have h := X.antipodal.symm.xIdentity_4 (eqOrNeInr X 1).symm
  rw [boxMidIdentityEq (X.h 1) (X.h 0), boxMidIdentityEq (X.h 0 ⊞₂ X.h 1) (X.f 0)] at h
  exact h.symm
private theorem powIdentity_82 : radius X.V ^ 2 = 2 * radius (X.f 0) ^ 2 := by
  rw [PointHyperplaneModel.V, powEqMatrix, X.powIdentity_12 (valueNeZero_3 1), X.conePairing_F_F_eq_zero]
  ring
theorem matrixEqZero_111 (s) : conePairing X.V (X.pointFiltration s) = 0 := by
  classical
  have h := congrArg (fun x => radius x ^ 2) (X.setoidIdentity_2 s).1
  have hl : conePairing (X.pointFiltration s) (X.pointFiltration s) = pairing X X / 2 := by simpa using X.topConstSmul.matrixIdentity_87 s s
  simp only [powEqMatrix, valuationIdentity_3, X.powIdentity_12 (valueNeZero_5 s), matrixIdentity_2, mul_pow,
    powIdentity_82] at h
  rw [matrixEqPow, pairing, matrixEqPow] at hl
  rw [matrixIdentity]
  push_cast at h
  linarith
theorem matrixEqPow_10 (s) : conePairing (X.F (pointVector s)) X.V = radius (X.f 0) ^ 2 := by
  have hV := X.zeroNeOneSub.smul (1 / 2 : ℝ≥0)
  have hx := X.zeroNeOneSub.smulStepCondition (X.topConstSmul.setoidInProof_5 s).1 (1 / 2 : ℝ≥0)
  have hz := X.zeroNeOneSub.smulStepCondition X.zeroNeOneSub.constSmul (1 / 2 : ℝ≥0)
  rw [← (X.setoidIdentity_2 s).1, matrixIdentity, hV.matrixBound hx hz, matrixEqZero_111, matrixIdentity_2, matrixEqPow, powIdentity_82]
  push_cast
  ring
theorem matrixEqZero_61 (s) : conePairing (X.F (pointVector s)) (X.f 2) = 0 := by
  refine X.topConstSmul.matrixEqZero_26 (LinearIndependent.pair_iff.2 fun r t h => ?_)
  have h2 : (r • pointVector s + t • e p 2) 2 = 0 := by rw [h]; rfl
  have hs : pointVector s 2 = 0 := by cases s <;> simp [pointVector, e]
  have ht : t = 0 := by simpa [hs, e] using h2
  subst ht
  exact ⟨by simpa [valueNeZero_5 s] using h, rfl⟩
theorem matrixEqZero_49 (s) : conePairing (X.F (pointVector s)) (X.h 2) = 0 := by
  rw [X.topConstSmul.matrixEqIntegral_2 (eventuallyGtAtTopMono 2) (valueNeZero_5 s)]
  have hs : coordFunctional p 2 (pointVector s) = 0 := by cases s <;> simp [pointVector, finsuppLapplyIdentity_2]
  simp [hs]

end PerfectRingInftyTheory
end ArithmeticProofFramework.ResidueGeometry
