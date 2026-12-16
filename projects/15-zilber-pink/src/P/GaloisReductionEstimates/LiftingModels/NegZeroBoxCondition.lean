module

public import P.GaloisReductionEstimates.LiftingModels.MassSubgroupZMod

public import P.GaloisReductionEstimates.LiftingModels.EqvPiFinTwoEquiv

namespace ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.WeightedProjectiveModel
export _root_.ArithmeticProofFramework.ResidueGeometry.WeightedProjectiveModel (X topInProof)
end ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.WeightedProjectiveModel
namespace ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry
export _root_.ArithmeticProofFramework.ResidueGeometry (spanIdentity_8 eventuallyGtAtTopMono)
end ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry
namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

noncomputable section

namespace ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry
open _root_.ArithmeticProofFramework _root_.ArithmeticProofFramework.ResidueGeometry

open RadialMetricAction IsCompleteCAT0 IsDenseAtTopTheory ConjMetricSpaceTheory

variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} {j : ℕ} {D : PrimeDigitModel W} {η l : ℝ} {G : PrimePowerFiltrationRule W j}

section flatInProof_16

variable {γ γ' : ℝ → ℝ≥0} {m : Measure ℝ} [IsFiniteMeasure m] (hm : m (Set.Ico 1 (p : ℝ))ᶜ = 0)

include hm

omit [Fact p.Prime] in
theorem IsBoundedWeight.integrableInProof (hγ : IsBoundedWeight p γ) : Integrable (fun μ => (γ μ : ℝ)) m := by
  obtain ⟨C, hC⟩ := hγ.2
  exact Integrable.of_bound hγ.1.coe_nnreal_real.aestronglyMeasurable C
    ((show ∀ᵐ μ ∂m, μ ∈ Set.Ico 1 (p : ℝ) from hm).mono fun μ hμ => by simpa using hC ⟨μ, hμ, rfl⟩)

theorem IsBoundedWeight.sSupIdentity (hγ : IsBoundedWeight p γ) (hγ' : IsBoundedWeight p γ') :
    ∫ μ, ((γ μ : ℝ) - γ' μ) ^ 2 ∂m =
    ∫ μ, (γ μ * γ μ : ℝ) ∂m + ∫ μ, (γ' μ * γ' μ : ℝ) ∂m - 2 * ∫ μ, (γ μ * γ' μ : ℝ) ∂m := by
  have i : ∀ {δ δ' : ℝ → ℝ≥0}, IsBoundedWeight p δ → IsBoundedWeight p δ' →
      Integrable (fun μ => (δ μ : ℝ) * δ' μ) m := fun h h' => by
    simpa using IsBoundedWeight.integrableInProof hm (h.mul h')
  rw [← integral_add (i hγ hγ) (i hγ' hγ'), ← integral_const_mul, ← integral_sub]
  · congr 1 with μ; ring
  · exact (i hγ hγ).add (i hγ' hγ')
  · exact (i hγ hγ').const_mul 2

end flatInProof_16

namespace WeightedProjectiveModel
open _root_.ArithmeticProofFramework.ResidueGeometry.WeightedProjectiveModel

variable {M : FiniteMassSubmoduleSystem.{0} (PrimeFieldClosure p)} (B : WeightedProjectiveModel p M) {γ γ' : ℝ → ℝ≥0} (hγ : IsBoundedWeight p γ)
  (hγ' : IsBoundedWeight p γ')

theorem valueEqZero_25 {d} (hd : d ≠ 0) : B.F 0 d = 0 := by
  simpa [RadialMetricAction.valueEqZero_3] using B.smulEq (IsBoundedWeight.const 1) 0 hd

include hγ hγ'

theorem distEqIntegral_3 {d} (hd : d ≠ 0) :
    dist (B.F γ d) (B.F γ' d) ^ 2 = ∫ μ, ((γ μ : ℝ) - γ' μ) ^ 2 ∂B.m := by
  rw [integrableOnEqIoi, ← matrixEqPow, ← matrixEqPow, B.matrixEqIntegral hγ hγ hd, B.matrixEqIntegral hγ' hγ' hd, B.matrixEqIntegral hγ hγ' hd,
    IsBoundedWeight.sSupIdentity B.icoEqZero hγ hγ']

end WeightedProjectiveModel

theorem ConjMetricSpaceTheory.linearIndependentZMod_6 (c : ZMod p) : LinearIndependent (ZMod p)
    ![(Finsupp.single 0 1 + c • Finsupp.single 1 1 : FpSpace p), Finsupp.single 1 1] := by
  refine LinearIndependent.pair_iff.2 fun s t hst => ?_
  have h0 := congrArg (fun f => f 0) hst; have h1 := congrArg (fun f => f 1) hst
  simp at h0 h1
  exact ⟨h0, by simpa [h0] using h1⟩

theorem WeightedProjectiveModel.finsuppIdentity_11 {M : FiniteMassSubmoduleSystem.{0} (PrimeFieldClosure p)} (B : WeightedProjectiveModel p M) {γ γ' : ℝ → ℝ≥0} (hγ : IsBoundedWeight p γ)
    (hγ' : IsBoundedWeight p γ') (le : ∀ μ ∈ Set.Ico (1 : ℝ) p, γ μ ≤ γ' μ) :
    B.F γ (Finsupp.single 0 1 + Finsupp.single 1 1) ⊞₂ B.F γ' (Finsupp.single 1 1) =
      B.F γ (Finsupp.single 0 1) ⊞₂ B.F γ' (Finsupp.single 1 1) := by
  set a : FpSpace p := Finsupp.single 0 1
  set b : FpSpace p := Finsupp.single 1 1
  have e1 : b ≠ 0 := by simp [b]
  have hδ := hγ'.intermediateFieldGt hγ.1
  have eq : B.F γ' b = B.F γ b ⊞₂ B.F (γ' - γ) b := by
    rw [← B.addIdentity_13 hγ hδ e1]
    exact B.monoIcoEq hγ' (hγ.add hδ) ((show ∀ᵐ μ ∂B.m, μ ∈ Set.Ico 1 (p : ℝ) from B.icoEqZero).mono
      fun μ hμ => by simp [add_tsub_cancel_of_le (le μ hμ)]) e1
  have fin : IsNonzeroFinitelySupported p (coordFunctional p 1 - coordFunctional p 0) :=
    ⟨fun h0 => by simpa [e, coordFunctional] using LinearMap.congr_fun h0 (e p 1),
      (eventually_gt_atTop 1).mono fun m hm => by simp [show 1 ≠ m by omega, show 0 ≠ m by omega]⟩
  obtain ⟨K, f, k, -⟩ := B.flatIdentity ![a + b, b]
    ![coordFunctional p 0, coordFunctional p 1 - coordFunctional p 0] (fun α => by fin_cases α <;> simp [eventuallyGtAtTopMono, fin])
    fun α β => by fin_cases α <;> fin_cases β <;> simp [coordFunctional, a, b]
  obtain ⟨K', f', k', -⟩ := B.flatIdentity ![a, b]
    ![coordFunctional p 0, coordFunctional p 1] (fun α => by fin_cases α <;> simp [eventuallyGtAtTopMono])
    fun α β => by fin_cases α <;> fin_cases β <;> simp [coordFunctional, a, b]
  rw [eq, ← f.elimInProof (show B.F γ (a + b) ∈ K from (k γ 0 hγ).1)
    (show B.F γ b ∈ K from (k γ 1 hγ).1)
    (show B.F (γ' - γ) b ∈ K from (k _ 1 hδ).1),
    B.addIdentity_9 hγ (by simpa [a, b] using linearIndependentZMod_6 (p := p) 1),
    f'.elimInProof (show B.F γ a ∈ K' from (k' γ 0 hγ).1)
      (show B.F γ b ∈ K' from (k' γ 1 hγ).1)
      (show B.F (γ' - γ) b ∈ K' from (k' _ 1 hδ).1)]

private theorem aevalNeIdeal {X : Type} [MetricSpace X] [RadialMetricAction X] [IsCompleteCAT0 X] {n n' x y : X}
    (h : n ⊞₂ n' = 0) (hx : RadialMetricAction.IdealIndRenameBindData n n' x) (hy : RadialMetricAction.IdealIndRenameBindData n n' y) (hx0 : conePairing n x = 0)
    (hy0 : conePairing n y = 0) (a b : ℝ≥0) :
    conePairing (a • n ⊞₂ x) (b • n ⊞₂ y) = a * b * conePairing n n + conePairing x y ∧
      (a • n ⊞₂ x) ⊞₂ (b • n ⊞₂ y) = (a + b) • n ⊞₂ (x ⊞₂ y) := by
  have hn := matrixIdentitySmul h
  have monoDep := ((hn.smul a).box h hx).stepCondition b
  refine ⟨?_, ?_⟩
  · rw [boxMidIdentityEq (b • n), IdealIndRenameBindData.matrixBound (valueEqZero_12 h b) (hy.stepCondition b) monoDep, matrixIdentity _ y,
      matrixIdentity _ (b • n), boxMidIdentityEq (a • n),
      IdealIndRenameBindData.matrixBound (valueEqZero_12 h a) (hx.stepCondition a) (hy.stepCondition a),
      IdealIndRenameBindData.matrixBound (valueEqZero_12 h a) (hx.stepCondition a) ((hn.smul b).stepCondition a)]
    simp only [matrixIdentity_4, matrixIdentity_2]
    rw [matrixIdentity y n, hy0, hx0, matrixIdentity y x]
    ring
  · rw [boxMidIdentityEq (b • n) y, ← IdealIndRenameBindData.elimInProof (valueEqZero_12 h b) monoDep (hy.stepCondition b), boxMidIdentityEq (a • n) x,
      boxMidIdentityEq (x ⊞₂ a • n) y, ← IdealIndRenameBindData.elimInProof (valueEqZero_12 h a) (hy.stepCondition a) (hx.stepCondition a),
      (IdealIndRenameBindData.addIdentity_25 h (hy.box h hx) a b).1, boxMidIdentityEq (y ⊞₂ x), boxMidIdentityEq y x]

private theorem hyEq_2 {X : Type} [MetricSpace X] [RadialMetricAction X] [IsCompleteCAT0 X] {n n' x y : X}
    (h : n ⊞₂ n' = 0) (hx : RadialMetricAction.IdealIndRenameBindData n n' x) (hy : RadialMetricAction.IdealIndRenameBindData n n' y) (hx0 : conePairing n x = 0)
    (hy0 : conePairing n y = 0) (a : ℝ≥0) : (a • n ⊞₂ x) ⊞₂ y = a • n ⊞₂ (x ⊞₂ y) := by
  simpa [RadialMetricAction.valueEqZero_3] using (aevalNeIdeal h hx hy hx0 hy0 a 0).2

namespace LiftingModel

variable [W.IsDense] (O : LiftingModel D η l G) (h : IsAdmissibleWindow p η l) (hG : IsGoodRule D η l j G) {g : stableGLModPow p j}

def NegZeroBoxCondition (g : stableGLModPow p j) (y : O.T.N.F) : Prop :=
  ∀ i, RadialMetricAction.IdealIndRenameBindData (O.G' (column g i)) (O.lowRange g i) y ∧ conePairing (O.G' (column g i)) y = 0

omit [W.IsDense] in
theorem huMatrixEq (c : ℝ≥0) (u : W.M.F) : O.embed (c • u) = c • O.embed u := O.T.huMatrixEq c u

include h hG

section subInProof_15

variable {u u' : W.M.F} (hu : u ∈ subInProof_15 G g) (hu' : u' ∈ subInProof_15 G g)

include hu hu'

theorem huMatrixEq_2 : O.embed (u ⊞₂ u') = O.embed u ⊞₂ O.embed u' := (distIdentity_9 h hG O.T hu hu').2.1

theorem matrixIdentity_227 : conePairing (O.embed u) (O.embed u') = conePairing u u' := (distIdentity_9 h hG O.T hu hu').2.2

theorem distIdentity_38 : dist (O.embed u) (O.embed u') = dist u u' := (distIdentity_9 h hG O.T hu hu').1

theorem uIdentity_3 (e : O.embed u = O.embed u') : u = u' := by
  rw [← dist_eq_zero, ← O.distIdentity_38 h hG hu hu', e, dist_self]

end subInProof_15

omit O in
theorem matrixEqMul_25 {L : MixedSampleSpace → ZMod (p ^ (j + 1))} (hL : IsUniformLocal L) :
    conePairing (G.up (j + 1) L) (G.up (j + 1) L) = j * windowMass η := by
  rw [matrixEqPow, PrimePowerFiltrationRule.up, hG.powEqFinrank h (hL.comp (polynomialIdentityZMod j.le_succ))]

omit O in
theorem finsuppGeSubmoduleZMod (g : stableGLModPow p j) (i : ℕ) :
    AtTopMatrixCondition G g (Finsupp.single i (1 : ℝ≥0)) (G.up (j + 1) (evenForm (column g i))) := by
  simpa using (finsuppSingle_16 h hG g i 1).2

omit O in
theorem finsuppGeSubmoduleZMod_2 (g : stableGLModPow p j) (i : ℕ) :
    AtTopMatrixCondition G g (Finsupp.single i (1 : ℝ≥0)) (entropyFiltration W (evenForm (column g i))) := by
  simpa [AddSubmonoidIsFormCondition, spanIdentity_8, (submoduleZModFinrankIdentity_2 g i).top, subMembership, Real.toNNReal_of_nonpos, RadialMetricAction.valueEqZero_3]
    using monoOffPar h hG g (Finsupp.single i 1)

theorem matrixEqMul_17 (g : stableGLModPow p j) (i : ℕ) : conePairing (O.G' (column g i)) (O.G' (column g i)) = j * windowMass η := by
  rw [matrixEqPow, O.matrixIdentityEq_2, ← matrixEqPow, matrixEqMul_25 h hG (submoduleZModFinrankIdentity_7 g i)]

private theorem finrankIdentityEqZero_4 {g : stableGLModPow p j} {k i : ℕ} (hk : k ≠ i) :
    RadialMetricAction.IdealIndRenameBindData (O.G' (column g i)) (O.lowRange g i) (O.G' (column g k)) ∧
      conePairing (O.G' (column g i)) (O.G' (column g k)) = 0 := by
  obtain ⟨topInProof, off⟩ := O.finrankIdentityEqZero h hG g i
  obtain ⟨mvPolynomialIff, e⟩ := off _ ((hG.matrixGtIndicatorBase h j.le_succ).1.eqv.submoduleZModFinrankIdentity_8 g hk.symm)
  exact ⟨(topInProof.sEqStep _).1 mvPolynomialIff, e⟩

theorem subgroupZModEvalIff (g : stableGLModPow p j) {γ} (hγ : IsBoundedWeight p γ) {d} (hd : d ≠ 0) : O.NegZeroBoxCondition g (O.Z.F γ d) := by
  intro i
  obtain ⟨topInProof, -⟩ := O.finrankIdentityEqZero h hG g i
  obtain ⟨k, e⟩ := O.finrankIdentityEqZero_2 h hG hγ g i hd
  have par : RadialMetricAction.IdealIndRenameBindData _ _ _ := (topInProof.sEqStep _).1 k
  exact ⟨par, by rw [RadialMetricAction.IdealIndRenameBindData, matrixIdentity _ (O.lowRange g i), e, add_zero] at par; rwa [matrixIdentity]⟩

theorem evalIffSmul_7 (g : stableGLModPow p j) : SmulBoxSpanDisjointUnionRightData {y | O.NegZeroBoxCondition g y} := by
  have topInProof := O.finrankIdentityLowRange_2 h hG g
  exact ⟨fun i => ⟨evalIff_2 _ _, matrixEqZero _⟩,
    fun c y hy i => ⟨(hy i).1.smul c, by rw [matrixIdentity_2, (hy i).2, mul_zero]⟩,
    fun y hy y' hy' i => ⟨(hy i).1.box (topInProof i) (hy' i).1, by
      rw [IdealIndRenameBindData.matrixIdentity_15 (topInProof i) (hy i).1 (hy' i).1, (hy i).2, (hy' i).2, add_zero]⟩⟩

theorem finrankIdentityMatrix {y y' : O.T.N.F} (hy : O.NegZeroBoxCondition g y) (hy' : O.NegZeroBoxCondition g y') (a b a' b' : ℝ≥0) :
    let x := a • O.G' (column g 0) ⊞₂ b • O.G' (column g 1)
    let x' := a' • O.G' (column g 0) ⊞₂ b' • O.G' (column g 1)
    conePairing (x ⊞₂ y) (x' ⊞₂ y') = conePairing x x' + conePairing y y' ∧
      (x ⊞₂ y) ⊞₂ (x' ⊞₂ y') = (x ⊞₂ x') ⊞₂ (y ⊞₂ y') := by
  dsimp only
  have finiteIndexInProof_14 : O.G' (column g 0) ⊞₂ O.lowRange g 0 = 0 := O.finrankIdentityLowRange_2 h hG g 0
  have q := O.finrankIdentityEqZero_4 h hG (g := g) one_ne_zero
  have z : ∀ c : ℝ≥0, conePairing (O.G' (column g 0)) (c • O.G' (column g 1)) = 0 := fun c => by
    rw [matrixIdentity_2, q.2, mul_zero]
  have P : ∀ c {w}, RadialMetricAction.IdealIndRenameBindData (O.G' (column g 0)) (O.lowRange g 0) w → conePairing (O.G' (column g 0)) w = 0 →
      RadialMetricAction.IdealIndRenameBindData (O.G' (column g 0)) (O.lowRange g 0) (c • O.G' (column g 1) ⊞₂ w) ∧
        conePairing (O.G' (column g 0)) (c • O.G' (column g 1) ⊞₂ w) = 0 := fun c w hw hw0 =>
    ⟨(q.1.smul c).box finiteIndexInProof_14 hw, by rw [IdealIndRenameBindData.matrixIdentity_15 finiteIndexInProof_14 (q.1.smul c) hw, z, hw0, add_zero]⟩
  have Y := P b (hy 0).1 (hy 0).2
  have Y' := P b' (hy' 0).1 (hy' 0).2
  have l₀ := aevalNeIdeal finiteIndexInProof_14 Y.1 Y'.1 Y.2 Y'.2 a a'
  have l₁ := aevalNeIdeal (O.finrankIdentityLowRange_2 h hG g 1) (hy 1).1 (hy' 1).1 (hy 1).2 (hy' 1).2 b b'
  have lx := aevalNeIdeal finiteIndexInProof_14 (q.1.smul b) (q.1.smul b') (z b) (z b') a a'
  rw [hyEq_2 finiteIndexInProof_14 (q.1.smul b) (hy 0).1 (z b) (hy 0).2,
    hyEq_2 finiteIndexInProof_14 (q.1.smul b') (hy' 0).1 (z b') (hy' 0).2]
  refine ⟨by rw [l₀.1, l₁.1, lx.1, matrixIdentity_4, matrixIdentity_2]; ring, ?_⟩
  rw [l₀.2, l₁.2, lx.2, addIdentity_5, hyEq_2 finiteIndexInProof_14 (q.1.smul _) ((hy 0).1.box finiteIndexInProof_14 (hy' 0).1) (z _)
    (by rw [IdealIndRenameBindData.matrixIdentity_15 finiteIndexInProof_14 (hy 0).1 (hy' 0).1, (hy 0).2, (hy' 0).2, add_zero])]

theorem matrixIdentity_230 {y y' : O.T.N.F} (hy : O.NegZeroBoxCondition g y) (hy' : O.NegZeroBoxCondition g y') (a a' : ℝ≥0) :
    conePairing (a • O.G' (column g 0) ⊞₂ y) (a' • O.G' (column g 0) ⊞₂ y') = a * a' * (j * windowMass η) + conePairing y y' ∧
    (a • O.G' (column g 0) ⊞₂ y) ⊞₂ (a' • O.G' (column g 0) ⊞₂ y') =
      (a + a') • O.G' (column g 0) ⊞₂ (y ⊞₂ y') := by
  obtain ⟨e₁, e₂⟩ := O.finrankIdentityMatrix h hG hy hy' a 0 a' 0
  simp only [RadialMetricAction.valueEqZero_3, boxEqTop, matrixIdentity_4, matrixIdentity_2, addIdentity_5,
    O.matrixEqMul_17 h hG] at e₁ e₂
  exact ⟨by rw [e₁]; ring, e₂⟩

theorem finrankIdentityIdentity_7 {y y' : O.T.N.F} (hy : O.NegZeroBoxCondition g y) (hy' : O.NegZeroBoxCondition g y') (a b : ℝ≥0) :
    (a • O.G' (column g 0) ⊞₂ y) ⊞₂ (b • O.G' (column g 1) ⊞₂ y') =
      (a • O.G' (column g 0) ⊞₂ b • O.G' (column g 1)) ⊞₂ (y ⊞₂ y') := by
  simpa [RadialMetricAction.valueEqZero_3] using (O.finrankIdentityMatrix h hG hy hy' a 0 0 b).2

end LiftingModel

end ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry
