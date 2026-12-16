module
public import P.Framework.PrimePowerFiltrations.AsymptoticGeometry.AevalIdentityCondition
public import P.Framework.PointHyperplaneModels.SL2Representations.ExistsMatrixTrace
public import P.Framework.SubmoduleSystems.CAT0Geometry.BoxMatrixIdentityEq
public import P.Framework.PrimePowerFiltrations.AsymptoticGeometry.CommuteMvPolynomialCondition

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroFreeHalfPlane.Cone.OnePointConeTheory_2
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction IsCompleteCAT0 ArithmeticProofFramework.ResidueGeometry.OnePointMeasurableRealToNNRealTheory

variable {p : ℕ} [Fact p.Prime] {M : FiniteMassSubmoduleSystem.{0} (PrimeFieldClosure p)} (B : WeightedProjectiveModel p M)

theorem topExactsTop {y : M.F} (hy : ∀ γ, IsBoundedWeight p γ → ElimInrCondition_2 B γ y) (σ : ℝ → OnePoint (ZMod p)) :
    AtTopCondition_3 (onePointZMod_30 B σ) y := by
  intro q hq
  have ihInProof_2 := (topExacts B σ).topInProof q hq
  rcases hq with ⟨a, ha, rfl⟩ | ⟨b, t, hb, -, rfl⟩
  · have h01Impl : ((0 : ZMod p) : OnePoint (ZMod p)) ≠ OnePoint.infty := OnePoint.coe_ne_infty 0
    obtain ⟨hV, hV'⟩ := setoidMembershipSetoidEq B ha h01Impl
    refine leAntisymmMatrixNonpos ihInProof_2 ?_ ?_
    · change 0 ≤ conePairing y (V B a)
      rw [hV]
      exact matrixNonneg_5 (hy a ha _).1 (hy a ha _).1
    · change 0 ≤ conePairing y (V' B a)
      rw [hV']
      exact matrixNonneg_5 (hy a ha _).2 (hy a ha _).2
  · exact leAntisymmMatrixNonpos ihInProof_2 (hy b hb t).1 (hy b hb (onePointZMod_15 t)).2

theorem topExactsInrMem {b : ℝ → ℝ≥0} (hb : IsBoundedWeight p b) (v : OnePoint (ZMod p)) :
    natDegreeNeEval B b v ∈ AlgebraMapCondition_3 (onePointZMod_30 B fun _ => v) :=
  (topExacts B _).zModIff (n' := hyp B b (onePointZMod_15 v)) (Or.inr ⟨b, v, hb, fun _ _ => rfl, rfl⟩)

theorem topExactsInlMem_2 {a : ℝ → ℝ≥0} (ha : IsBoundedWeight p a) (σ : ℝ → OnePoint (ZMod p)) :
    V B a ∈ AlgebraMapCondition_3 (onePointZMod_30 B σ) :=
  (topExacts B σ).zModIff (n' := V' B a) (Or.inl ⟨a, ha, rfl⟩)

theorem zMod_8 {a b d c : ℝ → ℝ≥0} (ha : IsBoundedWeight p a) (hb : IsBoundedWeight p b) (hd : IsBoundedWeight p d)
    (hc : IsBoundedWeight p c) (ω β : ℝ≥0) {y : M.F} (hy : ∀ γ, IsBoundedWeight p γ → ElimInrCondition_2 B γ y) (v : OnePoint (ZMod p)) :
    (natDegreeNeEval B (ω • a + d) v ⊞₂ V B (β • b + c)) ⊞₂ y =
      (ω • natDegreeNeEval B a v ⊞₂ β • V B b) ⊞₂ ((natDegreeNeEval B d v ⊞₂ V B c) ⊞₂ y) := by
  have hC := (topExacts B (fun _ => v)).evalIffSmul_5
  have h1 : natDegreeNeEval B (ω • a + d) v = ω • natDegreeNeEval B a v ⊞₂ natDegreeNeEval B d v := by
    show B.F (ω • a + d) (pointVector v) = ω • B.F a (pointVector v) ⊞₂ B.F d (pointVector v)
    rw [B.addIdentity_13 (ha.smul ω) hd (valueNeZero_5 v), B.smulEq ha ω (valueNeZero_5 v)]
  have h2 : V B (β • b + c) = β • V B b ⊞₂ V B c := by
    rw [addIdentity_312 B (hb.smul β) hc, flatMemEq B hb β]
  have x1 : ω • natDegreeNeEval B a v ∈ AlgebraMapCondition_3 (onePointZMod_30 B fun _ => v) := hC.smul ω _ (topExactsInrMem B ha v)
  have x2Impl : natDegreeNeEval B d v ∈ AlgebraMapCondition_3 (onePointZMod_30 B fun _ => v) := topExactsInrMem B hd v
  have z1Impl : β • V B b ∈ AlgebraMapCondition_3 (onePointZMod_30 B fun _ => v) := hC.smul β _ (topExactsInlMem_2 B hb _)
  have z2Impl : V B c ∈ AlgebraMapCondition_3 (onePointZMod_30 B fun _ => v) := topExactsInlMem_2 B hc _
  rw [h1, h2]
  have h4 : ω • natDegreeNeEval B a v ⊞₂ natDegreeNeEval B d v ⊞₂ (β • V B b ⊞₂ V B c) =
      ω • natDegreeNeEval B a v ⊞₂ β • V B b ⊞₂ (natDegreeNeEval B d v ⊞₂ V B c) := by
    rw [hC.elimInProof x1 x2Impl (hC.box _ z1Impl _ z2Impl), ← hC.elimInProof x2Impl z1Impl z2Impl, boxMidIdentityEq (natDegreeNeEval B d v) (β • V B b),
      hC.elimInProof z1Impl x2Impl z2Impl, ← hC.elimInProof x1 z1Impl (hC.box _ x2Impl _ z2Impl)]
  rw [h4]
  exact AlgebraMapCondition_3.elimInProof (hC.box _ x1 _ z1Impl) (AlgebraMapCondition_3.comapBoundZeroLeOneLe (hC.box _ x2Impl _ z2Impl)) (topExactsTop B hy _)

theorem zModOnePoint_5 {γ d c : ℝ → ℝ≥0} (hγ : IsBoundedWeight p γ) (hd : IsBoundedWeight p d) (hc : IsBoundedWeight p c)
    (hMulEqZero_11 : ∀ μ, γ μ * d μ = 0) (hSBound_12 : ∀ μ, γ μ * c μ = 0) {y : M.F} (hy : ∀ γ, IsBoundedWeight p γ → ElimInrCondition_2 B γ y)
    (v : OnePoint (ZMod p)) : ElimInrCondition_2 B γ ((natDegreeNeEval B d v ⊞₂ V B c) ⊞₂ y) := by
  have h01Impl : ((0 : ZMod p) : OnePoint (ZMod p)) ≠ OnePoint.infty := OnePoint.coe_ne_infty 0
  have hd0Impl : ∀ μ, d μ * γ μ = 0 := fun μ => by rw [mul_comm]; exact hMulEqZero_11 μ
  have hc0 : ∀ μ, c μ * γ μ = 0 := fun μ => by rw [mul_comm]; exact hSBound_12 μ
  refine ElimInrCondition_2.box (ElimInrCondition_2.box (matrixIdentityBox_2 hd hγ hd0Impl v) ?_) (hy γ hγ)
  rw [(setoidMembershipSetoidEq B hc h01Impl).1]
  exact ElimInrCondition_2.box (matrixIdentityBox_2 hc hγ hc0 _) (matrixIdentityBox_2 hc hγ hc0 _)

theorem valueEqZero_172 (N : Finset (OnePoint (ZMod p))) : onePointZMod_7 N (fun _ => (0 : ℝ≥0)) = 0 :=
  le_antisymm ((sumBound_6 N _).trans (by simp)) (by positivity)

end ZeroFreeHalfPlane.Cone.OnePointConeTheory_2
