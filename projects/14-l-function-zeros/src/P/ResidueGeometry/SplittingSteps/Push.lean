module

public import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.UnivFilterCondition
import P.Framework.PointHyperplaneModels.ProjectiveLineConfigurations.EnumOnePoint
import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.MatrixIdentity

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry
open RadialMetricAction BinaryForms

variable {K : Type} [Field K] [Infinite K] {M : FiniteMassSubmoduleSystem.{0} K}

private theorem submonoidEndBound_18 (x y : submonoidEnd_2 (Frobenius.ackMembership K) M) (T : Finset K) :
    submonoidEnd_2.ringHomEqSupport (x ⊔ y) + submonoidEnd_2.ringHomEqSupport (x ⊓ y) + ∑ s ∈ T, ENNReal.ofReal
      (val (submonoidEnd_2.ev (s : OnePoint K) x ⊓ submonoidEnd_2.ev (s : OnePoint K) y) - val (x ⊓ y)) ≤
      submonoidEnd_2.ringHomEqSupport x + submonoidEnd_2.ringHomEqSupport y := by
  have h := submonoidEnd_2.drop x y (T.map ⟨((↑) : K → OnePoint K), OnePoint.coe_injective⟩)
  rw [Finset.sum_map] at h
  exact h

private def push (φ : M.toSubmoduleSystem.Hom M.toSubmoduleSystem)
    (hφ : ∀ A : M.Sub Unit, FiniteMassSubmoduleSystem.rank (M := M) (φ.app Unit A) = FiniteMassSubmoduleSystem.rank A) :
    BoundedLatticeHom (submonoidEnd_2 (Frobenius.ackMembership K) M) (submonoidEnd_2 (Frobenius.ackMembership K) M) where
  toFun := submonoidEnd_2.hom φ hφ
  map_sup' := submonoidEnd_2.monotoneLeMapSupEq φ hφ
  map_inf' := submonoidEnd_2.monotoneMapInfLeEq φ hφ
  map_top' := submonoidEnd_2.submonoidEndEqTop_2 φ hφ
  map_bot' := CompleteRankLattice.aEqBot (by rw [submonoidEnd_2.submonoidEndAppEq, CompleteRankLattice.val_bot])

private theorem submonoidEndEqStep (c : SaturatedFiltration M) (s : K) (a : ℝ) :
    submonoidEnd_2.ev (s : OnePoint K) ((c.submonoidEnd_3 (Frobenius.ackMembership K) 0).step a) = (c.fiber (s, 1)).step a := rfl

private theorem submonoidEndLeENNReal (c : SaturatedFiltration M) :
    ∫⁻ a, submonoidEnd_2.ringHomEqSupport ((c.submonoidEnd_3 (Frobenius.ackMembership K) 0).step a) ≤ ENNReal.ofReal c.ringHomEqSupport := by
  obtain ⟨fin, le⟩ := c.matrixENNRealLe (Λ := Frobenius.ackMembership K) 0
  simp only [Frobenius.Q, pow_zero, Nat.cast_one, NNReal.coe_one, div_one] at le
  exact (ENNReal.ofReal_toReal fin).ge.trans (ENNReal.ofReal_le_ofReal le)

private theorem submonoidEndIdentity (s : OnePoint K) (U : M.Sub Unit) (x : submonoidEnd_2 (Frobenius.ackMembership K) M) :
    submonoidEnd_2.isIntegralToSubring s (L2Filtration.ofLatticeElement U) x = val (U ⊓ submonoidEnd_2.ev s x) := by
  rw [submonoidEnd_2.matrixIdentity_154 s (a := 0) (L2Filtration.stepEqTop U le_rfl)
    (fun b hb => L2Filtration.stepEqBot_3 U (by linarith)), L2Filtration.matrixIdentity_29]
  exact congrArg val (inf_comm _ _)

private theorem submonoidEndLeMatrix_6 {k : ℕ} (D : Data M k) (U : Fin k → M.Sub Unit) (c : Fin k → K)
    (hz : ∀ v, D.z v = L2Filtration.ofLatticeElement (U v)) (hg : ∀ v, D.g v = toZeroMatrix (c v : OnePoint K))
    {x : submonoidEnd_2 (Frobenius.ackMembership K) M} (hx : submonoidEnd_2.ringHomEqSupport x ≠ ∞) :
    ∑ v, val (U v ⊓ submonoidEnd_2.ev (c v : OnePoint K) x) - (submonoidEnd_2.ringHomEqSupport x).toReal ≤
      conePairing (L2Filtration.ofLatticeElement x) (D.saturatedFiltration.submonoidEnd_3 (Frobenius.ackMembership K) 0) := by
  classical
  set nd : Fin k → OnePoint K := fun v => c v
  have inj : nd.Injective := OnePoint.coe_injective.comp fun v w e => by
    by_contra hNeInProof
    exact D.pairwise_point_ne hNeInProof (by rw [hg, hg, e, mul_comm])
  have key : ∀ v, Function.extend nd D.z 0 (nd v) = L2Filtration.ofLatticeElement (U v) :=
    fun v => (inj.extend_apply _ _ v).trans (hz v)
  have h := (D.eRealSubmonoidEnd (Frobenius.ackMembership K) (Finset.univ.image nd) _ nd (by simp)
    (fun v => by rw [Data.natDegreeNeEval, hg]; exact (matrixIff_5 _ _).2 rfl)
    fun v => (hz v).trans (key v).symm).submonoidEndLeMatrix_3 hx
  rw [Finset.sum_image fun v _ w _ e => inj e] at h
  simpa only [key, submonoidEndIdentity] using h

theorem submonoidEndAckMembership {K : Type} [Field K] [Infinite K] (M : FiniteMassSubmoduleSystem.{0} K) (hM : M.mass = 1) :
    Nonempty (SubBoundedLatticeHomData M hM) :=
  ⟨{ S := submonoidEnd_2 (Frobenius.ackMembership K) M, hOneIdentity_3 := submonoidEnd_2.matrixEqRange.trans hM
     ev := fun s => submonoidEnd_2.ev (s : OnePoint K)
     aevalEqEval_2 := fun s => submonoidEnd_2.aevalEqEval_2 (s : OnePoint K)
     specMapIdentity_4 := fun s => submonoidEnd_2.submonoidEndEqTop (s : OnePoint K)
     coeffEqSupport := submonoidEnd_2.boundedLatticeHomSub (Frobenius.ackMembership K) M
     hUIdentity := fun _ _ => rfl
     dg := submonoidEnd_2.ringHomEqSupport
     valueEqZero_43 := fun U => submonoidEnd_2.valueEqZero_43 U
     cBound_2 := submonoidEnd_2.cBound_2
     drop := submonoidEndBound_18
     push := fun φ hφ => ⟨push φ (hφ Unit), submonoidEnd_2.submonoidEndAppEq φ (hφ Unit), fun _ _ => rfl,
       submonoidEnd_2.genSubmonoidEndLe φ (hφ Unit)⟩
     hn := fun D => ⟨D.saturatedFiltration.submonoidEnd_3 (Frobenius.ackMembership K) 0, fun s a => submonoidEndEqStep _ s a, submonoidEndLeENNReal _,
       fun U c hz hg _ hx => submonoidEndLeMatrix_6 D U c hz hg hx⟩ }⟩

end ArithmeticProofFramework.ResidueGeometry
