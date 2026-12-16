module

public import P.Framework.PointHyperplaneModels.CellDecompositions.OnePointZMod
import P.Framework.PointHyperplaneModels.CellDecompositions.ElimOnePoint
import P.Framework.PointHyperplaneModels.CellDecompositions.ComputableSizedCondition
import P.Framework.SubmoduleSystems.FiniteMassSystems.LowStepFtopData

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry
open RadialMetricAction IsCompleteCAT0
open BinaryForms
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p]
  [PerfectRing K p] [Algebra (ZMod p) K]
variable {M N : FiniteMassSubmoduleSystem.{0} K} {a : Action (eventuallyFixingGL p) M} {b : Action (eventuallyFixingGL p) N}
open PointHyperplaneModel PerfectRingInftyTheory
variable [IsAlgClosed K] (hM : M.mass = 1) (X : PointHyperplaneModel a)
include hM
theorem icoEqTop {ε : ℝ} (hε : 0 < ε) : ∃ j₀ realInProof_75, ∀ j ≥ j₀, ∀ ϱ ≥ realInProof_75, ∀ θ ∈ Set.Ico (0 : ℝ) 1,
    ∃ Φ : ZModTailDistSigData X ε, Φ.H = X.topInProof_22 j θ ϱ ∧ (∀ Z, Φ.ElimInrCondition_2 0 Z) ∧ (∀ Y, Φ.elimInr ε Y) ∧ Φ.DerivationIntermediateFieldCondition 0 := by
  have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have e₁ := toSubmoduleBound_3 (E := fun η => 2 * η * radius X.onePointInfty_3) (by fun_prop) (by simp) hε
  have e₂ := toSubmoduleBound_3 (E := fun η => 4 * (p + 1) * η * radius X.onePointInfty_3) (by fun_prop)
    (by simp) hε
  have e₃ := toSubmoduleBound_3 (E := fun η => (p + 1) * (2 * η * radius X.onePointInfty_3) +
    p * (2 * η * radius (X.f 0) + η ^ 2) + 2 * ((2 * p + 1) * η) * ((p + 1) * radius X.onePointInfty_3 +
      p * radius (X.f 0)) + ((2 * p + 1) * η) ^ 2) (by fun_prop) (by simp) hε
  obtain ⟨δ, hδ, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 (e₁.and (e₂.and e₃))
  obtain ⟨j₀, hMulLeAdd⟩ := eventually_atTop.1 ((tendsto_order.1
    ((tendsto_const_nhds (x := (2 : ℝ))).div_atTop (tendsto_pow_atTop_atTop_of_one_lt hp))).2
      (δ / 2) (half_pos hδ))
  obtain ⟨realInProof_75, hEventuallyAtTop⟩ := eventually_atTop.1
    ((tendsto_order.1 (L2Filtration.tendstoGtDist_2 (X.f 0))).2 (δ / 2) (half_pos hδ))
  refine ⟨j₀, realInProof_75, fun j hj ϱ hLamBound_3 θ hθ => ?_⟩
  have hF := supportMonomialTop hM X j hθ ϱ
  obtain ⟨b₁, b₂, b₃⟩ := hsub ⟨add_pos_of_nonneg_of_pos dist_nonneg
    (div_pos two_pos (pow_pos (one_pos.trans hp) j)), by linarith [hMulLeAdd j hj, hEventuallyAtTop ϱ hLamBound_3]⟩
  refine ⟨{
    H := arithmeticAllDegreesForm_2 X j (supportMonomial_3 p X.antipodal j θ ϱ)
    hToLinearMapIdentity g v hvImpl := hF.appHzAIdentityEq g hvImpl
    smulTopEq r v hr := mulZeroEq X j _ hr v
    tail A := (distIdentity_79 X j _ A).trans_le (le_add_of_nonneg_right hε.le)
    norm := by simp [matrixIdentitySumIdentityEq, hε.le]
    mean := by simp [valueEqZero_307, hε.le]
    comapBoundZeroLeOneLe i hi := (hF.comapBoundZeroLeOneLe i hi).trans b₁
    hMatrixBound_5 := hF.powLeMul_7.trans b₁
    finsuppEqAdd := hF.finsuppEqAdd.trans (by linarith) }, rfl, fun Z hZImpl => ?_, fun Y hY => ?_,
    fun N φ hφ n n' hn hk => ?_⟩
  · simpa using hF.aIdentity hZImpl
  · linarith [hF.existsArithmeticAbelianHeights hY, le_mul_of_one_le_right hε.le
      (one_le_pow₀ (le_add_of_nonneg_right (valueNonneg _)) : 1 ≤ (1 + radius (Y.f 0 ⊞₂ X.h 0)) ^ 2)]
  · simpa using appCone_5 X j θ ϱ φ (hφ Unit) hn hk

theorem topEqSetoid (j θ ϱ) : X.topInProof_22 j θ ϱ (e p 0) ⊞₂ (((p : ℝ≥0) + 1) / 2) • X.V' =
    (univInvFun_2 X.pointFiltration).subInProof_12 j (0 : K) (supportMonomial_3 p X.antipodal j θ ϱ) := by
  have key := addIdentity_261 (c := supportMonomial_3 p X.antipodal j θ ϱ) j (0 : K) X.zeroNeOneSub
    (fun s => (X.topConstSmul.setoidInProof_5 s).1) (supportMonomial_5 X.antipodal j θ ϱ (topBox_2 X))
    (supportMonomial_5 X.antipodal j θ ϱ (topBox X)) (1 / 2 : ℝ≥0)
  have setoidMembership : (fun s => X.pointFiltration s ⊞₂ (1 / 2 : ℝ≥0) • X.V) = fun s => X.F (onePointZMod_17 (e p 0) s) := by
    funext s; rw [repIdentityZModEq]; exact (X.setoidIdentity_2 s).1
  rwa [setoidMembership, mul_one_div] at key

theorem subgroupZModEqSetoid (h : L2Filtration.IsOpposite (X.h 1) (X.f 1)) (j θ ϱ) :
    a.smul (subgroupZMod_5 p 0 1) (X.evalIdentity_3.topInProof_22 j θ ϱ (e p 0) ⊞₂ (((p : ℝ≥0) + 1) / 2) • X.evalIdentity_3.V') =
      (univInvFun_2 X.pointFiltration).subInProof_12 j (0 : K) (supportMonomial_3 p h j θ ϱ) := by
  obtain ⟨γ, hinf, hγ⟩ := onePointIdentity_14 (neg_ne_zero.2 (one_ne_zero : (1 : ZMod p) ≠ 0))
  have hz : a.smul (subgroupZMod_5 p 0 1) (X.evalIdentity_3.f 0) = X.h 1 := by rw [evalIdentityIdentity, equivIdentity_3]; rfl
  have hz' : a.smul (subgroupZMod_5 p 0 1) (X.evalIdentity_3.h 0) = X.f 1 := by rw [evalIdentityIdentity_3, equivIdentity_2]; rfl
  have h' : L2Filtration.IsOpposite (a.smul (subgroupZMod_5 p 0 1) (X.evalIdentity_3.f 0))
      (a.smul (subgroupZMod_5 p 0 1) (X.evalIdentity_3.h 0)) := hz ▸ hz' ▸ h
  have hc := appSupportMonomial (p := p) X.evalIdentity_3.antipodal j θ ϱ (a.hom (subgroupZMod_5 p 0 1)) (a.rank_hom_app (subgroupZMod_5 p 0 1) Unit) h'
  rw [supportMonomialIdentity_3 h h' hz.symm hz'.symm, topEqSetoid hM X.evalIdentity_3, Action.smul,
    appHz_2 (p := p) _ _ _ _ _ _ _ hc.1 hc.2]
  have setoidMembership : (fun s => FiniteMassSubmoduleSystem.mapFiltration _ _ (X.evalIdentity_3.pointFiltration s)) = fun s => X.pointFiltration (γ • s) :=
    funext (evalIdentityEqSetoid_2 X hinf hγ)
  rw [setoidMembership, ← zModEqOnePoint (K := K) (p := p), subAppGt, hγ, mul_zero]
  rfl

theorem ZModTailDistSigData.pderivEqAeval {ε : ℝ} (hε : 0 < ε) : ∃ η > 0, ∀ (Φ : ZModTailDistSigData X η) (c : BinaryForms.TopIntSmulSubData M),
    (∀ g, a.smul (valuationEqOne_7 p succSuccInjective g) c.z = c.z ∧ a.smul (valuationEqOne_7 p succSuccInjective g) c.z' = c.z') →
    (∀ i ≤ 1, L2Filtration.PairingsCancelOnSteps c.z c.z' (X.f i) ∧ L2Filtration.PairingsCancelOnSteps c.z c.z' (X.h i)) →
    ∃ Φ' : ZModTailDistSigData X ε, (∀ v, Φ'.H v = c.valueNonnegPolynomialLe.mapFiltration (Φ.H v)) ∧ ∀ δ, Φ.DerivationIntermediateFieldCondition δ → Φ'.DerivationIntermediateFieldCondition δ := by
  have e₁ := toSubmoduleBound_3 (E := fun η => 3 * η) (by fun_prop) (by simp) hε
  have e₂ := toSubmoduleBound_3 (E := fun η => η + 2 * ((p + 1) * √(2 * η)) *
    ((p + 1) * (radius X.onePointInfty_3 + η + radius (X.f 0)))) (by fun_prop) (by simp) hε
  obtain ⟨η, ⟨b₁, b₂⟩, hη⟩ := ((e₁.and e₂).and self_mem_nhdsWithin).exists
  refine ⟨η, hη, fun Φ c inv comapBound => ?_⟩
  have hc : ComputableSizedCondition X c := ⟨inv, comapBound⟩
  refine ⟨{
    H := fun v => c.valueNonnegPolynomialLe.mapFiltration (Φ.H v)
    hToLinearMapIdentity g v hvImpl := by rw [hc.infiniteCharPEq, Φ.hToLinearMapIdentity g v hvImpl]
    smulTopEq r v hr := by rw [Φ.smulTopEq r v hr]
    tail A := by
      have e := L2Filtration.distEqMax A (c.valueNonnegPolynomialLe.mapFiltration Φ.H₀)
      rw [matrixAntisymmEq_2, ← L2Filtration.distEqMax, sq_eq_sq₀ dist_nonneg dist_nonneg] at e
      linarith [Φ.tail A]
    norm := by rw [matrixIdentityLipschitzWithEq]; linarith [Φ.norm]
    mean := by rw [matrixAntisymmEq]; linarith [Φ.mean]
    comapBoundZeroLeOneLe i hi := (hc.comapBoundZeroLeOneLe Φ i hi).trans (by linarith)
    hMatrixBound_5 := (hc.powLeMul_7 Φ).trans (by linarith)
    finsuppEqAdd := (hc.finsuppEqAdd Φ hM).trans (by linarith) }, fun _ => rfl,
    fun δ hs N φ hφ n n' hn hk =>
      (hs N φ hφ n n' hn hk).trans (appHz_3 c φ (hφ Unit) hn hk _)⟩

end ArithmeticProofFramework.ResidueGeometry
