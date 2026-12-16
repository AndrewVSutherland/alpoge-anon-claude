module
public import P.Framework.BinaryFormFiltrations.SaturatedFamilies.ValueEqZero
import P.Framework.BinaryFormFiltrations.SaturatedFamilies.SubSat
import P.Framework.BinaryFormFiltrations.SaturatedFamilies.NatAbsLeStep
import P.Framework.BinaryFormFiltrations.LocalConditionsAtPoints.SqEqSqValueNonnegLe
import P.Framework.PointHyperplaneModels.ModelAxioms.DistLeMeasure

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
open RadialMetricAction IsCompleteCAT0
namespace BinaryForms
variable {K : Type} [Field K] [Infinite K] {M : FiniteMassSubmoduleSystem.{0} K} {k : ℕ}

theorem stepIdentity_55 {k' : ℕ} (D : Data M k) (D' : Data M k') (e : Fin k ↪ Fin k') (q : Fin k → ℤ)
    (hg : ∀ v, ∃ c : K, D'.g (e v) 0 = c • D.g v 0) (hz : ∀ v, D'.z (e v) = (D.z v).shift (q v))
    (h0 : ∀ w ∉ Set.range e, D'.z w = 0) (a : ℝ) : D'.saturatedFiltration.step (a + (∑ v, q v : ℤ)) = D.saturatedFiltration.step a := by
  let R₁ : Fin k → ℕ := fun v => D.R v + 2 * (q v).natAbs
  let R₂ : Fin k' → ℕ := Function.extend e (fun v => ((R₁ v : ℤ) + q v).toNat) 0
  have h₁ : ∀ v, IsIntegerStepWithin (D.z v) (R₁ v) := fun v => (D.int v).mono (Nat.le_add_right _ _)
  have hR : ∀ v, (R₂ (e v) : ℤ) = R₁ v + q v := fun v => by
    simp only [R₂, R₁, e.injective.extend_apply]
    omega
  have hoff : ∀ w ∉ Set.range e, R₂ w = 0 := fun w hw =>
    Function.extend_apply' _ _ _ (by simpa using hw)
  have h₂ : ∀ w, IsIntegerStepWithin (D'.z w) (R₂ w) := fun w => by
    by_cases hw : w ∈ Set.range e
    · obtain ⟨v, rfl⟩ := hw
      refine hz v ▸ ((D.int v).natAbsInProof (q v)).mono ?_
      have := hR v
      simp only [R₁] at this ⊢
      omega
    · exact h0 w hw ▸ hoff w hw ▸ IsIntegerStepWithin.aevalIff
  have hCardLeR : ((SubSatTheory.dataInProof_4 D' R₂ h₂).sumR : ℤ) = (SubSatTheory.dataInProof_4 D R₁ h₁).sumR + ∑ v, q v := by
    change ((∑ w, R₂ w : ℕ) : ℤ) = ((∑ v, R₁ v : ℕ) : ℤ) + ∑ v, q v
    push_cast
    rw [← Finset.sum_add_distrib]
    exact (Fintype.sum_of_injective e e.injective _ _ (by simpa using hoff) fun v => (hR v).symm).symm
  rw [← SubSatTheory.dataEqStep D' R₂ h₂, ← SubSatTheory.dataEqStep D R₁ h₁]
  exact SubSatTheory.stepIdentity_39 (SubSatTheory.nodeLabEq (D := SubSatTheory.dataInProof_4 D R₁ h₁)
    (D' := SubSatTheory.dataInProof_4 D' R₂ h₂) hg hz h0 hR hoff) hCardLeR a

theorem natAbsIdentity_4 {k' : ℕ} (D : Data M k) (D' : Data M k') (e : Fin k ↪ Fin k') (q : Fin k → ℤ)
    (hg : ∀ v, ∃ c : K, D'.g (e v) 0 = c • D.g v 0) (hz : ∀ v, D'.z (e v) = (D.z v).shift (q v))
    (h0 : ∀ w ∉ Set.range e, D'.z w = 0) (p : K × K) (c : K) (hc : c ≠ 0) :
    D'.saturatedFiltration.fiber (c • p) = (D.saturatedFiltration.fiber p).shift (∑ v, q v : ℤ) := by
  refine L2Filtration.ext (funext fun b => ?_)
  change (D'.saturatedFiltration.step b).fiber (c • p) = (D.saturatedFiltration.step (b - (∑ v, q v : ℤ))).fiber p
  rw [SaturatedFamily.matrixMatrixIdentityEq _ _ hc, ← stepIdentity_55 D D' e q hg hz h0, sub_add_cancel]

theorem stepBoundInProof_12 (D D' : Data M k) (hg : D.g = D'.g) (hz : ∀ v a, (D.z v).step a ≤ (D'.z v).step a) (a : ℝ) :
    D.saturatedFiltration.step a ≤ D'.saturatedFiltration.step a :=
  SaturatedFamily.iffIffConst.2 fun e => by
    simpa only [SubmoduleSystem.Sub.aIdentity_4] using SubSatTheory.stepBoundInProof_27 (f := 1) hg.symm
      (fun v b => by simpa only [SubmoduleSystem.Sub.aIdentity_4] using hz v b) a e

theorem stepIdentity_52 (D D' : Data M k) (γ : GL (Fin 2) K) (hg : ∀ v, D'.g v = D.g v * γ) (hz : D'.z = D.z) (a : ℝ) :
    D'.saturatedFiltration.step a = (D.saturatedFiltration.step a).algebraMapInProof_7 γ := by
  have h : ∀ v, IsIntegerStepWithin (D'.z v) (D.R v) := fun v => hz ▸ D.int v
  rw [← SubSatTheory.dataEqStep D' D.R h a]
  exact SubSatTheory.algebraMapIdentity_98 (D := D) (D' := SubSatTheory.dataInProof_4 D' D.R h) γ hg hz rfl (D.sectionCoeffCountAt a)

theorem addIdentity_63 (D D' : Data M k) (γ : Matrix (Fin 2) (Fin 2) K) (hγ : γ.det ≠ 0)
    (hg : ∀ v, D'.g v = D.g v * γ) (hz : D'.z = D.z) (p : K × K) :
    D'.saturatedFiltration.fiber p = D.saturatedFiltration.fiber (γ 0 0 * p.1 + γ 0 1 * p.2, γ 1 0 * p.1 + γ 1 1 * p.2) := by
  refine L2Filtration.ext (funext fun a => ?_)
  change (D'.saturatedFiltration.step a).fiber p = (D.saturatedFiltration.step a).fiber _
  rw [stepIdentity_52 D D' (Matrix.nonsingInvUnit γ (isUnit_iff_ne_zero.2 hγ)) hg hz a, SaturatedFamily.algebraMapEqAdd]
  rfl

theorem appData_2 {N : FiniteMassSubmoduleSystem.{0} K} (φ : M.toSubmoduleSystem.Hom N.toSubmoduleSystem)
    (hφ : ∀ A : M.Sub Unit, FiniteMassSubmoduleSystem.rank (M := N) (φ.app Unit A) = FiniteMassSubmoduleSystem.rank A) (D : Data M k) (D' : Data N k)
    (hg : D'.g = D.g) (hz : ∀ v, D'.z v = FiniteMassSubmoduleSystem.mapFiltration φ hφ (D.z v)) (a : ℝ) :
    D'.saturatedFiltration.step a = (D.saturatedFiltration.step a).hom φ := by
  obtain ⟨R, hR, hR'⟩ := SubSatTheory.existsMaxInt D D'
  rw [← SubSatTheory.dataEqStep D' R hR' a, ← SubSatTheory.dataEqStep D R hR a]
  exact SaturatedFamily.ext (funext fun e => SubSatTheory.appIdentity_35 (D := SubSatTheory.dataInProof_4 D R hR)
    (D' := SubSatTheory.dataInProof_4 D' R hR') (appISupCongr φ hφ) hg (fun v b => hz v ▸ rfl) rfl
    ((SubSatTheory.dataInProof_4 D R hR).sectionCoeffCountAt a) e)

theorem appData {N : FiniteMassSubmoduleSystem.{0} K} (φ : M.toSubmoduleSystem.Hom N.toSubmoduleSystem)
    (hφ : ∀ A : M.Sub Unit, FiniteMassSubmoduleSystem.rank (M := N) (φ.app Unit A) = FiniteMassSubmoduleSystem.rank A) (D : Data M k) (D' : Data N k)
    (hg : D'.g = D.g) (hz : ∀ v, D'.z v = FiniteMassSubmoduleSystem.mapFiltration φ hφ (D.z v)) (p : K × K) :
    D'.saturatedFiltration.fiber p = FiniteMassSubmoduleSystem.mapFiltration φ hφ (D.saturatedFiltration.fiber p) := by
  refine L2Filtration.ext (funext fun a => ?_)
  change (D'.saturatedFiltration.step a).fiber p = φ.app Unit ((D.saturatedFiltration.step a).fiber p)
  rw [appData_2 φ hφ D D' hg hz a, SaturatedFamily.appIdentity_5 _ φ hφ]

theorem dataIdentityDataLe {N : FiniteMassSubmoduleSystem.{0} K} (d : FiniteMassSubmoduleSystem.LaxHom M N) (D : Data M k) (D' : Data N k) (hg : D'.g = D.g)
    (hz : ∀ v, D'.z v = d.mapFiltration (D.z v)) (p p' : K × K) (hp : p ≠ 0) (hp' : p' ≠ 0) :
    radius (D.saturatedFiltration.fiber p) ≤ radius (D'.saturatedFiltration.fiber p') := by
  obtain ⟨R, hR, hR'⟩ := SubSatTheory.existsMaxInt D D'
  set E := SubSatTheory.dataInProof_4 D R hR
  set E' := SubSatTheory.dataInProof_4 D' R hR'
  have hE := E.rangeEqSum hp
  have hEImpl := E'.rangeEqSum hp'
  rw [SubSatTheory.dataIdentity_2] at hE hEImpl
  have hm : ∑ v, (E'.z v).firstMoment = ∑ v, (E.z v).firstMoment :=
    Finset.sum_congr rfl fun v _ => (congrArg L2Filtration.firstMoment (hz v)).trans (d.matrixEq_3 _)
  rw [show E'.sumR = E.sumR from rfl, hm, d.eNNRealLeMetric] at hEImpl
  have hs := Finset.sum_le_sum (s := Finset.range (2 * E.sumR)) fun e _ =>
    (d.rank_app _ _).symm.trans_le (FiniteMassSubmoduleSystem.powLePowLeftSuccLeSuccLe (leIInfSubLe d E E' hg rfl hz (e + 1)))
  nlinarith [valueNonneg (D.saturatedFiltration.fiber p), valueNonneg (D'.saturatedFiltration.fiber p')]

theorem stepDistinct (D : Data M k) (f : M.toSubmoduleSystem.subalgebraEnd) (hf : ∀ v a, ((D.z v).step a).subInProof_3 f ≤ (D.z v).step a) :
    (∀ e, (D.sections e).subInProof_3 f ≤ D.sections e) ∧ (∀ e e', (D.saturatedHullFamily e e').subInProof_3 f ≤ D.saturatedHullFamily e e') ∧
      ∀ p ≠ 0, ∀ a, ((D.saturatedFiltration.fiber p).step a).subInProof_3 f ≤ (D.saturatedFiltration.fiber p).step a := by
  have h₂ : ∀ e e', (D.saturatedHullFamily e e').subInProof_3 f ≤ D.saturatedHullFamily e e' := fun e e' => SubSatTheory.lLeSubSatLe rfl rfl hf e e'
  refine ⟨fun e => SubSatTheory.labLe rfl rfl hf e, h₂, fun p _ a => ?_⟩
  rw [Data.stepIdentity_4]
  exact SubSatTheory.iSupMonoTransLeLe (𝔟 := D.saturatedHull (D.sectionCoeffCountAt a)) (limInProof_3 := D.saturatedHull (D.sectionCoeffCountAt a)) (h₂ _) p

theorem wordSubmoduleSystem (n n' : M.F) (hn : L2Filtration.IsOpposite n n') (D : Data M k) (hk : ∀ v, L2Filtration.PairingsCancelOnSteps n n' (D.z v))
    (p : K × K) (hp : p ≠ 0) : L2Filtration.PairingsCancelOnSteps n n' (D.saturatedFiltration.fiber p) := fun a => by
  have hw := (D.submoduleSystem_2 (𝒰 := {S | L2Filtration.PairingsCancelAt n n' S}) (fun v b => .gen (hk v b)) (D.sectionCoeffCountAt a) (D.sectionCoeffCountAt a)).1
  have h := FiniteMassSubmoduleSystem.genXIdentity hn (fun U hU => hU) (hw.map (monomialRow p _))
  rwa [FiniteMassSubmoduleSystem.xIdentity_28, FiniteMassSubmoduleSystem.xIdentity_28, ← D.isSaturatedIdentity _ hp, ← Data.stepIdentity_4] at h

theorem sumIdentity_84 (c : TopIntSmulSubData M) (D D' : Data M k) (hg : D'.g = D.g)
    (hk : ∀ v, L2Filtration.PairingsCancelOnSteps c.z c.z' (D.z v)) (a : Fin k → ℕ) (hz : ∀ v, D'.z v = D.z v ⊞₂ (a v : ℝ≥0) • c.z)
    (p : K × K) (hp : p ≠ 0) : D'.saturatedFiltration.fiber p = D.saturatedFiltration.fiber p ⊞₂ ((∑ v, a v : ℕ) : ℝ≥0) • c.z := by
  obtain ⟨π, -, supportIdentity, total, evalDistinct, steps, -, comapBound⟩ := c.iccIff
  refine (L2Filtration.zIdentity_6 (fun α β => SubSatTheory.stepBoundInProof_26 (n := ∑ v, a v) supportIdentity total steps
    (fun m α => ?_) α β) ?_).symm
  ·
    let TrdegOverCondition : Data M k := ⟨D.g, D.det, D.pairwise_point_ne, fun v => (D.z v).shift (a v * m : ℤ),
      fun v => D.R v + (a v * m : ℤ).natAbs, fun v => (D.int v).natAbsInProof _⟩
    have hs := stepIdentity_55 D TrdegOverCondition (Function.Embedding.refl _) (fun v => (a v * m : ℤ))
      (fun v => ⟨1, (one_smul K _).symm⟩) (fun v => rfl) (fun w hw => absurd ⟨w, rfl⟩ hw) α
    have hb : α + ((∑ v, a v : ℕ) : ℝ) * m = α + ((∑ v, (a v * m : ℤ) : ℤ) : ℝ) := by
      push_cast [Finset.sum_mul]
      rfl
    change ((D.saturatedFiltration.step α).fiber p).subInProof_3 (π m) ≤ (D'.saturatedFiltration.step (α + ((∑ v, a v : ℕ) : ℝ) * m)).fiber p
    rw [hb, ← hs]
    exact SubSatTheory.iSupMonoTransLeLe (fun e => SubSatTheory.stepBoundInProof_27 (D := TrdegOverCondition) hg (fun v b => by
      rw [hz v]; exact SubSatTheory.natAbsLeStep evalDistinct (fun b m => (comapBound _).1 (hk v b) m) (a v) m b) _ e) p
  · rw [Data.sumIdentity_3 _ hp, Data.sumIdentity_3 _ hp]
    simp only [hz, L2Filtration.addIdentity, L2Filtration.mulIdentity_2, Finset.sum_add_distrib]
    push_cast [Finset.sum_mul]
    rfl

end BinaryForms
end ArithmeticProofFramework
