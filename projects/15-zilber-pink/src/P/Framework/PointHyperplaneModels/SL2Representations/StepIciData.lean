module
public import P.Framework.BinaryFormFiltrations.LocalConditionsAtPoints.SumIdentity
import P.Framework.SubmoduleSystems.FiniteMassSystems.IccSub
import P.Framework.ArakelovDegreeBounds.FiltrationHeights.Matrix2
import P.Framework.SubmoduleSystems.FiniteMassSystems.DistBound

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
open RadialMetricAction IsCompleteCAT0
namespace BinaryForms
variable {K : Type} [Field K] {M N : FiniteMassSubmoduleSystem.{0} K}

structure AppSubMatrixAppData (M N : FiniteMassSubmoduleSystem.{0} K) where
  app : ∀ (ι : Type) [Fintype ι], M.Sub ι →o N.Sub ι
  appIdentity_3 : ∀ {ι} [Fintype ι] (A B : M.Sub ι), app ι (A ⊔ B) = app ι A ⊔ app ι B
  kroneckerMapApplyOneApplyEq : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι K) (A : M.Sub ι), app κ (A.map t) = (app ι A).map t
  evalBoundInProof : ∀ {ι} [Fintype ι] {A B : M.Sub ι}, B ≤ A → FiniteMassSubmoduleSystem.rank (app ι A) - FiniteMassSubmoduleSystem.rank (app ι B) ≤ FiniteMassSubmoduleSystem.rank A - FiniteMassSubmoduleSystem.rank B
  appEqBot : ∀ ι [Fintype ι], app ι ⊥ = ⊥
theorem AppSubMatrixAppData.appBound_4 (π : AppSubMatrixAppData M N) {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι K) (B : M.Sub κ) :
    π.app ι (B.comap t) ≤ (π.app κ B).comap t :=
  SubmoduleSystem.Sub.comapSubmoduleIff.1 ((π.kroneckerMapApplyOneApplyEq t _).symm.trans_le ((π.app κ).mono (SubmoduleSystem.Sub.comapSubmoduleLeB t B)))
private theorem AppSubMatrixAppData.appIdentity_7 (π : AppSubMatrixAppData M N) {ι J : Type} [Fintype ι] [Fintype J] (A : J → M.Sub ι) :
    π.app ι (⨆ j, A j) = ⨆ j, π.app ι (A j) := by
  classical
  rw [← Finset.sup_univ_eq_iSup, ← Finset.sup_univ_eq_iSup]
  refine Finset.induction_on Finset.univ (by rw [Finset.sup_empty, Finset.sup_empty, π.appEqBot]) ?_
  intro j s _ ih
  rw [Finset.sup_insert, Finset.sup_insert, π.appIdentity_3, ih]
private theorem AppSubMatrixAppData.appBound_2 (π : AppSubMatrixAppData M N) {J : Type} [Fintype J] {A : J → M.Sub Unit} {A' : J → N.Sub Unit}
    (h : ∀ j, π.app Unit (A j) ≤ A' j) : π.app J (piSubspace A) ≤ piSubspace A' := by
  unfold piSubspace
  exact le_iInf fun j => ((π.app J).mono (iInf_le _ j)).trans
    ((π.appBound_4 _ _).trans (SubmoduleSystem.Sub.monotoneSetoid _ (h j)))
private theorem AppSubMatrixAppData.appBound_6 (π : AppSubMatrixAppData M N) {k : ℕ} {D : Data M k} {D' : Data N k} (hg : D'.g = D.g)
    (hR : D'.R = D.R) (hz : ∀ v a, π.app Unit ((D.z v).step a) ≤ (D'.z v).step a) (e e' : ℕ) :
    π.app _ (D.saturatedHullFamily e e') ≤ D'.saturatedHullFamily e e' := by
  have hl : D'.vanishingPoly = D.vanishingPoly := by simp only [Data.vanishingPoly, hg, hR]
  have hCardLeR : D'.sumR = D.sumR := by simp only [Data.sumR, hR]
  unfold Data.saturatedHullFamily
  rw [hl, hCardLeR]
  refine (π.appBound_4 _ _).trans (SubmoduleSystem.Sub.monotoneSetoid _ ?_)
  unfold Data.generatedSections
  rw [π.appIdentity_7]
  refine iSup_mono fun i => ?_
  rw [π.kroneckerMapApplyOneApplyEq]
  refine SubmoduleSystem.Sub.monoIdentity _ ?_
  unfold Data.sections
  refine le_iInf fun v => ((π.app _).mono (iInf_le _ v)).trans ?_
  rw [π.kroneckerMapApplyOneApplyEq, hg, hR]
  exact SubmoduleSystem.Sub.monoIdentity _ (π.appBound_2 fun j => hz v _)
private theorem filterLePow [Infinite K] {k : ℕ} (D : Data M k) {R : Fin k → ℕ} (hR : ∀ v, D.R v ≤ R v) :
    ∃ D' : Data M k, D'.g = D.g ∧ D'.z = D.z ∧ D'.R = R ∧ ∀ p, D'.saturatedFiltration.fiber p = D.saturatedFiltration.fiber p := by
  have hi : ∀ v, IsIntegerStepWithin (D.z v) (R v) := fun v => ⟨(D.int v).1,
    top_unique ((D.int v).2.1.ge.trans ((D.z v).anti (by simp [hR v]))),
    eq_bot_iff.2 (((D.z v).anti (by simp [hR v])).trans (D.int v).2.2.le)⟩
  refine ⟨⟨D.g, D.det, D.pairwise_point_ne, D.z, R, hi⟩, rfl, rfl, rfl, fun p => ?_⟩
  have e := natAbsIdentity_4 D ⟨D.g, D.det, D.pairwise_point_ne, D.z, R, hi⟩ (Function.Embedding.refl _) 0
    (fun v => ⟨1, (one_smul _ _).symm⟩) (fun v => L2Filtration.ext (funext fun a => by simp))
    (fun w hw => (hw ⟨w, rfl⟩).elim) p 1 one_ne_zero
  rw [one_smul] at e
  rw [e]
  exact L2Filtration.ext (funext fun a => by simp)
theorem AppSubMatrixAppData.appLeStep [Infinite K] (π : AppSubMatrixAppData M N) {k : ℕ} (D : Data M k) (D' : Data N k) (hg : D'.g = D.g)
    (hz : ∀ v a, π.app Unit ((D.z v).step a) ≤ (D'.z v).step a) {p : K × K} (hp : p ≠ 0) (a : ℝ) :
    π.app Unit ((D.saturatedFiltration.fiber p).step a) ≤ (D'.saturatedFiltration.fiber p).step a := by
  obtain ⟨D₁, g₁, z₁, R₁, f₁⟩ := filterLePow D (R := fun v => max (D.R v) (D'.R v)) fun v => le_max_left _ _
  obtain ⟨D₂, g₂, z₂, R₂, f₂⟩ := filterLePow D' (R := fun v => max (D.R v) (D'.R v)) fun v => le_max_right _ _
  have hi : D₂.sectionCoeffCountAt a = D₁.sectionCoeffCountAt a := by simp only [Data.sectionCoeffCountAt, Data.sumR, R₁, R₂]
  rw [← f₁, ← f₂, Data.stepIdentity_4, Data.stepIdentity_4, Data.isSaturatedIdentity _ _ hp, Data.isSaturatedIdentity _ _ hp, hi,
    π.kroneckerMapApplyOneApplyEq]
  exact SubmoduleSystem.Sub.monoIdentity _ (π.appBound_6 (by rw [g₁, g₂, hg]) (R₂.trans R₁.symm)
    (by simp only [z₁, z₂]; exact hz) _ _)

private theorem submoduleSystemSubGt_3 (ι : Type) [Fintype ι] (A : M.Sub Unit) : (piSubspace fun _ : ι => A) = A.pow ι :=
  SubmoduleSystem.Sub.ext fun x => (iffEquivIdentity _ x).trans SubmoduleSystem.Sub.aevalMemSubmodule_3.symm

abbrev sNeMass (A B : M.Sub Unit) (h : B ≤ A) : FiniteMassSubmoduleSystem.{0} K := M.toCompleteMeasuredSubmoduleSystem.sNeMass A B h (FiniteMassSubmoduleSystem.relDistinct _ _)
private theorem submoduleSystemIff_6 {A B : M.Sub Unit} (h : B ≤ A) {ι : Type} [Fintype ι] (S : M.Sub ι)
    (x : ι × Unit → M.W) : x ∈ SubmoduleSystem.submoduleInProof_129 A B (FiniteMassSubmoduleSystem.subInProof_31 h ι S).1 ↔
      (fun i => x (i, ())) ∈ ((S ⊓ piSubspace fun _ => A) ⊔ piSubspace fun _ => B).1 := by
  rw [submoduleSystemSubGt_3, submoduleSystemSubGt_3]
  exact (congrArg (x ∈ ·.1) (MapRelIffMapInfTheory.orderIsoMapSupEq h S)).to_iff.trans MapRelIffMapInfTheory.mvPolynomialIffEven
theorem subgroupEquivEqApp (A B : M.Sub Unit) (h : B ≤ A) : ∃ r : ∀ (ι : Type) [Fintype ι], M.Sub ι →o (sNeMass A B h).Sub ι,
    ∀ ι [Fintype ι] (S : M.Sub ι) (x : ι × Unit → M.W), x ∈ SubmoduleSystem.submoduleInProof_129 A B (r ι S).1 ↔
      (fun i => x (i, ())) ∈ ((S ⊓ piSubspace fun _ => A) ⊔ piSubspace fun _ => B).1 :=
  ⟨fun ι _ => FiniteMassSubmoduleSystem.subInProof_31 h ι, fun _ _ S x => submoduleSystemIff_6 h S x⟩
def finrankBound (A B : M.Sub Unit) (h : B ≤ A) (ι : Type) [Fintype ι] : M.Sub ι →o (sNeMass A B h).Sub ι :=
  (subgroupEquivEqApp A B h).choose ι
theorem isLocalRingIffValuation_2 (A B : M.Sub Unit) (h : B ≤ A) (ι : Type) [Fintype ι] : finrankBound A B h ι = FiniteMassSubmoduleSystem.subInProof_31 h ι :=
  OrderHom.ext _ _ <| funext fun S => CompleteMeasuredSubmoduleSystem.injectiveGtCommute <| SubmoduleSystem.Sub.ext fun x =>
    ((subgroupEquivEqApp A B h).choose_spec ι S x).trans (submoduleSystemIff_6 h S x).symm
theorem finrankBoundIdentity (A B : M.Sub Unit) (h : B ≤ A) {ι : Type} [Fintype ι] (S : M.Sub ι) : FiniteMassSubmoduleSystem.rank (finrankBound A B h ι S) =
    FiniteMassSubmoduleSystem.rank (M := M) (S ⊓ piSubspace fun _ => A) - FiniteMassSubmoduleSystem.rank (M := M) (S ⊓ piSubspace fun _ => B) := by
  rw [isLocalRingIffValuation_2]
  exact (FiniteMassSubmoduleSystem.subIdentity_21 h S).trans (by rw [submoduleSystemSubGt_3, submoduleSystemSubGt_3])
theorem surjectiveFinrankBound (A B : M.Sub Unit) (h : B ≤ A) (ι : Type) [Fintype ι] :
    Function.Surjective (finrankBound A B h ι) :=
  isLocalRingIffValuation_2 A B h ι ▸ FiniteMassSubmoduleSystem.surjectiveInProof_9 h
theorem finrankBoundGt_5 (A B : M.Sub Unit) (h : B ≤ A) (x : M.F) : IsL2Filtration fun a => finrankBound A B h Unit (x.step a) := by
  rw [isLocalRingIffValuation_2]
  exact (FiniteMassSubmoduleSystem.topIdentityBotIdentity h x).stepInProof_4
def constantCoeffMemRange (A B : M.Sub Unit) (h : B ≤ A) (x : M.F) : (sNeMass A B h).F := (finrankBoundGt_5 A B h x).toL2Filtration
theorem stepSubEq (A B : M.Sub Unit) (h : B ≤ A) (x : M.F) : constantCoeffMemRange A B h x = FiniteMassSubmoduleSystem.topIdentityBotIdentity h x :=
  L2Filtration.ext (funext fun a => by rw [constantCoeffMemRange, IsL2Filtration.stepEqApp, isLocalRingIffValuation_2]; rfl)
theorem matrixIdentity_347 (A B : M.Sub Unit) (h : B ≤ A) (x : M.F) :
    (constantCoeffMemRange A B h x).firstMoment = conePairing (L2Filtration.ofLatticeElement A) x - conePairing (L2Filtration.ofLatticeElement B) x := by
  have : Fact (B ≤ A) := ⟨h⟩
  rw [stepSubEq]
  exact (congrArg L2Filtration.firstMoment (MapRelIffMapInfTheory.iccSubIdentity x)).trans
    ((L2Filtration.measurableSndEq _ _ _ _).trans (L2Filtration.finrankBoundEqMatrix B A x))
private theorem distIdentity_135 (A B : M.Sub Unit) [h : Fact (B ≤ A)] (x y : M.F) :
    dist (constantCoeffMemRange A B h.out x) (constantCoeffMemRange A B h.out y) = dist (L2Filtration.finrankBound B A x) (L2Filtration.finrankBound B A y) := by
  rw [stepSubEq, stepSubEq]
  exact (congrArg₂ dist (MapRelIffMapInfTheory.iccSubIdentity x) (MapRelIffMapInfTheory.iccSubIdentity y)).trans
    (L2Filtration.distIdentity_30 _ _ _ (MapRelIffMapInfTheory.iccSub h.out).map_inf _ _)
theorem distBound_96 (A B : M.Sub Unit) (h : B ≤ A) (x y : M.F) :
    dist (constantCoeffMemRange A B h x) (constantCoeffMemRange A B h y) ≤ dist x y := by
  rw [stepSubEq, stepSubEq]
  exact ((FiniteMassSubmoduleSystem.lipschitzWithInProof_7 h).dist_le_mul x y).trans_eq (by simp)
theorem appEqFinrankBound (B : M.Sub Unit) :
    ∃ π : AppSubMatrixAppData M (sNeMass ⊤ B le_top), ∀ ι [Fintype ι], π.app ι = finrankBound ⊤ B le_top ι := by
  have top : ∀ {ι : Type} [Fintype ι] (S : M.Sub ι), S ≤ SubmoduleSystem.Sub.pow ι ⊤ := fun S => by
    rw [SubmoduleSystem.Sub.subEqTop_3]
    exact le_top
  refine ⟨⟨fun ι _ => finrankBound ⊤ B le_top ι, fun S T => ?_, fun t S => ?_, fun {ι} _ _ _ hST => ?_, fun ι _ => ?_⟩,
    fun _ _ => rfl⟩
  · simp only [isLocalRingIffValuation_2]
    exact FiniteMassSubmoduleSystem.injectiveSubAboveIdentityEq _ (top T)
  · simp only [isLocalRingIffValuation_2]
    exact FiniteMassSubmoduleSystem.leAntisymmSubIdentityEq _ t (top S)
  · simp only [finrankBoundIdentity, submoduleSystemSubGt_3, SubmoduleSystem.Sub.subEqTop_3, inf_top_eq]
    linarith [FiniteMassSubmoduleSystem.powLePowLeftSuccLeSuccLe (inf_le_inf_right (SubmoduleSystem.Sub.pow ι B) hST)]
  · simp only [isLocalRingIffValuation_2]
    exact FiniteMassSubmoduleSystem.botIdentity_5 _ ι
theorem subIdentity_56 (A : M.Sub Unit) : ∃ π : AppSubMatrixAppData (sNeMass A ⊥ bot_le) M,
    ∀ ι [Fintype ι] (S : M.Sub ι), π.app ι (finrankBound A ⊥ bot_le ι S) = S ⊓ piSubspace fun _ => A := by
  have subIdentity_47 : ∀ {ι : Type} [Fintype ι] (T : (sNeMass A ⊥ bot_le).Sub ι),
      FiniteMassSubmoduleSystem.rank (MapRelIffMapInfTheory.aevalEqZero_3 (h := bot_le) T) = FiniteMassSubmoduleSystem.rank T := fun T => by
    conv_rhs => rw [← MapRelIffMapInfTheory.tIdentity_5 T]
    refine Eq.symm ((FiniteMassSubmoduleSystem.subIdentity_21 _ _).trans ?_)
    rw [SubmoduleSystem.Sub.subEqBot_8, inf_bot_eq, FiniteMassSubmoduleSystem.rank_bot, sub_zero, inf_eq_left.2 (MapRelIffMapInfTheory.leIffLeLiftIdentityLe T)]
  refine ⟨⟨fun ι _ => ⟨MapRelIffMapInfTheory.aevalEqZero_3 (h := bot_le), fun _ _ => MapRelIffMapInfTheory.valuationLeOne_8.2⟩,
    fun S T => MapRelIffMapInfTheory.aboveIdentity S T, fun t S => ?_, fun _ => ?_, fun ι _ => ?_⟩, fun ι _ S => ?_⟩
  · exact (MapRelIffMapInfTheory.subIdentity_7 t S).trans (by rw [SubmoduleSystem.Sub.subEqBot_8, sup_bot_eq]; rfl)
  · exact (congrArg₂ (· - ·) (subIdentity_47 _) (subIdentity_47 _)).le
  · have e := MapRelIffMapInfTheory.symmApplyEqSubEq (h := (bot_le : (⊥ : M.Sub Unit) ≤ A)) (⊥ : M.Sub ι)
    rwa [FiniteMassSubmoduleSystem.botIdentity_5, bot_inf_eq, SubmoduleSystem.Sub.subEqBot_8, sup_bot_eq] at e
  · rw [isLocalRingIffValuation_2]
    exact (MapRelIffMapInfTheory.symmApplyEqSubEq _).trans (by rw [SubmoduleSystem.Sub.subEqBot_8, sup_bot_eq, submoduleSystemSubGt_3])
theorem subLeDist_21 (x y : M.F) {ε : ℝ} (hε : 0 < ε) : ∃ δ > 0, ∀ O : M.Sub Unit, FiniteMassSubmoduleSystem.rank O ≤ δ →
    dist x y ≤ dist (constantCoeffMemRange ⊤ O le_top x) (constantCoeffMemRange ⊤ O le_top y) + ε := by
  obtain ⟨δ, hδ, h⟩ := IocSubsetIoiSelfVolumeRealIocOfLeTheory.distBound_110 x y hε
  refine ⟨δ, hδ, fun O hO => ?_⟩
  have : Fact (O ≤ ⊤) := ⟨le_top⟩
  rw [distIdentity_135]
  exact h O ((FiniteMassSubmoduleSystem.subCardEq O).trans_le hO)
theorem stepApplyIteEq (A B : M.Sub Unit) (h : B ≤ A) (c : ℝ≥0) (x : M.F) : constantCoeffMemRange A B h (c • x) = c • constantCoeffMemRange A B h x :=
  L2Filtration.ext <| funext fun a => by
    simp only [constantCoeffMemRange, IsL2Filtration.stepEqApp, L2Filtration.arithmeticActionLeftMulMatrix, L2Filtration.zModEqCone]
    split_ifs
    · simp only [L2Filtration.constEqBot]
      split_ifs <;> simp only [isLocalRingIffValuation_2] <;>
        first | exact FiniteMassSubmoduleSystem.topIdentity_6 h Unit | exact FiniteMassSubmoduleSystem.botIdentity_5 h Unit
    · rfl
theorem subLeDist_22 (x y : M.F) {ε : ℝ} (hε : 0 < ε) : ∃ δ > 0, ∀ O : M.Sub Unit, FiniteMassSubmoduleSystem.rank O ≤ δ →
    dist (constantCoeffMemRange ⊤ O le_top (x ⊞₂ y)) (constantCoeffMemRange ⊤ O le_top x ⊞₂ constantCoeffMemRange ⊤ O le_top y) ≤ ε := by
  have hd : 0 < 2 * dist x y + 1 := by positivity
  obtain ⟨δ, hδ, h⟩ := subLeDist_21 x y (div_pos (pow_pos hε 2) hd)
  refine ⟨δ, hδ, fun O hO => (pow_le_pow_iff_left₀ dist_nonneg hε.le two_ne_zero).1 ?_⟩
  have hb := IocSubsetIoiSelfVolumeRealIocOfLeTheory.distBound_111 (distBound_96 ⊤ O le_top) (stepApplyIteEq ⊤ O le_top) x y
  have h1 := h O hO
  have h2 := distBound_96 ⊤ O le_top x y
  have h4 := div_mul_cancel₀ (ε ^ 2) hd.ne'
  nlinarith [mul_le_mul_of_nonneg_right (sub_le_iff_le_add'.2 h1 : _ ≤ ε ^ 2 / _)
    (add_nonneg dist_nonneg dist_nonneg : 0 ≤ dist x y + dist (constantCoeffMemRange ⊤ O le_top x) (constantCoeffMemRange ⊤ O le_top y)),
    div_pos (pow_pos hε 2) hd]

def FilterDistCondition {I : Type} (𝒰 : Ultrafilter I) {M : I → FiniteMassSubmoduleSystem.{0} K} (x : ∀ i, (M i).F) : Prop :=
  ∀ ε > 0, ∃ A, ∀ᶠ i in (𝒰 : Filter I), dist (x i) ((x i).truncate A) ≤ ε
def StepIciData {I : Type} {𝒰 : Ultrafilter I} {M : I → FiniteMassSubmoduleSystem.{0} K} {N : FiniteMassSubmoduleSystem.{0} K} (U : FiniteMassSubmoduleSystem.UltrafilterSubmoduleSystemProduct 𝒰 M N)
    (x : ∀ i, (M i).F) (y : N.F) : Prop :=
  ∀ A : ℝ → (SubmoduleSystem.productSubmodules fun i => (M i).toSubmoduleSystem).Sub Unit,
    (∀ b w, w ∈ (A b).1 ↔ ∀ i, (fun k => w k i) ∈ ((x i).step b).1) →
    ∀ a, y.step a = ⨅ b ∈ Set.Iio a, U.hom.app Unit (A b)
end BinaryForms
end ArithmeticProofFramework
