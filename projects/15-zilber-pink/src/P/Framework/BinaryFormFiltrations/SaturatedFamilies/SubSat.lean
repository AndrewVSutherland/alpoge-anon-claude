module
public import P.Framework.BinaryFormFiltrations.SaturatedFamilies.OtherEqOfForallGeIff
public import P.Framework.BinaryFormFiltrations.SaturatedFamilies.SubIsCompl
import P.Framework.BinaryFormFiltrations.SaturatedFamilies.DirectedE

@[expose] public section

open Polynomial
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
open RadialMetricAction
namespace BinaryForms
namespace SubSatTheory
open SubmoduleSystem SubmoduleSystem.Sub
variable {K : Type} [Field K] {M N : FiniteMassSubmoduleSystem.{0} K} {k k' : ℕ}

private theorem iffSubLe {f : M.toSubmoduleSystem.subalgebraEnd} {J : Type} [Fintype J] {A B : J → M.Sub Unit}
    (h : ∀ j, (A j).subInProof_3 f ≤ B j) : (piSubspace A).subInProof_3 f ≤ piSubspace B :=
  iffSub_2.2 fun x hx =>
    (iffEquivIdentity _ _).2 fun j => iffSub_2.1 (h j) (fun _ => x j) ((iffEquivIdentity _ _).1 hx j)

private theorem appIdentity_25 {φ : M.toSubmoduleSystem.Hom N.toSubmoduleSystem} (hφ : FiniteMassSubmoduleSystem.SubAppCondition φ) {J : Type} [Fintype J] (A : J → M.Sub Unit) :
    φ.app J (piSubspace A) = piSubspace fun j => φ.app Unit (A j) := by
  unfold piSubspace; rw [hφ.appIdentity_17]; exact iInf_congr fun j => φ.app_comap _ _

theorem nodeLabEq {D : Data M k} {D' : Data M k'} {e : Fin k ↪ Fin k'} {q : Fin k → ℤ}
    (hg : ∀ v, ∃ c : K, D'.g (e v) 0 = c • D.g v 0) (hz : ∀ v, D'.z (e v) = (D.z v).shift (q v))
    (h0 : ∀ w ∉ Set.range e, D'.z w = 0) (hR : ∀ v, (D'.R (e v) : ℤ) = D.R v + q v)
    (hR0Impl : ∀ w ∉ Set.range e, D'.R w = 0) (n : ℕ) : D'.sections n = D.sections n := by
  have hvImpl : ∀ v, freeAlgebraLePow (D'.g (e v)) (lab D' (e v)) n = freeAlgebraLePow (D.g v) (lab D v) n := fun v => by
    obtain ⟨c, hc⟩ := hg v
    have hl : lab D' (e v) = lab D v := funext fun j => by
      have : (D'.R (e v) : ℝ) = D.R v + q v := by exact_mod_cast hR v
      simp only [lab, hz, L2Filtration.natAbsEqStep, this]; congr 1; ring
    rw [hgMatrixEq_2 (D.det v) (D'.det _) hc (monotoneLab D' _), hl]
  ext x
  simp only [arithmeticActionIff_2]
  refine ⟨fun h v => hvImpl v ▸ h (e v), fun h w => ?_⟩
  by_cases hw : w ∈ Set.range e
  · obtain ⟨v, rfl⟩ := hw
    exact (hvImpl v).symm ▸ h v
  · rw [topIdentity_24 (D'.det w) fun j => by simp [lab, h0 w hw, hR0Impl w hw, L2Filtration.stepEqBot]]
    trivial

theorem matrixIdentity_813 {D D' : Data M k} (γ : GL (Fin 2) K) (hg : ∀ v, D'.g v = D.g v * γ) (hz : D'.z = D.z)
    (hR : D'.R = D.R) (n : ℕ) : D'.sections n = (D.sections n).map (symPowMatrix (γ : Matrix (Fin 2) (Fin 2) K) n) := by
  simp only [Data.sections, hg, hz, hR, matrixIdentity_16, ← Sub.hIdentity, ValCastSuccValSuccTheory.matrixEqComapSubmodule_2 γ,
      FiniteMassSubmoduleSystem.comap_iInfImpl]

theorem appIdentity_35 {φ : M.toSubmoduleSystem.Hom N.toSubmoduleSystem} (hφ : FiniteMassSubmoduleSystem.SubAppCondition φ) {D : Data M k} {D' : Data N k} (hg : D'.g = D.g)
    (hz : ∀ v a, (D'.z v).step a = φ.app Unit ((D.z v).step a)) (hR : D'.R = D.R) (e e' : ℕ) :
    D'.saturatedHullFamily e e' = φ.app _ (D.saturatedHullFamily e e') := by
  have hG : ∀ n, D'.sections n = φ.app _ (D.sections n) := fun n => by
    simp only [Data.sections, hφ.appIdentity_17, φ.app_map, appIdentity_25 hφ, hz, hg, hR]
  have hCardLeR : D'.sumR = D.sumR := by simp only [Data.sumR, hR]
  have hl : D'.vanishingPoly = D.vanishingPoly := by simp only [Data.vanishingPoly, hg, hR]
  simp only [Data.saturatedHullFamily]
  rw [hCardLeR, hl]
  simp only [Data.generatedSections, hG, φ.app_comap, hφ.appIdentity_7, φ.app_map]

theorem labLe {f : M.toSubmoduleSystem.subalgebraEnd} {D D' : Data M k} (hg : D'.g = D.g) (hR : D'.R = D.R)
    (hz : ∀ v a, ((D.z v).step a).subInProof_3 f ≤ (D'.z v).step a) (n : ℕ) : (D.sections n).subInProof_3 f ≤ D'.sections n := by
  simp only [Data.sections, hg, hR]
  exact le_iInf fun v => (Sub.monotoneLLe f (iInf_le _ v)).trans <| by
    rw [subtypeSubmoduleEq]; exact monoIdentity _ (iffSubLe fun j => hz v _)

def subSat (f : M.toSubmoduleSystem.subalgebraEnd) (𝔟 : SaturatedFamily M) : SaturatedFamily M :=
  ⟨fun e => (𝔟.b e).subInProof_18 f, fun α β e h => Sub.ext fun x => by
    show (fun i => f.1 (arithmeticAction _ (linearMulMatrix α β e) x i)) ∈ (𝔟.b (e + 1)).1 ↔ (fun i => f.1 (x i)) ∈ (𝔟.b e).1
    rw [← arithmeticActionIdentity_32, ← 𝔟.sat α β e h]; rfl⟩

theorem iSupMonoTransLeLe {f : M.toSubmoduleSystem.subalgebraEnd} {𝔟 limInProof_3 : SaturatedFamily M} (h : ∀ e, (𝔟.b e).subInProof_3 f ≤ limInProof_3.b e) (p : K × K) :
    (𝔟.fiber p).subInProof_3 f ≤ limInProof_3.fiber p := by
  simp only [SaturatedFamily.fiber, FiniteMassSubmoduleSystem.subIdentity_11]
  exact iSup_mono fun e => (subtypeSubmoduleEq f _ _).trans_le (monoIdentity _ (h e))

theorem algebraMapIff_31 (γ : GL (Fin 2) K) {𝔟 limInProof_3 : SaturatedFamily M} : 𝔟.algebraMapInProof_7 γ ≤ limInProof_3 ↔ 𝔟 ≤ limInProof_3.algebraMapInProof_7 γ⁻¹ := by
  rw [SaturatedFamily.iffIffConst, SaturatedFamily.iffIffConst]
  refine forall_congr' fun e => ?_
  change (𝔟.b e).map _ ≤ _ ↔ _ ≤ (limInProof_3.b e).map _
  rw [comapSubmoduleIff, ValCastSuccValSuccTheory.matrixEqComapSubmodule_2 γ⁻¹, inv_inv]

variable [Infinite K]

theorem stepIdentity_39 {D : Data M k} {D' : Data M k'} {q : ℤ} (hG : ∀ n, D'.sections n = D.sections n)
    (hR : (D'.sumR : ℤ) = D.sumR + q) (a : ℝ) : D'.saturatedFiltration.step (a + q) = D.saturatedFiltration.step a := by
  show D'.saturatedHull (D'.sectionCoeffCountAt (a + q)) = D.saturatedHull (D.sectionCoeffCountAt a)
  have : D'.sectionCoeffCountAt (a + q) = D.sectionCoeffCountAt a := by
    simp only [Data.sectionCoeffCountAt, Int.ceil_add_intCast, hR]; congr 1; ring
  rw [this]; exact eqOfForallGeIffEq (hG _)

theorem algebraMapIdentity_98 {D D' : Data M k} (γ : GL (Fin 2) K) (hg : ∀ v, D'.g v = D.g v * γ) (hz : D'.z = D.z)
    (hR : D'.R = D.R) (e : ℕ) : D'.saturatedHull e = (D.saturatedHull e).algebraMapInProof_7 γ := by
  refine le_antisymm (iffLeRfl.2 ?_) ((algebraMapIff_31 γ).2 (iffLeRfl.2 ?_))
  · rw [matrixIdentity_813 γ hg hz hR]; exact monoIdentity _ (D.leRflMonotoneLe le_rfl)
  · rw [matrixIdentity_813 (D := D') (D' := D) γ⁻¹ (fun v => by rw [hg, mul_assoc, Units.mul_inv,
      mul_one]) hz.symm hR.symm]
    exact monoIdentity _ (D'.leRflMonotoneLe le_rfl)

theorem lLeSubSatLe {f : M.toSubmoduleSystem.subalgebraEnd} {D D' : Data M k} (hg : D'.g = D.g) (hR : D'.R = D.R)
    (hz : ∀ v a, ((D.z v).step a).subInProof_3 f ≤ (D'.z v).step a) (e e' : ℕ) :
    (D.saturatedHullFamily e e').subInProof_3 f ≤ D'.saturatedHullFamily e e' := by
  have h : D.saturatedHull e ≤ subSat f (D'.saturatedHull e) :=
    iffLeRfl.2 ((galoisConnectionSub f _ _).1 ((labLe hg hR hz e).trans (D'.leRflMonotoneLe le_rfl)))
  exact (galoisConnectionSub f _ _).2 (SaturatedFamily.iffIffConst.1 h e')

theorem stepBoundInProof_27 {f : M.toSubmoduleSystem.subalgebraEnd} {D D' : Data M k} (hg : D'.g = D.g)
    (hz : ∀ v a, ((D.z v).step a).subInProof_3 f ≤ (D'.z v).step a) (a : ℝ) (e : ℕ) :
    ((D.saturatedFiltration.step a).b e).subInProof_3 f ≤ (D'.saturatedFiltration.step a).b e := by
  obtain ⟨R, h, h'⟩ := existsMaxInt D D'
  rw [← dataEqStep D R h, ← dataEqStep D' R h']
  exact lLeSubSatLe (D := dataInProof_4 D R h) (D' := dataInProof_4 D' R h') hg rfl hz _ e

end SubSatTheory
end BinaryForms
end ArithmeticProofFramework
