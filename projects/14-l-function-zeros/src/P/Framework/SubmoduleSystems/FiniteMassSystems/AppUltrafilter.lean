module

public import P.Framework.SubmoduleSystems.MeasuredSystems.FiniteMassSubmoduleSystemSub
public import P.Framework.SubmoduleSystems.MeasuredSystems.UltrafilterSubmoduleSystemProduct
import P.Framework.SubmoduleSystems.MeasuredSystems.SymPartialSups
import P.Framework.SubmoduleSystems.MeasuredSystems.SubForallCongrGt

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
universe u

namespace FiniteMassSubmoduleSystem
variable {R : Type} [CommRing R]
structure UltrafilterSubmoduleSystemProduct {I : Type} (𝒰 : Ultrafilter I) (M : I → FiniteMassSubmoduleSystem.{u} R) (N : FiniteMassSubmoduleSystem.{u} R) where
  hom : (SubmoduleSystem.productSubmodules fun i => (M i).toSubmoduleSystem).Hom N.toSubmoduleSystem
  surj : ∀ ι [Fintype ι], Function.Surjective (hom.app ι)
  hSubGt : ∀ ι [Fintype ι] (S : ∀ i, (M i).Sub ι) (A : (SubmoduleSystem.productSubmodules fun i => (M i).toSubmoduleSystem).Sub ι),
    (∀ x, x ∈ A.1 ↔ ∀ i, (fun k => x k i) ∈ (S i).1) →
      rank (M := N) (hom.app ι A) = ultralimit 𝒰 fun i => rank (S i)
  bdd : ∃ C, ∀ᶠ i in (𝒰 : Filter I), (M i).mass ≤ C

private theorem aIdentity_103 {I ι : Type} {M : I → SubmoduleSystem.{u} R} {S : ∀ i, (M i).Sub ι}
    {A : (SubmoduleSystem.productSubmodules M).Sub ι} (h : ∀ x, x ∈ A.1 ↔ ∀ i, (fun k => x k i) ∈ (S i).1) :
    A = SubmoduleSystem.productSubmodulesSub S :=
  SubmoduleSystem.Sub.ext fun x => by rw [h, SubmoduleSystem.iffSubmoduleMemIInf_2]

theorem existsLimUniv {I : Type} (𝒰 : Ultrafilter I) (M : I → FiniteMassSubmoduleSystem.{u} R) (C : ℝ)
    (h : ∀ᶠ i in (𝒰 : Filter I), (M i).mass ≤ C) : ∃ N, Nonempty (UltrafilterSubmoduleSystemProduct 𝒰 M N) := by
  obtain ⟨N, φ, hφ, hlim⟩ := UltrafilterLeNhdsLimTheory.surjectiveEqRel 𝒰 (fun i => (M i).toMeasuredSubmoduleSystem)
    ⟨fun _ => Set.univ, fun _ => Filter.univ_mem, fun i _ => (M i).complete⟩
  have hfin : N.rel (⊤ : N.toSubmoduleSystem.Sub Unit) ⊥ ≠ ∞ := by
    have key := hlim Unit ⊤ ⊥
    rw [SubmoduleSystem.subEqTop_8, SubmoduleSystem.subEqBot_11, SubmoduleSystem.Hom.appEqTop, SubmoduleSystem.Hom.appEqBot] at key
    refine ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := C)) (le_of_tendsto key ?_)
    exact h.mono fun i hi =>
      (ENNReal.ofReal_toReal (M i).fin).symm.le.trans (ENNReal.ofReal_le_ofReal hi)
  let N' : FiniteMassSubmoduleSystem.{u} R := ⟨N, hfin⟩
  refine ⟨N', ⟨{ hom := φ, surj := hφ, hSubGt := fun ι _ S A hA => ?_, bdd := ⟨C, h⟩ }⟩⟩
  have key := hlim ι S ⊥
  rw [SubmoduleSystem.subEqBot_11, SubmoduleSystem.Hom.appEqBot, ← aIdentity_103 hA] at key
  exact (subEqZeroAbsNonposIffGt ((ENNReal.tendsto_toReal (relDistinct (M := N') _ _)).comp key)).symm

theorem subGt {I : Type} (𝒰 : Ultrafilter I) (M : I → FiniteMassSubmoduleSystem.{u} R) (C : ℝ)
    (h : ∀ i, (M i).mass ≤ C) :
    ∃ N, Nonempty (UltrafilterSubmoduleSystemProduct 𝒰 M N) :=
  existsLimUniv 𝒰 M C (Filter.Eventually.of_forall h)

theorem surjectiveGtRel {I : Type} (𝒰 : Ultrafilter I) (M : I → MeasuredSubmoduleSystem.{u} R)
    (hc : ∃ s : ℕ → Set I, (∀ n, s n ∈ 𝒰) ∧ ⋂ n, s n = ∅) :
    ∃ (N : CompleteMeasuredSubmoduleSystem.{u} R) (φ : (SubmoduleSystem.productSubmodules fun i => (M i).toSubmoduleSystem).Hom N.toSubmoduleSystem),
      (∀ ι [Fintype ι], Function.Surjective (φ.app ι)) ∧
      ∀ ι [Fintype ι] (S T : ∀ i, (M i).toSubmoduleSystem.Sub ι), Tendsto (fun i => (M i).rel (S i) (T i)) 𝒰
        (𝓝 (N.rel (φ.app ι (SubmoduleSystem.productSubmodulesSub S)) (φ.app ι (SubmoduleSystem.productSubmodulesSub T)))) := by
  obtain ⟨s, hs, he⟩ := hc
  exact UltrafilterLeNhdsLimTheory.surjectiveEqRel 𝒰 M
    ⟨s, hs, fun i hi => by simpa [he] using Set.mem_iInter.2 hi⟩

theorem tendstoIff_2 {I : Type} (𝒰 : Ultrafilter I) (M : I → MeasuredSubmoduleSystem.{u} R)
    (hc : ∃ s : ℕ → Set I, (∀ n, s n ∈ 𝒰) ∧ ⋂ n, s n = ∅) :
    ∃ (N : CompleteMeasuredSubmoduleSystem.{u} R) (φ : (SubmoduleSystem.productSubmodules fun i => (M i).toSubmoduleSystem).Hom N.toSubmoduleSystem),
      (∀ ι [Fintype ι], Function.Surjective (φ.app ι)) ∧
      ∀ ι [Fintype ι] (S T : ∀ i, (M i).toSubmoduleSystem.Sub ι) (A B : (SubmoduleSystem.productSubmodules fun i => (M i).toSubmoduleSystem).Sub ι),
        (∀ x, x ∈ A.1 ↔ ∀ i, (fun k => x k i) ∈ (S i).1) →
        (∀ x, x ∈ B.1 ↔ ∀ i, (fun k => x k i) ∈ (T i).1) →
        Tendsto (fun i => (M i).rel (S i) (T i)) 𝒰 (𝓝 (N.rel (φ.app ι A) (φ.app ι B))) := by
  obtain ⟨N, φ, hφ, hlim⟩ := surjectiveGtRel 𝒰 M hc
  exact ⟨N, φ, hφ, fun ι _ S T A B hA hB => aIdentity_103 hA ▸ aIdentity_103 hB ▸ hlim ι S T⟩

namespace UltrafilterSubmoduleSystemProduct
variable {I : Type} {𝒰 : Ultrafilter I} {M : I → FiniteMassSubmoduleSystem.{u} R} {N : FiniteMassSubmoduleSystem.{u} R} (U : UltrafilterSubmoduleSystemProduct 𝒰 M N)
  {ι κ : Type} [Fintype ι] [Fintype κ]
def idealInclusion (S : ∀ i, (M i).Sub ι) : N.Sub ι := U.hom.app ι (SubmoduleSystem.productSubmodulesSub S)
theorem idealInclusionIdentity_3 (S : ∀ i, (M i).Sub ι) : rank (U.idealInclusion S) = ultralimit 𝒰 fun i => rank (S i) :=
  U.hSubGt ι S _ fun _ => SubmoduleSystem.iffSubmoduleMemIInf_2
theorem surjectiveComap : Function.Surjective (U.idealInclusion : (∀ i, (M i).Sub ι) → N.Sub ι) := by
  intro B
  obtain ⟨A, rfl⟩ := U.surj ι B
  exact ⟨SubmoduleSystem.subInProof_52 A, by rw [idealInclusion, SubmoduleSystem.aIdentity_11]⟩
theorem idealInclusionIdentity_2 (S T : ∀ i, (M i).Sub ι) : U.idealInclusion (S ⊓ T) = U.idealInclusion S ⊓ U.idealInclusion T := by
  rw [idealInclusion, SubmoduleSystem.mapInfSubEq, SubmoduleSystem.Hom.appIdentity]; rfl
theorem idealInclusionIdentity (S T : ∀ i, (M i).Sub ι) : U.idealInclusion (S ⊔ T) = U.idealInclusion S ⊔ U.idealInclusion T := by
  rw [idealInclusion, SubmoduleSystem.mapSupSubEq, SubmoduleSystem.Hom.appIdentity_3]; rfl
theorem idealInclusionEqTop : U.idealInclusion (⊤ : ∀ i, (M i).Sub ι) = ⊤ := by
  rw [idealInclusion, SubmoduleSystem.subEqTop_8, SubmoduleSystem.Hom.appEqTop]
theorem clsEqBot : U.idealInclusion (⊥ : ∀ i, (M i).Sub ι) = ⊥ := by
  rw [idealInclusion, SubmoduleSystem.subEqBot_11, SubmoduleSystem.Hom.appEqBot]
theorem idealInclusionIdentity_4 (t : Matrix κ ι R) (S : ∀ i, (M i).Sub ι) :
    U.idealInclusion (fun i => (S i).map t) = (U.idealInclusion S).map t := by
  rw [idealInclusion, idealInclusion, SubmoduleSystem.subTheoreGt, U.hom.app_map]
theorem idealInclusionIdentity_6 (t : Matrix κ ι R) (S : ∀ i, (M i).Sub κ) :
    U.idealInclusion (fun i => (S i).comap t) = (U.idealInclusion S).comap t := by
  rw [idealInclusion, idealInclusion, SubmoduleSystem.comapSubmoduleIdentity_9, U.hom.app_comap]
theorem idealInclusionIdentity_12 (S : ∀ i, (M i).Sub ι) (T : ∀ i, (M i).Sub κ) :
    U.idealInclusion (fun i => (S i).directSum (T i)) = (U.idealInclusion S).directSum (U.idealInclusion T) := by
  rw [idealInclusion, idealInclusion, idealInclusion, ← SubmoduleSystem.Hom.appIdentity_9]
  exact congrArg _ (SubmoduleSystem.Sub.ext fun x => by simp only [SubmoduleSystem.iffSubmoduleMemIInf_2, SubmoduleSystem.Sub.directSumSubmodulesIffInl, forall_and])
theorem idealInclusionIdentity_9 (S : ∀ i, (M i).Sub Unit) : U.idealInclusion (fun i => (S i).pow ι) = (U.idealInclusion S).pow ι := by
  rw [idealInclusion, idealInclusion, UltrafilterLeNhdsLimTheory.subForallCongrGt, SubmoduleSystem.Hom.appIdentity_11]
include U in
theorem filterLeC_3 (ι : Type) [Fintype ι] :
    ∃ C, ∀ᶠ i in (𝒰 : Filter I), ArithmeticProofFramework.totalRank ((M i).Sub ι) ≤ C := by
  obtain ⟨C, hC⟩ := U.bdd
  exact ⟨Fintype.card ι * C, hC.mono fun i hi => by rw [subEqCard_3]; gcongr⟩
def subInProof_35 (ι : Type) [Fintype ι] : CompleteRankLattice.UltrafilterSubmoduleSystemProduct 𝒰 (fun i => (M i).Sub ι) (N.Sub ι) where
  cls := { toFun := U.idealInclusion, map_sup' := U.idealInclusionIdentity, map_inf' := U.idealInclusionIdentity_2 }
  surj := U.surjectiveComap
  hClsEqTendstoGt := fun a => (subCardEq _).trans (U.idealInclusionIdentity_3 a)
  bdd := U.filterLeC_3 ι
@[simp] theorem clsEqIdealInclusion (S : ∀ i, (M i).Sub ι) : (U.subInProof_35 ι).cls S = U.idealInclusion S := rfl
theorem monotoneIdealInclusion : Monotone (U.idealInclusion (ι := ι)) :=
  fun _ _ h => OrderHomClass.mono (U.hom.app ι) (SubmoduleSystem.iffSubIffSub.2 h)
theorem clsIdentity {S T : ∀ i, (M i).Sub ι} (h : ∀ᶠ i in (𝒰 : Filter I), S i = T i) :
    U.idealInclusion S = U.idealInclusion T :=
  (U.subInProof_35 ι).clsIdentity h
include U in
theorem tendstoGtLam_4 : Tendsto (fun i => (M i).mass) 𝒰 (𝓝 N.mass) := by
  simpa only [matrixEqRange] using (U.subInProof_35 Unit).tendstoGtLam_4
end UltrafilterSubmoduleSystemProduct
end FiniteMassSubmoduleSystem

end ArithmeticProofFramework
