module
public import P.IntegralSubmoduleSystems.PrimeIdealComponents.ClosedEq
import P.Framework.ArakelovDegreeBounds.FiltrationHeights.BoundedDegree
import P.Framework.ArakelovDegreeBounds.FiltrationHeights.RelLeENNReal2
import P.Framework.GaussianModels.StepRankIntegrals.RangeGtRel
import P.Framework.SubmoduleSystems.MeasuredSystems.RelIdentity

@[expose] public section

open Filter Topology
open scoped NNReal ENNReal

noncomputable section

namespace ArtinLSeries.PlaceApproximation.InfMemInfLeInfLeftTheory

open ArithmeticProofFramework ArtinLSeries.PlaceApproximation ArtinLSeries.PlaceApproximation.ClosedImpl

variable {T : ClosedSubmoduleSystem} {Λ : T.Sub Unit} {ι : Type} [Fintype ι]

theorem subIdentity_135 (h : ElimInrCondition T Λ) {E : ℝ} (hE : 0 ≤ E) (hb : T.BoundedDegreeImpl Λ E) {S : T.Sub ι}
    (hS : T.IsPure S) {n : T.Sub Unit} (hn : n ∈ T.L Unit) :
    (T.isTranscendenceBasisInProof Λ h).limUnderAtTop_2 (Λ.pow ι ⊓ T.scale (-E) S) n = T.limUnderAtTop_2 S n - T.limUnderAtTop_2 S Λ := by
  set X := Λ.pow ι ⊓ T.scale (-E) S
  have hSC : S ∈ T.C ι := hS.1
  have hXC : X ∈ T.C ι :=
    (T.C ι).inf_mem (ArithmeticProofFramework.ClosedSubmoduleSystem.comapLinearMap (T.L_le_C Unit h.1)) (T.scale_mem_C (-E) S hSC)
  have hXLeMax : X ≤ T.scale (-E) S := inf_le_right
  have hByIdentity_750 : T.scale E S ≤ X := by
    refine le_inf ?_ (ArithmeticProofFramework.ClosedSubmoduleSystem.subAddCancelSubNonnegLe (by linarith) hSC)
    calc T.scale E S = S ⊓ T.scale E (T.o.pow ι) := (hS.2.2 E hE).symm
      _ ≤ T.scale E (T.o.pow ι) := inf_le_right
      _ = (T.scale E T.o).pow ι := ArithmeticProofFramework.ClosedSubmoduleSystem.univIdentitySupIdentityEq E (T.L_le_C Unit ZeroNeTopSupMemTheory.submoduleSystemSubMem_2)
      _ ≤ Λ.pow ι := ArithmeticProofFramework.SubmoduleSystem.Sub.spanBound_2 hb.1
  have hlowImpl : ∀ φ : ℝ, T.scale (-(φ + -E)) S ≤ T.scale (-φ) X := fun φ => by
    have := (ArithmeticProofFramework.ClosedSubmoduleSystem.monotoneInProof (-φ) (T.scale_mem_C E S hSC) hXC).2 hByIdentity_750
    rwa [← ArithmeticProofFramework.ClosedSubmoduleSystem.singleEqMul _ _ hSC, show -φ + E = -(φ + -E) by ring] at this
  have hupImpl : ∀ φ : ℝ, T.scale (-φ) X ≤ T.scale (-(φ + E)) S := fun φ => by
    have := (ArithmeticProofFramework.ClosedSubmoduleSystem.monotoneInProof (-φ) hXC (T.scale_mem_C (-E) S hSC)).2 hXLeMax
    rwa [← ArithmeticProofFramework.ClosedSubmoduleSystem.singleEqMul _ _ hSC, show -φ + -E = -(φ + E) by ring] at this
  have hRelDistinct_2 : ∀ ψ : ℝ, T.rel (n.pow ι ⊓ T.scale (-ψ) S) S ≠ ∞ := fun ψ =>
    ZeroNeTopSupMemTheory.relDistinct_8 hS inf_le_right
  have hRelDistinct_3 : ∀ ψ : ℝ, T.rel S (n.pow ι ⊓ T.scale (-ψ) S) ≠ ∞ := fun ψ =>
    ZeroNeTopSupMemTheory.relDistinct_9 hS hn (-ψ)
  have hRelNeRelDistinct_2 : T.rel X S ≠ ∞ := ZeroNeTopSupMemTheory.relDistinct_8 hS hXLeMax
  have hRelNeRelDistinct : T.rel S X ≠ ∞ := ZeroNeTopSupMemTheory.relDistinct_9 hS h.1 (-E)
  have key : ∀ ψ : ℝ, T.comapDistinct (n.pow ι ⊓ T.scale (-ψ) S) X =
      T.comapDistinct (n.pow ι ⊓ T.scale (-ψ) S) S + T.comapDistinct S X := fun ψ =>
    ArithmeticProofFramework.ClosedSubmoduleSystem.comapDistinctIdentity_2 (hRelDistinct_2 ψ) (hRelDistinct_3 ψ) hRelNeRelDistinct hRelNeRelDistinct_2
  have lo : ∀ φ : ℝ, T.comapDistinct (n.pow ι ⊓ T.scale (-(φ + -E)) S) X ≤ T.comapDistinct (n.pow ι ⊓ T.scale (-φ) X) X :=
    fun φ => ZeroNeTopSupMemTheory.comapDistinctBound_2 (inf_le_inf_left _ (hlowImpl φ))
      (ZeroNeTopSupMemTheory.relDistinct_10 hRelNeRelDistinct_2 (hRelDistinct_3 _))
      (ne_top_of_le_ne_top (ZeroNeTopSupMemTheory.relDistinct_10 (hRelDistinct_2 (φ + E)) hRelNeRelDistinct)
        (RelAddEdistTheory.relBound_3 _ (inf_le_inf_left _ (hupImpl φ)) X))
  have hi : ∀ φ : ℝ, T.comapDistinct (n.pow ι ⊓ T.scale (-φ) X) X ≤ T.comapDistinct (n.pow ι ⊓ T.scale (-(φ + E)) S) X :=
    fun φ => ZeroNeTopSupMemTheory.comapDistinctBound_2 (inf_le_inf_left _ (hupImpl φ))
      (ne_top_of_le_ne_top (ZeroNeTopSupMemTheory.relDistinct_10 hRelNeRelDistinct_2 (hRelDistinct_3 (φ + -E)))
        (RelAddEdistTheory.relBound _ X (inf_le_inf_left _ (hlowImpl φ))))
      (ZeroNeTopSupMemTheory.relDistinct_10 (hRelDistinct_2 _) hRelNeRelDistinct)
  have hΛ : T.limUnderAtTop_2 S Λ = T.comapDistinct X S := ArithmeticProofFramework.ClosedSubmoduleSystem.comapDistinctIdentity hS h.1 hb.2
  have hPowerSeries : T.comapDistinct S X = -T.comapDistinct X S := by
    rw [ArithmeticProofFramework.ClosedSubmoduleSystem.comapDistinct, ArithmeticProofFramework.ClosedSubmoduleSystem.comapDistinct]; ring
  have tb := ArithmeticProofFramework.ClosedSubmoduleSystem.tendstoGtComapDistinct hS hn
  have shift : ∀ c : ℝ, Tendsto (fun φ : ℝ => T.comapDistinct (n.pow ι ⊓ T.scale (-(φ + c)) S) X) atTop
      (𝓝 (T.limUnderAtTop_2 S n - T.limUnderAtTop_2 S Λ)) := fun c => by
    have h1 : Tendsto (fun φ : ℝ => φ + c) atTop atTop := tendsto_atTop_add_const_right _ c tendsto_id
    have h2 := (tb.comp h1).add_const (T.comapDistinct S X)
    rw [hPowerSeries, ← hΛ, ← sub_eq_add_neg] at h2
    refine h2.congr fun φ => ?_
    simp only [Function.comp_apply]
    rw [key (φ + c), hPowerSeries, hΛ]
  have tX := tendsto_of_tendsto_of_tendsto_of_le_of_le (shift (-E)) (shift E) lo hi
  have spanInsert := ArithmeticProofFramework.ClosedSubmoduleSystem.tendstoGtComapDistinct (T := T.isTranscendenceBasisInProof Λ h) (closedEq h hE hb hS).1 hn
  exact tendsto_nhds_unique spanInsert tX

end ArtinLSeries.PlaceApproximation.InfMemInfLeInfLeftTheory
