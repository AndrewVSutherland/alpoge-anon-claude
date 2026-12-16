module
public import P.IntegralSubmoduleSystems.PrimeIdealComponents.IsTranscendenceBasis
import P.Framework.GaussianModels.StepRankIntegrals.RangeGtRel
import P.Framework.GaussianModels.StepRankIntegrals.DirectSumSubmodules
import P.Framework.SubmoduleSystems.MeasuredSystems.RelIdentity

@[expose] public section

open Filter Topology
open scoped NNReal ENNReal

noncomputable section

namespace ArtinLSeries.PlaceApproximation.InfMemInfLeInfLeftTheory

open ArithmeticProofFramework ArtinLSeries.PlaceApproximation

variable {T : ClosedSubmoduleSystem} {ι : Type} [Fintype ι]

namespace HpureHABTheory

theorem closedNIdentityMem_2 : T.o ∈ T.C Unit := by
  have h := T.L_le_C Unit (T.pow_mem Unit)
  rwa [ArithmeticProofFramework.ClosedSubmoduleSystem.nIdentity] at h

theorem addBound_727 {Λ : T.Sub Unit} (hΛ : Λ ∈ T.C Unit) {E : ℝ} (hb : T.BoundedDegreeImpl Λ E) (a : ℝ) :
    T.scale (a + E) (T.o.pow ι) ≤ T.scale a (Λ.pow ι) := by
  have hZeroNeTop : T.o.pow ι ∈ T.C ι := T.L_le_C ι (T.pow_mem ι)
  have hClosedIdentity_2 : Λ.pow ι ∈ T.C ι := ArithmeticProofFramework.ClosedSubmoduleSystem.comapLinearMap hΛ
  rw [ArithmeticProofFramework.ClosedSubmoduleSystem.singleEqMul a E hZeroNeTop]
  refine (ArithmeticProofFramework.ClosedSubmoduleSystem.monotoneInProof a (T.scale_mem_C E _ hZeroNeTop) hClosedIdentity_2).mpr ?_
  rw [ArithmeticProofFramework.ClosedSubmoduleSystem.univIdentitySupIdentityEq E closedNIdentityMem_2]
  exact ArithmeticProofFramework.SubmoduleSystem.Sub.spanBound_2 hb.1

theorem addBound_544 {Λ : T.Sub Unit} (hΛ : Λ ∈ T.C Unit) {E : ℝ} (hb : T.BoundedDegreeImpl Λ E) (a : ℝ) :
    T.scale a (Λ.pow ι) ≤ T.scale (a + -E) (T.o.pow ι) := by
  have hZeroNeTop : T.o.pow ι ∈ T.C ι := T.L_le_C ι (T.pow_mem ι)
  have hClosedIdentity_2 : Λ.pow ι ∈ T.C ι := ArithmeticProofFramework.ClosedSubmoduleSystem.comapLinearMap hΛ
  rw [ArithmeticProofFramework.ClosedSubmoduleSystem.singleEqMul a (-E) hZeroNeTop]
  refine (ArithmeticProofFramework.ClosedSubmoduleSystem.monotoneInProof a hClosedIdentity_2 (T.scale_mem_C (-E) _ hZeroNeTop)).mpr ?_
  rw [ArithmeticProofFramework.ClosedSubmoduleSystem.univIdentitySupIdentityEq (-E) closedNIdentityMem_2]
  exact ArithmeticProofFramework.SubmoduleSystem.Sub.spanBound_2 hb.2

theorem relIdentity_106 {A B : T.Sub ι} (hA : A ∈ T.C ι) (hB : B ∈ T.C ι) {c : ℝ} (hc : 0 ≤ c)
    (hBA : B ≤ A) (hAB : T.scale c A ≤ B) (hfA : T.rel A (T.scale c A) ≠ ∞) (hfB : T.rel B (T.scale c B) ≠ ∞) :
    (T.rel B (T.scale c B)).toReal = (T.rel A (T.scale c A)).toReal := by
  have hClosedIdentity_8 : T.scale c B ≤ T.scale c A := (ArithmeticProofFramework.ClosedSubmoduleSystem.monotoneInProof c hB hA).mpr hBA
  have hBle : T.scale c B ≤ B := T.scale_le c hc B hB
  have hAle : T.scale c A ≤ A := T.scale_le c hc A hA
  have hAB' : T.rel A B ≠ ∞ := ne_top_of_le_ne_top hfA (RelAddEdistTheory.relBound _ A hAB)
  have z1Impl : T.rel B A = 0 := T.rel_eq_zero_of_le hBA
  have z2Impl : T.rel (T.scale c B) B = 0 := T.rel_eq_zero_of_le hBle
  have powMemAddSubmonoid : T.rel (T.scale c A) A = 0 := T.rel_eq_zero_of_le hAle
  have finCasesExacts : T.rel (T.scale c B) (T.scale c A) = 0 := T.rel_eq_zero_of_le hClosedIdentity_8
  have r1 : T.rel (T.scale c A) (T.scale c B) = T.rel A B := ArithmeticProofFramework.ClosedSubmoduleSystem.relEqENNReal c hA hB
  have e1 := ArithmeticProofFramework.ClosedSubmoduleSystem.comapDistinctIdentity_2 (S := A) (S' := B) (U := T.scale c B) hAB' (by rw [z1Impl]; exact ENNReal.zero_ne_top)
    hfB (by rw [z2Impl]; exact ENNReal.zero_ne_top)
  have e2 := ArithmeticProofFramework.ClosedSubmoduleSystem.comapDistinctIdentity_2 (S := A) (S' := T.scale c A) (U := T.scale c B) hfA
    (by rw [powMemAddSubmonoid]; exact ENNReal.zero_ne_top) (by rw [r1]; exact hAB') (by rw [finCasesExacts]; exact ENNReal.zero_ne_top)
  simp only [ArithmeticProofFramework.ClosedSubmoduleSystem.comapDistinct, z1Impl, z2Impl, powMemAddSubmonoid, finCasesExacts, r1, ENNReal.toReal_zero, sub_zero] at e1 e2
  linarith

end HpureHABTheory

open HpureHABTheory

variable {Λ : T.Sub Unit}

theorem closedEq (h : ElimInrCondition T Λ) {E : ℝ} (hE : 0 ≤ E) (hb : T.BoundedDegreeImpl Λ E) {S : T.Sub ι}
    (hS : T.IsPure S) :
    (T.isTranscendenceBasisInProof Λ h).IsPure (Λ.pow ι ⊓ T.scale (-E) S) ∧ (T.isTranscendenceBasisInProof Λ h).localRank (Λ.pow ι ⊓ T.scale (-E) S) = T.localRank S := by
  obtain ⟨hSC, hSo, hSt⟩ := hS
  have hPrimrecSuccIdentity_3 : T.o.pow ι ∈ T.C ι := T.L_le_C ι (T.pow_mem ι)
  have hCardEqRpowLeRpowOfExponentLe : Λ ∈ T.C Unit := T.L_le_C Unit h.1
  have hQ : Λ.pow ι ∈ T.C ι := ArithmeticProofFramework.ClosedSubmoduleSystem.comapLinearMap hCardEqRpowLeRpowOfExponentLe
  have hZImpl : T.scale (-E) S ∈ T.C ι := T.scale_mem_C (-E) S hSC
  have hX : Λ.pow ι ⊓ T.scale (-E) S ∈ T.C ι := (T.C ι).inf_mem hQ hZImpl
  have hpure : (T.isTranscendenceBasisInProof Λ h).IsPure (Λ.pow ι ⊓ T.scale (-E) S) := by
    refine ⟨hX, inf_le_left, fun t ht => ?_⟩
    show Λ.pow ι ⊓ T.scale (-E) S ⊓ T.scale t (Λ.pow ι) = T.scale t (Λ.pow ι ⊓ T.scale (-E) S)
    have key := congrArg (T.scale (-E)) (hSt t ht)
    rw [ArithmeticProofFramework.ClosedSubmoduleSystem.infMemHSEq (-E) hSC (T.scale_mem_C t _ hPrimrecSuccIdentity_3), ← ArithmeticProofFramework.ClosedSubmoduleSystem.singleEqMul (-E) t hPrimrecSuccIdentity_3,
      ← ArithmeticProofFramework.ClosedSubmoduleSystem.singleEqMul (-E) t hSC, show -E + t = t + -E by ring] at key
    have hleInProof : T.scale t (Λ.pow ι) ≤ Λ.pow ι := T.scale_le t ht _ hQ
    have hupImpl : T.scale t (Λ.pow ι) ≤ T.scale (t + -E) (T.o.pow ι) := addBound_544 hCardEqRpowLeRpowOfExponentLe hb t
    rw [ArithmeticProofFramework.ClosedSubmoduleSystem.infMemHSEq t hQ hZImpl, ← ArithmeticProofFramework.ClosedSubmoduleSystem.singleEqMul t (-E) hSC, ← key]
    apply le_antisymm
    · exact le_inf inf_le_right (le_inf (inf_le_left.trans inf_le_right) (inf_le_right.trans hupImpl))
    · exact le_inf (le_inf (inf_le_left.trans hleInProof) (inf_le_right.trans inf_le_left)) inf_le_left
  refine ⟨hpure, ?_⟩
  set c : ℝ := 2 * E + 1 with hCEqAdd
  have hc : 0 ≤ c := by rw [hCEqAdd]; linarith
  have hcpos : 0 < c := by rw [hCEqAdd]; linarith
  have hAlgebraMapIdentity_10 : T.rel (Λ.pow ι ⊓ T.scale (-E) S) (T.scale c (Λ.pow ι ⊓ T.scale (-E) S)) =
      ENNReal.ofReal (c * (T.isTranscendenceBasisInProof Λ h).localRank (Λ.pow ι ⊓ T.scale (-E) S)) :=
    ArithmeticProofFramework.ClosedSubmoduleSystem.IsPure.relEqENNReal hpure hc
  have hMatrixZModEqZMod : T.rel S (T.scale c S) = ENNReal.ofReal (c * T.localRank S) :=
    ArithmeticProofFramework.ClosedSubmoduleSystem.IsPure.relEqENNReal ⟨hSC, hSo, hSt⟩ hc
  have hInrEqElim : T.rel (T.scale (-E) S) (T.scale c (T.scale (-E) S)) = T.rel S (T.scale c S) := by
    rw [← ArithmeticProofFramework.ClosedSubmoduleSystem.singleEqMul c (-E) hSC, add_comm c (-E), ArithmeticProofFramework.ClosedSubmoduleSystem.singleEqMul (-E) c hSC,
      ArithmeticProofFramework.ClosedSubmoduleSystem.relEqENNReal (-E) hSC (T.scale_mem_C c S hSC)]
  have hsq : T.scale c (T.scale (-E) S) ≤ Λ.pow ι ⊓ T.scale (-E) S := by
    refine le_inf ?_ (T.scale_le c hc _ hZImpl)
    rw [← ArithmeticProofFramework.ClosedSubmoduleSystem.singleEqMul c (-E) hSC]
    calc T.scale (c + -E) S ≤ T.scale (c + -E) (T.o.pow ι) := (ArithmeticProofFramework.ClosedSubmoduleSystem.monotoneInProof _ hSC hPrimrecSuccIdentity_3).mpr hSo
      _ ≤ T.scale (0 + E) (T.o.pow ι) := ArithmeticProofFramework.ClosedSubmoduleSystem.subAddCancelSubNonnegLe (by rw [hCEqAdd]; linarith) hPrimrecSuccIdentity_3
      _ ≤ T.scale 0 (Λ.pow ι) := addBound_727 hCardEqRpowLeRpowOfExponentLe hb 0
      _ = Λ.pow ι := ArithmeticProofFramework.ClosedSubmoduleSystem.sIdentity hQ
  have heq := relIdentity_106 hZImpl hX hc inf_le_right hsq
    (by rw [hInrEqElim, hMatrixZModEqZMod]; exact ENNReal.ofReal_ne_top) (by rw [hAlgebraMapIdentity_10]; exact ENNReal.ofReal_ne_top)
  rw [hAlgebraMapIdentity_10, hInrEqElim, hMatrixZModEqZMod] at heq
  have h0 : 0 ≤ (T.isTranscendenceBasisInProof Λ h).localRank (Λ.pow ι ⊓ T.scale (-E) S) := ENNReal.toReal_nonneg
  have h1 : 0 ≤ T.localRank S := ENNReal.toReal_nonneg
  rw [ENNReal.toReal_ofReal (mul_nonneg hc h0), ENNReal.toReal_ofReal (mul_nonneg hc h1)] at heq
  exact mul_left_cancel₀ hcpos.ne' heq

end ArtinLSeries.PlaceApproximation.InfMemInfLeInfLeftTheory
