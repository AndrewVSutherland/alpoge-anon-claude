module

public import P.RationalPointApproximation.PlaceApproximation.ArithmeticAction
public import P.RationalPointApproximation.PlaceApproximation.ExistsSubgroupEquivInl
public import P.RationalPointApproximation.PlaceApproximation.DistBound

@[expose] public section

noncomputable section

namespace ArtinLSeries.PlaceApproximation

open ArithmeticProofFramework ArithmeticProofFramework.RadialMetricAction ArithmeticProofFramework.ResidueGeometry ZeroFreeHalfPlane.Field ArtinLSeries.PlaceApproximation.ClosedImpl
open scoped NNReal NumberField

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem finsuppIdentity (h : Ext L) {A B : Set h.W.M.F} (hAB : OrderDualCondition h A B) (g : renamingGroup MixedAlphabetIndex)
    (J₀ : Finset MixedAlphabetIndex) :
    ∃ (k : renamingGroup MixedAlphabetIndex) (I J : Finset MixedAlphabetIndex), Disjoint J J₀ ∧ Disjoint I J ∧
      (∀ y ∈ A, k • y = g • y ∧ RenamingDisjointCondition I (k • y)) ∧ ∀ z ∈ B, RenamingDisjointCondition J (k • z) := by
  obtain ⟨g₀, I, I', disjointInProof_23, hA, hB⟩ := hAB
  obtain ⟨S, hS⟩ := (g * g₀⁻¹).2
  obtain ⟨e, I'', hLhs, he⟩ := existsDisjoint I' (I ∪ S ∪ J₀)
  have heR := (EquivPermCondition.renaming he).1
  simp only [Finset.disjoint_union_right] at hLhs
  obtain ⟨h1, ⟨h2, h3⟩, h4⟩ := hLhs
  refine ⟨g * g₀⁻¹ * e * g₀, I ∪ S, I'', h4, Finset.disjoint_union_left.2 ⟨h2.symm, h3.symm⟩, ?_, ?_⟩
  · intro y hy
    have hfix : e • g₀ • y = g₀ • y :=
      hA y hy e (I' ∪ I'') heR (Finset.disjoint_union_right.2 ⟨disjointInProof_23, h2.symm⟩)
    have hk : (g * g₀⁻¹ * e * g₀) • y = (g * g₀⁻¹) • g₀ • y := by
      simp only [mul_smul, hfix]
    refine ⟨by rw [hk, mul_smul, inv_smul_smul], ?_⟩
    rw [hk]
    exact ((hA y hy).mono Finset.subset_union_left).renaming (hS.mono Finset.subset_union_right)
  · intro z hz
    have hz' : RenamingDisjointCondition I'' (e • g₀ • z) := by
      have := RenamingDisjointCondition.elimNeZero (I := ∅) (by simpa using hB z hz) he (Finset.disjoint_empty_left _)
      simpa using this
    have hk : (g * g₀⁻¹ * e * g₀) • z = e • g₀ • z := by
      have hfix : (g * g₀⁻¹) • e • g₀ • z = e • g₀ • z := hz' (g * g₀⁻¹) S hS h3
      rw [← hfix]
      simp only [mul_smul]
    rw [hk]
    exact hz'

theorem existsSubgroupEquivInl {h : SubmoduleMaskElimMaskData L} {p : valuationSubringInProof L} (s : MvPolynomialSmallAevalIsLeftData h p) (J₀ : Finset MixedAlphabetIndex)
    (hs : ∀ z ∈ s.logDetEqMax, RenamingDisjointCondition J₀ z) {I₀ J : Finset MixedAlphabetIndex} (hIJ : Disjoint I₀ J) :
    ∃ σ : renamingGroup MixedAlphabetIndex, (h.aevalEqValuationSubring p).shiftBoundSubtype σ s.mvPolynomialEqAeval = s.mvPolynomialEqAeval ∧
      (∀ x : h.W.M.F, RenamingDisjointCondition I₀ x → σ • (inlInProof_7 h.toExt).φ x = (inlInProof_7 h.toExt).φ x) ∧
      ∃ labOfApply : Finset MixedAlphabetIndex, AtTopHQCondition labOfApply ∧ Disjoint labOfApply J₀ ∧
        ∀ x : h.W.M.F, RenamingDisjointCondition J x → RenamingDisjointCondition labOfApply (σ • (inlInProof_7 h.toExt).φ x) := by
  exact LeftLePairPairUnpairTheory.existsSubgroupEquivInl s J₀ hs hIJ

theorem distBound_29 (h : Ext L) {z : h.W.M.F} (hz : z.firstMoment = 0) {J : Finset MixedAlphabetIndex} (hJImpl : RenamingDisjointCondition J z)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ z' : h.W.M.F, CardFilterCondition z' ∧ StepConditionCondition z' ∧ RenamingDisjointCondition J z' ∧ dist z z' ≤ ε := by
  exact BallMemNhdsAbsNegTheory.distBound_29 h hz hJImpl hε

end ArtinLSeries.PlaceApproximation
