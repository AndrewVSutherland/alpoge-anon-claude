import P.TranscendenceValuations.SeparableDerivations.PsiIsTranscendenceBasis
import P.TranscendenceValuations.TranscendenceBasisExistence.ExistsIsTranscendenceBasis
import P.TranscendenceValuations.AlgebraicIndependenceCount.RestrictTotalDegreeMemRestrictTotalDegree
set_option autoImplicit false

noncomputable section
namespace UniformBounds.AdjoinLeIffRestrictTotalDegreeTheory
open GT
open IntermediateField (adjoin adjoin_le_iff)
open Set (range range_subset_iff)
open MvPolynomial (aeval restrictTotalDegree)

theorem uniformBounds_105 : UniformBounds.GeneralPositionBoundedDegree := by
  intro vEqZero _ deg uniformBounds_59 bdd k _ _ _ N δ
  obtain ⟨B, hB⟩ := deg k N δ
  choose m₀ hm using bdd
  obtain ⟨m, mm⟩ : ∃ m, ∀ n ≤ N, m₀ n ≤ m := ⟨∑ n ∈ Finset.range (N + 1), m₀ n, fun n h =>
    Finset.single_le_sum (f := m₀) (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 (Nat.lt_succ_of_le h))⟩
  obtain ⟨c, hc⟩ := uniformBounds_59 N B m
  refine ⟨max c (Module.finrank k (restrictTotalDegree (Fin N) k c)), ?_⟩
  rintro X cut e ⟨L, _, _, ξ, a, b, W, gp, -, -, hW, ne, gt⟩
  obtain ⟨K, finiteIndexInProof, evalEqSuccAbove, ev⟩ := adjoinEqMvPolynomial (k := k) ξ
  have mem : ∀ P : MvPolynomial (Fin N) k, aeval ξ P ∈ K := fun P => by rw [← ev]; exact Subtype.property _
  have le : W ≤ K := hW.le.trans (adjoin_le_iff.2 (range_subset_iff.2 fun i => div_mem (mem _) (mem _)))
  letI : Algebra W K := (IntermediateField.inclusion le).toRingHom.toAlgebra
  haveI : IsScalarTower k W K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  obtain ⟨-, n, z, D, _, _, tb, zilberPinkConjectureEqToL, -⟩ := id gt
  obtain ⟨nN, σ, _, _, y, E, φ, isHomogeneousIdentity, constantCoeffEqAdd, toOverBaseChange, h⟩ := pull vEqZero (fun O o => UniformBounds.algebraMapInProof_160.isDiscreteValuationRingMembership O o _) finiteIndexInProof evalEqSuccAbove tb zilberPinkConjectureEqToL
  have maxLeTotalMem : ∀ P, aeval finiteIndexInProof P = 0 ↔ ∀ x ∈ X, MvPolynomial.eval x P = 0 := fun P => by
    rw [← gp, ← ev]
    exact Subtype.ext_iff
  obtain ⟨d, d0, hd⟩ := hc k K isHomogeneousIdentity.fg σ y E isHomogeneousIdentity finiteIndexInProof constantCoeffEqAdd evalEqSuccAbove fun θ hθ => opt isHomogeneousIdentity.tb θ fun n e => hB X cut K finiteIndexInProof maxLeTotalMem n _ fun i => by
    show Option.elim (e i) θ y ∈ _
    rcases e i with _ | s
    · exact hθ
    · exact Submodule.subset_span (constantCoeffEqAdd ⟨s, rfl⟩)
  obtain ⟨a', b', h1, h2, h3⟩ := rangeEqTop ξ W (Regular D m) (hm n m (mm n nN) k W z D aMemIntermediateField gt tb zilberPinkConjectureEqToL) ne (d := ((d * φ ^ m : K) : L))
    (fun e => mul_ne_zero d0 (pow_ne_zero _ toOverBaseChange) (Subtype.ext e)) (fun g r => by
      obtain ⟨P, p, q⟩ := mvPolynomialEqX finiteIndexInProof c _ (hd _ (h m g r))
      exact ⟨P, p, by rw [← ev, q, ← mul_assoc]; rfl⟩) (le_max_right c _)
  exact ⟨L, _, _, ξ, a', b', W, gp, fun i => (h1 i).trans (le_max_left _ _), h2.trans (le_max_left _ _), h3, ne, gt⟩
end UniformBounds.AdjoinLeIffRestrictTotalDegreeTheory
