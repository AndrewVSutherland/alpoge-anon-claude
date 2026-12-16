import P.ShafarevichVarieties.SmallHeightTwists.ComponentsSummandData
import P.ShafarevichVarieties.SmallHeightTwists.NatDegreeIdentity
import P.ShafarevichVarieties.SmallHeightTwists.Field

noncomputable section

open MvPolynomial

namespace SmoothHypersurfaces

theorem fieldMvPolynomialMap : MvPolynomialIsHomogeneousCondition_3 → CharZeroIntermediateFieldCondition_45 → CharZeroIsAlgClosedCondition_25 := fun constantCoeffEqAdd st n d d3 Ω _ _ _ T => by
  classical
  obtain ⟨F, _, _, _, T', j, fg, argInProof, hj⟩ := MvPolynomialIdealCondition.field T
  obtain ⟨S, s1, s2, s3Impl⟩ := hMaxEqBy_4.valuationIdentity_6 (Φ := fun P u => ∃ s : Finset (MvPolynomial (Fin n) Ω), ∀ y : finsuppAntidiagUniv n d → F,
    (∀ O : ValuationSubring F, (∀ c ∈ T', c ∈ O) → MvPolynomialSubtypeCondition O (submoduleSubfieldZMod_3 y)) → (∀ Q ∈ P, aeval y Q = 0) → aeval y u ≠ 0 →
      ∃ h : GL (Fin n) Ω, subst h.val (map (algebraMap F Ω) (submoduleSubfieldZMod_3 y)) ∈ s) fun K _ _ x t => (st n d K x d3 t).imp fun u h => ⟨h.1, h.2 F Ω T' fg⟩
  choose! s hs using s2
  refine ⟨s1.toFinset.biUnion s, fun G hG smImpl => ?_⟩
  obtain ⟨y, e⟩ : ∃ y : finsuppAntidiagUniv n d → F, submoduleSubfieldZMod_3 y = map j G := ⟨_, hMaxEqBy_4.natDegreeIdentity (hG.map j)⟩
  obtain ⟨q, mvPolynomialInProof_5, a, a'⟩ := s3Impl F y
  obtain ⟨γ, h⟩ := hs q mvPolynomialInProof_5 y (fun O hO => (hj O hO).elim fun i condInr =>
    ⟨map i G, by rw [map_map, condInr, e], ((constantCoeffEqAdd n _ G).2.2.2.2.2.1 _ i).2.2.2.2 smImpl⟩) a a'
  rw [e, map_map, argInProof] at h
  exact ⟨γ, Finset.mem_biUnion.2 ⟨q, s1.mem_toFinset.2 mvPolynomialInProof_5, h⟩⟩

end SmoothHypersurfaces
