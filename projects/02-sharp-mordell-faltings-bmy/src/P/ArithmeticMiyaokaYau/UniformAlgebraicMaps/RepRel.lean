import P.ArithmeticMiyaokaYau.FunctionDegrees.AckBound
noncomputable section
namespace Arithmetic.EffectiveFormImpl
open FunctionFieldCurves PullRelTheory

theorem repRel : InlConditionCondition_3 := by
  intro L dl tendstoGtCoeff pl fd rep rel kl
  constructor
  · intro Γ C Q φ hc hQ hφ
    obtain ⟨n, matrixInProof_26, hn⟩ := hc.1
    obtain ⟨e, mapMulMulNeZeroEq, he⟩ := hφ.1
    have explicitBounds_8 : lamInProof fun π => e π + (n π + 1) ^ 2 := mapMulMulNeZeroEq.add ((matrixInProof_26.add (.const 1)).pow (.const 2))
    refine submoduleInProof_43.congr (R := fun π x => ∃ y : Bool × ℕ × ℕ → ℂ,
        φ π x = (C π x).analyticAtIdentity (e π + (n π + 1) ^ 2) y ∧ (Q π x).oneLeFinrank 1 ((C π x).analyticAtIdentity (e π + (n π + 1) ^ 2) y))
      (dl.encodeInProof_4 fun Γ' ρ a ha => ?_) fun π x => ⟨fun h => ?_, fun ⟨y, hy, h⟩ => hy ▸ h⟩
    · exact dl.and (kl.eq (hc.pull ρ) (hφ.pull ρ) (kl.el (hc.pull ρ) (explicitBounds_8.comp ρ.powDvdIdeal) ha))
        (dl.subst (R := fun π x y => (Q (ρ.par π) (ρ.pt x)).oneLeFinrank 1
          ((C (ρ.par π) (ρ.pt x)).analyticAtIdentity (e (ρ.par π) + (n (ρ.par π) + 1) ^ 2) y))
          (submoduleInProof_43.pull hQ ((ρ.computableGtToNat (explicitBounds_8.comp ρ.powDvdIdeal)).ackBound fun _ => Bool × ℕ × ℕ)) ha)
    · obtain ⟨y, hy⟩ := (rep (C π x) (n π) (hn π x)).2 (φ π x) _ (Nat.add_le_add_right (he π x) _)
      exact ⟨y, hy, hy ▸ h⟩
  · intro Γ C W R hc hW hR
    obtain ⟨n, matrixInProof_26, hn⟩ := hc.1
    obtain ⟨g, tg, hg⟩ := kl.modelCondition hc
    have explicitBounds_8 : lamInProof fun π => totalDegreeEqElim (g π) (n π) :=
      (tg.add (.const 1)).add ((matrixInProof_26.add (.const 1)).pow (.const 2))
    have h := placeULiftGt (W := W) fd rep hn hg
    refine submoduleInProof_43.congr (dl.hSubmoduleGt (Y := uLiftPlace Γ C W) (W := ElimSubmonoidCondition Γ W) (r := degreeOfEqMinpoly Γ C W _) (h := h)
      (R := fun π x a => R π x (ULift.down a)) ?_ ?_)
      fun π x => ⟨fun ⟨Q, hQ⟩ => ⟨⟨Q⟩, hQ⟩, fun ⟨a, ha⟩ => ⟨_, ha⟩⟩
    · refine submoduleInProof_43.congr (Γ := Γ.ackBound (ElimSubmonoidCondition Γ W)) (R := fun π x => ∀ w : W π, ∃ P : PlaceImpl ℂ (C π x.1).K, ∀ Q,
          Q.oneLeFinrank 1 ((C π x.1).analyticAtIdentity (totalDegreeEqElim (g π) (n π)) fun m => x.2 (w, m)) ↔ Q = P)
        (dl.encodeInProof hW fun Γ' ρ j => ?_) fun π x => ⟨fun ⟨a, ha⟩ w => ⟨_, ha w⟩, fun hx => ?_⟩
      · exact submoduleIff_45 L dl tendstoGtCoeff fd rep rel kl ((hc.pull (Hom.ackBound_11 Γ _)).pull ρ)
          (kl.el ((hc.pull (Hom.ackBound_11 Γ _)).pull ρ) (explicitBounds_8.comp ρ.powDvdIdeal)
            (denumerableIdentityGt ((dl.var (ElimSubmonoidCondition Γ W)).pull ρ) fun π m => (j π, m)))
      · choose P hP using hx
        exact ⟨⟨P⟩, hP⟩
    · exact hR _ (Hom.idInl Γ _ _ _ h) _ (etaleCoordinatesGtULift dl tendstoGtCoeff rel kl hc explicitBounds_8 h)

end Arithmetic.EffectiveFormImpl
