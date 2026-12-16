import P.MixedShimuraVarieties.MixedLieSubalgebras.EmptySuccLeSucc
import P.SiegelThetaBounds.ThetaNullValues.Shift
import P.MixedShimuraVarieties.MixedSiegelBounds.OfAssociativeAlgebraOfAssociativeRing

set_option autoImplicit false
noncomputable section
namespace MixedSiegelBounds.S
open SiegelModularVarieties OptimalSubvarieties OptimalSubvarieties.hFMembershipIdentity
open SiegelOptimalBounds (ContainsSpecialLinearImpl E iteratedTower Le)
attribute [local irreducible] SiegelOptimalBounds.E SiegelOptimalBounds.iteratedTower

theorem mulBoundInProof_14 {g R : ℕ} (hR : ContainsSpecialLinearImpl R) (h : g ≤ R) : SiegelModularVarieties.N.polynomialIdentity g ≤ E 1 R := by
  have a : Le 0 R g := .subInProof_2 h
  have n : ∀ a, a ≤ 9 → Le 0 R a := fun a h => .mvPolynomialOfNat (by omega)
  have n1 := n 1 (by omega)
  have n2Impl := n 2 (by omega)
  exact SiegelOptimalBounds.integralBoundEqMin hR ((evalGtIdentity n2Impl (evalGtIdentity (evalGtIdentity (evalIdentity_4 (ad a n1) n2Impl) (evalIdentity_4 (n 4 (by omega)) a))
    (ad (evalIdentity_4 (ad n2Impl (evalGtIdentity (evalGtIdentity n2Impl (evalIdentity_4 a n2Impl)) (evalIdentity_4 n2Impl a))) a) n1))).mono (by norm_num))

theorem containsSpecialLinearMono_2 (finrankIdentity_2 : SiegelModularVarieties.N.ArithmeticActionPolynomialIdentity) (h : ContainsSpecialLinearLieCondition) : SubringSpecCondition_2 := fun g M lv r R finiteTypeEqSpec => by
  have hR : ContainsSpecialLinearImpl R := (lv.arithmeticAllDegreesForm_3.E 95).mono finiteTypeEqSpec.1
  have hg : g ≤ R := (Nat.le_add_right _ _).trans finiteTypeEqSpec.2
  obtain ⟨e, e1, e2⟩ := h g r (1 / SiegelModularVarieties.N.polynomialIdentity g) (by unfold SiegelModularVarieties.N.polynomialIdentity; positivity) (E 1 R) (hR.E 1) (SiegelOptimalBounds.cardLeMinpoly 1 hg)
    (SiegelOptimalBounds.cardLeMinpoly 1 ((Nat.le_add_left _ _).trans finiteTypeEqSpec.2)) (by rw [one_div, inv_inv]; exact Nat.cast_le.2 (mulBoundInProof_14 hR hg))
  rw [SiegelOptimalBounds.addIdentity_3] at e1
  refine ⟨e, e1.trans (SiegelOptimalBounds.monotoneNatOfLeSuccXBoundLe (by norm_num) R), fun 𝔥 T N a b c => ?_⟩
  obtain ⟨H, _, d1, d2, -⟩ := e2 𝔥 T N ⟨a.1, (finrankIdentity_2 g).2 _ a.2.1, a.2.2⟩ b c
  exact ⟨H, fun k i j => (d1 k i j).1, d2⟩

theorem finrankIdentityIdealIdentity (f : SiegelOptimalBounds.subgroupRingAut) (G : DomIntegralIdentityFinFaceData) (l : submoduleFrame) (b : MvPolynomialSubringCondition_2) (finrankIdentity_2 : SiegelModularVarieties.N.ArithmeticActionPolynomialIdentity) (idealIdentity : SubringSubCondition_2) (cn : SubringMvPolynomialCondition_5) (al : InfinitePlaceSpecCondition 6)
    (ms : ContainsSpecialLinearLieCondition) : SubringConditionNcardCondition := subringMono_2 f G l b finrankIdentity_2 idealIdentity cn (fun g M h r 𝔲 D => (al g M h r 𝔲 D).1) (containsSpecialLinearMono_2 finrankIdentity_2 ms)

end MixedSiegelBounds.S
