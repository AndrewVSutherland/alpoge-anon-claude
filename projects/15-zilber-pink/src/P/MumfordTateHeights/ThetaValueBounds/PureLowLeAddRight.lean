import P.MumfordTateHeights.ThetaValueBounds.LeRflRel
import P.MumfordTateHeights.ThetaValueBounds.CardFactorialCard
import P.MumfordTateHeights.ThetaValueBounds.ExtSubmoduleField
import P.MixedShimuraVarieties.MixedSiegelBounds.SubringNumberFieldCondition
import P.MixedShimuraVarieties.MixedSiegelBounds.LeAddRightSelfLeFactorial
import P.MumfordTateHeights.EffectiveLieBounds.FinrankSubalgebra
import P.MumfordTateHeights.EffectiveLieBounds.WithReducibleToR
import P.SiegelModularVarieties.ThetaSeriesAnalysis.CardToSubmodule
import P.MumfordTateHeights.ThetaValueBounds.MvPolynomialEqDet
import P.MumfordTateHeights.ThetaValueBounds.TopGoodCutEqnData
set_option autoImplicit false
noncomputable section
namespace MixedSiegelBounds.L
open SiegelModularVarieties OptimalSubvarieties OptimalSubvarieties.ThetaValueBounds
theorem extSubmodule (h : TopGoodCutEqnData) : ThetaGaloisOrbits.ContainsSpecialLinearCardCondition_24 := I.submoduleFieldNumberField h.h0 h.h1 hPowIdentity_8.leRflLam I.subIsSymm h.nz
theorem submoduleElimCard (x : Ext) (h : TopGoodCutEqnData) : NumberFieldFinrankCondition_211 :=
  have afImpl := OfVectorSpaceIndexCoeFinsetSumTheory.submoduleInProof_365 PolynomialBounds.elimCard_7
  extSubmoduleField_3 x h.h0 h.h1 (hPowIdentity_8.hqnImpl x h.h0 h.h1 h.grpOverEqSpan) (NumberFieldFinrankCondition_78.submoduleField_10 h.h0) (hPowIdentity_8.extSubmoduleField h.nz x h.h0 h.h1 h.grpOverEqSpan (EffectiveLieBounds.cardFactorial_13 x.fr.hL1Impl))
    (MulDenEqNumDenPosTheory.submoduleInProof_335 afImpl) (existsUnivFilter x) (triMem x) (cardFactorialCard PolynomialBounds.elimCard_7 x.matrixIdentity_5.1 x.matrixIdentity_5.2.1) (extSubmoduleField_2 x h.h0 h.h1 (extSubmodule h) h.grpOverEqSpan finrankMatrix h.pt
      (cardPolynomialIdentity (ThetaFunctions.pairEqBase ThetaFunctions.finBasisUniv)) (leRflRel h.h0 h.h1 (extSubmodule h) h.n2Impl h.nz h.primrecGtPair (cardPolynomialIdentity_3 h.h1 h.p1 h.q1Impl) h.q3Impl)
      (addBoundFrameSubmonoid x.fr SiegelOptimalBounds.cardToSubmodule) (extInProof_107 x) (ModNatDivNatTheory.submoduleInProof_311 x.fr.frameInProof_5 afImpl))
theorem pureLow (go : SubringSubCondition_2) {g M : ℕ} (l : subringInProof 6 g M) : Lx g M (SiegelOptimalBounds.E 95 M) :=
  ⟨(go g M l).pure.1.1, (go g M l).low, ⟨_, _, (go g M l).good⟩,
    _, _, (go g _ (l.mulIdentity_10 (pow_pos l.1 2) (dvd_pow_self M two_ne_zero))).good⟩
theorem pureLowMono (x : Ext) (h : TopGoodCutEqnData) (go : SubringSubCondition_2) : SubringNumberFieldCondition_4 := by
  intro g M l r R finiteTypeEqSpec T k _ y hy
  obtain ⟨c, b, lc⟩ := submoduleElimCard x h g M _ (pureLow go (l.mono (by norm_num) le_rfl)) r R finiteTypeEqSpec.1 ((Nat.le_add_left r g).trans finiteTypeEqSpec.2)
  refine (lc T k y hy).imp fun N a => ⟨a.1, a.2.trans (pow_le_pow_right₀ ?_ (SiegelOptimalBounds.up b))⟩
  have : 0 ≤ ThetaGaloisOrbits.ht y := div_nonneg (Finset.sum_nonneg fun i _ => Height.zero_le_logHeight₁ _) (Nat.cast_nonneg _)
  linarith [Nat.cast_nonneg (α := ℝ) (Module.finrank ℚ k)]
theorem pureLowLeAddRight (x : Ext) (h : TopGoodCutEqnData) (go : SubringSubCondition_2) {g M : ℕ} (l : subringInProof 6 g M) : ThetaGaloisOrbits.NumberFieldFinrankCondition_74 g M := fun r =>
  (submoduleElimCard x h g M _ (pureLow go l) r _ (Nat.le_add_right _ r) (Nat.le_add_left r _)).imp fun _ a => a.2
end MixedSiegelBounds.L
