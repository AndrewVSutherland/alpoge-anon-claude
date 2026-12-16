import P.SiegelThetaBounds.ThetaNullValues.Shift
import P.MumfordTateHeights.EffectiveLieBounds.ElimCardContainsSpecialLinear
import P.SiegelModularVarieties.AnalyticDiscs.ContainsSpecialLinearLieCondition2
import P.SiegelModularVarieties.AnalyticDiscs.ContainsSpecialLinearLieCondition
import P.SiegelModularVarieties.ProductLieSubalgebras.ValuationLePow

set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.ThetaGaloisOrbits.G
open Matrix SiegelModularVarieties
open SiegelModularVarieties.GaloisOrbitLemmas.G hiding detNeAlgebraMap sMemEval
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

theorem redFinrankIdentity (F : frameInProof) (addBound_3 : LieSubmoduleCondition) (dimInProof_2 : LieValuationPrimesCondition) (finrankIdentity_2 : EffectiveLieBounds.submoduleInProof_154) (ms : ContainsSpecialLinearLieCondition) (liftExistsNatGe : MumfordTateBounds.ContainsSpecialLinearLieCondition_3) (colLeSpan : ContainsSpecialLinearLieCondition_2) (leCiSupBddAboveRangeLe : SiegelOptimalBounds.ContainsSpecialLinearCondition_5) (cardFactorial_4 : ContainsSpecialLinearCardCondition_15) :
    ContainsSpecialLinearSubCondition := by
  rintro g r M Y R₀ hR hg hr - hY
  obtain ⟨c, c1, c0, red⟩ := finrankIdentity_2 g R₀ hR hg
  have B1Impl := hR.E 1
  have g2 := MixedSiegelBounds.R.addBound_37 hR hg hg
  have r2 := MixedSiegelBounds.R.addBound_37 hR hr hr
  have z1Impl := MixedSiegelBounds.R.cardBound_105 (B1Impl.E 1) (MixedSiegelBounds.R.addBound_37 B1Impl g2 r2)
  have z2Impl := MixedSiegelBounds.R.cardBound_105 B1Impl g2
  have powMemAddSubmonoid := MixedSiegelBounds.R.cardBound_78 B1Impl (MixedSiegelBounds.R.addBound_37 hR hg hr)
  obtain ⟨e₁, b₁, ms⟩ := ms _ _ c c0 _ B1Impl g2 r2 c1
  obtain ⟨e₂, b₂, liftExistsNatGe⟩ := liftExistsNatGe _ c c0 _ B1Impl g2 c1
  obtain ⟨e₃, b₃, colLeSpan⟩ := colLeSpan _ _ B1Impl g2
  obtain ⟨e₄, b₄, cardFactorial_4⟩ := cardFactorial_4 _ _ ((B1Impl.E 1).E 1) z1Impl
  obtain ⟨C, hLe_60, leCiSupBddAboveRangeLe⟩ : ∃ C : ℕ, C ≤ SiegelOptimalBounds.E 12 (SiegelOptimalBounds.E 1 R₀) ∧ SiegelOptimalBounds.FlipConditionCondition (g + g) c C := ⟨_, le_rfl, leCiSupBddAboveRangeLe _ c _ B1Impl g2 c0 c1⟩
  simp only [SiegelOptimalBounds.addIdentity_3] at z1Impl z2Impl powMemAddSubmonoid b₁ b₂ b₃ b₄ hLe_60
  obtain ⟨X, hX⟩ : ∃ X, X = (Y + 2) ^ e₁ := ⟨_, rfl⟩
  obtain ⟨W, hW⟩ : ∃ W, W = ((X + 2) ^ e₂ + 2) ^ e₃ := ⟨_, rfl⟩
  refine ⟨_, ?_, fun G _ ρ π 𝒯 𝔲 b κ N t D u hκ _ hb cl a ha s1 s2 => cardArithmeticAction F addBound_3 dimInProof_2 (Y := Y) (X := X) (X₁ := W + C * W ^ 2)
    (X₃ := (Fintype.card (idealMvPowerSeries_2 (g + g) × idealMvPowerSeries_2 (g + g)) * ((W + C * W ^ 2) * X) + (W + C * W ^ 2) * X + 2) ^ e₄) red
    (fun 𝔥 T x y z => ?_) (fun 𝔥 𝔫 τ fractionRingAlgebraMap closedBallMembership tiImpl le nz sp => ?_) (fun ι A h x hx => ?_) M G ρ π 𝒯 𝔲 b κ N t D u hκ hb cl a ha s1
    (baseVarSubmodule s2)⟩
  · refine SiegelOptimalBounds.up (SiegelOptimalBounds.polynomialIdentity_2 (k := 14) hR ?_)
    rw [valuationLePow, hW, hX]
    generalize Fintype.card (idealMvPowerSeries_2 ((g + g) + (r + r)) × idealMvPowerSeries_2 ((g + g) + (r + r))) = y₁, Fintype.card (idealMvPowerSeries_2 (g + g) × idealMvPowerSeries_2 (g + g)) = y₂,
      Fintype.card (idealMvPowerSeries_2 (g + r)) = y₃ at z1Impl z2Impl powMemAddSubmonoid ⊢
    repeat' first | exact SiegelOptimalBounds.Le.subInProof_2 (SiegelOptimalBounds.up (by with_reducible assumption) (by norm_num)) | exact SiegelOptimalBounds.Le.subInProof_2 (SiegelOptimalBounds.cardLeMinpoly _ (by with_reducible assumption)) | (with_reducible first | apply SiegelOptimalBounds.Le.add | apply SiegelOptimalBounds.Le.mul | apply SiegelOptimalBounds.Le.pow) | (apply SiegelOptimalBounds.Le.mvPolynomialOfNat; decide)
  · obtain ⟨h, l, p, q, -⟩ := ms 𝔥 T Y x y z
    exact ⟨h, fun k i j => by rw [hX]; exact_mod_cast (p k i j).1, q⟩
  · obtain ⟨N₀, d0, n0⟩ := (liftExistsNatGe 𝔥 τ closedBallMembership).2 X (Nat.cast_nonneg _) fun x hx => Submodule.span_mono (fun _ h => And.intro h.1
      (h.2.imp fun _ h => And.intro h.2.symm fun i j => by exact_mod_cast h.1 i j)) (sp hx)
    obtain ⟨N', n1, d1⟩ := colLeSpan 𝔥 𝔫 τ N₀ closedBallMembership tiImpl.1 le nz ((dimInProof_2 _ 𝔫 τ).2 tiImpl).2.1 d0
    obtain ⟨v, vb, pj⟩ := leCiSupBddAboveRangeLe 𝔫 τ N' fractionRingAlgebraMap tiImpl.1 d1
    have : N' ≤ W := hW ▸ n1.trans (Nat.pow_le_pow_left (Nat.add_le_add_right (by exact_mod_cast n0) 2) _)
    refine ⟨N', v, ⟨d1.1, pj⟩, this.trans (Nat.le_add_right _ _), fun p q => ?_⟩
    have y : |v p q| ≤ (C * N' ^ 2 : ℕ) := by exact_mod_cast vb p q
    exact y.trans (Int.ofNat_le.2 ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_left this 2)).trans (Nat.le_add_left _ _)))
  · refine Submodule.span_mono ?_ ((cardFactorial_4 ι _ A 0 fun i => ⟨Int.natCast_nonneg _, h i⟩).1 x hx)
    rintro _ ⟨z, p, q⟩
    exact ⟨z, fun k => by exact_mod_cast p k, q⟩
end OptimalSubvarieties.ThetaGaloisOrbits.G
