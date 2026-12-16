import P.ShafarevichVarieties.CompactComplexManifolds.Regular
import P.ShafarevichVarieties.CompactComplexManifolds.AevalDistinct

namespace ProjectiveVarieties.Hodge

theorem equivFinExistsMaxMap : MvPolynomialEvalCondition_2 → SubmonoidCondition_9 := by
  intro C n Z₀ B _ _ _ O Z Φ μ 𝓢 m t
  obtain ⟨a1, -, -, -, ackBound_2, -⟩ := C.D1 n Z₀
  obtain ⟨b1Impl, -, b3Impl, b4Impl, -⟩ := C.D1 n (Z t)
  refine ⟨fun z => ackBound_2 _ fun x hx => ?_, fun v z => ?_, fun a v w z => ?_⟩
  · obtain ⟨D, c₀, c, φ, L, h1, h2⟩ := m.loc x t t.2
    obtain ⟨q1Impl, q2Impl, -⟩ := b4Impl (c t) _ (b1Impl _ (L.differentiableAtGtTop t)).1 (b1Impl _ ((Z t).differentiableAtGtTop z)).1 (Φ t x) ⟨(ContDiffProdMkLeftHasFDerivAtSymmTheory.existsFiniteDimensionalFinrank L t h1 h2).1, (ContDiffProdMkLeftHasFDerivAtSymmTheory.numMemSpan _ _ _).1 hx⟩
    exact ⟨c₀, (a1 _ L.sourceInProof_4).1, h1, ContDiffProdMkLeftHasFDerivAtSymmTheory.aevalDistinct L t h1 h2 q1Impl q2Impl⟩
  · obtain ⟨x, rfl⟩ := (Φ t).surjective z
    obtain ⟨D, c₀, c, φ, L, h1, h2⟩ := m.loc x t t.2
    exact ⟨c t, ContDiffProdMkLeftHasFDerivAtSymmTheory.finrankEqGenus L t h1 h2 v⟩
  · obtain ⟨x, rfl⟩ := (Φ t).surjective z
    obtain ⟨D, c₀, c, φ, L, h1, h2⟩ := m.loc x t t.2
    have p := (c t).map_source (ContDiffProdMkLeftHasFDerivAtSymmTheory.existsFiniteDimensionalFinrank L t h1 h2).1
    exact ContDiffProdMkLeftHasFDerivAtSymmTheory.natDegreeNeEval L t h1 h2 ((b1Impl _ (L.differentiableAtGtTop t)).2 _ p).1 (b3Impl _ (b1Impl _ (L.differentiableAtGtTop t)).1 _ p).1 a v w

end ProjectiveVarieties.Hodge
