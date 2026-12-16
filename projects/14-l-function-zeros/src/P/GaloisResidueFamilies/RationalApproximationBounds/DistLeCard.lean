module

public import P.GaloisResidueFamilies.RationalApproximationBounds.DistLeCard3
public import P.GaloisPrimeEstimates.ModulusChanges.AttachHS

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinLSeries.IsGaloisScTheory.ScApproxTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ZeroFreeHalfPlane ZeroFreeHalfPlane.Field ArtinLSeries.QuantitativeNeZeroSubmoduleDepthData

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : ZeroFreeHalfPlane.Field.QuantitativeImpl.PairMemDomUpperData L} {sc : UltrafilterTendstoAtTopRepData} {c : ℕ} {B : ℝ}
  (R : QuantitativeNeZeroSubmoduleDepthData w sc c B)

theorem distLeCard_28 {m q n : ℕ} [NeZero q] {a : MeasurableBddAboveCarrier L} (hc : 1 ≤ c) (ha : lamInProof w sc c B m a)
    (hq : IntegralIdentityLogCondition w sc m q) (hn : n ≤ m) {submoduleInProof_30 BbImpl e₁ τ₁ ε₁ : ℝ}
    (J : ∀ τ : L ≃ₐ[ℚ] L, w.NeZeroSubmoduleZModDigitsData sc.ω τ q n (a τ) submoduleInProof_30 BbImpl e₁ τ₁ ε₁)
    (hst : ∀ τ, MeasurableCondition n (a τ)) (he₁ : e₁ ≤ 1) {G' : ℝ} (hG : sc.G ≤ G') (hΛ : (G' / sc.e) ^ 20 ≤ sc.ω.Λ)
    (hR : submoduleInProof_30 ≤ G') (hBBound_6 : BbImpl ≤ G') (hε : ε₁ ≤ 1 / (20 * Fintype.card w.D)) {X : MixedSampleSpace → expIdentity w.D q}
    (hX : IsUniformLocal X)
    (submoduleZMod_124 : ∀ P ∈ sc.ω.S, ∀ τ : L ≃ₐ[ℚ] L, ∃ E : MixedSampleSpace → ZMod ((P : ℕ) ^ n), w.DigitsCondition P n τ₁ E (w.submoduleInProof_5 τ X)) :
    dist (boxSum Finset.univ fun τ => (J τ).Y X) (R.fractionRingAlgebraMap a q X) ≤
      Fintype.card w.D * (1000 * e₁ + 1000 * binEntropyBound (2 * τ₁) sc.T) + sc.e * sc.T ^ 2 := by
  have hmono : ∀ {x : w.W.M.F} {e : ℝ}, w.IsHomogeneousSubalgebraCondition x sc.G sc.G e → w.IsHomogeneousSubalgebraCondition x G' G' e := fun h =>
    ZeroFreeHalfPlane.Field.QuantitativeImpl.PairMemDomUpperData.IsHomogeneousSubalgebraCondition.mono (h := h) (hR := hG) (hB := hG) (he := le_rfl)
  let sc' : UltrafilterTendstoAtTopRepData := { sc with G := G', maxBound := sc.maxBound.trans hG, hPowBound := hΛ }
  let R' : QuantitativeNeZeroSubmoduleDepthData w sc' c B :=
    { fractionRingAlgebraMap := R.fractionRingAlgebraMap
      eqv := fun ha hq => R.eqv ha hq
      topInProof_2 := fun X ha hq hX => R.topInProof_2 X ha hq hX
      fix := fun X ha hq hX => R.fix X ha hq hX
      approx := fun X ha hq hX => hmono (R.approx X ha hq hX)
      zero := R.zero
      submoduleZMod_16 := fun m a q _ X κ hν ha hq hX hκ => by
        have h := R.submoduleZMod_16 m a q X κ hν ha hq hX hκ
        unfold ZeroFreeHalfPlane.Field.QuantitativeImpl.PairMemDomUpperData.SubmoduleZModCondition at h ⊢
        exact ⟨h.1, hmono h.2.1, h.2.2⟩ }
  exact R'.distLeCard_29 hc ha hq hn J hst he₁ hR hBBound_6 hε hX submoduleZMod_124

end ArtinLSeries.IsGaloisScTheory.ScApproxTheory

end
