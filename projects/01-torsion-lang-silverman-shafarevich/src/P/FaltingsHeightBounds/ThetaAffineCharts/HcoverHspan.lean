module
public import P.FaltingsHeightBounds.ThetaAffineCharts.CoordBlowupChartRing

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

open NumberField Polynomial

variable {g M : ℕ}

private lemma xMemO_5 {R K : Type} [CommRing R] [Field K] (f : R →+* K)
    (O : ValuationSubring K) (hO : ∀ a, f a ∈ O) {x : K} (hx : f.IsIntegralElem x) : x ∈ O := by
  obtain ⟨p, hp, hpx⟩ := hx
  let φ : R →+* O := f.codRestrict O.toSubring hO
  have hφ : (algebraMap O K).comp φ = f := by ext; rfl
  have hint : IsIntegral O x := by
    refine ⟨p.map φ, hp.map φ, ?_⟩
    rw [eval₂_map, hφ, hpx]
  obtain ⟨y, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
  exact y.2

private lemma subringLeToSubring_4 {L F : Type} [Field L] [NumberField L] [Field F] [Algebra L F]
    (hM : 0 < M) (ρ : MvPolynomial (CharZeroDerivationRankGermData g M) L →ₐ[L] F) (b : CharZeroDerivationRankGermData g M)
    (O : ValuationSubring (intermediateFieldInProof_4 hM ρ))
    (hO : ∀ a : 𝓞 L, algebraMap L (intermediateFieldInProof_4 hM ρ) a ∈ O)
    (hb : ∀ c, expInProof_10 hM ρ c / expInProof_10 hM ρ b ∈ O) :
    subringInProof_118 hM ρ b ≤ O.toSubring := by
  rw [subringInProof_118, Subring.closure_le]
  rintro x (hx | ⟨c, rfl⟩)
  · exact xMemO_5 _ O hO hx
  · exact hb c

theorem hcoverHspan : TopFormModelCondition_3 := by
  intro hcover hspanImpl g
  obtain ⟨M₀, hOneBound_23, h⟩ := hspanImpl g
  refine ⟨M₀, hOneBound_23, fun M hM hdvd τ hτ L _ _ i y hy F _ _ ρ hρ m hm => ?_⟩
  obtain ⟨c, hc, hcs⟩ := h M hM hdvd τ hτ L i y hy F ρ hρ m hm
  let e := Fintype.equivFin (CharZeroDerivationRankGermData g M)
  refine ⟨c, Fintype.card (CharZeroDerivationRankGermData g M), fun k => subringInProof_118 hM ρ (e.symm k), hc,
    fun O hO => ?_, fun k => hcs _⟩
  obtain ⟨b, hb⟩ := hcover g M hM τ hτ L i F ρ hρ O
  refine ⟨e b, ?_⟩
  simpa only [Equiv.symm_apply_apply] using subringLeToSubring_4 hM ρ b O hO hb

end Arithmetic.AbelianHeights
