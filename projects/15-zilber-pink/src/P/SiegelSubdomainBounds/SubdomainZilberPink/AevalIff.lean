import P.SiegelSubdomainBounds.SubdomainZilberPink.VanishingIdealLie
import P.InvariantKernelsAndNorms.SymplecticHeckeMatrices.SndInvRelIndex
import P.SiegelSubdomainBounds.SubdomainZilberPink.XMemT

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.B.TransLeTransEqTheory
open Matrix PureShimura PureShimura.L PureShimura.InvariantKernel PureShimura.InvariantKernel.R
open SiegelModularVarieties (Pt matrixSymplecticGroup idealMvPowerSeries_2 pNeEval ofRealIdentity matrixInProof_17 matrixInProof_33 SubringIsHomogeneousOneData coefficientNormInProof_2 zmultiplesInProof)
open SiegelOptimalBounds (E Le)
open W (subgroupRingAut matrixInProof_6)
open SiegelModularVarieties.MumfordTateBounds.T (mulIdentity_21 mulEqOne_13 matrixIff)
variable {g R : ℕ}

theorem countableLeIntermediateField {σ : Pt g} (h : σ ∈ pNeEval g) (subIsSymm : (matrixInProof_17 σ)ᵀ = matrixInProof_17 σ) {W : matrixSymplecticGroup g ℝ} (s : SubringIsHomogeneousOneData W) :
    (matrixInProof_17 σ)⁻¹ * Wᵀ * matrixInProof_17 σ = ofRealIdentity σ * W * ofRealIdentity σ := ext_iff_trace_mul_right.2 fun Y => by
  rw [← SiegelModularVarieties.MumfordTateBounds.T.countableLeIntermediateField coefficientNormInProof_2 h s, ← trace_transpose (Yᵀ * _)]
  simp only [transpose_mul, transpose_transpose, subIsSymm, mul_assoc]
theorem logHeightBound (s4Impl : SiegelModularVarieties.ContainsSpecialLinearSubmodule_3) (cardGt : SiegelModularVarieties.ContainsSpecialLinearCardCondition_14) (b : SiegelOptimalBounds.ContainsSpecialLinearImpl R) (fractionRingAlgebraMap : ArithmeticActionSubmoduleCondition g R) (matrixGeneralLinearGroup_2 : g ≤ R) : ∀ σ ∈ pNeEval g, ∃ δ : SiegelModularVarieties.submoduleAddSubmonoid g,
    ∀ (ι : Type) (A : ι → matrixSymplecticGroup g ℤ) (ν : ℝ), 0 < ν → (∀ u, SubringIsHomogeneousOneData (matrixInProof_33 (A u)) ∧ dNotMemAdjoin (ofRealIdentity σ) (matrixInProof_33 (A u)) ≤ ν ∧
      ofRealIdentity σ * matrixInProof_33 (A u) * ofRealIdentity σ ∈ Submodule.span ℝ (Set.range fun u => matrixInProof_33 (A u))) →
        ∀ u i j, |((δ.1 * A u * δ⁻¹.1) i j : ℝ)| ≤ E 7 R * ν := fun σ hσ => by
  obtain ⟨c, c0, c1, fractionRingAlgebraMap⟩ := fractionRingAlgebraMap
  obtain ⟨a, a1, a0, s4Impl⟩ := s4Impl g c c0 R b matrixGeneralLinearGroup_2 c1
  obtain ⟨C, C1, cardGt⟩ := cardGt (idealMvPowerSeries_2 g) a a0 (E 2 R) (b.E 2) (by
    rw [Fintype.card_sum, Fintype.card_fin]
    exact SiegelOptimalBounds.polynomialIdentity_2 b (Le.add (.subInProof_2 (SiegelOptimalBounds.cardLeMinpoly 1 matrixGeneralLinearGroup_2)) (.subInProof_2 (SiegelOptimalBounds.cardLeMinpoly 1 matrixGeneralLinearGroup_2)))) a1
  rw [SiegelOptimalBounds.addIdentity_3] at C1
  obtain ⟨δ, r⟩ := fractionRingAlgebraMap σ hσ
  refine ⟨δ, fun ι A ν hValuePos_28 h u i j => le_trans ?_ (mul_le_mul_of_nonneg_right C1 hValuePos_28.le)⟩
  have w := (s4Impl _ r).1
  have t : ∀ u, matrixInProof_33 (δ.1 * A u * δ⁻¹.1) = matrixInProof_33 δ.1 * matrixInProof_33 (A u) * matrixInProof_33 δ⁻¹.1 := fun u => by rw [mulIdentity_21, mulIdentity_21]
  have k : ∀ u, (matrixInProof_17 (SiegelModularVarieties.arithmeticActionImpl δ.1 σ))⁻¹ * (matrixInProof_33 (δ.1 * A u * δ⁻¹.1))ᵀ * matrixInProof_17 (SiegelModularVarieties.arithmeticActionImpl δ.1 σ) =
      matrixInProof_33 δ.1 * (ofRealIdentity σ * matrixInProof_33 (A u) * ofRealIdentity σ) * matrixInProof_33 δ⁻¹.1 := fun u => by
    rw [t, countableLeIntermediateField r.1 w.1 (SiegelModularVarieties.MumfordTateBounds.T.conjIdentity_2 δ (h u).1), SiegelModularVarieties.MumfordTateBounds.T.toRIdentity zmultiplesInProof δ hσ]
    simp only [mul_assoc, ← mul_assoc (matrixInProof_33 δ⁻¹.1) (matrixInProof_33 δ.1), mulEqOne_13, one_mul]
  refine cardGt _ _ ν (Set.range fun u => δ.1 * A u * δ⁻¹.1) w hValuePos_28 ?_ _ ⟨u, rfl⟩ ?_ i j
  · rintro _ ⟨u, rfl⟩
    refine le_trans (le_of_eq ?_) (h u).2.1
    show ((matrixInProof_33 (δ.1 * A u * δ⁻¹.1))ᵀ * _ * matrixInProof_33 (δ.1 * A u * δ⁻¹.1) * _).trace = _
    rw [trace_mul_comm, ← mul_assoc, ← mul_assoc, k, t, ← mul_assoc, trace_mul_comm _ (matrixInProof_33 δ⁻¹.1), dNotMemAdjoin]
    simp only [mul_assoc, ← mul_assoc (matrixInProof_33 δ⁻¹.1) (matrixInProof_33 δ.1), mulEqOne_13, one_mul]
  · show _ * (matrixInProof_33 (δ.1 * A u * δ⁻¹.1))ᵀ * _ ∈ _
    rw [k]
    exact Submodule.mem_comap.1 ((Submodule.span_le (p := Submodule.comap
      (LinearMap.mulRight ℝ (matrixInProof_33 δ⁻¹.1) ∘ₗ LinearMap.mulLeft ℝ (matrixInProof_33 δ.1)) _)).2 (by
        rintro _ ⟨v, rfl⟩
        exact Submodule.subset_span ⟨_, ⟨v, rfl⟩, t v⟩) (h u).2.2)
theorem cardBound_12 {G ι : Type} [Group G] [Fintype ι] (H K : Subgroup G) (P : ℕ) (d : K → ι → ℤ) (b : ∀ a i, |(d a i : ℝ)| ≤ P)
    (k : ∀ a b, d a = d b → a.1 * b.1⁻¹ ∈ H) :
    ∃ T : Finset G, T.card ≤ (2 * P + 1) ^ Fintype.card ι ∧ ∀ γ ∈ K, ∃ t ∈ T, t⁻¹ * γ ∈ H := by
  classical
  obtain ⟨i1Impl, i2Impl⟩ := comapDistinct H K P d b k
  have : Finite (K ⧸ H.subgroupOf K) := Nat.finite_of_card_ne_zero i1Impl.ne'
  have := Fintype.ofFinite (K ⧸ H.subgroupOf K)
  refine ⟨Finset.univ.image fun p : K ⧸ H.subgroupOf K => (p.out : K).1,
    Finset.card_image_le.trans (Nat.card_eq_fintype_card.symm.trans_le i2Impl), fun γ m => ⟨_, Finset.mem_image_of_mem _
      (Finset.mem_univ (QuotientGroup.mk ⟨γ, m⟩)), ?_⟩⟩
  exact (QuotientGroup.eq (s := H.subgroupOf K)).1 (QuotientGroup.out_eq' (QuotientGroup.mk (⟨γ, m⟩ : K)))
theorem aevalIff_3 {D : Dt} {B : ℕ} {q : ℚ} {l : FlipCondition D.n ℚ} {r : Fin D.n → matrixSymplecticGroup g ℚ} {τ : MatrixMvPolynomialCondition D.n ℝ → Pt g} {y : MatrixMvPolynomialCondition D.n ℝ}
    (h : submonoidEnd_2 D l r τ B q) (fx : ∀ v, matrixInProof_6 l *ᵥ v = v) (hy : y ∈ subgroupRingAut D (matrixInProof_6 l)) (v : MatrixMvPolynomialCondition D.n ℝ) :
    ofRealIdentity (τ y) * continuousLinearMapProj_2 r v * ofRealIdentity (τ y) = continuousLinearMapProj_2 r (-(v + (2 : ℝ) • ad D.L ℝ y *ᵥ ad D.L ℝ y *ᵥ v)) := by
  rw [map_neg, map_add, map_smul, ← mvPolynomialIdentity_40 h hy (fx (ad D.L ℝ y *ᵥ v))]
  exact xMemT ((coefficientNormInProof_2 g).1 _ (mvPolynomialPolynomial_3 h hy)).1 (mvPolynomialIdentity_40 h hy (fx v))

end PureShimuraBounds.B.TransLeTransEqTheory
