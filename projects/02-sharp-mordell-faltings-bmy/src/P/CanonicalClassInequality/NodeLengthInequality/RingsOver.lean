import P.CanonicalClassInequality.NodeLengthInequality.Points
import P.CanonicalClassInequality.NodeLengthInequality.ToFunMatrixZMod

noncomputable section

namespace Arithmetic.Parshin.CanonicalClassInequality

open Module FunctionFieldCurves IntermediateField Parshin.NodalReduction
open scoped NNReal Classical Matrix

namespace RangeBoundTopCondition_3

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F]
  {b : Valuation Ω ℝ≥0} {S : FintFieldAlgRedData L} {M : EtaleCoordinates Ω F S}

theorem valuationIdentityIdentity_97 (hC : CardInjectiveSupportMonomialPrimes) (hM : ValuationEtaleCoordinatesSlopePar b M) {γ : S.endInProof}
    (hR : ∀ f, f ∈ valuationSubringInProof_17 M γ ↔ M.v γ.1 f ≤ 1 ∧ γ.2.oneLeFinrank 0 (M.red γ.1 f)) {u : F} (h0 : u ≠ 0)
    (hu : u ∈ valuationSubringInProof_17 M γ) (hu' : u⁻¹ ∈ valuationSubringInProof_17 M γ) :
    M.v γ.1 u = 1 ∧ γ.2.valuationIdentity (M.red γ.1 u) = 0 := by
  obtain ⟨h1, h1Impl⟩ := (hR u).1 hu
  obtain ⟨h2, h2'⟩ := (hR _).1 hu'
  have hvImpl : M.v γ.1 u = 1 := by
    refine le_antisymm h1 ?_
    calc (1 : ℝ≥0) = M.v γ.1 (u * u⁻¹) := by rw [mul_inv_cancel₀ h0, map_one]
      _ = M.v γ.1 u * M.v γ.1 u⁻¹ := map_mul _ _ _
      _ ≤ M.v γ.1 u * 1 := by gcongr
      _ = M.v γ.1 u := mul_one _
  have hr : M.red γ.1 u ≠ 0 := (hM.toValuationAlgebraMapInjRedData.redIff h1).mp hvImpl
  refine ⟨hvImpl, ?_⟩
  rw [hM.toValuationAlgebraMapInjRedData.redIdentity_2 hvImpl] at h2'
  have a1 := (γ.2.valuationIdentityIff hr).mp h1Impl
  have a2 := (γ.2.valuationIdentityIff (inv_ne_zero hr)).mp h2'
  rw [γ.2.orderIdentity hC.unfoldVAdd hr] at a2
  omega

theorem valuationIdentityIdentity_85 (hC : CardInjectiveSupportMonomialPrimes) (hM : ValuationEtaleCoordinatesSlopePar b M) {γ : S.endInProof}
    (hR : ∀ f, f ∈ valuationSubringInProof_17 M γ ↔ M.v γ.1 f ≤ 1 ∧ γ.2.oneLeFinrank 0 (M.red γ.1 f)) {q g : F} {k : ℕ} (hq : q ≠ 0)
    (hg : g ≠ 0) (hvalImpl : (valuationSubringInProof_17 M γ).valuation q = (valuationSubringInProof_17 M γ).valuation (g * M.par γ ^ k)) :
    M.v γ.1 (q / g) = 1 ∧ γ.2.valuationIdentity (M.red γ.1 (q / g)) = k := by
  obtain ⟨valuationInProof_92, hpo, -⟩ := hM.par γ
  have hpr : M.red γ.1 (M.par γ) ≠ 0 := by
    intro h
    rw [h, PlaceImpl.valuationEqWithZero] at hpo
    exact zero_ne_one hpo
  have hpvImpl : M.v γ.1 (M.par γ) = 1 := (hM.toValuationAlgebraMapInjRedData.redIff valuationInProof_92.2.1).mpr hpr
  have hp0 : M.par γ ≠ 0 := by
    rintro h
    rw [h, map_zero] at hpvImpl
    exact zero_ne_one hpvImpl
  have hgp : g * M.par γ ^ k ≠ 0 := mul_ne_zero hg (pow_ne_zero _ hp0)
  have hu : q / (g * M.par γ ^ k) ∈ valuationSubringInProof_17 M γ := (comapIffValuation_5 _ hgp).mp hvalImpl.le
  have hu' : (q / (g * M.par γ ^ k))⁻¹ ∈ valuationSubringInProof_17 M γ := by
    rw [inv_div]
    exact (comapIffValuation_5 _ hq).mp hvalImpl.ge
  obtain ⟨huv, huo⟩ := valuationIdentityIdentity_97 hC hM hR (div_ne_zero hq hgp) hu hu'
  have e : q / g = M.par γ ^ k * (q / (g * M.par γ ^ k)) := by
    field_simp
  have hpk : M.v γ.1 (M.par γ ^ k) = 1 := by rw [map_pow, hpvImpl, one_pow]
  rw [e, map_mul, hpk, huv, mul_one]
  refine ⟨rfl, ?_⟩
  rw [hM.toValuationAlgebraMapInjRedData.polynomialIdentityIdentity γ.1 _ _ hpk.le huv.le, hM.toValuationAlgebraMapInjRedData.redIdentity_4 valuationInProof_92.2.1,
    hC.unfoldVAdd _ _ _ _ _ (pow_ne_zero _ hpr) ((hM.toValuationAlgebraMapInjRedData.redIff huv.le).mp huv),
    γ.2.orderIdentity_3 hC.unfoldVAdd hpr, hpo, huo]
  ring

end RangeBoundTopCondition_3

open RangeBoundTopCondition_3 in
theorem ringsOver : CountConditionCondition := by
  intro hK hLK L Ω F _ _ _ _ _ _ t hB X b S M hM P hP n k q G _ hq0Impl hG
  have hC := hK.aevalEqAlgebraMap
  have hRLeG := hLK.rings L Ω F t hB X b S M hM
  set D : EqnLocallyOpensToBaseData Ω F := evalLePow Ω q + n • X.K with hD
  have logLeFinrank : ∀ β ∈ P, ∑ᶠ (y) (_ : M.Over y β), y.valuationIdentity (q / G β) = 2 * k := by
    intro β hβ
    have hTopEqInr : S.topInProof β ∈ P ∨ S.topInProof (S.topInProof β) ∈ P := Or.inr (by rwa [S.hTopIdentity])
    obtain ⟨hG0Impl, setInProof_4, -, hvalImpl⟩ := hG β (Or.inl hβ)
    obtain ⟨hSuccIdentity_5, hHvalTop, -, hval'⟩ := hG (S.topInProof β) hTopEqInr
    obtain ⟨hv1, hPrimrecSuccIdentity⟩ := valuationIdentityIdentity_85 hC hM (hRLeG.2 β).1 hq0Impl hG0Impl hvalImpl
    obtain ⟨hv2Impl, hPrimrecSuccIdentity_2⟩ := valuationIdentityIdentity_85 hC hM (hRLeG.2 (S.topInProof β)).1 hq0Impl hSuccIdentity_5 hval'
    have hw : G (S.topInProof β) / G β ∈ valuationSubringInProof_17 M (S.topInProof β) :=
      ((hRLeG.2 (S.topInProof β)).2.2.2 _ (by rw [M.topIdentity_4]; exact setInProof_4)).1
    have hw' : (G (S.topInProof β) / G β)⁻¹ ∈ valuationSubringInProof_17 M (S.topInProof β) := by
      rw [inv_div]
      have := hHvalTop
      rw [S.hTopIdentity] at this
      exact ((hRLeG.2 (S.topInProof β)).2.2.2 _ this).1
    obtain ⟨hwv, hwo⟩ := valuationIdentityIdentity_97 hC hM (hRLeG.2 (S.topInProof β)).1 (div_ne_zero hSuccIdentity_5 hG0Impl) hw hw'
    have e : q / G β = q / G (S.topInProof β) * (G (S.topInProof β) / G β) := by
      field_simp
    have hOneIdentity_14 : M.v (S.topInProof β).1 (q / G β) = 1 := by rw [e, map_mul, hv2Impl, hwv, mul_one]
    have hslImpl := hM.slope β (q / G β) 1 1 (by rw [one_smul]; exact hv1) (by rw [one_smul]; exact hOneIdentity_14)
    rw [one_smul, hPrimrecSuccIdentity] at hslImpl
    simp only [hP hβ, ↓reduceIte] at hslImpl
    unfold EtaleCoordinates.Over at hslImpl ⊢
    rw [hslImpl, e, hM.toValuationAlgebraMapInjRedData.polynomialIdentityIdentity _ _ _ hv2Impl.le hwv.le,
      hC.unfoldVAdd _ _ _ _ _ ((hM.toValuationAlgebraMapInjRedData.redIff hv2Impl.le).mp hv2Impl) ((hM.toValuationAlgebraMapInjRedData.redIff hwv.le).mp hwv),
      hPrimrecSuccIdentity_2, hwo]
    ring
  have key : ∀ β ∈ P, ∑ y ∈ D.support, (if M.Over y β then D y else 0) = 2 * k := by
    intro β hβ
    obtain ⟨hG0Impl, -, hordImpl, -⟩ := hG β (Or.inl hβ)
    rw [← finsum_eq_sum_of_support_subset (fun y => if M.Over y β then D y else 0) ?_, ← logLeFinrank β hβ]
    · refine finsum_congr fun y => ?_
      rw [finsum_eq_if]
      split_ifs with h
      · rw [hD, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, valuationIdentityIdentity_4 hC.ratFunc_4 hq0Impl,
          y.valuationIdentityIdentity_2 hC.unfoldVAdd hq0Impl hG0Impl, hordImpl y h]
        ring
      · rfl
    · intro y hy
      rw [Function.mem_support] at hy
      split_ifs at hy
      · exact Finsupp.mem_support_iff.mpr hy
      · exact absurd rfl hy
  unfold sumInProof_4
  rw [← hD, Finsupp.sum]
  calc ∑ y ∈ D.support, (D y : ℝ) * ∑ β ∈ P with M.Over y β, M.lengthInProof β / 2
      = ∑ β ∈ P, M.lengthInProof β / 2 * ((∑ y ∈ D.support, (if M.Over y β then D y else 0) : ℤ) : ℝ) := by
        simp_rw [Finset.sum_filter, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun β _ => ?_
        push_cast
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ => ?_
        split_ifs <;> ring
    _ = ∑ β ∈ P, M.lengthInProof β / 2 * ((2 * k : ℤ) : ℝ) := Finset.sum_congr rfl fun β hβ => by rw [key β hβ]
    _ ≤ k * ∑ β ∈ P, M.lengthInProof β := by
        rw [Finset.mul_sum]
        refine le_of_eq (Finset.sum_congr rfl fun β _ => ?_)
        push_cast
        ring

end Arithmetic.Parshin.CanonicalClassInequality
