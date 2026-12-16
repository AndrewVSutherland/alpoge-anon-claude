import P.FunctionFieldValuations.LaurentExpansions.Points

noncomputable section
namespace Arithmetic.FunctionFieldValuations.LaurentExpansions
open AlgebraicFunctionFields.V WithZero SmoothCurve SmoothCurve.NodalFamilyLemmas SmoothCurve.FamilyHeightBounds SubringMapsCondition
open scoped Classical

namespace EqOfDivEqOneDeriveTheory
variable {K L : Type} [Field K] [Field L] [Algebra K L]

theorem presheafMemLocalRing (U : ValuationSubring L) {γ : L} (h : γ ≠ 0) (κ : L) : κ / γ ∈ U ↔ U.valuation κ ≤ U.valuation γ := by
  rw [← U.valuation_le_one_iff, map_div₀, div_le_one₀ (zero_lt_iff.2 ((map_ne_zero _).2 h))]

theorem polynomialIdentity_2 (U : ValuationSubring L) {η κ γ : L} (n : ℕ) (h : κ ≠ 0) (a : η / κ ^ n ∈ U) (b : κ / γ ∈ U) :
    η / γ ^ n ∈ U := by
  have : η / γ ^ n = η / κ ^ n * (κ / γ) ^ n := by
    rw [div_pow, div_mul_div_cancel₀ (pow_ne_zero _ h)]
  exact this ▸ mul_mem a (pow_mem b n)

theorem powLeOne_28 [IsAlgClosed K] [submoduleInProof_4 K L] {Φ : WeilFamily} {d : Derivation K L L} {S : NumberFieldCloseLogHeightSetupData Φ d} {m : ℕ}
    {y : Fin m → valuationSubringInProof K L} (hy : Function.Injective y) (low : SubmoduleCondition S y) (d0 : d ≠ 0) {C : Dv K L} (hC : ValuationSubringValuationIdentity d C)
    {n : ℕ} {η : L} (hη : η ∈ pImpl (n • (C + ∑ j, mvPolynomialEqAeval (y j)))) (P : valuationSubringInProof K L) :
    ∃ κ ≠ 0, BGtIsAdmissibleSubData S {z | P.1 z ≤ 1} κ ∧ P.1 (η / κ ^ n) ≤ 1 := by
  obtain ⟨u1, primrecGtUnpair, u0⟩ := P.withZeroIdentity
  have du := (isSeparableMapDivNe d0 P primrecGtUnpair).1
  have e : P.1 (d P.u) = exp (C P) := by rw [hC P, P.subtypeIdentity du]
  have key : ∀ κ ≠ 0, P.1 κ = exp ((C + ∑ j, mvPolynomialEqAeval (y j)) P) → P.1 (η / κ ^ n) ≤ 1 := fun κ mvPolynomialInProof hk => by
    rw [map_div₀, map_pow, div_le_one₀ (pow_pos (zero_lt_iff.2 ((map_ne_zero _).2 mvPolynomialInProof)) _), hk, ← exp_nsmul]
    exact withZeroIff.1 hη P
  by_cases hP : P ∈ Set.range y
  · obtain ⟨j, rfl⟩ := hP
    refine ⟨_, div_ne_zero du u0, low.2 j _, key _ (div_ne_zero du u0) ?_⟩
    rw [map_div₀, e, u1, ← exp_sub, Finsupp.add_apply, Finsupp.finsetSum_apply,
      Finset.sum_eq_single j (fun i _ ne => Finsupp.single_eq_of_ne (hy.ne ne).symm) (by simp)]
    simp
  · refine ⟨_, du, low.1 P _ (by rw [u1, ← exp_zero, exp_le_exp]; omega), key _ du ?_⟩
    rw [e, Finsupp.add_apply, Finsupp.finsetSum_apply,
      Finset.sum_eq_zero fun i _ => Finsupp.single_eq_of_ne fun c => hP ⟨i, c.symm⟩, add_zero]

end EqOfDivEqOneDeriveTheory
open EqOfDivEqOneDeriveTheory

theorem powBoundCardGt (h : ValuationSubringData) : LaurentExpansions.ContainsSpecialLinearNumberField := by
  intro K L _ _ _ _ _ _ W hW Φ d S m x y ap hg low
  obtain ⟨differentiableOnIdentity, hs⟩ := (h.basic K L W hW).2.2.2.2 x
  have rat : ∀ V : ValuationSubring L, (∀ a ∈ W, algebraMap K L a ∈ V) → RationalPointInProof V := fun V hV q => by
    rw [← map_ratCast (algebraMap K L)]
    exact hV _ (hW q)
  have hU : RationalPointInProof (bijectiveKer W x) := rat _ fun a => (differentiableOnIdentity a).2
  obtain ⟨s, γ, sU, ⟨x₀, m₀, d₀⟩, lw⟩ := h.valuationInProof_19 K L Φ d S _ hU
  have d0 : d ≠ 0 := fun e => d₀ (by simp [e])
  obtain ⟨C, hC⟩ := existsAevalIdentityFin d0
  obtain ⟨Δ, good, wi, η, hη, one, all⟩ := h.valuationSubringInProof_64 K L W hW m x y d C ap hg d0 hC
  refine ⟨Δ, good, wi, ?_⟩
  have hValuePos_30 : γ ≠ 0 := (lw _ hU sU).1.1
  have mvPolynomialSubring : {z | x.1 z ≤ 1 ∧ x.ev z ∈ (W : Set K)} = (bijectiveKer W x : Set L) := Set.ext fun z => (hs z).2.1.symm
  have main : η / γ ^ 16 ∈ bijectiveKer W x := by
    refine h.valuationInProof_25 K L W hW _ s _ differentiableOnIdentity sU ⟨x₀, m₀, transcendentalIffRange.2 ?_⟩ (fun O o overSpec_2 => ?_) fun V sV t mt mv => ?_
    · rintro ⟨c, rfl⟩
      exact d₀ (d.map_algebraMap c)
    · by_cases top : O = ⊤
      · exact top ▸ ValuationSubring.mem_top _
      obtain ⟨P, hP⟩ := coeffIdentity_11 O top o
      obtain ⟨κ, mvPolynomialInProof, un, le⟩ := powLeOne_28 ap.2 low d0 hC hη P
      have oMembership : {z | P.1 z ≤ 1} = (O : Set L) := Set.ext fun z => (hP z).symm
      exact polynomialIdentity_2 O 16 mvPolynomialInProof ((hP _).2 le) ((presheafMemLocalRing O hValuePos_30 κ).2
        ((h.valuationSubringInProof_45 K L Φ d S O γ κ (lw O (rat O fun a _ => o a) overSpec_2).1).1 (oMembership ▸ un)))
    · exact polynomialIdentity_2 V.V 16 (h.derive K L W hW d d0 V t mv).1 (all V t mv)
        ((presheafMemLocalRing _ hValuePos_30 _).2 ((lw _ (rat _ fun a => (V.above a).2) sV).2 t mt))
  rw [SignIdentityWittVectorCondition, mvPolynomialSubring, h.valuationSubringInProof_45 K L Φ d S _ γ _ (lw _ hU sU).1,
    ← pow_le_pow_iff_left₀ zero_le zero_le (by omega : 16 ≠ 0), ← map_pow, ← map_pow _ γ]
  rw [map_div₀] at one
  rw [← eq_of_div_eq_one one]
  exact (presheafMemLocalRing _ (pow_ne_zero _ hValuePos_30) _).1 main

end Arithmetic.FunctionFieldValuations.LaurentExpansions
