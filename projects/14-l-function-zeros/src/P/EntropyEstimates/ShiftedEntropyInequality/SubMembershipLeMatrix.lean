module
public import P.GaloisReductionEstimates.RationalBoxSums.ArtinLSeriesFilter
public import P.ResidueConePoints.ProfileLinks.ConeRevLeRange

public import P.EntropyEstimates.ShiftedEntropyInequality.SumBound
public import P.ResidueConePoints.PrimewiseSpans.ConeLeMatrix
public import P.EntropyEstimates.ShiftedEntropyInequality.ConeEqSubring
public import P.EntropyEstimates.ShiftedEntropyInequality.IndicatorIdentity
public import P.EntropyEstimates.ShiftedEntropyInequality.LamNonneg
public import P.EntropyEstimates.ShiftedEntropyInequality.Fract
public import P.GaloisReductionEstimates.RationalBoxSums.ArtinLSeriesFilter
public import P.ResidueConePoints.ProfileLinks.ConeRevLeRange

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.Filter.SubfieldMassSubConeData

open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.PrimePowerModules RadialMetricAction ArtinLSeries.ProjectiveLineCones

variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} [W.IsDense] {D : PrimeDigitModel W} (S : PrimePowerFiltrationSystem D) {r n : ℕ}

open Polynomial in
private theorem subMembershipLeMatrix_5 (hW : ZeroFreeHalfPlane.IooCondition) (hp : 7 ≤ p) (hn : 1 ≤ n) (hrn : r ≤ n)
    {κ : ℕ} {Z : MixedSampleSpace → Fin κ → Fin (r + 1) → ZMod (p ^ n)} (hZImpl : IsUniformLocal Z)
    {ε : ℝ} (hε : 0 < ε) {subMembership : ℝ≥0} (hlev : 1 ≤ subMembership)
    {𝒥 : Set ℝ} (measurableSetInProof_35 : MeasurableSet 𝒥) (hsub : Set.Ioc (ε * subMembership) (subMembership : ℝ) ⊆ 𝒥) (hIooIdentity : 𝒥 ⊆ windowRange p)
    {U : Set ℝ} (hU : MeasurableSet U) (hUsubImpl : U ⊆ Set.Ioc (ε * subMembership) (subMembership : ℝ))
    {e : Fin 3 → ℤ} (he : ∀ μ ∈ U, ev (μ / subMembership) = e ∧ 0 < matrixInProof_16 (μ / subMembership))
    {f g : (ZMod p)[X]} {e' : Fin 3 → ℕ} {t : SpecAlgebraicClosureCarrier} (intermediateFieldAdjoin_53 : ToNNRealCoeCastSuccTheory.SubringValuationCondition p f g e' t)
    (heImpl : ∀ v, (e' v : ℤ) ≤ e v) (hsum : ∑ v, e v + 2 * ((maxNatDegree f g : ℕ) : ℤ) + 1 ≤ 2 * ∑ v, (e' v : ℤ)) :
    subMembership * r * κ * coneInProof_9 p n (artinLSeriesFilter_6 r U) + κ * (subringInProof_13 r : ℝ) * subMembership * ∫ μ in U, matrixInProof_16 (μ / subMembership) / μ ≤
      conePairing (fibZMod p (onePointZMod_16 p) (fun x => boxSum Finset.univ fun k : Fin κ =>
               coneRev S n ((subMembership * (coeffGt (idealInclusion_2 p x)).toNNReal) • coneInProof_6 r r (𝒥.indicator fun _ => (1 : ℝ≥0)))
                 (fun ω => Z ω k) (mulEqZero (idealInclusion_2 p x))) (SpecAlgebraicClosureCarrier.idealInclusion p (some 0)))
        (spanUniv_28 S n (artinLSeriesFilter_6 r U) Z t) := by
  have hHexists : (0 : ℝ) < subMembership := by
    have : (1 : ℝ) ≤ subMembership := by exact_mod_cast hlev
    linarith
  have hUInclusion_2 : U ⊆ windowRange p := fun μ hμ => hIooIdentity (hsub (hUsubImpl hμ))
  have hT := fun v : Fin 3 => ToNNRealCoeCastSuccTheory.indicatorIdentity_27 (p := p) hrn measurableSetInProof_35 (subMembership * (coeffGt v).toNNReal) (e' v)
  have hPolynomialMembership : (fun x => boxSum Finset.univ fun k : Fin κ =>
      coneRev S n ((subMembership * (coeffGt (idealInclusion_2 p x)).toNNReal) • coneInProof_6 r r (𝒥.indicator fun _ => (1 : ℝ≥0)))
        (fun ω => Z ω k) (mulEqZero (idealInclusion_2 p x))) =
      fun x => spanUniv_28 S n (coneInProof_6 r r (ToNNRealCoeCastSuccTheory.indicatorMin_2 (subMembership * (coeffGt (idealInclusion_2 p x)).toNNReal) (e' (idealInclusion_2 p x)) 𝒥) +
        coneInProof_6 r r (ToNNRealCoeCastSuccTheory.indicatorToNNReal_3 (subMembership * (coeffGt (idealInclusion_2 p x)).toNNReal) (e' (idealInclusion_2 p x)) 𝒥)) Z (mulEqZero (idealInclusion_2 p x)) := by
    funext x
    rw [spanUniv_28, (hT (idealInclusion_2 p x)).2.2.2.2.2.2.1]
  rw [hPolynomialMembership]
  obtain ⟨-, -, torsionPoints, hENNRealGt, hσ, hyyInProof⟩ := ToNNRealCoeCastSuccTheory.coneEqSubring (n := n) hW hrn hU hUInclusion_2 (hT 0).2.2.2.2.2.2.2.1
  have hB := ToNNRealCoeCastSuccTheory.coneLeMatrix_10 S hW hp hn hZImpl intermediateFieldAdjoin_53 hσ hyyInProof
    (fun v => coneInProof_6 r r (ToNNRealCoeCastSuccTheory.indicatorMin_2 (subMembership * (coeffGt v).toNNReal) (e' v) 𝒥))
    (fun v => coneInProof_6 r r (ToNNRealCoeCastSuccTheory.indicatorToNNReal_3 (subMembership * (coeffGt v).toNNReal) (e' v) 𝒥))
    (fun v => (hT v).1) (fun v => (hT v).2.1) (fun v => (hT v).2.2.1) (fun v => (hT v).2.2.2.1)
    (fun v => (hT v).2.2.2.2.1) (fun v h => (hT v).2.2.2.2.2.1 h)
  refine le_trans ?_ hB
  have hg : ∀ v, coneInProof_3 p n (coneInProof_6 r r (ToNNRealCoeCastSuccTheory.indicatorMin_2 (subMembership * (coeffGt v).toNNReal) (e' v) 𝒥)) (artinLSeriesFilter_6 r U) =
      ((r : ℝ) * ((r : ℝ) * (r + 1) / 2) + subringInProof_13 r) / 2 *
        ∫ μ in U, (ToNNRealCoeCastSuccTheory.indicatorMin_2 (subMembership * (coeffGt v).toNNReal) (e' v) 𝒥 μ : ℝ) / μ :=
    fun v => (ToNNRealCoeCastSuccTheory.coneEqSubring (n := n) hW hrn hU hUInclusion_2 (hT v).2.2.2.2.2.2.2.1).1
  have hG : ∀ v, coneRev_3 p n (coneInProof_6 r r (ToNNRealCoeCastSuccTheory.indicatorToNNReal_3 (subMembership * (coeffGt v).toNNReal) (e' v) 𝒥)) (artinLSeriesFilter_6 r U) =
      ((r : ℝ) * ((r : ℝ) * (r + 1) / 2) - subringInProof_13 r) / 2 *
        ∫ μ in U, (ToNNRealCoeCastSuccTheory.indicatorToNNReal_3 (subMembership * (coeffGt v).toNNReal) (e' v) 𝒥 μ : ℝ) / μ :=
    fun v => (ToNNRealCoeCastSuccTheory.coneEqSubring (n := n) hW hrn hU hUInclusion_2 (hT v).2.2.2.2.2.2.2.2).2.1
  have argumentInProof_4 := ToNNRealCoeCastSuccTheory.lamNonneg_3 (subMembership := subMembership) (by exact_mod_cast hHexists) (b := ε * subMembership) (mul_pos hε hHexists) hU hUsubImpl
    (fun μ hμ => hsub (hUsubImpl hμ)) he heImpl hsum ((r : ℝ) * ((r : ℝ) * (r + 1) / 2)) (subringInProof_13 r) (Nat.cast_nonneg _)
  have hk := mul_le_mul_of_nonneg_left argumentInProof_4 (Nat.cast_nonneg (α := ℝ) κ)
  simp only [hg, hG, torsionPoints, hENNRealGt]
  convert hk using 1 <;> ring

theorem subMembershipLeMatrix_2 (hW : ZeroFreeHalfPlane.IooCondition) (hp : 7 ≤ p) (hrp : r < p) (hn : 1 ≤ n) (hrn : r ≤ n)
    {κ : ℕ} {Z : MixedSampleSpace → Fin κ → Fin (r + 1) → ZMod (p ^ n)} (hZImpl : IsUniformLocal Z)
    {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1 / 10) (hPStrictBound : 20 / ε < p) {subMembership : ℝ≥0} (hlev : 1 ≤ subMembership)
    {𝒥 : Set ℝ} (measurableSetInProof_35 : MeasurableSet 𝒥) (hsub : Set.Ioc (ε * subMembership) (subMembership : ℝ) ⊆ 𝒥) (hIooIdentity : 𝒥 ⊆ windowRange p)
    {U : Set ℝ} (hU : MeasurableSet U)
    (hUsubImpl : U ⊆ Set.Ioc ((subMembership : ℝ) / 2) subMembership) (hD : ∀ μ ∈ U, 0 < matrixInProof_16 (μ / subMembership)) :
    subMembership * r * κ * coneInProof_9 p n (artinLSeriesFilter_6 r U) + κ * (subringInProof_13 r : ℝ) * subMembership * ∫ μ in U, matrixInProof_16 (μ / subMembership) / μ ≤
      conePairing (fibZMod p (onePointZMod_16 p) (fun x => boxSum Finset.univ fun k : Fin κ =>
               coneRev S n ((subMembership * (coeffGt (idealInclusion_2 p x)).toNNReal) • coneInProof_6 r r (𝒥.indicator fun _ => (1 : ℝ≥0)))
                 (fun ω => Z ω k) (mulEqZero (idealInclusion_2 p x))) (SpecAlgebraicClosureCarrier.idealInclusion p (some 0)))
        (spanUniv_28 S n (artinLSeriesFilter_6 r U) Z (some 0)) := by
  have hHexists : (0 : ℝ) < subMembership := by
    have : (1 : ℝ) ≤ subMembership := by exact_mod_cast hlev
    linarith
  obtain ⟨intermediateFieldAdjoin_53, hdegImpl⟩ := ToNNRealCoeCastSuccTheory.zModEqOne_19 hp
  have hIocIdentity_3 : U ⊆ Set.Ioc (ε * subMembership) (subMembership : ℝ) := fun μ hμ =>
    ⟨lt_of_le_of_lt (by nlinarith) (hUsubImpl hμ).1, (hUsubImpl hμ).2⟩
  refine subMembershipLeMatrix_5 S hW hp hn hrn hZImpl hε hlev measurableSetInProof_35 hsub hIooIdentity hU hIocIdentity_3 (e := fun _ => 1) (fun μ hμ => ⟨?_, hD μ hμ⟩)
    intermediateFieldAdjoin_53 (fun _ => le_rfl) ?_
  · funext v
    apply oneIdentity_113
    have h1 := (hUsubImpl hμ).1
    rw [lt_div_iff₀ hHexists]
    linarith
  · rw [hdegImpl]
    simp

theorem subMembershipLeMatrix (hW : ZeroFreeHalfPlane.IooCondition) (hp : 7 ≤ p) (hrp : r < p) (hn : 1 ≤ n) (hrn : r ≤ n)
    {κ : ℕ} {Z : MixedSampleSpace → Fin κ → Fin (r + 1) → ZMod (p ^ n)} (hZImpl : IsUniformLocal Z)
    {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1 / 10) (hPStrictBound : 20 / ε < p) {subMembership : ℝ≥0} (hlev : 1 ≤ subMembership)
    {𝒥 : Set ℝ} (measurableSetInProof_35 : MeasurableSet 𝒥) (hsub : Set.Ioc (ε * subMembership) (subMembership : ℝ) ⊆ 𝒥) (hIooIdentity : 𝒥 ⊆ windowRange p)
    {U : Set ℝ} (hU : MeasurableSet U)
    (hUsubImpl : U ⊆ Set.Ioc (ε * subMembership) (2 / 5 * subMembership)) {e : Fin 3 → ℤ} (he : ∀ μ ∈ U, ev (μ / subMembership) = e)
    (hD : ∀ μ ∈ U, 0 < matrixInProof_16 (μ / subMembership)) :
    ∃ t : SpecAlgebraicClosureCarrier, subMembership * r * κ * coneInProof_9 p n (artinLSeriesFilter_6 r U) + κ * (subringInProof_13 r : ℝ) * subMembership * ∫ μ in U, matrixInProof_16 (μ / subMembership) / μ ≤
      conePairing (fibZMod p (onePointZMod_16 p) (fun x => boxSum Finset.univ fun k : Fin κ =>
               coneRev S n ((subMembership * (coeffGt (idealInclusion_2 p x)).toNNReal) • coneInProof_6 r r (𝒥.indicator fun _ => (1 : ℝ≥0)))
                 (fun ω => Z ω k) (mulEqZero (idealInclusion_2 p x))) (SpecAlgebraicClosureCarrier.idealInclusion p (some 0)))
        (spanUniv_28 S n (artinLSeriesFilter_6 r U) Z t) := by
  have hHexists : (0 : ℝ) < subMembership := by
    have : (1 : ℝ) ≤ subMembership := by exact_mod_cast hlev
    linarith
  have hIocIdentity_3 : U ⊆ Set.Ioc (ε * subMembership) (subMembership : ℝ) := fun μ hμ =>
    ⟨(hUsubImpl hμ).1, le_trans (hUsubImpl hμ).2 (by nlinarith)⟩
  rcases Set.eq_empty_or_nonempty U with hU0Impl | ⟨μ₀, hμ₀⟩
  · obtain ⟨intermediateFieldAdjoin_53, hdegImpl⟩ := ToNNRealCoeCastSuccTheory.zModEqOne_19 hp
    refine ⟨some 0, subMembershipLeMatrix_5 S hW hp hn hrn hZImpl hε hlev measurableSetInProof_35 hsub hIooIdentity hU hIocIdentity_3 (e := fun _ => 1)
      (fun μ hμ => by rw [hU0Impl] at hμ; exact absurd hμ (Set.notMem_empty μ)) intermediateFieldAdjoin_53 (fun _ => le_rfl) ?_⟩
    rw [hdegImpl]
    simp
  have hx : 0 < μ₀ / subMembership := div_pos (lt_trans (mul_pos hε hHexists) (hUsubImpl hμ₀).1) hHexists
  have hex : ev (μ₀ / subMembership) = e := he μ₀ hμ₀
  have hA : ∀ v, 0 ≤ A v := fun v => by fin_cases v <;> norm_num [A]
  have hfl : ∀ v, 0 ≤ ⌊A v / (μ₀ / subMembership)⌋ := fun v => Int.floor_nonneg.2 (div_nonneg (hA v) hx.le)
  have he1 : ∀ v, 1 ≤ e v := by
    intro v
    rw [← hex]
    unfold ev
    have := Finset.sum_nonneg (s := Finset.univ.erase v) (fun v' _ => hfl v')
    linarith
  have heN : ∀ v, (((e v).toNat : ℕ) : ℤ) = e v := fun v => Int.toNat_of_nonneg (by linarith [he1 v])
  have hF0 : 0 ≤ ∑ v, ⌊A v / (μ₀ / subMembership)⌋ := Finset.sum_nonneg fun v _ => hfl v
  have hd : (((∑ v, ⌊A v / (μ₀ / subMembership)⌋ + 1).toNat : ℕ) : ℤ) = ∑ v, ⌊A v / (μ₀ / subMembership)⌋ + 1 :=
    Int.toNat_of_nonneg (by linarith)
  have hInfinitePlaceEqFinrank : ∑ v, e v = 2 * ∑ v, ⌊A v / (μ₀ / subMembership)⌋ + 3 := by rw [← hex]; exact sumIdentity_422 _
  have hSumBoundLePow : ∑ v, (e v).toNat = 2 * (∑ v, ⌊A v / (μ₀ / subMembership)⌋ + 1).toNat + 1 := by
    have : ((∑ v, (e v).toNat : ℕ) : ℤ) = ((2 * (∑ v, ⌊A v / (μ₀ / subMembership)⌋ + 1).toNat + 1 : ℕ) : ℤ) := by
      push_cast
      rw [Finset.sum_congr rfl (fun v _ => heN v), hInfinitePlaceEqFinrank, hd]
      ring
    exact_mod_cast this
  have pairInProof_27 : ∀ v v', v ≠ v' → (∑ v, ⌊A v / (μ₀ / subMembership)⌋ + 1).toNat < (e v).toNat + (e v').toNat := by
    intro v v' h
    have h1 := sumLtAdd hx h
    rw [hex] at h1
    have : (((∑ v, ⌊A v / (μ₀ / subMembership)⌋ + 1).toNat : ℕ) : ℤ) < (((e v).toNat + (e v').toNat : ℕ) : ℤ) := by
      push_cast
      rw [heN, heN, hd]
      exact h1
    exact_mod_cast this
  obtain ⟨f, g, e', t, intermediateFieldAdjoin_53, hle, hsum'⟩ := ToNNRealCoeCastSuccTheory.sumBound_116 hp (fun v => (e v).toNat) _ hSumBoundLePow pairInProof_27
  refine ⟨t, subMembershipLeMatrix_5 S hW hp hn hrn hZImpl hε hlev measurableSetInProof_35 hsub hIooIdentity hU hIocIdentity_3 (e := e)
    (fun μ hμ => ⟨he μ hμ, hD μ hμ⟩) intermediateFieldAdjoin_53 (fun v => ?_) ?_⟩
  · rw [← heN v]
    exact_mod_cast hle v
  · have h2 : ((∑ v, (e v).toNat + 2 * maxNatDegree f g + 1 : ℕ) : ℤ) ≤ ((2 * ∑ v, e' v : ℕ) : ℤ) := by
      exact_mod_cast hsum'
    push_cast at h2
    rw [Finset.sum_congr rfl (fun v _ => heN v)] at h2
    exact h2

end ArtinLSeries.Filter.SubfieldMassSubConeData
