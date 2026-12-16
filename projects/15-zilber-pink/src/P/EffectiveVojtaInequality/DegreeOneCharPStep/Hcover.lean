import P.EffectiveVojtaInequality.DegreeOneTransfer.EffectiveFormLiftCondition
import P.EffectiveFunctionFields.DivisorialForms.IterateIterateSuccApply
import P.EffectiveVojtaInequality.DegreeOneCharPStep.LogIdentity
import P.EffectiveVojtaInequality.DegreeOneTransfer.Arithmetic

noncomputable section
namespace Arithmetic.V.EffectiveForm.ModelProximityRelations
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial NumberField Module AbcStatement Arithmetic.WittVectorMethod.RationalPointInProof Arithmetic.V.DegreeOneTransfer Height
open Arithmetic.modularFormCard (varLocalHeight logDiscr)
open Fintype (card)

namespace EffectiveFormLiftCondition

def hcoverInProof (G : ℕ → ℕ) (g : ℕ) : ℕ := (g + 1) * (1 + G g * (g + 1) ^ 2 + g * (g + 1)) + G g * (g + 1) ^ 2

theorem addLeMax_3 {G : ℕ → ℕ} (hG : ValuationCondition G) {i j b x y : ℕ} (hx : x ≤ G^[i] b) (hy : y ≤ G^[j] b) :
    x + y ≤ G^[max i j + 1] b ∧ x * y ≤ G^[max i j + 1] b :=
  ⟨hG.add_memInProof (hG.up hx (le_max_left _ _)) (hG.up hy (le_max_right _ _)),
    hG.mulLeMax (hG.up hx (le_max_left _ _)) (hG.up hy (le_max_right _ _))⟩

theorem boundedDegree {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : Bounded g P) (hg : g ≤ g') : Bounded g' P :=
  ⟨h.1.trans hg, h.2.trans (Nat.pow_le_pow_right (by norm_num) hg)⟩

theorem boundedDegree_12 {γ ι ζ φ : Type} {𝒜 : UniformlyEncardCondition γ ι ζ φ} {g g' : ℕ} (h : BoundedDegreeCondition_2 g 𝒜) (hg : g ≤ g') :
    BoundedDegreeCondition_2 g' 𝒜 :=
  ⟨boundedDegree h.1 hg, ⟨h.2.1.1.trans hg, fun k => boundedDegree (h.2.1.2 k) hg⟩,
    fun f i => ⟨(h.2.2.1 f i).1.trans hg, fun k => boundedDegree ((h.2.2.1 f i).2 k) hg⟩,
    fun f => ⟨(h.2.2.2 f).1.trans hg, fun k => boundedDegree ((h.2.2.2 f).2 k) hg⟩⟩

section Height
variable {F : Type} [Field F] [NumberField F]

theorem powLeMul_16 (x : F) (i : ℕ) : ht (x ^ i) ≤ i * ht x := by
  induction i with
  | zero => simp only [pow_zero, Nat.cast_zero, zero_mul, MvPowerSeriesCondition.singleIdentity_7, le_refl]
  | succ i ih =>
    rw [pow_succ]
    have := MvPowerSeriesCondition.mulLeAdd_2 (x ^ i) x
    push_cast
    linarith

theorem rangeBound_57 (y : ℕ → F) (m : ℕ) :
    ht (∑ i ∈ Finset.range m, y i) ≤ ∑ i ∈ Finset.range m, (Real.log 2 + ht (y i)) := by
  induction m with
  | zero => simp only [Finset.range_zero, Finset.sum_empty, MvPowerSeriesCondition.valueEqZero_19, le_refl]
  | succ m ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    have := MvPowerSeriesCondition.addLeLog_2 (∑ i ∈ Finset.range m, y i) (y m)
    linarith

theorem derivationLeCard {G : ℕ → ℕ} (hQ : NumberFieldQuotOfSizeCondition G) {γ ι : Type} [Fintype γ] [Fintype ι] {g : ℕ}
    {P : MvPolynomial (γ ⊕ ι) ℤ} (hP : Bounded g P) (c : γ → F) (t : ι → F) {L : ℝ} (hc : ∀ i, ht (c i) ≤ L)
    (ht' : ∀ l, ht (t l) ≤ L) : ht (derivationInProof_2 c t P) ≤ G g * (1 + (card γ + card ι) * L) := by
  have hq : QuotOfSize g (Sum.elim c t) (derivationInProof_2 c t P) := by
    refine ⟨P, 1, hP, ⟨by simp, ?_⟩, by simp, ?_⟩
    · rw [support_one, Finset.sum_singleton]
      simpa using Nat.one_le_two_pow
    · rw [map_one, one_mul]
      rfl
  have h := hQ g F (γ ⊕ ι) (Sum.elim c t) _ hq
  rw [Fintype.sum_sum_type] at h
  simp only [Sum.elim_inl, Sum.elim_inr] at h
  have h1 : ∑ i, ht (c i) ≤ card γ * L := by
    calc ∑ i, ht (c i) ≤ ∑ _i : γ, L := Finset.sum_le_sum fun i _ => hc i
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have h2 : ∑ l, ht (t l) ≤ card ι * L := by
    calc ∑ l, ht (t l) ≤ ∑ _l : ι, L := Finset.sum_le_sum fun l _ => ht' l
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hG0Impl : (0 : ℝ) ≤ G g := Nat.cast_nonneg _
  calc ht (derivationInProof_2 c t P) ≤ G g * (1 + (∑ i, ht (c i) + ∑ l, ht (t l))) := h
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) hG0Impl

theorem cardBound_98 {G : ℕ → ℕ} (hQ : NumberFieldQuotOfSizeCondition G) {γ ι : Type} [Fintype γ] [Fintype ι] {g : ℕ}
    {P : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)} (hP : NatDegreeBoundedDegreeCondition g P) (c : γ → F) (t : ι → F) (ϑ : F) {L : ℝ}
    (hL : 0 ≤ L) (hc : ∀ i, ht (c i) ≤ L) (ht' : ∀ l, ht (t l) ≤ L) (hValuePos_4 : ht ϑ ≤ L) :
    ht (evalDerivation c t ϑ P) ≤ (g + 1) * (1 + G g * (1 + (card γ + card ι) * L) + g * L) := by
  have differentiableOnEqExp : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    linarith
  have hG0Impl : (0 : ℝ) ≤ G g := Nat.cast_nonneg _
  set B : ℝ := 1 + G g * (1 + (card γ + card ι) * L) + g * L with hB
  have hB0 : 0 ≤ B := by rw [hB]; positivity
  unfold evalDerivation
  rw [Polynomial.eval₂_eq_sum_range]
  have htermImpl : ∀ i ∈ Finset.range (P.natDegree + 1),
      Real.log 2 + ht (derivationInProof_2 c t (P.coeff i) * ϑ ^ i) ≤ B := by
    intro i hi
    have hi' : (i : ℝ) ≤ g := by
      have := Finset.mem_range.mp hi
      exact_mod_cast (show i ≤ g by have := hP.1; omega)
    have h1 := MvPowerSeriesCondition.mulLeAdd_2 (derivationInProof_2 c t (P.coeff i)) (ϑ ^ i)
    have h2 := powLeMul_16 ϑ i
    have h3 := derivationLeCard hQ (hP.2 i) c t hc ht'
    have h4 : (i : ℝ) * ht ϑ ≤ g * L := by
      have h0 : (0 : ℝ) ≤ ht ϑ := by
        unfold AbcStatement.ht
        exact div_nonneg (zero_le_logHeight₁ _) (Nat.cast_nonneg _)
      nlinarith [Nat.cast_nonneg (α := ℝ) i]
    rw [hB]
    linarith
  have hdegImpl : ((P.natDegree + 1 : ℕ) : ℝ) ≤ g + 1 := by exact_mod_cast Nat.add_le_add_right hP.1 1
  calc ht (∑ i ∈ Finset.range (P.natDegree + 1), derivationInProof_2 c t (P.coeff i) * ϑ ^ i)
      ≤ ∑ i ∈ Finset.range (P.natDegree + 1), (Real.log 2 + ht (derivationInProof_2 c t (P.coeff i) * ϑ ^ i)) :=
        rangeBound_57 _ _
    _ ≤ ∑ _i ∈ Finset.range (P.natDegree + 1), B := Finset.sum_le_sum htermImpl
    _ = ((P.natDegree + 1 : ℕ) : ℝ) * B := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ ≤ (g + 1) * B := mul_le_mul_of_nonneg_right hdegImpl hB0

theorem evalDerivationLeMul {G : ℕ → ℕ} (hQ : NumberFieldQuotOfSizeCondition G) {γ ι : Type} [Fintype γ] [Fintype ι] {g : ℕ}
    {P : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)} {D : MvPolynomial (γ ⊕ ι) ℤ} (hP : NatDegreeBoundedDegreeCondition g P) (hD : Bounded g D)
    (hm : card γ + card ι ≤ g) {J : ℝ} (hJImpl : 1 ≤ J) (c : γ → F) (t : ι → F) (ϑ : F)
    (hc : ∀ i, ht (c i) ≤ (g + 1) * J) (ht' : ∀ l, ht (t l) ≤ (g + 1) * J) (hValuePos_4 : ht ϑ ≤ (g + 1) * J) :
    ht (evalDerivation c t ϑ P / derivationInProof_2 c t D) ≤ hcoverInProof G g * J := by
  have hg0 : (0 : ℝ) ≤ g := Nat.cast_nonneg _
  have hG0Impl : (0 : ℝ) ≤ G g := Nat.cast_nonneg _
  have hL : (0 : ℝ) ≤ (g + 1) * J := by positivity
  have hm' : (card γ + card ι : ℝ) ≤ g := by exact_mod_cast hm
  have h1 := cardBound_98 hQ hP c t ϑ hL hc ht' hValuePos_4
  have h2 := derivationLeCard hQ hD c t hc ht'
  have h3 := MvPowerSeriesCondition.logBound_11 (evalDerivation c t ϑ P) (derivationInProof_2 c t D)
  have h4 : 1 + (card γ + card ι : ℝ) * ((g + 1) * J) ≤ (g + 1) ^ 2 * J := by
    have : (card γ + card ι : ℝ) * ((g + 1) * J) ≤ g * ((g + 1) * J) := mul_le_mul_of_nonneg_right hm' hL
    nlinarith
  have h5 : (G g : ℝ) * (1 + (card γ + card ι) * ((g + 1) * J)) ≤ G g * (g + 1) ^ 2 * J := by
    have := mul_le_mul_of_nonneg_left h4 hG0Impl
    linarith
  have h6Impl : (1 : ℝ) + G g * (1 + (card γ + card ι) * ((g + 1) * J)) + g * ((g + 1) * J) ≤
      (1 + G g * (g + 1) ^ 2 + g * (g + 1)) * J := by nlinarith
  have h7 := mul_le_mul_of_nonneg_left h6Impl (by positivity : (0 : ℝ) ≤ g + 1)
  unfold hcoverInProof
  push_cast
  nlinarith

end Height

end EffectiveFormLiftCondition

open EffectiveFormLiftCondition MvPowerSeriesCondition in
theorem scaleDenominator : EffectiveFormLiftCondition := by
  intro denominator G G' hGG' trueGt merge matrixCard input bGtTrueGt quot γ σ ν ζ φ _ _ _ _ _ 𝒜 I n k e d g δ C0 r hW hn hpostInProof idealSpan_48 hsize hcover hδ hC0Impl hr
  classical
  have hG := hGG'.1
  have bGt := finrankFinrankPos
  have hg1 : 1 ≤ g := by
    rcases Nat.eq_zero_or_pos g with h | h
    · rw [h, Nat.cast_zero, zero_mul] at hδ; linarith
    · exact h
  have hMulBound_24 : (1 : ℝ) ≤ g := by exact_mod_cast hg1
  have hValueNonneg : 0 < δ := by
    by_contra h
    have : (g : ℝ) * δ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) (not_lt.mp h)
    linarith
  have hr0 : 0 < r := by
    by_contra h
    have : (g : ℝ) * r ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) (not_lt.mp h)
    linarith
  have hcard : card γ + card (σ ⊕ ν) ≤ g := by rw [Fintype.card_sum]; omega
  have hnk : n * k ≤ g * g := Nat.mul_le_mul (by omega) (by omega)
  obtain ⟨den, cof, num, hDenCof, hInrIdentity_14, hBoundedDegreeIdentity_6, hpres⟩ := matrixCard γ (σ ⊕ ν) ζ φ 𝒜 (n * k) e (g + g * g) hW
    (by omega) (boundedDegree_12 hcover (by omega))
  have hk' := input γ σ ν ζ φ 𝒜 n k e (G (g + g * g) + g) den cof num hn hW hpres (by omega)
    (boundedDegree_12 hcover (by omega)) (boundedDegree hDenCof (by omega)) (boundedDegree hInrIdentity_14 (by omega))
    (fun l => boundedDegree (hBoundedDegreeIdentity_6 l) (by omega))
  obtain ⟨ElimZeroCondition, hCz⟩ : ∃ ElimZeroCondition : ℕ, ElimZeroCondition = hcoverInProof G g := ⟨_, rfl⟩
  obtain ⟨matrixInProof_2, hMatrixMerge, hMatrixBound_9⟩ := merge ζ φ d (n * k) (ElimZeroCondition + g * g + g) (ElimZeroCondition : ℝ) (by omega)
    (by exact_mod_cast (show ElimZeroCondition ≤ ElimZeroCondition + g * g + g by omega))
  obtain ⟨km, injRingHom⟩ : ∃ km : ℕ, km = G (G (g + g * g) + g) + matrixInProof_2 + (g + 1) ^ 4 := ⟨_, rfl⟩
  have torsionPoints : d ≤ g := by omega
  have hCardIdentity_69 : card (σ ⊕ ν) ≤ g := by omega
  have hPowEqZeroLe : 2 * g * g * g + g * g + 2 * g + 1 ≤ (g + 1) ^ 4 := by ring_nf; nlinarith only [Nat.zero_le (g ^ 4), Nat.zero_le (g ^ 3), Nat.zero_le (g ^ 2), Nat.zero_le g]
  have hdc : 2 * d * card (σ ⊕ ν) * g ≤ 2 * g * g * g :=
    Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul le_rfl torsionPoints) hCardIdentity_69) le_rfl
  have hMulEqZero_11 : d * card γ ≤ g * g := Nat.mul_le_mul torsionPoints (by omega)
  have hkk' : G (G (g + g * g) + g) ≤ km := by omega
  have hkkImpl : k + 1 ≤ km := by omega
  have hHpost_2 : 0 < km := by omega
  have hkN : (matrixInProof_2 : ℝ) ≤ km := by exact_mod_cast (show matrixInProof_2 ≤ km by omega)
  have hDetNeZero : 2 * d * card (σ ⊕ ν) * (g : ℝ) ≤ km := by exact_mod_cast (show 2 * d * card (σ ⊕ ν) * g ≤ km by omega)
  have hCardIdentity_21 : (d : ℝ) * card γ ≤ km := by exact_mod_cast (show d * card γ ≤ km by omega)
  have hMulEqUnits_2 : (2 * g : ℝ) ≤ km := by exact_mod_cast (show 2 * g ≤ km by omega)
  have hHpost : (0 : ℝ) < km := by exact_mod_cast hHpost_2
  have hByIdentity_19 : 1 / (km : ℝ) ≤ δ / 2 := by
    rw [div_le_div_iff₀ hHpost two_pos]
    nlinarith only [mul_le_mul_of_nonneg_right hMulEqUnits_2 hValueNonneg.le, hδ]
  obtain ⟨intermediateFieldInProof_7, hGLeM⟩ : ∃ intermediateFieldInProof_7 : ℕ, intermediateFieldInProof_7 = km + G (g + g * g) + 8 * (g + 1) ^ 2 := ⟨_, rfl⟩
  have hsq : g ≤ (g + 1) ^ 2 := (Nat.le_succ g).trans (Nat.le_self_pow two_ne_zero _)
  have hCardEqMulLeMul : card φ * card ζ ≤ g * g := Nat.mul_le_mul (by omega) (by omega)
  have hPowEqZeroLe_2 : 2 * g * g + 10 * g + 6 ≤ 8 * (g + 1) ^ 2 := by ring_nf; nlinarith only [Nat.zero_le (g ^ 2), Nat.zero_le g]
  obtain ⟨hZeroGe_6, primesInProof_24, hTrueGtDen⟩ := trueGt (Option γ) (LeadInlCarrier (σ ⊕ ν) φ) (InrInlCarrier ζ φ) (Option σ) den num
    LeadInlCarrier.isOfFinOrderEqValuationIdentity (.inr (.inr 0)) n km d e intermediateFieldInProof_7 r hn hHpost_2
    (by
      simp only [Fintype.card_option, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
      have h2 : card φ * (2 * card ζ) = 2 * (card φ * card ζ) := by ring
      rw [h2]
      linarith)
    (boundedDegree hDenCof (by omega)) (fun l => boundedDegree (hBoundedDegreeIdentity_6 l) (by omega))
    (by
      have : (g : ℝ) ≤ intermediateFieldInProof_7 := by exact_mod_cast (show g ≤ intermediateFieldInProof_7 by omega)
      nlinarith only [mul_le_mul_of_nonneg_right this hr0.le, hr])
  have hByIdentity_114 : 0 < hZeroGe_6 := by
    by_contra h
    have : (G intermediateFieldInProof_7 : ℝ) * hZeroGe_6 ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) (not_lt.mp h)
    linarith only [primesInProof_24, this]
  obtain ⟨ackBound_4, kInProof⟩ : ∃ ackBound_4 : ℝ,
      ackBound_4 = min 1 (min (hZeroGe_6 / (2 * d * card γ + 1)) (δ / (2 * (d + 1) * matrixInProof_2 + 1))) := ⟨_, rfl⟩
  have hAckBoundIdentity : 0 < ackBound_4 := by rw [kInProof]; positivity
  have hMinLeLeftIdentity_2 : ackBound_4 ≤ 1 := by rw [kInProof]; exact min_le_left _ _
  have hCardEqBy_23 : ackBound_4 ≤ hZeroGe_6 / (2 * d * card γ + 1) := by
    rw [kInProof]; exact (min_le_right _ _).trans (min_le_left _ _)
  have hMatrixEqBy_6 : ackBound_4 ≤ δ / (2 * (d + 1) * matrixInProof_2 + 1) := by
    rw [kInProof]; exact (min_le_right _ _).trans (min_le_right _ _)
  have hToRealEqENNReal : (0 : ℝ) < 2 * d * card γ + 1 := by positivity
  have hToRealEqENNReal_2 : (0 : ℝ) < 2 * (d + 1) * matrixInProof_2 + 1 := by positivity
  have hCardEqBy_24 : 2 * d * card γ * ackBound_4 ≤ hZeroGe_6 := by
    have := (le_div_iff₀ hToRealEqENNReal).mp hCardEqBy_23
    linear_combination this + hAckBoundIdentity.le
  have hMulEqLeMulOfOneLeLeft : ((d : ℝ) + 1) * matrixInProof_2 * ackBound_4 ≤ δ / 2 := by
    have := (le_div_iff₀ hToRealEqENNReal_2).mp hMatrixEqBy_6
    linear_combination this / 2 + hAckBoundIdentity.le / 2
  have hGBound_2 : 1 ≤ (G' g : ℝ) * ackBound_4 := by
    obtain ⟨T, hT⟩ : ∃ T : ℕ, T = (2 * d * card γ + 1) * G intermediateFieldInProof_7 + (2 * (d + 1) * matrixInProof_2 + 1) * g + 1 := ⟨_, rfl⟩
    have analyticAtInProof : g ≤ G^[0] g := le_rfl
    have hPowLeG : G g ≤ G^[1] g := le_rfl
    have l1 : g + 1 ≤ G^[1] g := by have := hG.addBound_4 g; show g + 1 ≤ G g; omega
    have zetaInProof_6 : 1 ≤ G^[1] g := by have := hG.addBound_4 g; show 1 ≤ G g; omega
    have hPowEqAddBound : 2 ≤ G^[1] g := by have := hG.addBound_4 g; show 2 ≤ G g; omega
    have hPowEqBy_271 : 4 ≤ G^[1] g := by
      show 4 ≤ G g
      have h1 : 2 ^ 2 ≤ (g + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      have h2 : (g + 2) ^ 2 ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
      have := hG.2 g
      omega
    have hPowEqLeTrans_72 : 8 ≤ G^[2] g := le_trans (by norm_num) (hG.powBoundInProof_7 g)
    have ld : d ≤ G^[0] g := torsionPoints
    have hCardIdentity_72 : card γ ≤ G^[0] g := show card γ ≤ g by omega
    have mulNonsingInvCancelLeftDetSmul : d + 1 ≤ G^[1] g := by omega
    have sq := hG.derivIdealSheafIterate_pow_le l1 hPowEqAddBound
    have q4Impl := hG.derivIdealSheafIterate_pow_le l1 hPowEqBy_271
    have a1 := (addLeMax_3 hG hPowLeG sq).2
    have a2 := (addLeMax_3 hG analyticAtInProof l1).2
    have a3 := (addLeMax_3 hG zetaInProof_6 a1).1
    have a4Impl := (addLeMax_3 hG a3 a2).1
    have ackBound_2 := (addLeMax_3 hG l1 a4Impl).2
    have ackBound_3 := (le_of_eq hCz).trans (addLeMax_3 hG ackBound_2 a1).1
    have b1Impl := (addLeMax_3 hG analyticAtInProof analyticAtInProof).2
    have b3Impl := (addLeMax_3 hG (addLeMax_3 hG ackBound_3 b1Impl).1 analyticAtInProof).1
    have nm := hMatrixMerge.trans (hG.powBoundInProof_4 b3Impl)
    have c2 := hG.powBoundInProof_4 (addLeMax_3 hG analyticAtInProof b1Impl).1
    have ofNatCond := hG.powBoundInProof_4 (addLeMax_3 hG c2 analyticAtInProof).1
    have hLeOfEqIdentity_2 := (le_of_eq injRingHom).trans (addLeMax_3 hG (addLeMax_3 hG ofNatCond nm).1 q4Impl).1
    have hLeOfEqIdentity_3 := (le_of_eq hGLeM).trans (addLeMax_3 hG (addLeMax_3 hG hLeOfEqIdentity_2 c2).1 (addLeMax_3 hG hPowEqLeTrans_72 sq).2).1
    have f1 := hG.powBoundInProof_4 hLeOfEqIdentity_3
    have t3Impl := (addLeMax_3 hG (addLeMax_3 hG (addLeMax_3 hG hPowEqAddBound ld).2 hCardIdentity_72).2 zetaInProof_6).1
    have univPiFinset := (addLeMax_3 hG t3Impl f1).2
    have submoduleIffSubalgebra := (addLeMax_3 hG (addLeMax_3 hG (addLeMax_3 hG hPowEqAddBound mulNonsingInvCancelLeftDetSmul).2 nm).2 zetaInProof_6).1
    have t10 := (addLeMax_3 hG (addLeMax_3 hG univPiFinset (addLeMax_3 hG submoduleIffSubalgebra analyticAtInProof).2).1 zetaInProof_6).1
    have hIndepGt : T ≤ G' g := hGG'.le ((le_of_eq hT).trans t10) (by decide)
    have hTR : (T : ℝ) = (2 * d * card γ + 1) * G intermediateFieldInProof_7 + (2 * (d + 1) * matrixInProof_2 + 1) * g + 1 := by rw [hT]; push_cast; ring
    have hCastNonnegIdentity_26 : (0 : ℝ) ≤ G intermediateFieldInProof_7 := Nat.cast_nonneg _
    have inlInr : (0 : ℝ) ≤ matrixInProof_2 := Nat.cast_nonneg _
    have coefficientNormInProof : 1 ≤ (T : ℝ) * ackBound_4 := by
      rw [kInProof, mul_min_of_nonneg _ _ (Nat.cast_nonneg T), mul_min_of_nonneg _ _ (Nat.cast_nonneg T)]
      refine le_min ?_ (le_min ?_ ?_)
      · rw [hTR]
        have : (0 : ℝ) ≤ (2 * d * card γ + 1) * G intermediateFieldInProof_7 + (2 * (d + 1) * matrixInProof_2 + 1) * g := by positivity
        linarith only [this]
      · rw [← mul_div_assoc, le_div_iff₀ hToRealEqENNReal, one_mul, hTR]
        have h1 := mul_le_mul_of_nonneg_left primesInProof_24 hToRealEqENNReal.le
        have h2 : (0 : ℝ) ≤ ((2 * (d + 1) * matrixInProof_2 + 1) * g + 1) * hZeroGe_6 := by positivity
        nlinarith only [h1, h2]
      · rw [← mul_div_assoc, le_div_iff₀ hToRealEqENNReal_2, one_mul, hTR]
        have h1 := mul_le_mul_of_nonneg_left hδ hToRealEqENNReal_2.le
        have h2 : (0 : ℝ) ≤ ((2 * d * card γ + 1) * G intermediateFieldInProof_7 + 1) * δ := by positivity
        nlinarith only [h1, h2]
    exact coefficientNormInProof.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hIndepGt) hAckBoundIdentity.le)
  refine ⟨ackBound_4, hGBound_2, ?_⟩
  intro F _ _ hd J c t ϑ a b hdisc hI hc httImpl hValuePos_4 hD oneLeExpExp hβ hfin hinf horder
  have hModularFormIdentity : logDiscr F ≤ ackBound_4 * J := hdisc
  have hBGtIdentity_2 : 1 ≤ logDiscr F := (bGt F).1
  have hJ0Impl : 0 < J := by
    by_contra h
    have : ackBound_4 * J ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hAckBoundIdentity.le (not_lt.mp h)
    linarith only [this, hModularFormIdentity, hBGtIdentity_2]
  have hJ1 : 1 ≤ J := by
    have := mul_le_of_le_one_left hJ0Impl.le hMinLeLeftIdentity_2
    linarith only [this, hModularFormIdentity, hBGtIdentity_2]
  have hMulLeOfLeOneLeftIdentity_2 : logDiscr F ≤ J := hModularFormIdentity.trans (mul_le_of_le_one_left hJ0Impl.le hMinLeLeftIdentity_2)
  have hHouseIdentity : ∀ x : 𝓞 F, 0 ≤ varLocalHeight x := fun x => ((bGt F).2 x 0).2.2.2.1
  have hBGtIdentity_3 : ∀ m : ℤ, varLocalHeight (m : 𝓞 F) = intLogHeight m := fun m => ((bGt F).2 0 0).2.2.2.2.2.2.2.2.2 m
  have hdR : (finrank ℚ F : ℝ) = d := by rw [hd]
  have inj := IsFractionRing.injective (𝓞 F) F
  have hgJ : (0 : ℝ) ≤ g * J := by positivity
  have hMulEqMulLeMulOfNonnegRight : C0 * J ≤ g * J := mul_le_mul_of_nonneg_right hC0Impl hJ0Impl.le
  have hMulEqLeMulOfOneLeRight_2 : (g : ℝ) * J ≤ (g + 1) * J := by linarith only [hJ0Impl]
  have hAlgebraMapLeT : ∀ i, ht (c i) ≤ (g + 1) * J := fun i => by
    have := mul_le_mul_of_nonneg_right hMinLeLeftIdentity_2 hJ0Impl.le
    linarith only [hc i, this, hgJ]
  have eNNRealOfReal_9 : ∀ l, ht (t l) ≤ (g + 1) * J := fun l => (httImpl l).trans (hMulEqMulLeMulOfNonnegRight.trans hMulEqLeMulOfOneLeRight_2)
  have hLogEqMulNonneg_6 : ht ϑ ≤ (g + 1) * J := hValuePos_4.trans (hMulEqMulLeMulOfNonnegRight.trans hMulEqLeMulOfOneLeRight_2)
  have hz : ∀ f i, ht (evalDerivation c t ϑ (𝒜.z f i) / derivationInProof_2 c t 𝒜.D) ≤ (ElimZeroCondition : ℝ) * J := fun f i => by
    rw [hCz]; exact evalDerivationLeMul quot (hcover.2.2.1 f i) hcover.1 hcard hJ1 c t ϑ hAlgebraMapLeT eNNRealOfReal_9 hLogEqMulNonneg_6
  have hLiftLeIdentity : ∀ f, evalDerivation c t ϑ (𝒜.β f) / derivationInProof_2 c t 𝒜.D ≠ 0 ∧
      ht (evalDerivation c t ϑ (𝒜.β f) / derivationInProof_2 c t 𝒜.D) ≤ (ElimZeroCondition : ℝ) * J := fun f =>
    ⟨div_ne_zero (hβ f) hD, by rw [hCz]; exact evalDerivationLeMul quot (hcover.2.2.2 f) hcover.1 hcard hJ1 c t ϑ hAlgebraMapLeT eNNRealOfReal_9 hLogEqMulNonneg_6⟩
  obtain ⟨SubfieldExplicitInequalities, pointSubmodule_2, hPointSubmoduleDenominator_2, hPointSubmoduleDenominator, hyc⟩ := denominator F γ c
  obtain ⟨PrimrecPredEncCondition, isSymmOneUnivIdentity, hDenominator_2, hDenominator, hytImpl⟩ := denominator F (σ ⊕ ν) t
  have hSc : ∑ g, ht (c g) ≤ Fintype.card γ * (ackBound_4 * J) :=
    calc ∑ g, ht (c g) ≤ ∑ _g : γ, ackBound_4 * J := Finset.sum_le_sum fun g _ => hc g
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hSt : ∑ l, ht (t l) ≤ Fintype.card (σ ⊕ ν) * ((g : ℝ) * J) :=
    calc ∑ l, ht (t l) ≤ ∑ _l : σ ⊕ ν, (g : ℝ) * J := Finset.sum_le_sum fun l _ => (httImpl l).trans hMulEqMulLeMulOfNonnegRight
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hLogEqBy_39 : Real.log SubfieldExplicitInequalities ≤ d * (Fintype.card γ * (ackBound_4 * J)) := by
    rw [← hdR]; exact hPointSubmoduleDenominator.trans (mul_le_mul_of_nonneg_left hSc (Nat.cast_nonneg _))
  have hSubfieldIdentity_2 : ∀ g, varLocalHeight (pointSubmodule_2 g) ≤ 2 * d * (Fintype.card γ * (ackBound_4 * J)) := fun g => by
    rw [← hdR]; exact (hyc g).2.trans (mul_le_mul_of_nonneg_left hSc (by positivity))
  have hLogEqBy_46 : Real.log PrimrecPredEncCondition ≤ d * (Fintype.card (σ ⊕ ν) * ((g : ℝ) * J)) := by
    rw [← hdR]; exact hDenominator.trans (mul_le_mul_of_nonneg_left hSt (Nat.cast_nonneg _))
  have hCardIdentity_34 : ∀ l, varLocalHeight (isSymmOneUnivIdentity l) ≤ 2 * d * (Fintype.card (σ ⊕ ν) * ((g : ℝ) * J)) := fun l => by
    rw [← hdR]; exact (hytImpl l).2.trans (mul_le_mul_of_nonneg_left hSt (by positivity))
  have hLogIdentity_51 : varLocalHeight (SubfieldExplicitInequalities : 𝓞 F) = Real.log SubfieldExplicitInequalities := by
    rw [← logIdentity_3 SubfieldExplicitInequalities hPointSubmoduleDenominator_2, ← hBGtIdentity_3]; norm_cast
  have hLogIdentity_58 : varLocalHeight (PrimrecPredEncCondition : 𝓞 F) = Real.log PrimrecPredEncCondition := by
    rw [← logIdentity_3 PrimrecPredEncCondition hDenominator_2, ← hBGtIdentity_3]; norm_cast
  have hCardEqBy_35 : 2 * d * (Fintype.card (σ ⊕ ν) * ((g : ℝ) * J)) ≤ km * J := by
    have := mul_le_mul_of_nonneg_right hDetNeZero hJ0Impl.le
    linarith only [this]
  obtain ⟨nn, ww, matrixInProof_43, gg, U, M, μ, hSubPos, hMatrixHnorm_2, hLe_49, hyg, hNormEqLtOfLeOfLt_4, hMatrixHnorm, hU0Impl, hMem_28, hM0Impl, hValuePos_36, formHeightInProof_9, hS0, hidImpl, hnorm⟩ :=
    hMatrixBound_9 F hd J (fun f i => evalDerivation c t ϑ (𝒜.z f i) / derivationInProof_2 c t 𝒜.D)
      (fun f => evalDerivation c t ϑ (𝒜.β f) / derivationInProof_2 c t 𝒜.D) a b hMulLeOfLeOneLeftIdentity_2 hz hLiftLeIdentity hfin hinf
  obtain ⟨pairIdentity, -, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero hS0
  have realInProof_32 : 0 ≤ hSubPos := (hHouseIdentity _).trans (hLe_49 pairIdentity true).2.1
  have hPairIdentityIdentity : 0 ≤ hMatrixHnorm_2 := (hHouseIdentity _).trans (hyg pairIdentity).1
  let x : LeadInlCarrier (σ ⊕ ν) φ → 𝓞 F := Sum.elim (fun o => o.elim (PrimrecPredEncCondition : 𝓞 F) isSymmOneUnivIdentity)
    (Sum.elim (fun q => if q.2 = 2 then matrixInProof_43 q.1 else if q.2 = 3 then gg q.1 else nn q.1 (decide (q.2 = 1)))
      (fun j => if j = 0 then U else M))
  let w' : InrInlCarrier ζ φ → 𝓞 F := fun o => o.elim μ fun q => ww q.1 q.2.1 q.2.2
  let zzImpl : LeadInlCarrier (σ ⊕ ν) φ ⊕ InrInlCarrier ζ φ → 𝓞 F := Sum.elim x w'
  let c' : Option γ → 𝓞 F := fun o => o.elim (SubfieldExplicitInequalities : 𝓞 F) pointSubmodule_2
  let τ : LeadInlCarrier (σ ⊕ ν) φ ⊕ InrInlCarrier ζ φ → ℝ := Sum.elim
    (Sum.elim (fun _ => (km : ℝ))
      (Sum.elim (fun q => if q.2 = 2 then hMatrixHnorm_2 / J else if q.2 = 3 then (km : ℝ) else hSubPos / J)
        (fun j => if j = 0 then (km : ℝ) else varLocalHeight M / J)))
    (fun o => o.elim (km : ℝ) fun _ => hSubPos / J)
  have hxd : ∀ f s, x (LeadInlCarrier.polynomialMvPolynomial_5 f s) = nn f s := by intro f s; cases s <;> rfl
  have hx2 : ∀ f, x (.inr (.inl (f, 2))) = matrixInProof_43 f := fun f => rfl
  have hx3 : ∀ f, x (.inr (.inl (f, 3))) = gg f := fun f => rfl
  have hP := (hpres F (fun o => algebraMap (𝓞 F) F (c' o)) (fun v => algebraMap (𝓞 F) F (x v))).2 c t ϑ
    (fun g => by
      show algebraMap (𝓞 F) F (pointSubmodule_2 g) = algebraMap (𝓞 F) F (SubfieldExplicitInequalities : 𝓞 F) * c g
      rw [map_natCast]; exact (hyc g).1)
    (fun l => by
      show algebraMap (𝓞 F) F (isSymmOneUnivIdentity l) = algebraMap (𝓞 F) F (PrimrecPredEncCondition : 𝓞 F) * t l
      rw [map_natCast]; exact (hytImpl l).1) oneLeExpExp
  dsimp only at hP
  obtain ⟨hHpost_3, -, hHpost_4⟩ := hP
  have hBallMembership_2 := fun j s => inrInlEqInr (n * k) (fun v => algebraMap (𝓞 F) F (x v)) (derivationInProof_2 c t 𝒜.D)
    (fun f => evalDerivation c t ϑ (𝒜.β f)) hD hβ j s
  have hS : ∑ f, algebraMap (𝓞 F) F (x (.inr (.inl (f, 2)))) * algebraMap (𝓞 F) F (x (LeadInlCarrier.polynomialMvPolynomial_5 f true)) ^ (n * k)
      / (evalDerivation c t ϑ (𝒜.β f) / derivationInProof_2 c t 𝒜.D) =
      ∑ f, (matrixInProof_43 f : F) * nn f true ^ (n * k) / (evalDerivation c t ϑ (𝒜.β f) / derivationInProof_2 c t 𝒜.D) := by
    simp only [hx2, hxd]
    try rfl
  have frameInProof_2 : ∑ f, algebraMap (𝓞 F) F (x (.inr (.inl (f, 3)))) * algebraMap (𝓞 F) F (x (LeadInlCarrier.polynomialMvPolynomial_5 f false)) ^ (n * k)
      / (evalDerivation c t ϑ (𝒜.β f) / derivationInProof_2 c t 𝒜.D) =
      ∑ f, (gg f : F) * nn f false ^ (n * k) / (evalDerivation c t ϑ (𝒜.β f) / derivationInProof_2 c t 𝒜.D) := by
    simp only [hx3, hxd]
    try rfl
  have hprodImpl : ∏ f, evalDerivation c t ϑ (𝒜.β f) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun f _ => hβ f
  have hNeInProof : ∀ {u : 𝓞 F}, u ≠ 0 → algebraMap (𝓞 F) F u ≠ 0 := fun hu h => hu (inj (by rw [h, map_zero]))
  have hunit : IsUnit (derivationInProof_2 (fun o => algebraMap (𝓞 F) F (c' o)) (fun v => algebraMap (𝓞 F) F (x v)) den) := by
    refine hHpost_3.mpr ⟨?_, ?_, isUnit_iff_ne_zero.mpr hD, fun f => isUnit_iff_ne_zero.mpr (hβ f), ?_, ?_, ?_⟩
    · exact isUnit_iff_ne_zero.mpr (hNeInProof (Nat.cast_ne_zero.mpr hPointSubmoduleDenominator_2.ne'))
    · exact isUnit_iff_ne_zero.mpr (hNeInProof (Nat.cast_ne_zero.mpr hDenominator_2.ne'))
    · intro f s
      rw [hxd]
      exact isUnit_iff_ne_zero.mpr (hNeInProof (hLe_49 f s).1)
    · intro j
      fin_cases j
      · exact isUnit_iff_ne_zero.mpr (hNeInProof hU0Impl)
      · exact isUnit_iff_ne_zero.mpr (hNeInProof hM0Impl)
    · rw [hBallMembership_2, hS]
      exact isUnit_iff_ne_zero.mpr (mul_ne_zero hprodImpl hS0)
  have hden : algebraMap (𝓞 F) F (derivationInProof_2 c' x den) =
      derivationInProof_2 (fun o => algebraMap (𝓞 F) F (c' o)) (fun v => algebraMap (𝓞 F) F (x v)) den := algebraMapEqDerivation _ _ _
  have hrel := (hHpost_4 hunit (fun l => algebraMap (𝓞 F) F (w' l))).mpr ⟨fun f s i => by
      show derivationInProof_2 c t 𝒜.D * algebraMap (𝓞 F) F (ww f s i) = _
      have hw : algebraMap (𝓞 F) F (ww f s i) = algebraMap (𝓞 F) F (nn f s) *
          (evalDerivation c t ϑ (𝒜.z f i) / derivationInProof_2 c t 𝒜.D) := ((hLe_49 f s).2.2 i).1
      rw [hxd, hw]
      field_simp, by
      rw [hBallMembership_2, hBallMembership_2, hS, frameInProof_2]
      show algebraMap (𝓞 F) F M * _ = algebraMap (𝓞 F) F U * (_ + algebraMap (𝓞 F) F μ * _)
      linear_combination (∏ f, evalDerivation c t ϑ (𝒜.β f)) * hidImpl⟩
  have hMatrixEqMulLeMulOfNonnegRight : (matrixInProof_2 : ℝ) * J ≤ km * J := mul_le_mul_of_nonneg_right hkN hJ0Impl.le
  have hcJ : 2 * ((d : ℝ) * (Fintype.card γ * (ackBound_4 * J))) ≤ hZeroGe_6 * J := by
    have := mul_le_mul_of_nonneg_right hCardEqBy_24 hJ0Impl.le
    linear_combination this
  have hCardIdentity_33 : 0 ≤ (d : ℝ) * (Fintype.card γ * (ackBound_4 * J)) := by positivity
  have hpost : 0 ≤ (d : ℝ) * (Fintype.card (σ ⊕ ν) * ((g : ℝ) * J)) := by positivity
  have hptImpl : NumberFieldDenMvPolynomialCofData den num km hZeroGe_6 J c' zzImpl τ (SubfieldExplicitInequalities : ℤ) := by
    refine ⟨hModularFormIdentity.trans (mul_le_mul_of_nonneg_right ?_ hJ0Impl.le), ?_, ?_, ?_, ?_, ?_⟩
    · have : ackBound_4 ≤ hZeroGe_6 := hCardEqBy_23.trans (div_le_self hByIdentity_114.le (by linarith [show (0 : ℝ) ≤ 2 * d * Fintype.card γ by positivity]))
      exact this
    · intro o
      cases o with
      | none =>
        show varLocalHeight (SubfieldExplicitInequalities : 𝓞 F) ≤ hZeroGe_6 * J
        rw [hLogIdentity_51]
        linear_combination hLogEqBy_39 + hCardIdentity_33 + hcJ
      | some g =>
        show varLocalHeight (pointSubmodule_2 g) ≤ hZeroGe_6 * J
        linear_combination hSubfieldIdentity_2 g + hcJ
    · rintro ((o | ⟨f, j⟩ | j) | o)
      · cases o with
        | none =>
          refine ⟨?_, le_rfl⟩
          show varLocalHeight (PrimrecPredEncCondition : 𝓞 F) ≤ km * J
          rw [hLogIdentity_58]
          linear_combination hLogEqBy_46 + hpost + hCardEqBy_35
        | some l =>
          exact ⟨(hCardIdentity_34 l).trans hCardEqBy_35, le_rfl⟩
      · fin_cases j
        · refine ⟨?_, ?_⟩
          · show varLocalHeight (nn f false) ≤ hSubPos / J * J
            rw [div_mul_cancel₀ _ hJ0Impl.ne']; exact (hLe_49 f false).2.1
          · show hSubPos / J ≤ km
            rw [div_le_iff₀ hJ0Impl]; exact hNormEqLtOfLeOfLt_4.trans hMatrixEqMulLeMulOfNonnegRight
        · refine ⟨?_, ?_⟩
          · show varLocalHeight (nn f true) ≤ hSubPos / J * J
            rw [div_mul_cancel₀ _ hJ0Impl.ne']; exact (hLe_49 f true).2.1
          · show hSubPos / J ≤ km
            rw [div_le_iff₀ hJ0Impl]; exact hNormEqLtOfLeOfLt_4.trans hMatrixEqMulLeMulOfNonnegRight
        · refine ⟨?_, ?_⟩
          · show varLocalHeight (matrixInProof_43 f) ≤ hMatrixHnorm_2 / J * J
            rw [div_mul_cancel₀ _ hJ0Impl.ne']; exact (hyg f).1
          · show hMatrixHnorm_2 / J ≤ km
            rw [div_le_iff₀ hJ0Impl]; exact hMatrixHnorm.trans hMatrixEqMulLeMulOfNonnegRight
        · refine ⟨?_, le_rfl⟩
          show varLocalHeight (gg f) ≤ km * J
          exact (hyg f).2.trans hMatrixEqMulLeMulOfNonnegRight
      · fin_cases j
        · refine ⟨?_, le_rfl⟩
          show varLocalHeight U ≤ km * J
          exact hMem_28.trans hMatrixEqMulLeMulOfNonnegRight
        · refine ⟨?_, ?_⟩
          · show varLocalHeight M ≤ varLocalHeight M / J * J
            rw [div_mul_cancel₀ _ hJ0Impl.ne']
          · show varLocalHeight M / J ≤ km
            rw [div_le_iff₀ hJ0Impl]
            exact (hValuePos_36.trans (mul_le_mul_of_nonneg_left hMulLeOfLeOneLeftIdentity_2 (Nat.cast_nonneg matrixInProof_2))).trans hMatrixEqMulLeMulOfNonnegRight
      · cases o with
        | none =>
          refine ⟨?_, le_rfl⟩
          show varLocalHeight μ ≤ km * J
          exact formHeightInProof_9.trans hMatrixEqMulLeMulOfNonnegRight
        | some q =>
          obtain ⟨f, s, i⟩ := q
          refine ⟨?_, ?_⟩
          · show varLocalHeight (ww f s i) ≤ hSubPos / J * J
            rw [div_mul_cancel₀ _ hJ0Impl.ne']; exact ((hLe_49 f s).2.2 i).2
          · show hSubPos / J ≤ km
            rw [div_le_iff₀ hJ0Impl]; exact hNormEqLtOfLeOfLt_4.trans hMatrixEqMulLeMulOfNonnegRight
    · intro h0
      have h0Impl : derivationInProof_2 c' x den = 0 := h0
      exact hunit.ne_zero (by rw [← hden, h0Impl, map_zero])
    · intro l
      show derivationInProof_2 c' x den * w' l = derivationInProof_2 c' x (num l)
      apply inj
      rw [map_mul, hden, algebraMapEqDerivation]
      exact hrel l
    · refine ⟨Nat.cast_ne_zero.mpr hPointSubmoduleDenominator_2.ne', ?_⟩
      rw [logIdentity_3 SubfieldExplicitInequalities hPointSubmoduleDenominator_2]
      have h1 := mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hJ0Impl.le hMinLeLeftIdentity_2)
        (by positivity : (0 : ℝ) ≤ d * Fintype.card γ)
      have h2 := mul_le_mul_of_nonneg_right hCardIdentity_21 hJ0Impl.le
      linear_combination hLogEqBy_39 + h1 + h2
  have hAddEqBy_3 : 0 ≤ varLocalHeight M / J + hMatrixHnorm_2 / J + ((n * k : ℕ) : ℝ) * (hSubPos / J) := by
    have := hHouseIdentity M
    positivity
  have hNormEqInfinitePlace : ((d : ℝ) * (varLocalHeight M / J + hMatrixHnorm_2 / J + ((n * k : ℕ) : ℝ) * (hSubPos / J)) + 1 / km) * J ≤
      intLogHeight (Algebra.norm ℤ (zzImpl (.inl (.inr (.inr 0))))) := by
    show _ ≤ intLogHeight (Algebra.norm ℤ U)
    have expand : ((d : ℝ) * (varLocalHeight M / J + hMatrixHnorm_2 / J + ((n * k : ℕ) : ℝ) * (hSubPos / J)) + 1 / km) * J =
        d * varLocalHeight M + d * (hMatrixHnorm_2 + ((n * k : ℕ) : ℝ) * hSubPos) + 1 / km * J := by
      field_simp
      ring
    rw [expand]
    have h_a : (d : ℝ) * varLocalHeight M ≤ d * (matrixInProof_2 * logDiscr F) := mul_le_mul_of_nonneg_left hValuePos_36 (Nat.cast_nonneg d)
    have hMulLeMulOfNonnegLeftIdentity_11 : ((d : ℝ) + 1) * matrixInProof_2 * logDiscr F ≤ ((d : ℝ) + 1) * matrixInProof_2 * (ackBound_4 * J) :=
      mul_le_mul_of_nonneg_left hModularFormIdentity (by positivity)
    have h_c : ((d : ℝ) + 1) * matrixInProof_2 * ackBound_4 * J ≤ δ / 2 * J := mul_le_mul_of_nonneg_right hMulEqLeMulOfOneLeLeft hJ0Impl.le
    have h_e : 1 / (km : ℝ) * J ≤ δ / 2 * J := mul_le_mul_of_nonneg_right hByIdentity_19 hJ0Impl.le
    linear_combination hnorm + horder + h_a + hMulLeMulOfNonnegLeftIdentity_11 + h_c + h_e
  have hfam : ∀ (p : ℕ) [Fact p.Prime], km < p → ¬ (p : ℤ) ∣ (SubfieldExplicitInequalities : ℤ) → ∀ s : 𝓞 F →+* WittVector p (ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p),
      MvPolynomialDenCondition p _ n (specialize (s ∘ c') den) (fun l => specialize (s ∘ c') (num l)) LeadInlCarrier.isOfFinOrderEqValuationIdentity (.inr (.inr 0)) τ
        (varLocalHeight M / J + hMatrixHnorm_2 / J + ((n * k : ℕ) : ℝ) * (hSubPos / J)) e km := by
    intro p _ hp coprimeCard s
    have hNatCastDvdNatCastIdentity : ¬ p ∣ SubfieldExplicitInequalities := fun h => coprimeCard (Int.natCast_dvd_natCast.mpr h)
    have hsN : IsUnit (s (SubfieldExplicitInequalities : 𝓞 F)) := by
      rw [map_natCast]
      apply WittVector.isUnit_of_coeff_zero_ne_zero
      have h1 : (SubfieldExplicitInequalities : WittVector p (ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p)).coeff 0 =
          WittVector.constantCoeff (SubfieldExplicitInequalities : WittVector p (ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p)) := rfl
      rw [h1, map_natCast]
      exact fun h0 => hNatCastDvdNatCastIdentity ((CharP.cast_eq_zero_iff (ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p) p SubfieldExplicitInequalities).mp h0)
    have hu : s (SubfieldExplicitInequalities : 𝓞 F) * ↑hsN.unit⁻¹ = 1 := hsN.mul_val_inv
    have hsatImpl := mulGt_11 hI SubfieldExplicitInequalities pointSubmodule_2 (fun g => (hyc g).1) s _ hu
    obtain ⟨m, Q, A, R, h, listHeightLog, hTotalDegreeIdentity, logInProof_171, hQ⟩ := idealSpan_48 p (by omega) _ hsatImpl
    have hcWImpl : ∀ g, (s ∘ c') (some g) = (s ∘ c') none * (↑hsN.unit⁻¹ * s (pointSubmodule_2 g)) := fun g => by
      show s (pointSubmodule_2 g) = s (SubfieldExplicitInequalities : 𝓞 F) * (↑hsN.unit⁻¹ * s (pointSubmodule_2 g))
      rw [← mul_assoc, hu, one_mul]
    have hτ : ∀ f, τ (.inl (LeadInlCarrier.polynomialMvPolynomial_5 f true)) ≤ hSubPos / J ∧ τ (.inl (.inr (.inl (f, 2)))) ≤ hMatrixHnorm_2 / J ∧
        ∀ i, τ (.inr (some (f, true, i))) ≤ hSubPos / J := fun f => ⟨le_of_eq rfl, le_of_eq rfl, fun i => le_of_eq rfl⟩
    exact hk' p (s ∘ c') _ hcWImpl m Q A R h listHeightLog hTotalDegreeIdentity logInProof_171 hQ τ (hSubPos / J) (hMatrixHnorm_2 / J) (div_nonneg realInProof_32 hJ0Impl.le) hτ km hkk'
  have hform := hTrueGtDen F hd J _ c' zzImpl τ (SubfieldExplicitInequalities : ℤ) hptImpl hAddEqBy_3 hNormEqInfinitePlace hfam
  exact supportDegree bGt _ (PrimrecPredEncCondition : 𝓞 F) (Nat.cast_ne_zero.mpr hDenominator_2.ne') (fun l => isSymmOneUnivIdentity (.inl l))
    (fun l => t (.inl l)) rfl (fun l => rfl) (fun l => by rw [map_natCast]; exact (hytImpl (.inl l)).1) hform

end Arithmetic.V.EffectiveForm.ModelProximityRelations
