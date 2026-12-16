import P.NumberFieldAbc.RelativeForm.ArithmeticRelativeFormCondition
import P.NumberFieldAbc.RelativeForm.FinrankFinrankPosLe

noncomputable section
namespace Arithmetic.RelativeForm
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial NumberField Module Arithmetic.V Arithmetic.V.GrowthSteps Arithmetic.WittVectorMethod.RationalPointInProof
open modularFormCard
open Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.UniformVojtaSteps
open AbcStatement (ht)
open Arithmetic.V.DegreeOneTransfer (specialize MvPolynomialDenCondition MvPolynomialIsHomogeneousCondition_5 LeadInlCarrier InrInlCarrier XIdentityGetCondition)
open Fintype (card)

open Arithmetic.AllDegreesForm.UniformVojtaSteps.ExplicitInequalitiesImpl.EffectiveFormLiftCondition Arithmetic.V.DegreeOneTransfer.MvPowerSeriesCondition in
theorem scaleDenominator_2 : IdealMvPolynomialCondition_39 := by
  intro scale denominator γ σ ν ζ φ _ _ _ _ _ 𝒜 I n k e k' K B B' N den cof num δ C H r ρ ρ' hpres
    hquotHB_5 hquotHB_4 hCardEqBy_15 hTrueGtDen hquot hB' hBB' hAddIdentity_59 hkk' hPowEqBy_126 hHsome_2 hquotHB_2 hquotHB kInProof algebraMapInProof_148 hLe_82 hquotHB_3
  classical
  have house := Arithmetic.V.DegreeOneTransfer.finrankFinrankPos
  intro F _ _ J c t ϑ a b hPowLeJ_5 hI hc httImpl hValuePos_4 hD oneLeExpExp hβ hfin hinf horder
  have hs1 : 1 ≤ logFinrank B' F := ((scale F).2 B').1
  have hfE : cfInProof_2 F ≤ logFinrank B' F := by
    rw [← (scale F).1]; exact ((scale F).2 1).2.2 _ hB'
  have hsB : logFinrank B F ≤ logFinrank B' F := ((scale F).2 B).2.2 _ hBB'
  have hJ0Impl : 0 < J := by
    by_contra h
    have : ρ * J ≤ 0 := mul_nonpos_of_nonneg_of_nonpos kInProof.le (not_lt.mp h)
    linarith only [this, hPowLeJ_5, hs1]
  have hAckBoundEqMulLeOfLeOneLeft : ρ * J ≤ J := mul_le_of_le_one_left hJ0Impl.le algebraMapInProof_148
  have hJ1 : 1 ≤ J := by linarith only [hAckBoundEqMulLeOfLeOneLeft, hPowLeJ_5, hs1]
  have hMulEqLog : cfInProof_2 F ≤ ρ * J := hfE.trans hPowLeJ_5
  have hRels_2 : cfInProof_2 F ≤ J := hMulEqLog.trans hAckBoundEqMulLeOfLeOneLeft
  have hd0Impl : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have inj := IsFractionRing.injective (𝓞 F) F
  have hk0Impl : (0 : ℝ) < k' := by exact_mod_cast (show 0 < k' by omega)
  have hCardIdentity_18 : (card γ : ℝ) + 2 ≤ k' := by exact_mod_cast hquotHB_2
  have realInProof_33 : (N : ℝ) ≤ k' := by exact_mod_cast hPowEqBy_126
  have hMinLeLeftIdentity : ρ ≤ ρ' := by
    have : (0 : ℝ) ≤ (card γ + 1) * ρ := by positivity
    nlinarith only [hLe_82, this]
  have hByIdentity_19 : 1 / (k' : ℝ) ≤ δ / 2 := by
    rw [div_le_div_iff₀ hk0Impl two_pos]
    nlinarith only [hquotHB]
  obtain ⟨hz, formHeightInProof_10⟩ := hquot F J c t ϑ hJ1 (fun g => (hc g).trans hAckBoundEqMulLeOfLeOneLeft) httImpl hValuePos_4
  have hLiftLeIdentity : ∀ f, evalDerivation c t ϑ (𝒜.β f) / derivationInProof_2 c t 𝒜.D ≠ 0 ∧
      ht (evalDerivation c t ϑ (𝒜.β f) / derivationInProof_2 c t 𝒜.D) ≤ H * J :=
    fun f => ⟨div_ne_zero (hβ f) hD, formHeightInProof_10 f⟩
  obtain ⟨matrixInProof_8, pointSubmodule_2, hMatrixPointSubmodule_2, hMatrixPointSubmodule, hyc⟩ := denominator F γ Finset.univ c
  obtain ⟨mt, isSymmOneUnivIdentity, hSubNeNormPosIff, hDenominatorUniv, hytImpl⟩ := denominator F (σ ⊕ ν) Finset.univ t
  have hSc : ∑ g ∈ Finset.univ, ht (c g) ≤ card γ * (ρ * J) :=
    calc ∑ g ∈ Finset.univ, ht (c g) ≤ ∑ _g : γ, ρ * J := Finset.sum_le_sum fun g _ => hc g
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hSt : ∑ l ∈ Finset.univ, ht (t l) ≤ card (σ ⊕ ν) * (C * J) :=
    calc ∑ l ∈ Finset.univ, ht (t l) ≤ ∑ _l : σ ⊕ ν, C * J := Finset.sum_le_sum fun l _ => httImpl l
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hCBound_2 : ∑ g ∈ Finset.univ, ht (c g) + 2 * cfInProof_2 F ≤ ρ' * J := by
    have := mul_le_mul_of_nonneg_right hLe_82 hJ0Impl.le
    nlinarith only [hSc, hMulEqLog, this]
  have hUnivEqBy_2 : ∑ g ∈ Finset.univ, ht (c g) + 2 * cfInProof_2 F ≤ k' * J := by
    have h1 := mul_le_mul_of_nonneg_right hCardIdentity_18 hJ0Impl.le
    have h2 : (card γ : ℝ) * (ρ * J) ≤ card γ * J :=
      mul_le_mul_of_nonneg_left hAckBoundEqMulLeOfLeOneLeft (Nat.cast_nonneg _)
    nlinarith only [hSc, hRels_2, h1, h2]
  have htBImpl : ∑ l ∈ Finset.univ, ht (t l) + 2 * cfInProof_2 F ≤ k' * J := by
    have := mul_le_mul_of_nonneg_right hHsome_2 hJ0Impl.le
    nlinarith only [hSt, hRels_2, this]
  obtain ⟨nn, ww, matrixInProof_43, gg, U, M, μ, hSubPos, hMatrixHnorm_2, hLe_49, hyg, hNormEqLtOfLeOfLt_4, hMatrixHnorm, hU0Impl, hMem_28, hM0Impl, hValuePos_36, formHeightInProof_9, hS0, hidImpl,
      hnorm⟩ :=
    hCardEqBy_15 F J (fun f i => evalDerivation c t ϑ (𝒜.z f i) / derivationInProof_2 c t 𝒜.D)
      (fun f => evalDerivation c t ϑ (𝒜.β f) / derivationInProof_2 c t 𝒜.D) a b hRels_2 hz hLiftLeIdentity hfin hinf
  obtain ⟨pairIdentity, -, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero hS0
  have hHouseIdentity : ∀ x : 𝓞 F, 0 ≤ varLocalHeight x := fun x => ((house F).2 x 0).2.2.2.1
  have realInProof_32 : 0 ≤ hSubPos := (hHouseIdentity _).trans (hLe_49 pairIdentity true).2.1
  let x : LeadInlCarrier (σ ⊕ ν) φ → 𝓞 F := Sum.elim (fun o => o.elim mt isSymmOneUnivIdentity)
    (Sum.elim (fun q => if q.2 = 2 then matrixInProof_43 q.1 else if q.2 = 3 then gg q.1
        else nn q.1 (decide (q.2 = 1)))
      (fun j => if j = 0 then U else M))
  let w' : InrInlCarrier ζ φ → 𝓞 F := fun o => o.elim μ fun q => ww q.1 q.2.1 q.2.2
  let zzImpl : LeadInlCarrier (σ ⊕ ν) φ ⊕ InrInlCarrier ζ φ → 𝓞 F := Sum.elim x w'
  let c' : Option γ → 𝓞 F := fun o => o.elim matrixInProof_8 pointSubmodule_2
  let τ : LeadInlCarrier (σ ⊕ ν) φ ⊕ InrInlCarrier ζ φ → ℝ := Sum.elim
    (Sum.elim (fun _ => (k' : ℝ))
      (Sum.elim (fun q => if q.2 = 2 then hMatrixHnorm_2 / J else if q.2 = 3 then (k' : ℝ) else hSubPos / J)
        (fun j => if j = 0 then (k' : ℝ) else varLocalHeight M / J)))
    (fun o => o.elim (k' : ℝ) fun _ => hSubPos / J)
  have hxd : ∀ f s, x (LeadInlCarrier.polynomialMvPolynomial_5 f s) = nn f s := by intro f s; cases s <;> rfl
  have hx2 : ∀ f, x (.inr (.inl (f, 2))) = matrixInProof_43 f := fun f => rfl
  have hx3 : ∀ f, x (.inr (.inl (f, 3))) = gg f := fun f => rfl
  have hP := (hpres F (fun o => algebraMap (𝓞 F) F (c' o))
    (fun v => algebraMap (𝓞 F) F (x v))).2 c t ϑ
    (fun g => (hyc g (Finset.mem_univ _)).1) (fun l => (hytImpl l (Finset.mem_univ _)).1) oneLeExpExp
  dsimp only at hP
  obtain ⟨hHpost_3, -, hHpost_4⟩ := hP
  have hBallMembership_2 := fun j s => inrInlEqInr (n * k) (fun v => algebraMap (𝓞 F) F (x v))
    (derivationInProof_2 c t 𝒜.D) (fun f => evalDerivation c t ϑ (𝒜.β f)) hD hβ j s
  have hS : ∑ f, algebraMap (𝓞 F) F (x (.inr (.inl (f, 2)))) *
      algebraMap (𝓞 F) F (x (LeadInlCarrier.polynomialMvPolynomial_5 f true)) ^ (n * k) /
        (evalDerivation c t ϑ (𝒜.β f) / derivationInProof_2 c t 𝒜.D) =
      ∑ f, (matrixInProof_43 f : F) * nn f true ^ (n * k) / (evalDerivation c t ϑ (𝒜.β f) / derivationInProof_2 c t 𝒜.D) := by
    simp only [hx2, hxd]
    try rfl
  have frameInProof_2 : ∑ f, algebraMap (𝓞 F) F (x (.inr (.inl (f, 3)))) *
      algebraMap (𝓞 F) F (x (LeadInlCarrier.polynomialMvPolynomial_5 f false)) ^ (n * k) /
        (evalDerivation c t ϑ (𝒜.β f) / derivationInProof_2 c t 𝒜.D) =
      ∑ f, (gg f : F) * nn f false ^ (n * k) / (evalDerivation c t ϑ (𝒜.β f) / derivationInProof_2 c t 𝒜.D) := by
    simp only [hx3, hxd]
    try rfl
  have hprodImpl : ∏ f, evalDerivation c t ϑ (𝒜.β f) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun f _ => hβ f
  have hNeInProof : ∀ {u : 𝓞 F}, u ≠ 0 → algebraMap (𝓞 F) F u ≠ 0 :=
    fun hu h => hu (inj (by rw [h, map_zero]))
  have hunit : IsUnit (derivationInProof_2 (fun o => algebraMap (𝓞 F) F (c' o))
      (fun v => algebraMap (𝓞 F) F (x v)) den) := by
    refine hHpost_3.mpr ⟨?_, ?_, isUnit_iff_ne_zero.mpr hD, fun f => isUnit_iff_ne_zero.mpr (hβ f),
      ?_, ?_, ?_⟩
    · exact isUnit_iff_ne_zero.mpr (hNeInProof hMatrixPointSubmodule_2)
    · exact isUnit_iff_ne_zero.mpr (hNeInProof hSubNeNormPosIff)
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
      derivationInProof_2 (fun o => algebraMap (𝓞 F) F (c' o)) (fun v => algebraMap (𝓞 F) F (x v)) den :=
    algebraMapEqDerivation _ _ _
  have hrel := (hHpost_4 hunit (fun l => algebraMap (𝓞 F) F (w' l))).mpr ⟨fun f s i => by
      change derivationInProof_2 c t 𝒜.D * algebraMap (𝓞 F) F (ww f s i) = _
      have hw : algebraMap (𝓞 F) F (ww f s i) = algebraMap (𝓞 F) F (nn f s) *
          (evalDerivation c t ϑ (𝒜.z f i) / derivationInProof_2 c t 𝒜.D) := ((hLe_49 f s).2.2 i).1
      rw [hxd, hw]
      field_simp, by
      rw [hBallMembership_2, hBallMembership_2, hS, frameInProof_2]
      change algebraMap (𝓞 F) F M * _ = algebraMap (𝓞 F) F U * (_ + algebraMap (𝓞 F) F μ * _)
      linear_combination (∏ f, evalDerivation c t ϑ (𝒜.β f)) * hidImpl⟩
  have hMatrixEqMulLeMulOfNonnegRight : (N : ℝ) * J ≤ k' * J := mul_le_mul_of_nonneg_right realInProof_33 hJ0Impl.le
  have hptImpl : NumberFieldDenMvPolynomialMonData den num k' B ρ' J c' zzImpl τ matrixInProof_8 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact hsB.trans (hPowLeJ_5.trans (mul_le_mul_of_nonneg_right hMinLeLeftIdentity hJ0Impl.le))
    · intro o
      cases o with
      | none => exact hMatrixPointSubmodule.trans hCBound_2
      | some g => exact (hyc g (Finset.mem_univ _)).2.trans hCBound_2
    · rintro ((o | ⟨f, j⟩ | j) | o)
      · cases o with
        | none => exact ⟨hDenominatorUniv.trans htBImpl, le_rfl⟩
        | some l => exact ⟨(hytImpl l (Finset.mem_univ _)).2.trans htBImpl, le_rfl⟩
      · fin_cases j
        · refine ⟨?_, ?_⟩
          · change varLocalHeight (nn f false) ≤ hSubPos / J * J
            rw [div_mul_cancel₀ _ hJ0Impl.ne']; exact (hLe_49 f false).2.1
          · change hSubPos / J ≤ k'
            rw [div_le_iff₀ hJ0Impl]; exact hNormEqLtOfLeOfLt_4.trans hMatrixEqMulLeMulOfNonnegRight
        · refine ⟨?_, ?_⟩
          · change varLocalHeight (nn f true) ≤ hSubPos / J * J
            rw [div_mul_cancel₀ _ hJ0Impl.ne']; exact (hLe_49 f true).2.1
          · change hSubPos / J ≤ k'
            rw [div_le_iff₀ hJ0Impl]; exact hNormEqLtOfLeOfLt_4.trans hMatrixEqMulLeMulOfNonnegRight
        · refine ⟨?_, ?_⟩
          · change varLocalHeight (matrixInProof_43 f) ≤ hMatrixHnorm_2 / J * J
            rw [div_mul_cancel₀ _ hJ0Impl.ne']; exact (hyg f).1
          · change hMatrixHnorm_2 / J ≤ k'
            rw [div_le_iff₀ hJ0Impl]; exact hMatrixHnorm.trans hMatrixEqMulLeMulOfNonnegRight
        · refine ⟨?_, le_rfl⟩
          change varLocalHeight (gg f) ≤ k' * J
          exact (hyg f).2.trans hMatrixEqMulLeMulOfNonnegRight
      · fin_cases j
        · refine ⟨?_, le_rfl⟩
          change varLocalHeight U ≤ k' * J
          exact hMem_28.trans hMatrixEqMulLeMulOfNonnegRight
        · refine ⟨?_, ?_⟩
          · change varLocalHeight M ≤ varLocalHeight M / J * J
            rw [div_mul_cancel₀ _ hJ0Impl.ne']
          · change varLocalHeight M / J ≤ k'
            rw [div_le_iff₀ hJ0Impl]
            exact (hValuePos_36.trans (mul_le_mul_of_nonneg_left hRels_2 (Nat.cast_nonneg N))).trans hMatrixEqMulLeMulOfNonnegRight
      · cases o with
        | none =>
          refine ⟨?_, le_rfl⟩
          change varLocalHeight μ ≤ k' * J
          exact formHeightInProof_9.trans hMatrixEqMulLeMulOfNonnegRight
        | some q =>
          obtain ⟨f, s, i⟩ := q
          refine ⟨?_, ?_⟩
          · change varLocalHeight (ww f s i) ≤ hSubPos / J * J
            rw [div_mul_cancel₀ _ hJ0Impl.ne']; exact ((hLe_49 f s).2.2 i).2
          · change hSubPos / J ≤ k'
            rw [div_le_iff₀ hJ0Impl]; exact hNormEqLtOfLeOfLt_4.trans hMatrixEqMulLeMulOfNonnegRight
    · intro h0
      have h0Impl : derivationInProof_2 c' x den = 0 := h0
      exact hunit.ne_zero (by rw [← hden, h0Impl, map_zero])
    · intro l
      change derivationInProof_2 c' x den * w' l = derivationInProof_2 c' x (num l)
      apply inj
      rw [map_mul, hden, algebraMapEqDerivation]
      exact hrel l
    · exact ⟨hMatrixPointSubmodule_2, (finrankFinrankPosLe matrixInProof_8).trans (hMatrixPointSubmodule.trans hUnivEqBy_2)⟩
  have hAddEqBy_3 : 0 ≤ varLocalHeight M / J + hMatrixHnorm_2 / J + ((n * k : ℕ) : ℝ) * (hSubPos / J) := by
    have := hHouseIdentity M
    have := (hHouseIdentity _).trans (hyg pairIdentity).1
    positivity
  have hNormEqInfinitePlace : (varLocalHeight M / J + hMatrixHnorm_2 / J + ((n * k : ℕ) : ℝ) * (hSubPos / J) + 1 / k') * J ≤
      normFinrank (zzImpl (.inl (.inr (.inr 0)))) := by
    change _ ≤ normFinrank U
    have expand : (varLocalHeight M / J + hMatrixHnorm_2 / J + ((n * k : ℕ) : ℝ) * (hSubPos / J) + 1 / k') * J =
        varLocalHeight M + (hMatrixHnorm_2 + ((n * k : ℕ) : ℝ) * hSubPos) + 1 / k' * J := by
      field_simp
      ring
    rw [expand]
    have subgroupZMod_3 : δ * J ≤
        infinitePlaceMult_2 (fun f => evalDerivation c t ϑ (𝒜.β f) / derivationInProof_2 c t 𝒜.D) a b / finrank ℚ F := by
      rw [le_div_iff₀ hd0Impl]; linarith only [horder]
    have h_a : (N : ℝ) * cfInProof_2 F ≤ N * (ρ * J) :=
      mul_le_mul_of_nonneg_left hMulEqLog (Nat.cast_nonneg N)
    have h_c : 4 * (N : ℝ) * ρ * J ≤ δ * J := mul_le_mul_of_nonneg_right hquotHB_3 hJ0Impl.le
    have h_e : 1 / (k' : ℝ) * J ≤ δ / 2 * J := mul_le_mul_of_nonneg_right hByIdentity_19 hJ0Impl.le
    nlinarith only [hnorm, subgroupZMod_3, hValuePos_36, h_a, h_c, h_e]
  have hfam : ∀ (p : ℕ) [Fact p.Prime] (s : 𝓞 F →+* WittVectorSubfieldCarrier p), k' < p → IsUnit (s matrixInProof_8) →
      MvPolynomialDenCondition p _ n (specialize (s ∘ c') den) (fun l => specialize (s ∘ c') (num l)) LeadInlCarrier.isOfFinOrderEqValuationIdentity
        (.inr (.inr 0)) τ (varLocalHeight M / J + hMatrixHnorm_2 / J + ((n * k : ℕ) : ℝ) * (hSubPos / J)) e k' := by
    intro p _ s hp hsN
    have hu : s matrixInProof_8 * ↑hsN.unit⁻¹ = 1 := hsN.mul_val_inv
    have hsatImpl := mulGt_16 hI matrixInProof_8 pointSubmodule_2 (fun g => (hyc g (Finset.mem_univ _)).1) s _ hu
    have himp := hquotHB_5 p (by omega) _ hsatImpl
    have hcWImpl : ∀ g, (s ∘ c') (some g) = (s ∘ c') none * (↑hsN.unit⁻¹ * s (pointSubmodule_2 g)) := fun g => by
      change s (pointSubmodule_2 g) = s matrixInProof_8 * (↑hsN.unit⁻¹ * s (pointSubmodule_2 g))
      rw [← mul_assoc, hu, one_mul]
    have hτ : ∀ f, τ (.inl (LeadInlCarrier.polynomialMvPolynomial_5 f true)) ≤ hSubPos / J ∧
        τ (.inl (.inr (.inl (f, 2)))) ≤ hMatrixHnorm_2 / J ∧ ∀ i, τ (.inr (some (f, true, i))) ≤ hSubPos / J :=
      fun f => ⟨le_of_eq rfl, le_of_eq rfl, fun i => le_of_eq rfl⟩
    exact hquotHB_4 ⟨pairIdentity⟩ p (s ∘ c') _ hcWImpl himp τ (hSubPos / J) (hMatrixHnorm_2 / J) (div_nonneg realInProof_32 hJ0Impl.le) hτ k' hAddIdentity_59
  have hform := hTrueGtDen F J _ c' zzImpl τ matrixInProof_8 hptImpl hAddEqBy_3 hNormEqInfinitePlace hfam
  exact supportDegree house _ mt hSubNeNormPosIff (fun l => isSymmOneUnivIdentity (.inl l)) (fun l => t (.inl l)) rfl
    (fun l => rfl) (fun l => (hytImpl (.inl l) (Finset.mem_univ _)).1) hform

end Arithmetic.RelativeForm

end

namespace Arithmetic.RelativeForm
open Arithmetic.V.GrowthSteps

section ContainsSpecialLinearTopCondition
variable {M x y i j : ℕ}

private theorem lamBound_8 (hM : 2 ≤ M) (hx : x ≤ M ^ i) (hy : y ≤ M ^ j) :
    x + y ≤ M ^ (max i j + 1) := by
  have h1 : M ^ i ≤ M ^ max i j := Nat.pow_le_pow_right (by omega) (le_max_left _ _)
  have h2 : M ^ j ≤ M ^ max i j := Nat.pow_le_pow_right (by omega) (le_max_right _ _)
  have h3 : 2 * M ^ max i j ≤ M ^ max i j * M := by
    rw [mul_comm]; exact Nat.mul_le_mul_left _ hM
  rw [pow_succ]
  omega

private theorem finrankLeMult (hx : x ≤ M ^ i) (hy : y ≤ M ^ j) : x * y ≤ M ^ (i + j) :=
  (pow_add M i j).symm ▸ Nat.mul_le_mul hx hy

private theorem powBoundInProof_680 (hx : x ≤ M ^ i) (j : ℕ) : x ^ j ≤ M ^ (i * j) :=
  (pow_mul M i j).symm ▸ Nat.pow_le_pow_left hx j

end ContainsSpecialLinearTopCondition

section CoeffCondition
variable {a s : ℕ} {G : ℕ → ℕ}

private theorem addBound_9 (hG : MonotoneCondition a G) {b x E : ℕ} (hE : E ≤ 100) (hx : x ≤ (a + b + 2) ^ E) :
    x ≤ G b := by
  have hmarkedImpl : 100 ≤ (a + 10) ^ 2 := by
    have := Nat.pow_le_pow_left (show 10 ≤ a + 10 by omega) 2
    norm_num at this ⊢
    exact this
  calc x ≤ (a + b + 2) ^ E := hx
    _ ≤ (a + b + 2) ^ ((a + 10) ^ 2) := Nat.pow_le_pow_right (by omega) (hE.trans hmarkedImpl)
    _ ≤ G b := hG.2 b

private theorem xLePow_8 (hG : MonotoneCondition a G) {x E : ℕ} (i : ℕ) (hE : E ≤ 100)
    (hx : x ≤ (a + G^[i] s + 2) ^ E) : x ≤ G^[i + 1] s := by
  rw [Function.iterate_succ_apply']
  exact addBound_9 hG hE hx

private theorem monotoneGtPow_3 (hG : MonotoneCondition a G) : Monotone fun i => G^[i] s := by
  refine monotone_nat_of_le_succ fun i => xLePow_8 hG i (E := 1) (by norm_num) ?_
  rw [pow_one]
  omega

private theorem powBoundInProof_277 (hG : MonotoneCondition a G) {x i : ℕ} (hx : x ≤ G^[i] s) : G x ≤ G^[i + 1] s := by
  rw [Function.iterate_succ_apply']
  exact hG.1 hx

private theorem lastBound {x i : ℕ} (hx : x ≤ G^[i] s) : x ≤ (a + G^[i] s + 2) ^ 1 := by
  rw [pow_one]; omega

private theorem addLePow_111 {x i : ℕ} (hx : x ≤ G^[i] s) : x + 1 ≤ (a + G^[i] s + 2) ^ 1 := by
  rw [pow_one]; omega

private theorem xLePow_17 {x i : ℕ} (hx : x ≤ a) : x ≤ (a + G^[i] s + 2) ^ 1 := by
  rw [pow_one]; omega

private theorem xLePow_38 {x i : ℕ} (hx : x ≤ 4) : x ≤ (a + G^[i] s + 2) ^ 2 := by
  have := Nat.pow_le_pow_left (show 2 ≤ a + G^[i] s + 2 by omega) 2
  norm_num at this
  omega

private theorem powBoundInProof_912 {i : ℕ} : 8 ≤ (a + G^[i] s + 2) ^ 3 := by
  have := Nat.pow_le_pow_left (show 2 ≤ a + G^[i] s + 2 by omega) 3
  norm_num at this
  exact this

end CoeffCondition

theorem monoLeRfl_5 : EffectiveFormCondition_2 := by
  intro a G G' hS s n k c N hn hk hc hN
  have hG : MonotoneCondition a G := hS.1
  have mono := monotoneGtPow_3 (s := s) hG
  have hs0 : s ≤ G^[0] s := le_rfl
  have hk0Impl : k ≤ G^[0] s := hk
  have hValuationIdentity_19 : s + a ≤ G^[1] s :=
    xLePow_8 hG 0 (by norm_num) (lamBound_8 (by omega) (lastBound hs0) (xLePow_17 le_rfl))
  have hPowIdentity_83 : s + n * k ≤ G^[1] s :=
    xLePow_8 hG 0 (by norm_num) (lamBound_8 (by omega) (lastBound hs0)
      (finrankLeMult (xLePow_17 hn) (lastBound hk0Impl)))
  have hPowEqPowBound_10 : G (s + a) ≤ G^[2] s := powBoundInProof_277 hG hValuationIdentity_19
  have hPowEqPowBound_9 : G (s + n * k) ≤ G^[2] s := powBoundInProof_277 hG hPowIdentity_83
  have hPowEqMono_5 : s + a ≤ G^[2] s := hValuationIdentity_19.trans (mono (by norm_num))
  have hk2Impl : k ≤ G^[2] s := hk0Impl.trans (mono (by norm_num))
  have B2Impl : 2 ≤ a + G^[2] s + 2 := by omega
  have p1 : 1 ≤ (a + G^[2] s + 2) ^ 0 := by simp
  have pS := lastBound (a := a) hPowEqMono_5
  have hPowOne := addLePow_111 (a := a) hPowEqMono_5
  have morMvPolynomialGt := lastBound (a := a) hPowEqPowBound_10
  have ta := finrankLeMult morMvPolynomialGt (powBoundInProof_680 hPowOne 2)
  have algebraMapIdentity_3 := lamBound_8 B2Impl (lamBound_8 B2Impl p1 ta) (finrankLeMult pS hPowOne)
  have mapMulMulNeZeroEq := lamBound_8 B2Impl (finrankLeMult hPowOne algebraMapIdentity_3) ta
  have hq3 : V.EffectiveForm.ModelProximityRelations.EffectiveFormLiftCondition.hcoverInProof G (s + a) + (s + a) + n * k ≤ G^[3] s :=
    xLePow_8 hG 2 (by norm_num) (lamBound_8 B2Impl (lamBound_8 B2Impl mapMulMulNeZeroEq pS)
      (finrankLeMult (xLePow_17 hn) (lastBound hk2Impl)))
  have hPowIdentity_112 : G (s + n * k) + (s + a) ≤ G^[3] s :=
    xLePow_8 hG 2 (by norm_num) (lamBound_8 B2Impl (lastBound hPowEqPowBound_9) pS)
  have extInProof_11 : N ≤ G^[4] s := hN.trans (powBoundInProof_277 hG hq3)
  have hPowEqPowBound_11 : G (G (s + n * k) + (s + a)) ≤ G^[4] s := powBoundInProof_277 hG hPowIdentity_112
  have hPowEqMono_2 : s + a ≤ G^[4] s := hValuationIdentity_19.trans (mono (by norm_num))
  have hPowEqMono_11 : G (s + n * k) ≤ G^[4] s := hPowEqPowBound_9.trans (mono (by norm_num))
  have hSBound_4 : s ≤ G^[4] s := hs0.trans (mono (by norm_num))
  have hc4Impl : c ≤ G^[4] s := hc.trans (hs0.trans (mono (by norm_num)))
  have MvPowerSeriesMonomialCondition : 2 ≤ a + G^[4] s + 2 := by omega
  have r1 : 1 ≤ (a + G^[4] s + 2) ^ 0 := by simp
  have hPowOne_2 := addLePow_111 (a := a) hPowEqMono_2
  have lamIdentityMatrix := lastBound (a := a) extInProof_11
  have hSideEqBy_3 : G (G (s + n * k) + (s + a)) + N + (s + a + 1) ^ 4 + G (s + n * k) +
      8 * (s + a + 1) ^ 2 ≤ G^[5] s :=
    xLePow_8 hG 4 (by norm_num) (lamBound_8 MvPowerSeriesMonomialCondition (lamBound_8 MvPowerSeriesMonomialCondition (lamBound_8 MvPowerSeriesMonomialCondition
      (lamBound_8 MvPowerSeriesMonomialCondition (lastBound hPowEqPowBound_11) lamIdentityMatrix) (powBoundInProof_680 hPowOne_2 4)) (lastBound hPowEqMono_11))
      (finrankLeMult powBoundInProof_912 (powBoundInProof_680 hPowOne_2 2)))
  have hPowIdentity_310 : c + 3 + (4 * N + 1) * s + 1 ≤ G^[5] s :=
    xLePow_8 hG 4 (by norm_num) (lamBound_8 MvPowerSeriesMonomialCondition (lamBound_8 MvPowerSeriesMonomialCondition (lamBound_8 MvPowerSeriesMonomialCondition (lastBound hc4Impl)
      (xLePow_38 (by norm_num))) (finrankLeMult (lamBound_8 MvPowerSeriesMonomialCondition
        (finrankLeMult (xLePow_38 (by norm_num)) lamIdentityMatrix) r1) (lastBound hSBound_4))) r1)
  have hPowBoundIdentity_11 := powBoundInProof_277 hG hSideEqBy_3
  have hPowEqMono_12 : c + 3 + (4 * N + 1) * s + 1 ≤ G^[6] s := hPowIdentity_310.trans (mono (by norm_num))
  have h7 := xLePow_8 hG 6 (by norm_num) (lamBound_8 (by omega) (lastBound hPowBoundIdentity_11) (lastBound hPowEqMono_12))
  exact (h7.trans (mono (by norm_num : 7 ≤ 9))).trans (hS.2 s)

end Arithmetic.RelativeForm
