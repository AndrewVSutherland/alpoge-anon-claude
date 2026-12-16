import Mathlib
import P.EllipticTranscendence.IsogenyEstimates.AffineHeight
import P.EllipticTranscendence.IsogenyEstimates.RatFuncDenom
import P.EllipticTranscendence.IsogenyEstimates.TaylorExpansion
import P.EllipticTranscendence.IsogenyEstimates.RatFuncToAffine
import P.EllipticTranscendence.IsogenyEstimates.Frame
import P.EllipticTranscendence.IsogenyEstimates.NumberFieldAlgebraicNumbersCondition
import P.EllipticTranscendence.IsogenyEstimates.SubmoduleCharZeroCondition
import P.EllipticTranscendence.IsogenyEstimates.HeightDistinct
import P.EllipticTranscendence.IsogenyEstimates.LogLeFinrank2
import P.EllipticTranscendence.IsogenyEstimates.MaxSynthPendingDepth3
import P.EllipticTranscendence.IsogenyEstimates.SubmoduleToAffine
import P.EllipticTranscendence.IsogenyEstimates.TermSubfieldInProof3
import P.EllipticTranscendence.IsogenyEstimates.AddValuationWithTop4
import P.EllipticTranscendence.IsogenyEstimates.SubmoduleAddValuation
import P.EllipticTranscendence.IsogenyEstimates.MaxSynthPendingDepth2

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace IsogenyEstimates.F.CardDvdOfLeAbsNormNeZeroOfNonZeroTheory

open NumberField IsDedekindDomain

noncomputable section

section frInProof_10

variable {E : Type} [Field E] [NumberField E]

open Classical in
def addValuationWithTop_3 (w : HeightOneSpectrum (𝓞 E)) : AddValuation E (WithTop ℤ) :=
  AddValuation.of
    (fun x => if x = 0 then ⊤ else (((-(WithZero.log (w.valuation E x))) : ℤ) : WithTop ℤ))
    (by simp) (by simp)
    (by
      intro x y
      by_cases hxy : x + y = 0
      · simp [hxy]
      by_cases hx : x = 0
      · simp [hx]
      by_cases hy : y = 0
      · simp [hy]
      simp only [hx, hy, hxy, if_false]
      have hvx : w.valuation E x ≠ 0 := (Valuation.ne_zero_iff _).mpr hx
      have hvy : w.valuation E y ≠ 0 := (Valuation.ne_zero_iff _).mpr hy
      have hValuationDistinct_27 : w.valuation E (x + y) ≠ 0 := (Valuation.ne_zero_iff _).mpr hxy
      have hle := (w.valuation E).map_add x y
      rw [← WithTop.coe_min, WithTop.coe_le_coe]
      rcases le_total (w.valuation E x) (w.valuation E y) with h | h
      · rw [max_eq_right h] at hle
        have := (WithZero.log_le_log hValuationDistinct_27 hvy).mpr hle
        have := min_le_right (-(WithZero.log (w.valuation E x))) (-(WithZero.log (w.valuation E y)))
        omega
      · rw [max_eq_left h] at hle
        have := (WithZero.log_le_log hValuationDistinct_27 hvx).mpr hle
        have := min_le_left (-(WithZero.log (w.valuation E x))) (-(WithZero.log (w.valuation E y)))
        omega)
    (by
      intro x y
      by_cases hx : x = 0
      · simp [hx]
      by_cases hy : y = 0
      · simp [hy]
      have hvx : w.valuation E x ≠ 0 := (Valuation.ne_zero_iff _).mpr hx
      have hvy : w.valuation E y ≠ 0 := (Valuation.ne_zero_iff _).mpr hy
      simp only [hx, hy, mul_eq_zero, or_self, if_false, map_mul, WithZero.log_mul hvx hvy]
      rw [← WithTop.coe_add]
      congr 1
      ring)

theorem withZeroIdentity_19 (w : HeightOneSpectrum (𝓞 E)) {x : E} (hx : x ≠ 0) :
    addValuationWithTop_3 w x = (((-(WithZero.log (w.valuation E x))) : ℤ) : WithTop ℤ) := by
  simp [addValuationWithTop_3, AddValuation.of_apply, hx]

variable {F : Type} [Field F] [NumberField F] [Algebra F E]

theorem existsHeightOneSpectrumAsIdeal (v : HeightOneSpectrum (𝓞 F)) :
    ∃ w : HeightOneSpectrum (𝓞 E), w.asIdeal.LiesOver v.asIdeal := by
  obtain ⟨Q, hQ, hlo⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 E) v.asIdeal
  have hNeInProof : Q ≠ ⊥ := by
    intro h
    apply v.ne_bot
    rw [hlo.over, h]
    exact Ideal.comap_bot_of_injective _ (FaithfulSMul.algebraMap_injective _ _)
  exact ⟨⟨Q, hQ.isPrime, hNeInProof⟩, hlo⟩

theorem algebraMapEqAsIdeal (v : HeightOneSpectrum (𝓞 F)) (w : HeightOneSpectrum (𝓞 E))
    [w.asIdeal.LiesOver v.asIdeal] {x : F} (hx : x ≠ 0) :
    addValuationWithTop_3 w (algebraMap F E x) =
      ((((v.asIdeal.ramificationIdx' w.asIdeal : ℕ) : ℤ) * (-(WithZero.log (v.valuation F x))) : ℤ) :
        WithTop ℤ) := by
  rw [withZeroIdentity_19 w ((map_ne_zero _).mpr hx), ← HeightOneSpectrum.valuation_liesOver E v w,
    WithZero.log_pow]
  congr 1
  simp

theorem asIdealPos_2 (v : HeightOneSpectrum (𝓞 F)) (w : HeightOneSpectrum (𝓞 E))
    [w.asIdeal.LiesOver v.asIdeal] : 0 < v.asIdeal.ramificationIdx' w.asIdeal :=
  Nat.pos_of_ne_zero (Ideal.IsDedekindDomain.ramificationIdx'_ne_zero_of_liesOver w.asIdeal v.ne_bot)

end frInProof_10

end

end IsogenyEstimates.F.CardDvdOfLeAbsNormNeZeroOfNonZeroTheory

namespace IsogenyEstimates.F.CardDvdOfLeAbsNormNeZeroOfNonZeroTheory

open IsogenyEstimates IsogenyEstimates.F NumberField IsDedekindDomain Polynomial WeierstrassCurve.Affine

noncomputable section

theorem coreEqIdeal_2 {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F)) {x : F}
    (hx : x ≠ 0) : Core.numberFieldHeightOneSpectrum v x =
      (Ideal.absNorm v.asIdeal : ℝ) ^ ((WithZero.log (v.valuation F x) : ℤ) : ℝ) := by
  have hvImpl : v.valuation F x ≠ 0 := (Valuation.ne_zero_iff _).mpr hx
  show (NumberField.HeightOneSpectrum.adicAbv F v) x = _
  rw [NumberField.HeightOneSpectrum.adicAbv_def, WithZeroMulInt.toNNReal_neg_apply _ hvImpl]
  have : (WithZero.unzero hvImpl).toAdd = WithZero.log (v.valuation F x) := by
    revert hvImpl
    generalize v.valuation F x = y
    intro hy
    obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
    rfl
  rw [this, Real.rpow_intCast]
  push_cast
  rfl

theorem gamDistinct_2 (submoduleMatrix_28 : IsogenyEstimates.C.matrixLeSubmodule) (frInProof_5 : IsogenyEstimates.C.SubmoduleCharZeroCondition_14) (frInProof_6 : IsogenyEstimates.C.SubmoduleCharZeroCondition_15) (frInProof_8 : V.NumberFieldAddSubgroupCondition_2) (frInProof_3 : IsogenyEstimates.F.SubmoduleCharZeroCondition_12)
    {F L submoduleCharZero : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
    [DecidableEq L] [Field submoduleCharZero] [CharZero submoduleCharZero] [DecidableEq submoduleCharZero] (φ : L →+* submoduleCharZero) (ψ : F →+* submoduleCharZero)
    (hψ : ∀ x, φ (algebraMap F L x) = ψ x)
    (periodPairDerivWeierstrassP_2 : F) (h0 : periodPairDerivWeierstrassP_2 ≠ 0) (h1 : periodPairDerivWeierstrassP_2 ≠ 1) (lL : L) (hAlgebraMapEqLL : algebraMap F L periodPairDerivWeierstrassP_2 = lL)
    (N : ℕ) (hN : 0 < N)
    (leRflLtPowSelf : (weierstrassCurveSubmodule lL).toAffine.Point) (hAddOrderOfEqN : addOrderOf leRflLtPowSelf = N)
    (m : (weierstrassCurveSubmodule lL).toAffine.Point →+ (weierstrassCurveSubmodule (φ lL)).toAffine.Point)
    (hm : Function.Injective m)
    (hms : ∀ (x y : L) (h : (weierstrassCurveSubmodule lL).toAffine.Nonsingular x y),
        ∃ h' : (weierstrassCurveSubmodule (φ lL)).toAffine.Nonsingular (φ x) (φ y),
          m (.some x y h) = .some (φ x) (φ y) h')
    (hDn : ∀ n, n ∣ N → ∀ i, ∃ c : F, ψ c =
      (MvPolynomialIsHomogeneousCondition_2 (φ lL) (AddSubgroup.zmultiples ((N / n) • m leRflLtPowSelf))).coeff i)
    (v : HeightOneSpectrum (𝓞 F)) (hv2Impl : v.valuation F (2 * (N : F)) = 1)
    (hvl : v.valuation F periodPairDerivWeierstrassP_2 < 1) :
    ∃ α, α ∣ N ∧ ∃ γ : F, γ ≠ 0 ∧
      ψ γ = V.gam (φ lL) (AddSubgroup.zmultiples ((N / α) • m leRflLtPowSelf)) ∧
      Core.numberFieldHeightOneSpectrum v γ ≤ (Ideal.absNorm v.asIdeal : ℝ) ^ (-(Real.sqrt N / 2)) ∧
      affineHeightImpl γ ≤ 2 * affineHeightImpl periodPairDerivWeierstrassP_2 + 20 * Real.log (2 * N) := by
  have hInjectiveEqAlgebraMap_3 : Function.Injective (algebraMap F L) := (algebraMap F L).injective
  have hAlgebraMapNeZero : lL ≠ 0 := by rw [← hAlgebraMapEqLL]; exact (_root_.map_ne_zero _).mpr h0
  have hl1Impl : lL ≠ 1 := fun h => h1 (hInjectiveEqAlgebraMap_3 (by rw [hAlgebraMapEqLL, h, map_one]))
  set IsDomainHenselianLocalRingCondition := AddSubgroup.zmultiples leRflLtPowSelf with extInProof_5
  have hCardEqCardZmultiples : Nat.card IsDomainHenselianLocalRingCondition = N := by rw [extInProof_5, Nat.card_zmultiples, hAddOrderOfEqN]
  have : Finite IsDomainHenselianLocalRingCondition := Nat.finite_of_card_ne_zero (by omega)
  have hValuationIdentityIdentity_48 : valuationIdentity lL IsDomainHenselianLocalRingCondition = N := hCardEqCardZmultiples
  have hAddSubgroupIdentity_10 : IsDomainHenselianLocalRingCondition.map m = AddSubgroup.zmultiples (m leRflLtPowSelf) := by
    rw [extInProof_5, AddMonoidHom.map_zmultiples]
  have hordm : addOrderOf (m leRflLtPowSelf) = N := by rw [addOrderOf_injective m hm leRflLtPowSelf, hAddOrderOfEqN]
  set K0 : Subfield L := (algebraMap F L).fieldRange with hK0
  have hByIdentity_479 : ∀ c : L, (∃ f : F, ψ f = φ c) → c ∈ K0 := by
    rintro c ⟨f, hf⟩
    refine ⟨f, φ.injective ?_⟩
    rw [hψ, hf]
  have hCoeffEqBy_28 : ∀ i, (MvPolynomialIsHomogeneousCondition_2 lL IsDomainHenselianLocalRingCondition).coeff i ∈ K0 := by
    intro i
    apply hByIdentity_479
    obtain ⟨c, hc⟩ := hDn N dvd_rfl i
    refine ⟨c, ?_⟩
    rw [hc, Nat.div_self hN, one_smul, ← hAddSubgroupIdentity_10, (frInProof_3 L submoduleCharZero φ lL m hms IsDomainHenselianLocalRingCondition).2.2.1,
      Polynomial.coeff_map]
  obtain ⟨w, hw⟩ := existsHeightOneSpectrumAsIdeal (E := L) v
  set e := v.asIdeal.ramificationIdx' w.asIdeal with he
  have hEPos : 0 < e := asIdealPos_2 v w
  have hValuationDistinct_15 : v.valuation F periodPairDerivWeierstrassP_2 ≠ 0 := (Valuation.ne_zero_iff _).mpr h0
  have hWithZeroEqBy : WithZero.log (v.valuation F periodPairDerivWeierstrassP_2) < 0 := by
    have := (WithZero.log_lt_log hValuationDistinct_15 one_ne_zero).mpr hvl
    simpa using this
  set o : ℕ := (-(WithZero.log (v.valuation F periodPairDerivWeierstrassP_2))).toNat with ho
  have hWithZeroIdentity_4 : ((o : ℕ) : ℤ) = -(WithZero.log (v.valuation F periodPairDerivWeierstrassP_2)) := by
    rw [ho, Int.toNat_of_nonneg (by omega)]
  have hFr : 0 < o := by omega
  have hwl : addValuationWithTop_3 w lL = ((((e * o : ℕ)) : ℤ) : WithTop ℤ) := by
    rw [← hAlgebraMapEqLL, algebraMapEqAsIdeal v w h0]
    congr 1
    push_cast
    rw [hWithZeroIdentity_4]
  have coreInProof_93 : addValuationWithTop_3 w (2 * (valuationIdentity lL IsDomainHenselianLocalRingCondition : L)) = 0 := by
    have h2 : (2 * (valuationIdentity lL IsDomainHenselianLocalRingCondition : L)) = algebraMap F L (2 * (N : F)) := by
      rw [hValuationIdentityIdentity_48, map_mul, map_natCast, map_ofNat]
    have hRootNeValuation : (2 * (N : F)) ≠ 0 := by
      have : (N : F) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
      exact mul_ne_zero two_ne_zero this
    rw [h2, algebraMapEqAsIdeal v w hRootNeValuation, hv2Impl]
    simp
  have hdivImpl : ∀ x ∈ K0, x ≠ 0 → ∃ k : ℤ, addValuationWithTop_3 w x = (((e : ℤ) * k : ℤ) : WithTop ℤ) := by
    rintro x ⟨f, rfl⟩ hx
    have hf : f ≠ 0 := fun h => hx (by rw [h, map_zero])
    exact ⟨_, algebraMapEqAsIdeal v w hf⟩
  obtain ⟨C0, hHineqSubmoduleMatrix, he0, hineq⟩ := submoduleMatrix_28 L (addValuationWithTop_3 w) lL hAlgebraMapNeZero hl1Impl IsDomainHenselianLocalRingCondition K0 e (e * o) coreInProof_93 hwl
    (Nat.mul_pos hEPos hFr) ⟨periodPairDerivWeierstrassP_2, hAlgebraMapEqLL⟩ hCoeffEqBy_28 hdivImpl
  have hHTIdentity_2 : C0 ≤ IsDomainHenselianLocalRingCondition := fun T hT => ((hHineqSubmoduleMatrix T).mp hT).1
  have : Finite C0 := Finite.of_injective _ (AddSubgroup.inclusion_injective hHTIdentity_2)
  set α := Nat.card C0 with hα
  have hCardEqCardPos : 0 < α := Nat.card_pos
  have hAddSubgroupIdentity : α ∣ N := hCardEqCardZmultiples ▸ AddSubgroup.card_dvd_of_le hHTIdentity_2
  have hNle : N ≤ 4 * o * α ^ 2 := by
    rw [hValuationIdentityIdentity_48] at hineq
    have : N * e ≤ (4 * o * α ^ 2) * e := by
      calc N * e ≤ 4 * (e * o) * α ^ 2 := hineq
        _ = (4 * o * α ^ 2) * e := by ring
    exact Nat.le_of_mul_le_mul_right this hEPos
  have hAddSubgroupIdentity_8 : C0.map m = AddSubgroup.zmultiples ((N / α) • m leRflLtPowSelf) := by
    have hle : C0.map m ≤ AddSubgroup.zmultiples (m leRflLtPowSelf) := hAddSubgroupIdentity_10 ▸ AddSubgroup.map_mono hHTIdentity_2
    have := hEqAddSubgroup (m leRflLtPowSelf) N hordm hN (C0.map m) hle
    rwa [AddSubgroup.card_map_of_injective hm] at this
  have hFr_3 := frInProof_3 L submoduleCharZero φ lL m hms C0
  have hCoeffEqBy_19 : ∀ i, (MvPolynomialIsHomogeneousCondition_2 lL C0).coeff i ∈ K0 := by
    intro i
    apply hByIdentity_479
    obtain ⟨c, hc⟩ := hDn α hAddSubgroupIdentity i
    refine ⟨c, ?_⟩
    rw [hc, ← hAddSubgroupIdentity_8, hFr_3.2.2.1, Polynomial.coeff_map]
  obtain ⟨γ, hγ⟩ := frInProof_5 L lL hAlgebraMapNeZero hl1Impl C0 he0 K0 ⟨periodPairDerivWeierstrassP_2, hAlgebraMapEqLL⟩ hCoeffEqBy_19
  have hFr_2 := frInProof_6 L (addValuationWithTop_3 w) lL hAlgebraMapNeZero hl1Impl C0 (by
    intro T hT
    rcases ((hHineqSubmoduleMatrix T).mp hT.1).2 with h | h
    · exact absurd h hT.2
    · exact h)
  rw [hwl] at hFr_2
  have hValueNonneg_24 : γ ≠ 0 := by
    intro h
    rw [← hγ, h, map_zero, AddValuation.map_zero] at hFr_2
    exact WithTop.top_ne_coe (by rw [hFr_2]; rfl)
  rw [← hγ, algebraMapEqAsIdeal v w hValueNonneg_24] at hFr_2
  have hValuationIdentityIdentity_53 : valuationIdentity lL C0 = α := rfl
  rw [hValuationIdentityIdentity_53, ← WithTop.coe_nsmul, WithTop.coe_inj] at hFr_2
  have hvalImpl : -(WithZero.log (v.valuation F γ)) = (α * o : ℕ) := by
    have h3 : (e : ℤ) * (-(WithZero.log (v.valuation F γ))) = (e : ℤ) * ((α * o : ℕ) : ℤ) := by
      rw [hFr_2]; push_cast; ring
    exact mul_left_cancel₀ (by exact_mod_cast hEPos.ne') h3
  refine ⟨α, hAddSubgroupIdentity, γ, hValueNonneg_24, ?_, ?_, ?_⟩
  · rw [← hψ, hγ, ← hFr_3.2.2.2, hAddSubgroupIdentity_8]
  · rw [coreEqIdeal_2 v hValueNonneg_24]
    have aevalInProof_81 : (1 : ℝ) ≤ Ideal.absNorm v.asIdeal := by
      have : Ideal.absNorm v.asIdeal ≠ 0 :=
        Ideal.absNorm_ne_zero_of_nonZeroDivisors ⟨v.asIdeal, mem_nonZeroDivisors_of_ne_zero v.ne_bot⟩
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr this
    apply Real.rpow_le_rpow_of_exponent_le aevalInProof_81
    have differentiableOnEqExp : ((WithZero.log (v.valuation F γ) : ℤ) : ℝ) = -((α * o : ℕ) : ℝ) := by
      have : WithZero.log (v.valuation F γ) = -((α * o : ℕ) : ℤ) := by omega
      rw [this]; push_cast; ring
    rw [differentiableOnEqExp, neg_le_neg_iff]
    have hsq : Real.sqrt N ≤ 2 * ((α * o : ℕ) : ℝ) := by
      rw [Real.sqrt_le_left (by positivity)]
      have : (N : ℝ) ≤ 4 * o * α ^ 2 := by exact_mod_cast hNle
      have hPrimrecSuccIdentity : (1 : ℝ) ≤ o := by exact_mod_cast hFr
      push_cast
      nlinarith
    linarith
  · have hh := frInProof_8 L lL hAlgebraMapNeZero hl1Impl C0 he0
    have hlh : affineHeightImpl lL = affineHeightImpl periodPairDerivWeierstrassP_2 := by rw [← hAlgebraMapEqLL]; exact IsogenyEstimates.G.affineHeightIdentity_2 F L _ periodPairDerivWeierstrassP_2
    rw [← hγ, IsogenyEstimates.G.affineHeightIdentity_2 F L (algebraMap F L), hlh] at hh
    refine le_trans hh ?_
    have hα1 : (1 : ℝ) ≤ α := by exact_mod_cast hCardEqCardPos
    have hLeOfDvdIdentity_6 : (α : ℝ) ≤ N := by exact_mod_cast Nat.le_of_dvd hN hAddSubgroupIdentity
    have : Real.log (2 * (valuationIdentity lL C0 : ℝ)) ≤ Real.log (2 * N) := by
      rw [hValuationIdentityIdentity_53]; exact Real.log_le_log (by positivity) (by linarith)
    linarith

end

end IsogenyEstimates.F.CardDvdOfLeAbsNormNeZeroOfNonZeroTheory

namespace IsogenyEstimates.F.CardDvdOfLeAbsNormNeZeroOfNonZeroTheory

open IsogenyEstimates IsogenyEstimates.F NumberField IsDedekindDomain Polynomial WeierstrassCurve.Affine

noncomputable section

theorem lamNeZero_5 {K : Type} [Field K] [CharZero K] {W : WeierstrassCurve K} (fr : Frame W) :
    fr.lam ≠ 0 := by
  have memComplSingletonIff : fr.e 2 - fr.e 0 ≠ 0 := sub_ne_zero.2 (fun h => by have := fr.inj h; simp at this)
  exact div_ne_zero memComplSingletonIff (subNeZero_3 fr)

theorem lamNeOne_3 {K : Type} [Field K] [CharZero K] {W : WeierstrassCurve K} (fr : Frame W) :
    fr.lam ≠ 1 := by
  intro h
  have h1 := subNeZero_3 fr
  have h2 : fr.e 2 - fr.e 1 ≠ 0 := sub_ne_zero.2 (fun h => by have := fr.inj h; simp at this)
  unfold Frame.lam at h
  rw [div_eq_one_iff_eq h1] at h
  exact h2 (by linear_combination h)

theorem valuationEqOne_191 {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F)) {x : F}
    (h : Core.numberFieldHeightOneSpectrum v x = 1) : v.valuation F x = 1 := by
  have hs := WithZeroMulInt.toNNReal_strictMono (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal v)
  apply hs.injective
  rw [map_one]
  have h' : (NumberField.HeightOneSpectrum.adicAbv F v) x = 1 := h
  rw [NumberField.HeightOneSpectrum.adicAbv_def] at h'
  exact_mod_cast h'

theorem valuationLtOne_126 {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F)) {x : F}
    (h : Core.numberFieldHeightOneSpectrum v x < 1) : v.valuation F x < 1 := by
  have hs := WithZeroMulInt.toNNReal_strictMono (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal v)
  rw [← hs.lt_iff_lt, map_one]
  have h' : (NumberField.HeightOneSpectrum.adicAbv F v) x < 1 := h
  rw [NumberField.HeightOneSpectrum.adicAbv_def] at h'
  exact_mod_cast h'

theorem gamNeCore (frInProof_2 : IsogenyEstimates.F.NumberFieldWeierstrassCurveCondition_74) (frInProof_4 : IsogenyEstimates.C.SubmoduleCharZeroCondition_2) (frInProof_7 : IsogenyEstimates.C.NumberFieldWeierstrassCurveCondition_66) (frInProof_9 : NumberFieldWeierstrassCurveCondition_49)
    (submoduleMatrix_28 : IsogenyEstimates.C.matrixLeSubmodule) (frInProof_5 : IsogenyEstimates.C.SubmoduleCharZeroCondition_14) (frInProof_6 : IsogenyEstimates.C.SubmoduleCharZeroCondition_15) (frInProof_8 : V.NumberFieldAddSubgroupCondition_2) (frInProof_3 : IsogenyEstimates.F.SubmoduleCharZeroCondition_12)
    (K : Type) [Field K] [NumberField K] (W : WeierstrassCurve K) [W.IsElliptic] (N : ℕ)
    (T : Pt W) (hS : UltrafilterTendstoTendstoCharZero W N T) (fr : Frame W) (fr' : Frame W)
    (hFrMembership : fr' ∈ ({fr, fr.frameInProof_44, fr.frameInProof_45} : Set (Frame W)))
    (v : HeightOneSpectrum (𝓞 (intermediateFieldAlgebraicClosure W))) (coreInProof_93 : Core.numberFieldHeightOneSpectrum v (2 * (N : intermediateFieldAlgebraicClosure W)) = 1)
    (hlam : Core.numberFieldHeightOneSpectrum v fr'.lamDivMem < 1) :
    ∃ α : ℕ, α ∣ N ∧ ∃ hγ : V.gam fr'.lam (fr'.addSubgroupLam N T α) ∈ intermediateFieldAlgebraicClosure W,
      V.gam fr'.lam (fr'.addSubgroupLam N T α) ≠ 0 ∧
      Core.numberFieldHeightOneSpectrum v (⟨V.gam fr'.lam (fr'.addSubgroupLam N T α), hγ⟩ : intermediateFieldAlgebraicClosure W) ≤
          (Ideal.absNorm v.asIdeal : ℝ) ^ (-(Real.sqrt N / 2)) ∧
        affineHeightImpl (V.gam fr'.lam (fr'.addSubgroupLam N T α)) ≤ 2 * affineHeightImpl fr'.lam + 20 * Real.log (2 * N) := by
  obtain ⟨hNF, _, hsub, hfr⟩ := frInProof_2 K W N T hS fr
  obtain ⟨hl, leRflLtPowSelf, hAddOrderOfIdentity, hx, hy⟩ := hfr fr' hFrMembership
  let _ : NumberField (KInProof fr T) := hNF
  let ι : intermediateFieldAlgebraicClosure W →+* KInProof fr T :=
    (algebraMap (intermediateFieldAlgebraicClosure W) (AlgebraicClosure K)).codRestrict (KInProof fr T) (fun x => hsub x x.2)
  let _ : Algebra (intermediateFieldAlgebraicClosure W) (KInProof fr T) := ι.toAlgebra
  let φ : KInProof fr T →+* AlgebraicClosure K := algebraMap (KInProof fr T) (AlgebraicClosure K)
  let ψ : intermediateFieldAlgebraicClosure W →+* AlgebraicClosure K := algebraMap (intermediateFieldAlgebraicClosure W) (AlgebraicClosure K)
  have hψ : ∀ x, φ (algebraMap (intermediateFieldAlgebraicClosure W) (KInProof fr T) x) = ψ x := fun x => by
    rw [RingHom.algebraMap_toAlgebra]; exact IntermediateField.algebraMap_apply (KInProof fr T) (ι x)
  have hN : 0 < N := hS.1
  have haddImpl : ∀ P Q : Pt W, fr'.mvPolynomialEqAeval (P + Q) = fr'.mvPolynomialEqAeval P + fr'.mvPolynomialEqAeval Q := (frInProof_7 K W fr').2.1
  let frLam : Pt W →+ (weierstrassCurveSubmodule fr'.lam).toAffine.Point := AddMonoidHom.mk' fr'.mvPolynomialEqAeval haddImpl
  have hInjectiveEqFr : Function.Injective fr'.mvPolynomialEqAeval := (frInProof_7 K W fr').2.2.1
  have hAddOrderOfIdentity_2 : addOrderOf (fr'.mvPolynomialEqAeval T) = N := by
    have := addOrderOf_injective frLam hInjectiveEqFr T
    rw [← hS.2.1]; exact this
  obtain ⟨m, hm, hms⟩ := frInProof_4 (KInProof fr T) (AlgebraicClosure K) φ ⟨fr'.lam, hl⟩
  have hMulLeT : m leRflLtPowSelf = fr'.mvPolynomialEqAeval T := by
    have hordm : addOrderOf (m leRflLtPowSelf) = N := by rw [addOrderOf_injective m hm leRflLtPowSelf, hAddOrderOfIdentity]
    revert hx hy hordm
    rcases leRflLtPowSelf with _ | ⟨x, y, hxy⟩
    · intro _ _ hordm
      change addOrderOf (m 0) = N at hordm
      change m 0 = fr'.mvPolynomialEqAeval T
      rw [map_zero] at hordm ⊢
      have hN1 : N = 1 := by rw [← hordm, addOrderOf_zero]
      rw [hN1] at hAddOrderOfIdentity_2
      exact (AddMonoid.addOrderOf_eq_one_iff.mp hAddOrderOfIdentity_2).symm
    · intro hx hy _
      obtain ⟨h', hm'⟩ := hms x y hxy
      rw [hm']
      revert hx hy hAddOrderOfIdentity_2
      rcases fr'.mvPolynomialEqAeval T with _ | ⟨x', y', hxy'⟩
      · intro hAddOrderOfIdentity_2 _ _
        exfalso
        change addOrderOf (0 : (weierstrassCurveSubmodule fr'.lam).toAffine.Point) = N at hAddOrderOfIdentity_2
        rw [addOrderOf_zero] at hAddOrderOfIdentity_2
        rw [← hAddOrderOfIdentity_2] at hAddOrderOfIdentity
        exact Point.some_ne_zero hxy (AddMonoid.addOrderOf_eq_one_iff.mp hAddOrderOfIdentity)
      · intro _ hx hy
        have hx' : φ x = x' := hx
        have hy' : φ y = y' := hy
        subst hx' hy'
        rfl
  have shortInProof_3 : ∀ n, fr'.addSubgroupLam N T n = AddSubgroup.zmultiples ((N / n) • m leRflLtPowSelf) := by
    intro n
    rw [hMulLeT]
    show AddSubgroup.zmultiples (fr'.mvPolynomialEqAeval ((N / n) • T)) = _
    rw [show fr'.mvPolynomialEqAeval ((N / n) • T) = frLam ((N / n) • T) from rfl, map_nsmul]
    rfl
  have hDn : ∀ n, n ∣ N → ∀ i, ∃ c : intermediateFieldAlgebraicClosure W, ψ c =
      (MvPolynomialIsHomogeneousCondition_2 (φ ⟨fr'.lam, hl⟩) (AddSubgroup.zmultiples ((N / n) • m leRflLtPowSelf))).coeff i := by
    intro n hn i
    have := frInProof_9 K W N T hS fr' n hn i
    rw [shortInProof_3 n] at this
    exact ⟨⟨_, this⟩, rfl⟩
  have hAlgebraMapEqLL : algebraMap (intermediateFieldAlgebraicClosure W) (KInProof fr T) fr'.lamDivMem = ⟨fr'.lam, hl⟩ := Subtype.ext rfl
  have h0 : fr'.lamDivMem ≠ 0 := fun h => lamNeZero_5 fr' (congrArg Subtype.val h)
  have h1 : fr'.lamDivMem ≠ 1 := fun h => lamNeOne_3 fr' (congrArg Subtype.val h)
  obtain ⟨α, hAddSubgroupIdentity, γ, hValueNonneg_24, hGamDistinctSubmoduleMatrix, habs, hh⟩ := gamDistinct_2 submoduleMatrix_28 frInProof_5 frInProof_6 frInProof_8 frInProof_3 φ ψ hψ
    fr'.lamDivMem h0 h1 ⟨fr'.lam, hl⟩ hAlgebraMapEqLL N hN leRflLtPowSelf hAddOrderOfIdentity m hm hms hDn v
    (valuationEqOne_191 v coreInProof_93) (valuationLtOne_126 v hlam)
  have hgam : V.gam fr'.lam (fr'.addSubgroupLam N T α) = ψ γ := by rw [shortInProof_3 α, hGamDistinctSubmoduleMatrix]; rfl
  have hmem : V.gam fr'.lam (fr'.addSubgroupLam N T α) ∈ intermediateFieldAlgebraicClosure W := by rw [hgam]; exact γ.2
  refine ⟨α, hAddSubgroupIdentity, hmem, ?_, ?_, ?_⟩
  · rw [hgam]; exact (_root_.map_ne_zero ψ).mpr hValueNonneg_24
  · have : (⟨V.gam fr'.lam (fr'.addSubgroupLam N T α), hmem⟩ : intermediateFieldAlgebraicClosure W) = γ := Subtype.ext hgam
    rw [this]; exact habs
  · rw [hgam, IsogenyEstimates.G.affineHeightIdentity_2 (intermediateFieldAlgebraicClosure W) (AlgebraicClosure K) ψ, ← affineHeightIdentity_6]
    exact hh

end

end IsogenyEstimates.F.CardDvdOfLeAbsNormNeZeroOfNonZeroTheory

namespace IsogenyEstimates.F

open IsogenyEstimates NumberField IsDedekindDomain

theorem frInProof (frInProof_2 : NumberFieldWeierstrassCurveCondition_74) (frInProof_3 : SubmoduleCharZeroCondition_12) : TendstoFilterCondition_3 := by
  intro K _ _ W _ N T hS fr fr' hFrMembership v h2 hl
  obtain ⟨α, hAddSubgroupIdentity, hγ, hValueNonneg_24, habs, hh⟩ := CardDvdOfLeAbsNormNeZeroOfNonZeroTheory.gamNeCore frInProof_2 IsogenyEstimates.C.submoduleToAffine IsogenyEstimates.C.addIdentityBijective
    IsogenyEstimates.F.maxSynthPendingDepthInProof_25 IsogenyEstimates.C.mvPolynomialInProof_291 IsogenyEstimates.C.submoduleMulMem IsogenyEstimates.C.submoduleAddValuation IsogenyEstimates.V.maxSynthPendingDepthInProof_22 frInProof_3
    K W N T hS fr fr' hFrMembership v h2 hl
  exact ⟨α, hAddSubgroupIdentity, hValueNonneg_24, hγ, habs, hh⟩

theorem tendstoTendstoConstNhds : TendstoFilterCondition_4 := by
  intro carrierInProof_30 _ _ _ _ _ _ _
  refine CardDvdOfLeAbsNormNeZeroOfNonZeroTheory.finrankFinrankPos_35 (CardDvdOfLeAbsNormNeZeroOfNonZeroTheory.logLeFinrank_15 ?_)
  intro K _ _ W _ N T hS fr v h2 hl
  obtain ⟨α, hAddSubgroupIdentity, hValueNonneg_24, hγ, habs, hh⟩ := carrierInProof_30 K W N T hS fr fr (Set.mem_insert _ _) v h2 hl
  exact ⟨α, hAddSubgroupIdentity, hγ, hValueNonneg_24, habs, hh⟩

theorem memInsert_2 (frInProof_2 : NumberFieldWeierstrassCurveCondition_74) (frInProof_3 : SubmoduleCharZeroCondition_12) : NumberFieldWeierstrassCurveCondition_25 :=
  CardDvdOfLeAbsNormNeZeroOfNonZeroTheory.finrankFinrankPos_35 (CardDvdOfLeAbsNormNeZeroOfNonZeroTheory.logLeFinrank_15 (fun K _ _ W _ N T hS fr v h2 hl =>
    CardDvdOfLeAbsNormNeZeroOfNonZeroTheory.gamNeCore frInProof_2 IsogenyEstimates.C.submoduleToAffine IsogenyEstimates.C.addIdentityBijective IsogenyEstimates.F.maxSynthPendingDepthInProof_25
      IsogenyEstimates.C.mvPolynomialInProof_291 IsogenyEstimates.C.submoduleMulMem IsogenyEstimates.C.submoduleAddValuation IsogenyEstimates.V.maxSynthPendingDepthInProof_22 frInProof_3
      K W N T hS fr fr (Set.mem_insert _ _) v h2 hl))

end IsogenyEstimates.F
