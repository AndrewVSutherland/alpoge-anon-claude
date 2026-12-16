module
public import P.GaloisPrimeEstimates.ResidueCoordinates.Quantitative
public import P.GaloisReductionEstimates.EquivariantFamilies.XBound
public import P.GaloisPrimeEstimates.ResidueCoordinates.CardLeMatrix
public import P.GaloisPrimeEstimates.ResidueCoordinates.IdealQuotient
public import P.GaloisPrimeEstimates.ResidueCoordinates.DistLeCard
public import P.GaloisPrimeEstimates.ResidueCoordinates.AlgebraMap

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open scoped NNReal BigOperators NumberField
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl
open ArithmeticProofFramework RadialMetricAction ArithmeticProofFramework.ResidueGeometry ZeroFreeHalfPlane.Field

namespace XToNNRealLeIffLeCoeTheory

theorem unfoldSqrtLeSqrtLe_3 {τ L L' : ℝ} (hτ : 0 ≤ τ) (hlength : L ≤ L') : binEntropyBound τ L ≤ binEntropyBound τ L' := by
  unfold binEntropyBound
  apply Real.sqrt_le_sqrt
  linarith [mul_le_mul_of_nonneg_left hlength hτ]

theorem recInlLePow {T c D q Ω recInl h : ℝ} (hT : 100 ≤ T) (hc1 : 1 ≤ c) (hcTImpl : c ≤ T) (hOneLeRecInl : 1 ≤ recInl)
    (hh : T ^ 40 ≤ h) (hq : T ^ 3 * h * D * T ^ 41 ≤ q) (hD0 : 0 < D) (mvPowerSeriesPderiv : T ^ 50 * recInl ≤ Ω)
    (hPowLeD : Ω * T ^ 50 ≤ D) :
    10 * c ^ 5 * (T * D / q + T * (Ω + recInl) / D + recInl / Ω) ≤ 30 * (T ^ 40)⁻¹ := by
  have hT0Impl : 0 < T := by linarith
  have coefficientNormInProof : 1 ≤ T := by linarith
  have hPowEqPowLePowRight_2 : 0 < T ^ 45 := pow_pos hT0Impl 45
  have hOrderBound : 0 < T ^ 40 := pow_pos hT0Impl 40
  have hLamEqZeroLe : 0 < T ^ 50 := pow_pos hT0Impl 50
  have hValuePos_34 : 0 < Ω := lt_of_lt_of_le (by positivity) mvPowerSeriesPderiv
  have hq0Impl : 0 < q := lt_of_lt_of_le (by have : 0 < h := lt_of_lt_of_le hOrderBound hh; positivity) hq
  have e1 : T * D / q ≤ (T ^ 45)⁻¹ := by
    rw [div_le_iff₀ hq0Impl, inv_mul_eq_div, le_div_iff₀ hPowEqPowLePowRight_2]
    have a : T * T ^ 45 ≤ T ^ 3 * h * T ^ 41 := by
      calc T * T ^ 45 = T ^ 46 := by ring
        _ ≤ T ^ 84 := pow_le_pow_right₀ coefficientNormInProof (by norm_num)
        _ = T ^ 3 * T ^ 40 * T ^ 41 := by ring
        _ ≤ T ^ 3 * h * T ^ 41 := by gcongr
    have b : T * D * T ^ 45 ≤ T ^ 3 * h * D * T ^ 41 := by
      have := mul_le_mul_of_nonneg_right a hD0.le
      linarith [show T * D * T ^ 45 = T * T ^ 45 * D by ring, show T ^ 3 * h * D * T ^ 41 = T ^ 3 * h * T ^ 41 * D by ring]
    linarith
  have hRecInlEqBy : recInl ≤ Ω := by
    have : recInl ≤ T ^ 50 * recInl := le_mul_of_one_le_left (by linarith) (one_le_pow₀ coefficientNormInProof)
    linarith
  have e2 : T * (Ω + recInl) / D ≤ (T ^ 45)⁻¹ := by
    rw [div_le_iff₀ hD0, inv_mul_eq_div, le_div_iff₀ hPowEqPowLePowRight_2]
    have a : T * (Ω + recInl) * T ^ 45 ≤ 2 * Ω * T ^ 46 := by
      have := mul_le_mul_of_nonneg_right (show Ω + recInl ≤ 2 * Ω by linarith) (pow_pos hT0Impl 46).le
      linarith [show T * (Ω + recInl) * T ^ 45 = (Ω + recInl) * T ^ 46 by ring, show 2 * Ω * T ^ 46 = 2 * Ω * T ^ 46 by ring]
    have b : 2 * T ^ 46 ≤ T ^ 50 := by
      have : T ^ 50 = T ^ 4 * T ^ 46 := by ring
      have h4 : (2 : ℝ) ≤ T ^ 4 := by nlinarith [one_le_pow₀ (n := 3) coefficientNormInProof, pow_succ T 3]
      nlinarith [pow_pos hT0Impl 46]
    have c := mul_le_mul_of_nonneg_left b hValuePos_34.le
    linarith [show Ω * (2 * T ^ 46) = 2 * Ω * T ^ 46 by ring]
  have e3Impl : recInl / Ω ≤ (T ^ 45)⁻¹ := by
    rw [div_le_iff₀ hValuePos_34, inv_mul_eq_div, le_div_iff₀ hPowEqPowLePowRight_2]
    have : T ^ 45 ≤ T ^ 50 := pow_le_pow_right₀ coefficientNormInProof (by norm_num)
    nlinarith
  have complexInProof_9 : c ^ 5 ≤ T ^ 5 := pow_le_pow_left₀ (by linarith) hcTImpl 5
  have hs : 0 ≤ T * D / q + T * (Ω + recInl) / D + recInl / Ω := by positivity
  have k : T ^ 5 * (T ^ 45)⁻¹ = (T ^ 40)⁻¹ := by
    field_simp
  calc 10 * c ^ 5 * (T * D / q + T * (Ω + recInl) / D + recInl / Ω)
      ≤ 10 * T ^ 5 * (T * D / q + T * (Ω + recInl) / D + recInl / Ω) := by gcongr
    _ ≤ 10 * T ^ 5 * (3 * (T ^ 45)⁻¹) := by gcongr; linarith
    _ = 30 * (T ^ 5 * (T ^ 45)⁻¹) := by ring
    _ = 30 * (T ^ 40)⁻¹ := by rw [k]

end XToNNRealLeIffLeCoeTheory

open XToNNRealLeIffLeCoeTheory

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
variable {w : PairMemDomUpperData L} {sc : UltrafilterTendstoAtTopRepData} {g : TendstoFinsetSumCondition} {lab : L ≃ₐ[ℚ] L} {σ : Type} [Fintype σ] [DecidableEq σ]
  {S : σ → DepTauCardDepData g} {hi : σ → ℝ} {q : σ → ℕ} [∀ α, NeZero (q α)] {J : ∀ α, w.AtTopMeasureCondition sc lab (q α) (S α).of_applyInProof}
  {p : valuationSubringInProof L} {s : σ → ℝ} {cS : ℕ}

theorem spanUnivBound (ST : LabNeZeroOfApplyScData w sc g lab S hi q J p s cS) (hc : w.algebraMapInProof ≤ sc.T)
    (xInProof_13 : ∀ α, (S α).BelowInProof (hi α)) (hf : ∀ α i, (S α).f i ≤ sc.n) (hP : ((p.1.P : ℕ) : ℝ) ≤ sc.T)
    (hσ : (Fintype.card σ : ℝ) ≤ sc.T) (hs : ∀ α, s α = 0 ∨ g.β / sc.T ≤ s α ∧ s α ≤ g.β * sc.T)
    {s₀ : ℝ≥0} (hs₀ : ∀ α, s α ≤ s₀) (realInProof_68 : (s₀ : ℝ) ≤ g.β * sc.T) {z : ℝ}
    (hq : ∀ α, (Fintype.card w.D : ℝ) * Real.log (q α) ≤ z) (hz : z ≤ sc.T)
    (π : 𝓞 L) (hValueEqZero_34 : p.1.ι π = 0) (hValueNeZero : π ≠ 0) (numberFieldHouse_2 : NumberField.house (π : L) ≤ sc.T)
    (numberFieldHouse_5 : NumberField.house ((π : L)⁻¹) ≤ sc.T) (𝔫 : Ideal (𝓞 L)) (hRingHomIdentity_2 : 𝔫 ≠ ⊥) (hIdealBound : 𝔫 ≤ Ideal.span {π})
    (Ω : σ → ℕ) (hOneBound_33 : ∀ α, 1 ≤ Ω α)
    (mvPowerSeriesPderiv : ∀ α, sc.T ^ 50 * (Ideal.absNorm 𝔫 : ℝ) ^ ((1 : ℝ) / Fintype.card w.D) ≤ Ω α)
    (hPowLeD : ∀ α, (Ω α : ℝ) * sc.T ^ 50 ≤ ST.D α)
    {carrierInProof_19 : σ → Type} [∀ α, Fintype (carrierInProof_19 α)] [∀ α, Nonempty (carrierInProof_19 α)] [∀ α, DecidableEq (carrierInProof_19 α)]
    (hvImpl : ∀ α, Real.log (Fintype.card (carrierInProof_19 α)) ≤ z)
    (X : MixedSampleSpace → ∀ α, expIdentity w.D (q α)) (Rx : MixedSampleSpace → ∀ α, carrierInProof_19 α) (G : MixedSampleSpace → ST.RedData)
    (Y₀ : MixedSampleSpace → ∀ α, expIdentity w.D (ST.D α)) (X'' : MixedSampleSpace → ∀ α, expIdentity w.D (q α))
    (hU : IsUniformLocal (pairVariables (fun ω α => ((X'' ω α, Y₀ ω α), Rx ω α)) G))
    (hX : ∀ ω α, X ω α = X'' ω α - expIdentity_2 (w.linearIndependentMemSubmodule lab) (q α) (π * lieLeNorm (w.linearIndependentMemSubmodule lab) (Y₀ ω α))) :
    (w.surjectiveIffValuation p).b (w.spanUniv_2 J fun α ω => X ω α)
        ((w.surjectiveIffValuation p).isUnitIffEval (normLeBoundedContinuousFunction w.W (fun α ω => X'' ω α) (fun α => (s α).toNNReal) ⊞₂
          spanUnivLab ST s₀ G)) -
        Fintype.card σ * s₀ * (200 * Fintype.card σ * ST.scInProof.e * sc.T) -
        3 * sc.T * (Fintype.card σ * s₀ * (2 * binEntropyBound (30 * (sc.T ^ 40)⁻¹) (2 * sc.T))) ≤
      (w.surjectiveIffValuation p).b (w.spanUniv_2 J fun α ω => X ω α)
        ((w.surjectiveIffValuation p).isUnitIffEval ((boxSum Finset.univ fun α => (s α).toNNReal • entropyFiltration w.W
          (fun ω => (Ideal.Quotient.mk 𝔫 (w.submoduleInProof_5 lab (fun o => X o α) ω), elimInProof_10 (Ω α) (X ω α), Rx ω α))) ⊞₂
          spanUnivLab ST s₀ G)) := by
  classical
  have hT : (100 : ℝ) ≤ sc.T := sc.tEqLeSelfPowLe
  have hT0Impl : (0 : ℝ) < sc.T := by linarith
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := by linarith
  set b := w.linearIndependentMemSubmodule lab with hBEqMatrix
  have hb : BasisOneLeCardLeHouseData b w.algebraMapInProof := w.algebraMapInProof_5.algebraMapInProof_12 lab
  set d : ℝ := (Fintype.card w.D : ℝ) with hd
  set recInl : ℝ := (Ideal.absNorm 𝔫 : ℝ) ^ ((1 : ℝ) / Fintype.card w.D) with idealAbsNorm_16
  have hOneLeRecInl : 1 ≤ recInl := by
    apply Real.one_le_rpow _ (by positivity)
    have : Ideal.absNorm 𝔫 ≠ 0 := fun h0 => hRingHomIdentity_2 (Ideal.absNorm_eq_zero_iff.mp h0)
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr this
  have extInProof : IsUniformLocal fun ω α => ((X'' ω α, Y₀ ω α), Rx ω α) := ArithmeticProofFramework.ResidueGeometry.ExportDependsOnTheory.submoduleSubmoduleHA hU
  have hG : IsUniformLocal G := ArithmeticProofFramework.ResidueGeometry.ExportDependsOnTheory.submoduleHASubmodule hU
  have hXIdentity_5 : ∀ α, IsUniformLocal (pairVariables (fun ω => X'' ω α) (fun ω => Y₀ ω α)) := fun α =>
    ArithmeticProofFramework.ResidueGeometry.ExportDependsOnTheory.submoduleSubmoduleHA
      (((iffCardSubmoduleIndep (E := fun α ω => ((X'' ω α, Y₀ ω α), Rx ω α))).mp extInProof).1 α)
  let e : (∀ α, (expIdentity w.D (q α) × expIdentity w.D (ST.D α)) × carrierInProof_19 α) ≃
      (∀ α, expIdentity w.D (q α)) × (∀ α, expIdentity w.D (ST.D α) × carrierInProof_19 α) :=
    { toFun := fun f => (fun α => (f α).1.1 - expIdentity_2 b (q α) (π * lieLeNorm b (f α).1.2), fun α => ((f α).1.2, (f α).2))
      invFun := fun g => fun α => ((g.1 α + expIdentity_2 b (q α) (π * lieLeNorm b (g.2 α).1), (g.2 α).1), (g.2 α).2)
      left_inv := fun f => by funext α; simp
      right_inv := fun g => by ext <;> simp }
  have evalInProof_31 : IsUniformLocal fun ω α => X ω α := by
    have h2 := ArithmeticProofFramework.ResidueGeometry.ExportDependsOnTheory.submoduleIndep extInProof e
    have h3 : (fun ω => e (fun α => ((X'' ω α, Y₀ ω α), Rx ω α))) =
        pairVariables (fun ω α => X ω α) (fun ω α => (Y₀ ω α, Rx ω α)) := by
      funext ω; simp [e, pairVariables, hX, b]
    rw [h3] at h2
    exact ArithmeticProofFramework.ResidueGeometry.ExportDependsOnTheory.submoduleSubmoduleHA h2
  have hHyx_2 : ∀ α, IsUniformLocal fun ω => X ω α := fun α => ((iffCardSubmoduleIndep (E := fun α ω => X ω α)).mp evalInProof_31).1 α
  have hcvImpl : ∀ α, ∃ (C : MixedSampleSpace → ℕ) (Y' : MixedSampleSpace → expIdentity w.D (ST.D α)),
      IsDeterminedBy C (pairVariables (fun ω => X'' ω α) (fun ω => Y₀ ω α)) ∧ Indep C (fun ω => X'' ω α) ∧
      IsDeterminedBy Y' (pairVariables (fun ω => X'' ω α - expIdentity_2 b (q α) (π * lieLeNorm b (Y₀ ω α))) (fun ω => Y₀ ω α)) ∧
      IsDeterminedBy (fun ω => Y₀ ω α) (pairVariables (fun ω => X'' ω α - expIdentity_2 b (q α) (π * lieLeNorm b (Y₀ ω α))) Y') ∧
      IsUniformLocal (pairVariables (fun ω => X'' ω α - expIdentity_2 b (q α) (π * lieLeNorm b (Y₀ ω α))) Y') ∧
      ∃ (f : expIdentity w.D (q α) × ℕ → ((𝓞 L ⧸ 𝔫) × (w.D → ℕ)) × expIdentity w.D (ST.D α))
        (g : ((𝓞 L ⧸ 𝔫) × (w.D → ℕ)) × expIdentity w.D (ST.D α) → expIdentity w.D (q α) × ℕ),
        eventProbability (fun ω => f (X'' ω α, C ω) ≠ (idealQuotient_4 b 𝔫 (Ω α) (X'' ω α - expIdentity_2 b (q α) (π * lieLeNorm b (Y₀ ω α))), Y' ω)) ≤
          10 * w.algebraMapInProof ^ 5 * (sc.T * (ST.D α : ℝ) / q α + sc.T * ((Ω α : ℝ) + recInl) / ST.D α + recInl / Ω α) ∧
        eventProbability (fun ω => g (idealQuotient_4 b 𝔫 (Ω α) (X'' ω α - expIdentity_2 b (q α) (π * lieLeNorm b (Y₀ ω α))), Y' ω) ≠ (X'' ω α, C ω)) ≤
          10 * w.algebraMapInProof ^ 5 * (sc.T * (ST.D α : ℝ) / q α + sc.T * ((Ω α : ℝ) + recInl) / ST.D α + recInl / Ω α) :=
    fun α => submoduleExpIdentity_19 hb hValueNeZero hRingHomIdentity_2 hIdealBound le_rfl hOneLeRecInl numberFieldHouse_2 numberFieldHouse_5 (hOneBound_33 α) (hXIdentity_5 α)
  choose C Y' hCf indepInProof_40 hXInProof_6 xInProof_15 hIndepEqIndepIff cf cg hcf hcg using hcvImpl
  have hτ : ∀ α, 10 * w.algebraMapInProof ^ 5 * (sc.T * (ST.D α : ℝ) / q α + sc.T * ((Ω α : ℝ) + recInl) / ST.D α + recInl / Ω α) ≤
      30 * (sc.T ^ 40)⁻¹ := fun α =>
    recInlLePow hT hb.one_le hc hOneLeRecInl
      ((pow_le_pow_right₀ coefficientNormInProof (by norm_num : 40 ≤ 41)).trans (by exact_mod_cast ST.hPowLeH)) (ST.hPowBound_13 α) (Nat.cast_pos.mpr (NeZero.pos _)) (mvPowerSeriesPderiv α) (hPowLeD α)
  have hτ2 : 30 * (sc.T ^ 40)⁻¹ ≤ 1 / 2 := by
    have : (100 : ℝ) ≤ sc.T ^ 40 := hT.trans (le_self_pow₀ (by linarith) (by norm_num))
    rw [← div_eq_mul_inv, div_le_iff₀ (by linarith)]; linarith
  have inlInProof_57 : 0 ≤ 30 * (sc.T ^ 40)⁻¹ := by positivity
  have hCastPosIdentity : ∀ α, (0 : ℝ) < q α := fun α => Nat.cast_pos.mpr (NeZero.pos _)
  have hNNRealIdentity : ∀ α, (0 : ℝ) < ST.D α := fun α => Nat.cast_pos.mpr (NeZero.pos _)
  have hAdjoinMembership_3 : ∀ α, (ST.D α : ℝ) ≤ q α := by
    intro α
    have h1 := ST.hPowBound_13 α
    have hh1Impl : (1 : ℝ) ≤ ST.h := (one_le_pow₀ coefficientNormInProof).trans ST.hPowLeH
    have a1 : (1 : ℝ) ≤ sc.T ^ 3 * ST.h * sc.T ^ 41 :=
      one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (one_le_pow₀ coefficientNormInProof) hh1Impl) (one_le_pow₀ coefficientNormInProof)
    have : (ST.D α : ℝ) ≤ sc.T ^ 3 * ST.h * ST.D α * sc.T ^ 41 := by
      have := mul_le_mul_of_nonneg_right a1 (hNNRealIdentity α).le
      linarith [show sc.T ^ 3 * (ST.h : ℝ) * ST.D α * sc.T ^ 41 = sc.T ^ 3 * ST.h * sc.T ^ 41 * ST.D α by ring]
    linarith
  have hd0Impl : 0 ≤ d := by positivity
  have hLogEqLogNonneg_4 : ∀ α, 0 ≤ Real.log (q α) := fun α => Real.log_nonneg (by exact_mod_cast NeZero.one_le)
  have hLogEqLogNonneg_70 : ∀ α, 0 ≤ Real.log (ST.D α) := fun α => Real.log_nonneg (by exact_mod_cast NeZero.one_le)
  have differentiableOnEqExp : ∀ α, d * Real.log (q α) + d * Real.log (ST.D α) ≤ 2 * sc.T := fun α => by
    have a := Real.log_le_log (hNNRealIdentity α) (hAdjoinMembership_3 α)
    have a' := mul_le_mul_of_nonneg_left a hd0Impl
    linarith [hq α]
  let MvPolynomialCardCondition_5 : ∀ α, MixedSampleSpace → (𝓞 L ⧸ 𝔫) × (w.D → ℕ) := fun α ω =>
    (Ideal.Quotient.mk 𝔫 (lieLeNorm b (X ω α)), elimInProof_10 (Ω α) (X ω α))
  have hφ : ∀ α, dist (entropyFiltration w.W (pairVariables (fun ω => X'' ω α) (C α))) (entropyFiltration w.W (pairVariables (MvPolynomialCardCondition_5 α) (Y' α))) ≤
      2 * binEntropyBound (30 * (sc.T ^ 40)⁻¹) (2 * sc.T) := by
    intro α
    have hcd := distLeCard_18 w.W b 𝔫 π (hXIdentity_5 α) (C α) (Y' α) (hCf α) (hXInProof_6 α) hτ2 (cf α) (cg α)
      ((hcf α).trans (hτ α)) ((hcg α).trans (hτ α))
    have hIdealIdentity_46 : MvPolynomialCardCondition_5 α = fun ω => (Ideal.Quotient.mk 𝔫 (lieLeNorm b (X'' ω α - expIdentity_2 b (q α) (π * lieLeNorm b (Y₀ ω α)))),
        elimInProof_10 (Ω α) (X'' ω α - expIdentity_2 b (q α) (π * lieLeNorm b (Y₀ ω α)))) := by
      funext ω; simp only [MvPolynomialCardCondition_5, hX, b]
    rw [hIdealIdentity_46]
    refine hcd.trans (mul_le_mul_of_nonneg_left (unfoldSqrtLeSqrtLe_3 inlInProof_57 (differentiableOnEqExp α)) (by norm_num))
  have hSpanUnivIdentity_3 : w.spanUniv_2 ST.labOfApply (fun α ω => X ω α) = w.spanUniv_2 J (fun α ω => X ω α) := by
    simp only [PairMemDomUpperData.spanUniv_2, ST.sumIdentity_23]
  have hSpanUnivIdentity_5 : w.spanUniv_6 J (fun _ => 1) (fun α ω => X ω α) = w.spanUniv_2 J (fun α ω => X ω α) := by
    simp only [PairMemDomUpperData.spanUniv_6, PairMemDomUpperData.spanUniv_2, one_smul]
  have hy0 : IsPolarToInvariants (w.spanUniv_2 J (fun α ω => X ω α)) := hSpanUnivIdentity_5 ▸ w.spanUnivEqZero J (fun _ => 1) evalInProof_31
  have hy : IsFixedByStabilizer (fun ω α => X ω α) (w.spanUniv_2 J (fun α ω => X ω α)) := hSpanUnivIdentity_5 ▸ w.submoduleMatrixGtSpanUniv J (fun _ => 1) evalInProof_31
  have sqrtLog_7 : radius (w.spanUniv_2 J (fun α ω => X ω α)) ≤ 3 * sc.T :=
    spanUnivLeMul ST xInProof_13 hf hP hσ hs hs₀ realInProof_68 hq hz (fun α ω => X ω α) evalInProof_31
  have hONonneg_2 : 0 ≤ 200 * (Fintype.card σ : ℝ) * ST.scInProof.e * sc.T := by
    rw [ST.e'']; positivity
  have hcImpl : w.algebraMapInProof ≤ ST.scInProof.T := by rw [ST.hMulIdentity.2.2.2.2]; linarith
  have ho : ∀ α, -(200 * (Fintype.card σ : ℝ) * ST.scInProof.e * sc.T) ≤
      conePairing (w.spanUniv_2 J (fun α ω => X ω α)) (entropyFiltration w.W (C α)) := by
    intro α
    have hLoc : Loc (C α) := (hXIdentity_5 α).1.rootSharpMordellConjecture (hCf α)
    have hH : H (C α) ≤ ST.scInProof.T := by
      have a1 := logIdentityCardBoundLe (hXIdentity_5 α).1 (hCf α)
      have a2 := (hXIdentity_5 α).H
      rw [a2] at a1
      rw [ST.hMulIdentity.2.2.2.2]
      have a3 : Real.log (Fintype.card (expIdentity w.D (q α) × expIdentity w.D (ST.D α)) : ℝ) =
          d * Real.log (q α) + d * Real.log (ST.D α) := by
        simp only [Fintype.card_prod, Fintype.card_pi, ZMod.card, Finset.prod_const, Finset.card_univ,
          Nat.cast_mul, Nat.cast_pow]
        rw [Real.log_mul (pow_ne_zero _ (hCastPosIdentity α).ne') (pow_ne_zero _ (hNNRealIdentity α).ne'), Real.log_pow, Real.log_pow]
      have := differentiableOnEqExp α
      linarith
    have := w.cardLeMatrix_3 ST.labOfApply hcImpl (fun α ω => X ω α) hHyx_2 (C α) hLoc hH
    rw [hSpanUnivIdentity_3, ST.hMulIdentity.2.2.2.2] at this
    linarith
  obtain ⟨hr0, hr⟩ := (eqvSubmodule_2 ST s₀).2 G hG
  have hI : ValuationSubringDistCondition w.toSubmoduleMaskElimMaskData := hxDistIdentity w.toSubmoduleMaskElimMaskData
  have hXe : ∀ α, (fun ω => X ω α) = fun ω => X'' ω α - expIdentity_2 b (q α) (π * lieLeNorm b (Y₀ ω α)) :=
    fun α => funext fun ω => hX ω α
  have hXY : ∀ α, IsUniformLocal (pairVariables (fun ω => X ω α) (Y' α)) := fun α => by rw [hXe α]; exact hIndepEqIndepIff α
  have hPowIdentity_30 : ∀ α, IsDeterminedBy (pairVariables (fun ω => X ω α) (Y' α)) (pairVariables (fun ω => X'' ω α) (fun ω => Y₀ ω α)) := by
    intro α ω ω' h
    simp only [pairVariables, Prod.mk.injEq] at h ⊢
    refine ⟨by rw [hX, hX, h.1, h.2], hXInProof_6 α ω ω' ?_⟩
    simp only [pairVariables, Prod.mk.injEq]
    exact ⟨by rw [h.1, h.2], h.2⟩
  have xInProof_14 : ∀ α, IsDeterminedBy (pairVariables (fun ω => X'' ω α) (fun ω => Y₀ ω α)) (pairVariables (fun ω => X ω α) (Y' α)) := by
    intro α ω ω' h
    simp only [pairVariables, Prod.mk.injEq] at h ⊢
    have hy₀ : Y₀ ω α = Y₀ ω' α := xInProof_15 α ω ω' (by
      simp only [pairVariables, Prod.mk.injEq]
      exact ⟨by rw [← hX, ← hX, h.1], h.2⟩)
    refine ⟨?_, hy₀⟩
    calc X'' ω α = X ω α + expIdentity_2 b (q α) (π * lieLeNorm b (Y₀ ω α)) := by rw [hX]; abel
      _ = X ω' α + expIdentity_2 b (q α) (π * lieLeNorm b (Y₀ ω' α)) := by rw [h.1, hy₀]
      _ = X'' ω' α := by rw [hX]; abel
  have hEV : ∀ α, IsDeterminedBy (MvPolynomialCardCondition_5 α) (fun ω => X ω α) := fun α ω ω' h => by
    simp only [MvPolynomialCardCondition_5] at h ⊢
    simp only [h]
  have key := xBound_6 hI p (fun α ω => X'' ω α) (fun α ω => Y₀ ω α) (fun α ω => X ω α) Y'
    (fun α ω => Rx ω α) C MvPolynomialCardCondition_5 G hU hCf indepInProof_40 hXY hPowIdentity_30 xInProof_14 hEV hφ hy0 hy hONonneg_2 ho hr0 hr
    (fun α => (s α).toNNReal) (fun α => Real.toNNReal_le_iff_le_coe.mpr (hs₀ α))
  have hMatrixGt_2 : normLeBoundedContinuousFunction w.W (fun α => pairVariables (MvPolynomialCardCondition_5 α) (fun ω => Rx ω α)) (fun α => (s α).toNNReal) =
      boxSum Finset.univ fun α => (s α).toNNReal • entropyFiltration w.W
        (fun ω => (Ideal.Quotient.mk 𝔫 (w.submoduleInProof_5 lab (fun o => X o α) ω), elimInProof_10 (Ω α) (X ω α), Rx ω α)) := by
    unfold normLeBoundedContinuousFunction
    congr 1; funext α; congr 1
    exact leAntisymmSetoidBoundEq (fun ω ω' h => by simp only [pairVariables, MvPolynomialCardCondition_5, Prod.mk.injEq, PairMemDomUpperData.submoduleInProof_5, b] at h ⊢; tauto)
      (fun ω ω' h => by simp only [pairVariables, MvPolynomialCardCondition_5, Prod.mk.injEq, PairMemDomUpperData.submoduleInProof_5, b] at h ⊢; tauto)
  rw [hMatrixGt_2] at key
  have hK : 0 ≤ (Fintype.card σ : ℝ) * s₀ * (2 * binEntropyBound (30 * (sc.T ^ 40)⁻¹) (2 * sc.T)) := by
    have : 0 ≤ binEntropyBound (30 * (sc.T ^ 40)⁻¹) (2 * sc.T) := Real.sqrt_nonneg _
    positivity
  have hmul := mul_le_mul_of_nonneg_right sqrtLog_7 hK
  linarith

end ZeroFreeHalfPlane.Field.QuantitativeImpl
