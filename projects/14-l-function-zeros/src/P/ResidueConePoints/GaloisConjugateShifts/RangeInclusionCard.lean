module

public import P.ResidueConePoints.GaloisConjugateShifts.FoundationsLemmas
public import P.ResidueConePoints.GaloisConjugateShifts.AddGt
public import P.ResidueConePoints.GaloisConjugateShifts.SurjectiveIffValuation
public import P.ResidueConePoints.GaloisConjugateShifts.Enter
public import P.ResidueConePoints.GaloisConjugateShifts.AevalEqAlgebraMap
public import P.ResidueConePoints.GaloisConjugateShifts.ExistsNeZeroMatrix
public import P.GaloisPrimeEstimates.GaloisConjugateShifts.PowGtMin
public import P.GaloisResidueFamilies.RationalApproximationBounds.SubmoduleExpIdentityConditionExit
public import P.GaloisReductionEstimates.EquivariantFamilies.SubmoduleExpIdentityCondition
public import P.ResidueConePoints.GaloisConjugateShifts.AddGt3
public import P.ResidueConePoints.GaloisConjugateShifts.FieldIdentity
public import P.ResidueConePoints.GaloisConjugateShifts.MatrixAckMembership
public import P.ResidueConePoints.GaloisConjugateShifts.RevCone
public import P.GaloisPrimeEstimates.ModulusChanges.AttachHS

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField

noncomputable section

namespace ArtinLSeries.GaloisConjugateShifts

open ZeroFreeHalfPlane ZeroFreeHalfPlane.Field ZeroFreeHalfPlane.Field.QuantitativeImpl ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

def rangeInclusion (n : ℕ) : ℕ := 50 * n

def bMembership (N n M : ℕ) : ℝ≥0 := Real.toNNReal (((N * n * M : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)))

def artinLSeries_52 (q g : ℕ) (S : ℝ) : ℕ := q * ⌈S ^ 20⌉₊ ^ (2 * g)

def artinLSeries_42 (q g : ℕ) (S m : ℝ) : ℕ := artinLSeries_52 q g S * ⌈m⌉₊ * ⌈m⌉₊

def rangeInclusion_3 (d n : ℕ) : ℕ := d * (rangeInclusion n * (rangeInclusion n + 1) / 2 + (rangeInclusion n + 1) * n)

def rangeInclusionLog (d n : ℕ) (c₀ SubfieldCountableCondition_3 S h ν Cc : ℝ) (eL : ℝ) : ℝ :=
  rangeInclusion_3 d n * (c₀ * SubfieldCountableCondition_3) + S ^ 30 + S ^ 31 +
    Cc * (h / c₀ * (ν + 3 * eL + 2) ^ 2 + S ^ 5 * Real.log (2 * h * S ^ 5 / c₀)) + S ^ 40

def rangeInclusion_6 (d n : ℕ) (scInProof_12 S : ℝ) : ℝ := rangeInclusion_3 d n * (scInProof_12 + 1 / S) + 1 / S + 1 / S + 1 / S + 1 / S

def artinLSeries_19 (g : ℕ) (Θ c₀ CharZeroGeneralTypeCondition S : ℝ) : ℝ := (2 : ℝ) ^ g / Θ * (CharZeroGeneralTypeCondition + g * S ^ 46) / c₀

def artinLSeries_44 (g : ℕ) (Θ c₀ eL S ρ : ℝ) : ℝ := 3 * ((2 : ℝ) ^ g / Θ * (eL + 3 * g / S) + 1 / S) / c₀ + ρ + 1

open Classical in
def intermediateFieldAdjoin_9 (w₀ : PairMemDomUpperData L) (ϖ : 𝓞 L) : ℝ :=
  if hϖ : IntermediateField.adjoin ℚ {((ϖ : 𝓞 L) : L)} = ⊤ ∧ (∀ τ τ' : L ≃ₐ[ℚ] L, τ ≠ τ' → τ • ϖ ≠ τ' • ϖ) ∧
      ∀ (τ : L ≃ₐ[ℚ] L) (v : ℤ), 1 ≤ v → v ≤ 3 → τ • ϖ ≠ (v : 𝓞 L) then
    Classical.choose (aevalEqAlgebraMap w₀ hϖ.1 hϖ.2.1 hϖ.2.2)
  else 0

open Classical in
def intermediateFieldAdjoin_6 (w₀ : PairMemDomUpperData L) (ϖ : 𝓞 L) : ℝ :=
  if hϖ : IntermediateField.adjoin ℚ {((ϖ : 𝓞 L) : L)} = ⊤ ∧ ∀ τ τ' : L ≃ₐ[ℚ] L, τ ≠ τ' → τ • ϖ ≠ τ' • ϖ then
    Classical.choose (existsNeZeroMatrix w₀ hϖ.1 hϖ.2)
  else 0

abbrev RangeInclusionUnivFilterCarrier_2 (n g : ℕ) : Type := {x : Fin (rangeInclusion n + 1) × Fin (2 ^ g) // x ∈ univFilter_18 n (rangeInclusion n) (2 ^ g) (64 * n)}

abbrev RangeInclusionUnivFilterCarrier (n g : ℕ) : Type := {x : Fin (rangeInclusion n + 1) × Fin (2 ^ g) // x ∉ univFilter_18 n (rangeInclusion n) (2 ^ g) (64 * n)}

def cardInProof_47 (N n M g : ℕ) : ℕ := Fintype.card ((Fin N × Fin n × Fin M) × RangeInclusionUnivFilterCarrier_2 n g)

def cardInProof_42 (N n M g : ℕ) : ℕ := Fintype.card ((Fin N × Fin n × Fin M) × RangeInclusionUnivFilterCarrier n g)

def cardInProof_44 {N n M : ℕ} (f : Fin N → ℤ → ℕ) (g : ℕ) : Fin (cardInProof_47 N n M g) → ℤ → ℕ := fun t k =>
  f ((Fintype.equivFin _).symm t).1.1 k - ((Fintype.equivFin _).symm t).1.2.1

def cardInProof_46 {N n M : ℕ} (f : Fin N → ℤ → ℕ) (g : ℕ) (η x : ℝ) : Fin (cardInProof_42 N n M g) → Bool → ℤ → ℕ :=
  fun t b =>
    rangeFilter_8 (slice (2 ^ g) (64 * n) (artinLSeries_7 (n := n) f 1 η (rangeInclusion n) 1 ((Fintype.equivFin _).symm t).1
        (if b then ((Fintype.equivFin _).symm t).2.1.1 else Fin.rev ((Fintype.equivFin _).symm t).2.1.1))
      ((Fintype.equivFin _).symm t).2.1.2) 1 η ⌈x⌉₊

structure IntermediateFieldValMaskMaskData (w : PairMemDomUpperData L) (sc : UltrafilterTendstoAtTopRepData) (h : ℝ) (n N M : ℕ) (f : Fin N → ℤ → ℕ) (β₀ η : ℝ) (q g : ℕ)
    (S G : ℝ) (w₀ : PairMemDomUpperData L) (ϖ : 𝓞 L) (m : ℝ) : Prop where
  host : w.toSubmoduleMaskElimMaskData = w₀.toSubmoduleMaskElimMaskData
  reg : w.UltrafilterFilterAtTopUniformOnData sc.ω S G
  ST : S ≤ sc.T
  mvPolynomialAeval_4 : sc.e ≤ S⁻¹ ^ 14
  hLe_46 : sc.τ ≤ rankLeMinpoly S
  hAlgebraMapBound_6 : w.algebraMapInProof ≤ sc.T
  subInProof : AddMonoidAlgebraCondition sc.ω sc.n n f β₀ h η
  hS : S ^ 12 ≤ h
  hG : h / (bMembership N n M : ℝ) ≤ G
  card : ((N * n * M * (rangeInclusion n + 1) * 2 ^ g * Fintype.card (L ≃ₐ[ℚ] L) : ℕ) : ℝ) * 2 ^ (g + 1) ≤ S
  univIdentityMemSpan : (2 : ℝ) ^ g ≤ S ^ ((1 : ℝ) / 4)
  hGBound : 10 ≤ g
  hPowBound_45 : η ≤ 1 / (2 : ℝ) ^ g
  factorialBound : ContainsSpecialLinearImpl sc.ω S sc.n q
  hCardLeS : ∀ P ∈ sc.ω.S, (Fintype.card w.D : ℝ) * Real.log (artinLSeries_42 q g S m) ≤ S
  hMaxLeRangeInclusion : ∀ P ∈ sc.ω.S, max (intermediateFieldAdjoin_9 w₀ ϖ) (intermediateFieldAdjoin_6 w₀ ϖ) ≤ (P : ℝ) ∧ rangeInclusion n < (P : ℕ)
  hRangeInclusionBound : intermediateFieldAdjoin_6 w₀ ϖ ^ rangeInclusion n * S ^ 30 ≤ m ∧ (4 : ℝ) ^ rangeInclusion n * S ^ 30 ≤ m
  gen : IntermediateField.adjoin ℚ {((ϖ : 𝓞 L) : L)} = ⊤
  conj : ∀ τ τ' : L ≃ₐ[ℚ] L, τ ≠ τ' → τ • ϖ ≠ τ' • ϖ
  node : ∀ (τ : L ≃ₐ[ℚ] L) (v : ℤ), 1 ≤ v → v ≤ 3 → τ • ϖ ≠ (v : 𝓞 L)

def rangeInclusionCard (N n M g : ℕ) :
    ((Fin N × Fin n × Fin M) × Fin (rangeInclusion n + 1)) × Fin (2 ^ g) ≃ Fin (cardInProof_47 N n M g) ⊕ Fin (cardInProof_42 N n M g) :=
  (Equiv.prodAssoc _ _ _).trans ((Equiv.prodCongr (Equiv.refl _)
    (Equiv.sumCompl (· ∈ univFilter_18 n (rangeInclusion n) (2 ^ g) (64 * n))).symm).trans
    ((Equiv.prodSumDistrib _ _ _).trans (Equiv.sumCongr (Fintype.equivFin ((Fin N × Fin n × Fin M) × RangeInclusionUnivFilterCarrier_2 n g))
      (Fintype.equivFin ((Fin N × Fin n × Fin M) × RangeInclusionUnivFilterCarrier n g)))))

theorem inlIdentity_107 {N n M g : ℕ} (y : ((Fin N × Fin n × Fin M) × Fin (rangeInclusion n + 1)) × Fin (2 ^ g))
    (hy : (y.1.2, y.2) ∈ univFilter_18 n (rangeInclusion n) (2 ^ g) (64 * n)) :
    rangeInclusionCard N n M g y =
      Sum.inl (Fintype.equivFin ((Fin N × Fin n × Fin M) × RangeInclusionUnivFilterCarrier_2 n g) (y.1.1, ⟨(y.1.2, y.2), hy⟩)) := by
  simp only [rangeInclusionCard, Equiv.trans_apply, Equiv.prodAssoc_apply, Equiv.prodCongr_apply, Prod.map_apply,
    Equiv.refl_apply, Equiv.sumCompl_symm_apply_of_pos (p := (· ∈ univFilter_18 n (rangeInclusion n) (2 ^ g) (64 * n))) hy,
    Equiv.prodSumDistrib_apply_left, Equiv.sumCongr_apply, Sum.map_inl]
  rfl

theorem inrIdentity_56 {N n M g : ℕ} (y : ((Fin N × Fin n × Fin M) × Fin (rangeInclusion n + 1)) × Fin (2 ^ g))
    (hy : (y.1.2, y.2) ∉ univFilter_18 n (rangeInclusion n) (2 ^ g) (64 * n)) :
    rangeInclusionCard N n M g y =
      Sum.inr (Fintype.equivFin ((Fin N × Fin n × Fin M) × RangeInclusionUnivFilterCarrier n g) (y.1.1, ⟨(y.1.2, y.2), hy⟩)) := by
  simp only [rangeInclusionCard, Equiv.trans_apply, Equiv.prodAssoc_apply, Equiv.prodCongr_apply, Prod.map_apply,
    Equiv.refl_apply, Equiv.sumCompl_symm_apply_of_neg (p := (· ∈ univFilter_18 n (rangeInclusion n) (2 ^ g) (64 * n))) hy,
    Equiv.prodSumDistrib_apply_right, Equiv.sumCongr_apply, Sum.map_inr]
  rfl

set_option maxHeartbeats 800000 in
open Classical in
theorem uniformMordellCountSharpEqRoot (w : PairMemDomUpperData L) (sc : UltrafilterTendstoAtTopRepData) (h : ℝ) {n N M : ℕ} (f : Fin N → ℤ → ℕ) {β₀ η : ℝ} (q g : ℕ)
    [NeZero q] {S G : ℝ} (w₀ : PairMemDomUpperData L) (ϖ : 𝓞 L) {m : ℝ}
    [NeZero (artinLSeries_42 q g S m)] (hr : IntermediateFieldValMaskMaskData w sc h n N M f β₀ η q g S G w₀ ϖ m) (τ : L ≃ₐ[ℚ] L)
    (hN : 1 ≤ N) (hM : 1 ≤ M) (hn : 1 ≤ n)
    {SubmoduleMatrixCondition_4 SubfieldCountableCondition_3 scInProof_12 ν : ℝ} (extInProof_16 : SubmoduleMatrixCondition_4 ≤ S ^ 7) (mulEqZero_2 : 0 ≤ scInProof_12) (hOneBound_71 : scInProof_12 ≤ 1) (hQMembership_2 : 0 ≤ SubfieldCountableCondition_3) (hGBound_5 : SubfieldCountableCondition_3 ≤ G)
    (hν : 0 ≤ ν)
    (he : (2 : ℝ) ^ g * (rangeInclusion_6 (Fintype.card (L ≃ₐ[ℚ] L)) n scInProof_12 S + 3 * g / S) ≤ 1)
    (hbasisApply : rangeInclusionLog (Fintype.card (L ≃ₐ[ℚ] L)) n (bMembership N n M) SubfieldCountableCondition_3 S h ν (intermediateFieldAdjoin_9 w₀ ϖ)
        (rangeInclusion_6 (Fintype.card (L ≃ₐ[ℚ] L)) n scInProof_12 S) + g * S ^ 46 ≤ G)
    (realInProof_112 : (2 : ℝ) ^ g / (64 * n) * (rangeInclusionLog (Fintype.card (L ≃ₐ[ℚ] L)) n (bMembership N n M) SubfieldCountableCondition_3 S h ν (intermediateFieldAdjoin_9 w₀ ϖ)
        (rangeInclusion_6 (Fintype.card (L ≃ₐ[ℚ] L)) n scInProof_12 S) + g * S ^ 46) ≤ G)
    (zMod_272 : ∀ P ∈ sc.ω.S, ∀ (s : ZMod ((P : ℕ) ^ sc.n))
      (E : ((Fin N × Fin n × Fin M) × Fin (rangeInclusion n + 1)) × (L ≃ₐ[ℚ] L) → MixedSampleSpace → ZMod ((P : ℕ) ^ sc.n)),
      IsUniformLocal (fun o i => E i o) →
        radius (resInProof_7 w P sc.n (fun β i => bMembership N n M • artinLSeries (n := n) f h η (rangeInclusion n) β i) (fun _ => s) E) ≤ ν)
    (sc' : UltrafilterTendstoAtTopRepData) (hScIdentity_4 : sc'.ω = sc.ω) (hn' : sc'.n = sc.n) (hT' : S ≤ sc'.T) (heImpl : sc'.e ≤ S⁻¹ ^ 14)
    (hτ' : sc'.τ ≤ rankLeMinpoly S)
    (scInProof_7 : ∀ J : ∀ α : Fin N × Fin n × Fin M, w.derivationInProof.AtTopMeasureCondition sc' (artinLSeries_42 q g S m)
        (MatrixInProof.of_applyInProof (MatrixInProof.matrixInProof_42 fun k => f α.1 k - α.2.1) h η),
      w.derivationInProof.GenusTailGtCondition J SubmoduleMatrixCondition_4 SubfieldCountableCondition_3 scInProof_12)
    (hNeInProof : Nonempty (∀ α : Fin N × Fin n × Fin M, w.derivationInProof.AtTopMeasureCondition sc' (artinLSeries_42 q g S m)
        (MatrixInProof.of_applyInProof (MatrixInProof.matrixInProof_42 fun k => f α.1 k - α.2.1) h η)))
    (x : ℝ) (hnx : sc.n = ⌈x⌉₊)
    (J : ∀ ν : Fin (cardInProof_47 N n M g) ⊕ Fin (cardInProof_42 N n M g),
      w.MulSemiringActionCarrier sc q fun τ' => MatrixInProof.of_applyInProof (MatrixInProof.matrixInProof_42 (ArtinLSeries.inlInr_24 L (cardInProof_44 f g) (cardInProof_46 f g η x) τ ν τ')) h η) :
    SubmoduleExpIdentityCondition_2 w J (S ^ 3 / bMembership N n M)
      (artinLSeries_19 g (64 * n) (bMembership N n M)
        (rangeInclusionLog (Fintype.card (L ≃ₐ[ℚ] L)) n (bMembership N n M) SubfieldCountableCondition_3 S h ν (intermediateFieldAdjoin_9 w₀ ϖ) (rangeInclusion_6 (Fintype.card (L ≃ₐ[ℚ] L)) n scInProof_12 S))
        S)
      (artinLSeries_44 g (64 * n) (bMembership N n M) (rangeInclusion_6 (Fintype.card (L ≃ₐ[ℚ] L)) n scInProof_12 S) S
          (Real.sqrt (N * n * M * (rangeInclusion n + 1) * Fintype.card (L ≃ₐ[ℚ] L) * 4 * n)) /
        Real.sqrt (cardInProof_47 N n M g + cardInProof_42 N n M g)) := by
  classical
  obtain ⟨listHeightLog, hValueNonneg_21, hAckBound_9, hScInProof_47, hScInProof_42, hβ₀, hh1Impl, hScInProof_58⟩ := hr.subInProof
  have hSBound_3 : (100 : ℝ) ≤ S := hr.reg.1.1
  have hS0 : (0 : ℝ) < S := by linarith
  have hMatrixEqLeRfl : (0 : ℝ) ≤ 1 / S := div_nonneg zero_le_one hS0.le
  obtain ⟨P₀, hP₀⟩ : sc.ω.S.Nonempty :=
    Finset.nonempty_of_sum_ne_zero (by rw [sc.ω.expLeAdd]; norm_num)
  have hDd : Fintype.card w.D = Fintype.card (L ≃ₐ[ℚ] L) := by
    rw [← Nat.card_eq_fintype_card (α := L ≃ₐ[ℚ] L), IsGalois.card_aut_eq_finrank,
      Module.finrank_eq_card_basis w.b]
  have hd1Impl : 1 ≤ Fintype.card (L ≃ₐ[ℚ] L) := Fintype.card_pos
  have hcCImpl : intermediateFieldAdjoin_9 w₀ ϖ = Classical.choose (aevalEqAlgebraMap w₀ hr.gen hr.conj hr.node) := by
    rw [intermediateFieldAdjoin_9, dif_pos ⟨hr.gen, hr.conj, hr.node⟩]
  have hAlgebraMapLeT : intermediateFieldAdjoin_6 w₀ ϖ = Classical.choose (existsNeZeroMatrix w₀ hr.gen hr.conj) := by
    rw [intermediateFieldAdjoin_6, dif_pos ⟨hr.gen, hr.conj⟩]
  have hSumNonnegIdentity_4 : 0 ≤ intermediateFieldAdjoin_9 w₀ ϖ := by rw [hcCImpl]; exact (Classical.choose_spec (aevalEqAlgebraMap w₀ hr.gen hr.conj hr.node)).1.le
  have h3 : artinLSeries_42 q g S m ≠ 0 := NeZero.ne _
  have h1 : artinLSeries_52 q g S ≠ 0 := fun h0 => h3 (by simp [artinLSeries_42, h0])
  have hm0 : ⌈m⌉₊ ≠ 0 := fun h0 => h3 (by simp [artinLSeries_42, h0])
  haveI : NeZero (artinLSeries_52 q g S) := ⟨h1⟩
  haveI : NeZero ⌈m⌉₊ := ⟨hm0⟩
  haveI : NeZero (q * ⌈S ^ 20⌉₊ ^ (2 * g)) := ⟨h1⟩
  have hq1Impl : (1 : ℝ) ≤ q := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne q)
  have hc1 : (1 : ℝ) ≤ (⌈S ^ 20⌉₊ : ℝ) ^ (2 * g) :=
    one_le_pow₀ (by exact_mod_cast Nat.one_le_iff_ne_zero.2 (fun h0 => h1 (by simp [artinLSeries_52, h0, zero_pow (show 2 * g ≠ 0 by have := hr.hGBound; omega)])))
  have hm1 : (1 : ℝ) ≤ (⌈m⌉₊ : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hm0
  have hIdealEqBy_5 : ((artinLSeries_52 q g S : ℕ) : ℝ) = q * (⌈S ^ 20⌉₊ : ℝ) ^ (2 * g) := by simp [artinLSeries_52]
  have hArtinLSeriesIdentity_18 : ((artinLSeries_42 q g S m : ℕ) : ℝ) = (artinLSeries_52 q g S : ℝ) * ⌈m⌉₊ * ⌈m⌉₊ := by simp [artinLSeries_42]
  have hArtinLSeriesIdentity_13 : (q : ℝ) ≤ artinLSeries_52 q g S := by rw [hIdealEqBy_5]; nlinarith
  have hBasicOpenEqBy : (artinLSeries_52 q g S : ℝ) ≤ artinLSeries_42 q g S m := by
    rw [hArtinLSeriesIdentity_18]; have : (0 : ℝ) ≤ artinLSeries_52 q g S := Nat.cast_nonneg _; nlinarith [mul_le_mul hm1 hm1 zero_le_one (by linarith)]
  have hScInProof_12 := hr.hCardLeS P₀ hP₀
  have hD1 : (1 : ℝ) ≤ Fintype.card w.D := by rw [hDd]; exact_mod_cast hd1Impl
  have hLogLePow_24 : Real.log (artinLSeries_42 q g S m) ≤ S := by
    have : 0 ≤ Real.log (artinLSeries_42 q g S m) := Real.log_nonneg (by linarith)
    nlinarith
  have hLogIdentity_24 : (Fintype.card w.D : ℝ) * Real.log (artinLSeries_52 q g S) ≤ S :=
    le_trans (mul_le_mul_of_nonneg_left (Real.log_le_log (by linarith) hBasicOpenEqBy) (by linarith)) hScInProof_12
  have hPowEqOneLePow_33 : 4 * S ^ 20 ≤ S ^ 80 := by
    have : (4 : ℝ) ≤ S ^ 60 := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hSBound_3 60)
    have memComplSingletonIff : 0 ≤ S ^ 20 := by positivity
    calc 4 * S ^ 20 ≤ S ^ 60 * S ^ 20 := mul_le_mul_of_nonneg_right this memComplSingletonIff
      _ = S ^ 80 := by ring
  have hCardEqBy_97 : ContainsSpecialLinearImpl sc.ω S sc.n (artinLSeries_52 q g S) := fun P hP => le_trans (hr.factorialBound P hP) hArtinLSeriesIdentity_13
  have hNonnegativeEqBy_4 : ∀ P ∈ sc.ω.S, 4 * ((P : ℕ) : ℝ) ^ sc.n * S ^ 20 ≤ artinLSeries_42 q g S m := by
    intro P hP
    have hSumMemRange : (0 : ℝ) ≤ ((P : ℕ) : ℝ) ^ sc.n := by positivity
    have := hr.factorialBound P hP
    calc 4 * ((P : ℕ) : ℝ) ^ sc.n * S ^ 20 = ((P : ℕ) : ℝ) ^ sc.n * (4 * S ^ 20) := by ring
      _ ≤ ((P : ℕ) : ℝ) ^ sc.n * S ^ 80 := mul_le_mul_of_nonneg_left hPowEqOneLePow_33 hSumMemRange
      _ ≤ q := this
      _ ≤ artinLSeries_52 q g S := hArtinLSeriesIdentity_13
      _ ≤ artinLSeries_42 q g S m := hBasicOpenEqBy
  have hMulEqOneLeCast : (1 : ℝ) ≤ ((N * n * M : ℕ) : ℝ) := Nat.one_le_cast.2 (Nat.mul_pos (Nat.mul_pos hN hn) hM)
  have hBMembershipEqPow : ((bMembership N n M : ℝ≥0) : ℝ) = ((N * n * M : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) :=
    Real.coe_toNNReal _ (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have hSubalgebraIdentity_11 : 0 < bMembership N n M := by
    have : (0 : ℝ) < (bMembership N n M : ℝ) := by rw [hBMembershipEqPow]; exact Real.rpow_pos_of_pos (by linarith) _
    exact_mod_cast this
  have hBMembershipEqBy : bMembership N n M ≤ 1 := by
    have : (bMembership N n M : ℝ) ≤ 1 := by
      rw [hBMembershipEqPow]; exact Real.rpow_le_one_of_one_le_of_nonpos hMulEqOneLeCast (by norm_num)
    exact_mod_cast this
  have hBMembershipEqBy_2 : (bMembership N n M : ℝ)⁻¹ ≤ ((N * n * M : ℕ) : ℝ) := by
    rw [hBMembershipEqPow, ← Real.rpow_neg (by linarith), neg_neg]
    calc ((N * n * M : ℕ) : ℝ) ^ (1 / 2 : ℝ) ≤ ((N * n * M : ℕ) : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hMulEqOneLeCast (by norm_num)
      _ = _ := Real.rpow_one _
  have hX : ((N * n * M * (rangeInclusion n + 1) * Fintype.card (L ≃ₐ[ℚ] L) : ℕ) : ℝ) * (2 ^ g * 2 ^ (g + 1)) ≤ S := by
    have e : ((N * n * M * (rangeInclusion n + 1) * 2 ^ g * Fintype.card (L ≃ₐ[ℚ] L) : ℕ) : ℝ) =
        ((N * n * M * (rangeInclusion n + 1) * Fintype.card (L ≃ₐ[ℚ] L) : ℕ) : ℝ) * 2 ^ g := by push_cast; ring
    have := hr.card
    rw [e] at this
    calc _ = ((N * n * M * (rangeInclusion n + 1) * Fintype.card (L ≃ₐ[ℚ] L) : ℕ) : ℝ) * 2 ^ g * 2 ^ (g + 1) := by ring
      _ ≤ S := this
  have hgg : (26 : ℝ) ≤ 2 ^ g * 2 ^ (g + 1) := by
    have a : (2 : ℝ) ^ 10 ≤ 2 ^ g := pow_le_pow_right₀ (by norm_num) hr.hGBound
    have b : (1 : ℝ) ≤ 2 ^ (g + 1) := one_le_pow₀ (by norm_num)
    calc (26 : ℝ) ≤ 2 ^ 10 * 1 := by norm_num
      _ ≤ 2 ^ g * 2 ^ (g + 1) := mul_le_mul a b (by norm_num) (by positivity)
  have hClosedBallMembership : (0 : ℝ) ≤ ((N * n * M * (rangeInclusion n + 1) * Fintype.card (L ≃ₐ[ℚ] L) : ℕ) : ℝ) := Nat.cast_nonneg _
  have hRangeInclusionIdentity_2 : ((N * n * M * (rangeInclusion n + 1) * Fintype.card (L ≃ₐ[ℚ] L) : ℕ) : ℝ) * 26 ≤ S :=
    le_trans (mul_le_mul_of_nonneg_left hgg hClosedBallMembership) hX
  have hBallMembership_5 : ((N * n * M * (rangeInclusion n + 1) * Fintype.card (L ≃ₐ[ℚ] L) : ℕ) : ℝ) ≤ S :=
    le_trans (le_mul_of_one_le_right hClosedBallMembership (by norm_num)) hRangeInclusionIdentity_2
  have hRangeInclusionEqBy : ((N * n * M : ℕ) : ℝ) ≤ ((N * n * M * (rangeInclusion n + 1) * Fintype.card (L ≃ₐ[ℚ] L) : ℕ) : ℝ) := by
    exact_mod_cast Nat.le_mul_of_pos_right _ (by positivity) |>.trans' (Nat.le_mul_of_pos_right _ (by omega))
  have wittVector_115 : ((Fintype.card w.D * (rangeInclusion n * (rangeInclusion n + 1) / 2 + (rangeInclusion n + 1) * n) : ℕ) : ℝ) =
      (rangeInclusion_3 (Fintype.card (L ≃ₐ[ℚ] L)) n : ℝ) := by rw [hDd]; rfl
  have hCardEqCastNonneg : (0 : ℝ) ≤ rangeInclusion_3 (Fintype.card (L ≃ₐ[ℚ] L)) n := Nat.cast_nonneg _
  have hBMembershipIdentity_5 : (0 : ℝ) < (bMembership N n M : ℝ) := hSubalgebraIdentity_11
  have h2g : (1 : ℝ) ≤ 2 ^ g := one_le_pow₀ (by norm_num)
  have hMulIdentity_409 : (0 : ℝ) ≤ 3 * g / S := by positivity
  have hMulNonnegIdentity_2 := mul_nonneg hCardEqCastNonneg (add_nonneg mulEqZero_2 hMatrixEqLeRfl)
  have hELNonneg : 0 ≤ rangeInclusion_6 (Fintype.card (L ≃ₐ[ℚ] L)) n scInProof_12 S := by unfold rangeInclusion_6; linarith
  have hELLeOne : rangeInclusion_6 (Fintype.card (L ≃ₐ[ℚ] L)) n scInProof_12 S ≤ 1 := by
    linarith [mul_nonneg (sub_nonneg.2 h2g) (add_nonneg hELNonneg hMulIdentity_409)]
  have hLogLeAdd_2 : 0 ≤ Real.log (2 * h * S ^ 5 / (bMembership N n M : ℝ)) := by
    apply Real.log_nonneg
    rw [le_div_iff₀ hBMembershipIdentity_5]
    have frameInProof_12 : (1 : ℝ) ≤ S ^ 5 := one_le_pow₀ (by linarith)
    have := mul_le_mul hh1Impl frameInProof_12 zero_le_one (by linarith)
    have hBMembershipIdentity_3 : (bMembership N n M : ℝ) ≤ 1 := by exact_mod_cast hBMembershipEqBy
    linarith
  have hsq : (ν + 3 * ((rangeInclusion_3 (Fintype.card (L ≃ₐ[ℚ] L)) n : ℝ) * (scInProof_12 + 1 / S) + 1 / S + 1 / S) + 2) ^ 2 ≤
      (ν + 3 * rangeInclusion_6 (Fintype.card (L ≃ₐ[ℚ] L)) n scInProof_12 S + 2) ^ 2 :=
    pow_le_pow_left₀ (by linarith) (by unfold rangeInclusion_6; linarith) 2
  have hMulLeMulOfNonnegLeftIdentity_61 := mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hsq
    (div_nonneg listHeightLog.le hBMembershipIdentity_5.le)) (le_refl (S ^ 5 * Real.log (2 * h * S ^ 5 / (bMembership N n M : ℝ))))) hSumNonnegIdentity_4
  have hNeZeroIffIdentity : 0 ≤ intermediateFieldAdjoin_9 w₀ ϖ * (h / (bMembership N n M : ℝ) * (ν + 3 * rangeInclusion_6 (Fintype.card (L ≃ₐ[ℚ] L)) n scInProof_12 S + 2) ^ 2 +
      S ^ 5 * Real.log (2 * h * S ^ 5 / (bMembership N n M : ℝ))) :=
    mul_nonneg hSumNonnegIdentity_4 (add_nonneg (mul_nonneg (div_nonneg listHeightLog.le hBMembershipIdentity_5.le) (sq_nonneg _))
      (mul_nonneg (by positivity) hLogLeAdd_2))
  have hPowEqOneLePow_14 : 0 ≤ S ^ 31 := by positivity
  have hLamEqPowLePowRight : 0 ≤ S ^ 40 := by positivity
  have hPowIdentity_475 : 0 ≤ (g : ℝ) * S ^ 46 := by positivity
  have hHbasisApplyIdentity := hbasisApply
  unfold rangeInclusionLog at hHbasisApplyIdentity
  have hfe : (rangeInclusion_3 (Fintype.card (L ≃ₐ[ℚ] L)) n : ℝ) * (scInProof_12 + 1 / S) + 1 / S + 3 / S ≤ 1 := by
    have := hELLeOne; unfold rangeInclusion_6 at this
    have h3 : (3 : ℝ) / S = 1 / S + 1 / S + 1 / S := by ring
    linarith
  haveI : Nonempty w.D := Fintype.card_pos_iff.1 (by rw [hDd]; exact hd1Impl)
  have hQ := SliceRevTheory.addGt_59 (w := w.derivationInProof) (k := n) (r := rangeInclusion n) (D := w.D) (q := artinLSeries_42 q g S m)
    hr.reg.1 hr.ST hr.mvPolynomialAeval_4 hr.hLe_46 hN hM hn rfl f hr.subInProof (by rw [hDd]; exact hRangeInclusionIdentity_2) hLogLePow_24 hNonnegativeEqBy_4 hBMembershipEqPow
    sc' hScIdentity_4 hn' hT' heImpl hτ' extInProof_16 mulEqZero_2 hOneBound_71 hQMembership_2 hGBound_5 (by rw [wittVector_115]; linarith)
    (by rw [wittVector_115]; unfold rangeInclusion_6 at hELLeOne; linarith) scInProof_7 hNeInProof
  have hF := SliceRevTheory.fieldIdentity w₀ hr.gen hr.conj hr.node w hr.host hr.reg (k := n) (r := rangeInclusion n) f h η hSubalgebraIdentity_11 hBMembershipEqBy
    (fun P hP => by rw [← hcCImpl, ← hAlgebraMapLeT]; exact hr.hMaxLeRangeInclusion P hP)
    (by have := hBallMembership_5; simp only [Fintype.card_prod, Fintype.card_fin]; push_cast at this ⊢; linarith)
    hr.subInProof hr.hS hr.hG (q₁ := artinLSeries_52 q g S) (m := ⌈m⌉₊)
    (by rw [← hAlgebraMapLeT]; exact hr.hRangeInclusionBound.1.trans (Nat.le_ceil m)) (hr.hRangeInclusionBound.2.trans (Nat.le_ceil m)) hCardEqBy_97
    (by have := hScInProof_12; rw [hArtinLSeriesIdentity_18] at this; exact_mod_cast this)
    (by rw [wittVector_115]; linarith [mul_nonneg hCardEqCastNonneg (mul_nonneg hBMembershipIdentity_5.le hQMembership_2), pow_nonneg hS0.le 30]) (by rw [wittVector_115]; linarith) hν
    (by rw [wittVector_115]; exact hfe) (by rw [wittVector_115, ← hcCImpl]; exact le_trans (add_le_add (add_le_add le_rfl hMulLeMulOfNonnegLeftIdentity_61) le_rfl) (le_trans (le_add_of_nonneg_right hPowIdentity_475) hHbasisApplyIdentity)) zMod_272 hQ τ
  rw [wittVector_115, ← hcCImpl, show (rangeInclusion_3 (Fintype.card (L ≃ₐ[ℚ] L)) n : ℝ) * (scInProof_12 + 1 / S) + 1 / S + 3 / S =
      rangeInclusion_6 (Fintype.card (L ≃ₐ[ℚ] L)) n scInProof_12 S by unfold rangeInclusion_6; ring] at hF
  have hcard0 : (0 : ℝ) < (cardInProof_47 N n M g : ℝ) + cardInProof_42 N n M g := by
    have h0 : 0 < cardInProof_47 N n M g + cardInProof_42 N n M g := by
      have := Fintype.card_pos_iff.2 ⟨(rangeInclusionCard N n M g) ((⟨⟨0, hN⟩, ⟨0, hn⟩, ⟨0, hM⟩⟩, 0), ⟨0, by positivity⟩)⟩
      simpa [Fintype.card_sum] using this
    exact_mod_cast h0
  unfold SubmoduleExpIdentityCondition_2
  intro X hX
  have hfin : ((Fintype.card (Fin (cardInProof_47 N n M g) ⊕ Fin (cardInProof_42 N n M g)) : ℕ) : ℝ) =
      cardInProof_47 N n M g + cardInProof_42 N n M g := by simp [Fintype.card_sum]
  rw [hfin, div_mul_cancel₀ _ (Real.sqrt_ne_zero'.2 hcard0)]
  refine ZeroFreeHalfPlane.Field.QuantitativeImpl.PairMemDomUpperData.IsHomogeneousSubalgebraCondition.mono (h := SliceRevTheory.matrixAckMembership (k := n) (r := rangeInclusion n) hr.reg hr.hAlgebraMapBound_6 hr.ST hr.mvPolynomialAeval_4 hr.hLe_46 hN hM hn rfl hr.univIdentityMemSpan hr.card f hr.subInProof
    hSubalgebraIdentity_11 hBMembershipEqBy (hBMembershipEqBy_2.trans (hRangeInclusionEqBy.trans hBallMembership_5)) hr.factorialBound
    (by have := hLogIdentity_24; rw [hIdealEqBy_5] at this; exact_mod_cast this) hELNonneg he (by linarith)
    (le_trans (mul_le_mul_of_nonneg_left (by unfold rangeInclusionLog; linarith) (by positivity)) realInProof_112) τ hF (rangeInclusionCard N n M g) J
    (Real.sqrt_nonneg _) (fun P hP => ?_) X hX) (hR := le_rfl) (hB := ?_) (he := le_rfl)
  · rw [Real.sq_sqrt (by positivity), ← Equiv.sum_comp ((rangeInclusionCard N n M g).prodCongr (Equiv.refl (L ≃ₐ[ℚ] L)))]
    simp only [Equiv.prodCongr_apply, Prod.map_fst, Prod.map_snd, Equiv.refl_apply, Equiv.symm_apply_apply]
    exact SliceRevTheory.revCone (k := n) (r := rangeInclusion n) f hScInProof_42 hβ₀ listHeightLog hValueNonneg_21 rfl hn (by positivity)
      (by exact_mod_cast hr.hPowBound_45) (P : ℕ) sc.n hScInProof_47 τ
      (fun y τ' => MatrixInProof.of_applyInProof (MatrixInProof.matrixInProof_42 (ArtinLSeries.inlInr_24 L (cardInProof_44 f g) (cardInProof_46 f g η x) τ ((rangeInclusionCard N n M g) y) τ')) h η)
      (fun y hy => by simp only [inlIdentity_107 y hy, ArtinLSeries.inlInr_24, ↓reduceIte]; unfold cardInProof_44 matrixOfApply; simp)
      (fun y τ' hy hNeInProof => by simp [inlIdentity_107 y hy, ArtinLSeries.inlInr_24, hNeInProof])
      (fun y τ' hy => by rw [rangeFilterSlice (η := η) f listHeightLog, hnx]; simp [inrIdentity_56 y hy, ArtinLSeries.inlInr_24, cardInProof_46])
  · unfold artinLSeries_19
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by unfold rangeInclusionLog; linarith) (by positivity))
      hBMembershipIdentity_5.le

end ArtinLSeries.GaloisConjugateShifts
