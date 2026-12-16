module

public import P.Framework.FlatPrimeFunctionals.PadicTensorValuations.PolynomialLeCard
import P.Framework.FlatPrimeFunctionals.PadicTensorValuations.LogCard

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace ArithmeticProofFramework.FlatRealization
variable {V : Type} {EvalElimCondition Wo : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (EvalElimCondition v)]
  [∀ v, Fintype (Wo v)]

private theorem isCompactLeAdd (C : LiouvilleFlatCertificate) (L : List (LabelledTensor EuclideanPlane)) (δ : ℝ) :
    IsCompact {G ∈ C.K | ∀ l ∈ L, G.val l ≤ C.F.val l + δ} := by
  show IsCompact (C.K ∩ {G | ∀ l ∈ L, G.val l ≤ C.F.val l + δ})
  refine (C.closed.inter ?_).isCompact
  simp only [Set.ofPred_forall]
  exact isClosed_iInter fun l => isClosed_iInter fun _ =>
    isClosed_le (Flat.continuousGt_2 l) continuous_const

private theorem sumLeOne_9 (y : V → EuclideanPlane) (m : ℕ) (s : LeadInlCarrier V m) :
    ‖(((m : ℝ) + 1) * (1 + ∑ u, ‖y u‖))⁻¹ • IntegralFlatTheory.flatInProof_3 y m s‖ ≤ 1 := by
  have h : 0 < ((m : ℝ) + 1) * (1 + ∑ u, ‖y u‖) := by positivity
  rw [norm_smul, norm_inv, Real.norm_of_nonneg h.le, inv_mul_le_one₀ h]
  exact (normLeSum_3 y s.1).trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))

private theorem logBound_172 {M B φ D n₁ ν C σ a κ : ℝ} (hM : 0 < M) (extInProof_2 : M ≤ B)
    (hφ : φ * M ≤ D * B) (hConstantCoeffEqZero : 0 ≤ φ) (hn : 0 ≤ n₁) (hν : 1 ≤ ν) (hσ : 0 ≤ σ)
    (hm : |C| * D * n₁ + σ ≤ ((1 - κ) * σ - a) * M) :
    ν * B * a + C * (φ * (ν * n₁)) + σ ≤ (1 - κ) * (ν * B) * σ := by
  have hB : 0 ≤ B := hM.le.trans extInProof_2
  have realInProof_32 : 0 ≤ ν := by linarith
  refine le_of_mul_le_mul_right ?_ hM
  nlinarith [mul_le_mul_of_nonneg_right (mul_le_mul (le_abs_self C) hφ (mul_nonneg hConstantCoeffEqZero hM.le)
    (abs_nonneg C)) (mul_nonneg realInProof_32 hn), mul_le_mul_of_nonneg_left hm (mul_nonneg realInProof_32 hB),
    mul_le_mul_of_nonneg_left extInProof_2 hσ, mul_le_mul_of_nonneg_left hν (mul_nonneg hσ hB)]

private theorem mulLeMax_7 {t ν B D ϱ n φ M f w k ε V l : ℝ} (ht : t = (M * ϱ)⁻¹) (hM : 1 ≤ M)
    (hLamBound_3 : 0 < ϱ) (hn : 0 < n) (hD : 0 < D) (hν : 1 ≤ ν) (hB : 1 ≤ B) (hε : 0 < ε)
    (hg : 8 * ε ≤ k - w) (hf : k - w ≤ f) (hφ : φ * M ≤ D ^ 2 * B) (hL : V * l ≤ ε * ν) :
    ¬t * (ν * B * (f - 2 * ε)) - ε / (D ^ 2 * ϱ * n) * (φ * (ν * n)) ≤
      max (t * (ν * B * (f + w - k + ε) + V * l)) 0 := by
  intro h
  have ht0Impl : 0 < t := ht ▸ inv_pos.2 (mul_pos (by linarith) hLamBound_3)
  have hA : 0 < t * (ν * B) := mul_pos ht0Impl (by nlinarith)
  have he : ε * (t * (ν * B)) - ε / (D ^ 2 * ϱ * n) * (φ * (ν * n)) =
      ε * ν * t / D ^ 2 * (D ^ 2 * B - φ * M) := by
    subst ht
    field_simp
  have := mul_nonneg (div_nonneg (mul_nonneg (mul_nonneg hε.le (by linarith : 0 ≤ ν)) ht0Impl.le)
    (sq_nonneg D)) (sub_nonneg.2 hφ)
  have := mul_le_mul_of_nonneg_left (hL.trans (le_mul_of_one_le_right (by nlinarith) hB)) ht0Impl.le
  rcases le_max_iff.1 h with h | h <;>
    nlinarith [mul_pos hA hε, mul_le_mul_of_nonneg_left hg hA.le,
      mul_le_mul_of_nonneg_left hf hA.le]

theorem logBound_135 (C : LiouvilleFlatCertificate) [Nonempty V] {T : (∀ v, EvalElimCondition v × Wo v) → ℚ}
    (hT : Integral T) (h0 : T ≠ 0) (y : V → EuclideanPlane) {ord : V → ℕ} {h : ℝ} (hh : OrdUpdateCondition T ord h)
    {specCommRingCat_9 c : ℝ} (hValueNonneg_4 : 0 < specCommRingCat_9) (intermediateFieldAdjoin_53 : SecNilIsNilpotentSecData T y (C.F.val (labelledTensor T y) - specCommRingCat_9) c) {R : ℕ} (hR : 0 < R)
    (hc : ∑ v, Real.log (Fintype.card (Wo v)) ≤ c + Real.log R)
    (S : Finset ℕ) (hS : ∀ ℓ ∈ S, ℓ.Prime) (U : ℕ → (∀ v, EvalElimCondition v × Wo v) → ℚ) (b : ℕ → ℕ) {η κ : ℝ}
    (hU : ∀ ℓ ∈ S, Integral (U ℓ) ∧ (∀ x, ∃ n : ℤ, T x - U ℓ x = ℓ ^ b ℓ * n) ∧
      (U ℓ ≠ 0 → C.F.val (labelledTensor (U ℓ) y) ≤ C.F.val (labelledTensor T y) - η))
    (hκ : κ ∈ Set.Ioo (0 : ℝ) 1) (hη : Flat.Vleft y * Real.log 4 < κ * η) :
    (1 - κ) * ∑ ℓ ∈ S, b ℓ * Real.log ℓ ≤ h + Real.log R := by
  have hσ : 0 ≤ ∑ ℓ ∈ S, (b ℓ : ℝ) * Real.log ℓ := by positivity
  by_cases hU0Impl : ∀ ℓ ∈ S, U ℓ = 0
  · linarith [mul_nonneg hκ.1.le hσ, Real.log_natCast_nonneg R,
      IntegralFlatTheory.logLeH hT h0 hh hS (b := b) fun ℓ hℓ x => by
        simpa [hU0Impl ℓ hℓ] using (hU ℓ hℓ).2.1 x]
  push_neg at hU0Impl
  obtain ⟨primesInProof_25, hPowIdentity_40, hU₀⟩ := hU0Impl
  by_contra hlt
  push_neg at hlt
  have hV := mul_nonneg (vleftNonneg y) (Real.log_pos (by norm_num : (1 : ℝ) < 4)).le
  have hValueNonneg_21 : 0 < η := pos_of_mul_pos_right (by linarith) hκ.1.le
  have hf : κ * η - Flat.Vleft y * Real.log 4 ≤ C.F.val (labelledTensor T y) := by
    linarith [(hU primesInProof_25 hPowIdentity_40).2.2 hU₀, C.F.toTensorValuation.valueNonneg_3 (labelledTensor (U primesInProof_25) y),
      mul_le_mul_of_nonneg_right hκ.2.le hValueNonneg_21.le]
  obtain ⟨ε, hε, hε'⟩ := exists_between
    (lt_min hValueNonneg_4 (div_pos (sub_pos.2 hη) (by norm_num : (0 : ℝ) < 8)))
  obtain ⟨hPowIdentity_72, hLtInProof_15⟩ := lt_min_iff.1 hε'
  obtain ⟨L, δ, hL, hδ, hiso⟩ := C.subBound_25 (labelledTensor T y) hε
  have hn₁ : 1 ≤ IntegralFlatTheory.logCard_10 EvalElimCondition Wo := IntegralFlatTheory.oneLeLogCard
  obtain ⟨K₀, hK⟩ := C.liouville L δ
    (ε / ((Fintype.card V : ℝ) ^ 2 * (1 + ∑ u, ‖y u‖) * IntegralFlatTheory.logCard_10 EvalElimCondition Wo)) hL hδ
    (div_pos hε (mul_pos (by positivity) (by linarith)))
  obtain ⟨m, hm⟩ := exists_nat_ge ((|K₀| * (Fintype.card V : ℝ) ^ 2 * IntegralFlatTheory.logCard_10 EvalElimCondition Wo +
    ∑ ℓ ∈ S, (b ℓ : ℝ) * Real.log ℓ) /
      ((1 - κ) * ∑ ℓ ∈ S, (b ℓ : ℝ) * Real.log ℓ - (h + Real.log R)))
  rw [div_le_iff₀ (by linarith)] at hm
  obtain ⟨r, measureInProof_22, hDivPosIdentity_3, hcov⟩ := IntegralFlatTheory.spaceNeZero h0 y hR hc (isCompactLeAdd C L δ)
    (fun G hG => intermediateFieldAdjoin_53 G (by linarith [hiso G hG.1 hG.2])) (s := C.F.val (labelledTensor T y) - 2 * ε)
    (fun G hG => by linarith [hiso G hG.1 hG.2]) m
  obtain ⟨ν, hCardEqBy_58, hPowEqRpowPosOfPos_5, hZModIdentity_19, differentiableOnEqExp⟩ :=
    IntegralFlatTheory.logStrictBound (Flat.Vleft (IntegralFlatTheory.flatInProof_3 y m)) hε hDivPosIdentity_3 r
  obtain ⟨a, ha, hIntegral_6⟩ := hcov ν hCardEqBy_58
  obtain ⟨i₀, -⟩ := hIntegral_6 C.F ⟨C.mem, fun l _ => by linarith⟩
  haveI : Nonempty (LeadInlCarrier V m) := let v := Classical.arbitrary V
    ⟨⟨(fun _ => Fin.last m, v), fun ⟨q, hq⟩ =>
      Fin.castSucc_ne_last (q v) (by simpa [castSuccSucc] using congrFun hq v)⟩⟩
  obtain ⟨t, ht, htdef⟩ : ∃ t : ℝ, 0 < t ∧ t = (((m : ℝ) + 1) * (1 + ∑ u, ‖y u‖))⁻¹ :=
    ⟨_, by positivity, rfl⟩
  have onePoint_30 : (1 : ℝ) ≤ ν := by exact_mod_cast hPowEqRpowPosOfPos_5
  have hM : (1 : ℝ) ≤ (m : ℝ) + 1 := le_add_of_nonneg_left m.cast_nonneg
  have hφ : (Fintype.card (LeadInlCarrier V m) : ℝ) * ((m : ℝ) + 1) ≤
      (Fintype.card V : ℝ) ^ 2 * ((m : ℝ) + 1) ^ Fintype.card V := by
    exact_mod_cast cardBound_42 m
  obtain ⟨H, hH⟩ := IntegralFlatTheory.existsPolynomial_2 (C.homogeneous _ C.mem) hT h0 y hh hR hS hU hValueNonneg_21.le
    (Set.Ioo_subset_Icc_self hκ) (fun i => (ha i).1) ht.le differentiableOnEqExp
    (logBound_172 (C := K₀) (n₁ := IntegralFlatTheory.logCard_10 EvalElimCondition Wo) (a := h + Real.log R) (by positivity)
      (le_self_pow₀ hM Fintype.card_pos.ne') hφ (by positivity) (by linarith) onePoint_30 hσ (by linarith))
  have h1 : Real.log (Fintype.card (Fin r)) ≤ Real.log (ν + 1) := by
    rw [Fintype.card_fin]
    exact Real.log_le_log (by exact_mod_cast i₀.pos) (by exact_mod_cast hZModIdentity_19.trans ν.le_succ)
  refine mulLeMax_7 htdef hM (by positivity) (by linarith) (by positivity) onePoint_30 (one_le_pow₀ hM)
    hε (by linarith) hf hφ ((mul_le_mul_of_nonneg_left h1 (vleftNonneg _)).trans (differentiableOnEqExp ν le_rfl))
    (hK _ _ _ _ H S (by exact Integral.sumMemSubmodule fun i =>
                let ⟨_, _, hθ, e⟩ := (ha i).1; e ▸ integralInProof_10 hT hθ)
      (by exact (MaxCondition.subInProof_44 a i₀).finrankBound.lamNeZero (ha i₀).2)
      (fun u => by rw [htdef]; exact sumLeOne_9 y m u)
      (by exact one_le_mul_of_one_le_of_one_le (Nat.one_le_cast.2 Fintype.card_pos)
            (one_le_mul_of_one_le_of_one_le onePoint_30 hn₁))
      (IntegralFlatTheory.polynomialInProof_30 a hZModIdentity_19 fun s => t • IntegralFlatTheory.flatInProof_3 y m s) hS
      (fun G hG logMax_19 => ?_) hH)
  obtain ⟨i, hi⟩ := hIntegral_6 G ⟨hG, logMax_19⟩
  exact (mul_le_mul_of_nonneg_left hi ht.le).trans
    ((C.homogeneous G hG _ t ht.le).symm.trans_le (G.toTensorValuation.isEmptyOrNonemptyFinrankBoundLe a _ i))

end ArithmeticProofFramework.FlatRealization
