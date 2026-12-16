module
public import P.ResidueBoxFamilies.ProductApproximation.ArtinLSeriesCutOutInWeight
public import P.ResidueBoxFamilies.ProductApproximation.Matrix
public import P.GaloisReductionEstimates.PrimeDigitCones.ExistsMatrixNeZero
public import P.ResidueBoxFamilies.ProductApproximation.CardCardPosIff
public import P.ResidueBoxFamilies.ProductApproximation.HUSqrtNonneg

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.CutOutInWeightImpl.PermCondition

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations ArtinLSeries.BoxShearEstimates ArtinLSeries.FilterExpCondition ArtinLSeries.CutOutInWeightImpl.LieSubNormalizerClsData

open Classical

private def ArtinLSeriesCutOutInWeightCondition {Φ : Type} {r h₀ : ℕ} (x : SubringOrderExponentTestData Φ (1 / 20) r × Fin (2 ^ h₀)) : Prop :=
  (((x.1.2 : ℕ) : ℝ) ≤ (1 / 20 : ℝ) * artinLSeriesCutOutInWeight (1 / 20) r / 20 ∧ ((x.2 : ℕ) : ℝ) + 1 ≤ (1 / 20 : ℝ) * 2 ^ h₀ / 70)

private def zModInr (Φ : Type) (r h₀ : ℕ) :
    ArtinLSeriesCutOutInWeightCarrier Φ (1 / 20) r h₀ × Fin (r + 1) ≃ {x : SubringOrderExponentTestData Φ (1 / 20) r × Fin (2 ^ h₀) // ArtinLSeriesCutOutInWeightCondition x} where
  toFun a := ⟨(((a.1.1, Fin.rev a.2), a.1.2.1.1), a.1.2.1.2), a.1.2.2⟩
  invFun x := ((x.1.1.1.1, (⟨(x.1.1.2, x.1.2), x.2⟩ : ArtinLSeriesCutOutInWeightCarrier_2 (1 / 20) r h₀)), Fin.rev x.1.1.1.2)
  left_inv a := by
    obtain ⟨⟨φ, ⟨⟨l, lv⟩, hk⟩⟩, s⟩ := a
    simp
  right_inv x := by
    obtain ⟨⟨⟨⟨φ, i⟩, l⟩, lv⟩, hx⟩ := x
    simp

private def equivSumCongr_2 (Φ : Type) (r h₀ : ℕ) :
    (ArtinLSeriesCutOutInWeightCarrier Φ (1 / 20) r h₀ × Fin (r + 1)) ⊕ {x : SubringOrderExponentTestData Φ (1 / 20) r × Fin (2 ^ h₀) // ¬ ArtinLSeriesCutOutInWeightCondition x} ≃
      SubringOrderExponentTestData Φ (1 / 20) r × Fin (2 ^ h₀) :=
  (Equiv.sumCongr (zModInr Φ r h₀) (Equiv.refl _)).trans (Equiv.sumCompl ArtinLSeriesCutOutInWeightCondition)

private theorem matrixGt_93 {h η : ℝ} {r h₀ : ℕ} {Φ : Type} (hh : 0 < h) :
    (fun a => matrixInProof_171 h₀ (matrixInProof_167 (Φ := Φ) (β := 1 / 20) (r := r) h η) (equivSumCongr_2 Φ r h₀ (Sum.inl a))) =
      matrixInProof_106 r (rangeFilter_12 η (1 / 20) r h₀ (Φ := Φ)) := by
  funext a
  obtain ⟨⟨φ, x⟩, s⟩ := a
  change matrixInProof_171 h₀ (matrixInProof_167 (Φ := Φ) (β := 1 / 20) (r := r) h η) (((φ, Fin.rev s), x.1.1), x.1.2) = _
  rw [matrixInProof_635 hh (by norm_num) (by norm_num) φ (Fin.rev s) x]
  congr 1
  simp only [artinLSeriesCutOutInWeight_5, Prod.mk.injEq, true_and]
  ext
  simp only [Fin.val_rev]
  omega


private theorem cardBound_291 (Φ : Type) [Fintype Φ] [Nonempty Φ] {r h₀ : ℕ} (h10Impl : (10 : ℝ) ^ 5 ≤ 2 ^ h₀) :
    (Fintype.card (SubringOrderExponentTestData Φ (1 / 20) r × Fin (2 ^ h₀)) : ℝ) ≤
        640000 * Fintype.card (ArtinLSeriesCutOutInWeightCarrier Φ (1 / 20) r h₀ × Fin (r + 1)) ∧
      0 < Fintype.card (ArtinLSeriesCutOutInWeightCarrier Φ (1 / 20) r h₀ × Fin (r + 1)) := by
  have hN : 100000 ≤ 2 ^ h₀ := by exact_mod_cast h10Impl
  have hW : (artinLSeriesCutOutInWeight (1 / 20) r / 400 : ℕ) ≤ artinLSeriesCutOutInWeight (1 / 20) r := Nat.div_le_self _ _
  let f : Fin (artinLSeriesCutOutInWeight (1 / 20) r / 400 + 1) × Fin (2 ^ h₀ / 1400) → ArtinLSeriesCutOutInWeightCarrier_2 (1 / 20) r h₀ := fun p =>
    ⟨(⟨p.1, by have := p.1.isLt; omega⟩, ⟨p.2, by have := p.2.isLt; omega⟩), by
      constructor
      · have h1 : (p.1 : ℕ) ≤ artinLSeriesCutOutInWeight (1 / 20) r / 400 := by have := p.1.isLt; omega
        calc ((p.1 : ℕ) : ℝ) ≤ ((artinLSeriesCutOutInWeight (1 / 20) r / 400 : ℕ) : ℝ) := by exact_mod_cast h1
          _ ≤ (artinLSeriesCutOutInWeight (1 / 20) r : ℝ) / 400 := Nat.cast_div_le
          _ = (1 / 20 : ℝ) * artinLSeriesCutOutInWeight (1 / 20) r / 20 := by ring
      · have h2 : (p.2 : ℕ) + 1 ≤ 2 ^ h₀ / 1400 := p.2.isLt
        calc ((p.2 : ℕ) : ℝ) + 1 = (((p.2 : ℕ) + 1 : ℕ) : ℝ) := by push_cast; ring
          _ ≤ ((2 ^ h₀ / 1400 : ℕ) : ℝ) := by exact_mod_cast h2
          _ ≤ ((2 ^ h₀ : ℕ) : ℝ) / 1400 := Nat.cast_div_le
          _ = (1 / 20 : ℝ) * 2 ^ h₀ / 70 := by push_cast; ring⟩
  have hf : Function.Injective f := by
    intro p p' hpp
    have h := congrArg (fun x : ArtinLSeriesCutOutInWeightCarrier_2 (1 / 20) r h₀ => ((x.1.1 : ℕ), (x.1.2 : ℕ))) hpp
    simp only [f, Prod.mk.injEq] at h
    exact Prod.ext (Fin.ext h.1) (Fin.ext h.2)
  have hK := Fintype.card_le_of_injective f hf
  simp only [Fintype.card_prod, Fintype.card_fin] at hK ⊢
  have hΦ : 0 < Fintype.card Φ := Fintype.card_pos
  have hb : 71 ≤ 2 ^ h₀ / 1400 := by omega
  have ha : artinLSeriesCutOutInWeight (1 / 20) r + 1 ≤ 400 * (artinLSeriesCutOutInWeight (1 / 20) r / 400 + 1) := by omega
  have hb' : 2 ^ h₀ ≤ 1600 * (2 ^ h₀ / 1400) := by omega
  have hmainImpl : (artinLSeriesCutOutInWeight (1 / 20) r + 1) * 2 ^ h₀ ≤ 640000 * Fintype.card (ArtinLSeriesCutOutInWeightCarrier_2 (1 / 20) r h₀) :=
    calc (artinLSeriesCutOutInWeight (1 / 20) r + 1) * 2 ^ h₀ ≤ (400 * (artinLSeriesCutOutInWeight (1 / 20) r / 400 + 1)) * (1600 * (2 ^ h₀ / 1400)) :=
          Nat.mul_le_mul ha hb'
      _ = 640000 * ((artinLSeriesCutOutInWeight (1 / 20) r / 400 + 1) * (2 ^ h₀ / 1400)) := by ring
      _ ≤ 640000 * Fintype.card (ArtinLSeriesCutOutInWeightCarrier_2 (1 / 20) r h₀) := Nat.mul_le_mul_left _ hK
  have hCoefficientNormEqMulPos : 0 < Fintype.card (ArtinLSeriesCutOutInWeightCarrier_2 (1 / 20) r h₀) :=
    lt_of_lt_of_le (Nat.mul_pos (Nat.succ_pos _) (by omega)) hK
  refine ⟨?_, by positivity⟩
  have hnatImpl : Fintype.card Φ * (r + 1) * (artinLSeriesCutOutInWeight (1 / 20) r + 1) * 2 ^ h₀ ≤
      640000 * (Fintype.card Φ * Fintype.card (ArtinLSeriesCutOutInWeightCarrier_2 (1 / 20) r h₀) * (r + 1)) := by
    calc Fintype.card Φ * (r + 1) * (artinLSeriesCutOutInWeight (1 / 20) r + 1) * 2 ^ h₀ =
          Fintype.card Φ * (r + 1) * ((artinLSeriesCutOutInWeight (1 / 20) r + 1) * 2 ^ h₀) := by ring
      _ ≤ Fintype.card Φ * (r + 1) * (640000 * Fintype.card (ArtinLSeriesCutOutInWeightCarrier_2 (1 / 20) r h₀)) :=
          Nat.mul_le_mul_left _ hmainImpl
      _ = 640000 * (Fintype.card Φ * Fintype.card (ArtinLSeriesCutOutInWeightCarrier_2 (1 / 20) r h₀) * (r + 1)) := by ring
  exact_mod_cast hnatImpl

private theorem valueNonneg_435 {w : ZeroFreeHalfPlane.PairMemDomUpperData} {sc : UltrafilterTendstoAtTopRepData} {h η : ℝ} {σ : Type} [Fintype σ] [DecidableEq σ]
    [Nonempty σ] {P : σ → MatrixInProof} {q : σ → ℕ} [∀ α, NeZero (q α)] {D R o ε : ℝ}
    (s : mvPolynomialInProof_2 w sc h η P q D R o ε) : 0 ≤ ε := by
  obtain ⟨E, -, -, hE, -⟩ := ArithmeticProofFramework.ResidueGeometry.finsuppIdentity (Box q) ∅
  have h1 := s.isOpenMemTarget E hE
  have h2 : 0 < Real.sqrt (Fintype.card σ) := Real.sqrt_pos.mpr (by exact_mod_cast Fintype.card_pos)
  exact (mul_nonneg_iff_of_pos_right h2).mp (dist_nonneg.trans h1)

private theorem valueNonneg_297 {w : ZeroFreeHalfPlane.PairMemDomUpperData} {sc : UltrafilterTendstoAtTopRepData} {h η : ℝ} {m : ℕ} {k₀ k₁ : ℤ} {lo U zc : ℝ}
    {σ : Type} [Fintype σ] [DecidableEq σ] [Nonempty σ] {P : σ → MatrixInProof} {qs : ℕ} [NeZero qs]
    {y : FamImpl w (Box fun _ : σ => qs)} {δ : ℝ}
    (hT : ResidueFamilyEstimates.TendstoNhdsCondition sc) (hS : NumberFieldFinrankCondition_9 w sc h η m k₀ k₁ lo (U + 30 * Real.log sc.T) zc)
    (epInProof_3 : ∀ α, (P α).SubringLamCondition m k₀ k₁) (hLogLeU : Real.log qs + 30 * Real.log sc.T ≤ U)
    (hlo : lo + 30 * Real.log sc.T ≤ U) (hA : ResidueFamilyEstimates.AlgebraMapCondition_2 sc (ofApply h η P) y lo U δ) : 0 ≤ δ := by
  have h10Impl : (2 : ℝ) ≤ 10 ^ 5000 :=
    calc (2 : ℝ) ≤ 10 ^ 1 := by norm_num
      _ ≤ 10 ^ 5000 := pow_le_pow_right₀ (by norm_num) (by norm_num)
  have hT2Impl : (2 : ℝ) ≤ sc.T := le_trans h10Impl hT.1
  have hLtOfLtOfLeIdentity : 0 < sc.T := by linarith
  have hLogBound_37 : Real.log 2 ≤ Real.log sc.T := Real.log_le_log (by norm_num) hT2Impl
  have hLogIdentity_3 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hqs : (1 : ℝ) ≤ qs := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne qs)
  have hlq : 0 ≤ Real.log qs := Real.log_nonneg hqs
  set a := max lo (Real.log qs + 10 * Real.log sc.T) with ha
  have ha0 : 0 ≤ a := le_max_of_le_right (by linarith)
  have haU : a ≤ U - Real.log 2 := max_le (by linarith) (by linarith)
  have hSingleIdentityDivisibility : 1 ≤ Real.exp a := Real.one_le_exp ha0
  set Q₀ : ℕ := ⌈Real.exp a⌉₊ with inrInProof_38
  have hQ1Impl : Real.exp a ≤ Q₀ := Nat.le_ceil _
  have hQPos : (0 : ℝ) < Q₀ := lt_of_lt_of_le (by linarith) hQ1Impl
  have : NeZero Q₀ := ⟨by exact_mod_cast hQPos.ne'⟩
  have hQ2Impl : (Q₀ : ℝ) ≤ 2 * Real.exp a := (Nat.ceil_lt_add_one (by positivity)).le.trans (by linarith)
  have hl1Impl : a ≤ Real.log Q₀ := by
    rw [← Real.log_exp a]; exact Real.log_le_log (Real.exp_pos a) hQ1Impl
  have hl2Impl : Real.log Q₀ ≤ U := by
    calc Real.log Q₀ ≤ Real.log (2 * Real.exp a) := Real.log_le_log hQPos hQ2Impl
      _ = Real.log 2 + a := by rw [Real.log_mul (by norm_num) (Real.exp_pos a).ne', Real.log_exp]
      _ ≤ U := by linarith
  have hbig : (qs : ℝ) * sc.T ^ 10 ≤ Q₀ := by
    have hpos : 0 < (qs : ℝ) * sc.T ^ 10 := by positivity
    have differentiableOnEqExp : Real.log ((qs : ℝ) * sc.T ^ 10) ≤ a := by
      rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
      push_cast
      exact le_max_right _ _
    calc (qs : ℝ) * sc.T ^ 10 = Real.exp (Real.log ((qs : ℝ) * sc.T ^ 10)) := (Real.exp_log hpos).symm
      _ ≤ Real.exp a := Real.exp_le_exp.mpr differentiableOnEqExp
      _ ≤ Q₀ := hQ1Impl
  have hScIdentity_5 : lo ≤ Real.log Q₀ := (le_max_left _ _).trans hl1Impl
  have hU' : Real.log Q₀ ≤ U + 30 * Real.log sc.T := by linarith
  have J : ∀ α, w.AtTopMeasureCondition sc Q₀ (ofApply h η P α) := fun α =>
    Classical.choice ((hS (P α) (epInProof_3 α)).1 Q₀ hScIdentity_5 hU')
  have hLe := hA (fun _ => Q₀) (fun _ => hbig) (fun _ => ⟨hScIdentity_5, hl2Impl⟩) J
  obtain ⟨E, -, -, hE, -⟩ := ArithmeticProofFramework.ResidueGeometry.finsuppIdentity ((Box fun _ : σ => Q₀) × Box fun _ : σ => qs) ∅
  have h1 := hLe.2 (fun o => (E o).1) (fun o => (E o).2) hE
  have h2 : 0 < Real.sqrt (Fintype.card σ) := Real.sqrt_pos.mpr (by exact_mod_cast Fintype.card_pos)
  exact (mul_nonneg_iff_of_pos_right h2).mp (dist_nonneg.trans h1)

theorem existsNeZeroLog_13 : ∃ c : ℕ, ∀ {w : ZeroFreeHalfPlane.PairMemDomUpperData} {sc : UltrafilterTendstoAtTopRepData} {h η : ℝ} {k₀ k₁ : ℤ} {lo U zc z : ℝ}
    {r h₀ : ℕ} {Φ : Type} [Fintype Φ] [DecidableEq Φ] [Nonempty Φ] {qs : ℕ} [NeZero qs]
    {D R o ε S S₁ realInProof_39 : ℝ},
    ResidueFamilyEstimates.TendstoNhdsCondition sc → sc.e ≤ (sc.T ^ c)⁻¹ → NumberFieldFinrankCondition_9 w sc h η r k₀ k₁ lo (U + 30 * Real.log sc.T) zc →
    (∀ α, (matrixInProof_171 h₀ (matrixInProof_167 (Φ := Φ) (β := 1 / 20) (r := r) h η) α).SubringLamCondition r k₀ k₁) →
    0 < h → 1 ≤ r → (10 : ℝ) ^ 5 ≤ 2 ^ h₀ →
    zc ≤ Real.log qs → Real.log qs ≤ z → 1 ≤ z → zc ≤ lo →
    (Fintype.card (SubringOrderExponentTestData Φ (1 / 20) r × Fin (2 ^ h₀)) : ℝ) * z ≤ sc.T ^ (1 / 1000 : ℝ) →
    FamilyOperations.ElimBoundHRData S S₁ realInProof_39 → R ≤ S₁ / 2 →
    (Fintype.card (SubringOrderExponentTestData Φ (1 / 20) r × Fin (2 ^ h₀)) : ℝ) * z ≤ S₁ → D ≤ S / 10 ^ 10 →
    Real.log qs + 30 * Real.log sc.T ≤ U → lo + (c + 60 + 30 * h₀) * Real.log sc.T ≤ U →
    U + 30 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ) →
    ∀ s : mvPolynomialInProof_2 w sc h η (matrixInProof_171 h₀ (matrixInProof_167 (Φ := Φ) (β := 1 / 20) (r := r) h η)) (fun _ => qs) D R o ε,
      ∃ s' : mvPolynomialInProof_2 w sc h η (matrixInProof_106 r (rangeFilter_12 η (1 / 20) r h₀ (Φ := Φ))) (fun _ => qs)
          (D + S₁ ^ 6 * Real.log S) (R + realInProof_39) (o + 2 * realInProof_39) (800 * ε + o₁ sc),
        ∀ δ : ℝ, ResidueFamilyEstimates.AlgebraMapCondition_2 sc (ofApply h η (matrixInProof_171 h₀ (matrixInProof_167 (Φ := Φ) (β := 1 / 20) (r := r) h η))) s.y lo U δ →
          ResidueFamilyEstimates.AlgebraMapCondition_2 sc (matrixOfApply_3 h η r (rangeFilter_12 η (1 / 20) r h₀ (Φ := Φ))) s'.y lo (U - 10 * Real.log sc.T)
            (800 * δ + o₁ sc) := by
  obtain ⟨c, hc⟩ := ArtinLSeries.BoxShearEstimates.existsMatrixNeZero_2
  refine ⟨c, ?_⟩
  intro w sc h η k₀ k₁ lo U zc z r h₀ Φ _ _ _ qs _ D R o ε S S₁ realInProof_39 hT he hS epInProof_3 hh hr h10Impl hzcImpl hqz hz hPowLeZ hcard
    hCardLeR hR hcSImpl hD hLogLeU realInProof_4 hUT s
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hT.1
  have hLogBound_37 : 0 ≤ Real.log sc.T := Real.log_nonneg coefficientNormInProof
  have rangeCondition_9 : (0 : ℝ) ≤ c := Nat.cast_nonneg c
  have hloc : lo + ((c : ℝ) + 30) * Real.log sc.T ≤ U := by
    have hc' : (c : ℝ) + 30 ≤ (c : ℝ) + 60 + 30 * (h₀ : ℝ) := by
      have hValuationDistinct_20 : (0 : ℝ) ≤ h₀ := Nat.cast_nonneg h₀
      linarith
    linarith [mul_le_mul_of_nonneg_right hc' hLogBound_37]
  have hlo : lo + 30 * Real.log sc.T ≤ U := by
    linarith [mul_le_mul_of_nonneg_right (by linarith : (30 : ℝ) ≤ (c : ℝ) + 30) hLogBound_37]
  obtain ⟨hSmoothHypersurfacesEqIdx, hpos⟩ := cardBound_291 Φ (r := r) h10Impl
  obtain ⟨s₁, -, hSel⟩ := hc (equivSumCongr_2 Φ r h₀) hT he hS epInProof_3 (fun _ => hzcImpl) (fun _ => hqz) hz hcard hCardLeR hR
    hcSImpl hD (fun _ => hLogLeU) hloc hPowLeZ hUT hpos s
  have hsq : Real.sqrt ((Fintype.card (SubringOrderExponentTestData Φ (1 / 20) r × Fin (2 ^ h₀)) : ℝ) /
      Fintype.card (ArtinLSeriesCutOutInWeightCarrier Φ (1 / 20) r h₀ × Fin (r + 1))) ≤ 800 := by
    have hp : (0 : ℝ) < Fintype.card (ArtinLSeriesCutOutInWeightCarrier Φ (1 / 20) r h₀ × Fin (r + 1)) := by exact_mod_cast hpos
    calc _ ≤ Real.sqrt 640000 := Real.sqrt_le_sqrt ((div_le_iff₀ hp).mpr hSmoothHypersurfacesEqIdx)
      _ = 800 := by rw [show (640000 : ℝ) = 800 ^ 2 by norm_num]; exact Real.sqrt_sq (by norm_num)
  have hε : 0 ≤ ε := valueNonneg_435 s
  obtain ⟨s₂, hy₂⟩ := mvPolynomialInProof_2.existsMvPolynomial (matrixGt_93 (η := η) (h₀ := h₀) (Φ := Φ) hh) s₁
  obtain ⟨s₃, hOneStrictBound_7⟩ := mvPolynomialInProof_2.mono (ε' := 800 * ε + o₁ sc) le_rfl le_rfl le_rfl
    (by nlinarith [Real.sqrt_nonneg ((Fintype.card (SubringOrderExponentTestData Φ (1 / 20) r × Fin (2 ^ h₀)) : ℝ) /
      Fintype.card (ArtinLSeriesCutOutInWeightCarrier Φ (1 / 20) r h₀ × Fin (r + 1)))]) s₂
  refine ⟨s₃, fun δ hδ => ?_⟩
  have hValueNonneg : 0 ≤ δ := valueNonneg_297 hT hS epInProof_3 hLogLeU hlo hδ
  have h1 := hSel δ hδ
  rw [hOneStrictBound_7, hy₂]
  have hst : ofApply h η (fun a => matrixInProof_171 h₀ (matrixInProof_167 (Φ := Φ) (β := 1 / 20) (r := r) h η)
      (equivSumCongr_2 Φ r h₀ (Sum.inl a))) = matrixOfApply_3 h η r (rangeFilter_12 η (1 / 20) r h₀ (Φ := Φ)) := by
    rw [matrixGt_93 hh]; rfl
  rw [hst] at h1
  exact artinLSeriesAct le_rfl (by nlinarith [Real.sqrt_nonneg ((Fintype.card (SubringOrderExponentTestData Φ (1 / 20) r × Fin (2 ^ h₀)) : ℝ) /
      Fintype.card (ArtinLSeriesCutOutInWeightCarrier Φ (1 / 20) r h₀ × Fin (r + 1)))]) h1

end ArtinLSeries.CutOutInWeightImpl.PermCondition
