module

public import P.ResidueBoxFamilies.OrderReduction.OrderReductionHypotheses
public import P.ResidueBoxFamilies.OrderReduction.ElimBoundHRData
public import P.ResidueBoxFamilies.OrderReduction.PadicAlgCl
public import P.GaloisPrimeEstimates.ResidueVariableSplitting.SubmoduleElimZMod
public import P.GaloisPrimeEstimates.DigitExpansions.IsRatLePrimes
public import P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.Isomorphic

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.BoxShearEstimates

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations

theorem coeffCondition_7 {w : ZeroFreeHalfPlane.PairMemDomUpperData} {Γ : Type} [Fintype Γ] {y : FamImpl w Γ} {R D o : ℝ} (h : RationalPointInProof y R D o) :
    CoeffCondition_3 y R o := by
  intro X hX
  obtain ⟨u, hu, hd⟩ := h X hX
  exact ⟨u, hu.range, hd⟩

private theorem injectiveInProof_8 {σ Pl rInProof_4 : Type} (e : InjectiveElimCondition Pl rInProof_4 σ) : Function.Injective e.up := by
  intro π π' h
  have h' := e.injective h
  simp only [Sum.inl.injEq, Prod.mk.injEq] at h'
  exact h'.1

private theorem cardBound_280 {σ Pl rInProof_4 : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl]
    (e : InjectiveElimCondition Pl rInProof_4 σ) {q : σ → ℕ} (v : ℤ) {X : MixedSampleSpace → Box q} (hX : Loc X) {z : ℝ} (hz : 1 ≤ z) :
    H (fun o => e.boxInProof_7 v (X o)) ≤ (Fintype.card σ : ℝ) * z := by
  have hloc : Loc (fun o => e.boxInProof_7 v (X o)) := Loc.comp hX (e.boxInProof_7 v)
  have h1 := ZeroFreeHalfPlane.logBound_3 hloc
  rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Real.log_pow] at h1
  have hc : (Fintype.card Pl : ℝ) ≤ Fintype.card σ := by
    exact_mod_cast Fintype.card_le_of_injective _ (injectiveInProof_8 e)
  have hl2Impl : Real.log 2 ≤ z := by linarith [Real.log_two_lt_d9]
  have hAlgebraMapNeZero : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hm : (Fintype.card Pl : ℝ) * Real.log ((2 : ℕ) : ℝ) ≤ Fintype.card σ * z := by
    push_cast
    exact mul_le_mul hc hl2Impl hAlgebraMapNeZero (Nat.cast_nonneg _)
  linarith

theorem rationalPointFamBox {w : ZeroFreeHalfPlane.PairMemDomUpperData} {σ Pl rInProof_4 : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl]
    (e : InjectiveElimCondition Pl rInProof_4 σ) {q : σ → ℕ} [∀ α, NeZero (q α)] {y : FamImpl w (Box q)} {R D o z S S₁ realInProof_39 : ℝ}
    (v : ℤ) (hr : FamilyOperations.ElimBoundHRData S S₁ realInProof_39) (hq : ∀ α, Real.log (q α) ≤ z) (hz : 1 ≤ z)
    (hM : (Fintype.card σ : ℝ) * z ≤ S₁) (hR : R ≤ S₁ / 2) (hD : D ≤ S / 10 ^ 10) (h : RationalPointInProof y R D o) :
    RationalPointInProof (e.famBox_2 v y) (R + 100 * Real.sqrt (Fintype.card σ * z) * Real.log S₁) (D + S₁ ^ 6 * Real.log S)
      (o + 3 * realInProof_39) := by
  have h9Impl : (10 : ℝ) ^ 9 = 1000000000 := by norm_num
  have hS₁ : (1000000000 : ℝ) ≤ S₁ := h9Impl ▸ hr.hPowBound_6
  have hS : (100 : ℝ) ≤ S := hr.hPowLeS
  have hMulNonnegIdentity : 0 < S₁ := by linarith
  have hValueNonneg : 0 < realInProof_39 := lt_of_lt_of_le (by positivity) hr.hLe_9
  have hLogBound_40 : 0 ≤ Real.log S := Real.log_nonneg (by linarith)
  have hL1Impl : 1 ≤ Real.log S₁ := by
    have := Real.log_le_log (Real.exp_pos 1) (show Real.exp 1 ≤ S₁ by linarith [Real.exp_one_lt_d9])
    rwa [Real.log_exp] at this
  have hc := rationalPointComapSubmodule (e.submoduleCondition_3 v) h
  have hD' : D ≤ S / 10 ^ 9 := by
    have : S / 10 ^ 10 ≤ S / 10 ^ 9 := div_le_div_of_nonneg_left (by linarith) (by norm_num) (by norm_num)
    linarith
  have hPowLeMul_5 : D ≤ D + S₁ ^ 6 * Real.log S := le_add_of_nonneg_right (by positivity)
  rcases isEmpty_or_nonempty σ with hσ | hσ
  ·
    have : IsEmpty Pl := ⟨fun π => hσ.false (e.up π)⟩
    have key : ∀ X : MixedSampleSpace → Box q, (e.famBox_2 v y).Y X = (comapSubmodule (e.mvPolynomialDvdAeval v) (e.submoduleCondition_3 v) y).Y X := by
      intro X
      have hconst : (fun o => e.boxInProof_7 v (X o)) = fun _ => (fun π => isEmptyElim π : Pl → Fin 2) := by
        funext o π
        exact isEmptyElim π
      show (comapSubmodule (e.mvPolynomialDvdAeval v) (e.submoduleCondition_3 v) y).Y X ⊞₂
          (1 : ℝ≥0) • entropyFiltration w.A.toGaussianGeometry (fun o => e.boxInProof_7 v (X o)) = _
      rw [hconst, valueEqZero_20, ArithmeticProofFramework.RadialMetricAction.valueEqZero_10, ArithmeticProofFramework.RadialMetricAction.boxEqTop]
    have h0 : RationalPointInProof (e.famBox_2 v y) R D o := by
      intro X hX
      rw [key X]
      exact hc X hX
    refine rationalPoint h0 ?_ hPowLeMul_5 (by linarith)
    have : 0 ≤ 100 * Real.sqrt (Fintype.card σ * z) * Real.log S₁ :=
      mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) (by linarith)
    linarith
  ·
    set N := Real.sqrt (Fintype.card σ * z) with hXIdentity_2
    have hcard : (1 : ℝ) ≤ Fintype.card σ := by exact_mod_cast Fintype.card_pos
    have mulRightInProof : 1 ≤ (Fintype.card σ : ℝ) * z := by nlinarith
    have hN1 : 1 ≤ N := by
      rw [hXIdentity_2, show (1 : ℝ) = Real.sqrt 1 by simp]
      exact Real.sqrt_le_sqrt mulRightInProof
    have hSqrtEqPowLePowRight : N ^ 2 = Fintype.card σ * z := Real.sq_sqrt (by linarith)
    have hNS : N ≤ S₁ := by nlinarith
    have hH : ∀ X : MixedSampleSpace → Box q, IsUniformLocal X → H (fun o => e.boxInProof_7 v (X o)) ≤ N ^ 2 := by
      intro X hX
      rw [hSqrtEqPowLePowRight]
      exact cardBound_280 e v hX.1 hz
    have ha := rationalPointLog hr 1 (by simp; linarith) (e.boxInProof_7 v) (σ := N) hN1 hNS hH (by linarith) hD' hc
    have hl : Real.log (N / realInProof_39) ≤ 2 * Real.log S₁ := by
      have hNpos : 0 < N := by linarith
      have h1 : N / realInProof_39 ≤ N * S₁ := by
        have := div_le_div_of_nonneg_left hNpos.le (by positivity : (0 : ℝ) < 1 / S₁) hr.hLe_9
        simpa [div_div_eq_mul_div] using this
      have h2 := Real.log_le_log (by positivity) h1
      rw [Real.log_mul hNpos.ne' hMulNonnegIdentity.ne'] at h2
      have h3 := Real.log_le_log hNpos hNS
      linarith
    refine rationalPoint ha ?_ le_rfl (by norm_num)
    simp only [NNReal.coe_one, mul_one]
    have inlInr : 0 ≤ N := by linarith
    have e1 : 20 * N * (1 + Real.log (N / realInProof_39)) ≤ 20 * N * (1 + 2 * Real.log S₁) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    nlinarith

private theorem stepConditionBound {w : ZeroFreeHalfPlane.PairMemDomUpperData} {sc : UltrafilterTendstoAtTopRepData} {σ Pl rInProof_4 : Type} [Fintype σ] [DecidableEq σ]
    [Fintype Pl] [DecidableEq Pl] (e : InjectiveElimCondition Pl rInProof_4 σ) {q : σ → ℕ} (v : ℤ) {X : MixedSampleSpace → Box q} (hX : Loc X)
    (hT : ResidueFamilyEstimates.TendstoNhdsCondition sc) (hM : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) :
    ∃ u : w.A.M.F, StepCondition u (60 * Real.sqrt (Fintype.card σ) * Real.log sc.T) ∧
      dist u ((1 : ℝ≥0) • entropyFiltration w.A.toGaussianGeometry fun o => e.boxInProof_7 v (X o)) ≤ 1 / sc.T := by
  have hT0Impl : (10 : ℝ) ^ 5000 ≤ sc.T := hT.1
  have hLtOfLtOfLeIdentity : 0 < sc.T := lt_of_lt_of_le (by positivity) hT0Impl
  have coefficientNormInProof : 1 ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hT0Impl
  have hL1Impl : 1 ≤ Real.log sc.T := by
    have h3 : Real.exp 1 ≤ sc.T := by
      have h10Impl : (10 : ℝ) ≤ 10 ^ 5000 := le_self_pow₀ (by norm_num) (by norm_num)
      have : Real.exp 1 ≤ (10 : ℝ) ^ 5000 :=
        (Real.exp_one_lt_d9.le.trans (by norm_num)).trans h10Impl
      linarith
    have := Real.log_le_log (Real.exp_pos 1) h3
    rwa [Real.log_exp] at this
  rcases isEmpty_or_nonempty σ with hσ | hσ
  · have : IsEmpty Pl := ⟨fun π => hσ.false (e.up π)⟩
    have hconst : (fun o => e.boxInProof_7 v (X o)) = fun _ => (fun π => isEmptyElim π : Pl → Fin 2) := by
      funext o π
      exact isEmptyElim π
    refine ⟨0, ((IsRat.aevalIff w.bGt).range).mono (by positivity), ?_⟩
    rw [hconst, valueEqZero_20, ArithmeticProofFramework.RadialMetricAction.valueEqZero_10, dist_self]
    positivity
  · set N := Real.sqrt (Fintype.card σ) with hXIdentity_2
    have hcard : (1 : ℝ) ≤ Fintype.card σ := by exact_mod_cast Fintype.card_pos
    have hN1 : 1 ≤ N := by
      rw [hXIdentity_2, show (1 : ℝ) = Real.sqrt 1 by simp]
      exact Real.sqrt_le_sqrt hcard
    have hSqrtEqPowLePowRight : N ^ 2 = Fintype.card σ := Real.sq_sqrt (by linarith)
    have hH : H (fun o => e.boxInProof_7 v (X o)) ≤ N ^ 2 := by
      rw [hSqrtEqPowLePowRight]
      simpa using cardBound_280 e v hX (le_refl (1 : ℝ))
    have hloc : Loc (fun o => e.boxInProof_7 v (X o)) := Loc.comp hX (e.boxInProof_7 v)
    obtain ⟨y, hy, distInProof_13, -⟩ := isRatLePrimes w.bGt hloc hN1 (δ := 1 / sc.T) (by positivity)
      (by rw [div_le_one hLtOfLtOfLeIdentity]; exact coefficientNormInProof) hH
    refine ⟨(1 : ℝ≥0) • y, ?_, ?_⟩
    · refine (hy.range.smul 1).mono ?_
      simp only [NNReal.coe_one, one_mul]
      have hNpos : 0 < N := by linarith
      have hLogBound_38 : 2 * Real.log N ≤ Real.log sc.T / 1000 := by
        have h1 : Real.log (N ^ 2) ≤ Real.log (sc.T ^ (1 / 1000 : ℝ)) :=
          Real.log_le_log (by positivity) (hSqrtEqPowLePowRight ▸ hM)
        rw [Real.log_pow, Real.log_rpow hLtOfLtOfLeIdentity] at h1
        push_cast at h1
        linarith
      have hdivImpl : N / (1 / sc.T) = N * sc.T := by field_simp
      rw [hdivImpl, Real.log_mul hNpos.ne' hLtOfLtOfLeIdentity.ne']
      have hLamIdentityNonneg : 0 ≤ Real.log N := Real.log_nonneg hN1
      nlinarith
    · rw [ArithmeticProofFramework.RadialMetricAction.distIdentity]
      simpa using distInProof_13

theorem coeffConditionGtCard_2 {w : ZeroFreeHalfPlane.PairMemDomUpperData} {sc : UltrafilterTendstoAtTopRepData} {σ Pl rInProof_4 : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl]
    [DecidableEq Pl] (e : InjectiveElimCondition Pl rInProof_4 σ) {q : σ → ℕ} [∀ α, NeZero (q α)] {st : σ → ℕ → ℝ → ℝ≥0}
    (ζ : ∀ α, NeZeroFamZModCellData w sc (q α) (st α)) (hζ : ∀ α, ResidueFamilyEstimates.NeZeroSubmoduleZModData (ζ α)) (v : ℤ) (hT : ResidueFamilyEstimates.TendstoNhdsCondition sc)
    (hM : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) :
    CoeffCondition_3 (e.famBox_2 v (FamImpl.productSubmodules fun α => (ζ α).toFamImpl))
      (sc.G * Fintype.card σ + 60 * Real.sqrt (Fintype.card σ) * Real.log sc.T + 1) ((Fintype.card σ + 3) / sc.T) := by
  intro X hX
  have hX' : IsUniformLocal fun o => e.mvPolynomialDvdAeval v (X o) := comapGt (e.submoduleCondition_3 v) X hX
  have hc : ∀ α, IsUniformLocal fun o => e.mvPolynomialDvdAeval v (X o) α := fun α =>
    ((iffCardSubmoduleIndep (E := fun α o => e.mvPolynomialDvdAeval v (X o) α)).1 hX').1 α
  have hap := fun α => (hζ α).approx _ (hc α)
  choose u hu hd using hap
  obtain ⟨p, hp, hpd⟩ := stepConditionBound (w := w) e v hX.1 hT hM
  have hU : StepCondition (boxSum Finset.univ u) (∑ _α : σ, sc.G) :=
    spanMembership_4 (r := fun x (a : ℝ) => StepCondition x a) (IsRat.aevalIff w.bGt).range (fun _ _ _ _ hx hy => hx.box hy)
      (fun i _ => (hu i).range)
  have hUdImpl : dist (boxSum Finset.univ u) (boxSum Finset.univ fun α => (ζ α).Y fun o => e.mvPolynomialDvdAeval v (X o) α) ≤
      ∑ _α : σ, 1 / sc.T :=
    (distBound_7 _ _ _).trans (Finset.sum_le_sum fun α _ => hd α)
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hU hUdImpl
  refine ⟨ArithmeticProofFramework.RadialMetricAction.box (boxSum Finset.univ u) p, ?_, ?_⟩
  · refine (hU.box hp).mono ?_
    nlinarith [Real.sqrt_nonneg (Fintype.card σ)]
  · show dist _ (ArithmeticProofFramework.RadialMetricAction.box (boxSum Finset.univ fun α => (ζ α).Y fun o => e.mvPolynomialDvdAeval v (X o) α)
      ((1 : ℝ≥0) • entropyFiltration w.A.toGaussianGeometry fun o => e.boxInProof_7 v (X o))) ≤ _
    refine (dist_triangle _ (ArithmeticProofFramework.RadialMetricAction.box (boxSum Finset.univ u)
      ((1 : ℝ≥0) • entropyFiltration w.A.toGaussianGeometry fun o => e.boxInProof_7 v (X o))) _).trans ?_
    have h1 := ArithmeticProofFramework.Ultralimits.distBound_182 (boxSum Finset.univ u) p
      ((1 : ℝ≥0) • entropyFiltration w.A.toGaussianGeometry fun o => e.boxInProof_7 v (X o))
    have h2 := ArithmeticProofFramework.Ultralimits.distBound_182 ((1 : ℝ≥0) • entropyFiltration w.A.toGaussianGeometry fun o => e.boxInProof_7 v (X o))
      (boxSum Finset.univ u) (boxSum Finset.univ fun α => (ζ α).Y fun o => e.mvPolynomialDvdAeval v (X o) α)
    rw [ArithmeticProofFramework.RadialMetricAction.boxMidIdentityEq _ (boxSum Finset.univ u), ArithmeticProofFramework.RadialMetricAction.boxMidIdentityEq _ (boxSum Finset.univ _)] at h2
    have hLtOfLtOfLeIdentity : 0 < sc.T := lt_of_lt_of_le (by positivity) hT.1
    have : (Fintype.card σ : ℝ) * (1 / sc.T) + 1 / sc.T ≤ (Fintype.card σ + 3) / sc.T := by
      have he : (Fintype.card σ : ℝ) * (1 / sc.T) + 1 / sc.T = (Fintype.card σ + 1) / sc.T := by ring
      rw [he]
      exact div_le_div_of_nonneg_right (by linarith) hLtOfLtOfLeIdentity.le
    linarith

end ArtinLSeries.BoxShearEstimates
