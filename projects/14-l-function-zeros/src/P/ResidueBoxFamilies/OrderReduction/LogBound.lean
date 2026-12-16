module
public import P.ResidueBoxFamilies.OrderReduction.BoxNatCastZmodVal
public import P.ResidueBoxFamilies.OrderReduction.ElimBoundHRData
public import P.ResidueBoxFamilies.RampProfiles.FamZMod
public import P.GaloisPrimeEstimates.DigitExpansions.SpanIdentity
public import P.ResidueBoxFamilies.FamilyClosenessBounds.ProductSubmodules
public import P.ResidueBoxFamilies.ProductApproximation.HUSqrtNonneg

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.MeanFixTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations ArtinLSeries.BoxShearEstimates

theorem logBound_663 {S₁ : ℝ} (h : 10 ^ 9 ≤ S₁) : 20 ≤ Real.log S₁ := by
  have he : Real.exp 20 < 10 ^ 9 := by
    have h1 := Real.exp_one_lt_d9
    have h0 := Real.exp_pos 1
    calc Real.exp 20 = Real.exp 1 ^ 20 := by rw [← Real.exp_nat_mul]; norm_num
      _ < 2.7182818286 ^ 20 := by gcongr
      _ ≤ 10 ^ 9 := by norm_num
  rw [Real.le_log_iff_exp_le (by linarith)]
  linarith

theorem sqrtLeLog {S₁ δ θ u : ℝ} (hS₁ : 10 ^ 9 ≤ S₁) (hδ : 1 / S₁ ≤ δ) (hValuePos_26 : 0 ≤ θ)
    (hδ1 : δ ≤ 1) (hθ : θ ≤ 1) (hu : 1 ≤ u) (hs : Real.sqrt 2 * u ≤ S₁) :
    200 * (θ + 2) * (Real.sqrt 2 * u) * (1 + Real.log (Real.sqrt 2 * u / δ)) + 20 ≤ 2000 * u * Real.log S₁ := by
  have hL := logBound_663 hS₁
  have hS0 : 0 < S₁ := by linarith
  have hValueNonneg : 0 < δ := lt_of_lt_of_le (by positivity) hδ
  have hr2Impl : Real.sqrt 2 ≤ 1.415 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hr1 : 1 ≤ Real.sqrt 2 := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  have hsuImpl : 0 < Real.sqrt 2 * u := by positivity
  have hSd : 1 ≤ S₁ * δ := by rw [div_le_iff₀ hS0] at hδ; linarith
  have differentiableOnEqExp : Real.log (Real.sqrt 2 * u / δ) ≤ 2 * Real.log S₁ := by
    have h1 : Real.sqrt 2 * u / δ ≤ S₁ * S₁ := by
      rw [div_le_iff₀ hValueNonneg]
      nlinarith
    calc Real.log (Real.sqrt 2 * u / δ) ≤ Real.log (S₁ * S₁) := Real.log_le_log (by positivity) h1
      _ = 2 * Real.log S₁ := by rw [Real.log_mul hS0.ne' hS0.ne']; ring
  have hB : 1 + Real.log (Real.sqrt 2 * u / δ) ≤ 2.05 * Real.log S₁ := by linarith
  have hA : 0 ≤ 1 + Real.log (Real.sqrt 2 * u / δ) := by
    have h1 : 1 ≤ Real.sqrt 2 * u / δ := by
      rw [le_div_iff₀ hValueNonneg]; nlinarith
    have := Real.log_nonneg h1; linarith
  have hC : 200 * (θ + 2) * (Real.sqrt 2 * u) ≤ 600 * 1.415 * u := by nlinarith
  have hC0Impl : 0 ≤ 200 * (θ + 2) * (Real.sqrt 2 * u) := by positivity
  calc 200 * (θ + 2) * (Real.sqrt 2 * u) * (1 + Real.log (Real.sqrt 2 * u / δ)) + 20
      ≤ 600 * 1.415 * u * (2.05 * Real.log S₁) + 20 := by gcongr
    _ ≤ 2000 * u * Real.log S₁ := by nlinarith

theorem rationalPointFamZMod_5 {w : ZeroFreeHalfPlane.PairMemDomUpperData} {σ : Type} [Fintype σ] [DecidableEq σ] [Nonempty σ]
    {q q' : σ → ℕ} [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)] {S S₁ realInProof_39 z R D o : ℝ} {θ : ℝ≥0}
    (hr : ElimBoundHRData S S₁ realInProof_39) (hθ : θ ≤ 1) (hz : 1 ≤ z) (hq : ∀ α, Real.log (q α) ≤ z)
    (hq' : ∀ α, (q' α : ℝ) ≤ q α) (cardInProof_128 : (Fintype.card σ : ℝ) * z ≤ S₁)
    (hR : R + 2000 * Real.sqrt (Fintype.card σ * z) * Real.log S₁ ≤ S₁) (hD : D ≤ S / 10 ^ 10)
    {y : FamImpl w (∀ α, ZMod (q α))} (h : RationalPointInProof y R D o) :
    RationalPointInProof (ResidueFamilyEstimates.famZMod_8 θ q' y) (R + 2000 * Real.sqrt (Fintype.card σ * z) * Real.log S₁)
      (D + 20 * S₁ ^ 6 * Real.log S) (o + 30 * realInProof_39) := by
  have hS₁ := hr.hPowBound_6
  have hS0 : 0 < S₁ := by linarith
  have hValueNonneg : 0 < realInProof_39 := lt_of_lt_of_le (by positivity) hr.hLe_9
  have hM : (1 : ℝ) ≤ Fintype.card σ := by exact_mod_cast Fintype.card_pos
  set u := Real.sqrt (Fintype.card σ * z) with starProjectionInProof
  have hCardEqOneLeMulOfOneLeOfOneLe_3 : 1 ≤ (Fintype.card σ : ℝ) * z := by nlinarith
  have hu1 : 1 ≤ u := by rw [starProjectionInProof, Real.le_sqrt (by norm_num) (by positivity)]; linarith
  have hu2 : u ^ 2 = Fintype.card σ * z := Real.sq_sqrt (by positivity)
  have hr2Impl : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hr1 : 1 ≤ Real.sqrt 2 := by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  have hs1 : 1 ≤ Real.sqrt 2 * u := by nlinarith
  have hsS : Real.sqrt 2 * u ≤ S₁ := by
    have h2 : (Real.sqrt 2 * u) ^ 2 ≤ S₁ ^ 2 := by
      rw [mul_pow, hr2Impl, hu2]; nlinarith
    nlinarith [h2]
  have hCastPosIdentity : ∀ α, (0 : ℝ) < q α := fun α => by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (q α))
  have hPosOfNeZeroIdentity_2 : ∀ α, (0 : ℝ) < q' α := fun α => by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (q' α))
  have hH : Real.log ((∏ α, (q α : ℝ)) * ∏ α, (q' α : ℝ)) ≤ (Real.sqrt 2 * u) ^ 2 := by
    rw [Real.log_mul (Finset.prod_ne_zero_iff.2 fun α _ => (hCastPosIdentity α).ne')
      (Finset.prod_ne_zero_iff.2 fun α _ => (hPosOfNeZeroIdentity_2 α).ne'),
      Real.log_prod (fun α _ => (hCastPosIdentity α).ne'), Real.log_prod (fun α _ => (hPosOfNeZeroIdentity_2 α).ne'),
      mul_pow, hr2Impl, hu2]
    have h1 : ∑ α, Real.log (q α) ≤ Fintype.card σ * z := by
      calc ∑ α, Real.log (q α) ≤ ∑ _α : σ, z := Finset.sum_le_sum fun α _ => hq α
        _ = Fintype.card σ * z := by simp
    have h2 : ∑ α, Real.log (q' α) ≤ Fintype.card σ * z := by
      calc ∑ α, Real.log (q' α) ≤ ∑ _α : σ, z :=
            Finset.sum_le_sum fun α _ => (Real.log_le_log (hPosOfNeZeroIdentity_2 α) (hq' α)).trans (hq α)
        _ = Fintype.card σ * z := by simp
    linarith
  have hToNNRealEqNNReal : (θ : ℝ) ≤ 1 := by exact_mod_cast hθ
  have hValuePos_26 : (0 : ℝ) ≤ θ := θ.coe_nonneg
  have hMvPolynomialEqK := sqrtLeLog hS₁ hr.hLe_9 hValuePos_26 hr.hOneBound hToNNRealEqNNReal hu1 hsS
  have hL := logBound_663 hS₁
  have hpos : 0 ≤ 2000 * u * Real.log S₁ := by positivity
  have hSBound_3 := hr.hPowLeS
  have h1 := ResidueFamilyEstimates.rationalPointFamZMod_2 (q' := q') hr θ (by linarith) hs1 hsS hH (by linarith) (by linarith)
    (by linarith) h
  unfold ResidueFamilyEstimates.famZMod_8
  refine rationalPoint (rationalPointComapSubmodule _ h1) (by linarith) le_rfl ?_
  nlinarith


theorem minMinLeMinRight_2 {σ : Type} {P : σ → MatrixInProof} {m : ℕ} {k₀ k₁ : ℤ} (θ : ℝ≥0)
    (hP : ∀ α, (P α).SubringLamCondition m k₀ k₁) (α : σ) : (matrixInProof_131 θ P α).SubringLamCondition m k₀ k₁ := by
  obtain ⟨h1, h2, h3, h4⟩ := hP α
  refine ⟨fun k a b hab => ?_, fun i k => ?_, fun i k hi => ?_, fun i k hNeInProof => ?_⟩
  · show min (P α b k) θ ≤ min (P α a k) θ
    exact min_le_min_right θ (h1 k hab)
  · show min (P α i k) θ ≤ 1
    exact (min_le_left _ _).trans (h2 i k)
  · show min (P α i k) θ = 0
    rw [h3 i k hi]
    exact min_eq_left bot_le
  · refine h4 i k fun h0 => hNeInProof ?_
    show min (P α i k) θ = 0
    rw [h0]
    exact min_eq_left bot_le

theorem ofApplyEqMin_3 {σ : Type} (θ : ℝ≥0) (P : σ → MatrixInProof) (h η : ℝ) (α : σ) :
    (matrixInProof_131 θ P α).of_applyInProof h η = fun j μ => min ((P α).of_applyInProof h η j μ) θ := by
  funext j μ
  simp only [MatrixInProof.of_applyInProof, matrixInProof_131]
  split_ifs <;> simp

theorem ofApplyIdentity_14 {σ : Type} (θ : ℝ≥0) (P : σ → MatrixInProof) (h η : ℝ) (α : σ) :
    (matrixInProof_194 θ P α).of_applyInProof h η = fun j μ => (P α).of_applyInProof h η j μ - θ := by
  funext j μ
  simp only [MatrixInProof.of_applyInProof, matrixInProof_194]
  split_ifs <;> simp

theorem unfoldRpowLeRpowOfExponentLeLe_3 {sc : UltrafilterTendstoAtTopRepData} (hT : 1 ≤ sc.T) : ResidueFamilyEstimates.artinLSeries_4 sc ≤ o₁ sc := by
  unfold ResidueFamilyEstimates.artinLSeries_4 o₁ ResidueFamilyEstimates.oneInProof
  exact Real.rpow_le_rpow_of_exponent_le hT (by norm_num)


theorem comapSubmoduleGtZMod_2 {w : ZeroFreeHalfPlane.PairMemDomUpperData} {σ : Type} [Fintype σ] [DecidableEq σ] {q q' : σ → ℕ}
    [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)] (F : ∀ x : σ ⊕ σ, FamImpl w (ZMod (Sum.elim q q' x))) :
    CondSuccCondition (comapSubmodule (Equiv.sumPiEquivProdPi fun x => ZMod (Sum.elim q q' x)) (ResidueGeometry.uniqueApplySymmApply _)
        (FamImpl.box (FamImpl.productSubmodules fun α => F (Sum.inl α)) (FamImpl.productSubmodules fun α => F (Sum.inr α)))) (FamImpl.productSubmodules F) 0 := by
  intro X hX
  obtain ⟨hXLeExp, hI⟩ := (iffCardSubmoduleIndep (E := fun x o => X o x)).1 hX
  obtain ⟨K, hK, hmem, -⟩ := matrixConditionMembership (W := w.A.toGaussianGeometry) hI
    (x := fun x => (F x).Y fun o => X o x) fun x =>
      ⟨matrixCondition_2 ((F x).mean _ (hXLeExp x)), (F x).fix _ (hXLeExp x)⟩
  have heq : (comapSubmodule (Equiv.sumPiEquivProdPi fun x => ZMod (Sum.elim q q' x)) (ResidueGeometry.uniqueApplySymmApply _)
      (FamImpl.box (FamImpl.productSubmodules fun α => F (Sum.inl α)) (FamImpl.productSubmodules fun α => F (Sum.inr α)))).Y X = (FamImpl.productSubmodules F).Y X := by
    show _ = boxSum Finset.univ (fun x => (F x).Y fun o => X o x)
    rw [spanIdentity_30 hK hmem]
    rfl
  rw [heq, dist_self]

theorem artinLSeriesEq_18 {w : ZeroFreeHalfPlane.PairMemDomUpperData} {sc : UltrafilterTendstoAtTopRepData} {q : ℕ} [NeZero q] {a b : ℕ → ℝ → ℝ≥0} (e : a = b)
    (ζ : NeZeroFamZModCellData w sc q a) (hζ : ResidueFamilyEstimates.NeZeroSubmoduleZModData ζ) : ResidueFamilyEstimates.NeZeroSubmoduleZModData (e ▸ ζ) ∧ (e ▸ ζ).toFamImpl = ζ.toFamImpl := by
  subst e; exact ⟨hζ, rfl⟩

theorem artinLSeries_67 {w : ZeroFreeHalfPlane.PairMemDomUpperData} {sc : UltrafilterTendstoAtTopRepData} {Q : ℕ} [NeZero Q] {a b : ℕ → ℝ → ℝ≥0} (e : a = b)
    (h : Nonempty (w.AtTopMeasureCondition sc Q a)) : Nonempty (w.AtTopMeasureCondition sc Q b) := by
  subst e; exact h

theorem matrixGtMin {P P' : MatrixInProof} {m : ℕ} {k₀ k₁ : ℤ} (hP : P.SubringLamCondition m k₀ k₁) (hP' : P'.SubringLamCondition m k₀ k₁) :
    MatrixInProof.SubringLamCondition (fun j k => (1 / 2 : ℝ≥0) * (P j k + P' j k)) m k₀ k₁ := by
  obtain ⟨h1, h2, h3, h4⟩ := hP
  obtain ⟨h1Impl, h2', h3Impl, h4Impl⟩ := hP'
  refine ⟨fun k a b hab => ?_, fun i k => ?_, fun i k hi => ?_, fun i k hNeInProof => ?_⟩
  · have := add_le_add (h1 k hab) (h1Impl k hab)
    show (1 / 2 : ℝ≥0) * (P b k + P' b k) ≤ (1 / 2 : ℝ≥0) * (P a k + P' a k)
    gcongr
  · have := add_le_add (h2 i k) (h2' i k)
    calc (1 / 2 : ℝ≥0) * (P i k + P' i k) ≤ (1 / 2 : ℝ≥0) * (1 + 1) := by gcongr
      _ = 1 := by norm_num
  · simp [h3 i k hi, h3Impl i k hi]
  · by_cases h0 : P i k = 0
    · refine h4Impl i k fun h0Impl => hNeInProof ?_
      simp [h0, h0Impl]
    · exact h4 i k h0

theorem matrixEqOfApply (P P' : MatrixInProof) (h η : ℝ) :
    MatrixInProof.of_applyInProof (fun j k => (1 / 2 : ℝ≥0) * (P j k + P' j k)) h η = (1 / 2 : ℝ≥0) • (P.of_applyInProof h η + P'.of_applyInProof h η) := by
  funext j μ
  simp only [MatrixInProof.of_applyInProof, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
  split_ifs <;> simp

theorem existsEqAddOfLeIterateAddApplySubset {w : ZeroFreeHalfPlane.PairMemDomUpperData} {Γ : Type} [Fintype Γ] {y y' : FamImpl w Γ} {e e' : ℝ} (h : CondSuccCondition y y' e)
    (he : e ≤ e') : CondSuccCondition y y' e' := fun X hX => (h X hX).trans he

theorem valuationStrictBound_3 {w : ZeroFreeHalfPlane.PairMemDomUpperData} {Γ : Type} [Fintype Γ] {y y' y'' : FamImpl w Γ} {e e' : ℝ}
    (h : CondSuccCondition y y' e) (h' : CondSuccCondition y' y'' e') : CondSuccCondition y y'' (e + e') := fun X hX =>
  (dist_triangle _ _ _).trans (add_le_add (h X hX) (h' X hX))


theorem oneLeExp_5 {x : ℝ} (hx : 0 ≤ x) :
    ∃ N : ℕ, 1 ≤ N ∧ Real.exp x ≤ N ∧ Real.log N ≤ x + 1 := by
  refine ⟨⌈Real.exp x⌉₊, ?_, Nat.le_ceil _, ?_⟩
  · exact Nat.one_le_iff_ne_zero.2 (Nat.ceil_pos.2 (Real.exp_pos x)).ne'
  · have h1 : (⌈Real.exp x⌉₊ : ℝ) < Real.exp x + 1 := Nat.ceil_lt_add_one (Real.exp_pos x).le
    have h2 : 1 ≤ Real.exp x := Real.one_le_exp hx
    have h3 : 2 ≤ Real.exp 1 := by have := Real.add_one_le_exp (1 : ℝ); linarith
    have h4 : Real.exp x + 1 ≤ Real.exp (x + 1) := by
      rw [Real.exp_add]; nlinarith
    have hpos : (0 : ℝ) < ⌈Real.exp x⌉₊ := by
      exact_mod_cast Nat.ceil_pos.2 (Real.exp_pos x)
    calc Real.log ⌈Real.exp x⌉₊ ≤ Real.log (Real.exp (x + 1)) := Real.log_le_log hpos (by linarith)
      _ = x + 1 := Real.log_exp _

theorem logBound_591 {σ : Type} {q : σ → ℕ} [∀ α, NeZero (q α)] {T lo U : ℝ}
    (hT : (10 : ℝ) ^ 5000 ≤ T) (hLogLeU : ∀ α, Real.log (q α) + 30 * Real.log T ≤ U)
    (hlo : lo + 30 * Real.log T ≤ U) :
    ∃ Q Q₂ : σ → ℕ, (∀ α, 1 ≤ Q α) ∧ (∀ α, 1 ≤ Q₂ α) ∧
      (∀ α, (q α : ℝ) * T ^ 10 ≤ Q α) ∧ (∀ α, (Q α : ℝ) * T ^ 10 ≤ Q₂ α) ∧
      (∀ α, lo ≤ Real.log (Q α) ∧ Real.log (Q α) ≤ U + 30 * Real.log T) ∧
      (∀ α, lo ≤ Real.log (Q₂ α) ∧ Real.log (Q₂ α) ≤ U + 30 * Real.log T) := by
  have hT0Impl : 0 < T := lt_of_lt_of_le (by positivity) hT
  have hL : 1 ≤ Real.log T := by
    rw [Real.le_log_iff_exp_le hT0Impl]
    have := Real.exp_one_lt_d9
    have h10Impl : (10 : ℝ) ≤ 10 ^ 5000 := le_self_pow₀ (by norm_num) (by norm_num)
    exact le_trans (le_trans this.le (by norm_num)) (le_trans h10Impl hT)
  have hExpBound_10 : T ^ 10 = Real.exp (10 * Real.log T) := by
    rw [show (10 : ℝ) * Real.log T = Real.log (T ^ 10) by rw [Real.log_pow]; norm_num,
      Real.exp_log (by positivity)]
  have hq0Impl : ∀ α, 0 ≤ Real.log (q α) := fun α =>
    Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne (q α)))
  have hCastPosIdentity : ∀ α, (0 : ℝ) < q α := fun α => Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne (q α)))
  set x : σ → ℝ := fun α => max lo (Real.log (q α) + 10 * Real.log T) with hx
  have hx0 : ∀ α, 0 ≤ x α := fun α => le_max_of_le_right (by linarith [hq0Impl α])
  choose Q hQ1Impl hQe hQl using fun α => oneLeExp_5 (hx0 α)
  choose Q₂ hOneLeIffNeZeroIdentity_8 hToBlocksIdentity_3 hCoefficientNorm_3 using fun α => oneLeExp_5 (x := x α + 1 + 10 * Real.log T) (by linarith [hx0 α])
  have hQPos : ∀ α, (0 : ℝ) < Q α := fun α => by exact_mod_cast hQ1Impl α
  have hPosOfNeZeroIdentity_4 : ∀ α, (0 : ℝ) < Q₂ α := fun α => by exact_mod_cast hOneLeIffNeZeroIdentity_8 α
  have hxl : ∀ α, lo ≤ x α := fun α => le_max_left _ _
  have hxu : ∀ α, x α + 2 + 10 * Real.log T ≤ U + 30 * Real.log T := fun α => by
    have h1 : x α ≤ U + 20 * Real.log T - 2 := max_le (by linarith) (by linarith [hLogLeU α])
    linarith
  refine ⟨Q, Q₂, hQ1Impl, hOneLeIffNeZeroIdentity_8, fun α => ?_, fun α => ?_, fun α => ⟨?_, ?_⟩, fun α => ⟨?_, ?_⟩⟩
  · calc (q α : ℝ) * T ^ 10 = Real.exp (Real.log (q α) + 10 * Real.log T) := by
          rw [Real.exp_add, Real.exp_log (hCastPosIdentity α), hExpBound_10]
      _ ≤ Real.exp (x α) := Real.exp_le_exp.2 (le_max_right _ _)
      _ ≤ Q α := hQe α
  · have h1 : (Q α : ℝ) ≤ Real.exp (x α + 1) := by
      rw [← Real.exp_log (hQPos α)]; exact Real.exp_le_exp.2 (hQl α)
    calc (Q α : ℝ) * T ^ 10 ≤ Real.exp (x α + 1) * Real.exp (10 * Real.log T) := by
          rw [hExpBound_10]; exact mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
      _ = Real.exp (x α + 1 + 10 * Real.log T) := by rw [← Real.exp_add]
      _ ≤ Q₂ α := hToBlocksIdentity_3 α
  · rw [Real.le_log_iff_exp_le (hQPos α)]
    exact (Real.exp_le_exp.2 (hxl α)).trans (hQe α)
  · linarith [hQl α, hxu α]
  · rw [Real.le_log_iff_exp_le (hPosOfNeZeroIdentity_4 α)]
    exact (Real.exp_le_exp.2 (by linarith [hxl α])).trans (hToBlocksIdentity_3 α)
  · linarith [hCoefficientNorm_3 α, hxu α]

end ArtinLSeries.MeanFixTheory
