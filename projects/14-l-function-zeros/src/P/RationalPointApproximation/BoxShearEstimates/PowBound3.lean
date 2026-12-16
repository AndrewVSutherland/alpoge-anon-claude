module

public import P.BoxTileEstimates.TiledBoxFamilies.SubmoduleZMod2
public import P.ResidueConePoints.PrimewiseSpans.SrcCompatAevalIffTgtData
public import P.RationalPointApproximation.BoxShearEstimates.AddBound
public import P.RationalPointApproximation.BoxShearEstimates.SubmoduleBound
public import P.GaloisPrimeEstimates.ScaleParameters.NegLeNegTransLt2
public import P.GaloisPrimeEstimates.DigitExpansions.IsRatLeDist
public import P.ResidueGeometry.UnipotentAveraging.DistBound
public import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.LowStepFtopDataMono
public import P.Framework.PointHyperplaneModels.ModelAxioms.DistLeMeasure
public import P.GaussianGeometryEstimates.BoundedFiltrationIntegrals.IsRat

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.BoxTileEstimates.TsubTsubLeInvRpowTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.BoxShearEstimates ArtinLSeries.FamilyOperations

private theorem unfoldMeasureRealMonoLe_7 {A B : MixedSampleSpace → Prop} (h : ∀ ω, A ω → B ω) : eventProbability A ≤ eventProbability B := by
  unfold eventProbability
  exact measureReal_mono (fun ω hω => h ω hω)

private theorem addBound_71 (A B : MixedSampleSpace → Prop) : eventProbability (fun ω => A ω ∨ B ω) ≤ eventProbability A + eventProbability B := by
  unfold eventProbability
  exact measureReal_union_le _ _

private theorem evalAddMonoidHomZModGt_2 {τ : Type} [Fintype τ] [DecidableEq τ] {q : τ → ℕ} [∀ α, NeZero (q α)]
    {Z : MixedSampleSpace → ∀ α, ZMod (q α)} (hZImpl : IsUniformLocal Z) (α : τ) : IsUniformLocal fun o => Z o α := by
  have hb : SubmoduleCondition_3 (Pi.evalAddMonoidHom (fun β => ZMod (q β)) α) :=
    cardEqFintypeCardCardSubtype _ (fun y => ⟨Function.update 0 α y, by simp⟩)
  exact hZImpl.comp hb

private theorem cardBound_134 {n : ℕ} [NeZero n] {P : ZMod n → Prop} (s : Finset ℕ)
    (h : ∀ y, P y → y.val ∈ s) : ContinuousDifferentiableCondition.degreeOfEqMinpoly P ≤ (s.card : ℝ) / n := by
  classical
  unfold ContinuousDifferentiableCondition.degreeOfEqMinpoly
  rw [ZMod.card]
  have hn : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  apply div_le_div_of_nonneg_right _ hn.le
  exact_mod_cast Finset.card_le_card_of_injOn (fun y : ZMod n => y.val)
    (fun y hy => h y (Finset.mem_filter.mp hy).2)
    (fun y _ z _ hyz => ZMod.val_injective n hyz)

private theorem powBoundInProof_466 {T M : ℝ} (hT : 100 ≤ T) (hM : T ≤ M) :
    toFunToLex (2 * (3 * (M ^ 4)⁻¹)) T ≤ M⁻¹ / 2 := by
  have hM0Impl : 0 < M := by linarith
  unfold toFunToLex
  have r : (2 * (3 * (M ^ 4)⁻¹)) ^ ((3 : ℝ) / 4) ≤ 6 * (M ^ 3)⁻¹ := by
    rw [show 2 * (3 * (M ^ 4)⁻¹) = 6 * (M ^ 4)⁻¹ by ring, Real.mul_rpow (by norm_num) (by positivity)]
    have e1 : (6 : ℝ) ^ ((3 : ℝ) / 4) ≤ 6 := by
      calc (6 : ℝ) ^ ((3 : ℝ) / 4) ≤ 6 ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = 6 := Real.rpow_one 6
    have e2 : ((M ^ 4)⁻¹) ^ ((3 : ℝ) / 4) = (M ^ 3)⁻¹ := by
      rw [Real.inv_rpow (by positivity), ← Real.rpow_natCast M 4, ← Real.rpow_mul hM0Impl.le]
      norm_num
    rw [e2]; exact mul_le_mul_of_nonneg_right e1 (by positivity)
  rw [Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  have e3Impl : 2 * (3 * (M ^ 4)⁻¹) * T ≤ 6 * (M ^ 3)⁻¹ := by
    have h1 : 2 * (3 * (M ^ 4)⁻¹) * T = 6 * (M ^ 3)⁻¹ * (T / M) := by field_simp; ring
    have h2 : T / M ≤ 1 := by rw [div_le_one hM0Impl]; exact hM
    rw [h1]
    have h3 : 0 ≤ 6 * (M ^ 3)⁻¹ := by positivity
    nlinarith
  have e4 : (M⁻¹ / 2) ^ 2 = (M ^ 3)⁻¹ * (M / 4) := by field_simp; ring
  rw [e4]
  have h3 : 0 < (M ^ 3)⁻¹ := by positivity
  have h4 := mul_le_mul_of_nonneg_left (show (24 : ℝ) ≤ M / 4 by linarith) h3.le
  nlinarith

private theorem inlSymmApplyApplyEq {σ : Type} [Fintype σ] [DecidableEq σ] (e : InjectiveElimCondition Unit Empty σ) {Q : σ → ℕ}
    (u : ℤ) (X : Box Q) : e.mvPolynomialDvdAeval u X (e.lo ()) = X (e.lo ()) := by
  have hslImpl : e.symm (e.lo ()) = Sum.inl ((), 1) := e.symm_apply_apply _
  simp [InjectiveElimCondition.mvPolynomialDvdAeval, InjectiveElimCondition.boxInProof_10, hslImpl]

private theorem addBound_118 {σ : Type} [Fintype σ] [DecidableEq σ] (e : InjectiveElimCondition Unit Empty σ) {Q : σ → ℕ}
    [∀ α, NeZero (Q α)] {u : ℤ} {H K : ℝ} (hK : 0 < K) (hu : (|u| : ℝ) ≤ H)
    (hQ : H * K * Q (e.lo ()) ≤ Q (e.up ())) {B : MixedSampleSpace → Box Q} (hB : IsUniformLocal B) :
    eventProbability (fun o => ((e.mvPolynomialDvdAeval u (B o) (e.up ())).val : ℤ) ≠
      ((B o (e.up ())).val : ℤ) + u * ((B o (e.lo ())).val : ℤ)) ≤ K⁻¹ := by
  classical
  have hYLePow : IsUniformLocal fun o => B o (e.up ()) := evalAddMonoidHomZModGt_2 hB _
  have hLogBound_46 : (0 : ℝ) < Q (e.up ()) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
  have hm : ((u.natAbs : ℕ) : ℝ) ≤ H := by rw [Nat.cast_natAbs]; exact_mod_cast hu
  have hfin : ((u.natAbs * Q (e.lo ()) : ℕ) : ℝ) / (Q (e.up ()) : ℕ) ≤ K⁻¹ := by
    push_cast
    have hmainImpl : (u.natAbs : ℝ) * Q (e.lo ()) * K ≤ Q (e.up ()) := by
      calc (u.natAbs : ℝ) * Q (e.lo ()) * K ≤ H * Q (e.lo ()) * K := by gcongr
        _ = H * K * Q (e.lo ()) := by ring
        _ ≤ Q (e.up ()) := hQ
    rw [div_le_iff₀ hLogBound_46]
    have := mul_le_mul_of_nonneg_right hmainImpl (inv_nonneg.mpr hK.le)
    rw [mul_assoc, mul_inv_cancel₀ hK.ne', mul_one] at this
    nlinarith
  rcases le_or_gt 0 u with h0 | h0
  · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le h0
    have key : ∀ Z : Box Q, ¬ (Q (e.up ()) ≤ (Z (e.up ())).val + m * Q (e.lo ())) →
        ((e.mvPolynomialDvdAeval (m : ℤ) Z (e.up ())).val : ℤ) = ((Z (e.up ())).val : ℤ) + (m : ℤ) * ((Z (e.lo ())).val : ℤ) := by
      intro Z hZImpl
      rw [not_le] at hZImpl
      have hxl : (Z (e.lo ())).val < Q (e.lo ()) := ZMod.val_lt _
      have hmxImpl : m * (Z (e.lo ())).val ≤ m * Q (e.lo ()) := Nat.mul_le_mul_left _ hxl.le
      have hlt : (Z (e.up ())).val + m * (Z (e.lo ())).val < Q (e.up ()) := by linarith
      rw [e.zModIdentity_23]
      have hc : Z (e.up ()) + ((((m : ℤ) * ((Z (e.lo ())).val : ℤ) : ℤ)) : ZMod (Q (e.up ()))) =
          (((((Z (e.up ())).val + m * (Z (e.lo ())).val : ℕ) : ℤ)) : ZMod (Q (e.up ()))) := by
        push_cast; simp
      rw [hc, ZMod.val_intCast, Int.emod_eq_of_lt (by positivity) (by exact_mod_cast hlt)]
      push_cast; ring
    calc _ ≤ eventProbability (fun o => Q (e.up ()) ≤ (B o (e.up ())).val + m * Q (e.lo ())) :=
          unfoldMeasureRealMonoLe_7 (fun o h => by by_contra h'; exact h (key _ h'))
      _ = ContinuousDifferentiableCondition.degreeOfEqMinpoly (fun y : ZMod (Q (e.up ())) => Q (e.up ()) ≤ y.val + m * Q (e.lo ())) :=
          ExportDependsOnTheory.filterIdentityUnivGt hYLePow (fun y => Q (e.up ()) ≤ y.val + m * Q (e.lo ()))
      _ ≤ ((Finset.Ico (Q (e.up ()) - m * Q (e.lo ())) (Q (e.up ()))).card : ℝ) / (Q (e.up ()) : ℕ) :=
          cardBound_134 _ (fun y hy => Finset.mem_Ico.mpr ⟨Nat.sub_le_iff_le_add.mpr hy, ZMod.val_lt y⟩)
      _ ≤ ((Int.natAbs (m : ℤ) * Q (e.lo ()) : ℕ) : ℝ) / (Q (e.up ()) : ℕ) := by
          rw [Nat.card_Ico, Int.natAbs_natCast]
          gcongr
          exact tsub_tsub_le
      _ ≤ K⁻¹ := hfin
  · obtain ⟨m, hm'⟩ : ∃ m : ℕ, u = -(m : ℤ) := ⟨u.natAbs, by omega⟩
    have key : ∀ Z : Box Q, ¬ ((Z (e.up ())).val < m * Q (e.lo ())) →
        ((e.mvPolynomialDvdAeval u Z (e.up ())).val : ℤ) = ((Z (e.up ())).val : ℤ) + u * ((Z (e.lo ())).val : ℤ) := by
      intro Z hZImpl
      rw [not_lt] at hZImpl
      have hxl : (Z (e.lo ())).val < Q (e.lo ()) := ZMod.val_lt _
      have hmxImpl : m * (Z (e.lo ())).val ≤ m * Q (e.lo ()) := Nat.mul_le_mul_left _ hxl.le
      have hyqImpl : (Z (e.up ())).val < Q (e.up ()) := ZMod.val_lt _
      rw [e.zModIdentity_23]
      have hc : Z (e.up ()) + (((u * ((Z (e.lo ())).val : ℤ) : ℤ)) : ZMod (Q (e.up ()))) =
          (((((Z (e.up ())).val : ℤ) + u * ((Z (e.lo ())).val : ℤ) : ℤ)) : ZMod (Q (e.up ()))) := by
        push_cast; simp
      have hlo : (0 : ℤ) ≤ ((Z (e.up ())).val : ℤ) + u * ((Z (e.lo ())).val : ℤ) := by
        rw [hm']
        have : ((m * (Z (e.lo ())).val : ℕ) : ℤ) ≤ ((Z (e.up ())).val : ℤ) := by exact_mod_cast hmxImpl.trans hZImpl
        push_cast at this
        linarith
      have hhi : ((Z (e.up ())).val : ℤ) + u * ((Z (e.lo ())).val : ℤ) < (Q (e.up ()) : ℤ) := by
        rw [hm']
        have : (0 : ℤ) ≤ (m : ℤ) * ((Z (e.lo ())).val : ℤ) := by positivity
        have h2 : ((Z (e.up ())).val : ℤ) < (Q (e.up ()) : ℤ) := by exact_mod_cast hyqImpl
        linarith
      rw [hc, ZMod.val_intCast, Int.emod_eq_of_lt hlo hhi]
    have hmuImpl : Int.natAbs u = m := by rw [hm']; simp
    calc _ ≤ eventProbability (fun o => (B o (e.up ())).val < m * Q (e.lo ())) :=
          unfoldMeasureRealMonoLe_7 (fun o h => by by_contra h'; exact h (key _ h'))
      _ = ContinuousDifferentiableCondition.degreeOfEqMinpoly (fun y : ZMod (Q (e.up ())) => y.val < m * Q (e.lo ())) :=
          ExportDependsOnTheory.filterIdentityUnivGt hYLePow (fun y => y.val < m * Q (e.lo ()))
      _ ≤ ((Finset.range (m * Q (e.lo ()))).card : ℝ) / (Q (e.up ()) : ℕ) :=
          cardBound_134 _ (fun y hy => Finset.mem_range.mpr hy)
      _ ≤ ((Int.natAbs u * Q (e.lo ()) : ℕ) : ℝ) / (Q (e.up ()) : ℕ) := by
          rw [Finset.card_range, hmuImpl]
      _ ≤ K⁻¹ := hfin

open Classical in
theorem powBoundInProof_172 (c₁ : ℕ) : ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ {σ : Type} [Fintype σ] [DecidableEq σ]
    {w : ZeroFreeHalfPlane.PairMemDomUpperData} {sc : UltrafilterTendstoAtTopRepData} (e : InjectiveElimCondition Unit Empty σ)
    {Q : σ → ℕ} [∀ α, NeZero (Q α)] {st : σ → ℕ → ℝ → ℝ≥0} (J : ∀ α, w.AtTopMeasureCondition sc (Q α) (st α)) {u : ℤ} {H : ℝ},
    1 ≤ H → (|u| : ℝ) ≤ H → H * sc.T ^ c * Q (e.lo ()) ≤ Q (e.up ()) → sc.e ≤ (sc.T ^ c)⁻¹ →
    ∀ B : MixedSampleSpace → Box Q, IsUniformLocal B →
      (∀ R₁ D₁ : ℝ, 2 * sc.G + 1 ≤ R₁ → 10 ^ 6 * ((c₁ : ℝ) + 3) * sc.G ^ 2 ≤ D₁ →
        w.IsHomogeneousSubalgebraCondition ((famBox e (fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl) u).Y B) R₁ D₁ (sc.T ^ c₁)⁻¹) ∧
      sc.ω.EvalGtNcardCondition (sc.T ^ c₁)⁻¹ (fun P =>
        ∀ E : σ → MixedSampleSpace → ZMod ((P : ℕ) ^ sc.n), SubmoduleCondition_2 sc.τ E (fun α => lieLeNorm fun o => B o α) →
          dist (w.A.reduceFiltration P ((famBox e (fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl) u).Y B))
              (w.coneImpl P sc.n (st (e.up ())) (fun ω => E (e.up ()) ω + ((u : ℤ) : ZMod ((P : ℕ) ^ sc.n)) *
                E (e.lo ()) ω) ⊞₂ w.coneImpl P sc.n (st (e.lo ())) (E (e.lo ()))) ≤ (sc.T ^ c₁)⁻¹ ∧
            |(w.coneImpl P sc.n (st (e.up ())) (fun ω => E (e.up ()) ω + ((u : ℤ) : ZMod ((P : ℕ) ^ sc.n)) *
                E (e.lo ()) ω) ⊞₂ w.coneImpl P sc.n (st (e.lo ())) (E (e.lo ()))).firstMoment| ≤ (sc.T ^ c₁)⁻¹) := by
  refine ⟨4 * (c₁ + 2), ?_⟩
  intro c hc σ _ _ w sc e Q _ st J u H hH hu hMatrixBound he B hB
  have hT : (100 : ℝ) ≤ sc.T := sc.tEqLeSelfPowLe
  have hT0Impl : 0 < sc.T := by linarith
  have coefficientNormInProof : 1 ≤ sc.T := by linarith
  have hGT : sc.T ≤ sc.G := sc.maxBound; have he0 := sc.valuePos
  set t : ℝ := (sc.T ^ c₁)⁻¹ with ht
  have ht0Impl : 0 < t := by positivity
  set M : ℝ := sc.T ^ (c₁ + 2) with hMdefImpl
  have hM1 : sc.T ≤ M := by rw [hMdefImpl]; exact le_self_pow₀ coefficientNormInProof (by omega)
  have hM0Impl : 0 < M := by linarith
  have isPreconnectedInProof_12 : M ^ 4 ≤ sc.T ^ c := by
    rw [hMdefImpl, ← pow_mul]; exact pow_le_pow_right₀ coefficientNormInProof (by omega)
  have hMaxEqPowLePowRight : 0 < sc.T ^ c := by positivity
  have hOneLeMul_6 : sc.e ≤ (M ^ 4)⁻¹ := he.trans (inv_anti₀ (by positivity) isPreconnectedInProof_12)
  have varsX_2 : (M ^ 4)⁻¹ ≤ M⁻¹ / 100 := by
    rw [inv_le_iff_one_le_mul₀ (by positivity)]
    have h3 : 100 ≤ M ^ 3 := by nlinarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 100) (hT.trans hM1) 3]
    have : M⁻¹ / 100 * M ^ 4 = M ^ 3 / 100 := by field_simp
    rw [this, le_div_iff₀ (by norm_num)]; linarith
  have flipCondition_12 : M⁻¹ ≤ t / 10000 := by
    have h2 : M = sc.T ^ c₁ * sc.T ^ 2 := by rw [hMdefImpl, pow_add]
    have h3 : 10000 ≤ sc.T ^ 2 := by nlinarith
    rw [h2, mul_inv, ht]
    have h4 : (sc.T ^ 2)⁻¹ ≤ 1 / 10000 := by rw [inv_le_comm₀ (by positivity) (by norm_num)]; simpa using h3
    nlinarith [(by positivity : 0 ≤ (sc.T ^ c₁)⁻¹)]
  have hBox_2 : 0 < M⁻¹ := by positivity
  have hLe_54 : sc.τ ≤ sc.e := by
    have h1 : sc.e / sc.T ≤ sc.e := div_le_self he0.le coefficientNormInProof
    have h2 : sc.e / sc.T ≤ 1 := by
      rw [div_le_one hT0Impl]; linarith [sc.addLeLog, (div_le_one hT0Impl).mpr (show (1:ℝ) ≤ sc.T from coefficientNormInProof)]
    have h0 : 0 ≤ sc.e / sc.T := by positivity
    have h3 : (sc.e / sc.T) ^ 4 ≤ sc.e / sc.T := pow_le_of_le_one h0 h2 (by norm_num)
    linarith [sc.hPowBound_2]
  set submoduleExpIdentity_32 : MixedSampleSpace → ZMod (Q (e.up ())) := fun o => e.mvPolynomialDvdAeval u (B o) (e.up ()) with submoduleZMod_159
  set hExpIdentityIdentity : MixedSampleSpace → ZMod (Q (e.lo ())) := fun o => B o (e.lo ()) with neZeroIffExists_8
  have hSU : IsUniformLocal fun o => e.mvPolynomialDvdAeval u (B o) := FamilyOperations.comapGt (e.submoduleCondition_3 u) _ hB
  have hXLeExp : IsUniformLocal submoduleExpIdentity_32 := evalAddMonoidHomZModGt_2 hSU (e.up ())
  have hExpLeMul_4 : IsUniformLocal hExpIdentityIdentity := evalAddMonoidHomZModGt_2 hB (e.lo ())
  have hY : (famBox e (fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl) u).Y B = (J (e.up ())).Y submoduleExpIdentity_32 ⊞₂ (J (e.lo ())).Y hExpIdentityIdentity := by
    have h : (fun o => e.mvPolynomialDvdAeval u (B o) (e.lo ())) = hExpIdentityIdentity := funext fun o => inlSymmApplyApplyEq e u (B o)
    rw [← h]
    exact MeasureTheoryBigOperatorsTheory_2.famIdentity_7 e _ _
  obtain ⟨yx, hyx, hdx⟩ := (J (e.up ())).approx submoduleExpIdentity_32 hXLeExp
  obtain ⟨matrixInProof_43, hyyImpl, hdy⟩ := (J (e.lo ())).approx hExpIdentityIdentity hExpLeMul_4
  set S : ℝ := sc.G * M with hSdef
  have hG1Impl : 1 ≤ sc.G := by linarith
  have hBallMembership_3 : sc.G ≤ S := by rw [hSdef]; nlinarith
  have hSBound_3 : 100 ≤ S := by linarith
  have hS0 : 0 < S := by linarith
  have hΛ : S ^ 10 ≤ sc.ω.Λ := by
    have hMulEqBy_135 : sc.e * M ≤ 1 := by
      have := mul_le_mul_of_nonneg_right (hOneLeMul_6.trans (varsX_2.trans (by linarith)) : sc.e ≤ M⁻¹) hM0Impl.le
      rwa [inv_mul_cancel₀ hM0Impl.ne'] at this
    have h1 : S ≤ sc.G / sc.e := by
      rw [le_div_iff₀ he0, hSdef]; nlinarith
    have logSc : 1 ≤ sc.G / sc.e := hBallMembership_3.trans (h1.trans le_rfl) |>.trans' hG1Impl
    have h2 : S ^ 10 ≤ (sc.G / sc.e) ^ 10 := pow_le_pow_left₀ hS0.le h1 10
    have h3 : (sc.G / sc.e) ^ 10 ≤ (sc.G / sc.e) ^ 20 := pow_le_pow_right₀ logSc (by norm_num)
    linarith [sc.hPowBound]
  have hδ1 : 1 / S ≤ 1 := by rw [div_le_one hS0]; linarith
  have hδ : 1 / S ≤ M⁻¹ / 100 := by
    rw [div_le_iff₀ hS0, hSdef]
    have : M⁻¹ * M = 1 := inv_mul_cancel₀ hM0Impl.ne'
    nlinarith
  obtain ⟨z, hLogLeR_2, hz, hDepGtIdentity⟩ := isRatLeDist w.bGt sc.ω hSBound_3 le_rfl hδ1 hBallMembership_3 hBallMembership_3 hBallMembership_3 hBallMembership_3 hΛ hyx hyyImpl
  have hDistStrictBound : dist z ((J (e.up ())).Y submoduleExpIdentity_32 ⊞₂ (J (e.lo ())).Y hExpIdentityIdentity) ≤ sc.e + sc.e + 1 / S := by
    calc dist z ((J (e.up ())).Y submoduleExpIdentity_32 ⊞₂ (J (e.lo ())).Y hExpIdentityIdentity) ≤
          dist z (yx ⊞₂ matrixInProof_43) + dist (yx ⊞₂ matrixInProof_43) ((J (e.up ())).Y submoduleExpIdentity_32 ⊞₂ (J (e.lo ())).Y hExpIdentityIdentity) := dist_triangle _ _ _
      _ ≤ 1 / S + (dist yx ((J (e.up ())).Y submoduleExpIdentity_32) + dist matrixInProof_43 ((J (e.lo ())).Y hExpIdentityIdentity)) :=
          add_le_add hz (distBound _ _ _ _)
      _ ≤ sc.e + sc.e + 1 / S := by linarith
  refine ⟨fun R₁ D₁ hR₁ hPowBound_73 => ?_, ?_⟩
  · rw [hY]
    refine ⟨z, hLogLeR_2.mono ?_ ?_, ?_⟩
    · linarith
    · have hLogLeS_2 : Real.log sc.G ≤ sc.G := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
      have hLogBound_37 : Real.log sc.T ≤ sc.G := (Real.log_le_sub_one_of_pos hT0Impl).trans (by linarith)
      have hLogBound_40 : Real.log S ≤ ((c₁ : ℝ) + 3) * sc.G := by
        rw [hSdef, Real.log_mul (by linarith) hM0Impl.ne', hMdefImpl, Real.log_pow]
        push_cast
        have h1 : ((c₁ : ℝ) + 2) * Real.log sc.T ≤ ((c₁ : ℝ) + 2) * sc.G :=
          mul_le_mul_of_nonneg_left hLogBound_37 (by positivity)
        linarith
      have hAlgebraMapNeZero : 0 ≤ Real.log S := Real.log_nonneg (by linarith)
      have hc3 : (0 : ℝ) ≤ (c₁ : ℝ) + 3 := by positivity
      have k1Impl : 10 ^ 4 * (sc.G + sc.G + 1) * Real.log S ≤ 10 ^ 4 * (3 * sc.G) * (((c₁ : ℝ) + 3) * sc.G) := by
        apply mul_le_mul _ hLogBound_40 hAlgebraMapNeZero (by positivity)
        linarith
      have k2Impl : sc.G + sc.G ≤ ((c₁ : ℝ) + 3) * sc.G ^ 2 := by
        have h1 : sc.G ≤ sc.G ^ 2 := by nlinarith
        have h2 : 3 * sc.G ^ 2 ≤ ((c₁ : ℝ) + 3) * sc.G ^ 2 :=
          mul_le_mul_of_nonneg_right (by linarith [hc3, (Nat.cast_nonneg c₁ : (0 : ℝ) ≤ c₁)]) (by positivity)
        linarith
      have k3 : 10 ^ 4 * (3 * sc.G) * (((c₁ : ℝ) + 3) * sc.G) = 3 * 10 ^ 4 * (((c₁ : ℝ) + 3) * sc.G ^ 2) := by ring
      have k4 : 10 ^ 6 * ((c₁ : ℝ) + 3) * sc.G ^ 2 = 10 ^ 6 * (((c₁ : ℝ) + 3) * sc.G ^ 2) := by ring
      have k5 : 0 ≤ ((c₁ : ℝ) + 3) * sc.G ^ 2 := by positivity
      linarith
    · linarith
  ·
    set τ' : ℝ := 3 * (M ^ 4)⁻¹ with matrixInProof_983
    have hττ' : sc.τ ≤ τ' := by
      rw [matrixInProof_983]
      have : 0 ≤ (M ^ 4)⁻¹ := by positivity
      linarith
    have hInvLeOneOfOneLeIdentity_2 : M⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
    have hτ2 : 2 * τ' ≤ 1 := by rw [matrixInProof_983]; linarith
    have hP0 : ∀ P ∈ sc.ω.S, (0 : ℝ) < ((P : ℕ) : ℝ) := fun P _ => by exact_mod_cast P.prop.pos
    have hPY : ∀ P ∈ sc.ω.S, ((P : ℕ) : ℝ) ^ sc.n ≤ sc.Y ^ sc.n := fun P hP =>
      pow_le_pow_left₀ (hP0 P hP).le (sc.existsComputableEffectiveCase P hP).2 _
    have hq : ∀ (Q : ℕ) [NeZero Q], 10 * sc.Y ^ sc.n ≤ sc.τ * Q →
        ∀ P ∈ sc.ω.S, ((P : ℕ) : ℝ) ^ sc.n / Q ≤ sc.τ := by
      intro Q _ hQ P hP
      rw [div_le_iff₀ (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Q))]
      linarith [hPY P hP, pow_nonneg (hP0 P hP).le sc.n]
    have hh : ∀ P ∈ sc.ω.S, (sc.n : ℝ) * Real.log P ≤ sc.T := by
      intro P hP
      have h1 : Real.log ((P : ℕ) : ℝ) ≤ Real.log sc.Y := Real.log_le_log (hP0 P hP) (sc.existsComputableEffectiveCase P hP).2
      exact (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)).trans sc.hLogLeT
    obtain ⟨matrixInProof_971, formallyUnramifiedInProof_5⟩ := PairMemDomUpperData.NeZeroSubmoduleZModDigitsData.negLeNegTransLt w (J (e.up ())).toNeZeroSubmoduleZModDigitsData (J (e.up ())).of_applyInProof (J (e.up ())).le_one
      hττ' hτ2 (hq _ (J (e.up ())).hat) hh
    obtain ⟨idealMvPowerSeries_7, hJlImpl⟩ := PairMemDomUpperData.NeZeroSubmoduleZModDigitsData.negLeNegTransLt w (J (e.lo ())).toNeZeroSubmoduleZModDigitsData (J (e.lo ())).of_applyInProof (J (e.lo ())).le_one
      hττ' hτ2 (hq _ (J (e.lo ())).hat) hh
    have hNu := matrixInProof_971.names submoduleExpIdentity_32 hXLeExp
    have hNl := idealMvPowerSeries_7.names hExpIdentityIdentity hExpLeMul_4
    rw [formallyUnramifiedInProof_5] at hNu
    rw [hJlImpl] at hNl
    have hk := powBoundInProof_466 hT hM1
    have hallImpl := TotalDegreeRegularCondition.EvalGtNcardCondition.depGt sc.ω (TotalDegreeRegularCondition.EvalGtNcardCondition.depGt sc.ω hNu hNl) hDepGtIdentity
    refine TotalDegreeRegularCondition.EvalGtNcardCondition.mono sc.ω hallImpl (by linarith) ?_
    rintro P - ⟨⟨hx, hy⟩, hz1Impl, -⟩ E ⟨squarefreeInProof_10, hValuePos_60⟩
    have : Fact (P : ℕ).Prime := ⟨P.2⟩
    set subringIdentityIdentity_14 : MixedSampleSpace → ZMod ((P : ℕ) ^ sc.n) := fun ω => E (e.up ()) ω + ((u : ℤ) : ZMod ((P : ℕ) ^ sc.n)) *
      E (e.lo ()) ω with boxInProof_36
    have hNeInProof : e.up () ≠ e.lo () := fun h => by simpa using e.injective h
    have hByIdentity_716 : IsUniformLocal subringIdentityIdentity_14 := by
      let f : (σ → ZMod ((P : ℕ) ^ sc.n)) →+ ZMod ((P : ℕ) ^ sc.n) :=
        { toFun := fun X => X (e.up ()) + ((u : ℤ) : ZMod ((P : ℕ) ^ sc.n)) * X (e.lo ())
          map_zero' := by simp
          map_add' := fun X X' => by simp only [Pi.add_apply]; ring }
      have hf : SubmoduleCondition_3 f := cardEqFintypeCardCardSubtype f (fun y => ⟨Function.update 0 (e.up ()) y, by simp [f, Function.update_of_ne hNeInProof.symm]⟩)
      exact squarefreeInProof_10.comp hf
    have hBox_5 : IsUniformLocal (E (e.lo ())) := evalAddMonoidHomZModGt_2 squarefreeInProof_10 (e.lo ())
    have hSubmoduleEqBy_68 : eventProbability (fun o => subringIdentityIdentity_14 o ≠ submoduleInProof_2 _ (lieLeNorm submoduleExpIdentity_32) o) ≤ τ' := by
      calc eventProbability (fun o => subringIdentityIdentity_14 o ≠ submoduleInProof_2 _ (lieLeNorm submoduleExpIdentity_32) o) ≤
            eventProbability (fun o => (E (e.up ()) o ≠ submoduleInProof_2 _ (lieLeNorm fun o => B o (e.up ())) o ∨
              E (e.lo ()) o ≠ submoduleInProof_2 _ (lieLeNorm fun o => B o (e.lo ())) o) ∨
              ((e.mvPolynomialDvdAeval u (B o) (e.up ())).val : ℤ) ≠
                ((B o (e.up ())).val : ℤ) + u * ((B o (e.lo ())).val : ℤ)) := by
            refine unfoldMeasureRealMonoLe_7 fun o h => ?_
            by_contra hn
            simp only [not_or, not_not] at hn
            obtain ⟨⟨h1, h2⟩, h3⟩ := hn
            apply h
            simp only [boxInProof_36, submoduleZMod_159, submoduleInProof_2, lieLeNorm] at h1 h2 ⊢
            rw [h1, h2, h3]
            push_cast
            ring
        _ ≤ (sc.τ + sc.τ) + (sc.T ^ c)⁻¹ :=
            (addBound_71 _ _).trans (add_le_add ((addBound_71 _ _).trans (add_le_add (hValuePos_60 _) (hValuePos_60 _)))
              (addBound_118 e hMaxEqPowLePowRight hu hMatrixBound hB))
        _ ≤ τ' := by
            have : (sc.T ^ c)⁻¹ ≤ (M ^ 4)⁻¹ := inv_anti₀ (by positivity) isPreconnectedInProof_12
            rw [matrixInProof_983]; linarith
    have hxE := hx subringIdentityIdentity_14 ⟨hByIdentity_716, hSubmoduleEqBy_68⟩
    have nonnegativeGt := hy (E (e.lo ())) ⟨hBox_5, (hValuePos_60 (e.lo ())).trans hττ'⟩
    have d1 : dist (w.A.reduceFiltration P ((J (e.up ())).Y submoduleExpIdentity_32 ⊞₂ (J (e.lo ())).Y hExpIdentityIdentity)) (w.A.reduceFiltration P z) ≤
        sc.e + sc.e + 1 / S := by
      refine (w.distBound_9 P _ _).trans ?_
      rw [dist_comm]; exact hDistStrictBound
    have d3 : dist (w.A.reduceFiltration P yx ⊞₂ w.A.reduceFiltration P matrixInProof_43)
        (w.A.reduceFiltration P ((J (e.up ())).Y submoduleExpIdentity_32) ⊞₂ w.A.reduceFiltration P ((J (e.lo ())).Y hExpIdentityIdentity)) ≤ sc.e + sc.e :=
      (distBound _ _ _ _).trans (add_le_add ((w.distBound_9 P _ _).trans hdx) ((w.distBound_9 P _ _).trans hdy))
    have mulLePow : dist (w.A.reduceFiltration P ((J (e.up ())).Y submoduleExpIdentity_32) ⊞₂ w.A.reduceFiltration P ((J (e.lo ())).Y hExpIdentityIdentity))
        (w.coneImpl P sc.n (st (e.up ())) subringIdentityIdentity_14 ⊞₂ w.coneImpl P sc.n (st (e.lo ())) (E (e.lo ()))) ≤
        (sc.e + 4 * toFunToLex (2 * τ') sc.T) + (sc.e + 4 * toFunToLex (2 * τ') sc.T) :=
      (distBound _ _ _ _).trans (add_le_add hxE nonnegativeGt)
    have d := dist_triangle4 (w.A.reduceFiltration P ((J (e.up ())).Y submoduleExpIdentity_32 ⊞₂ (J (e.lo ())).Y hExpIdentityIdentity)) (w.A.reduceFiltration P z)
      (w.A.reduceFiltration P yx ⊞₂ w.A.reduceFiltration P matrixInProof_43) (w.coneImpl P sc.n (st (e.up ())) subringIdentityIdentity_14 ⊞₂ w.coneImpl P sc.n (st (e.lo ())) (E (e.lo ())))
    have hDistTriangleIdentity_2 := dist_triangle (w.A.reduceFiltration P yx ⊞₂ w.A.reduceFiltration P matrixInProof_43)
      (w.A.reduceFiltration P ((J (e.up ())).Y submoduleExpIdentity_32) ⊞₂ w.A.reduceFiltration P ((J (e.lo ())).Y hExpIdentityIdentity))
      (w.coneImpl P sc.n (st (e.up ())) subringIdentityIdentity_14 ⊞₂ w.coneImpl P sc.n (st (e.lo ())) (E (e.lo ())))
    have hAevalDistinct_4 : toFunToLex (2 * τ') sc.T ≤ M⁻¹ / 2 := by rw [matrixInProof_983]; exact hk
    have hdist : dist (w.A.reduceFiltration P ((J (e.up ())).Y submoduleExpIdentity_32 ⊞₂ (J (e.lo ())).Y hExpIdentityIdentity))
        (w.coneImpl P sc.n (st (e.up ())) subringIdentityIdentity_14 ⊞₂ w.coneImpl P sc.n (st (e.lo ())) (E (e.lo ()))) ≤ t := by
      linarith
    rw [hY]
    refine ⟨hdist, ?_⟩
    have hResEqMatrixIdentity : totalRank ((w.A.res P).M.Sub Unit) = 1 := ArithmeticProofFramework.ResidueGeometry.MatrixTranslateIsSymmPhaseCases.matrixIdentity_7 (w.A.res P)
    have hm := ArithmeticProofFramework.L2Filtration.subLeDist_2 hResEqMatrixIdentity (w.A.reduceFiltration P ((J (e.up ())).Y submoduleExpIdentity_32 ⊞₂ (J (e.lo ())).Y hExpIdentityIdentity))
      (w.coneImpl P sc.n (st (e.up ())) subringIdentityIdentity_14 ⊞₂ w.coneImpl P sc.n (st (e.lo ())) (E (e.lo ())))
    rw [(resIdentity_2 P _).1, ArithmeticProofFramework.L2Filtration.addIdentity, (J (e.up ())).mean submoduleExpIdentity_32 hXLeExp, (J (e.lo ())).mean hExpIdentityIdentity hExpLeMul_4, add_zero,
      zero_sub, abs_neg] at hm
    exact hm.trans hdist

end ArtinLSeries.BoxTileEstimates.TsubTsubLeInvRpowTheory
