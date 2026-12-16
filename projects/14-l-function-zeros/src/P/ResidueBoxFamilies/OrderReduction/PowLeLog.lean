module

public import P.ResidueBoxFamilies.OrderReduction.OrderReductionHypotheses
public import P.GaloisPrimeEstimates.ScaleParameters.LamCondition
public import P.ResidueBoxFamilies.OrderReduction.ElimBoundHRData
public import P.ResidueBoxFamilies.OrderReduction.PadicAlgCl
public import P.ResidueBoxFamilies.OrderReduction.ExistsNeZeroMatrix4
public import P.ResidueBoxFamilies.OrderReduction.ExistsNeZeroMatrix5
public import P.ResidueBoxFamilies.OrderReduction.ExistsNeZeroMatrix2
public import P.ResidueBoxFamilies.OrderReduction.RIsCoprimeIffGcdEqOne
public import P.ResidueBoxProfiles.RationalPointProperty.CoeffConditionGtCard2
public import P.ResidueBoxFamilies.ProductApproximation.HUSqrtNonneg
public import P.ResidueBoxFamilies.OrderReduction.LamEqMul

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.BoxShearEstimates

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations

namespace YHcellTheory

private theorem yInProof_2 {w : ZeroFreeHalfPlane.PairMemDomUpperData} {Γ : Type} [Fintype Γ] {y y' y'' : FamImpl w Γ} {d d' : ℝ} (h : CondSuccCondition y y' d)
    (h' : CondSuccCondition y' y'' d') : CondSuccCondition y y'' (d + d') :=
  fun X hX => (dist_triangle _ _ _).trans (add_le_add (h X hX) (h' X hX))

private theorem sqrtInProof_11 {w : ZeroFreeHalfPlane.PairMemDomUpperData} {Γ : Type} [Fintype Γ] {y y' : FamImpl w Γ} {d d' : ℝ} (h : CondSuccCondition y y' d)
    (hd : d ≤ d') : CondSuccCondition y y' d' :=
  fun X hX => (h X hX).trans hd

private theorem coeffCondition_54 {w : ZeroFreeHalfPlane.PairMemDomUpperData} {Γ : Type} [Fintype Γ] {y : FamImpl w Γ} {R R' o o' : ℝ} (h : CoeffCondition_3 y R o)
    (hR : R ≤ R') (ho : o ≤ o') : CoeffCondition_3 y R' o' := by
  intro X hX
  obtain ⟨u, hu, hd⟩ := h X hX
  exact ⟨u, hu.mono hR, hd.trans ho⟩

private theorem matrixBound_261 {σ Pl rInProof_4 : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl]
    (e : InjectiveElimCondition Pl rInProof_4 σ) {q : σ → ℕ} (hpowImpl : ∀ α, ∃ j : ℕ, q α = 2 ^ j) [∀ α, NeZero (e.matrixInProof_10 2 q α)] (α : σ) :
    (q α : ℝ) ≤ 2 * (e.matrixInProof_10 2 q α : ℝ) ∧ (e.matrixInProof_10 2 q α : ℝ) ≤ 2 * (q α : ℝ) := by
  have hNeInProof := NeZero.ne (e.matrixInProof_10 2 q α)
  have hq0Impl : (0 : ℝ) ≤ q α := Nat.cast_nonneg _
  rcases hs : e.symm α with ⟨π, i⟩ | i
  · simp only [InjectiveElimCondition.matrixInProof_10, hs] at hNeInProof ⊢
    split_ifs at hNeInProof ⊢ with hi
    · push_cast
      constructor <;> linarith
    · obtain ⟨j, hj⟩ := hpowImpl α
      have h2 : 2 ∣ q α := by
        rcases j with _ | j
        · simp [hj] at hNeInProof
        · exact ⟨2 ^ j, by rw [hj, pow_succ]; ring⟩
      obtain ⟨r, hr⟩ := h2
      rw [hr, Nat.mul_div_cancel_left r (by norm_num)]
      have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg _
      push_cast
      constructor <;> linarith
  · simp only [InjectiveElimCondition.matrixInProof_10, hs]
    constructor <;> linarith

private theorem logBound_602 {σ Pl rInProof_4 : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl]
    (e : InjectiveElimCondition Pl rInProof_4 σ) {q : σ → ℕ} [∀ α, NeZero (q α)] (hpowImpl : ∀ α, ∃ j : ℕ, q α = 2 ^ j)
    [∀ α, NeZero (e.matrixInProof_10 2 q α)] (α : σ) :
    Real.log (q α) ≤ Real.log (e.matrixInProof_10 2 q α) + Real.log 2 ∧
      Real.log (e.matrixInProof_10 2 q α) ≤ Real.log (q α) + Real.log 2 := by
  obtain ⟨h1, h2⟩ := matrixBound_261 e hpowImpl α
  have hq : (0 : ℝ) < q α := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (q α))
  have hqa : (0 : ℝ) < e.matrixInProof_10 2 q α := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (e.matrixInProof_10 2 q α))
  constructor
  · have := Real.log_le_log hq h1
    rw [Real.log_mul two_ne_zero hqa.ne'] at this
    linarith
  · have := Real.log_le_log hqa h2
    rw [Real.log_mul two_ne_zero hq.ne'] at this
    linarith

private theorem matrixLogNonneg {σ Pl rInProof_4 : Type} [Fintype σ] [Fintype Pl] {sc : UltrafilterTendstoAtTopRepData} {h η : ℝ} {m : ℕ}
    {k₀ k₁ : ℤ} {e : InjectiveElimCondition Pl rInProof_4 σ} {f : σ → ℤ → ℕ} {A : ℝ≥0} {k c : ℕ} {Θ lam ε ϖ : ℝ} {t : ℝ≥0}
    (onePoint_33 : ∀ π j, f (e.lo π) j ≤ f (e.up π) j) (hη : 0 < η) (hh : 0 ≤ h) (hΘ : 0 ≤ Θ) (hlam : 0 ≤ lam)
    (hε : 0 ≤ ε) (hT : 0 ≤ sc.T) : 0 ≤ matrixLog_4 sc h η m k₀ k₁ e f A 2 k c Θ lam ε ϖ t := by
  unfold matrixLog_4
  have hwt : 0 ≤ ∑ π, ((MatrixInProof.matrixInProof_42 (f (e.up π))).wt η m k₀ k₁ - (MatrixInProof.matrixInProof_42 (f (e.lo π))).wt η m k₀ k₁) := by
    refine Finset.sum_nonneg fun π _ => sub_nonneg.2 ?_
    unfold MatrixInProof.wt
    refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun i _ => ?_
    have hexpImpl : 0 ≤ Real.exp ((i + 1) * η) - Real.exp (i * η) :=
      sub_nonneg.2 (Real.exp_le_exp.2 (by nlinarith))
    refine mul_le_mul_of_nonneg_right ?_ hexpImpl
    unfold MatrixInProof.matrixInProof_42
    have := onePoint_33 π i
    split_ifs with h1 h2 <;> first | (exfalso; omega) | norm_num
  have hLogIdentity_3 : 0 ≤ Real.log ((2 : ℕ) : ℝ) := Real.log_nonneg (by norm_num)
  have h1 : 0 ≤ (A : ℝ) * h * (∑ π, ((MatrixInProof.matrixInProof_42 (f (e.up π))).wt η m k₀ k₁ -
      (MatrixInProof.matrixInProof_42 (f (e.lo π))).wt η m k₀ k₁)) * Real.log ((2 : ℕ) : ℝ) :=
    mul_nonneg (mul_nonneg (mul_nonneg A.coe_nonneg hh) hwt) hLogIdentity_3
  have hb : 0 ≤ lam * (ε + Real.sqrt ϖ + η ^ (1 / 4 : ℝ) + Real.sqrt (o₁ sc)) + (t : ℝ) +
      Real.sqrt (k * lam * h * ϖ) + (lam + h) * sc.T ^ (-(1 / 300 : ℝ)) := by
    have := mul_nonneg hlam (add_nonneg (add_nonneg (add_nonneg hε (Real.sqrt_nonneg ϖ))
      (Real.rpow_nonneg hη.le (1 / 4 : ℝ))) (Real.sqrt_nonneg (o₁ sc)))
    have := mul_nonneg (add_nonneg hlam hh) (Real.rpow_nonneg hT (-(1 / 300 : ℝ)))
    have := Real.sqrt_nonneg (k * lam * h * ϖ)
    have := t.coe_nonneg
    linarith
  have h2 := mul_nonneg (mul_nonneg (Nat.cast_nonneg (Fintype.card σ)) (pow_nonneg hΘ c)) hb
  exact add_nonneg h1 h2

private theorem powBoundInProof_1747 {sc : UltrafilterTendstoAtTopRepData} (hT : ResidueFamilyEstimates.TendstoNhdsCondition sc) : 50 * sc.T ^ (-(1 / 2 : ℝ)) ≤ o₁ sc := by
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) (le_trans (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 10) (by norm_num : 8 ≤ 5000)) hT.1)
  have hT0Impl : (0 : ℝ) < sc.T := by linarith
  have hPowBound_74 : (50 : ℝ) ≤ sc.T ^ (1 / 4 : ℝ) := by
    have h1 : ((50 : ℝ) ^ (4 : ℕ)) ^ ((4 : ℕ) : ℝ)⁻¹ = 50 := Real.pow_rpow_inv_natCast (by norm_num) (by norm_num)
    have h2 : ((50 : ℝ) ^ (4 : ℕ)) ^ ((4 : ℕ) : ℝ)⁻¹ ≤ sc.T ^ ((4 : ℕ) : ℝ)⁻¹ :=
      Real.rpow_le_rpow (by positivity) (le_trans (by norm_num) (le_trans (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 10) (by norm_num : 8 ≤ 5000)) hT.1)) (by positivity)
    rw [h1] at h2
    have h4 : ((4 : ℕ) : ℝ)⁻¹ = 1 / 4 := by norm_num
    rwa [h4] at h2
  have hsplit : o₁ sc = sc.T ^ (-(1 / 2 : ℝ)) * sc.T ^ ((1 / 2 : ℝ) - 1 / 243) := by
    unfold o₁ ResidueFamilyEstimates.oneInProof
    rw [← Real.rpow_add hT0Impl]
    norm_num
  have hmono : sc.T ^ (1 / 4 : ℝ) ≤ sc.T ^ ((1 / 2 : ℝ) - 1 / 243) :=
    Real.rpow_le_rpow_of_exponent_le coefficientNormInProof (by norm_num)
  rw [hsplit]
  have hX : 0 ≤ sc.T ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg hT0Impl.le _
  nlinarith

private theorem addBound_455 {sc : UltrafilterTendstoAtTopRepData} (hT : ResidueFamilyEstimates.TendstoNhdsCondition sc) {o realInProof_39 M t : ℝ} (ho : o ≤ sc.T ^ (-(1 / 2 : ℝ)))
    (hδ : realInProof_39 ≤ (sc.T)⁻¹) (hM : M ≤ sc.T ^ (1 / 1000 : ℝ)) (ht : sc.T ≤ t) :
    4 * (o + 3 * realInProof_39 + (M + 3) / sc.T) + 10 / t ≤ o₁ sc := by
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) (le_trans (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 10) (by norm_num : 8 ≤ 5000)) hT.1)
  have hT0Impl : (0 : ℝ) < sc.T := by linarith
  have hX := powBoundInProof_1747 hT
  have hinv : (sc.T)⁻¹ ≤ sc.T ^ (-(1 / 2 : ℝ)) := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le coefficientNormInProof (by norm_num)
  have hLogLePow_14 : (M + 3) / sc.T ≤ 4 * sc.T ^ (-(1 / 2 : ℝ)) := by
    have honeImpl : 1 ≤ sc.T ^ (1 / 1000 : ℝ) := Real.one_le_rpow coefficientNormInProof (by norm_num)
    have h1 : (M + 3) / sc.T ≤ 4 * (sc.T ^ (1 / 1000 : ℝ) * sc.T ^ (-1 : ℝ)) := by
      rw [Real.rpow_neg_one, div_eq_mul_inv, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (by linarith) (inv_nonneg.2 hT0Impl.le)
    rw [← Real.rpow_add hT0Impl] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le coefficientNormInProof (by norm_num)) (by norm_num))
  have ht0Impl : 0 < t := by linarith
  have hAlgOfSizeIdentity : 10 / t ≤ 10 * (sc.T)⁻¹ := by
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left (inv_anti₀ hT0Impl ht) (by norm_num)
  have hClosedBallMembership : 0 ≤ sc.T ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg hT0Impl.le _
  linarith

end YHcellTheory

open YHcellTheory

theorem powLeLog_17 (hS : ZeroFreeHalfPlane.NeZeroMeasurableConditionCondition) : ∃ c : ℕ, ∀ {w : ZeroFreeHalfPlane.PairMemDomUpperData} {sc : UltrafilterTendstoAtTopRepData} {h η : ℝ} {m : ℕ} {k₀ k₁ : ℤ} {lo U zc z Θ : ℝ}
    {σ Pl rInProof_4 : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl]
    {e : InjectiveElimCondition Pl rInProof_4 σ} {f : σ → ℤ → ℕ} {A : ℝ≥0} {q : σ → ℕ} [∀ α, NeZero (q α)]
    [∀ α, NeZero (e.matrixInProof_10 2 q α)] {D R o ε S S₁ realInProof_39 : ℝ} {k : ℕ} {ν : Fin k → ℤ} {Hn J ϖ lam : ℝ} {t : ℝ≥0}
    (hH : OrderReductionHypotheses sc h η m k₀ k₁ e f A q 2 ν Hn J ϖ lam t),
    padicAlgCl c Θ sc h η (Fintype.card σ) → sc.T ^ c ≤ (t : ℝ) →
    NumberFieldFinrankCondition_9 w sc h η m k₀ k₁ lo (U + 30 * Real.log sc.T) zc →
    (∀ α, zc + c * Real.log sc.T + Real.log 2 ≤ Real.log (q α)) → (∀ α, Real.log (e.matrixInProof_10 2 q α) ≤ z) →
    (∀ α, Real.log (q α) ≤ z) → 1 ≤ z → (Fintype.card σ : ℝ) * z ≤ sc.T ^ (1 / 1000 : ℝ) →
    (m : ℝ) ≤ Θ → z ≤ Θ → R / Real.sqrt (Fintype.card σ) ≤ Θ → Real.log (2 * Hn) ≤ Θ →
    FamilyOperations.ElimBoundHRData S S₁ realInProof_39 → realInProof_39 ≤ (sc.T)⁻¹ → R + 600 * Real.sqrt (Fintype.card σ * z) * Real.log S₁ ≤ S₁ / 2 →
    (Fintype.card σ : ℝ) * z ≤ S₁ → 0 ≤ D →
    D + matrixLog_4 sc h η m k₀ k₁ e f A 2 k c Θ lam ε ϖ t + 100 * S₁ ^ 6 * Real.log S ≤ S / 10 ^ 10 →
    0 ≤ o → o ≤ sc.T ^ (-(1 / 2 : ℝ)) → 0 ≤ ε → ε ≤ 1 →
    (∀ α, Real.log (q α) + Real.log Hn + 50 * Real.log sc.T ≤ U) → lo + 60 * Real.log sc.T + Real.log Hn ≤ U →
    U + 30 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ) → R + 600 * Real.sqrt (Fintype.card σ * z) * Real.log S₁ + 6 ≤ sc.G ^ 5 → Real.log S₁ ≤ Θ →
    1 ≤ Fintype.card σ → (k : ℝ) * Θ ^ c * ϖ ≤ 1 →
    (∀ α, ((m : ℝ) + 1) * Real.log 5 + c * Real.log sc.T ≤ Real.log (q α) ∧
      ((m : ℝ) + 1) * Real.log 5 + c * Real.log sc.T ≤ Real.log (e.matrixInProof_10 2 q α)) → lo ≤ 3 * Θ →
    (∀ α, 20 * Θ + c * Real.log sc.T ≤ U - Real.log (q α) - Real.log Hn) →
    ∀ s : mvPolynomialInProof_2 w sc h η (matrixInProof_118 A f) q D R o ε,
      ∃ (wi : ℤ) (R' : ℕ), AlgNumberFieldDegPadicValNatData 2 ν Hn wi ∧
        (t : ℝ) * (R + 100 * Real.sqrt (Fintype.card σ * z) * Real.log S₁ + 5) ≤ R' ∧
        (R' : ℝ) ≤ (t : ℝ) * (R + 200 * Real.sqrt (Fintype.card σ * z) * Real.log S₁ + 6) ∧
        ∃ s₁ : mvPolynomialInProof_2 w sc h η (matrixInProof_148 e h η lam A f) (e.matrixInProof_10 2 q)
            (D + matrixLog_4 sc h η m k₀ k₁ e f A 2 k c Θ lam ε ϖ t + 100 * S₁ ^ 6 * Real.log S)
            (R + 600 * Real.sqrt (Fintype.card σ * z) * Real.log S₁) (o + 50 * realInProof_39 + 10 / t)
            (ε + Θ ^ c * (Real.sqrt ϖ + η ^ (1 / 4 : ℝ) + Real.sqrt (o₁ sc)) + 2 * o₁ sc),
          s₁.y = e.famBox_7 hH.inj wi t R' hH.completionIdentityGt s.y ∧
          ∀ δ : ℝ, ResidueFamilyEstimates.AlgebraMapCondition_2 sc (ofApply h η (matrixInProof_118 A f)) s.y lo U δ →
            ResidueFamilyEstimates.AlgebraMapCondition_2 sc (ofApply h η (matrixInProof_148 e h η lam A f)) s₁.y lo (U - Real.log Hn - 20 * Real.log sc.T)
              (δ + 100 * (o + 3 * realInProof_39) + 2 * o₁ sc + 100 / t + Θ * Real.sqrt η) := by
  obtain ⟨c₄, h₄⟩ := existsNeZeroMatrix_6
  obtain ⟨diagonalInProof_6, h₅⟩ := existsNeZeroMatrix_7 hS
  obtain ⟨c₆, h₆⟩ := existsNeZeroMatrix_15 hS
  refine ⟨c₄ + diagonalInProof_6 + c₆ + 1, ?_⟩
  intro w sc h η m k₀ k₁ lo U zc z Θ σ Pl rInProof_4 _ _ _ _ e f A q _ _ D R o ε S S₁ realInProof_39 k ν Hn J ϖ lam t hH hE ht hSup
    hZcLeLog_2 hqa hqz hz1Impl cardInProof_128 hMBound_6 submoduleFrame_36 hRBound_2 submoduleFrame_37 hCardLeR hδr hMulNonnegIdentity_15 sqrtInProof_54 hD0 hDS hONonneg_2 hOLePow hε0 hSubMemPow hDifferentiableAtIdentity hLogEqBy_15 hUT isOfFinAddOrderInProof_5 submoduleFrame_38 hM1
    conjInProof_134 h5 hLogEqBy_11 memComplSingletonIff s
  have hByIdentity := hE.subfieldIdentity_2
  have subgroupInProof_18 : (10 : ℝ) ^ 6 ≤ sc.T := le_trans (pow_le_pow_right₀ (by norm_num) (by norm_num)) hByIdentity.1
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) subgroupInProof_18
  have hT0Impl : (0 : ℝ) < sc.T := by linarith
  have hLogEqBy_37 : 1 ≤ Real.log sc.T := by
    have h3 : Real.exp 1 ≤ sc.T := le_trans (le_trans Real.exp_one_lt_d9.le (by norm_num)) subgroupInProof_18
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) h3
  have hLogEqLogNonneg_5 : 0 ≤ Real.log sc.T := by linarith
  have hLogEqLogLeLog_9 : Real.log 2 ≤ Real.log sc.T :=
    Real.log_le_log (by norm_num) (le_trans (by norm_num) subgroupInProof_18)
  have hOneStrictBound_2 : 1 ≤ Θ := hLogEqBy_37.trans hE.logBound_22
  have hc₄ : c₄ ≤ c₄ + diagonalInProof_6 + c₆ + 1 := by omega
  have hAddIdentity_14 : diagonalInProof_6 ≤ c₄ + diagonalInProof_6 + c₆ + 1 := by omega
  have hValueNeZero_19 : c₆ ≤ c₄ + diagonalInProof_6 + c₆ + 1 := by omega
  have hclImpl : ∀ c' ≤ c₄ + diagonalInProof_6 + c₆ + 1, (c' : ℝ) * Real.log sc.T ≤ ((c₄ + diagonalInProof_6 + c₆ + 1 : ℕ) : ℝ) * Real.log sc.T :=
    fun c' hc' => mul_le_mul_of_nonneg_right (by exact_mod_cast hc') hLogEqLogNonneg_5
  have isPreconnectedInProof_12 : ∀ c' ≤ c₄ + diagonalInProof_6 + c₆ + 1, sc.T ^ c' ≤ (t : ℝ) := fun c' hc' => (pow_le_pow_right₀ coefficientNormInProof hc').trans ht
  have hPowEqHc : ∀ c' ≤ c₄ + diagonalInProof_6 + c₆ + 1, Θ ^ c' ≤ Θ ^ (c₄ + diagonalInProof_6 + c₆ + 1) := fun c' hc' => pow_le_pow_right₀ hOneStrictBound_2 hc'
  have tendstoFilter_6 : sc.T ≤ (t : ℝ) := (le_self_pow₀ coefficientNormInProof (by omega)).trans ht
  have ht0Impl : (0 : ℝ) < t := by linarith
  have hh1Impl : 1 ≤ h := coefficientNormInProof.trans (tendstoFilter_6.trans hH.wLeV)
  have listHeightLog : 0 ≤ h := by linarith
  have hLamNonneg_2 : 0 ≤ lam := by linarith [hH.powBoundInProof_15]
  have hValueNeZero_16 := hH.hValueNonneg_7
  have hOneLeHn : 1 ≤ Hn := by
    have hk := hH.powLeCur
    obtain ⟨h1, h2⟩ := hH.nodes ⟨0, by omega⟩
    have h1Impl : (1 : ℝ) ≤ (ν ⟨0, by omega⟩ : ℝ) := by exact_mod_cast h1
    linarith
  have hLogEqLogNonneg_30 : 0 ≤ Real.log Hn := Real.log_nonneg hOneLeHn
  have hCardIdentity_154 : (1 : ℝ) ≤ Fintype.card σ := by exact_mod_cast hM1
  have hMBound_13 : 1 ≤ Real.sqrt (Fintype.card σ : ℝ) := by
    have := Real.sqrt_le_sqrt hCardIdentity_154
    rwa [Real.sqrt_one] at this
  have hPowEqOneLePow_9 : (1 : ℝ) ≤ S₁ := le_trans (by norm_num) hCardLeR.hPowBound_6
  have hLogEqLogNonneg_37 : 0 ≤ Real.log S₁ := Real.log_nonneg hPowEqOneLePow_9
  have hLogBound_40 : 0 ≤ Real.log S := Real.log_nonneg (le_trans (by norm_num) hCardLeR.hPowLeS)
  have hSqrtEqMulNonneg : 0 ≤ Real.sqrt (Fintype.card σ * z) * Real.log S₁ := mul_nonneg (Real.sqrt_nonneg _) hLogEqLogNonneg_37
  have hQEqNumDivDen := fun α => logBound_602 e hH.primrecGtPow_2 α
  have hMle : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) :=
    le_trans (le_mul_of_one_le_right (Nat.cast_nonneg _) hz1Impl) cardInProof_128
  have hLogEqMulNonneg_25 : 0 ≤ ((c₄ + diagonalInProof_6 + c₆ + 1 : ℕ) : ℝ) * Real.log sc.T := mul_nonneg (Nat.cast_nonneg _) hLogEqLogNonneg_5
  have hG : sc.T ≤ sc.G := sc.maxBound
  have hFInProof_3 : h ≤ sc.G := by
    have h1 : h ≤ h * sc.T := le_mul_of_one_le_right listHeightLog coefficientNormInProof
    have h2 : h * sc.T ≤ (h * sc.T) ^ (c₄ + diagonalInProof_6 + c₆ + 1) := le_self_pow₀ (one_le_mul_of_one_le_of_one_le hh1Impl coefficientNormInProof) (by omega)
    exact h1.trans (h2.trans hE.hPowBound_5)
  have hG1Impl : (100 : ℝ) ≤ sc.G := le_trans (le_trans (by norm_num) subgroupInProof_18) hG
  have hMatrixLogBound_2 : matrixLog_4 sc h η m k₀ k₁ e f A 2 k c₆ Θ lam ε ϖ t ≤
      matrixLog_4 sc h η m k₀ k₁ e f A 2 k (c₄ + diagonalInProof_6 + c₆ + 1) Θ lam ε ϖ t :=
    matrixLogBound hValueNeZero_19 hOneStrictBound_2 hLamNonneg_2 hε0 hValueNeZero_16 listHeightLog
  have hMatrixLogIdentity_2 : 0 ≤ matrixLog_4 sc h η m k₀ k₁ e f A 2 k (c₄ + diagonalInProof_6 + c₆ + 1) Θ lam ε ϖ t :=
    matrixLogNonneg (fun π j => (hH.finsuppEqAdd π j).1) hH.hValuePos_2 listHeightLog (by linarith) hLamNonneg_2 hε0 hT0Impl.le
  have hLogEqMulNonneg_14 : 0 ≤ 100 * S₁ ^ 6 * Real.log S := mul_nonneg (by positivity) hLogBound_40
  have hDle : D ≤ S / 10 ^ 10 := by linarith
  have hRS : R ≤ S₁ / 2 := by linarith
  have hPowIdentity_462 : (k : ℝ) * Θ ^ c₆ * ϖ ≤ 1 :=
    le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hPowEqHc c₆ hValueNeZero_19) (Nat.cast_nonneg k)) hValueNeZero_16) conjInProof_134
  obtain ⟨wi, R', hEvalGtElim, hAddEqBy_7, hAddEqBy_8, logHeightLeNum⟩ := h₆ hH (padicAlgCl.mono hValueNeZero_19 hE) (isPreconnectedInProof_12 c₆ hValueNeZero_19) hSup hLogEqBy_15 hDifferentiableAtIdentity
    (fun α => ⟨by linarith [hZcLeLog_2 α, (hQEqNumDivDen α).1, hclImpl c₆ hValueNeZero_19], hqz α, hqa α⟩) hz1Impl cardInProof_128 hMBound_6 submoduleFrame_36 hRBound_2 submoduleFrame_37 hCardLeR hδr
    hMulNonnegIdentity_15 sqrtInProof_54 hD0 (le_trans (by linarith) hDS) submoduleFrame_38 hM1 (fun v v' => by omega) hONonneg_2 hOLePow hε0 hSubMemPow hPowIdentity_462
    (fun α => ⟨by linarith [(h5 α).1, hclImpl c₆ hValueNeZero_19], by linarith [(h5 α).2, hclImpl c₆ hValueNeZero_19]⟩) hLogEqBy_11
    (fun α => by linarith [memComplSingletonIff α, hclImpl c₆ hValueNeZero_19]) hUT s
  have hcell : ∀ α, ∃ ζ : NeZeroFamZModCellData w sc (e.matrixInProof_10 2 q α) (ofApply h η (matrixInProof_148 e h η lam A f) α), ResidueFamilyEstimates.NeZeroSubmoduleZModData ζ := by
    intro α
    exact (hSup _ (lamInProof_21 hH α)).2 (e.matrixInProof_10 2 q α)
      (by linarith [hZcLeLog_2 α, (hQEqNumDivDen α).1])
      (by linarith [hDifferentiableAtIdentity α, (hQEqNumDivDen α).2])
  choose ζ' hζ' using hcell
  have hPowEqBy_458 : (t : ℝ) * sc.G ^ 5 + 2 ≤ ((⌈(t : ℝ) * sc.G ^ 5⌉₊ + 2 : ℕ) : ℝ) := by
    push_cast
    linarith [Nat.le_ceil ((t : ℝ) * sc.G ^ 5)]
  have hPowEqBy_707 : ((⌈(t : ℝ) * sc.G ^ 5⌉₊ + 2 : ℕ) : ℝ) ≤ sc.G ^ 7 := by
    have hx : 0 ≤ (t : ℝ) * sc.G ^ 5 := by positivity
    have h1 := Nat.ceil_lt_add_one hx
    have h2 : (t : ℝ) * sc.G ^ 5 ≤ sc.G ^ 6 :=
      calc (t : ℝ) * sc.G ^ 5 ≤ sc.G * sc.G ^ 5 :=
            mul_le_mul_of_nonneg_right ((hH.wLeV).trans hFInProof_3) (by positivity)
        _ = sc.G ^ 6 := by ring
    have h3 : 100 ≤ sc.G ^ 6 := le_trans hG1Impl (le_self_pow₀ (by linarith) (by norm_num))
    have h5 : sc.G ^ 6 * 2 ≤ sc.G ^ 7 := by
      rw [show sc.G ^ 7 = sc.G ^ 6 * sc.G by ring]
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    push_cast
    linarith only [h1, h2, h3, h5]
  have hRIdentity : R' ≤ ⌈(t : ℝ) * sc.G ^ 5⌉₊ + 2 := by
    have h1 : (R' : ℝ) ≤ (t : ℝ) * sc.G ^ 5 := by
      refine hAddEqBy_8.trans (mul_le_mul_of_nonneg_left ?_ ht0Impl.le)
      linarith
    have h2 : (R' : ℝ) ≤ ((⌈(t : ℝ) * sc.G ^ 5⌉₊ + 2 : ℕ) : ℝ) := h1.trans (by linarith only [hPowEqBy_458])
    exact_mod_cast h2
  have hrange : R + 100 * Real.sqrt (Fintype.card σ * z) * Real.log S₁ ≤ (R' : ℝ) / t := by
    rw [le_div_iff₀ ht0Impl]
    linarith only [hAddEqBy_7, ht0Impl]
  have hlab : ∀ v, CoeffCondition_3 (e.famBox_2 (ν v) s.y) (R' / t) (o + 3 * realInProof_39) := fun v =>
    coeffCondition_54 (coeffCondition_7 (rationalPointFamBox e (ν v) hCardLeR hqz hz1Impl sqrtInProof_54 hRS hDle s.rat)) hrange le_rfl
  have hrange' : sc.G * Fintype.card σ + 60 * Real.sqrt (Fintype.card σ) * Real.log sc.T + 1 ≤ (((⌈(t : ℝ) * sc.G ^ 5⌉₊ + 2 : ℕ) : ℝ)) / t := by
    rw [le_div_iff₀ ht0Impl]
    have hM : (Fintype.card σ : ℝ) ≤ sc.G :=
      hMle.trans ((Real.rpow_le_rpow_of_exponent_le coefficientNormInProof (by norm_num : (1 / 1000 : ℝ) ≤ 1)).trans
        (by rw [Real.rpow_one]; exact hG))
    have hG2Impl : 2 ≤ sc.G ^ 2 := le_trans (by linarith) (le_self_pow₀ (by linarith : (1 : ℝ) ≤ sc.G) (by norm_num))
    have hG3 : 2 ≤ sc.G ^ 3 := le_trans (by linarith) (le_self_pow₀ (by linarith : (1 : ℝ) ≤ sc.G) (by norm_num))
    have hGLeMul : sc.G * Fintype.card σ ≤ sc.G ^ 2 :=
      calc sc.G * Fintype.card σ ≤ sc.G * sc.G := mul_le_mul_of_nonneg_left hM (by linarith)
        _ = sc.G ^ 2 := by ring
    have hOneLeSM : Real.sqrt (Fintype.card σ) ≤ (Fintype.card σ : ℝ) :=
      calc Real.sqrt (Fintype.card σ) = Real.sqrt (Fintype.card σ) * 1 := by ring
        _ ≤ Real.sqrt (Fintype.card σ) * Real.sqrt (Fintype.card σ) :=
          mul_le_mul_of_nonneg_left hMBound_13 (Real.sqrt_nonneg _)
        _ = Fintype.card σ := Real.mul_self_sqrt (Nat.cast_nonneg _)
    have hLogEqLogLeSubOneOfPos_13 : Real.log sc.T ≤ sc.G := by linarith [Real.log_le_sub_one_of_pos hT0Impl]
    have hSLImpl : Real.sqrt (Fintype.card σ) * Real.log sc.T ≤ sc.G * sc.G :=
      mul_le_mul (hOneLeSM.trans hM) hLogEqLogLeSubOneOfPos_13 hLogEqLogNonneg_5 (by linarith)
    have hPowEqLeTrans_66 : 62 ≤ sc.G ^ 3 := le_trans (by linarith) (le_self_pow₀ (by linarith : (1 : ℝ) ≤ sc.G) (by norm_num))
    have mvPolynomialInProof_45 : 61 * sc.G ^ 2 + 1 ≤ sc.G ^ 5 := by
      have h8Impl := mul_le_mul_of_nonneg_left hPowEqLeTrans_66 (by positivity : (0 : ℝ) ≤ sc.G ^ 2)
      have h9Impl : sc.G ^ 2 * sc.G ^ 3 = sc.G ^ 5 := by ring
      have h10Impl : sc.G * sc.G = sc.G ^ 2 := by ring
      linarith only [h8Impl, h9Impl, hG2Impl]
    have h7 : (sc.G * Fintype.card σ + 60 * Real.sqrt (Fintype.card σ) * Real.log sc.T + 1) * (t : ℝ) ≤
        sc.G ^ 5 * t := by
      refine mul_le_mul_of_nonneg_right ?_ ht0Impl.le
      have h10Impl : sc.G * sc.G = sc.G ^ 2 := by ring
      linarith only [hGLeMul, mvPolynomialInProof_45, hSLImpl, h10Impl]
    linarith only [h7, hPowEqBy_458]
  have hValueNonneg : 0 ≤ realInProof_39 := (div_nonneg zero_le_one (by linarith)).trans hCardLeR.hLe_9
  have hCardEqDivNonneg_2 : 0 ≤ ((Fintype.card σ : ℝ) + 3) / sc.T := div_nonneg (by positivity) hT0Impl.le
  have hlab' : ∀ v, CoeffCondition_3 (e.famBox_2 (ν v) (FamImpl.productSubmodules fun α => (s.ζ α).toFamImpl))
      ((((⌈(t : ℝ) * sc.G ^ 5⌉₊ + 2 : ℕ) : ℝ)) / t) (o + 3 * realInProof_39 + (Fintype.card σ + 3) / sc.T) := fun v =>
    coeffCondition_54 (coeffConditionGtCard_2 e s.ζ s.good (ν v) hByIdentity hMle) hrange' (by linarith)
  have hInjIdentity_3 := rInProof_2 hH.inj hH.completionIdentityGt wi (by have := hH.powLeCur; omega) hEvalGtElim.2.2 hH.valuePos_5 hRIdentity
    (fun v => coeffCondition_54 (hlab v) le_rfl (by linarith)) hlab' s.isOpenMemTarget
  have hMonoIdentity_59 := h₅ hH (padicAlgCl.mono hAddIdentity_14 hE) (isPreconnectedInProof_12 diagonalInProof_6 hAddIdentity_14) hMBound_6 hSup hEvalGtElim hPowEqBy_458 hPowEqBy_707
    (fun α => ⟨by linarith [hZcLeLog_2 α, hclImpl diagonalInProof_6 hAddIdentity_14, Real.log_nonneg (one_le_two : (1 : ℝ) ≤ 2)],
      by linarith [hZcLeLog_2 α, (hQEqNumDivDen α).1, hclImpl diagonalInProof_6 hAddIdentity_14], hqz α, hqa α⟩) cardInProof_128 hLogEqBy_15 hDifferentiableAtIdentity
    (fun α => ⟨by linarith [(h5 α).1, hclImpl diagonalInProof_6 hAddIdentity_14], by linarith [(h5 α).2, hclImpl diagonalInProof_6 hAddIdentity_14]⟩) hLogEqBy_11
    (fun α => by linarith [memComplSingletonIff α, hclImpl diagonalInProof_6 hAddIdentity_14]) hUT hM1 s.ζ ζ' s.good hζ'
  have hErrBound := addBound_455 hByIdentity hOLePow hδr hMle tendstoFilter_6
  have hSqrtBound_4 : Θ ^ diagonalInProof_6 * (Real.sqrt ϖ + η ^ (1 / 4 : ℝ) + Real.sqrt (o₁ sc)) * Real.sqrt (Fintype.card σ : ℝ) ≤
      Θ ^ (c₄ + diagonalInProof_6 + c₆ + 1) * (Real.sqrt ϖ + η ^ (1 / 4 : ℝ) + Real.sqrt (o₁ sc)) * Real.sqrt (Fintype.card σ : ℝ) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hPowEqHc diagonalInProof_6 hAddIdentity_14)
      (add_nonneg (add_nonneg (Real.sqrt_nonneg ϖ) (Real.rpow_nonneg hH.hValuePos_2.le _)) (Real.sqrt_nonneg _)))
      (Real.sqrt_nonneg _)
  have hValueNonneg_85 : 0 ≤ o₁ sc := Real.rpow_nonneg hT0Impl.le _
  have hno := mul_le_mul_of_nonneg_left hMBound_13 hValueNonneg_85
  have hDistIdentity_7 : CondSuccCondition (e.famBox_7 hH.inj wi t R' hH.completionIdentityGt s.y) (FamImpl.productSubmodules fun α => (ζ' α).toFamImpl)
      ((ε + Θ ^ (c₄ + diagonalInProof_6 + c₆ + 1) * (Real.sqrt ϖ + η ^ (1 / 4 : ℝ) + Real.sqrt (o₁ sc)) + 2 * o₁ sc) * Real.sqrt (Fintype.card σ)) := by
    refine sqrtInProof_11 (yInProof_2 hInjIdentity_3 hMonoIdentity_59) ?_
    linarith only [hSqrtBound_4, hErrBound, hno]
  refine ⟨wi, R', hEvalGtElim, hAddEqBy_7, hAddEqBy_8.trans (mul_le_mul_of_nonneg_left (by linarith) ht0Impl.le),
    ⟨ζ', hζ', e.famBox_7 hH.inj wi t R' hH.completionIdentityGt s.y, rationalPoint logHeightLeNum le_rfl (by linarith) le_rfl, hDistIdentity_7⟩, rfl,
    fun δ hδ => ?_⟩
  exact h₄ hH (padicAlgCl.mono hc₄ hE) (isPreconnectedInProof_12 c₄ hc₄) hMBound_6 hSup hEvalGtElim hqz cardInProof_128 hLogEqBy_15 hUT hDifferentiableAtIdentity s.y hlab hδ

end ArtinLSeries.BoxShearEstimates

end
