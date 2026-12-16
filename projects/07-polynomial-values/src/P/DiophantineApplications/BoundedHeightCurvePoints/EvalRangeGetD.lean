module
public import P.DiophantineApplications.BoundedHeightCurvePoints.EvalEvalLineCount
public import P.DiophantineApplications.BoundedHeightCurvePoints.CastNegNegNeg
public import P.DiophantineApplications.BoundedHeightCurvePoints.CastZeroNegZero
public import P.DiophantineApplications.BoundedHeightCurvePoints.NormFinrankUnfold
public import P.DiophantineApplications.BoundedHeightCurvePoints.UnfoldVAdd2
public import P.DiophantineApplications.BoundedHeightCurvePoints.HeightOneSpectrumSupport

@[expose] public section

noncomputable section
namespace Corollaries.IntegralPointsOnCurves
open NumberField Height Real Module Polynomial IsDedekindDomain Arithmetic.V.EffectiveForm Arithmetic.SuperellipticCurves Arithmetic.IsDedekindDomainHeightOneSpectrumTheory
  Corollaries.Curves

namespace EvalEvalSubLineTheory

section hbcInProof_2
variable {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F))

theorem valuationLeOne_36 {c : F} (h : vAdd v c = 0) : v.valuation F c ≤ 1 := by
  by_cases hc : c = 0
  · simp [hc]
  have h0 : v.valuation F c ≠ 0 := (Valuation.ne_zero_iff _).2 hc
  have hl : WithZero.log (v.valuation F c) = 0 := by simp only [vAdd] at h; omega
  rw [← WithZero.exp_log h0, hl, WithZero.exp_zero]

theorem valuationEqOne_54 {c : F} (hc : c ≠ 0) (h : vAdd v c = 0) : v.valuation F c = 1 := by
  have h0 : v.valuation F c ≠ 0 := (Valuation.ne_zero_iff _).2 hc
  have hl : WithZero.log (v.valuation F c) = 0 := by simp only [vAdd] at h; omega
  rw [← WithZero.exp_log h0, hl, WithZero.exp_zero]

theorem vAddEqZero_4 {c : F} (h : v.valuation F c = 1) : vAdd v c = 0 := by
  simp [vAdd, h]

theorem vAddPos_5 {c : F} (hc : c ≠ 0) (h : v.valuation F c < 1) : 0 < vAdd v c := by
  have h0 : v.valuation F c ≠ 0 := (Valuation.ne_zero_iff _).2 hc
  rw [← WithZero.exp_log h0, ← WithZero.exp_zero, WithZero.exp_lt_exp] at h
  simp only [vAdd]; omega

theorem valuationLeOne_79 (m : ℤ) : v.valuation F (m : F) ≤ 1 := by
  simpa using v.valuation_le_one (K := F) (m : 𝓞 F)

theorem valuationBound_54 {q : F[X]} (hq : ∀ i, v.valuation F (q.coeff i) ≤ 1) {s : F}
    (hs : v.valuation F s ≤ 1) : v.valuation F (q.eval s) ≤ 1 := by
  rw [eval_eq_sum_range]
  refine Valuation.map_sum_le _ fun i _ => ?_
  rw [map_mul, map_pow]
  exact mul_le_one' (hq i) (pow_le_one' hs i)

theorem valuationBound_113 {q : F[X]} (hq : ∀ i, v.valuation F (q.coeff i) ≤ 1) {s a : F}
    (hs : v.valuation F s ≤ 1) (ha : v.valuation F a ≤ 1) :
    v.valuation F (q.eval s - q.eval a) ≤ v.valuation F (s - a) := by
  rw [eval_eq_sum_range, eval_eq_sum_range, ← Finset.sum_sub_distrib]
  refine Valuation.map_sum_le _ fun i _ => ?_
  rw [← mul_sub, ← geom_sum₂_mul, map_mul, map_mul]
  have hg : v.valuation F (∑ j ∈ Finset.range i, s ^ j * a ^ (i - 1 - j)) ≤ 1 :=
    Valuation.map_sum_le _ fun j _ => by
      rw [map_mul, map_pow, map_pow]
      exact mul_le_one' (pow_le_one' hs j) (pow_le_one' ha _)
  simpa using mul_le_mul' (hq i) (mul_le_mul' hg (le_refl (v.valuation F (s - a))))

theorem valuationEqOne_32 {q : F[X]} (hq : ∀ i, v.valuation F (q.coeff i) ≤ 1) {s a w : F} (m : ℤ)
    (hs : v.valuation F s ≤ 1) (ha : v.valuation F a ≤ 1) (hw : v.valuation F w ≤ 1)
    (hqa : v.valuation F (q.eval a) = 1) (heq : m * (s - a) * w = q.eval s) :
    v.valuation F (s - a) = 1 := by
  have hsa : v.valuation F (s - a) ≤ 1 := (Valuation.map_sub _ _ _).trans (max_le hs ha)
  refine le_antisymm hsa (not_lt.1 fun hlt => ?_)
  have h1 : v.valuation F (q.eval s - q.eval a) < 1 := (valuationBound_113 v hq hs ha).trans_lt hlt
  have h2 : v.valuation F (q.eval s) = 1 := by
    have := Valuation.map_add_eq_of_lt_left (v.valuation F) (x := q.eval a) (y := q.eval s - q.eval a)
      (by rw [hqa]; exact h1)
    rwa [add_sub_cancel, hqa] at this
  have h3 : v.valuation F (m * (s - a) * w) < 1 := by
    rw [map_mul, map_mul]
    calc _ ≤ 1 * v.valuation F (s - a) * 1 :=
          mul_le_mul' (mul_le_mul' (valuationLeOne_79 v m) le_rfl) hw
      _ < 1 := by simpa using hlt
  rw [heq, h2] at h3
  exact lt_irrefl _ h3

theorem vAddPos_6 {p r : F[X]} {α β s : F} (m : ℤ)
    (hp : ∀ i, v.valuation F (p.coeff i) ≤ 1) (hr : ∀ i, v.valuation F (r.coeff i) ≤ 1)
    (hα : v.valuation F α ≤ 1) (hβ : v.valuation F β ≤ 1) (hαβ : v.valuation F (α - β) = 1)
    (hpα : v.valuation F (p.eval α) = 1) (valuationEval_2 : v.valuation F (p.eval β) = 1)
    (hsα : s ≠ α) (hSDistinct : s ≠ β) (heq : m * (s - α) * (s - β) * r.eval s = p.eval s)
    (rangeInProof_117 : vAdd v ((s - α) / (s - β)) ≠ 0 ∨ vAdd v ((s - α) / (s - β) - 1) ≠ 0) :
    0 < vAdd v (((s - α) / (s - β) - 1) / ((s - α) / (s - β))) := by
  have hsa : s - α ≠ 0 := sub_ne_zero.2 hsα
  have hsbImpl : s - β ≠ 0 := sub_ne_zero.2 hSDistinct
  have e1 : (s - α) / (s - β) - 1 = (β - α) / (s - β) := by field_simp; ring
  have e2 : ((s - α) / (s - β) - 1) / ((s - α) / (s - β)) = (β - α) / (s - α) := by
    rw [e1]; field_simp
  have hba : v.valuation F (β - α) = 1 := by rw [← neg_sub, Valuation.map_neg, hαβ]
  have hSubNeMapZero : β - α ≠ 0 := fun h => by rw [h, map_zero] at hba; exact zero_ne_one hba
  rcases le_or_gt (v.valuation F s) 1 with hs | hs
  · have hrs := valuationBound_54 v hr hs
    have hValuationIdentity_44 : v.valuation F (s - β) ≤ 1 := (Valuation.map_sub _ _ _).trans (max_le hs hβ)
    have hValuationIdentity_19 : v.valuation F (s - α) ≤ 1 := (Valuation.map_sub _ _ _).trans (max_le hs hα)
    have ha1Impl := valuationEqOne_32 v hp (w := (s - β) * r.eval s) m hs hα
      (by rw [map_mul]; exact mul_le_one' hValuationIdentity_44 hrs) hpα (by rw [← heq]; ring)
    have hb1 := valuationEqOne_32 v hp (w := (s - α) * r.eval s) m hs hβ
      (by rw [map_mul]; exact mul_le_one' hValuationIdentity_19 hrs) valuationEval_2 (by rw [← heq]; ring)
    exfalso
    rcases rangeInProof_117 with h | h
    · exact h (vAddEqZero_4 v (by rw [map_div₀, ha1Impl, hb1, div_one]))
    · exact h (vAddEqZero_4 v (by rw [e1, map_div₀, hba, hb1, div_one]))
  · rw [e2]
    refine vAddPos_5 v (div_ne_zero hSubNeMapZero hsa) ?_
    have : v.valuation F (s - α) = v.valuation F s := Valuation.map_sub_eq_of_lt_left _ (hα.trans_lt hs)
    rw [map_div₀, hba, this, one_div]
    exact inv_lt_one_of_one_lt₀ hs

end hbcInProof_2

section HyperbolicUniformPointsCondition
variable {F : Type} [Field F] [NumberField F]

theorem logHeightLeFinrank_6 {m : ℤ} {J : ℝ} (hJImpl : 0 ≤ J) (hm : |(m : ℝ)| ≤ exp J) :
    logHeight₁ (m : F) ≤ finrank ℚ F * J := by
  have h1 : logHeight₁ (m : F) ≤ finrank ℚ F * log m.natAbs := by
    have h := logHeight₁_sum_le (K := F) (Finset.range m.natAbs) (fun _ => (1 : F))
    rcases Int.natAbs_eq m with h' | h' <;> rw [h'] <;> simpa [totalWeight_eq_finrank] using h
  refine h1.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
  rcases Nat.eq_zero_or_pos m.natAbs with h0 | h0
  · rw [h0, Nat.cast_zero, log_zero]; exact hJImpl
  · calc log m.natAbs ≤ log (exp J) :=
          log_le_log (by exact_mod_cast h0) (by rw [Nat.cast_natAbs, Int.cast_abs]; exact hm)
      _ = J := log_exp J

theorem logHeightLeFinrank_42 {q : F[X]} {n : ℕ} (hq : q.natDegree ≤ n) {a b : ℝ}
    (hc : ∀ i, logHeight₁ (q.coeff i) ≤ a) {x : F} (hx : logHeight₁ x ≤ b) :
    logHeight₁ (q.eval x) ≤ finrank ℚ F * log (n + 1) + (n + 1) * (a + n * b) := by
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le hq)]
  refine (logHeight₁_sum_le _ _).trans ?_
  rw [totalWeight_eq_finrank, Finset.card_range]
  push_cast
  gcongr
  calc ∑ i ∈ Finset.range (n + 1), logHeight₁ (q.coeff i * x ^ i)
      ≤ ∑ _i ∈ Finset.range (n + 1), (a + n * b) := Finset.sum_le_sum fun i hi => by
        refine (logHeight₁_mul_le _ _).trans ?_
        rw [logHeight₁_pow]
        have hi' : (i : ℝ) ≤ n := by exact_mod_cast Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
        have h0 := zero_le_logHeight₁ x
        have hb : 0 ≤ b := h0.trans hx
        nlinarith [hc i]
    _ = (n + 1) * (a + n * b) := by simp; ring

theorem uLePow {N J d Q a u : ℝ} (hN : 0 ≤ N) (hJImpl : 1 ≤ J) (hl : d * log (N + 1) ≤ N * N)
    (hl2Impl : d * log 2 ≤ N) (hQ : Q ≤ d * log (N + 1) + (N + 1) * (J + N * (N * J)))
    (hA : a ≤ d * log (N + 1) + (N + 1) * (Q + N * (N * J))) (hu : u ≤ 2 * (d * log 2 + (a + Q) + J)) :
    u ≤ 32 * (N + 1) ^ 4 * J := by
  set M := N + 1 with hMdefImpl
  have hM : 1 ≤ M := by linarith
  have hJ0Impl : 0 ≤ J := by linarith
  have m1 : M ≤ M ^ 2 := by nlinarith
  have prodEqMul : M ^ 2 ≤ M ^ 3 := by nlinarith
  have maxLeMaxRightMap : M ^ 3 ≤ M ^ 4 := by nlinarith
  have j1Impl : M * J ≤ M ^ 2 * J := mul_le_mul_of_nonneg_right m1 hJ0Impl
  have j2Impl : M ^ 2 * J ≤ M ^ 3 * J := mul_le_mul_of_nonneg_right prodEqMul hJ0Impl
  have hValuationSubringGtPowerSeries : M ^ 3 * J ≤ M ^ 4 * J := mul_le_mul_of_nonneg_right maxLeMaxRightMap hJ0Impl
  have j0Impl : J ≤ M * J := by nlinarith
  have n1 : N ≤ M * J := by nlinarith
  have n2Impl : N * N ≤ M ^ 2 * J := by nlinarith
  have toNNRealSubmodule : N * (N * J) ≤ M ^ 2 * J := by nlinarith
  have q1Impl : Q ≤ 3 * (M ^ 3 * J) := by
    have : M * (J + N * (N * J)) ≤ M * (M * J + M ^ 2 * J) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    nlinarith
  have a1 : a ≤ 5 * (M ^ 4 * J) := by
    have : M * (Q + N * (N * J)) ≤ M * (3 * (M ^ 3 * J) + M ^ 2 * J) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    nlinarith
  nlinarith

theorem detLeLog {n d : ℕ} {J : ℝ} (hJImpl : 1 ≤ J) (hF : finrank ℚ F ≤ n) (hdn : d ≤ n)
    {A : F[X][X]} {B : F[X]} (hAB : ArithmeticAbelianHeightsCondition_14 (fun c => logHeight₁ c ≤ J) d n A B) {α β x y : F}
    (hα : logHeight₁ α ≤ J) (hβ : logHeight₁ β ≤ J) (hx : logHeight₁ x ≤ n * J) (hy : logHeight₁ y ≤ n * J) :
    logHeight₁ ((A.evalEval x y / B.eval x - α) / (A.evalEval x y / B.eval x - β)) ≤
      32 * (n + 1) ^ 4 * J := by
  obtain ⟨gam_3, hasCompactSupportInProof_5, -, hBd, hS, hSB⟩ := hAB
  have hd : (finrank ℚ F : ℝ) ≤ n := by exact_mod_cast hF
  have hN : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have differentiableOnEqExp : log ((n : ℝ) + 1) ≤ n := by linarith [log_le_sub_one_of_pos (by linarith : (0 : ℝ) < n + 1)]
  have hLogNonneg : 0 ≤ log ((n : ℝ) + 1) := log_nonneg (by linarith)
  have hl : (finrank ℚ F : ℝ) * log (n + 1) ≤ n * n := mul_le_mul hd differentiableOnEqExp hLogNonneg hN
  have hl2Impl : (finrank ℚ F : ℝ) * log 2 ≤ n := by
    nlinarith [log_two_lt_d9, log_nonneg (by norm_num : (1 : ℝ) ≤ 2), Nat.cast_nonneg (α := ℝ) (finrank ℚ F)]
  set Q := (finrank ℚ F : ℝ) * log (n + 1) + (n + 1) * (J + n * (n * J)) with hQ
  have hc : ∀ i, logHeight₁ ((A.coeff i).eval x) ≤ Q := fun i => logHeightLeFinrank_42 (hasCompactSupportInProof_5 i) (hS i) hx
  have hB : logHeight₁ (B.eval x) ≤ Q := logHeightLeFinrank_42 hBd hSB hx
  have hA : logHeight₁ (A.evalEval x y) ≤ (finrank ℚ F : ℝ) * log (n + 1) + (n + 1) * (Q + n * (n * J)) := by
    rw [← map_evalRingHom_eval]
    refine logHeightLeFinrank_42 (natDegree_map_le.trans (by omega)) (fun i => ?_) hy
    rw [coeff_map, coe_evalRingHom]
    exact hc i
  set s := A.evalEval x y / B.eval x
  have hs : logHeight₁ s ≤ logHeight₁ (A.evalEval x y) + Q := by
    have h := logHeight₁_mul_le (A.evalEval x y) (B.eval x)⁻¹
    rw [logHeight₁_inv, ← div_eq_mul_inv] at h
    linarith
  have hsub : ∀ c : F, logHeight₁ c ≤ J →
      logHeight₁ (s - c) ≤ finrank ℚ F * log 2 + (logHeight₁ (A.evalEval x y) + Q) + J := fun c hc' => by
    have := logHeight₁_sub_le s c
    rw [totalWeight_eq_finrank] at this
    linarith
  have hu : logHeight₁ ((s - α) / (s - β)) ≤
      2 * (finrank ℚ F * log 2 + (logHeight₁ (A.evalEval x y) + Q) + J) := by
    have h := logHeight₁_mul_le (s - α) (s - β)⁻¹
    rw [logHeight₁_inv, ← div_eq_mul_inv] at h
    linarith [hsub α hα, hsub β hβ]
  exact uLePow hN hJImpl hl hl2Impl le_rfl hA hu
end HyperbolicUniformPointsCondition

section Line
variable {F : Type} [Field F] [NumberField F]

omit [NumberField F] in
theorem arithmeticEqZero_7 : Arithmetic.SuperellipticCurves.aevalIdentity_13 (fun _ : Fin 1 => (1 : F)) 0 = 0 := rfl

omit [NumberField F] in
theorem arithmeticEqOne : Arithmetic.SuperellipticCurves.aevalIdentity_13 (fun _ : Fin 1 => (1 : F)) 1 = 1 := rfl

theorem finCasesSimpAllGt : InjectiveAevalIdentityCondition (fun _ : Fin 1 => (1 : F)) := by
  refine ⟨rfl, fun a b h => ?_⟩
  fin_cases a <;> fin_cases b <;> simp_all [Arithmetic.SuperellipticCurves.aevalIdentity_13]

omit [NumberField F] in
theorem aevalIdentityEqMul_2 (x : F) : aevalIdentity_39 (fun _ : Fin 1 => (1 : F)) x = x * (x - 1) := by
  simp [aevalIdentity_39, Fin.prod_univ_two, arithmeticEqZero_7, arithmeticEqOne]

theorem vAddIdentity_50 (x : F) :
    heightOneSpectrum_9 (fun _ : Fin 1 => (1 : F)) x = {v | vAdd v x ≠ 0 ∨ vAdd v (x - 1) ≠ 0} := by
  ext v
  simp [heightOneSpectrum_9, Fin.exists_fin_two, arithmeticEqZero_7, arithmeticEqOne]

theorem logHeightIdentity_38 {x : F} (h0 : x ≠ 0) (h1 : x ≠ 1) :
    logHeightAevalIdentity (fun _ : Fin 1 => (1 : F)) x = logHeight₁ ((x - 1) / x) := by
  rw [logHeight₁_div_eq_logHeight, logHeightAevalIdentity]
  have hx1 : x - 1 ≠ 0 := sub_ne_zero.2 h1
  have : ![x - 1, x] = (x * (x - 1)) • (fun a : Fin 2 => (x - Arithmetic.SuperellipticCurves.aevalIdentity_13 (fun _ : Fin 1 => (1 : F)) a)⁻¹) := by
    ext a
    fin_cases a <;> simp [arithmeticEqZero_7, arithmeticEqOne] <;> field_simp
  rw [this, logHeight_smul_eq_logHeight _ (mul_ne_zero h0 hx1)]

theorem logHeightBound_93 {y : F} (hy : y ≠ 0) {S : Set (HeightOneSpectrum (𝓞 F))}
    (hS : ∀ v ∈ S, 0 < vAdd v y) : normFinrank_2 S ≤ logHeight₁ y := by
  have hfin : {v : HeightOneSpectrum (𝓞 F) | vAdd v y ≠ 0}.Finite := heightOneSpectrumSupport F y hy
  have hSfLeMul : S.Finite := hfin.subset fun v hvImpl => (hS v hvImpl).ne'
  have hnn : ∀ v : HeightOneSpectrum (𝓞 F), 0 ≤ normFinrank v := fun v => Real.log_natCast_nonneg _
  have hsupp : Function.support (fun v : HeightOneSpectrum (𝓞 F) => max 0 (vAdd v y : ℝ) * normFinrank v) ⊆
      hfin.toFinset := by
    intro v hvImpl
    simp only [Set.Finite.coe_toFinset, Set.mem_ofPred_eq]
    intro h
    apply hvImpl
    simp [h]
  have hZImpl := castNegNegNeg (castZeroNegZero normFinrankUnfold) unfoldVAdd_2 F y
  rw [finsum_eq_sum_of_support_subset _ hsupp] at hZImpl
  rw [normFinrank_2, finsum_mem_eq_finite_toFinset_sum _ hSfLeMul]
  refine le_trans ?_ hZImpl
  calc ∑ v ∈ hSfLeMul.toFinset, normFinrank v ≤ ∑ v ∈ hSfLeMul.toFinset, max 0 (vAdd v y : ℝ) * normFinrank v :=
        Finset.sum_le_sum fun v hvImpl => by
          have h1 : (1 : ℝ) ≤ vAdd v y := by exact_mod_cast hS v (by simpa using hvImpl)
          nlinarith [le_max_right (0 : ℝ) (vAdd v y), hnn v]
    _ ≤ ∑ v ∈ hfin.toFinset, max 0 (vAdd v y : ℝ) * normFinrank v :=
        Finset.sum_le_sum_of_subset_of_nonneg (fun v hvImpl => by
            simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hvImpl ⊢
            exact (hS v hvImpl).ne')
          (fun v _ _ => mul_nonneg (le_max_left _ _) (hnn v))

end Line

section Data
variable {F : Type} [Field F]

def evalRange (p r : F[X]) (α β : F) (n : ℕ) : List F :=
  [α, β, α - β, p.eval α, p.eval β] ++ (List.range (n + 1)).map p.coeff ++ (List.range (n + 1)).map r.coeff

theorem evalRangeEqAdd (p r : F[X]) (α β : F) (n : ℕ) : (evalRange p r α β n).length = 2 * n + 7 := by
  simp [evalRange]
  ring

def evalRangeGetD (p r : F[X]) (α β : F) (n m : ℕ) : Fin m → F := fun j => (evalRange p r α β n).getD j 0

theorem cIdentity_58 {p r : F[X]} {α β c : F} {n m : ℕ} (hm : 2 * n + 7 ≤ m)
    (hc : c ∈ evalRange p r α β n) : ∃ j, evalRangeGetD p r α β n m j = c := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hc
  have hi' : i < m := by rw [evalRangeEqAdd] at hi; omega
  exact ⟨⟨i, hi'⟩, List.getD_eq_getElem _ _ hi⟩

theorem evalRangeEqZero {p r : F[X]} {α β : F} {n m : ℕ} (j : Fin m) :
    evalRangeGetD p r α β n m j ∈ evalRange p r α β n ∨ evalRangeGetD p r α β n m j = 0 := by
  simp only [evalRangeGetD]
  by_cases h : (j : ℕ) < (evalRange p r α β n).length
  · exact Or.inl (by rw [List.getD_eq_getElem _ _ h]; exact List.getElem_mem h)
  · exact Or.inr (List.getD_eq_default _ _ (not_lt.1 h))

theorem coeffMemEvalRange {p r : F[X]} {α β : F} {n i : ℕ} (hi : i ≤ n) : p.coeff i ∈ evalRange p r α β n := by
  simp only [evalRange, List.mem_append, List.mem_map, List.mem_range]
  exact Or.inl (Or.inr ⟨i, by omega, rfl⟩)

theorem coeffMemEvalRange_2 {p r : F[X]} {α β : F} {n i : ℕ} (hi : i ≤ n) : r.coeff i ∈ evalRange p r α β n := by
  simp only [evalRange, List.mem_append, List.mem_map, List.mem_range]
  exact Or.inr ⟨i, by omega, rfl⟩

theorem sEqT_12 {α β s t : F} (hαβ : α ≠ β) (hs : s ≠ β) (ht : t ≠ β)
    (h : (s - α) / (s - β) = (t - α) / (t - β)) : s = t := by
  rw [div_eq_div_iff (sub_ne_zero.2 hs) (sub_ne_zero.2 ht)] at h
  have h' : (α - β) * (s - t) = 0 := by linear_combination h
  rcases mul_eq_zero.1 h' with h1 | h1
  · exact absurd (sub_eq_zero.1 h1) hαβ
  · exact sub_eq_zero.1 h1

end Data

theorem sqrtLeExp {G G' : ℕ → ℕ} (hG : Lift G G') (n : ℕ) :
    n * n + 16 * n ^ 3 * G (32 * (n + 1) ^ 4 * (n + 1)) ≤ G' n := by
  have h := hG.1
  have a2 : n + 2 ≤ G^[2] n := h.addLeMax 2 n
  have k2Impl : 1000 ≤ G^[2] n := h.powBoundInProof_7 n
  have p3Impl : (n + 1) ^ 4 ≤ G^[3] n := h.derivIdealSheafIterate_pow_le (by omega : n + 1 ≤ G^[2] n) (by omega : 4 ≤ G^[2] n)
  have modelInProof : 32 * (n + 1) ^ 4 ≤ G^[4] n :=
    h.mulLeMax (h.up (by omega : 32 ≤ G^[2] n) (by norm_num : 2 ≤ 3)) p3Impl
  have sizeInProof : 32 * (n + 1) ^ 4 * (n + 1) ≤ G^[5] n :=
    h.mulLeMax modelInProof (h.up (by omega : n + 1 ≤ G^[2] n) (by norm_num : 2 ≤ 4))
  have liftExistsNatGe : G (32 * (n + 1) ^ 4 * (n + 1)) ≤ G^[6] n := h.powBoundInProof_4 sizeInProof
  have c3Impl : n ^ 3 ≤ G^[3] n := h.derivIdealSheafIterate_pow_le (by omega : n ≤ G^[2] n) (by omega : 3 ≤ G^[2] n)
  have ofNatCond : 16 * n ^ 3 ≤ G^[4] n := h.mulLeMax (h.up (by omega : 16 ≤ G^[2] n) (by norm_num : 2 ≤ 3)) c3Impl
  have dvdRflMk : 16 * n ^ 3 * G (32 * (n + 1) ^ 4 * (n + 1)) ≤ G^[7] n :=
    h.mulLeMax (h.up ofNatCond (by norm_num : 4 ≤ 6)) liftExistsNatGe
  have s3Impl : n * n ≤ G^[3] n := h.mulLeMax (by omega : n ≤ G^[2] n) (by omega : n ≤ G^[2] n)
  exact hG.le (h.add_memInProof (h.up s3Impl (by norm_num : 3 ≤ 7)) dvdRflMk) (by norm_num)

theorem logHeightLePow_4 {F : Type} [Field F] [NumberField F] {n : ℕ} {J : ℝ} (hJImpl : 1 ≤ J)
    (hF : finrank ℚ F ≤ n) {p r : F[X]} {α β : F} (hpd : p.natDegree ≤ n) (hp : ∀ i, logHeight₁ (p.coeff i) ≤ J)
    (hr : ∀ i, logHeight₁ (r.coeff i) ≤ J) (hα : logHeight₁ α ≤ J) (hβ : logHeight₁ β ≤ J) :
    ∀ c ∈ evalRange p r α β n, logHeight₁ c ≤ 32 * (n + 1) ^ 4 * J := by
  have hN : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hd : (finrank ℚ F : ℝ) ≤ n := by exact_mod_cast hF
  have differentiableOnEqExp : log ((n : ℝ) + 1) ≤ n := by linarith [log_le_sub_one_of_pos (by linarith : (0 : ℝ) < n + 1)]
  have hLogNonneg : 0 ≤ log ((n : ℝ) + 1) := log_nonneg (by linarith)
  have hl : (finrank ℚ F : ℝ) * log (n + 1) ≤ n * n := mul_le_mul hd differentiableOnEqExp hLogNonneg hN
  have hl2Impl : (finrank ℚ F : ℝ) * log 2 ≤ n := by
    nlinarith [log_two_lt_d9, log_nonneg (by norm_num : (1 : ℝ) ≤ 2), Nat.cast_nonneg (α := ℝ) (finrank ℚ F)]
  have hM2 : ((n : ℝ) + 1) ^ 2 ≤ ((n : ℝ) + 1) ^ 4 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have key : ∀ x : ℝ, x ≤ 3 * ((n : ℝ) + 1) ^ 2 * J → x ≤ 32 * (n + 1) ^ 4 * J := fun x hx => by
    nlinarith
  have hJ1 : J ≤ 3 * ((n : ℝ) + 1) ^ 2 * J := by nlinarith
  have logHeightLeFinrank : ∀ a : F, logHeight₁ a ≤ J → logHeight₁ (p.eval a) ≤ 32 * (n + 1) ^ 4 * J := fun a ha => by
    refine key _ ((logHeightLeFinrank_42 hpd hp ha).trans ?_)
    nlinarith
  intro c hc
  simp only [evalRange, List.mem_append, List.mem_cons, List.mem_map, List.mem_range] at hc
  rcases hc with ((h | h | h | h | h | h) | ⟨i, -, rfl⟩) | ⟨i, -, rfl⟩
  · exact h ▸ key _ (hα.trans hJ1)
  · exact h ▸ key _ (hβ.trans hJ1)
  · rw [h]
    refine key _ ((logHeight₁_sub_le α β).trans ?_)
    rw [totalWeight_eq_finrank]
    nlinarith
  · exact h ▸ logHeightLeFinrank α hα
  · exact h ▸ logHeightLeFinrank β hβ
  · simp at h
  · exact key _ ((hp i).trans hJ1)
  · exact key _ ((hr i).trans hJ1)

theorem filterLeMul_6 {n : ℕ} {J : ℝ} {P : ℚ[X][X]} {T : Finset (Fin 2 → ℤ)} (E : Finset ℤ) (hmonImpl : P.Monic)
    (hdegImpl : DegreeLe P n) (hZImpl : CountConditionCondition P J T) (hE : E.card ≤ n) :
    (T.filter fun z => z 0 ∈ E).card ≤ n * n := by
  classical
  refine (Finset.card_le_mul_card_image (f := fun z : Fin 2 → ℤ => z 0) _ n fun e _ => ?_).trans
    (Nat.mul_le_mul_left n ?_)
  · set q := P.map (evalRingHom (e : ℚ)) with rangePolynomial_2
    have hq : q.Monic := hmonImpl.map _
    have hq0Impl : q ≠ 0 := hq.ne_zero
    refine (Finset.card_le_card_of_injOn (fun z => (z 1 : ℚ)) (t := q.roots.toFinset) ?_ ?_).trans ?_
    · intro z hz
      simp only [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_filter] at hz
      rw [Finset.mem_coe, Multiset.mem_toFinset, mem_roots hq0Impl, IsRoot.def, rangePolynomial_2, map_evalRingHom_eval, ← hz.2]
      exact (hZImpl z hz.1.1).2
    · intro z hz z' hz' h
      simp only [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_filter] at hz hz'
      funext i
      fin_cases i
      · show z 0 = z' 0
        rw [hz.2, hz'.2]
      · show z 1 = z' 1
        have h' : ((z 1 : ℤ) : ℚ) = z' 1 := h
        exact_mod_cast h'
    · exact (Multiset.toFinset_card_le _).trans ((card_roots' _).trans (by rw [rangePolynomial_2, hmonImpl.natDegree_map]; exact hdegImpl.1))
  · refine (Finset.card_le_card fun e he => ?_).trans hE
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 he
    exact (Finset.mem_filter.1 hz).2

end EvalEvalSubLineTheory

open EvalEvalSubLineTheory in
theorem hnHJ (common : CharZeroMonicCondition) (G G' : ℕ → ℕ) (hG : Arithmetic.V.EffectiveForm.Lift G G')
    (line : NumberFieldLogHeightCondition_10 G) : NumberFieldMonicCondition G' EvalNatDegreeCondition := by
  classical
  intro n J P T F _ _ hJImpl hmonImpl hirr hdegImpl hZImpl hF hD
  obtain ⟨A, B, p, r, α, β, E, hAB, hasCompactSupportInProof_5, hαβ, hpα, valuationEval_2, hpd, hrd, hSα, hTautoIdentity, hEvalEval_10, hE, hT⟩ := hD
  have hJ0Impl : 0 ≤ J := by linarith
  set n' := 32 * (n + 1) ^ 4 * (n + 1) with hn'
  set J' : ℝ := 32 * (n + 1) ^ 4 * J with hJ'
  have hK : (1 : ℝ) ≤ 32 * (n + 1) ^ 4 := by
    have : (1 : ℝ) ≤ (n + 1) ^ 4 := one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
    linarith
  have hInlIdentity_15 : J ≤ J' := by nlinarith
  have hAddEqBy_123 : 2 * n + 7 ≤ n' := by
    have : 1 ≤ (n + 1) ^ 4 := Nat.one_le_pow _ _ (by omega)
    nlinarith
  have hnn' : n ≤ n' := by omega
  set T2Impl := T.filter fun z => z 0 ∉ E
  set s : (Fin 2 → ℤ) → F := fun z => valueImpl A B z with hs
  set u : (Fin 2 → ℤ) → F := fun z => (s z - α) / (s z - β) with hu
  have submoduleMatrix_216 : ∀ z ∈ T2Impl, B.eval (z 0 : F) ≠ 0 ∧
      (z 0 : F) * (s z - α) * (s z - β) * r.eval (s z) = p.eval (s z) := fun z hz =>
    hT z (Finset.mem_filter.1 hz).1 (Finset.mem_filter.1 hz).2
  have hsα : ∀ z ∈ T2Impl, s z ≠ α := fun z hz h => hpα (by
    have := (submoduleMatrix_216 z hz).2
    rw [h] at this
    simpa using this.symm)
  have hSDistinct : ∀ z ∈ T2Impl, s z ≠ β := fun z hz h => valuationEval_2 (by
    have := (submoduleMatrix_216 z hz).2
    rw [h] at this
    simpa using this.symm)
  have hSLeUniv : ∀ x ∈ T2Impl.image u, (T2Impl.filter fun z => u z = x).card ≤ 16 * n ^ 3 := by
    intro x hx
    obtain ⟨z₀, hz₀, rfl⟩ := Finset.mem_image.1 hx
    set c := s z₀
    set H : F[X][X] := A - C (C c * B)
    have hH0 : H ≠ 0 := sub_ne_zero.2 (hasCompactSupportInProof_5 c)
    have hd0Impl : 0 < P.natDegree := lt_of_le_of_lt (Nat.zero_le _) hAB.1
    have differentiableOnBall_4 : H.natDegree < P.natDegree :=
      (natDegree_sub_le _ _).trans_lt (by rw [natDegree_C]; exact max_lt hAB.1 hd0Impl)
    have hHc : ∀ i, (H.coeff i).natDegree ≤ n := by
      intro i
      rw [coeff_sub, coeff_C]
      refine (natDegree_sub_le _ _).trans (max_le (hAB.2.1 i) ?_)
      split_ifs
      · exact (natDegree_C_mul_le _ _).trans hAB.2.2.2.1
      · simp
    have hc := common F n P H hmonImpl hirr hdegImpl hH0 differentiableOnBall_4 hHc
    have hsub : (↑(T2Impl.filter fun z => u z = u z₀) : Set (Fin 2 → ℤ)) ⊆
        {z | P.evalEval (z 0 : ℚ) (z 1 : ℚ) = 0 ∧ H.evalEval (z 0 : F) (z 1 : F) = 0} := by
      intro z hz
      simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hz
      obtain ⟨hzT, hzu⟩ := hz
      refine ⟨(hZImpl z (Finset.mem_filter.1 hzT).1).2, ?_⟩
      have heightLeFinrank : s z = c := sEqT_12 hαβ (hSDistinct z hzT) (hSDistinct z₀ hz₀) hzu
      have hB0 := (submoduleMatrix_216 z hzT).1
      have hvImpl : valueImpl A B z = c := heightLeFinrank
      unfold valueImpl at hvImpl
      rw [div_eq_iff hB0] at hvImpl
      rw [evalEval_sub, evalEval_C, eval_mul, eval_C, hvImpl]
      ring
    have := (Set.encard_le_encard hsub).trans hc
    rw [Set.encard_coe_eq_coe_finsetCard] at this
    exact_mod_cast this

  set X := T2Impl.image u
  set ρ : Fin 1 → F := fun _ => 1
  set w := evalRangeGetD p r α β n n'
  have hEvalEval_5 := logHeightLePow_4 hJImpl hF.1 hpd (fun i => (hEvalEval_10 i).1) (fun i => (hEvalEval_10 i).2) hSα hTautoIdentity
  have hwH : ∀ j, logHeight₁ (w j) ≤ J' := fun j => by
    change logHeight₁ (evalRangeGetD p r α β n n' j) ≤ J'
    rcases evalRangeEqZero (p := p) (r := r) (α := α) (β := β) (n := n) j with h | h
    · exact hEvalEval_5 _ h
    · rw [h, logHeight₁_zero]; linarith
  have hX : ∀ x ∈ X, aevalIdentity_39 ρ x ≠ 0 ∧ logHeight₁ x ≤ J' ∧ ∀ x₀ ∈ X,
      normFinrank_2 (heightOneSpectrum_9 ρ x \ (heightOneSpectrum_7 ρ ∪ heightOneSpectrum_9 ρ x₀ ∪ heightOneSpectrum_13 w)) ≤ logHeightAevalIdentity ρ x + n' := by
    intro x hx
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hx
    have hsa : s z - α ≠ 0 := sub_ne_zero.2 (hsα z hz)
    have hsbImpl : s z - β ≠ 0 := sub_ne_zero.2 (hSDistinct z hz)
    have hu0 : u z ≠ 0 := div_ne_zero hsa hsbImpl
    have hu1 : u z ≠ 1 := fun h => hαβ (by
      have := (div_eq_one_iff_eq hsbImpl).1 h
      linear_combination -this)
    refine ⟨by rw [aevalIdentityEqMul_2]; exact mul_ne_zero hu0 (sub_ne_zero.2 hu1), ?_, fun x₀ _ => ?_⟩
    · have hzb := (hZImpl z (Finset.mem_filter.1 hz).1).1
      have hd : (finrank ℚ F : ℝ) * J ≤ n * J := mul_le_mul_of_nonneg_right (by exact_mod_cast hF.1) hJ0Impl
      exact detLeLog hJImpl hF.1 hdegImpl.1 hAB hSα hTautoIdentity ((logHeightLeFinrank_6 hJ0Impl (hzb 0)).trans hd)
        ((logHeightLeFinrank_6 hJ0Impl (hzb 1)).trans hd)
    · rw [logHeightIdentity_38 hu0 hu1]
      refine (logHeightBound_93 (div_ne_zero (sub_ne_zero.2 hu1) hu0) fun v hvImpl => ?_).trans
        (le_add_of_nonneg_right (Nat.cast_nonneg _))
      obtain ⟨hvm, submoduleZMod_125⟩ := hvImpl
      rw [vAddIdentity_50] at hvm
      have hvw : v ∉ heightOneSpectrum_13 w := fun h => submoduleZMod_125 (Or.inr h)
      have hordImpl : ∀ c ∈ evalRange p r α β n, vAdd v c = 0 := fun c hc => by
        obtain ⟨j, hj⟩ := cIdentity_58 hAddEqBy_123 hc
        by_contra h
        exact hvw ⟨j, by show vAdd v (evalRangeGetD p r α β n n' j) ≠ 0; rw [hj]; exact h⟩
      have hp : ∀ i, v.valuation F (p.coeff i) ≤ 1 := fun i => by
        by_cases hi : i ≤ n
        · exact valuationLeOne_36 v (hordImpl _ (coeffMemEvalRange hi))
        · rw [coeff_eq_zero_of_natDegree_lt (by omega)]; simp
      have hr : ∀ i, v.valuation F (r.coeff i) ≤ 1 := fun i => by
        by_cases hi : i ≤ n
        · exact valuationLeOne_36 v (hordImpl _ (coeffMemEvalRange_2 hi))
        · rw [coeff_eq_zero_of_natDegree_lt (by omega)]; simp
      exact vAddPos_6 v (z 0) hp hr (valuationLeOne_36 v (hordImpl α (by simp [evalRange])))
        (valuationLeOne_36 v (hordImpl β (by simp [evalRange])))
        (valuationEqOne_54 v (sub_ne_zero.2 hαβ) (hordImpl _ (by simp [evalRange])))
        (valuationEqOne_54 v hpα (hordImpl _ (by simp [evalRange])))
        (valuationEqOne_54 v valuationEval_2 (hordImpl _ (by simp [evalRange]))) (hsα z hz) (hSDistinct z hz) (submoduleMatrix_216 z hz).2 hvm
  have hLogBound_36 := line 0 n' J' F ρ w X (Nat.zero_le _) ⟨hF.1.trans hnn', hF.2.trans hInlIdentity_15⟩ (hJImpl.trans hInlIdentity_15)
    finCasesSimpAllGt (fun _ => by show logHeight₁ (1 : F) ≤ J'; rw [logHeight₁_one]; linarith) hwH hX
  have h1 := filterLeMul_6 E hmonImpl hdegImpl hZImpl hE
  have h2 : T2Impl.card ≤ 16 * n ^ 3 * X.card := Finset.card_le_mul_card_image _ _ hSLeUniv
  have hsplit : (T.filter fun z => z 0 ∈ E).card + T2Impl.card = T.card :=
    Finset.card_filter_add_card_filter_not _
  have hexpImpl : exp (J' / (n' + 1)) ≤ exp (J / (n + 1)) := by
    refine exp_le_exp.2 ?_
    have hHnIdentity_2 : ((n' : ℕ) : ℝ) = 32 * ((n : ℝ) + 1) ^ 4 * (n + 1) := by rw [hn']; push_cast; ring
    rw [hHnIdentity_2, hJ', div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hE1 : 1 ≤ exp (J / (n + 1)) := one_le_exp (by positivity)
  have hPolynomialDvdG := sqrtLeExp hG n
  have hcast : (T.card : ℝ) ≤ n * n + 16 * n ^ 3 * X.card := by
    have : T.card ≤ n * n + 16 * n ^ 3 * X.card := by omega
    exact_mod_cast this
  have hPowIdentity_251 : ((n * n + 16 * n ^ 3 * G n' : ℕ) : ℝ) ≤ G' n := by exact_mod_cast hPolynomialDvdG
  push_cast at hPowIdentity_251
  have hClosedBallMembership : (0 : ℝ) ≤ 16 * n ^ 3 := by positivity
  calc (T.card : ℝ) ≤ n * n + 16 * n ^ 3 * (G n' * exp (J / (n + 1))) := by
        refine hcast.trans ?_
        gcongr
        exact hLogBound_36.trans (mul_le_mul_of_nonneg_left hexpImpl (Nat.cast_nonneg _))
    _ ≤ (n * n + 16 * n ^ 3 * G n') * exp (J / (n + 1)) := by
        have : (0 : ℝ) ≤ n * n := by positivity
        nlinarith
    _ ≤ G' n * exp (J / (n + 1)) := mul_le_mul_of_nonneg_right hPowIdentity_251 (exp_pos _).le

end Corollaries.IntegralPointsOnCurves
