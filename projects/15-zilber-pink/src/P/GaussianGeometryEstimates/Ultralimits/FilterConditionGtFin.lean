module
public import P.GaussianGeometryEstimates.Ultralimits.ValuationLePow
public import P.GaussianGeometryEstimates.Ultralimits.ItemPrime
public import P.GaussianGeometryEstimates.Ultralimits.UpdateCondition
import P.GaussianGeometryEstimates.Ultralimits.LamIdentity
import P.GaussianGeometryEstimates.Ultralimits.Factorization

@[expose] public section

open Filter Topology Asymptotics
open scoped NNReal BigOperators
noncomputable section

namespace ArithmeticProofFramework.Ultralimits
namespace DivAtTopTendstoConstNhdsTheory
variable {R : UltrafilterFilterAtTopUniformOnData} (S : IndepCondition R) {f : ℕ → ℝ}

theorem powBoundInProof_252 {n : ℕ} (h : f =O[(R.U : Filter ℕ)] fun i => R.J i ^ n) :
    ∀ᶠ i in (R.U : Filter ℕ), f i ≤ R.J i ^ (n + 1) := by
  obtain ⟨C, hC⟩ := h.bound
  filter_upwards [hC, (R.hJImpl.mono_left R.hU).eventually_ge_atTop (max C 1)] with i hi hJImpl
  have h0 : 0 ≤ R.J i := le_trans zero_le_one ((le_max_right _ _).trans hJImpl)
  rw [Real.norm_of_nonneg (pow_nonneg h0 n)] at hi
  calc f i ≤ ‖f i‖ := Real.le_norm_self _
    _ ≤ C * R.J i ^ n := hi
    _ ≤ R.J i * R.J i ^ n := mul_le_mul_of_nonneg_right ((le_max_left _ _).trans hJImpl) (pow_nonneg h0 n)
    _ = R.J i ^ (n + 1) := by ring

theorem sqrtBound_4 (h : f =O[(R.U : Filter ℕ)] fun i => R.J i ^ (1 / 10 : ℝ)) :
    ∀ᶠ i in (R.U : Filter ℕ), f i ≤ R.J i := by
  obtain ⟨C, hC⟩ := h.bound
  have factorialBound := ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 9 / 10)).comp
    (R.hJImpl.mono_left R.hU)).eventually_ge_atTop C
  filter_upwards [hC, TransIsBigOCeilLtAddOneTheory.oneBound_6 R, factorialBound] with i hi hJImpl hC'
  have hp : 0 ≤ R.J i ^ (1 / 10 : ℝ) := Real.rpow_nonneg (by linarith) _
  rw [Real.norm_of_nonneg hp] at hi
  calc f i ≤ ‖f i‖ := Real.le_norm_self _
    _ ≤ C * R.J i ^ (1 / 10 : ℝ) := hi
    _ ≤ R.J i ^ (9 / 10 : ℝ) * R.J i ^ (1 / 10 : ℝ) := mul_le_mul_of_nonneg_right hC' hp
    _ = R.J i := by
      rw [← Real.rpow_add (by linarith)]
      norm_num

theorem lamLePow_3 : ∀ᶠ i in (R.U : Filter ℕ), (S.lam i : ℝ) ^ 2 ≤ R.J i := by
  filter_upwards [R.hU S.lamLeExp, TransIsBigOCeilLtAddOneTheory.oneBound_6 R] with i hi hJImpl
  calc (S.lam i : ℝ) ^ 2 ≤ (R.J i ^ (1 / 20 : ℝ)) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hi 2
    _ = R.J i ^ (1 / 10 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
      norm_num
    _ ≤ R.J i :=
      (Real.rpow_le_rpow_of_exponent_le hJImpl (by norm_num : (1 / 10 : ℝ) ≤ 1)).trans_eq (Real.rpow_one _)

variable {S} in
theorem logEqFilter {y} (h : S.IntegralIdentityLogCondition y) : (fun i => S.d.D (y i)) =O[(R.U : Filter ℕ)] fun i => R.J i ^ 2 := by
  refine h.height.trans (.of_bound' ?_)
  filter_upwards [lamLePow_3 S, TransIsBigOCeilLtAddOneTheory.oneBound_6 R] with i hi hJImpl
  rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (by linarith)), Real.norm_of_nonneg (sq_nonneg _), sq (R.J i)]
  exact mul_le_mul_of_nonneg_right hi (by linarith)

theorem tendstoGtLam_19 (c : ℝ) :
    Tendsto (fun i => c / (S.lam i : ℝ) ^ 2) (R.U : Filter ℕ) (𝓝 0) :=
  tendsto_const_nhds.div_atTop ((tendsto_pow_atTop two_ne_zero).comp (TransIsBigOCeilLtAddOneTheory.tendstoGtLam_2 S))

variable {S} {P : ℕ → ℕ} {ℓ : ℕ → Nat.Primes} {x z : S.X} {y y' : ℕ → S.A.M.F}

theorem tendstoGtLam_9 (hP : (valuationSubringInProof.fin P).SubringLamCondition R) (hℓ : ∀ᶠ i in (R.U : Filter ℕ), P i = ℓ i) (hy : S.InlCondition y x.1) {n}
    (hn : S.IntegralIdentityFilterCondition P n) : Tendsto (fun i => (S.A.pl (ℓ i)).b (y i) (n i (ℓ i)) / (S.lam i : ℝ) ^ 2) (R.U : Filter ℕ)
      (𝓝 ((S.surjectiveIffValuation (.fin P)).limUnderAtTop x (S.mvPolynomialEqAeval P n))) := by
  refine ((S.finInProof_3 hP).hTendstoGt x y n hy hn).congr' ?_
  filter_upwards [hℓ] with i hi
  have differentiableOnEqExp : Real.log ((ℓ i : ℕ) : ℝ) ≠ 0 := (Real.log_pos (by exact_mod_cast (ℓ i).2.one_lt)).ne'
  simp only [hi, IndepCondition.primeFactorsMemSingletonEq, Finset.sum_singleton]
  exact mul_div_mul_left _ _ differentiableOnEqExp

theorem tendstoGtLam_22 (hP : (valuationSubringInProof.fin P).SubringLamCondition R) (hℓ : ∀ᶠ i in (R.U : Filter ℕ), P i = ℓ i) (hy : S.InlCondition y x.1)
    (hy' : S.InlCondition y' z.1) : Tendsto (fun i => (S.A.pl (ℓ i)).b (y i) ((S.A.pl (ℓ i)).isUnitIffEval (y' i)) / (S.lam i : ℝ) ^ 2)
      (R.U : Filter ℕ) (𝓝 ((S.surjectiveIffValuation (.fin P)).limUnderAtTop x ((S.surjectiveIffValuation (.fin P)).ν z))) := by
  obtain ⟨hn, hν⟩ := (S.finInProof_3 hP).inlCondition_2 z y' hy'
  rw [hν]
  refine (tendstoGtLam_9 hP hℓ hy hn).congr' ?_
  filter_upwards [hℓ] with i hi
  simp only [hi, Nat.Prime.factorization_self (ℓ i).2, Nat.cast_one, one_smul]

private theorem filterLePow {y y' : ℕ → S.A.M.F} (h : S.IntegralIdentityLogCondition y) (h' : S.IntegralIdentityLogCondition y') : ∃ ρ : ℕ → ℕ,
    ∀ᶠ i in (R.U : Filter ℕ), S.A.IsFiniteStepGenerated (y i) ∧ S.A.IsFiniteStepGenerated (y' i) ∧ BinaryForms.IsIntegerStepWithin (y i) (ρ i) ∧ BinaryForms.IsIntegerStepWithin (y' i) (ρ i) ∧
      1 ≤ ρ i ∧ (ρ i : ℝ) ≤ R.J i ∧ S.d.D (y i) ≤ R.J i ^ 3 ∧ S.d.D (y' i) ≤ R.J i ^ 3 := by
  obtain ⟨ρ, lab, hρ⟩ := h.range
  obtain ⟨ρ', lab', hLamBound_4⟩ := h'.range
  refine ⟨fun i => ρ i + ρ' i + 1, ?_⟩
  filter_upwards [sqrtBound_4 ((hρ.add hLamBound_4).add (TransIsBigOCeilLtAddOneTheory.filterIdentity_5 R 1)),
    powBoundInProof_252 (logEqFilter h), powBoundInProof_252 (logEqFilter h')] with i hi hD hD'
  exact ⟨h.fin i, h'.fin i, (lab i).mono (by omega), (lab' i).mono (by omega), by omega,
    by exact_mod_cast hi, hD, hD'⟩

theorem filterConditionGtFin_3 (x z : S.X) : R.FilterCondition fun P => S.valuationLePow_3.HZCondition (.fin P) x z := by
  have hy := S.inlConditionRep x
  have hy' := S.inlConditionRep z
  have prodMulDistribHprod := (IndepCondition.InlCondition.box hy hy').1
  obtain ⟨ρ, hρ⟩ := filterLePow hy.1 hy'.1
  refine ((UltrafilterFilterAtTopUniformOnData.primesIdentity (IndepCondition.scalarColumnImageLeDist hρ)).depGt UltrafilterFilterAtTopUniformOnData.filterConditionGtFin).mono fun P ⟨⟨ℓ, hℓ⟩, hP⟩ => ?_
  intro p
  obtain ⟨n, hn, rfl⟩ := (S.finInProof_3 hP).surj p
  have isOpenMemTarget := hℓ.mono fun i hi => hi.1
  have lim := ((tendstoGtLam_9 hP isOpenMemTarget hy hn).add (tendstoGtLam_9 hP isOpenMemTarget hy' hn)).sub (tendstoGtLam_19 S 1)
  rw [sub_zero] at lim
  refine le_of_tendsto_of_tendsto lim (tendstoGtLam_9 (x := x ⊞ z) hP isOpenMemTarget prodMulDistribHprod hn) ?_
  filter_upwards [hℓ, hρ, TransIsBigOCeilLtAddOneTheory.oneBound_6 R] with i hi hr hJImpl
  obtain ⟨-, hc, -⟩ := hi
  obtain ⟨xEqZero, closeInProof, ly, hHy_3, -⟩ := hr
  have key := S.d.scalarColumnImageBound_3 one_pos xEqZero closeInProof (supportMonomialIff.2 ly) (supportMonomialIff.2 hHy_3) (ℓ i)
    (n i (ℓ i)) (hn.1 i (ℓ i))
  have one := hc.trans (div_le_one_of_le₀ (one_le_pow₀ hJImpl) (sq_nonneg _))
  rw [← add_div, ← sub_div]
  exact div_le_div_of_nonneg_right (by linarith) (sq_nonneg _)

theorem filterConditionGtFin_2 {σ : Type} [Fintype σ] {Z : σ → submoduleProjectiveVarieties} (hZImpl : ConeActMulActionDepthData.FamImpl R Z) :
    R.FilterCondition fun P => S.valuationLePow_3.ScalarColumnImageDepCondition (.fin P) (Set.range (S.K Z)) := by
  obtain ⟨T, isPreconnectedInProof_12, argumentInProof⟩ := TopologicalSpace.exists_countable_dense (σ × Fin R.n → ℝ≥0)
  have mvPolynomialLeCard : R.FilterCondition fun P => ∀ q ∈ T ×ˢ T, S.valuationLePow_3.HZCondition (.fin P) (S.K Z q.1) (S.K Z q.2) :=
    UltrafilterFilterAtTopUniformOnData.FilterCondition.tailGt (isPreconnectedInProof_12.prod isPreconnectedInProof_12) fun q _ => filterConditionGtFin_3 (S.K Z q.1) (S.K Z q.2)
  refine (mvPolynomialLeCard.depGt UltrafilterFilterAtTopUniformOnData.filterConditionGtFin).mono fun P ⟨h, hP⟩ => ?_
  exact ConeActMulActionDepthData.rangeInProof_36 S.valuationLePow_3 hP hZImpl
    (ConeActMulActionDepthData.continuousContinuousId S.valuationLePow_3 hP hZImpl argumentInProof fun a ha b hb => h (a, b) ⟨ha, hb⟩)

end DivAtTopTendstoConstNhdsTheory
end ArithmeticProofFramework.Ultralimits
