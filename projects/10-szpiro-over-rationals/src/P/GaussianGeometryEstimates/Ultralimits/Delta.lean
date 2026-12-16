module

public import P.GaussianGeometryEstimates.Ultralimits.Forms

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace ArithmeticProofFramework.Ultralimits
open RadialMetricAction

theorem dLePow_4 {D δ c l L : ℝ} (hl : 0 < l) (hδ : 0 ≤ δ) (hL : L ≤ c * l)
    (h : D ^ 2 ≤ 12 * δ * √(9 / 2 * (l ^ 2 * L)) + 9 * δ ^ 2) :
    D ≤ √(12 * δ * √(9 / 2 * (c / l)) + 9 * (δ / l) ^ 2) * l := by
  have s : √(9 / 2 * (l ^ 2 * L)) ≤ √(9 / 2 * (c / l)) * l ^ 2 := by
    rw [← Real.sqrt_sq (sq_nonneg l), ← Real.sqrt_mul' _ (sq_nonneg _), Real.sqrt_sq (sq_nonneg l)]
    refine Real.sqrt_le_sqrt ?_
    calc 9 / 2 * (l ^ 2 * L) ≤ 9 / 2 * (l ^ 2 * (c * l)) := by gcongr
      _ = _ := by field_simp
  calc D ≤ √((12 * δ * √(9 / 2 * (c / l)) + 9 * (δ / l) ^ 2) * l ^ 2) := by
        refine Real.le_sqrt_of_sq_le (h.trans ?_)
        have : 9 * (δ / l) ^ 2 * l ^ 2 = 9 * δ ^ 2 := by field_simp
        nlinarith [mul_le_mul_of_nonneg_left s hδ]
    _ = _ := by rw [Real.sqrt_mul' _ (sq_nonneg l), Real.sqrt_sq hl.le]

namespace IndepCondition
variable {R : UltrafilterFilterAtTopUniformOnData} (S : IndepCondition R) (q l₁ l₂ : ℕ → ℕ)
def distLeAdd (c : ℝ) : Prop := 0 ≤ c ∧
  ∀ᶠ i in (R.U : Filter ℕ), 3 ≤ q i ∧ Odd (q i) ∧ l₁ i ≠ l₂ i ∧ Real.log (q i) ≤ c * S.lam i
abbrev lamMatrixZMod (v : Fin 3) (i : ℕ) : S.A.M.F := finiteTypeEqSpec S.A (S.lam i) (q i) (l₁ i) (l₂ i) (R.matrixZMod i) v
variable {S q l₁ l₂} {c : ℝ}

theorem distLeAdd.expIdentity (h : S.distLeAdd q l₁ l₂ c) : ∀ᶠ i in (R.U : Filter ℕ),
    ((S.lam i : ℝ≥0) : ℝ) ^ 2 * Real.log (q i) ≤ c * R.sumIffAeval i ^ 3 := by
  filter_upwards [h.2, S.logLeLam_2] with i ⟨_, _, _, hq⟩ ⟨_, hl⟩
  have := h.1
  rw [NNReal.coe_natCast]
  calc (S.lam i : ℝ) ^ 2 * Real.log (q i) ≤ S.lam i ^ 2 * (c * S.lam i) := by gcongr
    _ = c * S.lam i ^ 3 := by ring
    _ ≤ _ := by gcongr

theorem distLeAdd.delta (h : S.distLeAdd q l₁ l₂ c) : ∀ᶠ i in (R.U : Filter ℕ), 0 < R.matrixZMod i ∧
    2 + 2 * (((S.lam i : ℝ≥0) : ℝ) ^ 2 * Real.log (q i)) / R.matrixZMod i ≤ 2 + 2 * c := by
  filter_upwards [h.expIdentity, R.oneLeMatrixZMod] with i hc ⟨r₁, r₂, _⟩
  have := mul_le_mul_of_nonneg_left r₂ h.1
  refine ⟨r₁, add_le_add le_rfl ?_⟩
  rw [div_le_iff₀ (by exact_mod_cast r₁)]
  linarith

theorem distLeAdd.submoduleConditionFilter (h : S.distLeAdd q l₁ l₂ c) (v : Fin 3) : S.SubmoduleCondition_8 1 (S.lamMatrixZMod q l₁ l₂ v) ∧ ∀ᶠ i in (R.U : Filter ℕ),
    ∀ a, SubmoduleSystem.GeneratedBy (stepSubspacesOn PartitionPath.IsFinitelySupportedFiltration S.A.F (filterLab (q i) (l₁ i) (l₂ i))) Unit ((S.lamMatrixZMod q l₁ l₂ v i).step a) := by
  refine (eventually_and.1 ?_ :)
  filter_upwards [h.2, h.expIdentity, S.tendstoGtLam_11.eventually_gt_atTop 0, R.cBound_7 c, R.cBound_7 (2 * S.c₀), R.cBound_7 1] with
    i ⟨q3Impl, _, hl, _⟩ hc analyticAtInProof algebraMapIdentity_3 hcInProof_4 t1
  obtain ⟨f, hD, w⟩ := labBound (ρ := R.matrixZMod i) (l := S.lam i) S.hA (by exact_mod_cast analyticAtInProof.ne')
    (dependsOnSubmodule_3 (q := q i) (l₁ := l₁ i) (l₂ := l₂ i) v)
  rw [← filterEqLab] at f hD w
  refine ⟨⟨f, by rw [one_mul]; exact supportMonomialMatrix _ _, hD.trans ?_⟩, w⟩
  have finrankEqProd : RadialMetricAction.radius (filterInProof_4 S.A.toGaussianGeometry (S.lam i) (q i) (l₁ i) (l₂ i) v) ≤ R.sumIffAeval i ^ 2 := by
    refine (pow_le_pow_iff_left₀ (valueNonneg _) (by positivity) two_ne_zero).1 ?_
    rw [((labSigmaEqLog _ _ (by omega) hl).2 v).1, ← pow_mul]
    exact hc.trans (powBoundInProof_25 algebraMapIdentity_3 t1 (by norm_num))
  have c0 := S.hA.nonneg
  calc _ ≤ S.c₀ * (R.sumIffAeval i ^ 2 + R.sumIffAeval i ^ 2) := by gcongr; exact one_le_pow₀ t1
    _ = 2 * S.c₀ * R.sumIffAeval i ^ 2 := by ring
    _ ≤ _ := powBoundInProof_25 hcInProof_4 t1 (by norm_num)

theorem distLeAdd.distEqFilter (h : S.distLeAdd q l₁ l₂ c) : (fun i => dist (massOnePoint S.A (S.lamMatrixZMod q l₁ l₂ · i))
    (labSigma S.A.toGaussianGeometry (S.lam i) (q i) (l₁ i) (l₂ i))) =o[(R.U : Filter ℕ)] fun i => (S.lam i : ℝ) := by
  have lim : Tendsto (fun i => √(12 * (2 + 2 * c) * √(9 / 2 * (c / S.lam i)) + 9 * ((2 + 2 * c) / S.lam i) ^ 2))
      (R.U : Filter ℕ) (𝓝 0) := by
    have h₁ := S.tendstoGtLam_11.const_div_atTop c
    have h₂ := S.tendstoGtLam_11.const_div_atTop (2 + 2 * c)
    simpa using ((((h₁.const_mul (9 / 2)).sqrt.const_mul (12 * (2 + 2 * c))).add ((h₂.pow 2).const_mul 9)).sqrt)
  refine isLittleO_iff.2 fun ε hε => ?_
  filter_upwards [h.2, h.delta, S.tendstoGtLam_11.eventually_gt_atTop 0, lim.eventually_le_const hε] with
    i ⟨q3Impl, odd, hl, hq⟩ ⟨r, hδ⟩ analyticAtInProof small
  rw [Real.norm_of_nonneg dist_nonneg, Real.norm_natCast]
  exact (dLePow_4 analyticAtInProof (by linarith [h.1]) hq (distLeLog_5 S.hA q3Impl odd hl r hδ)).trans (by gcongr)

theorem distLeAdd.aevalIdentity_8 (h : S.distLeAdd q l₁ l₂ c) {y : Fin 3 → ℕ → S.A.M.F} (hy : ∀ v, S.IntegralIdentityLogCondition (y v)) {I : ℕ → Finset MixedAlphabetIndex}
    (hI : ∀ i, Disjoint (I i) (filterLab (q i) (l₁ i) (l₂ i)))
    (wyImpl : ∀ i v a, SubmoduleSystem.GeneratedBy (stepSubspacesOn PartitionPath.IsFinitelySupportedFiltration S.A.F (I i)) Unit ((y v i).step a)) {w : Fin 3 → S.TorCondition}
    (hw : ∀ v, S.CondSuccCondition (fun p => S.A.reduceFiltration p.2 (y v p.1)) (w v)) :
    S.CondSuccCondition (fun p => resInProof_9 S.A p.2 fun v => w v p ⊞₂ filterInProof_4 (S.A.res p.2) (S.lam p.1) (q p.1) (l₁ p.1) (l₂ p.1) v)
      fun p => resInProof_9 S.A p.2 (w · p) ⊞₂ labSigma (S.A.res p.2) (S.lam p.1) (q p.1) (l₁ p.1) (l₂ p.1) := by
  have my := fun v => submoduleCondition_7 (hy v)
  have memSupportIffCoeffSum := fun v => (h.submoduleConditionFilter v).1
  have add : ∀ᶠ i in (R.U : Filter ℕ), massOnePoint S.A (fun v => y v i ⊞₂ S.lamMatrixZMod q l₁ l₂ v i) =
      massOnePoint S.A (y · i) ⊞₂ massOnePoint S.A (S.lamMatrixZMod q l₁ l₂ · i) := by
    filter_upwards [eventually_all.2 my, eventually_all.2 memSupportIffCoeffSum, eventually_all.2 fun v => (h.submoduleConditionFilter v).2] with i my memSupportIffCoeffSum wf
    exact dBoxGt (fun v => (my v).2.1) (fun v => (memSupportIffCoeffSum v).2.1) (hI i) (wyImpl i) wf
  have h₁ := eventually_all.2 fun v => distLeOne_3 (my v).tendstoGtCompletion_2 (memSupportIffCoeffSum v).tendstoGtCompletion_2
  have h₂ := (filterLeOne le_rfl fun v => (my v).box (memSupportIffCoeffSum v)).2
  obtain ⟨ty, h₄⟩ := filterLeOne one_le_two my
  have aevalMemSubmodule_2 := (filterLeOne one_le_two memSupportIffCoeffSum).1
  simp only [one_mul] at ty aevalMemSubmodule_2
  have h₃ := distLeOne_3 ty aevalMemSubmodule_2
  have small : (fun p : ℕ × Nat.Primes => 2 * ∑ v, dist (S.A.reduceFiltration p.2 (y v p.1)) (w v p) + (6 + 3 * (2 + 2 * c) +
      dist (massOnePoint S.A (S.lamMatrixZMod q l₁ l₂ · p.1)) (labSigma S.A.toGaussianGeometry (S.lam p.1) (q p.1) (l₁ p.1) (l₂ p.1))))
      =o[R.filterPrimes] fun p => (S.lam p.1 : ℝ) :=
    ((IsLittleO.fun_sum fun v _ => hw v).const_mul_left 2).add
      ((S.filterPrimesIdentity _).add (h.distEqFilter.comp_tendsto R.tendstoFilterPrimes))
  refine IsBigO.trans_isLittleO (IsBigO.of_bound 1 ?_) small
  filter_upwards [h₁, h₂, h₃, h₄, R.tendstoFilterPrimes.eventually (add.and (h.2.and h.delta))] with
    p h₁ h₂ h₃ h₄ ⟨add, ⟨q3Impl, _, hl, _⟩, r, hδ⟩
  rw [one_mul, Real.norm_of_nonneg dist_nonneg, ← resEqLabSigma]
  simp only [← resEqFilter]
  exact (distBound_139 p.2 add (fun v => (distLeLog_4 (by omega) hl r v).trans hδ) h₁ h₂ h₃ h₄).trans (le_abs_self _)
end IndepCondition

end ArithmeticProofFramework.Ultralimits
