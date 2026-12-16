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
  have e : √(9 / 2 * (c / l)) * l ^ 2 = √(9 / 2 * (c / l) * (l ^ 2) ^ 2) := by
    rw [Real.sqrt_mul' (9 / 2 * (c / l)) (by positivity : (0 : ℝ) ≤ (l ^ 2) ^ 2),
      Real.sqrt_sq (by positivity : (0 : ℝ) ≤ l ^ 2)]
  have key : √(9 / 2 * (l ^ 2 * L)) ≤ √(9 / 2 * (c / l)) * l ^ 2 := by
    rw [e]
    refine Real.sqrt_le_sqrt ?_
    have : 9 / 2 * (c / l) * (l ^ 2) ^ 2 = 9 / 2 * (l ^ 2 * (c * l)) := by field_simp
    rw [this]
    gcongr
  have sq : D ^ 2 ≤ (12 * δ * √(9 / 2 * (c / l)) + 9 * (δ / l) ^ 2) * l ^ 2 := by
    have : (12 * δ * √(9 / 2 * (c / l)) + 9 * (δ / l) ^ 2) * l ^ 2 =
        12 * δ * (√(9 / 2 * (c / l)) * l ^ 2) + 9 * δ ^ 2 := by field_simp
    rw [this]
    nlinarith [mul_le_mul_of_nonneg_left key (by positivity : (0 : ℝ) ≤ 12 * δ)]
  calc D ≤ |D| := le_abs_self D
    _ ≤ _ := Real.abs_le_sqrt sq
    _ = _ := by rw [Real.sqrt_mul' _ (sq_nonneg l), Real.sqrt_sq hl.le]

namespace IndepCondition
variable {R : UltrafilterFilterAtTopUniformOnData} (S : IndepCondition R) (q l₁ l₂ : ℕ → ℕ)
def distLeAdd (c : ℝ) : Prop := 0 ≤ c ∧
  ∀ᶠ i in (R.U : Filter ℕ), 3 ≤ q i ∧ Odd (q i) ∧ l₁ i ≠ l₂ i ∧ Real.log (q i) ≤ c * S.lam i
abbrev lamMatrixZMod (v : Fin 3) (i : ℕ) : S.A.M.F := finiteTypeEqSpec S.A (S.lam i) (q i) (l₁ i) (l₂ i) (R.matrixZMod i) v
variable {S q l₁ l₂} {c : ℝ}

theorem distLeAdd.expIdentity (h : S.distLeAdd q l₁ l₂ c) : ∀ᶠ i in (R.U : Filter ℕ),
    ((S.lam i : ℝ≥0) : ℝ) ^ 2 * Real.log (q i) ≤ c * R.sumIffAeval i ^ 3 := by
  filter_upwards [h.2, S.logLeLam_2] with i hi hb
  obtain ⟨-, -, -, hq⟩ := hi
  obtain ⟨-, hlt⟩ := hb
  have h0 : (0 : ℝ) ≤ S.lam i := Nat.cast_nonneg _
  push_cast
  calc (S.lam i : ℝ) ^ 2 * Real.log (q i) ≤ (S.lam i : ℝ) ^ 2 * (c * S.lam i) := by gcongr
    _ = c * (S.lam i : ℝ) ^ 3 := by ring
    _ ≤ c * R.sumIffAeval i ^ 3 := by
      have := h.1
      gcongr

theorem distLeAdd.delta (h : S.distLeAdd q l₁ l₂ c) : ∀ᶠ i in (R.U : Filter ℕ), 0 < R.matrixZMod i ∧
    2 + 2 * (((S.lam i : ℝ≥0) : ℝ) ^ 2 * Real.log (q i)) / R.matrixZMod i ≤ 2 + 2 * c := by
  filter_upwards [h.expIdentity, R.oneLeMatrixZMod] with i hc hb
  obtain ⟨h1, h3, -⟩ := hb
  have hr : (0 : ℝ) < R.matrixZMod i := by exact_mod_cast h1
  refine ⟨by exact_mod_cast hr, ?_⟩
  have : ((S.lam i : ℝ≥0) : ℝ) ^ 2 * Real.log (q i) / R.matrixZMod i ≤ c := by
    rw [div_le_iff₀ hr]
    exact hc.trans (mul_le_mul_of_nonneg_left h3 h.1)
  rw [mul_div_assoc]
  linarith

theorem distLeAdd.submoduleConditionFilter (h : S.distLeAdd q l₁ l₂ c) (v : Fin 3) : S.SubmoduleCondition_8 1 (S.lamMatrixZMod q l₁ l₂ v) ∧
    ∀ᶠ i in (R.U : Filter ℕ),
    ∀ a, SubmoduleSystem.GeneratedBy (stepSubspacesOn PartitionPath.IsFinitelySupportedFiltration S.A.F (filterLab (q i) (l₁ i) (l₂ i))) Unit ((S.lamMatrixZMod q l₁ l₂ v i).step
        a) := by
  have key : ∀ᶠ i in (R.U : Filter ℕ), (S.A.IsFiniteStepGenerated (S.lamMatrixZMod q l₁ l₂ v i) ∧
      BinaryForms.IsIntegerStepWithin (S.lamMatrixZMod q l₁ l₂ v i) (1 * R.matrixZMod i) ∧
      S.d.D (S.lamMatrixZMod q l₁ l₂ v i) ≤ R.sumIffAeval i ^ (22 + 1)) ∧
      ∀ a, SubmoduleSystem.GeneratedBy (stepSubspacesOn PartitionPath.IsFinitelySupportedFiltration S.A.F (filterLab (q i) (l₁ i) (l₂ i))) Unit ((S.lamMatrixZMod q l₁ l₂ v
          i).step a) := by
    filter_upwards [h.2, h.expIdentity, S.tendstoGtLam_11.eventually_ge_atTop 1, R.cBound_7 (S.c₀ * (c + 2)),
        R.cBound_7 1]
      with i hi toIntegerInProof hl1Impl hbig h1
    obtain ⟨hq, -, hNeInProof, -⟩ := hi
    have hl : ((S.lam i : ℕ) : ℝ≥0) ≠ 0 := by
      have : S.lam i ≠ 0 := fun e => by norm_num [e] at hl1Impl
      exact_mod_cast this
    obtain ⟨fin, hD, word⟩ := labBound (ρ := R.matrixZMod i) S.hA hl (dependsOnSubmodule_3 (q := q i) (l₁ :=
        l₁ i) (l₂ := l₂ i) v)
    have idealEqLog := ((labSigmaEqLog S.A.toGaussianGeometry (S.lam i) (q := q i) (l₁ := l₁ i) (l₂ :=
        l₂ i) (by omega) hNeInProof).2 v).1
    rw [filterEqLab] at idealEqLog
    simp only [IndepCondition.lamMatrixZMod, finiteTypeEqSpec, filterEqLab]
    refine ⟨⟨fin, by rw [one_mul]; exact supportMonomialMatrix _ _, ?_⟩, word⟩
    set N := RadialMetricAction.radius (lab S.A.toGaussianGeometry (S.lam i) (submoduleInProof_226 (q i) (l₁ i) (l₂ i) v))
    have C0 := S.hA.nonneg
    have t3Impl : 1 ≤ R.sumIffAeval i ^ 3 := one_le_pow₀ h1
    have hN : N + 1 ≤ (c + 2) * R.sumIffAeval i ^ 3 := by nlinarith [sq_nonneg (N - 1 / 2), h.1, idealEqLog, toIntegerInProof,
        t3Impl]
    calc _ ≤ S.c₀ * (N + 1) := hD
      _ ≤ S.c₀ * ((c + 2) * R.sumIffAeval i ^ 3) := by gcongr
      _ = S.c₀ * (c + 2) * R.sumIffAeval i ^ 3 := by ring
      _ ≤ R.sumIffAeval i ^ (22 + 1) := powBoundInProof_25 hbig h1 (by norm_num)
  exact ⟨key.mono fun _ h => h.1, key.mono fun _ h => h.2⟩

theorem distLeAdd.distEqFilter (h : S.distLeAdd q l₁ l₂ c) : (fun i => dist (massOnePoint S.A (S.lamMatrixZMod q l₁ l₂ · i))
    (labSigma S.A.toGaussianGeometry (S.lam i) (q i) (l₁ i) (l₂ i))) =o[(R.U : Filter ℕ)] fun i => (S.lam i :
        ℝ) := by
  set δ := 2 + 2 * c
  have t0 : Tendsto (fun i => (S.lam i : ℝ)⁻¹) (R.U : Filter ℕ) (𝓝 0) :=
      tendsto_inv_atTop_zero.comp S.tendstoGtLam_11
  have lim : Tendsto (fun i => √(12 * δ * √(9 / 2 * (c / S.lam i)) + 9 * (δ /
      S.lam i) ^ 2)) (R.U : Filter ℕ) (𝓝 0) := by
    have := ((((t0.const_mul c).const_mul (9 / 2)).sqrt.const_mul (12 * δ)).add
      (((t0.const_mul δ).pow 2).const_mul 9)).sqrt
    simpa [div_eq_mul_inv] using this
  rw [isLittleO_iff]
  intro ε hε
  filter_upwards [h.delta, h.2, S.tendstoGtLam_11.eventually_gt_atTop 0,
      lim.eventually (eventually_le_nhds hε)]
    with i hd hi hl hφ
  obtain ⟨hq, ho, hNeInProof, hL⟩ := hi
  have d := distLeLog_5 S.hA hq ho hNeInProof hd.1 hd.2
  have b := dLePow_4 (by exact_mod_cast hl) (by linarith [h.1] : (0 : ℝ) ≤
      δ) (by push_cast; exact hL) d
  push_cast at b
  rw [Real.norm_of_nonneg dist_nonneg, Real.norm_of_nonneg (Nat.cast_nonneg _)]
  exact b.trans (mul_le_mul_of_nonneg_right hφ (Nat.cast_nonneg _))

theorem distLeAdd.aevalIdentity_8 (h : S.distLeAdd q l₁ l₂ c) {y : Fin 3 → ℕ → S.A.M.F} (hy : ∀ v, S.IntegralIdentityLogCondition (y v)) {I : ℕ →
    Finset MixedAlphabetIndex}
    (hI : ∀ i, Disjoint (I i) (filterLab (q i) (l₁ i) (l₂ i)))
    (wyImpl : ∀ i v a, SubmoduleSystem.GeneratedBy (stepSubspacesOn PartitionPath.IsFinitelySupportedFiltration S.A.F (I i)) Unit ((y v i).step a)) {w : Fin 3 →
             S.TorCondition}
    (hw : ∀ v, S.CondSuccCondition (fun p => S.A.reduceFiltration p.2 (y v p.1)) (w v)) :
    S.CondSuccCondition (fun p => resInProof_9 S.A p.2 fun v => w v p ⊞₂ filterInProof_4 (S.A.res p.2) (S.lam p.1) (q p.1) (l₁ p.1)
        (l₂ p.1) v)
      fun p => resInProof_9 S.A p.2 (w · p) ⊞₂ labSigma (S.A.res p.2) (S.lam p.1) (q p.1) (l₁ p.1) (l₂ p.1) :=
          by
  have my := fun v => submoduleCondition_7 (hy v)
  have memSupportIffCoeffSum := fun v => (h.submoduleConditionFilter v).1
  have hw' : ∀ v, (fun p => dist (S.A.reduceFiltration p.2 (y v p.1)) (w v p)) =o[R.filterPrimes] fun p => (S.lam p.1 :
      ℝ) := hw
  have he := ((IsLittleO.sum fun v (_ : v ∈ Finset.univ) => hw' v).const_mul_left 2).add
    ((S.filterPrimesIdentity (6 + 3 * (2 + 2 * c))).add (h.distEqFilter.comp_tendsto R.tendstoFilterPrimes))
  have ty := filterLeOne (by norm_num) my
  have aevalMemSubmodule_2 := filterLeOne (by norm_num) memSupportIffCoeffSum
  have one : ∀ {z : ℕ → S.A.M.F}, (∀ᶠ i in (R.U : Filter ℕ), S.A.IsFiniteStepGenerated (z i) ∧ BinaryForms.IsIntegerStepWithin (z i) (3 *
      (1 * R.matrixZMod i)) ∧
      S.d.D (z i) ≤ R.sumIffAeval i ^ 60) → ∀ᶠ i in (R.U : Filter ℕ), S.A.IsFiniteStepGenerated (z i) ∧ BinaryForms.IsIntegerStepWithin (z i) (3 *
          R.matrixZMod i) ∧
      S.d.D (z i) ≤ R.sumIffAeval i ^ 60 := fun hz => hz.mono fun _ hi => by rwa [one_mul] at hi
  have bound : ∀ᶠ p in R.filterPrimes, dist (resInProof_9 S.A p.2 fun v => w v p ⊞₂ filterInProof_4 (S.A.res p.2) (S.lam p.1) (q
      p.1) (l₁ p.1) (l₂ p.1) v)
      (resInProof_9 S.A p.2 (w · p) ⊞₂ labSigma (S.A.res p.2) (S.lam p.1) (q p.1) (l₁ p.1) (l₂ p.1)) ≤
      2 * ∑ v, dist (S.A.reduceFiltration p.2 (y v p.1)) (w v p) + ((6 + 3 * (2 + 2 * c)) +
        dist (massOnePoint S.A (S.lamMatrixZMod q l₁ l₂ · p.1)) (labSigma S.A.toGaussianGeometry (S.lam p.1) (q p.1) (l₁ p.1)
            (l₂ p.1))) := by
    filter_upwards [R.tendstoFilterPrimes.eventually h.delta, R.tendstoFilterPrimes.eventually h.2,
      R.tendstoFilterPrimes.eventually (eventually_all.2 my),
          R.tendstoFilterPrimes.eventually (eventually_all.2 fun v => (h.submoduleConditionFilter v).2),
      eventually_all.2 fun v => distLeOne_3 (my v).tendstoGtCompletion_2 (memSupportIffCoeffSum v).tendstoGtCompletion_2, ty.2,
      (filterLeOne (le_refl 2) fun v => (my v).box (memSupportIffCoeffSum v)).2, distLeOne_3 (one ty.1) (one aevalMemSubmodule_2.1)]
      with p hd hi hyi hfw h₁ h₄ h₂ h₃
    obtain ⟨hq, -, hNeInProof, -⟩ := hi
    have add := dBoxGt (ρ := R.matrixZMod p.1) (fun v => by simpa using (hyi v).2.1) (fun v => supportMonomialMatrix
        _ _) (hI p.1)
      (wyImpl p.1) hfw
    have := distBound_139 p.2 (y := (y · p.1)) (f := (S.lamMatrixZMod q l₁ l₂ · p.1))
      (u := labSigma S.A.toGaussianGeometry (S.lam p.1) (q p.1) (l₁ p.1) (l₂ p.1)) (f' :=
          filterInProof_4 S.A.toGaussianGeometry (S.lam p.1) (q p.1) (l₁ p.1) (l₂ p.1)) (w := (w · p)) add
      (fun v => (distLeLog_4 (by omega) hNeInProof hd.1 v).trans hd.2) h₁ h₂ h₃ h₄
    simpa only [resEqFilter, resEqLabSigma] using this
  exact IsBigO.trans_isLittleO (.of_bound' (bound.mono fun p hp =>
    (Real.norm_of_nonneg dist_nonneg).trans_le (hp.trans (le_abs_self _)))) he
end IndepCondition

end ArithmeticProofFramework.Ultralimits
