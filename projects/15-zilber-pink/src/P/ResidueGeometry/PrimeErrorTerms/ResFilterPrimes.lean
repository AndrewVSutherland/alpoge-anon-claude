module
public import P.ResidueGeometry.PrimeErrorTerms.IndepCondition
import P.GaussianGeometryEstimates.Ultralimits.DistLePow
import P.ResidueGeometry.PrimeErrorTerms.ExpMemC
import P.GaussianGeometryEstimates.Ultralimits.FilterIdentity

@[expose] public section
open Filter Topology Asymptotics
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.PrimePowerModules.SideWindowsTheory
open Ultralimits RadialMetricAction

theorem matrixEqRange (n : ℕ) (κ : ℝ) (a : Fin n → ℝ≥0) : Ultralimits.eNNRealLeMetric n κ a = Ultralimits.eNNRealLeMetric n 1 a * κ := by
  simp [Ultralimits.eNNRealLeMetric, Finset.sum_mul]

section Prime
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueGeometry.ResidueGaussianGeometry p} {n : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ]

theorem zetaEqMul {ζ : BotStepLinesCases W n} {κ κ₁ : ℝ} {l : ℝ≥0} (h : SubmoduleZModSmulOnePointData ζ κ κ₁ l) {E : σ → MixedSampleSpace → ZMod (p ^ n)}
    (hE : IsUniformLocal fun ω α => E α ω) (a : σ × Fin n → ℝ≥0) :
    radius (ζ E a) ^ 2 = (∑ x, ∑ y, (a x : ℝ) * cardEqT σ n 1 x y * a y) * κ := by
  rw [← RadialMetricAction.matrixEqPow, h.gram E a a hE, Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp only [cardEqT]
  split_ifs <;> ring

theorem addGt_67 {ζ ζ' : BotStepLinesCases W n} {κ κ' e δ r : ℝ} {α γ : σ} (hNeInProof : α ≠ γ) {a : σ × Fin n → ℝ≥0} {k : ℕ}
    (isOpenMemTarget : ∀ E : σ → MixedSampleSpace → ZMod (p ^ n), (IsUniformLocal fun ω α => E α ω) → dist (ζ' E a) (ζ E a) ≤ δ)
    (size : ∀ E : σ → MixedSampleSpace → ZMod (p ^ n), (IsUniformLocal fun ω α => E α ω) → radius (ζ E a) ≤ r)
    (h : ArithmeticCondition_5 ζ κ α γ a k e) :
    ArithmeticCondition_5 ζ' κ' α γ a k (e + (Ultralimits.eNNRealLeMetric n 1 (fun j => a (α, j)) - Ultralimits.eNNRealLeMetric n 1 fun j => a (γ, j)) * (κ - κ') +
      2 * k * (δ * (2 * r + δ))) := by
  intro E N β χ s hE hN hβ hs
  have key := h E N β χ s hE hN hβ hs
  beta_reduce at key ⊢
  have hVolumeBound : ∀ v, IsUniformLocal fun ω δ => Function.update E α (fun ω => E α ω + N v * E γ ω) δ ω := fun v => by
    simpa only [one_mul] using CombToNNRealTheory.updateGt hE hNeInProof isUnit_one (N v)
  have submoduleSpanInProof_53 := CombToNNRealTheory.updateGt hE hNeInProof hβ χ
  have hinj : Function.Injective fun v => onePointAlgebraicClosure (zMod_32 (N v)) := fun v w hvw => hN (by
    simpa [onePointAlgebraicClosure, (algebraMap (ZMod p) (AlgebraicClosure (ZMod p))).injective.eq_iff] using hvw)
  set z := fun v => ζ (Function.update E α fun ω => E α ω + N v * E γ ω) a
  set z' := fun v => ζ' (Function.update E α fun ω => E α ω + N v * E γ ω) a
  set y := ζ (Function.update E α fun ω => β * E α ω + χ * E γ ω) a
  set y' := ζ' (Function.update E α fun ω => β * E α ω + χ * E γ ω) a
  have hδ : 0 ≤ δ := dist_nonneg.trans (isOpenMemTarget E hE)
  have filterLeB : ∀ {x x' : W.M.F}, dist x' x ≤ δ → RadialMetricAction.radius x ≤ r → RadialMetricAction.radius x' ≤ r + δ := fun {x x'} hd hx =>
    show dist x' 0 ≤ r + δ from ((dist_triangle x' x 0).trans (add_le_add hd hx)).trans_eq (add_comm _ _)
  obtain ⟨hd, -⟩ := distBound_22 W.mass p hinj z z' (onePointAlgebraicClosure s)
  obtain ⟨-, hn⟩ := distBound_22 W.mass p hinj z' z (onePointAlgebraicClosure s)
  have hd' : dist (evalIdentity_7 p (fun v => onePointAlgebraicClosure (zMod_32 (N v))) z (onePointAlgebraicClosure s)) (evalIdentity_7 p (fun v => onePointAlgebraicClosure (zMod_32 (N v))) z' (onePointAlgebraicClosure s)) ≤ k * δ :=
    hd.trans ((Finset.sum_le_sum fun v _ => (dist_comm (z v) (z' v)).le.trans (isOpenMemTarget _ (hVolumeBound v))).trans_eq (by simp))
  have hn' : RadialMetricAction.radius (evalIdentity_7 p (fun v => onePointAlgebraicClosure (zMod_32 (N v))) z' (onePointAlgebraicClosure s)) ≤ k * (r + δ) :=
    hn.trans ((Finset.sum_le_sum fun v _ => filterLeB (isOpenMemTarget _ (hVolumeBound v)) (size _ (hVolumeBound v))).trans_eq (by simp [mul_add]))
  have q₁ := RadialMetricAction.matrixLeDist_3 (evalIdentity_7 p (fun v => onePointAlgebraicClosure (zMod_32 (N v))) z (onePointAlgebraicClosure s)) (evalIdentity_7 p (fun v => onePointAlgebraicClosure (zMod_32 (N v))) z' (onePointAlgebraicClosure s)) y 0
  have q₂ := RadialMetricAction.matrixLeDist_3 (evalIdentity_7 p (fun v => onePointAlgebraicClosure (zMod_32 (N v))) z' (onePointAlgebraicClosure s)) 0 y y'
  simp only [RadialMetricAction.matrixEqZero, RadialMetricAction.matrixEqZero_2, sub_zero, add_zero] at q₁ q₂
  change _ ≤ _ * RadialMetricAction.radius y at q₁
  change _ ≤ RadialMetricAction.radius _ * _ at q₂
  have hy : RadialMetricAction.radius y ≤ r := size _ submoduleSpanInProof_53
  have hyyImpl : dist y y' ≤ δ := (dist_comm y y').le.trans (isOpenMemTarget _ submoduleSpanInProof_53)
  have hk : (0 : ℝ) ≤ k := k.cast_nonneg
  have hr : 0 ≤ r := (RadialMetricAction.valueNonneg _).trans hy
  have m₁ := mul_le_mul hd' hy (RadialMetricAction.valueNonneg _) (mul_nonneg hk hδ)
  have m₂ := mul_le_mul hn' hyyImpl dist_nonneg (mul_nonneg hk (by linarith))
  have u := size E hE
  have u' := filterLeB (isOpenMemTarget E hE) u
  have mvPolynomialEqDet : |RadialMetricAction.radius (ζ' E a) - RadialMetricAction.radius (ζ E a)| ≤ δ := (abs_dist_sub_le _ _ 0).trans (isOpenMemTarget E hE)
  rw [abs_le] at mvPolynomialEqDet
  have sq : RadialMetricAction.radius (ζ' E a) ^ 2 - RadialMetricAction.radius (ζ E a) ^ 2 ≤ δ * (2 * r + δ) := by
    nlinarith [RadialMetricAction.valueNonneg (ζ E a), RadialMetricAction.valueNonneg (ζ' E a)]
  have hMulLeMulOfNonnegLeftIdentity_62 := mul_le_mul_of_nonneg_left sq hk
  rw [matrixEqRange n κ, matrixEqRange n κ] at key
  rw [matrixEqRange n κ', matrixEqRange n κ']
  linarith

private theorem leTransPrime {ζ : BotStepLinesCases W n} {κ : ℝ} {α γ : σ} {a : σ × Fin n → ℝ≥0} {k : ℕ} {e e' : ℝ}
    (h : ArithmeticCondition_5 ζ κ α γ a k e) (he : e ≤ e') : ArithmeticCondition_5 ζ κ α γ a k e' :=
  fun E N β χ s h₁ h₂ h₃ h₄ => le_trans (by linarith) (h E N β χ s h₁ h₂ h₃ h₄)
end Prime

variable {R : UltrafilterFilterAtTopUniformOnData} (S : IndepCondition R) {ζ : ∀ p : ℕ × Nat.Primes, BotStepLinesCases (p := p.2) (S.A.res p.2) R.n}

abbrev resFilterPrimes (ζ : ∀ p : ℕ × Nat.Primes, BotStepLinesCases (p := p.2) (S.A.res p.2) R.n) : Prop :=
  ∀ ε > 0, ∀ᶠ p in R.filterPrimes, ∀ {σ : Type} [Fintype σ] [DecidableEq σ]
    (E : σ → MixedSampleSpace → ZMod ((p.2 : ℕ) ^ R.n)) (a : σ × Fin R.n → ℝ≥0), IsUniformLocal (fun ω α => E α ω) →
    dist (ζ p E a) (S.ζ p E a) ≤ ε * (∑ q, (a q : ℝ)) * S.lam p.1

theorem lamBound_41 {σ : Type} [Fintype σ] [DecidableEq σ] (a : σ × Fin R.n → ℝ≥0) : ∃ c : ℝ, ∀ᶠ p in R.filterPrimes,
    ∀ E : σ → MixedSampleSpace → ZMod ((p.2 : ℕ) ^ R.n), (IsUniformLocal fun ω α => E α ω) → radius (S.ζ p E a) ≤ c * S.lam p.1 := by
  have hk : ∀ᶠ p in R.filterPrimes, 0 < S.mvPolynomialIff p.1 ∧ S.mvPolynomialIff p.1 ≤ (S.κ + 1) * (S.lam p.1 : ℝ) ^ 2 := by
    filter_upwards [(S.hTendstoGtLam.comp R.tendstoFilterPrimes).eventually (Ioo_mem_nhds S.hValuePos_7 (lt_add_one S.κ)),
      IsBigOReflAsymptoticsTheory.lamStrictBound (S := S)] with p hp hl
    have e : S.mvPolynomialIff p.1 = S.mvPolynomialIff p.1 / (S.lam p.1 : ℝ) ^ 2 * (S.lam p.1 : ℝ) ^ 2 := (div_mul_cancel₀ _ (by positivity)).symm
    rw [e]
    exact ⟨mul_pos hp.1 (by positivity), mul_le_mul_of_nonneg_right hp.2.le (by positivity)⟩
  obtain ⟨G, hG⟩ : ∃ G, ∑ x, ∑ y, (a x : ℝ) * cardEqT σ R.n 1 x y * a y = G := ⟨_, rfl⟩
  refine ⟨√(max G 0 * (S.κ + 1)), ?_⟩
  filter_upwards [S.lamInProof_3, hk, IsBigOReflAsymptoticsTheory.lamStrictBound (S := S)] with p hz hkp hl E hE
  have hsq : RadialMetricAction.radius (S.ζ p E a) ^ 2 ≤ max G 0 * (S.κ + 1) * (S.lam p.1 : ℝ) ^ 2 := by
    rw [zetaEqMul hz hE a, hG, mul_assoc]
    exact (mul_le_mul_of_nonneg_right (le_max_left G 0) hkp.1.le).trans
      (mul_le_mul_of_nonneg_left hkp.2 (le_max_right G 0))
  calc RadialMetricAction.radius (S.ζ p E a) = √(RadialMetricAction.radius (S.ζ p E a) ^ 2) := (Real.sqrt_sq (RadialMetricAction.valueNonneg _)).symm
    _ ≤ √(max G 0 * (S.κ + 1) * (S.lam p.1 : ℝ) ^ 2) := Real.sqrt_le_sqrt hsq
    _ = _ := by rw [Real.sqrt_mul' _ (sq_nonneg _), Real.sqrt_sq hl.le]

variable {S}

theorem filterPrimesLam {mvPolynomialIff : ℕ → ℝ} (lim : Tendsto (fun i => mvPolynomialIff i / (S.lam i : ℝ) ^ 2) (R.U : Filter ℕ) (𝓝 S.κ))
    (isOpenMemTarget : resFilterPrimes S ζ) {σ : Type} [Fintype σ] [DecidableEq σ] {α γ : σ} {a : σ × Fin R.n → ℝ≥0} (k : ℕ) {ε : ℝ}
    (hNeInProof : α ≠ γ) (ha : SubMembershipCondition (fun j => a (α, j)) fun j => a (γ, j)) (hε : 0 < ε) :
    ∀ᶠ p in R.filterPrimes, ArithmeticCondition_5 (ζ p) (mvPolynomialIff p.1) α γ a k (ε * (S.lam p.1 : ℝ) ^ 2) := by
  obtain ⟨c, hc⟩ := lamBound_41 S a
  obtain ⟨mulBoundInProof, hsa⟩ : ∃ mulBoundInProof, ∑ q, (a q : ℝ) = mulBoundInProof := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D, (Ultralimits.eNNRealLeMetric R.n 1 fun j => a (α, j)) - Ultralimits.eNNRealLeMetric R.n 1 (fun j => a (γ, j)) = D :=
    ⟨_, rfl⟩
  have hMulBoundEqSumNonneg : 0 ≤ mulBoundInProof := hsa ▸ Finset.sum_nonneg fun q _ => (a q).2
  obtain ⟨M, hM⟩ : ∃ M, 2 * k * mulBoundInProof * (2 * |c| + mulBoundInProof) + 1 = M := ⟨_, rfl⟩
  have M0 : 0 < M := hM ▸ by positivity
  obtain ⟨η, hη⟩ : ∃ η, min 1 (ε / (4 * M)) = η := ⟨_, rfl⟩
  have hValuePos_3 : 0 < η := hη ▸ lt_min one_pos (by positivity)
  have hOneBound_26 : η ≤ 1 := hη ▸ min_le_left _ _
  have hMulEqBy_261 : η * M ≤ ε / 4 := by
    have h := hη ▸ min_le_right 1 (ε / (4 * M))
    rw [le_div_iff₀ (by positivity)] at h
    linarith
  have hdiff := (((S.hTendstoGtLam.sub lim).const_mul D).comp R.tendstoFilterPrimes).eventually
    (gt_mem_nhds (show D * (S.κ - S.κ) < ε / 4 by rw [sub_self, mul_zero]; positivity))
  filter_upwards [S.rangeInProof_3 α γ a k (ε / 2) hNeInProof ha (by positivity), isOpenMemTarget η hValuePos_3, hc, IsBigOReflAsymptoticsTheory.lamStrictBound (S := S),
    hdiff] with p hcb valuationAlgebraMap_5 hcp hl hs
  have size : ∀ E : σ → MixedSampleSpace → ZMod ((p.2 : ℕ) ^ R.n), (IsUniformLocal fun ω α => E α ω) →
      RadialMetricAction.radius (S.ζ p E a) ≤ |c| * S.lam p.1 :=
    fun E hE => (hcp E hE).trans (mul_le_mul_of_nonneg_right (le_abs_self c) hl.le)
  refine leTransPrime (addGt_67 hNeInProof (fun E hE => valuationAlgebraMap_5 E a hE) size hcb) ?_
  rw [hsa, hD]
  set l : ℝ := (S.lam p.1 : ℝ)
  have e₁ : D * (S.mvPolynomialIff p.1 - mvPolynomialIff p.1) = D * (S.mvPolynomialIff p.1 / l ^ 2 - mvPolynomialIff p.1 / l ^ 2) * l ^ 2 := by
    field_simp
  have m₁ : D * (S.mvPolynomialIff p.1 - mvPolynomialIff p.1) ≤ ε / 4 * l ^ 2 := e₁ ▸ mul_le_mul_of_nonneg_right hs.le (by positivity)
  have mvPolynomialInProof : (0 : ℝ) ≤ k := k.cast_nonneg
  have m₂ : 2 * k * mulBoundInProof * (2 * |c| + η * mulBoundInProof) ≤ M := by
    have : η * mulBoundInProof ≤ mulBoundInProof := mul_le_of_le_one_left hMulBoundEqSumNonneg hOneBound_26
    have : 0 ≤ 2 * k * mulBoundInProof := by positivity
    nlinarith
  have m₃ : 2 * k * (η * mulBoundInProof * l * (2 * (|c| * l) + η * mulBoundInProof * l)) ≤ ε / 4 * l ^ 2 :=
    calc _ = η * (2 * k * mulBoundInProof * (2 * |c| + η * mulBoundInProof)) * l ^ 2 := by ring
      _ ≤ η * M * l ^ 2 := by gcongr
      _ ≤ ε / 4 * l ^ 2 := by gcongr
  linarith

theorem distEqFilterPrimes_2 (isOpenMemTarget : resFilterPrimes S ζ) {E : ∀ p : ℕ × Nat.Primes, Unit → MixedSampleSpace → ZMod ((p.2 : ℕ) ^ R.n)}
    (hE : ∀ᶠ p in R.filterPrimes, IsUniformLocal fun ω α => E p α ω) (j : Fin R.n) :
    (fun p => dist (ζ p (E p) (Pi.single ((), j) 1)) (S.ζ p (E p) (Pi.single ((), j) 1))) =o[R.filterPrimes]
      fun p => (S.lam p.1 : ℝ) := by
  refine IsLittleO.of_bound fun ⦃c⦄ hc => ?_
  filter_upwards [isOpenMemTarget c hc, hE] with p hp hMaxEqBy
  have h := hp (E p) (Pi.single ((), j) 1) hMaxEqBy
  have one : ∑ q, ((Pi.single (M := fun _ => ℝ≥0) ((), j) 1 q : ℝ≥0) : ℝ) = 1 := by
    simp [Pi.single_apply, apply_ite (fun x : ℝ≥0 => (x : ℝ))]
  rw [one, mul_one] at h
  rwa [Real.norm_of_nonneg dist_nonneg, Real.norm_of_nonneg (Nat.cast_nonneg _)]

theorem distEqFilterPrimes (isOpenMemTarget : resFilterPrimes S ζ) {E : ∀ p : ℕ × Nat.Primes, Unit → MixedSampleSpace → ZMod ((p.2 : ℕ) ^ R.n)}
    (hE : ∀ᶠ p in R.filterPrimes, IsUniformLocal fun ω α => E p α ω) {j : Fin R.n} {w : ∀ p : ℕ × Nat.Primes, (S.A.res p.2).M.F}
    (red : (fun p => dist (w p) (S.ζ p (E p) (Pi.single ((), j) 1))) =o[R.filterPrimes] fun p => (S.lam p.1 : ℝ)) :
    (fun p => dist (w p) (ζ p (E p) (Pi.single ((), j) 1))) =o[R.filterPrimes] fun p => (S.lam p.1 : ℝ) := by
  refine (IsBigO.of_bound 1 (Eventually.of_forall fun p => ?_)).trans_isLittleO (red.add (distEqFilterPrimes_2 isOpenMemTarget hE j))
  rw [one_mul, Real.norm_of_nonneg dist_nonneg, Real.norm_of_nonneg (add_nonneg dist_nonneg dist_nonneg)]
  exact dist_triangle_right _ _ _

end ArithmeticProofFramework.PrimePowerModules.SideWindowsTheory
