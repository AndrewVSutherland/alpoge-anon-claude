module

public import P.FrobeniusLocalAnalysis.PrimeSupportAssembly.ShiftLastCoord
public import P.FrobeniusLocalAnalysis.FrameWeightProfiles.LogToNNReal

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace ArtinLSeries.NEqNumLeTheory

open ZeroFreeHalfPlane ZeroFreeHalfPlane.Field ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem measurableInProof_29 {η : ℝ} (hη : 0 < η) {f : ℝ → ℝ}
    (hf : ∀ u u', ⌊u / η⌋ = ⌊u' / η⌋ → f u = f u') : Measurable f := by
  have h : f = (fun j : ℤ => f (j * η)) ∘ (fun u => ⌊u / η⌋) := by
    funext u
    show f u = f (⌊u / η⌋ * η)
    exact hf _ _ (by simp [hη.ne'])
  rw [h]
  exact measurable_from_top.comp ((measurable_id.div_const η).floor)

theorem measurableLog {a₀ η : ℝ} (hη : 0 < η) {f : ℝ → ℝ}
    (hf : ∀ u u', ⌊u / η⌋ = ⌊u' / η⌋ → f u = f u') (d : ℕ) : Measurable (logInProof_63 a₀ f d) := by
  have hg : Measurable fun μ : ℝ => f (Real.log (a₀ / μ)) :=
    (measurableInProof_29 hη hf).comp (Real.measurable_log.comp (measurable_const.div measurable_id))
  unfold logInProof_63
  exact Measurable.ite ((measurableSet_lt measurable_const measurable_id).inter
    (measurableSet_lt measurable_const hg)) measurable_const measurable_const

theorem logEqSub (g : TendstoFinsetSumCondition) {a₀ : ℝ} (ha : a₀ = g.β * Real.exp (g.K * g.η)) {i : ℕ}
    {μ : ℝ} (hμ : μ ∈ g.tendstoGtElimDistinct i) : ⌊Real.log (a₀ / μ) / g.η⌋ = (g.K : ℤ) - i - 1 := by
  obtain ⟨h1, h2⟩ := hμ
  have hβ := g.hValuePos
  have hη := g.hValuePos_2
  have hμ0 : 0 < μ := lt_trans (by positivity) h1
  have hl : Real.log (a₀ / μ) = Real.log g.β + g.K * g.η - Real.log μ := by
    rw [ha, Real.log_div (by positivity) hμ0.ne', Real.log_mul hβ.ne' (Real.exp_pos _).ne',
      Real.log_exp]
  have l1 : Real.log g.β + i * g.η < Real.log μ := by
    have := Real.log_lt_log (by positivity) h1
    rwa [Real.log_mul hβ.ne' (Real.exp_pos _).ne', Real.log_exp] at this
  have l2Impl : Real.log μ ≤ Real.log g.β + (i + 1) * g.η := by
    have := Real.log_le_log hμ0 h2
    rwa [Real.log_mul hβ.ne' (Real.exp_pos _).ne', Real.log_exp] at this
  rw [Int.floor_eq_iff, hl]
  push_cast
  constructor
  · rw [le_div_iff₀ hη]; nlinarith
  · rw [div_lt_iff₀ hη]; nlinarith

theorem logStrictBound_20 (g : TendstoFinsetSumCondition) {a₀ : ℝ} (ha : a₀ = g.β * Real.exp (g.K * g.η)) {μ : ℝ} (hμ0 : 0 < μ)
    (hoff : ∀ i < g.K, μ ∉ g.tendstoGtElimDistinct i) : Real.log (a₀ / μ) < 0 ∨ g.K * g.η ≤ Real.log (a₀ / μ) := by
  by_contra hc
  push_neg at hc
  obtain ⟨hu0, hu1⟩ := hc
  have hβ := g.hValuePos
  have hη := g.hValuePos_2
  have ha0 : 0 < a₀ := by rw [ha]; positivity
  have hexpImpl : Real.exp (Real.log (a₀ / μ)) = a₀ / μ := Real.exp_log (div_pos ha0 hμ0)
  generalize hu : Real.log (a₀ / μ) = u at hu0 hu1 hexpImpl
  have hj1 : (⌊u / g.η⌋₊ : ℝ) ≤ u / g.η := Nat.floor_le (div_nonneg hu0 hη.le)
  have hj2 : u / g.η < ⌊u / g.η⌋₊ + 1 := Nat.lt_floor_add_one _
  have hJLeK : ⌊u / g.η⌋₊ < g.K := by
    rw [Nat.floor_lt (div_nonneg hu0 hη.le), div_lt_iff₀ hη]; exact hu1
  apply hoff (g.K - 1 - ⌊u / g.η⌋₊) (by omega)
  have hμ : μ = g.β * Real.exp (g.K * g.η - u) := by
    rw [Real.exp_sub, ← mul_div_assoc, ← ha, hexpImpl]
    field_simp
  have hcast : ((g.K - 1 - ⌊u / g.η⌋₊ : ℕ) : ℝ) = g.K - 1 - ⌊u / g.η⌋₊ := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; simp
  rw [le_div_iff₀ hη] at hj1
  rw [div_lt_iff₀ hη] at hj2
  unfold TendstoFinsetSumCondition.tendstoGtElimDistinct
  rw [hμ, hcast]
  constructor
  · exact mul_lt_mul_of_pos_left (Real.exp_lt_exp.2 (by nlinarith)) hβ
  · exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by nlinarith)) hβ.le

theorem measurableConditionLeOne_10 (g : TendstoFinsetSumCondition) {a₀ : ℝ} (ha : a₀ = g.β * Real.exp (g.K * g.η)) {m : ℕ} {f : ℝ → ℝ}
    (hcell : ∀ u u', ⌊u / g.η⌋ = ⌊u' / g.η⌋ → f u = f u') (hle : ∀ u, f u ≤ m)
    (hzeroImpl : ∀ u, u < 0 ∨ g.K * g.η ≤ u → f u ≤ 0) :
    MeasurableCondition m (logInProof_63 a₀ f) ∧ g.LamCondition (logInProof_63 a₀ f) ∧ ∀ d μ, logInProof_63 a₀ f d μ ≤ 1 := by
  have h1 : ∀ d μ, logInProof_63 a₀ f d μ ≤ 1 := by
    intro d μ; unfold logInProof_63; split_ifs <;> simp
  refine ⟨⟨fun d => measurableLog g.hValuePos_2 hcell d, ⟨1, h1⟩, ?_, ?_⟩, ⟨?_, ?_⟩, h1⟩
  · intro d μ
    unfold logInProof_63
    by_cases h2 : 0 < μ ∧ (d : ℝ) < f (Real.log (a₀ / μ))
    · rw [if_pos h2]; split_ifs <;> simp
    · rw [if_neg h2, if_neg]
      rintro ⟨h3, h4⟩
      exact h2 ⟨h3, by push_cast at h4; linarith⟩
  · intro d hd
    funext μ
    unfold logInProof_63
    rw [if_neg]
    · rfl
    rintro ⟨_, h⟩
    have e1 := hle (Real.log (a₀ / μ))
    have e2 : (m : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  · intro d i _ μ hμ μ' hμ'
    have hβ := g.hValuePos
    have hp : 0 < μ := lt_trans (by positivity) hμ.1
    have hp' : 0 < μ' := lt_trans (by positivity) hμ'.1
    unfold logInProof_63
    rw [hcell _ _ ((logEqSub g ha hμ).trans (logEqSub g ha hμ').symm)]
    simp [hp, hp']
  · intro d μ hoff
    unfold logInProof_63
    rw [if_neg]
    rintro ⟨hp, h⟩
    have e1 := hzeroImpl _ (logStrictBound_20 g ha hp hoff)
    have e2 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    linarith

theorem polyIdentity_10 {η : ℝ} (hη : 0 < η) {M : ℕ} (hM : 0 < M) (ψ : ℕ → ℝ) (s : ℕ) {u u' : ℝ}
    (h : ⌊u / (η / M)⌋ = ⌊u' / (η / M)⌋) : polyInProof η ψ s u = polyInProof η ψ s u' := by
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have e1 : ∀ v : ℝ, v / (η / M) = v / η * M := fun v => by field_simp
  have key : ∀ v : ℝ, ((s * M : ℕ) : ℤ) ≤ ⌊v / (η / M)⌋ ↔ (s : ℝ) * η ≤ v := by
    intro v
    rw [Int.le_floor, e1]
    push_cast
    constructor
    · intro hh
      have : (s : ℝ) ≤ v / η := le_of_mul_le_mul_right hh hM'
      rwa [le_div_iff₀ hη] at this
    · intro hh
      have : (s : ℝ) ≤ v / η := by rwa [le_div_iff₀ hη]
      exact mul_le_mul_of_nonneg_right this hM'.le
  have f1 : ∀ v : ℝ, (s : ℝ) * η ≤ v → ⌊(v - s * η) / η⌋₊ = ⌊v / (η / M)⌋.toNat / M - s := by
    intro v hvImpl
    have hsvImpl : (s : ℝ) ≤ v / η := by rwa [le_div_iff₀ hη]
    have e2 : (v - s * η) / η = v / η - s := by rw [sub_div, mul_div_cancel_right₀ _ hη.ne']
    have e3Impl : ⌊v / (η / M)⌋.toNat / M = ⌊v / η⌋₊ := by
      rw [Int.floor_toNat, e1, ← Nat.floor_div_natCast, mul_div_cancel_right₀ _ hM'.ne']
    have e4 := Nat.floor_add_natCast (sub_nonneg.2 hsvImpl) s
    rw [sub_add_cancel] at e4
    rw [e2, e3Impl]
    omega
  unfold polyInProof
  by_cases hs : (s : ℝ) * η ≤ u
  · have hs' : (s : ℝ) * η ≤ u' := (key u').1 (by rw [← h]; exact (key u).2 hs)
    rw [if_pos hs, if_pos hs', f1 u hs, f1 u' hs', h]
  · have hs' : ¬ (s : ℝ) * η ≤ u' := fun hh => hs ((key u).1 (by rw [h]; exact (key u').2 hh))
    rw [if_neg hs, if_neg hs']

theorem polyNonneg (η : ℝ) (ψ : ℕ → ℕ) (s : ℕ) (u : ℝ) : 0 ≤ polyInProof η (fun j => (ψ j : ℝ)) s u := by
  unfold polyInProof; split_ifs <;> positivity

theorem logIdentity_173 {G : Type*} [Group G] [Fintype G] (η' l : ℝ) (n : ℕ) (F : G → ℝ → ℝ) (i : ℕ)
    (τ : G) {u u' : ℝ} (h : ⌊u / η'⌋ = ⌊u' / η'⌋) : logInProof_36 η' l n F i τ u = logInProof_36 η' l n F i τ u' := by
  simp only [logInProof_36, mvPolynomialIdentity_6, h]

theorem valueEqZero_1082 {G : Type*} [Group G] [Fintype G] {η' l : ℝ} (n : ℕ) (F : G → ℝ → ℝ) (i : ℕ)
    (τ : G) (hη : 0 < η') (hl : 0 ≤ l) {u : ℝ} (hu : u < 0 ∨ 2 * l ≤ u) : logInProof_36 η' l n F i τ u = 0 := by
  unfold logInProof_36
  rcases hu with hu | hu
  · rw [if_neg]
    rintro ⟨h1, -⟩
    have a1 : ⌊u / η'⌋ < 0 := Int.floor_lt.2 (by push_cast; exact div_neg_of_neg_of_pos hu hη)
    have a2 : 0 ≤ ⌈l / η'⌉ := Int.ceil_nonneg (div_nonneg hl hη.le)
    omega
  · split_ifs
    · unfold mvPolynomialIdentity_6
      rw [if_neg]
      rintro ⟨-, h2⟩
      have e1 := Int.lt_floor_add_one (u / η')
      rw [div_lt_iff₀ hη] at e1
      linarith
    · rfl

theorem nBound_41 {G : Type*} [Group G] [Fintype G] (η' l : ℝ) (n : ℕ) {F : G → ℝ → ℝ} (i : ℕ) (τ : G)
    (hF : ∀ τ u, 0 ≤ F τ u) (u : ℝ) : logInProof_36 η' l n F i τ u ≤ n := by
  unfold logInProof_36 mvPolynomialIdentity_6
  split_ifs
  all_goals first
    | positivity
    | linarith [hF τ (⌊u / η'⌋ * η' - l), le_max_left (F τ (⌊u / η'⌋ * η' - l)) (F τ ((⌊u / η'⌋ + 1) * η' - l))]

theorem powDvdIdeal :
    ∀ (β₀ A a : ℝ) (K₀ Q cH : ℕ), ∃ c₀ : ℕ, ∀ gamPrimitiveElementConstant_8 : ℕ, c₀ ≤ gamPrimitiveElementConstant_8 → ∀ (gam_2 primitiveElementConstantImpl c : ℕ) (B : ℝ), ∃ x₀ : ℝ,
    ∀ (subalgebraInProof : QuantitativeNeZeroStartScData L β₀ A a c B) (R : SubalgebraGamPrimitiveElementData subalgebraInProof K₀ Q cH gam_2 gamPrimitiveElementConstant_8 primitiveElementConstantImpl), x₀ ≤ subalgebraInProof.x →
      (∀ k, lamInProof subalgebraInProof.w R.sc' R.matrixInProof_11 R.B' subalgebraInProof.mvPolynomialInProof_5 (logInProof_24 subalgebraInProof.a₀ (R.S k))) := by
  intro β₀ A a K₀ Q cH
  refine ⟨0, fun gamPrimitiveElementConstant_8 _ gam_2 primitiveElementConstantImpl c B => ⟨3, fun subalgebraInProof R hx k => ?_⟩⟩
  have hx0 : 0 < subalgebraInProof.x := by linarith
  have hLogIdentity_8 : 1 ≤ Real.log subalgebraInProof.x := by
    rw [Real.le_log_iff_exp_le hx0]
    have := Real.exp_one_lt_d9
    linarith
  have hValuePos_37 : 0 < subalgebraInProof.η := lt_of_lt_of_le (Real.rpow_pos_of_pos hx0 _) subalgebraInProof.hPowBound_8
  have hM : (0 : ℝ) < R.M₀ := by exact_mod_cast R.hValuePos_9
  have existsCongr : 0 < subalgebraInProof.η / R.M₀ := div_pos hValuePos_37 hM
  have hZImpl : 0 < R.Z := by linarith [R.hZBound]
  have hh : 0 < subalgebraInProof.h := lt_of_lt_of_le (pow_pos hZImpl _) R.hGamLeSubalgebra
  have hSubalgebraIdentity_44 : R.scInProof_4.η = subalgebraInProof.η / R.M₀ := R.hSubalgebraIdentity_4
  have hK : (R.scInProof_4.K : ℝ) * R.scInProof_4.η = R.naturalInProof_22 * (subalgebraInProof.η / R.M₀) + Real.log subalgebraInProof.x := by
    rw [R.hSubalgebraIdentity_2, hSubalgebraIdentity_44, ← subalgebraInProof.valuationIdentityIdentity_5]; push_cast; field_simp
  have ha : subalgebraInProof.a₀ = R.scInProof_4.β * Real.exp (R.scInProof_4.K * R.scInProof_4.η) := by
    show subalgebraInProof.h * subalgebraInProof.x = _
    rw [hK, R.hSubalgebraIdentity_3, mul_assoc, ← Real.exp_add,
      show -(↑R.naturalInProof_22 * (subalgebraInProof.η / ↑R.M₀)) + (↑R.naturalInProof_22 * (subalgebraInProof.η / ↑R.M₀) + Real.log subalgebraInProof.x) = Real.log subalgebraInProof.x by ring,
      Real.exp_log hx0]
  have hq0Impl : (1 : ℝ) ≤ R.q₀ := by exact_mod_cast R.primeInProof_2.one_lt.le
  have hPowEqPowLePowRight_3 : 2 * Real.log R.q₀ ≤ R.scInProof_4.K * R.scInProof_4.η := by
    have hβ := R.scInProof_4.hValuePos
    have e1 : R.scInProof_4.β * (R.q₀ : ℝ) ^ 2 ≤ subalgebraInProof.h * subalgebraInProof.x := by
      have := R.hSubalgebraBound_5; rwa [le_div_iff₀ (by positivity)] at this
    have e2 : (R.q₀ : ℝ) ^ 2 ≤ Real.exp (R.scInProof_4.K * R.scInProof_4.η) := by
      have e3Impl : subalgebraInProof.h * subalgebraInProof.x = R.scInProof_4.β * Real.exp (R.scInProof_4.K * R.scInProof_4.η) := ha
      rw [e3Impl] at e1
      exact le_of_mul_le_mul_left e1 hβ
    have := Real.log_le_log (by positivity) e2
    rw [Real.log_pow, Real.log_exp] at this
    push_cast at this
    linarith
  have hKs : 0 ≤ (R.naturalInProof_22 : ℝ) * (subalgebraInProof.η / R.M₀) := by positivity
  have hLamIdentity_2 : subalgebraInProof.x ≤ subalgebraInProof.x * Real.log subalgebraInProof.x ^ 2 := by
    have hl2Impl : 1 ≤ Real.log subalgebraInProof.x ^ 2 := one_le_pow₀ hLogIdentity_8
    have := mul_le_mul_of_nonneg_left hl2Impl hx0.le
    linarith
  have hSubalgebraEqLeCeil_2 : subalgebraInProof.x * Real.log subalgebraInProof.x ^ 2 ≤ (subalgebraInProof.mvPolynomialInProof_5 : ℝ) := Nat.le_ceil _
  have hSubalgebraEqUnfold_2 : 1 ≤ subalgebraInProof.mvPolynomialInProof_5 := Nat.ceil_pos.2 (lt_of_lt_of_le hx0 hLamIdentity_2)
  have toIntegerInProof : subalgebraInProof.x * Real.log subalgebraInProof.x ^ 2 ≤ subalgebraInProof.x ^ (3 : ℝ) := by
    have hl : Real.log subalgebraInProof.x ≤ subalgebraInProof.x := (Real.log_le_sub_one_of_pos hx0).trans (by linarith)
    rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have h0 : 0 ≤ Real.log subalgebraInProof.x := by linarith
    nlinarith [mul_le_mul hl hl h0 hx0.le]
  have hxZImpl : subalgebraInProof.x ^ (3 : ℝ) ≤ R.Z := by
    have e1 : subalgebraInProof.x ^ (3 : ℝ) ≤ subalgebraInProof.x ^ (4 * (a + 30)) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith [R.hANonneg])
    have e2 : (1 : ℝ) ≤ (R.q₀ : ℝ) ^ (10 * Fintype.card (L ≃ₐ[ℚ] L)) := one_le_pow₀ hq0Impl
    have e3Impl : 0 ≤ subalgebraInProof.x ^ (4 * (a + 30)) := by positivity
    nlinarith [R.hCardLeZ]
  have hSubalgebraEqBy_14 : subalgebraInProof.mvPolynomialInProof_5 ≤ R.sc'.n := by
    rw [R.n'_eq]; exact Nat.ceil_mono (by linarith)
  have hn : (subalgebraInProof.sc.n : ℝ) ≤ subalgebraInProof.mvPolynomialInProof_5 := by
    rw [subalgebraInProof.isDedekindDomainNeIsIntegral.n_eq]
    exact_mod_cast Nat.ceil_mono hLamIdentity_2
  have hψ : ∀ ν τ j, ((subalgebraInProof.ψ ν τ j : ℕ) : ℝ) ≤ subalgebraInProof.mvPolynomialInProof_5 := fun ν τ j => by
    have e1 : ((subalgebraInProof.ψ ν τ j : ℕ) : ℝ) ≤ subalgebraInProof.num ν := by exact_mod_cast subalgebraInProof.hNumBound ν τ j
    linarith [subalgebraInProof.num_le ν]
  have modelInProof_49 : ∀ b τ u, 0 ≤ subalgebraInProof.repEqZero b τ u := fun b τ u => by
    unfold QuantitativeNeZeroStartScData.repEqZero univFilter_10
    exact Finset.sum_nonneg fun _ _ => polyNonneg _ _ _ _
  refine ⟨hSubalgebraEqUnfold_2, hSubalgebraEqBy_14, R.scInProof_4, R.subalgebraMatrix_3, R.hScBound_2, fun τ => ?_⟩
  refine measurableConditionLeOne_10 (f := R.S k τ) R.scInProof_4 ha ?_ ?_ ?_
  · intro u u' h
    rw [hSubalgebraIdentity_44] at h
    cases k with
    | inl ν =>
      show polyInProof subalgebraInProof.η (fun j => (subalgebraInProof.ψ ν τ j : ℝ)) (subalgebraInProof.start ν) u =
        polyInProof subalgebraInProof.η (fun j => (subalgebraInProof.ψ ν τ j : ℝ)) (subalgebraInProof.start ν) u'
      exact polyIdentity_10 hValuePos_37 R.hValuePos_9 _ _ h
    | inr bi =>
      show logInProof_36 R.valuationBound_2 R.shiftLastCoord subalgebraInProof.sc.n (subalgebraInProof.repEqZero bi.1) bi.2 τ u = logInProof_36 R.valuationBound_2 R.shiftLastCoord subalgebraInProof.sc.n (subalgebraInProof.repEqZero bi.1) bi.2 τ u'
      unfold SubalgebraGamPrimitiveElementData.valuationBound_2
      exact logIdentity_173 _ _ _ _ _ _ h
  · intro u
    cases k with
    | inl ν =>
      show polyInProof subalgebraInProof.η (fun j => (subalgebraInProof.ψ ν τ j : ℝ)) (subalgebraInProof.start ν) u ≤ subalgebraInProof.mvPolynomialInProof_5
      unfold polyInProof
      split_ifs
      · exact hψ _ _ _
      · positivity
    | inr bi =>
      show logInProof_36 R.valuationBound_2 R.shiftLastCoord subalgebraInProof.sc.n (subalgebraInProof.repEqZero bi.1) bi.2 τ u ≤ subalgebraInProof.mvPolynomialInProof_5
      exact (nBound_41 _ _ _ _ _ (fun τ u => modelInProof_49 _ τ u) u).trans hn
  · intro u hu
    rw [hK] at hu
    cases k with
    | inl ν =>
      show polyInProof subalgebraInProof.η (fun j => (subalgebraInProof.ψ ν τ j : ℝ)) (subalgebraInProof.start ν) u ≤ 0
      unfold polyInProof
      split_ifs with hs
      · rcases hu with hu | hu
        · have : 0 ≤ (subalgebraInProof.start ν : ℝ) * subalgebraInProof.η := by positivity
          linarith
        · have e1 := Nat.lt_floor_add_one ((u - subalgebraInProof.start ν * subalgebraInProof.η) / subalgebraInProof.η)
          rw [div_lt_iff₀ hValuePos_37] at e1
          have e2 := subalgebraInProof.powBoundInProof_61 ν
          have hz := subalgebraInProof.ψ_zero ν τ ⌊(u - subalgebraInProof.start ν * subalgebraInProof.η) / subalgebraInProof.η⌋₊ (by linarith)
          simp [hz]
      · exact le_rfl
    | inr bi =>
      show logInProof_36 R.valuationBound_2 R.shiftLastCoord subalgebraInProof.sc.n (subalgebraInProof.repEqZero bi.1) bi.2 τ u ≤ 0
      unfold SubalgebraGamPrimitiveElementData.valuationBound_2 SubalgebraGamPrimitiveElementData.shiftLastCoord
      rw [valueEqZero_1082 _ _ _ _ existsCongr (Real.log_nonneg hq0Impl)]
      rcases hu with hu | hu
      · exact Or.inl hu
      · right
        show 2 * Real.log R.q₀ ≤ u
        linarith

end ArtinLSeries.NEqNumLeTheory

