import P.SiegelModularVarieties.LieNormalizers.BinaryPolynomial

set_option autoImplicit false

noncomputable section

namespace OptimalSubvarieties.MulIdentityElimBoundCondition.DistLeOfLeGeometricOfTendstoCauchyTheory

open Filter Topology

variable {A : Type} [AddCommGroup A] [Module ℚ A]

def FInProof (f : A → ℝ) (x y : A) : ℝ := (f (x + y) - f (x - y)) / 4

theorem addZeroSubZeroEq (f : A → ℝ) (hf : ∀ x y, f (x + y) + f (x - y) = 2 * f x + 2 * f y) :
    f 0 = 0 ∧ ∀ y, f (-y) = f y := by
  have h0 : f 0 = 0 := by
    have := hf 0 0
    rw [add_zero, sub_zero] at this
    linarith
  refine ⟨h0, fun y => ?_⟩
  have := hf 0 y
  rw [zero_add, zero_sub] at this
  linarith

theorem addIdentity_1214 (f : A → ℝ) (hf : ∀ x y, f (x + y) + f (x - y) = 2 * f x + 2 * f y) (u v y : A) :
    FInProof f (u + v) y = FInProof f u y + FInProof f v y := by
  obtain ⟨h0, hneg⟩ := addZeroSubZeroEq f hf
  obtain ⟨x, x', hu, hvImpl⟩ : ∃ x x' : A, x + x' = u ∧ x - x' = v :=
    ⟨(1 / 2 : ℚ) • (u + v), (1 / 2 : ℚ) • (u - v), by module, by module⟩
  subst hu hvImpl
  have e0 : x + x' + (x - x') = x + x := by abel
  rw [e0]
  have k1Impl : f (x + x' + y) + f (x - x' + y) = 2 * f (x + y) + 2 * f x' := by
    have := hf (x + y) x'
    rwa [show x + y + x' = x + x' + y by abel, show x + y - x' = x - x' + y by abel] at this
  have k2Impl : f (x + x' - y) + f (x - x' - y) = 2 * f (x - y) + 2 * f x' := by
    have := hf (x - y) x'
    rwa [show x - y + x' = x + x' - y by abel, show x - y - x' = x - x' - y by abel] at this
  have k3 : f (x + x + y) + f y = 2 * f (x + y) + 2 * f x := by
    have := hf (x + y) x
    rwa [show x + y + x = x + x + y by abel, show x + y - x = y by abel] at this
  have k4 : f (x + x - y) + f (-y) = 2 * f (x - y) + 2 * f x := by
    have := hf (x - y) x
    rwa [show x - y + x = x + x - y by abel, show x - y - x = -y by abel] at this
  rw [hneg] at k4
  unfold FInProof
  linarith

theorem subSelfUnfoldEq (f : A → ℝ) (hf : ∀ x y, f (x + y) + f (x - y) = 2 * f x + 2 * f y) (x : A) :
    FInProof f x x = f x := by
  obtain ⟨h0, -⟩ := addZeroSubZeroEq f hf
  have := hf x x
  rw [sub_self, h0] at this
  unfold FInProof
  rw [sub_self, h0]
  linarith

theorem invNeZeroSmulSmul (f : A → ℝ) (hf : ∀ x y, f (x + y) + f (x - y) = 2 * f x + 2 * f y) (x y : A) :
    FInProof f x y = FInProof f y x := by
  obtain ⟨-, hneg⟩ := addZeroSubZeroEq f hf
  unfold FInProof
  rw [add_comm y x, show y - x = -(x - y) by abel, hneg]

def addMonoidHomMk_17 (f : A → ℝ) (hf : ∀ x y, f (x + y) + f (x - y) = 2 * f x + 2 * f y) (y : A) : A →+ ℝ :=
  AddMonoidHom.mk' (fun u => FInProof f u y) (fun u v => addIdentity_1214 f hf u v y)

def Bl (f : A → ℝ) (hf : ∀ x y, f (x + y) + f (x - y) = 2 * f x + 2 * f y) : A →ₗ[ℚ] A →ₗ[ℚ] ℝ :=
  LinearMap.mk₂ ℚ (FInProof f) (fun u v y => addIdentity_1214 f hf u v y)
    (fun c u y => map_rat_smul (addMonoidHomMk_17 f hf y) c u)
    (fun u y z => by rw [invNeZeroSmulSmul f hf, addIdentity_1214 f hf, invNeZeroSmulSmul f hf y, invNeZeroSmulSmul f hf z])
    (fun c u y => by
      rw [invNeZeroSmulSmul f hf, invNeZeroSmulSmul f hf u]
      exact map_rat_smul (addMonoidHomMk_17 f hf u) c y)

theorem abelEq (f : A → ℝ) (hf : ∀ x y, f (x + y) + f (x - y) = 2 * f x + 2 * f y) (x y : A) :
    Bl f hf x y = FInProof f x y := rfl

end OptimalSubvarieties.MulIdentityElimBoundCondition.DistLeOfLeGeometricOfTendstoCauchyTheory

namespace OptimalSubvarieties.MulIdentityElimBoundCondition

open Filter Topology OptimalSubvarieties.MulIdentityElimBoundCondition.DistLeOfLeGeometricOfTendstoCauchyTheory

theorem submoduleMatrix_130 : OptimalSubvarieties.ThetaGaloisOrbits.submoduleMatrix_16 := by
  intro A _ _ h C hpos hC
  have hC0Impl : 2 * h 0 ≤ C := by
    have h00Impl := hC 0 0
    rw [add_zero, sub_zero] at h00Impl
    have := (abs_le.mp h00Impl).1
    linarith
  have hAbel_3 : 0 ≤ C := by linarith [hpos 0]
  have xRepInProof_3 : ∀ x, |h (x + x) - 4 * h x| ≤ 3 * C / 2 := by
    intro x
    have h1 := hC x x
    rw [sub_self] at h1
    obtain ⟨a1, a2⟩ := abs_le.mp h1
    have := hpos 0
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  let g : ℕ → A → ℝ := fun n x => h ((2 ^ n : ℕ) • x) / 4 ^ n
  have hX : ∀ (n : ℕ) (x : A), (2 ^ (n + 1) : ℕ) • x = (2 ^ n : ℕ) • x + (2 ^ n : ℕ) • x := by
    intro n x
    rw [pow_succ, mul_two, add_nsmul]
  have hstepImpl : ∀ x n, dist (g n x) (g (n + 1) x) ≤ 3 * C / 8 * (1 / 4) ^ n := by
    intro x n
    have e : g n x - g (n + 1) x = -(h ((2 ^ n : ℕ) • x + (2 ^ n : ℕ) • x) - 4 * h ((2 ^ n : ℕ) • x)) / 4 ^ (n + 1) := by
      simp only [g]
      rw [hX, pow_succ]
      field_simp
      ring
    rw [Real.dist_eq, e, abs_div, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < 4 ^ (n + 1))]
    have := xRepInProof_3 ((2 ^ n : ℕ) • x)
    rw [div_le_iff₀ (by positivity)]
    have e2 : 3 * C / 8 * (1 / 4 : ℝ) ^ n * 4 ^ (n + 1) = 3 * C / 2 := by
      rw [pow_succ, one_div, inv_pow]
      field_simp
      ring
    rw [e2]
    exact this
  have hcs : ∀ x, CauchySeq (fun n => g n x) := fun x =>
    cauchySeq_of_le_geometric (1 / 4) (3 * C / 8) (by norm_num) (hstepImpl x)
  let f : A → ℝ := fun x => limUnder atTop (fun n => g n x)
  have ht : ∀ x, Tendsto (fun n => g n x) atTop (𝓝 (f x)) := fun x => (hcs x).tendsto_limUnder
  have hnn : ∀ x, 0 ≤ f x := fun x =>
    ge_of_tendsto' (ht x) (fun n => div_nonneg (hpos _) (by positivity))
  have aevalInProof_80 : ∀ x, |f x - h x| ≤ C := by
    intro x
    have := dist_le_of_le_geometric_of_tendsto₀ (1 / 4) (3 * C / 8) (by norm_num) (hstepImpl x) (ht x)
    have g0Impl : g 0 x = h x := by simp [g]
    rw [g0Impl, Real.dist_eq, abs_sub_comm] at this
    have e3Impl : 3 * C / 8 / (1 - 1 / 4 : ℝ) = C / 2 := by ring
    rw [e3Impl] at this
    linarith
  have hparImpl : ∀ x y, f (x + y) + f (x - y) = 2 * f x + 2 * f y := by
    intro x y
    have tendstoGtCoeff : Tendsto (fun n => g n (x + y) + g n (x - y) - 2 * g n x - 2 * g n y) atTop
        (𝓝 (f (x + y) + f (x - y) - 2 * f x - 2 * f y)) :=
      ((((ht _).add (ht _)).sub ((ht x).const_mul 2)).sub ((ht y).const_mul 2))
    have t0 : Tendsto (fun n : ℕ => C * (1 / 4 : ℝ) ^ n) atTop (𝓝 0) := by
      have := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 4)
        (by norm_num : (1 / 4 : ℝ) < 1)).const_mul C
      rwa [mul_zero] at this
    have tendstoGtAtTop_2 : Tendsto (fun n => g n (x + y) + g n (x - y) - 2 * g n x - 2 * g n y) atTop (𝓝 0) := by
      refine squeeze_zero_norm (fun n => ?_) t0
      have e : g n (x + y) + g n (x - y) - 2 * g n x - 2 * g n y =
          (h ((2 ^ n : ℕ) • x + (2 ^ n : ℕ) • y) + h ((2 ^ n : ℕ) • x - (2 ^ n : ℕ) • y)
            - 2 * h ((2 ^ n : ℕ) • x) - 2 * h ((2 ^ n : ℕ) • y)) / 4 ^ n := by
        simp only [g]
        rw [smul_add, smul_sub]
        field_simp
      rw [Real.norm_eq_abs, e, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 4 ^ n),
        div_le_iff₀ (by positivity)]
      have e2 : C * (1 / 4 : ℝ) ^ n * 4 ^ n = C := by
        rw [one_div, inv_pow]
        field_simp
      rw [e2]
      exact hC _ _
    have := tendsto_nhds_unique tendstoGtCoeff tendstoGtAtTop_2
    linarith
  refine ⟨Bl f hparImpl, fun x y => ?_, fun x => ?_⟩
  · rw [abelEq, abelEq, invNeZeroSmulSmul f hparImpl]
  · rw [abelEq, subSelfUnfoldEq f hparImpl]
    exact ⟨hnn x, aevalInProof_80 x⟩

end OptimalSubvarieties.MulIdentityElimBoundCondition

end
