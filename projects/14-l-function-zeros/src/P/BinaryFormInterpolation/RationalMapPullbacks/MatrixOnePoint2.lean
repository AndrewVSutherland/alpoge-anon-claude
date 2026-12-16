module
public import P.BinaryFormInterpolation.RationalMapPullbacks.GenFam
public import P.BinaryFormInterpolation.RationalMapPullbacks.MulBound
public import P.BinaryFormInterpolation.RationalMapPullbacks.MatrixOnePoint
public import P.Framework.BinaryFormFiltrations.SaturatedFamilies.NatAbsInlBound

@[expose] public section

open Polynomial MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArtinLSeries.SubalgebraAbsoluteValueCondition.IntegralCompAddDivRootMultiplicityTheory
open ArithmeticProofFramework ArithmeticProofFramework.BinaryForms ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.SubalgebraAbsoluteValueCondition

variable {K : Type} [Field K] [Infinite K] {M : FiniteMassSubmoduleSystem.{0} K} {F G : K[X]} {𝔟 : SaturatedFamily M}

theorem stepIdentity_103 (A : ℝ≥0) (x : M.F) {a : ℝ} (h₁ : -(A : ℝ) < a) (h₂ : a ≤ A) :
    (x.truncate A).step a = x.step a := by
  show (if a ≤ -(A : ℝ) then ⊤ else if a ≤ (A : ℝ) then x.step a else ⊥) = x.step a
  rw [if_neg (not_le.2 h₁), if_pos h₂]

theorem matrixNeZero_83 : (toZeroMatrix ((0 : K) : OnePoint K)).det ≠ 0 := by
  have h : toZeroMatrix ((0 : K) : OnePoint K) = !![1, -0; 0, 1] := rfl
  rw [h, Matrix.det_fin_two_of]
  simp

theorem oneLeVAdd_2 (hFG : IsCoprime F G) (hδ : 1 ≤ maxNatDegree F G)
    (hψ : onePoint_4 F G ((0 : K) : OnePoint K) = ((0 : K) : OnePoint K)) :
    1 ≤ vAdd ((0 : K) : OnePoint K) (maxNatDegree F G) (elimVAdd (onePoint_4 F G ((0 : K) : OnePoint K)) F G) := by
  have hG0Impl : G ≠ 0 := by
    rintro rfl
    have hu : IsUnit F := isCoprime_zero_right.1 hFG
    have h0 : maxNatDegree F 0 = 0 := by simp [maxNatDegree, natDegree_eq_zero_of_isUnit hu]
    omega
  have oneLeExpExp : G.eval 0 = 0 := by
    have h := hψ
    change matrixIdentity_3 (F.eval 0) (G.eval 0) = ((0 : K) : OnePoint K) at h
    unfold matrixIdentity_3 at h
    split_ifs at h with h0
    · exact absurd h (OnePoint.infty_ne_coe 0)
    · rcases div_eq_zero_iff.1 (OnePoint.coe_injective h) with h1 | h1
      · exact h1
      · exact absurd h1 h0
  rw [hψ]
  change 1 ≤ rootMultiplicity (0 : K) (G - C 0 * F)
  rw [map_zero, zero_mul, sub_zero]
  exact Polynomial.rootMultiplicity_pos'.2 ⟨hG0Impl, oneLeExpExp⟩

def matrixOnePoint_2 (𝔟 : SaturatedFamily M) (z : M.F) (n : ℕ) (φ : ℝ) : ℝ :=
  𝔟.isIntegralToSubring (toZeroMatrix ((0 : K) : OnePoint K)) ((natAbsInlBound z φ).truncate (n : ℝ≥0))

theorem monotoneInProof_92 (𝔟 : SaturatedFamily M) (z : M.F) (n : ℕ) : Monotone (matrixOnePoint_2 𝔟 z n) := by
  intro φ φ' hφ
  refine SaturatedFamily.leOfTendstoOfTendstoDivLeDivOfLe 𝔟 matrixNeZero_83 fun a => stepBoundInProof_35 (fun b => ?_) _ a
  rw [stepIdentity_20, stepIdentity_20]
  exact z.anti (by linarith)

theorem sumLeMul_14 (hFG : IsCoprime F G) (hδ : 1 ≤ maxNatDegree F G) (hConstBound : 𝔟.HasFiniteDegree)
    (hψ : onePoint_4 F G ((0 : K) : OnePoint K) = ((0 : K) : OnePoint K)) {e : ℕ}
    (he : vAdd ((0 : K) : OnePoint K) (maxNatDegree F G) (elimVAdd (onePoint_4 F G ((0 : K) : OnePoint K)) F G) = e)
    (he1 : 1 ≤ e) (z : M.F) (n : ℕ) (θ : ℝ) :
    ∑ r : Fin e, matrixOnePoint_2 𝔟 z n ((((r : ℕ) : ℝ) + θ) / e) ≤
      matrixOnePoint_2 (genFam F G (maxNatDegree F G) 𝔟) ((e : ℝ≥0) • z) (e * n) θ := by
  have hg := (matrixNeZero_83 : (toZeroMatrix ((0 : K) : OnePoint K)).det ≠ 0)
  have heR : (0 : ℝ) < e := by exact_mod_cast he1
  have he0 : (e : ℝ≥0) ≠ 0 := by exact_mod_cast (show e ≠ 0 by omega)
  have hL := LeIInfIffHikTheory.matrixOnePoint (𝔟 := 𝔟) hFG hδ hψ he n
    (fun r : Fin e => (natAbsInlBound z ((((r : ℕ) : ℝ) + θ) / e)).truncate (n : ℝ≥0))
    ((natAbsInlBound ((e : ℝ≥0) • z) θ).truncate ((e * n : ℕ) : ℝ≥0)) (by
      intro j hj r k hk hjk
      beta_reduce
      have hj' : (j : ℝ) < 2 * n := by exact_mod_cast hj
      have hk' : (k : ℝ) < 2 * ((e * n : ℕ) : ℝ) := by exact_mod_cast hk
      have hEquivEqBy_2 : (e : ℝ) * j + ((r : ℕ) : ℝ) ≤ k := by exact_mod_cast hjk
      have h1 : ((natAbsInlBound z ((((r : ℕ) : ℝ) + θ) / e)).truncate (n : ℝ≥0)).step ((n : ℝ) - j) ≤
          z.step ((n : ℝ) - j - (((r : ℕ) : ℝ) + θ) / e) := by
        rw [stepIdentity_103 (n : ℝ≥0) (natAbsInlBound z ((((r : ℕ) : ℝ) + θ) / e))
          (by push_cast; linarith) (by push_cast; linarith), stepIdentity_20]
        exact z.anti (by linarith [Int.le_ceil ((n : ℝ) - j)])
      have h2 : z.step ((((e * n : ℕ) : ℝ) - k - θ) / e) ≤
          ((natAbsInlBound ((e : ℝ≥0) • z) θ).truncate ((e * n : ℕ) : ℝ≥0)).step (((e * n : ℕ) : ℝ) - k) := by
        rw [stepIdentity_103 ((e * n : ℕ) : ℝ≥0) (natAbsInlBound ((e : ℝ≥0) • z) θ)
          (by push_cast at hk' ⊢; linarith) (by push_cast; linarith), stepIdentity_20]
        have hc : ⌈((e * n : ℕ) : ℝ) - (k : ℝ)⌉ = ((e * n : ℕ) : ℤ) - k := by
          rw [show ((e * n : ℕ) : ℝ) - (k : ℝ) = ((((e * n : ℕ) : ℤ) - k : ℤ) : ℝ) by push_cast <;> ring,
            Int.ceil_intCast]
        rw [hc, L2Filtration.stepBoundInProof he0]
        apply le_of_eq
        congr 1
        push_cast <;> ring
      have h3 : (((e * n : ℕ) : ℝ) - k - θ) / e ≤ (n : ℝ) - j - (((r : ℕ) : ℝ) + θ) / e := by
        have hd : (n : ℝ) - j - (((r : ℕ) : ℝ) + θ) / e - (((e * n : ℕ) : ℝ) - k - θ) / e =
            ((k : ℝ) - e * j - ((r : ℕ) : ℝ)) / e := by
          push_cast
          field_simp
          ring
        have h0 : 0 ≤ ((k : ℝ) - e * j - ((r : ℕ) : ℝ)) / e := div_nonneg (by linarith) heR.le
        linarith
      exact h1.trans ((z.anti h3).trans h2))
  unfold matrixOnePoint_2
  rw [SaturatedFamily.stepIdentityIntervalIntegralEq _ hg (lowLeRfl_2 _ θ (e * n)),
    Finset.sum_congr rfl fun r _ => SaturatedFamily.stepIdentityIntervalIntegralEq 𝔟 hg (lowLeRfl_2 z _ n)]
  simp only [SaturatedFamily.matrixLimUnder]
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    genFamIdentity hFG hδ hConstBound]
  have h4 : (e : ℝ) * ((n : ℝ) * 𝔟.rank) = ((e * n : ℕ) : ℝ) * 𝔟.rank := by push_cast; ring
  linarith

theorem integralEqSum_3 {f : ℝ → ℝ} (hf : Monotone f) {e : ℕ} (he1 : 1 ≤ e) :
    (e : ℝ) * ∫ φ in (0 : ℝ)..1, f φ = ∑ r : Fin e, ∫ θ in (0 : ℝ)..1, f ((((r : ℕ) : ℝ) + θ) / e) := by
  have heR : (e : ℝ) ≠ 0 := by positivity
  have hr : ∀ r : ℕ, ∫ θ in (0 : ℝ)..1, f (((r : ℝ) + θ) / e) =
      (e : ℝ) * ∫ φ in ((r : ℝ) / e)..(((r + 1 : ℕ) : ℝ) / e), f φ := by
    intro r
    simp_rw [add_div]
    rw [intervalIntegral.integral_comp_add_div f heR, smul_eq_mul, zero_div, add_zero,
      show ((r : ℝ) / e + 1 / e) = ((r + 1 : ℕ) : ℝ) / e by push_cast; ring]
  have hsum := intervalIntegral.sum_integral_adjacent_intervals (μ := volume) (f := f)
    (a := fun k : ℕ => (k : ℝ) / e) (n := e) (fun k _ => hf.intervalIntegrable)
  simp only [Nat.cast_zero, zero_div, div_self heR] at hsum
  rw [← hsum, Finset.mul_sum, ← Fin.sum_univ_eq_sum_range
    (fun r : ℕ => (e : ℝ) * ∫ φ in ((r : ℝ) / e)..(((r + 1 : ℕ) : ℝ) / e), f φ)]
  exact Finset.sum_congr rfl fun r _ => (hr r).symm

theorem vAddLeMatrix (hFG : IsCoprime F G) (hδ : 1 ≤ maxNatDegree F G) (hConstBound : 𝔟.HasFiniteDegree)
    (hψ : onePoint_4 F G ((0 : K) : OnePoint K) = ((0 : K) : OnePoint K)) (z : M.F) :
    (vAdd ((0 : K) : OnePoint K) (maxNatDegree F G) (elimVAdd (onePoint_4 F G ((0 : K) : OnePoint K)) F G) : ℝ) * 𝔟.isIntegralToSubring (toZeroMatrix (onePoint_4 F G ((0 : K) : OnePoint K))) z ≤
      (genFam F G (maxNatDegree F G) 𝔟).isIntegralToSubring (toZeroMatrix ((0 : K) : OnePoint K)) ((vAdd ((0 : K) : OnePoint K) (maxNatDegree F G) (elimVAdd (onePoint_4 F G ((0 : K) : OnePoint K)) F G) : ℝ≥0) • z) := by
  have he1 := oneLeVAdd_2 hFG hδ hψ
  obtain ⟨e, he⟩ : ∃ e, vAdd ((0 : K) : OnePoint K) (maxNatDegree F G)
      (elimVAdd (onePoint_4 F G ((0 : K) : OnePoint K)) F G) = e := ⟨_, rfl⟩
  rw [he] at he1 ⊢
  rw [hψ]
  have hg := (matrixNeZero_83 : (toZeroMatrix ((0 : K) : OnePoint K)).det ≠ 0)
  have hint : ∀ n : ℕ, (e : ℝ) * 𝔟.isIntegralToSubring (toZeroMatrix ((0 : K) : OnePoint K)) (z.truncate (n : ℝ≥0)) ≤
      (genFam F G (maxNatDegree F G) 𝔟).isIntegralToSubring (toZeroMatrix ((0 : K) : OnePoint K))
        (((e : ℝ≥0) • z).truncate ((e * n : ℕ) : ℝ≥0)) := by
    intro n
    rw [SaturatedFamily.integralIdentity_18 𝔟 hg z n, SaturatedFamily.integralIdentity_18 _ hg _ (e * n)]
    have hmono : ∀ r : Fin e, Monotone fun θ : ℝ => matrixOnePoint_2 𝔟 z n ((((r : ℕ) : ℝ) + θ) / e) := by
      intro r a b hab
      apply monotoneInProof_92
      gcongr
    show (e : ℝ) * ∫ θ in (0 : ℝ)..1, matrixOnePoint_2 𝔟 z n θ ≤
      ∫ θ in (0 : ℝ)..1, matrixOnePoint_2 (genFam F G (maxNatDegree F G) 𝔟) ((e : ℝ≥0) • z) (e * n) θ
    rw [integralEqSum_3 (monotoneInProof_92 𝔟 z n) he1,
      ← intervalIntegral.integral_finset_sum fun r _ => (hmono r).intervalIntegrable]
    refine intervalIntegral.integral_mono_on zero_le_one
      (Monotone.intervalIntegrable fun a b hab => Finset.sum_le_sum fun r _ => hmono r hab)
      (monotoneInProof_92 _ _ _).intervalIntegrable fun θ _ => ?_
    exact sumLeMul_14 hFG hδ hConstBound hψ he he1 z n θ
  have hTendstoIdentity_5 := (SaturatedFamily.tendstoGtAtTop_13 𝔟 hg z).const_mul (e : ℝ)
  have hFilterTendsto := (SaturatedFamily.tendstoGtAtTop_13 (genFam F G (maxNatDegree F G) 𝔟) hg ((e : ℝ≥0) • z)).comp
    (tendsto_atTop_mono (fun n => Nat.le_mul_of_pos_left n he1) tendsto_id)
  exact le_of_tendsto_of_tendsto' hTendstoIdentity_5 hFilterTendsto hint

end ArtinLSeries.SubalgebraAbsoluteValueCondition.IntegralCompAddDivRootMultiplicityTheory
