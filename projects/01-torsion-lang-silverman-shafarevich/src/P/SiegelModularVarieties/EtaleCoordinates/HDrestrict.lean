import Mathlib
import P.SiegelModularVarieties.EtaleCoordinates.ConstantZero2
set_option autoImplicit false
noncomputable section
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

namespace SiegelModularVarieties.SequenceOfBlowupsCondition

section
variable {n : Type} [Fintype n] [DecidableEq n]

private lemma singleIdentity_147 (L : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ)
    (M : Matrix n n ℂ) (p q : n) : L M p q = ∑ i, ∑ j, M i j * L (single i j 1) p q := by
  conv_lhs => rw [matrix_eq_sum_single M]
  simp only [map_sum, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have e : single i j (M i j) = M i j • single i j (1 : ℂ) := by
    rw [smul_single, smul_eq_mul, mul_one]
  rw [e, map_smul, Matrix.smul_apply, smul_eq_mul]

private lemma analyticAtGt_53 (L : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ)
    {F : ℂ → Matrix n n ℂ} {t₀ : ℂ} (hF : ∀ i j, AnalyticAt ℂ (fun t => F t i j) t₀) (p q : n) :
    AnalyticAt ℂ (fun t => L (F t) p q) t₀ := by
  rw [show (fun t => L (F t) p q) = fun t => ∑ i, ∑ j, F t i j * L (single i j 1) p q from
    funext fun t => singleIdentity_147 L (F t) p q]
  exact Finset.analyticAt_fun_sum _ fun i _ => Finset.analyticAt_fun_sum _ fun j _ =>
    (hF i j).mul analyticAt_const

private lemma derivEqMatrix (L : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ) {F : ℂ → Matrix n n ℂ}
    {t : ℂ} (hF : ∀ i j, DifferentiableAt ℂ (fun s => F s i j) t) (p q : n) :
    deriv (fun s => L (F s) p q) t = L (matrixInProof_35 ℂ F t 1) p q := by
  rw [show (fun s => L (F s) p q) = fun s => ∑ i, ∑ j, F s i j * L (single i j 1) p q from
    funext fun s => singleIdentity_147 L (F s) p q,
    singleIdentity_147 L (matrixInProof_35 ℂ F t 1) p q]
  have h : HasDerivAt (fun s => ∑ i, ∑ j, F s i j * L (single i j 1) p q)
      (∑ i, ∑ j, deriv (fun s => F s i j) t * L (single i j 1) p q) t :=
    HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun j _ => (hF i j).hasDerivAt.mul_const _
  rw [h.deriv]
  rfl

private lemma mulMemV_2 (extInProof : U1Impl) (hU2Impl : U2Impl) (hB0 : constantZeroImpl)
    {𝔥 V : Submodule ℂ (Matrix n n ℂ)} {b : Matrix n n ℂ}
    (hV : ∀ a ∈ 𝔥, ∀ z ∈ V, a * z - z * a ∈ V) (hb : ∀ a ∈ 𝔥, a * b - b * a ∈ V)
    {C Ω : ℂ → Matrix n n ℂ} {T : Set ℂ} (isOpenInProof_32 : IsOpen T) (isPreconnectedInProof_12 : IsPreconnected T)
    (h0 : (0 : ℂ) ∈ T) (hC0Impl : C 0 = 1) (hC : AnalyticOnNhdMatrixCondition ℂ C T) (hdetImpl : ∀ t ∈ T, (C t).det ≠ 0)
    (mvPowerSeriesPderiv : ∀ t ∈ T, Ω t ∈ 𝔥) (hAnalyticAtGt : ∀ i j, AnalyticAt ℂ (fun t => Ω t i j) 0)
    (hd : ∀ t ∈ T, matrixInProof_35 ℂ C t 1 = Ω t * C t) :
    ∀ t ∈ T, C t * b * (C t)⁻¹ - b ∈ V := by
  obtain ⟨W, hW⟩ := V.exists_isCompl
  obtain ⟨π, hπ⟩ : ∃ π : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ, π = W.projection V hW.symm := ⟨_, rfl⟩
  have hValueNeZero : ∀ x, π x = 0 ↔ x ∈ V := fun x => by
    rw [hπ]; exact Submodule.projection_apply_eq_zero_iff _
  have hSurjectiveEqIdeal : ∀ x, x - π x ∈ V := fun x => by
    rw [hπ]; exact Submodule.sub_projection_mem _ x
  have hprodImpl := (extInProof ℂ ℂ T).1
  have indepInProof_40 : AnalyticOnNhdMatrixCondition ℂ (fun t => (C t)⁻¹) T := ((extInProof ℂ ℂ T).2.2 n C hC).2.2 hdetImpl
  have hbc : AnalyticOnNhdMatrixCondition ℂ (fun _ : ℂ => b) T := fun _ _ _ _ => analyticAt_const
  have sizesInProof_6 : AnalyticOnNhdMatrixCondition ℂ (fun t => C t * b) T := (hprodImpl n n n C (fun _ => b) hC hbc).1
  have hP : AnalyticOnNhdMatrixCondition ℂ (fun t => C t * b * (C t)⁻¹) T :=
    (hprodImpl n n n (fun t => C t * b) (fun t => (C t)⁻¹) sizesInProof_6 indepInProof_40).1
  have hz : ∀ i j, AnalyticOnNhd ℂ (fun t => (C t * b * (C t)⁻¹ - b) i j) T :=
    fun i j => (hP i j).sub analyticOnNhd_const
  have hDistStrictBound : ∀ t ∈ T, matrixInProof_35 ℂ (fun s => C s * b * (C s)⁻¹ - b) t 1 =
      Ω t * (C t * b * (C t)⁻¹) - C t * b * (C t)⁻¹ * Ω t := by
    intro t ht
    have hCt : AnalyticOnNhdMatrixCondition ℂ C {t} := fun i j => (hC i j).mono (Set.singleton_subset_iff.2 ht)
    have hinv := (hU2Impl ℂ ℂ n C t 1 hCt (hdetImpl t ht)).1
    have hIntegrableGtMul : C t * (C t)⁻¹ = 1 := Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 (hdetImpl t ht))
    have e1 : matrixInProof_35 ℂ (fun s => C s * b * (C s)⁻¹ - b) t 1 = matrixInProof_35 ℂ (fun s => C s * b * (C s)⁻¹) t 1 := by
      ext i j; simp [matrixInProof_35]
    have hconst : matrixInProof_35 ℂ (fun _ : ℂ => b) t 1 = 0 := by ext i j; simp [matrixInProof_35]
    rw [e1, (hprodImpl n n n _ _ sizesInProof_6 indepInProof_40).2 t ht 1, (hprodImpl n n n C (fun _ => b) hC hbc).2 t ht 1,
      hconst, hinv, hd t ht]
    calc _ = Ω t * (C t * b * (C t)⁻¹) - C t * b * (C t)⁻¹ * Ω t * (C t * (C t)⁻¹) := by
          noncomm_ring
      _ = _ := by rw [hIntegrableGtMul, mul_one]
  have hDerivEqMul : ∀ᶠ t in 𝓝 (0 : ℂ), ∀ k : n × n,
      deriv (fun s => π (C s * b * (C s)⁻¹ - b) k.1 k.2) t =
        ∑ l : n × n, π (Ω t * single l.1 l.2 1 - single l.1 l.2 1 * Ω t) k.1 k.2 *
          π (C t * b * (C t)⁻¹ - b) l.1 l.2 := by
    filter_upwards [isOpenInProof_32.mem_nhds h0] with t ht k
    rw [derivEqMatrix π (fun i j => (hz i j t ht).differentiableAt) k.1 k.2, hDistStrictBound t ht]
    obtain ⟨Y, hY⟩ : ∃ Y, π (C t * b * (C t)⁻¹ - b) = Y := ⟨_, rfl⟩
    rw [hY]
    have hdiff : π (Ω t * (C t * b * (C t)⁻¹) - C t * b * (C t)⁻¹ * Ω t) =
        π (Ω t * Y - Y * Ω t) := by
      rw [← sub_eq_zero, ← map_sub, hValueNeZero]
      have e : Ω t * (C t * b * (C t)⁻¹) - C t * b * (C t)⁻¹ * Ω t - (Ω t * Y - Y * Ω t) =
          (Ω t * b - b * Ω t) + (Ω t * (C t * b * (C t)⁻¹ - b - Y) -
            (C t * b * (C t)⁻¹ - b - Y) * Ω t) := by
        noncomm_ring
      rw [e]
      exact V.add_mem (hb _ (mvPowerSeriesPderiv t ht)) (hV _ (mvPowerSeriesPderiv t ht) _ (hY ▸ hSurjectiveEqIdeal _))
    rw [hdiff]
    have hL := singleIdentity_147
      (π ∘ₗ (LinearMap.mulLeft ℂ (Ω t) - LinearMap.mulRight ℂ (Ω t))) Y k.1 k.2
    simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.sub_apply,
      LinearMap.mulLeft_apply, LinearMap.mulRight_apply] at hL
    rw [hL, Fintype.sum_prod_type' (fun i j => π (Ω t * single i j 1 - single i j 1 * Ω t) k.1 k.2 * Y i j)]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_comm _ _
  have hAnalyticAt_6 : ∀ k l : n × n, AnalyticAt ℂ
      (fun t => π (Ω t * single l.1 l.2 1 - single l.1 l.2 1 * Ω t) k.1 k.2) 0 := by
    intro k l
    have h := analyticAtGt_53
      (π ∘ₗ (LinearMap.mulRight ℂ (single l.1 l.2 (1 : ℂ)) - LinearMap.mulLeft ℂ (single l.1 l.2 1)))
      hAnalyticAtGt k.1 k.2
    simpa only [LinearMap.coe_comp, Function.comp_apply, LinearMap.sub_apply,
      LinearMap.mulLeft_apply, LinearMap.mulRight_apply] using h
  have hinit : (fun k : n × n => π (C 0 * b * (C 0)⁻¹ - b) k.1 k.2) = 0 := by
    funext k; simp [hC0Impl]
  have logHeightLeFinrank := hB0 (n × n) (fun t k => π (C t * b * (C t)⁻¹ - b) k.1 k.2)
    (fun t k l => π (Ω t * single l.1 l.2 1 - single l.1 l.2 1 * Ω t) k.1 k.2) 0
    (fun k => analyticAtGt_53 π (fun i j => hz i j 0 h0) k.1 k.2) hAnalyticAt_6 hDerivEqMul hinit
  intro t ht
  rw [← hValueNeZero]
  ext p q
  have hk := AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    (f := fun s => π (C s * b * (C s)⁻¹ - b) p q)
    (fun s hs => analyticAtGt_53 π (fun i j => hz i j s hs) p q) isPreconnectedInProof_12 h0
    (logHeightLeFinrank.mono fun s hs => congrFun hs (p, q)) ht
  exact hk

end

theorem hDrestrict_2 : ConstantZeroIdealIdentityCondition := by
  intro extInProof hU2Impl hB0 extInProof_102 d n _ _ _ _ c D 𝔥 hIsOpenEqIsOpenBall hDrestrict hc hdetImpl hom hw1 w hw
  obtain ⟨w1Impl, hAnalyticAtFunSum, hc1⟩ := hw1
  refine ⟨hdetImpl w hw, fun V b hV hb => ?_⟩
  show c w * b * (c w)⁻¹ - b ∈ V
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : ℂ → d → ℂ, ℓ = fun t => w1Impl + t • (w - w1Impl) := ⟨_, rfl⟩
  have hMulEqMulLeMulOfNonnegLeft_2 : ∀ t i, ℓ t i = w1Impl i + t * (w i - w1Impl i) := fun t i => by simp [hℓ]
  have hAnalyticAtEqBy_10 : ∀ t, AnalyticAt ℂ ℓ t := by
    intro t; rw [hℓ]; fun_prop
  have hContinuousEqContinuousConst : Continuous ℓ := by rw [hℓ]; fun_prop
  have hValueNonneg_25 : ℓ 0 = w1Impl := by simp [hℓ]
  have hLogEqLeTrans : ℓ 1 = w := by simp [hℓ]
  have hderImpl : ∀ t i, deriv (fun s => ℓ s i) t = w i - w1Impl i := by
    intro t i
    have h := ((hasDerivAt_id t).mul_const (w i - w1Impl i)).const_add (w1Impl i)
    simp only [id, one_mul] at h
    rw [show (fun s => ℓ s i) = fun s => w1Impl i + s * (w i - w1Impl i) from funext fun s => hMulEqMulLeMulOfNonnegLeft_2 s i]
    exact h.deriv
  have hT0Impl : (0 : ℂ) ∈ ℓ ⁻¹' D := by rw [Set.mem_preimage, hValueNonneg_25]; exact hAnalyticAtFunSum
  have coefficientNormInProof : (1 : ℂ) ∈ ℓ ⁻¹' D := by rw [Set.mem_preimage, hLogEqLeTrans]; exact hw
  have isPreconnectedInProof_12 : Convex ℝ (ℓ ⁻¹' D) := by
    intro x hx y hy a e ha he hae
    have hmem := hDrestrict hx hy ha he hae
    have hVolumeMeasure : (a : ℂ) + e = 1 := by exact_mod_cast hae
    show ℓ (a • x + e • y) ∈ D
    convert hmem using 1
    funext i
    simp only [Pi.add_apply, Pi.smul_apply, hMulEqMulLeMulOfNonnegLeft_2, Complex.real_smul]
    linear_combination (-(w1Impl i)) * hVolumeMeasure
  have hC : AnalyticOnNhdMatrixCondition ℂ (fun t => c (ℓ t)) (ℓ ⁻¹' D) := fun i j t ht => (hc i j (ℓ t) ht).comp (hAnalyticAtEqBy_10 t)
  obtain ⟨hHchain_4, -, hchain⟩ := extInProof_102 d n c D hIsOpenEqIsOpenBall hc hdetImpl
  have mvPowerSeriesPderiv : ∀ t ∈ ℓ ⁻¹' D, ∑ i, (w i - w1Impl i) • subringIdentity c i (ℓ t) ∈ 𝔥 := fun t ht =>
    Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hom _ ht i)
  have hAnalyticAtGt : ∀ p q, AnalyticAt ℂ (fun t => (∑ i, (w i - w1Impl i) • subringIdentity c i (ℓ t)) p q) 0 := by
    intro p q
    rw [show (fun t => (∑ i, (w i - w1Impl i) • subringIdentity c i (ℓ t)) p q) =
        fun t => ∑ i, (w i - w1Impl i) * subringIdentity c i (ℓ t) p q from
      funext fun t => by simp [Matrix.sum_apply]]
    exact Finset.analyticAt_fun_sum _ fun i _ =>
      analyticAt_const.mul ((hHchain_4 i p q (ℓ 0) hT0Impl).comp (hAnalyticAtEqBy_10 0))
  have hd : ∀ t ∈ ℓ ⁻¹' D, matrixInProof_35 ℂ (fun t => c (ℓ t)) t 1 =
      (∑ i, (w i - w1Impl i) • subringIdentity c i (ℓ t)) * c (ℓ t) := by
    intro t ht
    rw [hchain ℓ t (hAnalyticAtEqBy_10 t) ht]
    simp only [hderImpl]
  have key := mulMemV_2 extInProof hU2Impl hB0 hV hb (hIsOpenEqIsOpenBall.preimage hContinuousEqContinuousConst)
    isPreconnectedInProof_12.isPreconnected hT0Impl (by rw [hValueNonneg_25]; exact hc1) hC (fun t ht => hdetImpl _ ht) mvPowerSeriesPderiv hAnalyticAtGt hd 1 coefficientNormInProof
  rwa [hLogEqLeTrans] at key

end SiegelModularVarieties.SequenceOfBlowupsCondition
