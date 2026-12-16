import Mathlib
import P.SiegelModularVarieties.UniformizingMaps.GoodValuationBound
import P.SiegelModularVarieties.UniformizingMaps.DerivationLeArithmeticAction
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace OptimalSubvarieties.UniformizingMaps
open Matrix Complex Filter Topology Metric SiegelModularVarieties SiegelModularVarieties.SequenceOfBlowupsCondition
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

section
open MvPolynomial
theorem elimMvPolynomial_2 : MvPolynomialElimCardCondition := by
  intro A κ _ elimInProof_4 θ 𝒰 c₀ hc
  have hπ : (∏ k ∈ 𝒰, (X k : MvPolynomial κ ℂ)).IsHomogeneous 𝒰.card := by
    simpa using IsHomogeneous.prod 𝒰 (fun i => (X i : MvPolynomial κ ℂ)) (fun _ => 1) fun i _ => isHomogeneous_X ℂ i
  set D : MvPolynomial κ ℂ := X c₀ * ∏ k ∈ 𝒰, X k with hD
  have isHomogeneousTotalDegree_4 : D.IsHomogeneous (1 + 𝒰.card) := (isHomogeneous_X ℂ c₀).mul hπ
  have hNeInProof : ∀ T ∈ elimCard_4 elimInProof_4 θ 𝒰, θ T c₀ ≠ 0 := fun T h => Finset.prod_ne_zero_iff.1 h.2 _ hc
  have hDe : ∀ T, eval (θ T) D = θ T c₀ * ∏ k ∈ 𝒰, θ T k := fun T => by simp [hD]
  have hvar : ∀ j, ∃ Q : MvPolynomial κ ℂ, Q.IsHomogeneous (1 + 𝒰.card) ∧
      ∀ T ∈ elimCard_4 elimInProof_4 θ 𝒰, eval (θ T) Q = eval (θ T) D * elimCard_2 θ c₀ 𝒰 T j := by
    rintro (_ | k)
    · refine ⟨X c₀ ^ (1 + 𝒰.card), isHomogeneous_X_pow _ _, fun T h => ?_⟩
      rw [hDe, mul_assoc, show elimCard_2 θ c₀ 𝒰 T none = θ T c₀ ^ 𝒰.card / ∏ k ∈ 𝒰, θ T k from rfl,
        mul_div_cancel₀ _ h.2, map_pow, eval_X, pow_add, pow_one]
    · refine ⟨X k * ∏ k ∈ 𝒰, X k, (isHomogeneous_X ℂ k).mul hπ, fun T h => ?_⟩
      rw [hDe, mul_right_comm, show elimCard_2 θ c₀ 𝒰 T (some k) = θ T k / θ T c₀ from rfl, mul_div_cancel₀ _ (hNeInProof T h)]
      simp
  have hclImpl : ∀ f : MvPolynomial (Option κ) ℂ, ∃ (n : ℕ) (Q : MvPolynomial κ ℂ), Q.IsHomogeneous ((1 + 𝒰.card) * n) ∧
      ∀ T ∈ elimCard_4 elimInProof_4 θ 𝒰, eval (θ T) Q = eval (θ T) D ^ n * eval (elimCard_2 θ c₀ 𝒰 T) f := fun f => by
    induction f using MvPolynomial.induction_on with
    | C a => exact ⟨0, C a, isHomogeneous_C _ _, fun T _ => by simp⟩
    | add p q hp hq =>
      obtain ⟨n, P, h1, h2⟩ := hp
      obtain ⟨n', Q, h3, h4⟩ := hq
      refine ⟨n + n', P * D ^ n' + D ^ n * Q, by
        rw [mul_add]; exact (h1.mul (isHomogeneousTotalDegree_4.pow n')).add ((isHomogeneousTotalDegree_4.pow n).mul h3), fun T h => ?_⟩
      simp only [map_add, map_mul, map_pow, h2 T h, h4 T h]
      ring
    | mul_X p j hp =>
      obtain ⟨n, P, h1, h2⟩ := hp
      obtain ⟨Q, h3, h4⟩ := hvar j
      refine ⟨n + 1, P * Q, by rw [mul_add, mul_one]; exact h1.mul h3, fun T h => ?_⟩
      simp only [map_mul, h2 T h, h4 T h, eval_X]
      ring
  have subringLeCard : ∀ f : MvPolynomial (Option κ) ℂ, ∃ Φ ∈ F.isHomogeneousIdentity θ, ∀ T ∈ elimInProof_4,
      (Φ T ≠ 0 ↔ T ∈ elimCard_4 elimInProof_4 θ 𝒰 ∧ eval (elimCard_2 θ c₀ 𝒰 T) f ≠ 0) := fun f => by
    obtain ⟨n, Q, h1, h2⟩ := hclImpl f
    refine ⟨fun T => eval (θ T) (D * Q), ⟨_, _, isHomogeneousTotalDegree_4.mul h1, fun _ => trivial, rfl⟩, fun T hT => ⟨fun h => ?_, fun h => ?_⟩⟩
    · simp only [map_mul (eval (θ T)) D, mul_ne_zero_iff] at h
      have hO : T ∈ elimCard_4 elimInProof_4 θ 𝒰 := ⟨hT, right_ne_zero_of_mul (hDe T ▸ h.1)⟩
      exact ⟨hO, right_ne_zero_of_mul (h2 T hO ▸ h.2)⟩
    · have h3 : eval (θ T) D ≠ 0 := hDe T ▸ mul_ne_zero (hNeInProof T h.1) h.1.2
      simp only [map_mul (eval (θ T)) D, h2 T h.1]
      exact mul_ne_zero h3 (mul_ne_zero (pow_ne_zero _ h3) h.2)
  refine ⟨subringLeCard, fun himgImpl W hW ⟨powerSeries, hT0Impl⟩ => ?_⟩
  have aevalNeZero : ∀ k (P : MvPolynomial κ ℂ), P.IsHomogeneous k → ∀ T ∈ elimCard_4 elimInProof_4 θ 𝒰,
      (eval (elimCard_2 θ c₀ 𝒰 T) (rename some P) = 0 ↔ eval (θ T) P = 0) := fun k P hP T h => by
    rw [eval_rename, show elimCard_2 θ c₀ 𝒰 T ∘ some = (θ T c₀)⁻¹ • θ T from funext fun k => div_eq_inv_mul _ _, mvPolynomialIdentity_2 hP,
      mul_eq_zero_iff_left (pow_ne_zero _ (inv_ne_zero (hNeInProof T h)))]
  have hmem : ∀ f, f ∈ vanishingIdeal ℂ (elimCard_2 θ c₀ 𝒰 '' (W ∩ elimCard_4 elimInProof_4 θ 𝒰)) ↔
      ∀ T ∈ W ∩ elimCard_4 elimInProof_4 θ 𝒰, eval (elimCard_2 θ c₀ 𝒰 T) f = 0 := fun f =>
    ⟨fun h T hT => h _ ⟨T, hT, rfl⟩, by rintro h _ ⟨T, hT, rfl⟩; exact h T hT⟩
  obtain ⟨𝒯, degreeEqSum_2, hWe⟩ := hW.1
  have indepInProof_42 : ∀ T ∈ W, T ∈ elimInProof_4 := fun T h => (hWe ▸ h : T ∈ {τ ∈ elimInProof_4 | ∀ f ∈ 𝒯, f τ = 0}).1
  refine ⟨vanishingIdeal ℂ (elimCard_2 θ c₀ 𝒰 '' (W ∩ elimCard_4 elimInProof_4 θ 𝒰)), ⟨fun h => ?_, fun {f f'} h => ?_⟩, fun z hz => ?_,
    fun T hT => ⟨fun h => ?_, fun h f hf => (hmem f).1 hf T ⟨h, hT⟩⟩⟩
  · simpa using (hmem 1).1 (h ▸ Submodule.mem_top) powerSeries hT0Impl
  · obtain ⟨Φ, h1, h2⟩ := subringLeCard f
    obtain ⟨Φ', h3, h4⟩ := subringLeCard f'
    refine (hW.2.2 _ _ ⟨{Φ}, Set.singleton_subset_iff.2 h1, rfl⟩ ⟨{Φ'}, Set.singleton_subset_iff.2 h3, rfl⟩
      fun T hT => ?_).imp (fun h5 => (hmem f).2 fun T hT => by_contra fun h6Impl =>
        (h2 T hT.2.1).2 ⟨hT.2, h6Impl⟩ ((h5 hT.1).2 Φ rfl)) fun h5 => (hmem f').2 fun T hT => by_contra fun h6Impl =>
        (h4 T hT.2.1).2 ⟨hT.2, h6Impl⟩ ((h5 hT.1).2 Φ' rfl)
    by_cases h5 : Φ T = 0
    · exact Or.inl ⟨indepInProof_42 T hT, fun _ h => h ▸ h5⟩
    · refine Or.inr ⟨indepInProof_42 T hT, fun _ h' => h' ▸ by_contra fun h6Impl => ?_⟩
      obtain ⟨h7, h8Impl⟩ := (h2 T (indepInProof_42 T hT)).1 h5
      exact mul_ne_zero h8Impl ((h4 T (indepInProof_42 T hT)).1 h6Impl).2 (map_mul (eval _) f f' ▸ (hmem _).1 h T ⟨hT, h7⟩)
  · have hz' : ∀ f, (∀ T ∈ elimCard_4 elimInProof_4 θ 𝒰, eval (elimCard_2 θ c₀ 𝒰 T) f = 0) → eval z f = 0 := fun f h =>
      hz f ((hmem f).2 fun T hT => h T hT.2)
    have z1Impl : z (some c₀) = 1 := by
      have := hz' (X (some c₀) - 1) fun T h => by simp [elimCard_2, F.totalDegreeEqAeval, hNeInProof T h]
      rwa [(eval z).map_sub, eval_X, (eval z).map_one, sub_eq_zero] at this
    have z2Impl : z none * ∏ k ∈ 𝒰, z (some k) = 1 := by
      have := hz' (X none * ∏ k ∈ 𝒰, X (some k) - 1) fun T h => by
        have h1 := hNeInProof T h
        have h2 := h.2
        simp only [map_sub, map_mul, map_prod, map_one, eval_X, elimCard_2, Option.elim, F.totalDegreeEqAeval, Finset.prod_div_distrib,
          Finset.prod_const]
        field_simp
        ring
      rw [(eval z).map_sub, (eval z).map_mul, eval_prod, (eval z).map_one, sub_eq_zero] at this
      simpa only [eval_X] using this
    obtain ⟨T, hT, s, -, h⟩ := himgImpl (z ∘ some) (right_ne_zero_of_mul_eq_one z2Impl) fun k P hP h0 => by
      rw [← eval_rename]
      exact hz' _ fun T hT => (aevalNeZero k P hP T hT).2 (h0 T hT.1)
    have h1 : ∀ k, z (some k) = s * θ T k := congrFun h
    simp only [h1, Finset.prod_mul_distrib, Finset.prod_const] at z1Impl z2Impl
    have h2 : ∏ k ∈ 𝒰, θ T k ≠ 0 := right_ne_zero_of_mul (right_ne_zero_of_mul_eq_one z2Impl)
    have h3 : s ^ 𝒰.card * θ T c₀ ^ 𝒰.card = 1 := by rw [← mul_pow, z1Impl, one_pow]
    refine ⟨T, ⟨hT, h2⟩, funext ?_⟩
    rintro (_ | k)
    · refine (div_eq_iff h2).2 ?_
      linear_combination (-θ T c₀ ^ 𝒰.card) * z2Impl + (z none * ∏ k ∈ 𝒰, θ T k) * h3
    · refine (div_eq_iff (right_ne_zero_of_mul_eq_one z1Impl)).2 ?_
      rw [h1]
      linear_combination (-θ T k) * z1Impl
  · rw [hWe]
    refine ⟨hT.1, fun Φ hΦ => ?_⟩
    obtain ⟨k, P, hP, -, rfl⟩ := degreeEqSum_2 hΦ
    exact (aevalNeZero k P hP T hT).1 (h _ ((hmem _).2 fun T' hT' => (aevalNeZero k P hP T' hT'.2).2
      ((hWe ▸ hT'.1 : T' ∈ {τ ∈ elimInProof_4 | ∀ f ∈ 𝒯, f τ = 0}).2 _ hΦ)))
end

open Module in
theorem zEqZero {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] (φ : ι → Dual ℂ (κ → ℂ)) (h : ∀ z : κ → ℂ, (∀ i, φ i z = 0) → z = 0) :
    ∃ f : κ → ι, ∀ z : κ → ℂ, (∀ p, φ (f p) z = 0) → z = 0 := by
  let T : (κ → ℂ) →ₗ[ℂ] ι → ℂ := LinearMap.pi φ
  have hT : Function.Injective T := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    exact fun z hz => h z fun i => congrFun hz i
  have hspanImpl : Submodule.span ℂ (Set.range φ) = ⊤ := by
    refine Submodule.eq_top_iff'.mpr fun ψ => ?_
    obtain ⟨χ, rfl⟩ := LinearMap.dualMap_surjective_of_injective hT ψ
    have hχ : T.dualMap χ = ∑ i, χ (fun j => if i = j then 1 else 0) • φ i := by
      refine LinearMap.ext fun z => ?_
      simp [LinearMap.dualMap_apply, LinearMap.pi_apply_eq_sum_univ χ (T z), T, mul_comm]
    rw [hχ]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  obtain ⟨μ, a, -, hs, hli⟩ := exists_linearIndependent' ℂ φ
  let B : Basis μ ℂ (Dual ℂ (κ → ℂ)) := Basis.mk hli (by rw [hs, hspanImpl])
  let e : μ ≃ κ := B.indexEquiv (Pi.basisFun ℂ κ).dualBasis
  refine ⟨fun p => a (e.symm p), fun z hz => ?_⟩
  have hB : ∀ k, Dual.eval ℂ (κ → ℂ) z (B k) = 0 := fun k => by
    simpa [B] using hz (e k)
  have h0 : Dual.eval ℂ (κ → ℂ) z = 0 := B.ext fun k => by simpa using hB k
  exact (forall_dual_apply_eq_zero_iff ℂ z).mp fun ψ => by
    simpa using LinearMap.congr_fun h0 ψ


theorem expCondition_11 {F : ℂ → ℂ} (C C' : ℝ) (n : ℕ) (hC' : 0 ≤ C')
    (h : ∀ u : ℂ, |u.re| ≤ 1 → 1 ≤ u.im → ‖F u‖ ≤ C * (C' * Real.exp (C' * u.im)) ^ n) : ExpCondition_11 F := by
  refine ⟨|C| * C' ^ n + n * C', fun u h1 h2 => (h u h1 h2).trans ?_⟩
  rw [mul_pow, ← Real.exp_nat_mul, ← mul_assoc, ← mul_assoc]
  exact mul_le_mul ((mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)).trans
    (le_add_of_nonneg_right (by positivity))) (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_left (by positivity)) (by linarith))) (Real.exp_pos _).le (by positivity)

theorem expCondition_15 {F F' H : ℂ → ℂ} (h : ExpCondition_11 F) (h' : ExpCondition_11 F') (hH : ∀ u ∈ HsInProof, ‖H u‖ ≤ ‖F u‖ * ‖F' u‖) : ExpCondition_11 H := by
  obtain ⟨C, h⟩ := h
  obtain ⟨C', h'⟩ := h'
  have k : ∀ (A : ℝ) (u : ℂ), A ≤ |C| + |C'| → 1 ≤ u.im →
      A * Real.exp (A * u.im) ≤ (|C| + |C'|) * Real.exp ((|C| + |C'|) * u.im) := fun A u h1 h2 =>
    mul_le_mul h1 (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right h1 (by linarith))) (Real.exp_pos _).le (by positivity)
  refine expCondition_11 1 (|C| + |C'|) 2 (by positivity) fun u h1 h2 => (hH u (lt_of_lt_of_le one_pos h2)).trans ?_
  rw [one_mul, sq]
  exact mul_le_mul ((h u h1 h2).trans (k C u (by linarith [le_abs_self C, abs_nonneg C']) h2))
    ((h' u h1 h2).trans (k C' u (by linarith [le_abs_self C', abs_nonneg C]) h2)) (norm_nonneg _) (by positivity)

theorem valuationBoundCanonicalHeights : SubmoduleInrSubmoduleCondition_2 := by
  intro _ analyticAtAnalyticAtConst valuationBound valuationBoundCanonicalHeights_2 canonicalHeights_11 isAlgebraicInProof_11 g r M c 𝒯 hG 𝒰 hbig c₀ hc₀ U ⟨hΓ, mvPowerSeriesPderiv, hx⟩ hU
  classical
  obtain ⟨hopImpl, hcvImpl, 𝓗, hH, hcoImpl, hderImpl, intermediateFieldAdjoin_53, -⟩ := valuationBound g r
  set θ : submoduleInProof_9 (g + r) → ℂ := fun v => ∏ k ∈ 𝒰, co M (sym v) k with hθ
  have hmem : ∀ v, v ∈ U.Ω ↔ v ∈ submoduleZModIdentity g r ∧ θ v ≠ 0 := fun v => by rw [mvPowerSeriesPderiv]; rfl
  have hEmbeddingEqNormEmbeddingLeHouse_2 : θ ∈ 𝓗 := prodMembership_8 _ fun k => intermediateFieldAdjoin_53 M k
  have hAevalEqPow : ∀ k, θ ^ k ∈ 𝓗 := fun k => 𝓗.pow_mem hEmbeddingEqNormEmbeddingLeHouse_2 k
  let 𝓜 : Subalgebra ℂ (submoduleInProof_9 (g + r) → ℂ) :=
    { carrier := {φ | ∃ (k : ℕ) (F : submoduleInProof_9 (g + r) → ℂ), F ∈ 𝓗 ∧ ∀ v ∈ U.Ω, φ v * θ v ^ k = F v}
      mul_mem' := by
        rintro φ ψ ⟨k, F, hF, h⟩ ⟨k', F', hF', h'⟩
        refine ⟨k + k', F * F', 𝓗.mul_mem hF hF', fun v hvImpl => ?_⟩
        simp only [Pi.mul_apply, ← h v hvImpl, ← h' v hvImpl]
        ring
      add_mem' := by
        rintro φ ψ ⟨k, F, hF, h⟩ ⟨k', F', hF', h'⟩
        refine ⟨k + k', F * θ ^ k' + F' * θ ^ k, 𝓗.add_mem (𝓗.mul_mem hF (hAevalEqPow _)) (𝓗.mul_mem hF' (hAevalEqPow _)),
          fun v hvImpl => ?_⟩
        simp only [Pi.mul_apply, Pi.add_apply, Pi.pow_apply, ← h v hvImpl, ← h' v hvImpl]
        ring
      algebraMap_mem' := fun c => ⟨0, _, 𝓗.algebraMap_mem c, fun v _ => by simp⟩ }
  have hAnalyticAtIdentity_10 : ∀ F ∈ 𝓗, ∀ v ∈ U.Ω, AnalyticAt ℂ F v := fun F hF v hvImpl => ((hH F).1 hF).1 v ((hmem v).1 hvImpl).1
  have han : ∀ φ ∈ 𝓜, AnalyticOnNhd ℂ φ U.Ω := by
    rintro φ ⟨k, F, hF, h⟩ v hvImpl
    refine ((hAnalyticAtIdentity_10 F hF v hvImpl).div (hAnalyticAtIdentity_10 _ (hAevalEqPow k) v hvImpl) (pow_ne_zero k ((hmem v).1 hvImpl).2)).congr ?_
    filter_upwards [U.isOpen.mem_nhds hvImpl] with y hy
    rw [Pi.div_apply, ← h y hy, Pi.pow_apply, mul_div_cancel_right₀ _ (pow_ne_zero k ((hmem y).1 hy).2)]
  have hNeInProof : ∀ v ∈ U.Ω, ∀ k ∈ 𝒰, co M (sym v) k ≠ 0 := fun v hvImpl => Finset.prod_ne_zero_iff.1 ((hmem v).1 hvImpl).2
  have hsub : ∀ F ∈ 𝓗, F ∈ 𝓜 := fun F hF => ⟨0, F, hF, fun v _ => by simp⟩
  have hinv : ∀ k ∈ 𝒰, (fun v => (co M (sym v) k)⁻¹) ∈ 𝓜 := fun k hk =>
    ⟨1, _, prodMembership_8 (𝒰.erase k) fun j => intermediateFieldAdjoin_53 M j, fun v hvImpl => by
      simp only [pow_one, hθ, ← Finset.mul_prod_erase _ _ hk, inv_mul_cancel_left₀ (hNeInProof v hvImpl k hk)]⟩
  have t1 : ∀ F ∈ 𝓗, lamInProof U F := fun F hF β hβ => by
    obtain ⟨-, C, n, h⟩ := (hH F).1 hF
    obtain ⟨C', h1, h2⟩ := canonicalHeights_11 g r _ U hU β hβ
    exact expCondition_11 C C' n (by linarith) fun u a b => h _ (hU.mem _ (hβ.2.1 (lt_of_lt_of_le one_pos b))) _
      (one_le_mul_of_one_le_of_one_le h1 (Real.one_le_exp (by positivity))) (h2 u a b)
  have t2 : ∀ k ∈ 𝒰, lamInProof U fun v => (co M (sym v) k)⁻¹ := fun k hk β hβ => by
    obtain ⟨C, n, h⟩ := valuationBoundCanonicalHeights_2 g M 𝒯 hG.maxIdentity
    obtain ⟨C', h1, h2⟩ := canonicalHeights_11 g r _ U hU β hβ
    refine expCondition_15 (lamInProof_47 (φ := fun v => (((2 + ‖U.x v‖) ^ (𝒰.card + 1) : ℝ) : ℂ)) 1 (𝒰.card + 1) zero_le_one
      (fun v _ => by rw [Complex.norm_real, Real.norm_of_nonneg (by positivity), one_mul]) β hβ)
      (expCondition_11 (F := fun u => ((‖spanBound M (rankLeMinpoly (sym (β u)))‖⁻¹ : ℝ) : ℂ)) C C' n (by linarith) fun u a b => ?_) fun u hu => ?_
    · have hm := hU.mem _ (hβ.2.1 (lt_of_lt_of_le one_pos b))
      have h0 : sym (isTranscendenceBasisEqTrdeg (rankLeMinpoly (sym (β u)))) = rankLeMinpoly (sym (β u)) := symIdentity_2 hm.2.1
      have := h (isTranscendenceBasisEqTrdeg (rankLeMinpoly (sym (β u)))) (by show sym _ ∈ pNeEval g; rw [h0]; exact hm.2) _
        (one_le_mul_of_one_le_of_one_le h1 (Real.one_le_exp (by positivity))) (h2 u a b).1
      rwa [Complex.norm_real, Real.norm_of_nonneg (by positivity), ← h0]
    · have hvImpl := hβ.2.1 hu
      obtain ⟨j, hj⟩ := hbig.2 none
      have h3 : 0 < ‖spanBound M (rankLeMinpoly (sym (β u)))‖ := norm_pos_iff.2 fun h0 => hNeInProof _ hvImpl _ hj (by rw [spanBoundIdentity, h0]; rfl)
      have h4 : ‖spanBound M (rankLeMinpoly (sym (β u)))‖ ≤ ‖co M (sym (β u))‖ :=
        (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun j => spanBoundIdentity M _ j ▸ norm_le_pi_norm _ _
      have h5 := (normLeElimCard (X := detEqUniv g r) (θ := co M) (T := sym (β u)) hc₀ ((hmem _).1 hvImpl)).2 k hk
      rw [Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity),
        norm_inv, ← div_eq_mul_inv, le_div_iff₀ h3, inv_mul_le_iff₀ (norm_pos_iff.2 (hNeInProof _ hvImpl k hk)), mul_comm, hx]
      exact h4.trans h5
  have t3Impl : ∀ φ ψ, lamInProof U φ → lamInProof U ψ → lamInProof U (φ * ψ) := fun φ ψ h h' β hβ =>
    expCondition_15 (h β hβ) (h' β hβ) fun u _ => norm_mul_le _ _
  have univPiFinset : lamInProof U (∏ k ∈ 𝒰, fun v => (co M (sym v) k)⁻¹) := Finset.prod_induction _ _ t3Impl (t1 1 𝓗.one_mem) t2
  have ltOfLeOfNeSubAddCancel : ∀ φ ∈ 𝓜, lamInProof U φ := by
    rintro φ ⟨k, F, hF, h⟩ β hβ
    have h1 : lamInProof U ((∏ k ∈ 𝒰, fun v => (co M (sym v) k)⁻¹) ^ k) := by
      clear h
      induction k with
      | zero => exact t1 1 𝓗.one_mem
      | succ k ih => rw [pow_succ]; exact t3Impl _ _ ih univPiFinset
    refine expCondition_15 (t1 F hF β hβ) (h1 β hβ) fun u hu => le_of_eq ?_
    rw [← norm_mul, ← h _ (hβ.2.1 hu), Pi.pow_apply, Finset.prod_apply, Finset.prod_inv_distrib, inv_pow,
      mul_inv_cancel_right₀ (pow_ne_zero _ ((hmem _).1 (hβ.2.1 hu)).2)]
  refine ⟨𝓜, fun F hF => hsub F ((hH F).2 hF), hinv, fun φ hφ => ⟨ltOfLeOfNeSubAddCancel φ hφ, ?_⟩, fun P f hP ⟨v1, hv1, hch⟩ =>
    ⟨han, ?_, fun p => ⟨hsub _ (hcoImpl p), hx ▸ 𝓜.mul_mem (hsub _ (intermediateFieldAdjoin_53 M (f p))) (hinv _ hc₀)⟩,
      fun φ hφ hi => (isAlgebraicInProof_11 _ _ U P _ hP hU.conn).2 v1 hv1 hch φ (han φ hφ) hi (ltOfLeOfNeSubAddCancel φ hφ), (isAlgebraicInProof_11 _ _ U P _ hP hU.conn).1⟩⟩
  · obtain ⟨k, F, hF, h⟩ := hφ
    convert analyticAtAnalyticAtConst _ _ (θ * F) hopImpl hcvImpl ((hH _).1 (𝓗.mul_mem hEmbeddingEqNormEmbeddingLeHouse_2 hF)).1 using 1
    ext v
    refine ⟨fun hvImpl => ⟨((hmem v).1 hvImpl.1).1, mul_ne_zero ((hmem v).1 hvImpl.1).2
      (h v hvImpl.1 ▸ mul_ne_zero hvImpl.2 (pow_ne_zero _ ((hmem v).1 hvImpl.1).2))⟩, fun hvImpl => ?_⟩
    have h1 := (hmem v).2 ⟨hvImpl.1, left_ne_zero_of_mul hvImpl.2⟩
    exact ⟨h1, left_ne_zero_of_mul (h v h1 ▸ right_ne_zero_of_mul hvImpl.2)⟩
  · intro φ hφ z
    obtain ⟨k, F, hF, h⟩ := id hφ
    refine ⟨k + k, _, 𝓗.sub_mem (𝓗.mul_mem (hderImpl F hF z) (hAevalEqPow k)) (𝓗.mul_mem hF (hderImpl _ (hAevalEqPow k) z)), fun v hvImpl => ?_⟩
    have h1 : F =ᶠ[𝓝 v] φ * θ ^ k := Filter.mem_of_superset (U.isOpen.mem_nhds hvImpl) fun y hy => (h y hy).symm
    simp only [Pi.sub_apply, Pi.mul_apply]
    rw [h1.fderiv_eq, fderiv_mul (han φ hφ v hvImpl).differentiableAt (hAnalyticAtIdentity_10 _ (hAevalEqPow k) v hvImpl).differentiableAt, ← h v hvImpl]
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul, Pi.pow_apply]
    ring

end OptimalSubvarieties.UniformizingMaps
