import P.MilnorWoodMethod.VolumePositivity.DiamondLowerBound

noncomputable section

open MeasureTheory Metric Set Filter Topology

namespace Arithmetic.MilnorWood.VolumePositivity
open Hyperbolic (Space detIdentity)

private theorem qEqZero_25 {n : ℕ} (Q : MvPolynomial (Fin n) ℂ) (mvPolynomialInProof_1018 : Space n) {ε : ℝ}
    (hε : 0 < ε) (h : ∀ ζ ∈ ball mvPolynomialInProof_1018 ε, MvPolynomial.eval ζ Q = 0) : Q = 0 := by
  set N := Q.totalDegree + 1 with hXIdentity_2
  have hN : (0 : ℝ) < N := by positivity
  set δ : ℝ := ε / (2 * N) with hAddIdentity_8
  have hδ : 0 < δ := by positivity
  have hNatDegreeBound_2 : (N : ℝ) * δ = ε / 2 := by rw [hAddIdentity_8]; field_simp
  have hLe_2 : (δ : ℂ) ≠ 0 := by exact_mod_cast hδ.ne'
  refine MvPolynomial.eq_zero_of_eval_zero_at_prod_finset Q
    (fun i => (Finset.range N).image fun k : ℕ => mvPolynomialInProof_1018 i + (k : ℂ) * (δ : ℂ)) (fun i => ?_) (fun x hx => h x ?_)
  · rw [Finset.card_image_of_injective, Finset.card_range]
    · exact Nat.lt_succ_of_le (MvPolynomial.degreeOf_le_totalDegree Q i)
    · intro k l existsDenCast
      have hKlEqLog : (k : ℂ) * δ = l * δ := add_left_cancel existsDenCast
      exact_mod_cast mul_right_cancel₀ hLe_2 hKlEqLog
  · rw [mem_ball, dist_eq_norm]
    refine (pi_norm_lt_iff hε).2 fun i => ?_
    obtain ⟨k, hk, hxk⟩ := Finset.mem_image.1 (hx i)
    rw [Pi.sub_apply, ← hxk, add_sub_cancel_left, norm_mul, Complex.norm_natCast, Complex.norm_real,
      Real.norm_of_nonneg hδ.le]
    have hk' : (k : ℝ) ≤ N := by exact_mod_cast (Finset.mem_range.1 hk).le
    nlinarith

theorem fderivIdentityInr : ModelConditionCondition_72 := by
  intro hl n r X _ U φ W hU hφ hW hPolynomialGtAlgebraMap
  have hS := hU.1
  have circleMapInProof_4 := hl.fderivIdentity_2 n X U hS
  have hmodImpl := hl.detIdentityZeroLeOne n X U hS
  have hInrIdentity_10 : ∀ i, U.MvPolynomialEvalCondition_3 (W i) := fun i => ((hl.sliceInProof n X U hS).2 φ hφ).2.2.1 (W i) (Or.inr (hW i))
  have hContDiffEqContDiffId : ∀ {m : ℕ} (v : Space m), 0 ≤ detIdentity v := fun v => Finset.sum_nonneg fun i _ => by positivity
  obtain ⟨i₀, x₀, hx₀⟩ : ∃ i₀ x₀, W i₀ x₀ ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hPolynomialGtAlgebraMap (funext fun i => funext fun x => hcon i x)
  have hByIdentity_22 : x₀ ∈ U.Ω := by
    by_contra hx
    exact hx₀ ((hW i₀).2.1 x₀ hx)
  let q : X → Fin (n + 1) → ℂ := fun x => Fin.cons 1 (U.p x)
  let W' : Fin r × Fin (n + 1) → X → ℂ := fun k x => W k.1 x * q x k.2
  have hq : ∀ j, U.MvPolynomialEvalCondition_3 fun x => q x j := by
    intro j
    refine Fin.cases ?_ (fun j => ?_) j
    · exact hmodImpl.2.2.1 _ _ (hmodImpl.1 (MvPolynomial.C 1)) (fun x _ => by simp [q])
    · exact hmodImpl.2.2.1 _ _ (hmodImpl.1 (MvPolynomial.X j)) (fun x _ => by simp [q])
  have hHbound_7 : ∀ k, U.MvPolynomialEvalCondition_3 (W' k) := fun k => (hmodImpl.2.1 _ _ (hInrIdentity_10 k.1) (hq k.2)).2
  have hDetIdentityIdentity_4 : ∀ x, sNeMass W' x = sNeMass W x * (1 + detIdentity (U.p x)) := by
    intro x
    simp only [MilnorWood.sNeMass, detIdentity, W', q, Fintype.sum_prod_type, norm_mul, mul_pow, ← Finset.mul_sum,
      Finset.sum_mul, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, norm_one, one_pow]
  have hind : U.Indep (W' ∘ fun j : Fin n => (i₀, j.succ)) (W' (i₀, 0)) := by
    intro Q hQ
    by_contra hcon
    push Not at hcon
    obtain ⟨O, σ, hσ, hxO, hOneLeAlgebraMap, hdiff⟩ := (circleMapInProof_4.2.2.2.2.1 (W i₀)).1 (hW i₀).1 x₀ hByIdentity_22
    have hOx : O ∈ 𝓝 (U.p x₀) := hσ.1.mem_nhds hxO
    have hcont : ContinuousAt (W i₀ ∘ σ) (U.p x₀) := hdiff.continuousOn.continuousAt hOx
    have hHbound_4 : ∀ᶠ ζ in 𝓝 (U.p x₀), ζ ∈ O := hOx
    have hNeInProof : ∀ᶠ ζ in 𝓝 (U.p x₀), ζ ∈ O ∧ W i₀ (σ ζ) ≠ 0 :=
      hHbound_4.and (hcont.eventually_ne (by simpa [hOneLeAlgebraMap] using hx₀))
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1 hNeInProof
    apply hQ
    refine qEqZero_25 Q (U.p x₀) hε fun ζ hζ => ?_
    obtain ⟨hPointwiseSubmoduleEqHmaps, hHball_27⟩ := hball ζ hζ
    have hvalImpl := hcon (σ ζ) (hσ.2.2 ζ hPointwiseSubmoduleEqHmaps).1 (by simpa [W', q] using hHball_27)
    convert hvalImpl using 2
    congr 1
    funext j
    simp [W', q, (hσ.2.2 ζ hPointwiseSubmoduleEqHmaps).2, hHball_27]
  obtain ⟨V, J, h, C, hV, hh, hbound⟩ :=
    hl.spanBound_3 n X U (Fin r × Fin (n + 1)) W' (i₀, 0) (fun j => (i₀, j.succ)) hU hHbound_7 hind
  have hVU : V.Ω ⊆ U.Ω := by
    obtain ⟨g, _, hVeqImpl, _⟩ := hV.2.2.1
    intro x hx
    rw [hVeqImpl] at hx
    exact hx.1
  choose CastCharZeroIntegerData hCwImpl using fun i => (hW i).2.2
  have hSqrtIdentity_4 : ∀ x ∈ U.Ω, sNeMass W x ≤ (∑ i, CastCharZeroIntegerData i) * Real.exp (φ x) := by
    intro x hx
    rw [Finset.sum_mul]
    show ∑ i, ‖W i x‖ ^ 2 ≤ _
    exact Finset.sum_le_sum fun i _ => hCwImpl i x hx
  refine ⟨V, h, C, ⟨⟨J, hV⟩, V.Ω.indicator h, ⟨fun O σ hσ => ?_, fun x hx => indicator_of_notMem hx h,
    C * ∑ i, CastCharZeroIntegerData i, fun x hx => ?_⟩, ?_⟩, hh, fun x hx => ⟨(hbound x hx).1, hDetIdentityIdentity_4 x ▸ (hbound x hx).2.1⟩⟩
  · refine ((hV.2.2.2.1 h hh).1 O σ hσ).congr fun ξ hξ => ?_
    simp [indicator_of_mem (hσ.2.2 ξ hξ).1]
  · rw [indicator_of_mem hx]
    obtain ⟨hhx, -, hupImpl⟩ := hbound x hx
    rw [hDetIdentityIdentity_4 x] at hupImpl
    have hu : 0 < 1 + detIdentity (U.p x) := by linarith [hContDiffEqContDiffId (U.p x)]
    have ha : 0 < 1 + detIdentity (V.p x) := by linarith [hContDiffEqContDiffId (V.p x)]
    have hSqrtEqMulNonneg : 0 ≤ sNeMass W x := hContDiffEqContDiffId _
    have hlhs : 0 < ‖h x‖ ^ 2 * (1 + detIdentity (V.p x)) := by positivity
    have hC : 0 ≤ C := by
      by_contra hc
      push Not at hc
      have := mul_nonpos_of_nonpos_of_nonneg hc.le (mul_nonneg hSqrtEqMulNonneg hu.le)
      linarith
    have key : ‖h x‖ ^ 2 * (1 + detIdentity (V.p x)) ≤ C * (∑ i, CastCharZeroIntegerData i) * (Real.exp (φ x) * (1 + detIdentity (U.p x))) := by
      calc ‖h x‖ ^ 2 * (1 + detIdentity (V.p x)) ≤ C * (sNeMass W x * (1 + detIdentity (U.p x))) := hupImpl
        _ ≤ C * ((∑ i, CastCharZeroIntegerData i) * Real.exp (φ x) * (1 + detIdentity (U.p x))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hSqrtIdentity_4 x (hVU hx)) hu.le) hC
        _ = _ := by ring
    have hexpImpl : Real.exp ((φ + U.α - V.α) x) = Real.exp (φ x) * (1 + detIdentity (U.p x)) / (1 + detIdentity (V.p x)) := by
      simp only [Pi.add_apply, Pi.sub_apply, SpaceMvPolynomialIsCoveringMapOnData.α, Real.exp_sub, Real.exp_add, Real.exp_log hu, Real.exp_log ha]
    rw [hexpImpl, mul_div_assoc', le_div_iff₀ ha]
    exact key
  · obtain ⟨x, hx⟩ := hV.2.1
    intro heq
    have hx0 := congrFun heq x
    rw [indicator_of_mem hx] at hx0
    exact (hbound x hx).1 hx0

end Arithmetic.MilnorWood.VolumePositivity
