import P.MilnorWoodMethod.HolomorphicFormNorms.MapMulAlgEquivEq
import P.MilnorWoodMethod.HolomorphicFormNorms.Forms

noncomputable section

namespace Arithmetic.MilnorWood.FormsL2Norm

open MeasureTheory Set Filter Topology Metric Polynomial
open scoped LaurentSeries ENNReal ComplexOrder
open GenusImpl PointedCurveAlgebra
open Hyperbolic (Space detIdentity)
open GenusImpl PointedCurveAlgebra
open Hyperbolic (Space detIdentity)

namespace unfoldBGt

theorem detIdentityLtSum {P : ℂ → Prop} (h : ∀ᶠ s in 𝓝[≠] (0 : ℂ), P s) :
    ∃ ε > (0 : ℝ), ∀ s : ℂ, s ≠ 0 → ‖s‖ < ε → P s := by
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at h
  obtain ⟨ε, hε, h⟩ := h
  exact ⟨ε, hε, fun s hs hlt => h (by simpa [dist_zero_right] using hlt) hs⟩

theorem sMembership_23 {e : ℕ} {r : ℝ} (he : 0 < e) (hr : 0 < r) :
    ∀ᶠ s in 𝓝[≠] (0 : ℂ), s ∈ arithmeticInProof_5 e r := by
  have h1 : Tendsto (fun s : ℂ => ‖s‖ ^ e) (𝓝 0) (𝓝 0) := by
    have := (show Continuous fun s : ℂ => ‖s‖ ^ e by fun_prop).tendsto (0 : ℂ)
    simpa [zero_pow he.ne'] using this
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (h1.eventually_lt_const hr)]
    with s hs hlt
  exact ⟨hs, hlt⟩

theorem orderNonpos {X : Type} {σ : ℂ → X} {ψ : X → ℝ} {b K : ℝ}
    (hK : ∀ᶠ s in 𝓝[≠] (0 : ℂ), ψ (σ s) ≤ K) (hb : LogCondition_2 σ ψ (-b)) : b ≤ 0 := by
  obtain ⟨c, hc⟩ := hb
  by_contra hpos
  push_neg at hpos
  have ht : Tendsto (fun s : ℂ => (2 * b) * Real.log ‖s‖) (𝓝[≠] (0 : ℂ)) atBot :=
    (Real.tendsto_log_nhdsGT_zero.comp tendsto_norm_nhdsNE_zero).const_mul_atBot (by linarith)
  obtain ⟨s, h1, h2, h3⟩ := (hc.and (hK.and (ht.eventually_lt_atBot (-c - K)))).exists
  have hl : Real.log (‖s‖ ^ 2) = 2 * Real.log ‖s‖ := by rw [Real.log_pow]; norm_num
  rw [hl] at h1
  have := (abs_le.mp h1).1
  nlinarith

theorem subfieldEqPow {g : ℕ} {C C' : MvPolynomialPolynomialConstBallData ℂ g} (hMatrixBound : C.cardLeDistBound = C'.cardLeDistBound) (hE : C.ValuationSubringMvPolynomial)
    (hEImpl : C'.ValuationSubringMvPolynomial) (hc : ∀ j w : ℕ, C.c j w = C'.c j w) : C = C' := by
  have hf : C.f = C'.f := by
    funext j
    ext n
    by_cases hn : n + j < 0
    · have h1 := hE j (n + j) hn
      have h2 := hEImpl j (n + j) hn
      simp only [MvPolynomialPolynomialConstBallData.c, add_sub_cancel_right] at h1 h2
      rw [h1, h2]
    · push_neg at hn
      have h := hc j (n + j).toNat
      rw [Int.toNat_of_nonneg hn] at h
      simpa only [MvPolynomialPolynomialConstBallData.c, add_sub_cancel_right] using h
  cases C
  cases C'
  simp only [MvPolynomialPolynomialConstBallData.mk.injEq]
  exact ⟨hMatrixBound, hf⟩

theorem hrootsMem (bGt : ModelCondition) {n : ℕ} {X : Type} [TopologicalSpace X] {U : SpaceMvPolynomialIsCoveringMapOnData X n}
    (hU : U.IsConnectedCondition) {f : X → ℂ} (hf : U.OpensDifferentiableAtToMulData f) {M : ℝ} (hM : ∀ x ∈ U.Ω, ‖f x‖ ≤ M) :
    ∀ x ∈ U.Ω, ∀ x' ∈ U.Ω, f x = f x' := by
  classical
  set d := U.asIdealEqP
  let g : Fin (d + 1) → X → ℂ := fun m x => if x ∈ U.Ω then f x ^ (m : ℕ) else 0
  have hg : ∀ m, g m ∈ U.isBoundedAtImInftyGtModularForm (((0 : ℕ) : ℝ) • U.α) := by
    intro m
    refine ⟨?_, ?_, ?_⟩
    · intro O σ hσ
      refine ((hf O σ hσ).pow (m : ℕ)).congr fun ξ hξ => ?_
      simp [g, (hσ.2.2 ξ hξ).1]
    · intro x hx
      simp [g, hx]
    · refine ⟨max M 1 ^ (2 * d), fun x hx => ?_⟩
      simp only [g, if_pos hx, Nat.cast_zero, zero_smul, Pi.zero_apply, Real.exp_zero, mul_one]
      rw [norm_pow, ← pow_mul]
      calc ‖f x‖ ^ ((m : ℕ) * 2) ≤ max M 1 ^ ((m : ℕ) * 2) :=
            pow_le_pow_left₀ (norm_nonneg _) ((hM x hx).trans (le_max_left _ _)) _
        _ ≤ max M 1 ^ (2 * d) :=
            pow_le_pow_right₀ (le_max_right _ _) (by have := m.is_lt; omega)
  have hfin := bGt.sliceInProof n X U hU.1
  have primeFactorsInProof_6 : U.ContinuousOnClosedBallCondition (((0 : ℕ) : ℝ) • U.α) := by
    rw [Nat.cast_zero, zero_smul]
    exact Submodule.zero_mem _
  obtain ⟨-, hmodImpl, -⟩ := hfin.2 _ primeFactorsInProof_6
  have := hmodImpl
  have hdim : Module.finrank ℂ (Submodule.span ℂ (U.isBoundedAtImInftyGtModularForm (((0 : ℕ) : ℝ) • U.α))) ≤ d := by
    have := hfin.1 0
    simpa [dim] using this
  let v : Fin (d + 1) → Submodule.span ℂ (U.isBoundedAtImInftyGtModularForm (((0 : ℕ) : ℝ) • U.α)) :=
    fun m => ⟨g m, Submodule.subset_span (hg m)⟩
  have hnot : ¬ LinearIndependent ℂ v := by
    intro hli
    have := hli.fintype_card_le_finrank
    simp only [Fintype.card_fin] at this
    omega
  obtain ⟨a, ha, i, hi⟩ := Fintype.not_linearIndependent_iff.mp hnot
  have hvalImpl : ∀ x ∈ U.Ω, ∑ m, a m * f x ^ (m : ℕ) = 0 := by
    intro x hx
    have := congrArg (fun w : Submodule.span ℂ (U.isBoundedAtImInftyGtModularForm (((0 : ℕ) : ℝ) • U.α)) =>
      (w : X → ℂ) x) ha
    simpa [v, g, hx, Finset.sum_apply] using this
  set P : ℂ[X] := ∑ m : Fin (d + 1), Polynomial.monomial (m : ℕ) (a m) with hPdef
  have hP : P ≠ 0 := by
    intro h
    apply hi
    have := congrArg (fun q : ℂ[X] => q.coeff (i : ℕ)) h
    simpa [hPdef, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Fin.val_inj] using this
  have oneLeExpExp : ∀ x ∈ U.Ω, f x ∈ {z : ℂ | P.IsRoot z} := by
    intro x hx
    simpa [hPdef, Polynomial.eval_finsetSum, Polynomial.eval_monomial] using hvalImpl x hx
  intro x hx x' hx'
  exact hU.2.isPreconnected.constant_of_mapsTo (Polynomial.finite_setOfPred_isRoot hP).isDiscrete
    ((bGt.fderivIdentity_2 n X U hU.1).2.2.2.2.2.1 f hf) (fun y hy => oneLeExpExp y hy) hx hx'

theorem normLeM {X : Type} [TopologicalSpace X] {U : SpaceMvPolynomialIsCoveringMapOnData X 1} {k : ℕ}
    {β : Fin k → Option ℂ} {e : Fin k → ℕ} {σ : Fin k → ℂ → X} {r : ℝ}
    (hE : U.MvPolynomialEvalCondition_7 β e σ r) {f : X → ℂ} (hf : U.MvPolynomialEvalCondition_3 f)
    (hb : ∀ i, ∃ M, ∀ᶠ s in 𝓝[≠] (0 : ℂ), ‖f (σ i s)‖ ≤ M) :
    ∃ M, ∀ x ∈ U.Ω, ‖f x‖ ≤ M := by
  obtain ⟨hr, hroots, shrinkInProof, huniq⟩ := hE
  choose M hM using hb
  choose ε hε hSqrtEqLeTrans using fun i => detIdentityLtSum (hM i)
  set S : Finset ℝ := insert r (Finset.univ.image fun i => ε i ^ e i) with hS
  have hSneImpl : S.Nonempty := Finset.insert_nonempty _ _
  set t := S.min' hSneImpl with ht
  have htS : t ∈ S := Finset.min'_mem _ _
  have htposImpl : 0 < t := by
    rw [hS, Finset.mem_insert, Finset.mem_image] at htS
    rcases htS with h | ⟨i, -, h⟩
    · rw [h]; exact hr
    · rw [← h]; exact pow_pos (hε i) _
  have htrImpl : t ≤ r := Finset.min'_le _ _ (Finset.mem_insert_self _ _)
  have hLtOfLeOfLtIdentity : ∀ i, t ≤ ε i ^ e i := fun i =>
    Finset.min'_le _ _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
  have valuationAlgebraMap_5 : ∀ x ∈ U.Ω, (t⁻¹ < ‖U.p x 0‖ ∨ ∃ b, MvPolynomial.eval (fun _ => b) U.Δ = 0 ∧
      ‖U.p x 0 - b‖ < t) → ‖f x‖ ≤ ∑ i, |M i| := by
    intro x hx hA
    have hA' : r⁻¹ < ‖U.p x 0‖ ∨ ∃ b, MvPolynomial.eval (fun _ => b) U.Δ = 0 ∧
        ‖U.p x 0 - b‖ < r := by
      rcases hA with h | ⟨b, hb0Impl, hb⟩
      · exact Or.inl (lt_of_le_of_lt (inv_anti₀ htposImpl htrImpl) h)
      · exact Or.inr ⟨b, hb0Impl, lt_of_lt_of_le hb htrImpl⟩
    obtain ⟨⟨i, s⟩, ⟨boundedDegree_140, hsx⟩, -⟩ := huniq x hx hA'
    obtain ⟨heiImpl, hβ, -, hσ⟩ := shrinkInProof i
    have hpx : U.p x 0 = elimInProof_11 (β i) (e i) s := by rw [← hsx]; exact (hσ s boundedDegree_140).2
    have hs0 : s ≠ 0 := boundedDegree_140.1
    have hsr : ‖s‖ ^ e i < r := boundedDegree_140.2
    have hSqrtPosIdentity : 0 < ‖s‖ ^ e i := pow_pos (norm_pos_iff.mpr hs0) _
    have hst : ‖s‖ ^ e i < t := by
      rcases hLogEqBy_3 : β i with _ | b0Impl
      · rw [hLogEqBy_3] at hpx
        simp only [elimInProof_11, Option.elim] at hpx
        have hn : ‖U.p x 0‖ = (‖s‖ ^ e i)⁻¹ := by rw [hpx, norm_inv, norm_pow]
        rcases hA with h | ⟨b, hb0Impl, hb⟩
        · rw [hn] at h
          exact (inv_lt_inv₀ htposImpl hSqrtPosIdentity).mp h
        · exfalso
          have h1 := (hroots b hb0Impl).1
          have h2 := norm_sub_norm_le (U.p x 0) b
          have h3 : r⁻¹ < ‖U.p x 0‖ := by rw [hn]; exact (inv_lt_inv₀ hr hSqrtPosIdentity).mpr hsr
          linarith
      · rw [hLogEqBy_3] at hpx
        simp only [elimInProof_11, Option.elim] at hpx
        have hHroots := hβ b0Impl hLogEqBy_3
        have hn : ‖U.p x 0 - b0Impl‖ = ‖s‖ ^ e i := by rw [hpx, add_sub_cancel_left, norm_pow]
        rcases hA with h | ⟨b, hb0Impl, hb⟩
        · exfalso
          have h1 := (hroots b0Impl hHroots).1
          have h2 := norm_sub_norm_le (U.p x 0) b0Impl
          have h3 : r⁻¹ ≤ t⁻¹ := inv_anti₀ htposImpl htrImpl
          linarith
        · by_cases hbbImpl : b = b0Impl
          · rw [← hn, ← hbbImpl]; exact hb
          · exfalso
            have h1 := (hroots b0Impl hHroots).2 b hb0Impl hbbImpl
            have h2 := norm_sub_le_norm_sub_add_norm_sub b (U.p x 0) b0Impl
            rw [norm_sub_rev b (U.p x 0)] at h2
            linarith
    have hPolynomialIdentity_3 : ‖s‖ < ε i :=
      (pow_lt_pow_iff_left₀ (norm_nonneg _) (hε i).le heiImpl.ne').mp (lt_of_lt_of_le hst (hLtOfLeOfLtIdentity i))
    have := hSqrtEqLeTrans i s hs0 hPolynomialIdentity_3
    rw [hsx] at this
    exact this.trans ((le_abs_self _).trans
      (Finset.single_le_sum (fun j _ => abs_nonneg (M j)) (Finset.mem_univ i)))
  obtain ⟨-, a, subgroupEquiv_3, hCm⟩ := hf
  let F : ℂ → ℝ := fun z => ‖MvPolynomial.eval (fun _ : Fin 1 => z) U.Δ‖
  have hFc : Continuous F :=
    ((MvPolynomial.continuous_eval U.Δ).comp (continuous_pi fun _ => continuous_id)).norm
  let K' : Set ℂ := closedBall 0 t⁻¹ ∩
    ⋂ b ∈ {b : ℂ | MvPolynomial.eval (fun _ : Fin 1 => b) U.Δ = 0}, {z : ℂ | t ≤ ‖z - b‖}
  have hKc : IsCompact K' := (isCompact_closedBall _ _).inter_right
    (isClosed_biInter fun b _ =>
      isClosed_le continuous_const (continuous_id.sub continuous_const).norm)
  obtain ⟨δ, hδ, hTrdegEqBy⟩ : ∃ δ > (0 : ℝ), ∀ z ∈ K', δ ≤ F z := by
    rcases K'.eq_empty_or_nonempty with h | h
    · refine ⟨1, one_pos, fun z hz => ?_⟩
      rw [h] at hz
      simp at hz
    · obtain ⟨z0, hz0Impl, hminImpl⟩ := hKc.exists_isMinOn h hFc.continuousOn
      refine ⟨F z0, norm_pos_iff.mpr fun h0 => ?_, fun z hz => isMinOn_iff.mp hminImpl z hz⟩
      have := (mem_iInter₂.mp hz0Impl.2) z0 h0
      simp only [Set.mem_setOf_eq, sub_self, norm_zero] at this
      linarith
  refine ⟨max (∑ i, |M i|) (|subgroupEquiv_3| * (1 + t⁻¹ ^ 2) ^ (a * (U.Δ.totalDegree + 1)) / δ ^ a),
    fun x hx => ?_⟩
  by_cases hA : t⁻¹ < ‖U.p x 0‖ ∨ ∃ b, MvPolynomial.eval (fun _ => b) U.Δ = 0 ∧
      ‖U.p x 0 - b‖ < t
  · exact (valuationAlgebraMap_5 x hx hA).trans (le_max_left _ _)
  · push_neg at hA
    obtain ⟨h1, h2⟩ := hA
    have hpx : U.p x = fun _ => U.p x 0 := funext fun i => by rw [Subsingleton.elim i 0]
    have hmem : U.p x 0 ∈ K' :=
      ⟨mem_closedBall_zero_iff.mpr h1, mem_iInter₂.mpr fun b hb => h2 b hb⟩
    have hdmemInProof : δ ≤ ‖MvPolynomial.eval (U.p x) U.Δ‖ := by rw [hpx]; exact hTrdegEqBy _ hmem
    have hDetIdentityEqSumNonneg : 0 ≤ detIdentity (U.p x) := Finset.sum_nonneg fun i _ => by positivity
    have hContDiffEqContDiffId : detIdentity (U.p x) ≤ t⁻¹ ^ 2 := by
      simp only [detIdentity, Fin.sum_univ_one]
      exact pow_le_pow_left₀ (norm_nonneg _) h1 2
    refine le_trans ?_ (le_max_right _ _)
    rw [le_div_iff₀ (pow_pos hδ a)]
    calc ‖f x‖ * δ ^ a ≤ ‖f x‖ * ‖MvPolynomial.eval (U.p x) U.Δ‖ ^ a :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hδ.le hdmemInProof a) (norm_nonneg _)
      _ = ‖MvPolynomial.eval (U.p x) U.Δ‖ ^ a * ‖f x‖ := mul_comm _ _
      _ ≤ subgroupEquiv_3 * (1 + detIdentity (U.p x)) ^ (a * (U.Δ.totalDegree + 1)) := hCm x hx
      _ ≤ |subgroupEquiv_3| * (1 + detIdentity (U.p x)) ^ (a * (U.Δ.totalDegree + 1)) :=
          mul_le_mul_of_nonneg_right (le_abs_self _) (pow_nonneg (by linarith) _)
      _ ≤ |subgroupEquiv_3| * (1 + t⁻¹ ^ 2) ^ (a * (U.Δ.totalDegree + 1)) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) (by linarith) _)
            (abs_nonneg _)

end unfoldBGt

theorem unfoldBGt : ModelConditionCondition_33 := by
  unfold ModelConditionCondition_33 TopologicalSpaceCondition_5
  intro bGt integralIdentityCoeffIdentity g X _ U C G ψ hV hN hLe x hx x' hx'
  obtain ⟨k, β, e, σ, r, hE⟩ := bGt.topIdentity X U hV.1
  obtain ⟨b, v, hsum, hi⟩ := integralIdentityCoeffIdentity g X U C G ψ k β e σ r hV.1 hE hN
  obtain ⟨K, hK⟩ := hLe
  have hb : ∀ i, b i ≤ 0 := by
    intro i
    refine unfoldBGt.orderNonpos (K := K) ?_ (hi i).2.1
    obtain ⟨heiImpl, -, -, hσ⟩ := hE.2.2.1 i
    filter_upwards [unfoldBGt.sMembership_23 heiImpl hE.1] with s hs
    simpa using hK _ (hσ s hs).1
  have hvImpl : ∀ i, v i = 0 := by
    have h1 : ∑ i, v i ≤ 0 := hsum.trans (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _)
      (Finset.sum_nonpos fun i _ => hb i))
    have h2 := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => (hi i).1)).mp
      (le_antisymm h1 (Finset.sum_nonneg fun i _ => (hi i).1))
    exact fun i => h2 i (Finset.mem_univ i)
  have hconst : ∀ j w : ℕ, (C x).c j w = (C x').c j w := by
    intro j w
    have hbdImpl : ∀ i, ∃ M, ∀ᶠ s in 𝓝[≠] (0 : ℂ), ‖(C (σ i s)).c j w‖ ≤ M := by
      intro i
      obtain ⟨M, hM⟩ := (hi i).2.2 j w
      refine ⟨M, ?_⟩
      filter_upwards [hM, self_mem_nhdsWithin,
        nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℂ) one_pos)] with s hs hs0 hs1
      rw [hvImpl i, add_zero] at hs
      have h1 : 1 ≤ ‖s‖ ^ ((w : ℝ) * b i) :=
        Real.one_le_rpow_of_pos_of_le_one_of_nonpos (norm_pos_iff.mpr hs0)
          (mem_ball_zero_iff.mp hs1).le
          (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (hb i))
      exact (le_mul_of_one_le_right (norm_nonneg _) h1).trans hs
    obtain ⟨M, hM⟩ := unfoldBGt.normLeM hE (hN.detIdentityZeroLeOne j w) hbdImpl
    exact unfoldBGt.hrootsMem bGt hV (hN.detIdentityZeroLeOne j w).1 hM x hx x' hx'
  exact unfoldBGt.subfieldEqPow ((hN.fibre x).2.2.2.1.trans (hN.fibre x').2.2.2.1.symm)
    (hN.fibre x).2.1 (hN.fibre x').2.1 hconst

end Arithmetic.MilnorWood.FormsL2Norm
