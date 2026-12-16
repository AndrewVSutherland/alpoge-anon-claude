import P.SpecialClosureComplexity.AlgebraicDependenceBounds.AbsNonnegMono
import P.SpecialClosureComplexity.AlgebraicDependenceBounds.ToMeasurablePiFinSuccAbove
import P.SpecialClosureComplexity.AlgebraicDependenceBounds.BallHasDerivAt
import P.SpecialClosureComplexity.AlgebraicDependenceBounds.IsWeightedHomogeneousIsWeightedHomogeneousMonomial
import P.SpecialClosureComplexity.AlgebraicDependenceBounds.MemRestrictTotalDegreeSpanMulSpan
import P.SpecialClosureComplexity.AlgebraicDependenceBounds.TailApplyTail
import P.SpecialClosureComplexity.AlgebraicDependenceBounds.OptionEquivLeftSingleZero

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace PureShimura.W
theorem logGt_14 (e : ℕ) : PureShimuraBounds.ContainsSpecialLinearCardCondition_7.valuationLePow (fun h : MvPolynomialVolumeCondition_2 => h e) (e * logInProof_119) := fun p S C => evalLeExp_2 e p S C p.totalDegree le_rfl
theorem submoduleBound_115 {submoduleInProof_30 : ℕ} (factorialBoundIdentity : PureShimuraBounds.ContainsSpecialLinearImpl submoduleInProof_30) {e : ℕ} (_ : e ≤ submoduleInProof_30) : ∃ c : ℝ, |c| ≤ PureShimuraBounds.A 1 submoduleInProof_30 ∧ PureShimuraBounds.ContainsSpecialLinearCardCondition_7.valuationLePow (fun h : MvPolynomialVolumeCondition_2 => h e) c := ⟨_, by
  have : 0 ≤ logInProof_119 ∧ logInProof_119 ≤ (12 : ℕ) := by
    rw [logInProof_119]; exact ⟨by positivity, by push_cast; linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 12 by norm_num)]⟩
  rw [abs_of_nonneg (mul_nonneg e.cast_nonneg this.1)]
  exact (mul_le_mul_of_nonneg_left this.2 e.cast_nonneg).trans (by rw [← Nat.cast_mul]; exact Nat.cast_le.2 (by repeat' first | exact PureShimuraBounds.ValInvImpTheory.powIdentity_2 ‹_› | exact PureShimuraBounds.ValInvImpTheory.up ‹_› | exact PureShimuraBounds.ValInvImpTheory.coeffEqSupport factorialBoundIdentity (by decide) | with_reducible first | apply PureShimuraBounds.ValInvImpTheory.ad factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.evalGtIdentity factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.finrankEqSubmodule factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.traceEqZero factorialBoundIdentity)), logGt_14 e⟩
end PureShimura.W
namespace PureShimura.W
open Metric Complex
theorem ballHasDerivAtGt : PureShimuraBounds.ContainsSpecialLinearCardCondition_7.valuationLePow (fun h : DifferentiableOnMetricCondition_2 => h) 1280 := by
  intro g r n hr hg hNeInProof hSLeUniv
  obtain ⟨h, hh, hgh⟩ := ballEqExp g r hg hNeInProof
  have hdA : ∀ z ∈ ball (0:ℂ) r, HasDerivAt h (deriv h z) z :=
    fun z hz => (hh z hz).differentiableAt.hasDerivAt
  have hd : DifferentiableOn ℂ h (ball 0 r) :=
    fun z hz => (hh z hz).differentiableAt.differentiableWithinAt
  have h0 : (0:ℂ) ∈ ball (0:ℂ) r := mem_ball_self hr
  rw [← (hh 0 h0).deriv]
  by_cases hz : deriv h 0 = 0
  · rw [hz, norm_zero, mul_zero]; positivity
  obtain ⟨z₁, t, ht, hsub, hA, hbdImpl⟩ := ballStrictBound h r hr hd hz
  have hpos : 0 < r / 2 * ‖deriv h 0‖ := mul_pos (by linarith) (norm_pos_iff.mpr hz)
  have hToRealEqENNReal : 0 < ‖deriv h z₁‖ := by
    by_contra hc; push_neg at hc
    have : 2 * t * ‖deriv h z₁‖ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) hc
    linarith
  have hz1Impl : z₁ ∈ ball z₁ t := mem_ball_self ht
  have hinImpl : ∀ u ∈ ball (0:ℂ) t, z₁ + u ∈ ball z₁ t := fun u hu => by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left]; exact mem_ball_zero_iff.mp hu
  have differentiableOnBall_4 : ∀ u ∈ ball (0:ℂ) t, HasDerivAt (fun u => h (z₁ + u) - h z₁) (deriv h (z₁ + u)) u :=
    fun u hu => ((hdA _ (hsub (hinImpl u hu))).comp_const_add z₁ u).sub_const _
  have hdisc := ballInclusionInProof_5 (fun u => h (z₁ + u) - h z₁) t ‖deriv h z₁‖ ht hToRealEqENNReal
    (fun u hu => (differentiableOnBall_4 u hu).differentiableAt.differentiableWithinAt) (by simp)
    (by rw [(differentiableOnBall_4 0 (mem_ball_self ht)).deriv, add_zero])
    (fun u hu => by
      have algebraMapInProof_147 := (convex_ball z₁ t).norm_image_sub_le_of_norm_deriv_le
        (fun z hz => hd.differentiableAt (isOpen_ball.mem_nhds (hsub hz))) hbdImpl hz1Impl (hinImpl u hu)
      rw [add_sub_cancel_left] at algebraMapInProof_147
      calc ‖h (z₁ + u) - h z₁‖ ≤ 2 * ‖deriv h z₁‖ * ‖u‖ := algebraMapInProof_147
        _ ≤ 2 * ‖deriv h z₁‖ * t :=
          mul_le_mul_of_nonneg_left (mem_ball_zero_iff.mp hu).le (by linarith))
  have himgImpl : ball (h z₁) (‖deriv h z₁‖ * t / 40) ⊆ h '' ball 0 r := by
    intro w hw
    obtain ⟨u, hu, hwu⟩ := hdisc (show w - h z₁ ∈ ball (0:ℂ) (‖deriv h z₁‖ * t / 40) by
      rw [mem_ball_zero_iff]; rwa [mem_ball, dist_eq_norm] at hw)
    have hSubIdentity_7 : h (z₁ + u) - h z₁ = w - h z₁ := hwu
    exact ⟨z₁ + u, hsub (hinImpl u hu), by linear_combination hSubIdentity_7⟩
  have hc := mulBoundInProof_257 g h r _ n (h z₁) hgh hSLeUniv himgImpl
  have hpi := Real.pi_le_four
  have hn : (0:ℝ) ≤ n := Nat.cast_nonneg n
  nlinarith
end PureShimura.W
namespace PureShimura.W.LtPowSelfAddOneLeExpTheory
open MvPolynomial Matrix
theorem powGt_64 (e : ℕ) : PureShimuraBounds.ContainsSpecialLinearCardCondition_7.valuationLePow (fun h : MvPolynomialCardCondition => h e) (((e + 1) ^ (e + 1) + 3) * (2 * e + 10)) := by
  rintro A κ _ Y a b k Δ B hB h ⟨I, hI⟩ hi
  obtain ⟨M, n, H, m1, n1, n0, h1, h2, h3, h4⟩ := factorialBound h I hI hi
  generalize hE : (e + 1) ^ (e + 1) = E at h ⊢
  generalize hδ : (e + 1) * (Δ * (e + 1) ^ e) = δ at m1
  have d0 : n ≤ δ := n1.trans (hδ ▸ Nat.le_mul_of_pos_left _ (by omega))
  have d1 : δ + 1 ≤ (Δ + k + 2) ^ (E + 1) := by
    have : E < (Δ + k + 2) ^ E := Nat.lt_pow_self (by omega)
    rw [← hδ, mul_left_comm, ← pow_succ', hE, pow_succ]
    nlinarith
  have d2 : (δ + 1) * (k + 2) ≤ (Δ + k + 2) ^ (E + 3) :=
    (Nat.mul_le_mul d1 (by omega : k + 2 ≤ Δ + k + 2)).trans (by rw [← pow_succ]; exact Nat.pow_le_pow_right (by omega) (by omega))
  have d3 : n * k + n + 1 ≤ (δ + 1) * (k + 2) := by nlinarith [Nat.mul_le_mul_right k d0]
  obtain ⟨d, mulLePow, valuationIdentity_8, valueEqZero_18, -⟩ := small h hB M n H (Fintype.card κ * (2 * (δ + 1))) (by positivity) (fun j => by
    rw [Real.exp_nat_mul]
    refine le_trans (by exact_mod_cast m1 j) (pow_le_pow_left₀ (a := 2 * ((δ : ℝ) + 1)) (by positivity) ?_ _)
    linarith [Real.add_one_le_exp (2 * ((δ : ℝ) + 1))])
    (le_trans (by omega) (d2.trans (Nat.pow_le_pow_right (by omega) (Nat.le_mul_of_pos_right _ (by omega))))) n0 h1 h2 h3 h4 _ le_rfl
  have c0 : (0 : ℝ) ≤ Fintype.card κ := Nat.cast_nonneg _
  have mvPolynomialInProof : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have D0Impl : (0 : ℝ) ≤ Δ := Nat.cast_nonneg _
  rw [pow_mul]
  have w1Impl : (Δ + k + Fintype.card κ + B + 2 : ℝ) ≤ (Δ + k + Fintype.card κ + B + 2) ^ (E + 3) :=
    le_self_pow₀ (by linarith) (by omega)
  have w2Impl : ∀ x : ℕ, x ≤ (δ + 1) * (k + 2) → (x : ℝ) ≤ (Δ + k + Fintype.card κ + B + 2) ^ (E + 3) := fun x hx =>
    le_trans (by exact_mod_cast hx.trans d2) (pow_le_pow_left₀ (a := (Δ + k + 2 : ℝ)) (by positivity) (by linarith) _)
  generalize (Δ + k + Fintype.card κ + B + 2 : ℝ) ^ (E + 3) = W at w1Impl w2Impl ⊢
  obtain ⟨r1, r2⟩ := ackBound W ((n * k + n + 1) ^ (e + 2) : ℕ) (n * k + n : ℕ) n k B (Fintype.card κ * (2 * (δ + 1))) e (by linarith)
    (by positivity) hB (by positivity) (by positivity) (by exact_mod_cast n0) mvPolynomialInProof
    (by rw [Nat.cast_pow]; exact pow_le_pow_left₀ (by positivity) (w2Impl _ d3) _) (w2Impl _ (by omega)) (w2Impl _ (by omega))
    (by linarith) (by linarith) (by
      rw [sq]
      exact mul_le_mul (by linarith) (by exact_mod_cast w2Impl (2 * (δ + 1)) (by nlinarith)) (by positivity) (by linarith))
  exact ⟨d, mulLePow, ConsInjectiveIffLinearIndependentTheory.mono valuationIdentity_8 r1, dimBound_4 valueEqZero_18 r2⟩
theorem leTransAeval {submoduleInProof_30 : ℕ} (factorialBoundIdentity : PureShimuraBounds.ContainsSpecialLinearImpl submoduleInProof_30) {e : ℕ} (_ : e ≤ submoduleInProof_30) : ∃ c ≤ PureShimuraBounds.A 5 submoduleInProof_30, PureShimuraBounds.ContainsSpecialLinearCardCondition_7.valuationLePow (fun h : MvPolynomialCardCondition => h e) c := ⟨_, by repeat' first | exact PureShimuraBounds.ValInvImpTheory.powIdentity_2 ‹_› | exact PureShimuraBounds.ValInvImpTheory.up ‹_› | exact PureShimuraBounds.ValInvImpTheory.coeffEqSupport factorialBoundIdentity (by decide) | with_reducible first | apply PureShimuraBounds.ValInvImpTheory.ad factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.evalGtIdentity factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.finrankEqSubmodule factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.traceEqZero factorialBoundIdentity, powGt_64 e⟩
end PureShimura.W.LtPowSelfAddOneLeExpTheory
namespace PureShimura.W.CardMulLeLeDivIffMulLeTheory
open MvPolynomial Matrix Pointwise
open SiegelModularVarieties.F (AlgebraicNumbersImpl)
theorem addGt_184 (e : ℕ) : PureShimuraBounds.ContainsSpecialLinearCardCondition_7.valuationLePow (fun h : LamCondition_14 => h e) (3 * e + 4) := by
  classical
  intro κ t x Q f hx hf
  obtain ⟨l, s, a0, a1, a2, a3, a4Impl⟩ := lNeCard x (fun i => (rangeIff_3 t Q _).1 (hx i)) Finset.univ
  obtain ⟨l', s', b0Impl, b1Impl, b2Impl, b3Impl, b4Impl⟩ := polynomialIdentity_2 ((rangeIff_3 x Q f).1 hf)
  rw [Finset.card_univ, Fintype.card_fin] at a1 a2 a4Impl
  have h1 : aevalIdentity_2 l * V x * Submodule.span AlgebraicNumbersImpl (s : Set ℂ) ≤ (V t ^ Q) ^ e * Submodule.span AlgebraicNumbersImpl (s : Set ℂ) := by
    rw [← Submodule.le_div_iff_mul_le, aevalIdentity_2, V, Submodule.span_mul_span, Submodule.span_le]
    rintro _ ⟨_, rfl, u, rfl | ⟨i, rfl⟩, rfl⟩ <;> refine submoduleLeW.1 (Submodule.le_div_iff_mul_le.2 ?_)
    · exact mul_le_mul' (submoduleLeW.2 (by simpa using a1)) le_rfl
    · exact a4Impl i (Finset.mem_univ _)
  have h2 : ∀ z, aevalIdentity_2 z * Submodule.span AlgebraicNumbersImpl (s' : Set ℂ) ≤ V x ^ Q * Submodule.span AlgebraicNumbersImpl (s' : Set ℂ) →
      aevalIdentity_2 (l ^ Q * z) * Submodule.span AlgebraicNumbersImpl ((s * s' : Finset ℂ) : Set ℂ) ≤
        ((V t ^ Q) ^ e) ^ Q * Submodule.span AlgebraicNumbersImpl ((s * s' : Finset ℂ) : Set ℂ) := fun z hz => by
    rw [Finset.coe_mul, ← Submodule.span_mul_span, spanBound_13, prodGt_9, mul_mul_mul_comm, ← mul_assoc (_ ^ Q)]
    refine (mul_le_mul' le_rfl hz).trans ?_
    rw [← mul_assoc, mul_right_comm (aevalIdentity_2 l ^ Q), ← mul_pow]
    exact mul_le_mul' (isHomogeneousEqMatrix h1 Q) le_rfl
  have oneMemPow : (1 : ℂ) ∈ ((V t ^ Q) ^ e) ^ Q := by
    rw [← pow_mul, ← pow_mul]; simpa using Submodule.pow_mem_pow _ (pullMembership t) (Q * (e * Q))
  obtain ⟨G, g0Impl, g1, g2, continuousLinearMapInProof⟩ := fin oneMemPow (l ^ Q * l') f (s * s') (mul_ne_zero (pow_ne_zero _ a0) b0Impl)
    (by simpa using Finset.mul_mem_mul a3 b3Impl) (h2 _ (mul_le_mul' (submoduleLeW.2 b1Impl) le_rfl)) (by rw [mul_assoc]; exact h2 _ b4Impl)
  have n1 : (s * s').card ≤ (Q + 2) ^ (e + 1) := Finset.card_mul_le.trans (by
    rw [pow_succ]; exact Nat.mul_le_mul (a2.trans (Nat.pow_le_pow_left (by omega) _)) (by omega))
  have n2Impl : e ≤ (Q + 2) ^ e := (Nat.lt_pow_self (by omega)).le
  refine (rangeIff_3 t _ f).2 ⟨G, g0Impl, g1.trans (n1.trans (Nat.pow_le_pow_right (by omega) (by omega))), fun m => ?_, continuousLinearMapInProof⟩
  have subgroupInProof_2 := g2 m
  rw [← pow_mul, ← pow_mul, ← pow_mul] at subgroupInProof_2
  refine finrankEqSubmodule (pullMembership t) ?_ subgroupInProof_2
  calc _ ≤ (Q + 2) * ((Q + 2) ^ e * ((Q + 2) * ((Q + 2) ^ (e + 1) * (Q + 2) ^ (e + 1)))) := by gcongr <;> omega
    _ = _ := by ring
theorem existsSubmodule_9 {submoduleInProof_30 : ℕ} (factorialBoundIdentity : PureShimuraBounds.ContainsSpecialLinearImpl submoduleInProof_30) {e : ℕ} (_ : e ≤ submoduleInProof_30) : ∃ c ≤ PureShimuraBounds.A 3 submoduleInProof_30, PureShimuraBounds.ContainsSpecialLinearCardCondition_7.valuationLePow (fun h : LamCondition_14 => h e) c := ⟨_, by repeat' first | exact PureShimuraBounds.ValInvImpTheory.powIdentity_2 ‹_› | exact PureShimuraBounds.ValInvImpTheory.up ‹_› | exact PureShimuraBounds.ValInvImpTheory.coeffEqSupport factorialBoundIdentity (by decide) | with_reducible first | apply PureShimuraBounds.ValInvImpTheory.ad factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.evalGtIdentity factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.finrankEqSubmodule factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.traceEqZero factorialBoundIdentity, addGt_184 e⟩
end PureShimura.W.CardMulLeLeDivIffMulLeTheory
namespace PureShimura.W.EqZeroOfDvdOfEvalExpandEvalTheory
open MvPolynomial MeasureTheory MonicScaleRootsIffCoeffScaleRootsTheory
open SiegelModularVarieties.F (AlgebraicNumbersImpl)
theorem htAlgebraicIndependentGt (aut : SiegelModularVarieties.F.SubfieldCountableCondition) (tb : MvPolynomialVolumeCondition) (e : ℕ) {c : ℝ} (hc : PureShimuraBounds.ContainsSpecialLinearCardCondition_7.valuationLePow (fun h : MvPolynomialVolumeCondition_2 => h e) c) : PureShimuraBounds.ContainsSpecialLinearCardCondition_7.valuationLePow (fun h : InvariantKernel.AlgebraicIndependentUnivCondition => h e) |c| := by
  intro t k B a ht hi hO hM
  have ht' : AlgebraicIndependent AlgebraicNumbersImpl t := ht.algebraicClosure
  obtain ⟨n, P, hP⟩ := polynomialEqEval_11 aut t ht' k a hi
  have := countableAlgebraicNumbers
  have := countableMvPolynomial (Fin e) AlgebraicNumbersImpl
  obtain ⟨m1, -, prodEqMul, -, maxLeMaxRightMap, modelInProof⟩ := hP 1
  have ev : ∀ (σ : ℂ →+* ℂ) x τ, ((P 1).map (map AlgebraicNumbersImpl.subtype)).eval₂ (eval₂Hom σ x) τ =
      (P 1).eval₂ (eval₂Hom (σ.comp AlgebraicNumbersImpl.subtype) x) τ := fun σ x τ => by
    rw [Polynomial.eval₂_map]
    exact congrArg (fun f => (P 1).eval₂ f τ) (RingHom.ext fun p => eval₂_map _ _ _ p)
  refine ⟨(P 1).map (map AlgebraicNumbersImpl.subtype), m1.map _, fun m => ?_, fun _ _ => (ev (RingHom.id ℂ) _ _).trans (by simpa using maxLeMaxRightMap),
    fun σ x τ hτ => ?_⟩
  · rw [Polynomial.coeff_map, m1.natDegree_map]
    refine ⟨by simpa using (prodEqMul m).map AlgebraicNumbersImpl.subtype, fun μ => ?_⟩
    rw [coeff_map]
    by_cases hμ : μ ∈ ((P 1).coeff m).support
    swap
    · rw [notMem_support_iff.1 hμ, map_zero]; exact isIntegral_zero
    refine valuationBound_15 t ht' _ fun O hG => ?_
    have h1 := (IsAlgClosed.splits ((P 1).map (eval₂Hom AlgebraicNumbersImpl.subtype (Fin.cons 1 t)))).mem_lift_of_roots_mem_range (m1.map _)
      O.subtype fun z hz => by
        obtain ⟨ψ, p1, p2, p3Impl⟩ := modelInProof z ((Polynomial.eval_map _ _).symm.trans (Polynomial.isRoot_of_mem_roots hz))
        exact ⟨⟨ψ a, hO _ (comapToRingHom_2 hG ψ p1 p2)⟩, (pow_one _).symm.trans p3Impl⟩
    obtain ⟨y, hy⟩ := (Polynomial.lifts_iff_coeff_lifts _).1 h1 m
    rw [Polynomial.coeff_map, ← evalIdentity_167] at hy
    have h2 := (hG (map AlgebraicNumbersImpl.subtype (aevalNeZero ((P 1).coeff m))) (fun ν => by rw [coeff_map]; exact (_ : AlgebraicNumbersImpl).2) 1).1
      (by rw [one_mul, eval_map]; exact (show _ = eval₂ _ _ _ from hy) ▸ y.2) μ.tail
    rwa [one_mul, coeff_map, coeffEqSupport_4 (prodEqMul m) hμ] at h2
  obtain ⟨S, s1, s2⟩ := hM σ
  rw [ev] at hτ
  set σ' := σ.toRingHom.comp AlgebraicNumbersImpl.subtype with hσ
  have s3Impl : 2 * volume (S ∪ {x : Fin e → ℂ | ‖x‖ ≤ 1 ∧ ¬Function.Injective (eval₂Hom σ' x)}) ≤ 1 :=
    le_trans (mul_le_mul' le_rfl ((measure_union_le _ _).trans (by rw [null tb σ', add_zero]))) (by simpa using s1)
  refine mvPolynomialIffHyperfilter (K := (n + 1) * n) (by positivity) fun N => ?_
  obtain ⟨n1, n2Impl, toNNRealSubmodule, powBoundInProof_3, -, addLePow⟩ := hP N
  have h1 := Polynomial.eval₂_eq_zero_of_dvd_of_eval₂_eq_zero _ _ powBoundInProof_3 hτ
  rw [← Polynomial.eval_map, Polynomial.map_expand, Polynomial.expand_eval, Polynomial.eval_map, Polynomial.eval₂_eq_sum_range,
    Finset.sum_range_succ, n1.coeff_natDegree, map_one, one_mul, add_comm] at h1
  have mulLePow_4 : ((P N).natDegree : ℝ) ≤ n := by exact_mod_cast n2Impl
  rw [← norm_pow, mul_assoc]
  refine (NsmulLeNsmulLeftAddNsmulTheory.pNeNatDegree _ id _ _ (n * (Real.exp (B + |c| * k) * ‖x‖ ^ k) ^ N) _ (by positivity) (fun m hm => Finset.mem_range.1 hm)
    (fun m hm => ?_) h1).trans (by rw [Finset.card_range]; gcongr)
  have h2 := hc (map σ' (aevalNeZero ((P N).coeff m))) _ ((Real.exp B ^ N) ^ ((P N).natDegree - m) * (P N).natDegree.choose m) s3Impl
    fun y y1Impl y2 => by
      obtain ⟨φ, hφ⟩ := rankIdentity aut (eval₂Hom AlgebraicNumbersImpl.subtype t) (eval₂Hom σ' y) ht' (by_contra fun h => y2 (Or.inr ⟨y1Impl, h⟩))
      rw [eval_map, ← coe_eval₂Hom, evalIdentity_167, ← Polynomial.coeff_map]
      refine Polynomial.coeff_le_of_roots_le m n1 (IsAlgClosed.splits _) fun z hz => ?_
      obtain ⟨z, rfl⟩ := φ.surjective z
      obtain ⟨ψ, p1, p2, p3Impl⟩ := addLePow z (φ.injective (by
        rw [map_zero, ← (Polynomial.isRoot_of_mem_roots hz).eq_zero, Polynomial.eval_map]
        refine (Polynomial.hom_eval₂ _ _ φ.toRingHom _).trans (congrArg (fun f => (P N).eval₂ f _) (RingHom.ext fun p => ?_))
        rw [RingHom.comp_apply, ← evalIdentity_167, ← evalIdentity_167]
        exact hφ _))
      have primrecGtPair : (ψ.trans φ) ∘ t = y := funext fun i => by simpa [p2] using hφ (X i)
      rw [← p3Impl, map_pow, norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (s2 (ψ.trans φ) (fun c hc => by simpa [p1 c hc, hσ] using hφ (C ⟨c, hc⟩))
        (primrecGtPair ▸ y1Impl) (primrecGtPair ▸ fun h => y2 (Or.inl h))) N
  have h3 := isLocallyConstantInProof ((toNNRealSubmodule m).map σ') (fun y hy => by
    have := h2 y hy
    rwa [eval_map, ← coe_eval₂Hom, evalIdentity_167, coe_eval₂Hom, ← eval_map] at this) x
  rw [eval_map] at h3
  refine h3.trans ?_
  have h4 : ((map σ' (aevalNeZero ((P N).coeff m))).totalDegree : ℝ) ≤ (((P N).natDegree - m) * (k * N) : ℕ) :=
    Nat.cast_le.2 ((Finset.sup_mono (support_map_subset _ _)).trans (totalDegreeLeD (toNNRealSubmodule m)))
  have h5 : (((P N).natDegree.choose m : ℕ) : ℝ) ≤ n ^ ((P N).natDegree - m) := by
    rw [← Nat.choose_symm (Finset.mem_range.1 hm).le]
    exact_mod_cast (Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left n2Impl _)
  have h6Impl := Real.exp_le_exp.2 (mul_le_mul (le_abs_self c) h4 (Nat.cast_nonneg _) (abs_nonneg c))
  rw [id]
  generalize (P N).natDegree - m = d at h5 h6Impl ⊢
  rw [mul_comm |c| (_ : ℕ), Real.exp_nat_mul] at h6Impl
  calc _ ≤ Real.exp |c| ^ (d * (k * N)) * ((Real.exp B ^ N) ^ d * n ^ d) * ‖x‖ ^ (d * (k * N)) := by gcongr
    _ = _ := by rw [Real.exp_add, mul_comm |c|, Real.exp_nat_mul]; ring
theorem submoduleBound_64 {submoduleInProof_30 : ℕ} (factorialBoundIdentity : PureShimuraBounds.ContainsSpecialLinearImpl submoduleInProof_30) (aut : SiegelModularVarieties.F.SubfieldCountableCondition) (tb : MvPolynomialVolumeCondition) {e : ℕ} (l : e ≤ submoduleInProof_30) : ∃ c : ℝ, |c| ≤ PureShimuraBounds.A 1 submoduleInProof_30 ∧ PureShimuraBounds.ContainsSpecialLinearCardCondition_7.valuationLePow (fun h : InvariantKernel.AlgebraicIndependentUnivCondition => h e) c :=
  let ⟨c, a, b⟩ := submoduleBound_115 factorialBoundIdentity l; ⟨_, (abs_abs c).trans_le a, htAlgebraicIndependentGt aut tb e b⟩
end PureShimura.W.EqZeroOfDvdOfEvalExpandEvalTheory
namespace PureShimura.W.EqZeroOfDvdOfEvalOfRealLeOneTheory
open MvPolynomial MeasureTheory
open SiegelModularVarieties.F (AlgebraicNumbersImpl)
theorem addGt_143 (tb : MvPolynomialVolumeCondition) {c : ℝ} (hc : PureShimuraBounds.ContainsSpecialLinearCardCondition_7.valuationLePow (fun h : DifferentiableOnMetricCondition_2 => h) c) (e : ℕ) : PureShimuraBounds.ContainsSpecialLinearCardCondition_7.valuationLePow (fun h : NumberFieldFinrankCondition_71 => h e) (⌈|c|⌉₊ + 2 + (2 * e + 8)) := by
  classical
  intro t δ Q L f j hd hf σ
  by_cases pairIdentity : f = 0
  · exact ⟨∅, by simp, fun φ _ _ _ => by rw [pairIdentity, div_zero, map_zero, norm_zero]; positivity⟩
  obtain ⟨F, D, f1, e0, e1, f2, f3Impl⟩ := vanishingIdealIff (adjoinEqTop hd) hf pairIdentity
  have tr := fun φ h => algebraicIndependentEqZero φ σ h f t
  generalize σ.toRingHom.comp AlgebraicNumbersImpl.subtype = σ' at tr
  have q0 : (0 : ℝ) ≤ Q := Nat.cast_nonneg _
  have analyticAtInProof : (0 : ℝ) ≤ L := Nat.cast_nonneg _
  generalize hZImpl : (Q + L + 2 : ℝ) = Z
  have z2Impl : 2 ≤ Z := by linarith
  have isAlgebraicIff : Q ≤ Z := by linarith
  have e2 : (map σ' D).totalDegree ≤ 12 * Q * Q := (Finset.sup_mono (support_map_subset _ _)).trans e1
  have e3Impl : (map σ' F).totalDegree ≤ 2 * Q := (Finset.sup_mono (support_map_subset _ _)).trans f1
  refine ⟨_, le_trans (mul_le_mul' le_rfl (tb e (map σ' D) j (Z ^ (2 * e + 8))⁻¹
    ((map_ne_zero_iff _ (map_injective _ σ'.injective)).2 e0))) ?_, fun φ p1 p2 p3Impl => ?_⟩
  · rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul analyticAtInProof, ENNReal.ofReal_le_one]
    exact subMembershipLeAck _ _ _ _ e z2Impl q0 (Nat.cast_nonneg _) isAlgebraicIff (by linarith) (by exact_mod_cast e2)
  have h1 := congrArg φ (inrLeCard (δ j) (fun o : Option (Fin e) => o.elim f t) (some j) none (δ j f) (fun o => by
    cases o with
    | none => simp
    | some i =>
      rw [Option.elim_some, hd j i]
      by_cases e : i = j
      · simp [e]
      · rw [if_neg (Ne.symm e), pderiv_X_of_ne (by simpa using e)]; simp) F)
  rw [f2, map_zero, map_zero, map_add, map_mul, tr φ p1, tr φ p1, ← pderiv_map, ← pderiv_map] at h1
  have h0 := (tr φ p1 F).symm
  rw [f2, map_zero] at h0
  generalize φ ∘ t = x at p2 p3Impl h0 h1
  have hG := fun (s v : ℂ) => opt σ' (x + Pi.single j s) v F
  generalize optionEquivLeft AlgebraicNumbersImpl (Fin e) F = q at hG f3Impl
  have hc' : ∀ m, Differentiable ℂ fun s : ℂ => (q.map (eval₂Hom σ' (x + Pi.single j s))).coeff m := fun m => by
    simp only [Polynomial.coeff_map]
    exact differentiableGtEval_3 σ' x j (q.coeff m)
  have h3 : ∀ s ∈ Metric.ball (0 : ℂ) (Z ^ (2 * e + 8))⁻¹, eval₂Hom σ' (x + Pi.single j s) D ≠ 0 := fun s hs h =>
    p3Impl ⟨p2, s, (mem_ball_zero_iff.1 hs).le, (eval_map σ' _ D).trans h⟩
  have h4 : ∀ χ : MvPolynomial (Fin e) AlgebraicNumbersImpl →+* ℂ, χ D ≠ 0 → ((q.map χ).natDegree ≤ q.natDegree ∧ (q.map χ).coeff q.natDegree ≠ 0) ∧
      ∀ v, (q.map χ).eval v = 0 → v ≠ 0 ∧ (q.map χ).derivative.eval v ≠ 0 := fun χ h =>
    ⟨⟨Polynomial.natDegree_map_le, by rw [Polynomial.coeff_map]; exact (f3Impl χ h).1⟩, (f3Impl χ h).2⟩
  have h2 := prodLeNorm hc (map σ' F) j x (Z ^ (2 * e + 8))⁻¹ (inv_pos.2 (pow_pos (two_pos.trans_le z2Impl) _)) (φ f) (φ (δ j f))
    _ q.natDegree hG hc' (fun s hs => h4 _ (h3 s hs)) h0 h1.symm
  rw [map_div₀]
  exact logBound_20 _ _ _ _ _ _ z2Impl (Nat.cast_nonneg _) isAlgebraicIff (by exact_mod_cast e3Impl) h2
theorem existsSubmodule_11 {submoduleInProof_30 : ℕ} (factorialBoundIdentity : PureShimuraBounds.ContainsSpecialLinearImpl submoduleInProof_30) (tb : MvPolynomialVolumeCondition) {e : ℕ} (_ : e ≤ submoduleInProof_30) : ∃ c ≤ PureShimuraBounds.A 3 submoduleInProof_30, PureShimuraBounds.ContainsSpecialLinearCardCondition_7.valuationLePow (fun h : NumberFieldFinrankCondition_71 => h e) c :=
  ⟨_, by rw [show ⌈|(1280 : ℝ)|⌉₊ = 1280 by norm_num]; exact by repeat' first | exact PureShimuraBounds.ValInvImpTheory.powIdentity_2 ‹_› | exact PureShimuraBounds.ValInvImpTheory.up ‹_› | exact PureShimuraBounds.ValInvImpTheory.coeffEqSupport factorialBoundIdentity (by decide) | with_reducible first | apply PureShimuraBounds.ValInvImpTheory.ad factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.evalGtIdentity factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.finrankEqSubmodule factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.traceEqZero factorialBoundIdentity, addGt_143 tb ballHasDerivAtGt e⟩
end PureShimura.W.EqZeroOfDvdOfEvalOfRealLeOneTheory
