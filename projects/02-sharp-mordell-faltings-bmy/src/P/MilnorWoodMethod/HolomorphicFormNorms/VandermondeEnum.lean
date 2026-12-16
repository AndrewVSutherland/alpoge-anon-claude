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


namespace hfinCompIsEmpty

variable {Y : Type} [TopologicalSpace Y]

def up (Q : MvPolynomial (Fin 1) ℂ) : ℂ[X] := MvPolynomial.aeval (fun _ => (X : ℂ[X])) Q


lemma evalEqAlgebraMap_4 (Q : MvPolynomial (Fin 1) ℂ) (ξ : Space 1) :
    MvPolynomial.eval ξ Q = (up Q).eval (ξ 0) := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp [up]
  | add p q hp hq => rw [map_add, hp, hq]; simp [up]
  | mul_X p i hp =>
    simp only [up, map_mul, MvPolynomial.aeval_X, Polynomial.eval_mul, Polynomial.eval_X,
      MvPolynomial.eval_X] at *
    rw [hp, Subsingleton.elim i 0]


lemma zModNeZero_5 {Q : MvPolynomial (Fin 1) ℂ} (hQ : Q ≠ 0) : up Q ≠ 0 := by
  intro h0
  apply hQ
  apply MvPolynomial.funext
  intro ξ
  rw [evalEqAlgebraMap_4, h0]
  simp


lemma evalNeZero_63 {P : ℂ[X]} (hP : P ≠ 0) : ∀ᶠ T in cofinite, P.eval T ≠ 0 := by
  rw [Filter.eventually_cofinite]
  simpa using Polynomial.finite_setOfPred_isRoot hP


lemma evalNeZero_22 {P : ℂ[X]} (hP : P ≠ 0) : ∀ᵐ T : ℂ, P.eval T ≠ 0 := by
  rw [ae_iff]
  have h1 := (Polynomial.finite_setOfPred_isRoot hP).measure_zero volume
  simpa [Polynomial.IsRoot] using h1


lemma mvPolynomialNeZero_51 {Q : MvPolynomial (Fin 1) ℂ} (hQ : Q ≠ 0) :
    ∀ᶠ T in cofinite, MvPolynomial.eval (fun _ => T) Q ≠ 0 := by
  filter_upwards [evalNeZero_63 (zModNeZero_5 hQ)] with T hT
  rwa [evalEqAlgebraMap_4]


omit [TopologicalSpace Y] in
lemma matrixEqRange (F : SpaceMvPolynomialIsCoveringMapOnData Y 1) (G : Y → ℝ≥0∞) :
    F.eNNRealLeMetric G = ∫⁻ T : ℂ, ∑' y : F.detLogIff (fun _ => T), G y := by
  have hp := (volume_preserving_funUnique (Fin 1) ℂ).symm
  have h1 := lintegral_map_equiv (μ := (volume : Measure ℂ))
    (fun ξ : Fin 1 → ℂ => ∑' y : F.detLogIff ξ, G y) (MeasurableEquiv.funUnique (Fin 1) ℂ).symm
  rw [hp.map_eq] at h1
  unfold SpaceMvPolynomialIsCoveringMapOnData.eNNRealLeMetric
  exact h1


lemma normIdentity_55 (F : SpaceMvPolynomialIsCoveringMapOnData Y 1) (hF : F.MvPolynomialEvalCondition) {A : Subalgebra ℂ ℂ⸨X⸩} (φ b : A)
    (x : Y → A →ₐ[ℂ] ℂ) (hx : ∀ T, MvPolynomial.eval T F.Δ ≠ 0 → BijOn x (F.detLogIff T) (pts φ (T 0)))
    (P : ℂ[X]) (hP : P ≠ 0) (G : Y → ℂ)
    (hG : ∀ y ∈ F.Ω, P.eval (F.p y 0) ≠ 0 → G y = x y b / P.eval (F.p y 0)) :
    ballDetIdentity φ b P = F.eNNRealLeMetric fun y => ‖G y‖ₑ ^ 2 := by
  have hΔ : ∀ᵐ T : ℂ, MvPolynomial.eval (fun _ => T) F.Δ ≠ 0 := by
    filter_upwards [evalNeZero_22 (zModNeZero_5 hF.1)] with T hT
    rwa [evalEqAlgebraMap_4]
  rw [matrixEqRange]
  unfold ballDetIdentity
  refine lintegral_congr_ae ?_
  filter_upwards [hΔ, evalNeZero_22 hP] with T hT hPdimT
  have hb := hx _ hT
  refine ((hb.equiv x).tsum_eq (fun w : pts φ T => ‖w.1 b / P.eval T‖ₑ ^ 2)).symm.trans
    (tsum_congr fun y => ?_)
  have hy := y.2
  have hpy : F.p y 0 = T := congrFun (hy.2 : F.p y.1 = fun _ => T) 0
  rw [hG y.1 hy.1 (by rw [hpy]; exact hPdimT), hpy]
  rfl


lemma valueNeZero_79 {k : ℕ} (hk : 0 < k) (y : ℂ⸨X⸩) (hy : CoeffCondition_2 k y) : aevalEqPolynomial y ≠ 0 := by
  intro h0
  have h1 := LaurentSeries.derivative_iterate_coeff (R := ℂ) 1 y (-(k : ℤ) - 1)
  simp only [Function.iterate_one] at h1
  have h2 : aevalEqPolynomial y = LaurentSeries.derivative ℂ y := rfl
  rw [← h2, h0] at h1
  have h4 : -(k : ℤ) - 1 + ((1 : ℕ) : ℤ) = -(k : ℤ) := by push_cast; ring
  rw [h4, hy.1] at h1
  simp only [descPochhammer_one, Polynomial.smeval_X, HahnSeries.coeff_zero] at h1
  have hk' : (-(k : ℤ)) ≠ 0 := by omega
  have h3 : ((-(k : ℤ)) • (1 : ℂ)) ≠ 0 := by
    rw [zsmul_eq_mul, mul_one]; exact_mod_cast hk'
  apply h3
  convert h1.symm using 2
  simp


lemma algebraMapNeg {k : ℕ} (hk : 0 < k) (y : ℂ⸨X⸩) (hy : CoeffCondition_2 k y) : y.order < 0 := by
  have h1 : y.coeff (-(k : ℤ)) ≠ 0 := by rw [hy.1]; exact one_ne_zero
  have h2 := HahnSeries.order_le_of_coeff_ne_zero h1
  omega

lemma aevalEqEval_80 {A : Subalgebra ℂ ℂ⸨X⸩} (w : A →ₐ[ℂ] ℂ) (φ : A) (q : ℂ[X]) :
    w (aeval φ q) = q.eval (w φ) := by
  rw [← Polynomial.aeval_algHom_apply, Polynomial.coe_aeval_eq_eval]

lemma detIdentityNonneg_6 {n : ℕ} (ξ : Space n) : 0 ≤ detIdentity ξ := by
  unfold detIdentity
  positivity

lemma evalLeRange_2 {n : ℕ} (Q : MvPolynomial (Fin n) ℂ) : ∃ K : ℝ, 0 ≤ K ∧
    ∀ ξ : Space n, ‖MvPolynomial.eval ξ Q‖ ≤ K * (1 + detIdentity ξ) ^ Q.totalDegree := by
  refine ⟨∑ d ∈ Q.support, ‖Q.coeff d‖, Finset.sum_nonneg fun _ _ => norm_nonneg _, fun ξ => ?_⟩
  have h0 := detIdentityNonneg_6 ξ
  have h1 : 1 ≤ 1 + detIdentity ξ := le_add_of_nonneg_right h0
  have hi : ∀ i, ‖ξ i‖ ≤ 1 + detIdentity ξ := by
    intro i
    have h2 : ‖ξ i‖ ^ 2 ≤ detIdentity ξ := by
      unfold detIdentity
      exact Finset.single_le_sum (f := fun j => ‖ξ j‖ ^ 2) (fun _ _ => sq_nonneg _)
        (Finset.mem_univ i)
    nlinarith [norm_nonneg (ξ i)]
  rw [MvPolynomial.eval_eq, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun d hd => ?_)
  rw [norm_mul, norm_prod]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  calc ∏ i ∈ d.support, ‖ξ i ^ d i‖ = ∏ i ∈ d.support, ‖ξ i‖ ^ d i := by simp [norm_pow]
    _ ≤ ∏ i ∈ d.support, (1 + detIdentity ξ) ^ d i := by
        gcongr with i
        exact hi i
    _ = (1 + detIdentity ξ) ^ (∑ i ∈ d.support, d i) := Finset.prod_pow_eq_pow_sum _ _ _
    _ ≤ (1 + detIdentity ξ) ^ Q.totalDegree := pow_le_pow_right₀ h1 (MvPolynomial.le_totalDegree hd)

lemma maxDetIdentity_2 {n : ℕ} (U : SpaceMvPolynomialIsCoveringMapOnData Y n) (f : Y → ℂ) (E c : ℕ) (hf : U.OpensDifferentiableAtToMulData f)
    (hb : (fun y => MvPolynomial.eval (U.p y) U.Δ ^ E * f y) ∈ U.isBoundedAtImInftyGtModularForm ((c : ℝ) • U.α)) :
    U.MvPolynomialEvalCondition_3 f := by
  obtain ⟨-, -, C0, hC0Impl⟩ := hb
  obtain ⟨K, hK0, hK⟩ := evalLeRange_2 U.Δ
  refine ⟨hf, E + c, K ^ c * (1 + max C0 0), fun y hy => ?_⟩
  have hClosedBallMembership := detIdentityNonneg_6 (U.p y)
  have hX1 : 1 ≤ 1 + detIdentity (U.p y) := le_add_of_nonneg_right hClosedBallMembership
  have hexpImpl : Real.exp (((c : ℝ) • U.α) y) = (1 + detIdentity (U.p y)) ^ c := by
    simp only [Pi.smul_apply, smul_eq_mul, SpaceMvPolynomialIsCoveringMapOnData.α]
    rw [← Real.log_pow, Real.exp_log (by positivity)]
  have h1 := hC0Impl y hy
  rw [hexpImpl] at h1
  have hXc : 1 ≤ (1 + detIdentity (U.p y)) ^ c := one_le_pow₀ hX1
  have hM0Impl := le_max_right C0 0
  have hM1 := le_max_left C0 0
  have ht : ‖MvPolynomial.eval (U.p y) U.Δ ^ E * f y‖ ≤ (1 + max C0 0) * (1 + detIdentity (U.p y)) ^ c := by
    set t := ‖MvPolynomial.eval (U.p y) U.Δ ^ E * f y‖
    have ht0Impl : 0 ≤ t := norm_nonneg _
    by_cases h : t ≤ 1
    · nlinarith
    · have h' := not_le.mp h
      nlinarith
  have hD : ‖MvPolynomial.eval (U.p y) U.Δ‖ ^ c ≤
      K ^ c * (1 + detIdentity (U.p y)) ^ (U.Δ.totalDegree * c) := by
    rw [pow_mul, ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (hK _) c
  have hWithZeroIdentity_2 : U.Δ.totalDegree * c + c ≤ (E + c) * (U.Δ.totalDegree + 1) := by
    nlinarith [Nat.zero_le (E * U.Δ.totalDegree), Nat.zero_le E]
  calc ‖MvPolynomial.eval (U.p y) U.Δ‖ ^ (E + c) * ‖f y‖
        = ‖MvPolynomial.eval (U.p y) U.Δ‖ ^ c * ‖MvPolynomial.eval (U.p y) U.Δ ^ E * f y‖ := by
          rw [norm_mul, norm_pow]; ring
    _ ≤ (K ^ c * (1 + detIdentity (U.p y)) ^ (U.Δ.totalDegree * c)) *
          ((1 + max C0 0) * (1 + detIdentity (U.p y)) ^ c) :=
        mul_le_mul hD ht (norm_nonneg _) (by positivity)
    _ = K ^ c * (1 + max C0 0) * (1 + detIdentity (U.p y)) ^ (U.Δ.totalDegree * c + c) := by ring
    _ ≤ K ^ c * (1 + max C0 0) * (1 + detIdentity (U.p y)) ^ ((E + c) * (U.Δ.totalDegree + 1)) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hX1 hWithZeroIdentity_2) (by positivity)

lemma powGt_4 (hl : ModelCondition) {n : ℕ} (U : SpaceMvPolynomialIsCoveringMapOnData Y n) (hU : U.MvPolynomialEvalCondition) (f : Y → ℂ)
    (hf : U.MvPolynomialEvalCondition_3 f) (j : ℕ) : U.MvPolynomialEvalCondition_3 fun y => f y ^ j := by
  have hm := hl.detIdentityZeroLeOne n Y U hU
  induction j with
  | zero => exact hm.2.2.1 _ _ (hm.1 1) (fun y _ => by simp)
  | succ j ih => exact hm.2.2.1 _ _ (hm.2.1 _ _ ih hf).2 (fun y _ => by simp [pow_succ])

lemma sumGt_70 {n : ℕ} (U : SpaceMvPolynomialIsCoveringMapOnData Y n) {ι : Type} [Fintype ι] (h : ι → Y → ℂ) (c : ι → ℂ)
    (hh : ∀ i, U.OpensDifferentiableAtToMulData (h i)) : U.OpensDifferentiableAtToMulData fun y => ∑ i, c i * h i y := by
  intro O σ hs
  have e : (fun y => ∑ i, c i * h i y) ∘ σ = fun ξ => ∑ i, c i * (h i ∘ σ) ξ := rfl
  rw [e]
  exact DifferentiableOn.fun_sum (fun i _ => ((hh i) O σ hs).const_mul (c i))

lemma sumGt_63 (hl : ModelCondition) {n : ℕ} (U : SpaceMvPolynomialIsCoveringMapOnData Y n) (hU : U.MvPolynomialEvalCondition) (h : Y → ℂ)
    (hh : U.OpensDifferentiableAtToMulData h) : U.OpensDifferentiableAtToMulData fun y => ∑ᶠ y' ∈ U.detLogIff (U.p y), h y' := by
  have hs := hl.fderivIdentity_2 n Y U hU
  intro O σ hσ
  obtain ⟨hO, -, hValuationLeOneIffIdentity⟩ := hσ
  intro hOneIdentity_16 hValueNeZero_17
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hO hOneIdentity_16 hValueNeZero_17
  have hΔ : ∀ ξ ∈ ball hOneIdentity_16 r, MvPolynomial.eval ξ U.Δ ≠ 0 := fun ξ hξ => by
    have h1 := hU.2.1 _ (hValuationLeOneIffIdentity ξ (hball hξ)).1
    rwa [(hValuationLeOneIffIdentity ξ (hball hξ)).2] at h1
  obtain ⟨τ, hτ, hbij⟩ := hs.2.2.1 (ball hOneIdentity_16 r) isOpen_ball (convex_ball hOneIdentity_16 r) hΔ
  have heq : EqOn (fun ξ => ∑ i, h (τ i ξ))
      ((fun y => ∑ᶠ y' ∈ U.detLogIff (U.p y), h y') ∘ σ) (ball hOneIdentity_16 r) := by
    intro ξ hξ
    simp only [Function.comp, (hValuationLeOneIffIdentity ξ (hball hξ)).2]
    rw [← finsum_mem_eq_of_bijOn (fun i => τ i ξ) (hbij ξ hξ) (fun i _ => rfl), finsum_mem_univ,
      finsum_eq_sum_of_fintype]
  have hd : DifferentiableOn ℂ (fun ξ => ∑ i, h (τ i ξ)) (ball hOneIdentity_16 r) :=
    DifferentiableOn.fun_sum fun i _ => hh _ _ (hτ i)
  exact ((hd.congr fun ξ hξ => (heq hξ).symm).differentiableAt
    (ball_mem_nhds hOneIdentity_16 hr)).differentiableWithinAt

lemma sumGt_71 (hl : ModelCondition) {n : ℕ} (U : SpaceMvPolynomialIsCoveringMapOnData Y n) (hU : U.MvPolynomialEvalCondition) (h : Y → ℂ)
    (hh : U.MvPolynomialEvalCondition_3 h) : U.MvPolynomialEvalCondition_3 fun y => ∑ᶠ y' ∈ U.detLogIff (U.p y), h y' := by
  have hs := hl.fderivIdentity_2 n Y U hU
  obtain ⟨t2SpaceInProof_4, a, C, hb⟩ := hh
  refine ⟨sumGt_63 hl U hU h t2SpaceInProof_4, a, U.asIdealEqP * max C 0, fun x hx => ?_⟩
  have hfin := hU.2.2.2 (U.p x)
  have hcard : hfin.toFinset.card = U.asIdealEqP := by
    rw [← Set.ncard_eq_toFinset_card _ hfin]; exact hs.2.1 _ (hU.2.1 x hx)
  set B := (1 + detIdentity (U.p x)) ^ (a * (U.Δ.totalDegree + 1))
  have hn : 0 ≤ detIdentity (U.p x) := Finset.sum_nonneg fun _ _ => by positivity
  have hB : 0 ≤ B := pow_nonneg (by linarith) _
  show _ * ‖∑ᶠ y' ∈ U.detLogIff (U.p x), h y'‖ ≤ _
  rw [finsum_mem_eq_finite_toFinset_sum _ hfin]
  calc ‖MvPolynomial.eval (U.p x) U.Δ‖ ^ a * ‖∑ y' ∈ hfin.toFinset, h y'‖
      ≤ ‖MvPolynomial.eval (U.p x) U.Δ‖ ^ a * ∑ y' ∈ hfin.toFinset, ‖h y'‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
    _ = ∑ y' ∈ hfin.toFinset, ‖MvPolynomial.eval (U.p y') U.Δ‖ ^ a * ‖h y'‖ := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun y' hy' => ?_
        rw [(hfin.mem_toFinset.1 hy').2]
    _ ≤ ∑ y' ∈ hfin.toFinset, max C 0 * B := by
        refine Finset.sum_le_sum fun y' hy' => ?_
        have hBaseChangeEqAdd := hfin.mem_toFinset.1 hy'
        have h1 := hb y' hBaseChangeEqAdd.1
        rw [hBaseChangeEqAdd.2] at h1 ⊢
        exact h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hB)
    _ = U.asIdealEqP * max C 0 * B := by
        rw [Finset.sum_const, hcard, nsmul_eq_mul, mul_assoc]

lemma fderivIdentityHopenMem (hl : ModelCondition) (F : SpaceMvPolynomialIsCoveringMapOnData Y 1) (hF : F.MvPolynomialEvalCondition) (f g : Y → ℂ)
    (hf : F.OpensDifferentiableAtToMulData f) (hg : F.OpensDifferentiableAtToMulData g) (P : ℂ[X]) (hP : P ≠ 0)
    (h : ∀ y ∈ F.Ω, P.eval (F.p y 0) ≠ 0 → f y = g y) : ∀ y ∈ F.Ω, f y = g y := by
  have hs := hl.fderivIdentity_2 1 Y F hF
  intro y hy
  have hopen : IsOpen {ξ : Space 1 | MvPolynomial.eval ξ F.Δ ≠ 0} :=
    isOpen_ne_fun (MvPolynomial.continuous_eval _) continuous_const
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hopen (F.p y) (hF.2.1 y hy)
  obtain ⟨τ, hτ, hbij⟩ :=
    hs.2.2.1 (ball (F.p y) r) isOpen_ball (convex_ball _ r) fun ζ hζ => hball hζ
  obtain ⟨i, -, hi⟩ := (hbij (F.p y) (mem_ball_self hr)).surjOn
    (show y ∈ F.detLogIff (F.p y) from ⟨hy, rfl⟩)
  have hcf : ContinuousOn (f ∘ τ i) (ball (F.p y) r) := (hf _ _ (hτ i)).continuousOn
  have hcg : ContinuousOn (g ∘ τ i) (ball (F.p y) r) := (hg _ _ (hτ i)).continuousOn
  let Z : Set (Space 1) := (fun ζ : Space 1 => ζ 0) ⁻¹' {T | P.IsRoot T}
  have hZImpl : Z.Finite := by
    refine (Polynomial.finite_setOfPred_isRoot hP).preimage fun a _ b _ hab => ?_
    funext j
    rw [Subsingleton.elim j 0]
    exact hab
  have hEqImpl : EqOn (f ∘ τ i) (g ∘ τ i) (ball (F.p y) r ∩ Zᶜ) := fun ζ hζ => by
    have h1 := (hτ i).2.2 ζ hζ.1
    simp only [Function.comp]
    refine h _ h1.1 ?_
    rw [h1.2]
    exact hζ.2
  have hsub : ball (F.p y) r ⊆ closure (ball (F.p y) r ∩ Zᶜ) :=
    (hZImpl.countable.dense_compl ℂ).open_subset_closure_inter isOpen_ball
  have h2 := hEqImpl.of_subset_closure hcf hcg inter_subset_left hsub (mem_ball_self hr)
  simpa [Function.comp, hi] using h2

lemma mvPolynomialDistinct (hl : ModelCondition) {n : ℕ} (U : SpaceMvPolynomialIsCoveringMapOnData Y n) (hU : U.MvPolynomialEvalCondition) (hdegImpl : 0 < U.asIdealEqP)
    (t : Space n → ℂ) (ht : U.MvPolynomialEvalCondition_3 fun y => t (U.p y)) :
    ∃ (a : ℕ) (R : MvPolynomial (Fin n) ℂ), ∀ ξ, MvPolynomial.eval ξ U.Δ ≠ 0 →
      MvPolynomial.eval ξ U.Δ ^ a * t ξ = MvPolynomial.eval ξ R := by
  obtain ⟨a, P, hP⟩ := (hl.detIdentityZeroLeOne n Y U hU).2.2.2.1 _ ht
  have hcard := (hl.fderivIdentity_2 n Y U hU).2.1
  refine ⟨a, MvPolynomial.C (-((U.asIdealEqP : ℂ)⁻¹)) * P.coeff (U.asIdealEqP - 1), fun ξ hξ => ?_⟩
  set w := MvPolynomial.eval ξ U.Δ ^ a * t ξ
  have hprodImpl : ∀ s : ℂ, P.eval₂ (MvPolynomial.eval ξ) s = (s - w) ^ U.asIdealEqP := by
    intro s
    rw [hP ξ hξ s, finprod_mem_eq_finite_toFinset_prod _ (hU.2.2.2 ξ)]
    have h1 : ∀ y ∈ (hU.2.2.2 ξ).toFinset,
        s - MvPolynomial.eval ξ U.Δ ^ a * t (U.p y) = s - w := by
      intro y hy
      rw [Set.Finite.mem_toFinset] at hy
      rw [hy.2]
    rw [Finset.prod_congr rfl h1, Finset.prod_const, ← hcard ξ hξ,
      Set.ncard_eq_toFinset_card _ (hU.2.2.2 ξ)]
  have aevalEqEvalEval : P.map (MvPolynomial.eval ξ) = (X + C (-w)) ^ U.asIdealEqP := by
    apply Polynomial.funext
    intro s
    rw [Polynomial.eval_map, hprodImpl, Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X,
      Polynomial.eval_C, sub_eq_add_neg]
  have hcoImpl := congrArg (fun q : ℂ[X] => q.coeff (U.asIdealEqP - 1)) aevalEqEvalEval
  simp only [Polynomial.coeff_map, Polynomial.coeff_X_add_C_pow] at hcoImpl
  have hm : U.asIdealEqP - (U.asIdealEqP - 1) = 1 := by omega
  rw [hm, pow_one, Nat.choose_symm_of_eq_add (show U.asIdealEqP = (U.asIdealEqP - 1) + 1 by omega),
    Nat.choose_one_right] at hcoImpl
  rw [MvPolynomial.eval_mul, MvPolynomial.eval_C, hcoImpl]
  have hd : (U.asIdealEqP : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hdegImpl.ne'
  field_simp

lemma mvPolynomialDistinct_22 {n : ℕ} {ι : Type} [Finite ι] (Δ : MvPolynomial (Fin n) ℂ) (t : ι → Space n → ℂ)
    (h : ∀ i, ∃ (a : ℕ) (R : MvPolynomial (Fin n) ℂ), ∀ ξ, MvPolynomial.eval ξ Δ ≠ 0 →
      MvPolynomial.eval ξ Δ ^ a * t i ξ = MvPolynomial.eval ξ R) :
    ∃ (a : ℕ) (R : ι → MvPolynomial (Fin n) ℂ), ∀ i ξ, MvPolynomial.eval ξ Δ ≠ 0 →
      MvPolynomial.eval ξ Δ ^ a * t i ξ = MvPolynomial.eval ξ (R i) := by
  choose a R hR using h
  have : Fintype ι := Fintype.ofFinite ι
  refine ⟨Finset.univ.sup a, fun i => Δ ^ (Finset.univ.sup a - a i) * R i, fun i ξ hξ => ?_⟩
  have hle : a i ≤ Finset.univ.sup a := Finset.le_sup (Finset.mem_univ i)
  rw [MvPolynomial.eval_mul, MvPolynomial.eval_pow, ← hR i ξ hξ, ← mul_assoc, ← pow_add,
    Nat.sub_add_cancel hle]

lemma matrixIdentity_874 {m : ℕ} (v w : Fin m → ℂ) (c : ℂ) :
    (Matrix.vandermonde v).mulVec
      ((c • ((Matrix.vandermonde v).transpose * Matrix.vandermonde v)).adjugate.mulVec
        (c • (Matrix.vandermonde v).transpose.mulVec w)) =
      (c • ((Matrix.vandermonde v).transpose * Matrix.vandermonde v)).det • w := by
  set V := Matrix.vandermonde v
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · ext i; exact Fin.elim0 i
  have key : V * (c • (V.transpose * V)).adjugate * (c • V.transpose) =
      (c • (V.transpose * V)).det • (1 : Matrix (Fin m) (Fin m) ℂ) := by
    rw [Matrix.adjugate_smul, Matrix.adjugate_mul_distrib, Matrix.det_smul, Matrix.det_mul,
      Fintype.card_fin]
    have hc : c ^ (m - 1) * c = c ^ m := by
      rw [← pow_succ, Nat.sub_add_cancel hm]
    calc V * (c ^ (m - 1) • (V.adjugate * V.transpose.adjugate)) * (c • V.transpose)
        = (c ^ (m - 1) * c) • ((V * V.adjugate) * (V.transpose.adjugate * V.transpose)) := by
          simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul, Matrix.mul_assoc]
          rw [mul_comm c]
      _ = _ := by
          rw [Matrix.mul_adjugate, Matrix.adjugate_mul, hc, smul_mul_smul_comm, Matrix.one_mul,
            smul_smul, Matrix.det_transpose]
  rw [← Matrix.smul_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, key, Matrix.smul_mulVec,
    Matrix.one_mulVec]

lemma mvPolynomialDistinct_8 (hl : ModelCondition) (F : SpaceMvPolynomialIsCoveringMapOnData Y 1) (hF : F.MvPolynomialEvalCondition) (hdegImpl : 0 < F.asIdealEqP) (u f : Y → ℂ)
    (hu : F.MvPolynomialEvalCondition_3 u) (hf : F.MvPolynomialEvalCondition_3 f) :
    ∃ (P : MvPolynomial (Fin 1) ℂ) (N : ℕ → MvPolynomial (Fin 1) ℂ),
      (∀ ξ, MvPolynomial.eval ξ F.Δ ≠ 0 → InjOn u (F.detLogIff ξ) → MvPolynomial.eval ξ P ≠ 0) ∧
      ∀ y ∈ F.Ω, f y * MvPolynomial.eval (F.p y) P =
        ∑ j ∈ Finset.range F.asIdealEqP, MvPolynomial.eval (F.p y) (N j) * u y ^ j := by
  have hML := hl.detIdentityZeroLeOne 1 Y F hF
  have circleMapInProof_4 := hl.fderivIdentity_2 1 Y F hF
  let t : (Fin F.asIdealEqP × Fin F.asIdealEqP) ⊕ Fin F.asIdealEqP → Space 1 → ℂ := Sum.elim
    (fun ijImpl ξ => ∑ᶠ y ∈ F.detLogIff ξ, u y ^ ((ijImpl.1 : ℕ) + ijImpl.2))
    (fun j ξ => ∑ᶠ y ∈ F.detLogIff ξ, f y * u y ^ (j : ℕ))
  have ht : ∀ i, ∃ (a : ℕ) (R : MvPolynomial (Fin 1) ℂ), ∀ ξ, MvPolynomial.eval ξ F.Δ ≠ 0 →
      MvPolynomial.eval ξ F.Δ ^ a * t i ξ = MvPolynomial.eval ξ R := by
    intro i
    apply mvPolynomialDistinct hl F hF hdegImpl
    rcases i with ijImpl | j
    · exact sumGt_71 hl F hF _ (powGt_4 hl F hF u hu _)
    · exact sumGt_71 hl F hF _ ((hML.2.1 f _ hf (powGt_4 hl F hF u hu _)).2)
  obtain ⟨a, R, hR⟩ := mvPolynomialDistinct_22 F.Δ t ht
  let subringInProof_28 : Matrix (Fin F.asIdealEqP) (Fin F.asIdealEqP) (MvPolynomial (Fin 1) ℂ) :=
    Matrix.of fun i j => R (Sum.inl (i, j))
  let zMod_7 : Fin F.asIdealEqP → MvPolynomial (Fin 1) ℂ := fun j => R (Sum.inr j)
  have enum : ∀ ξ, MvPolynomial.eval ξ F.Δ ≠ 0 → ∃ e : Fin F.asIdealEqP → Y, BijOn e univ (F.detLogIff ξ) := by
    intro ξ hξ
    have hopen : IsOpen {ζ : Space 1 | MvPolynomial.eval ζ F.Δ ≠ 0} :=
      isOpen_ne_fun (MvPolynomial.continuous_eval _) continuous_const
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hopen ξ hξ
    obtain ⟨σ, -, hσ⟩ := circleMapInProof_4.2.2.1 (Metric.ball ξ r) Metric.isOpen_ball (convex_ball ξ r)
      (fun ζ hζ => hball hζ)
    exact ⟨fun i => σ i ξ, hσ ξ (Metric.mem_ball_self hr)⟩
  have hsum : ∀ ξ (e : Fin F.asIdealEqP → Y), BijOn e univ (F.detLogIff ξ) → ∀ g : Y → ℂ,
      ∑ᶠ y ∈ F.detLogIff ξ, g y = ∑ l, g (e l) := by
    intro ξ e he g
    rw [← finsum_mem_eq_of_bijOn e he (fun _ _ => rfl), finsum_mem_univ,
      finsum_eq_sum_of_fintype]
  have hmat : ∀ ξ, MvPolynomial.eval ξ F.Δ ≠ 0 → ∀ e : Fin F.asIdealEqP → Y, BijOn e univ (F.detLogIff ξ) →
      subringInProof_28.map (MvPolynomial.eval ξ) = (MvPolynomial.eval ξ F.Δ ^ a) •
        ((Matrix.vandermonde fun l => u (e l)).transpose * Matrix.vandermonde fun l => u (e l)) ∧
      (fun j => MvPolynomial.eval ξ (zMod_7 j)) = (MvPolynomial.eval ξ F.Δ ^ a) •
        (Matrix.vandermonde fun l => u (e l)).transpose.mulVec fun l => f (e l) := by
    intro ξ hξ e he
    constructor
    · ext i j
      simp only [Matrix.map_apply, Matrix.of_apply, subringInProof_28, Matrix.smul_apply, smul_eq_mul,
        Matrix.mul_apply, Matrix.transpose_apply, Matrix.vandermonde_apply]
      rw [← hR _ ξ hξ]
      simp only [t, Sum.elim_inl, hsum ξ e he, pow_add]
    · ext j
      simp only [zMod_7, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
        Matrix.transpose_apply, Matrix.vandermonde_apply]
      rw [← hR _ ξ hξ]
      simp only [t, Sum.elim_inr, hsum ξ e he]
      congr 1
      exact Finset.sum_congr rfl fun l _ => mul_comm _ _
  refine ⟨subringInProof_28.det, fun j => if hj : j < F.asIdealEqP then (subringInProof_28.adjugate.mulVec zMod_7) ⟨j, hj⟩ else 0, ?_, ?_⟩
  · intro ξ hξ hinj
    obtain ⟨e, he⟩ := enum ξ hξ
    rw [RingHom.map_det, RingHom.mapMatrix_apply, (hmat ξ hξ e he).1, Matrix.det_smul,
      Matrix.det_mul, Matrix.det_transpose]
    have hvImpl : Function.Injective fun l => u (e l) := fun l1 l2Impl h12 =>
      he.injOn (mem_univ _) (mem_univ _)
        (hinj (he.mapsTo (mem_univ _)) (he.mapsTo (mem_univ _)) h12)
    have hV := (Matrix.det_vandermonde_ne_zero_iff).2 hvImpl
    exact mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ hξ)) (mul_ne_zero hV hV)
  · intro y hy
    have hξ := hF.2.1 y hy
    obtain ⟨e, he⟩ := enum _ hξ
    obtain ⟨l, -, hl⟩ := he.surjOn (show y ∈ F.detLogIff (F.p y) from ⟨hy, rfl⟩)
    obtain ⟨h1, h2⟩ := hmat _ hξ e he
    have hs := congrFun (matrixIdentity_874 (fun l => u (e l)) (fun l => f (e l))
      (MvPolynomial.eval (F.p y) F.Δ ^ a)) l
    rw [← h1, ← h2] at hs
    have hN : ∀ j, MvPolynomial.eval (F.p y) ((subringInProof_28.adjugate.mulVec zMod_7) j) =
        ((subringInProof_28.map (MvPolynomial.eval (F.p y))).adjugate.mulVec
          fun j => MvPolynomial.eval (F.p y) (zMod_7 j)) j := by
      intro j
      rw [RingHom.map_mulVec, ← RingHom.mapMatrix_apply (MvPolynomial.eval (F.p y)) subringInProof_28.adjugate,
        RingHom.map_adjugate]
      rfl
    rw [Finset.sum_range]
    simp only [Fin.is_lt, dite_true, Fin.eta, hN]
    rw [RingHom.map_det, RingHom.mapMatrix_apply]
    simp only [Matrix.mulVec, dotProduct, Matrix.vandermonde_apply, Pi.smul_apply,
      smul_eq_mul, hl] at hs
    rw [mul_comm, ← hs]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _

lemma algebraMapEqHahnSeries_2 (c : ℂ) : algebraMap ℂ ℂ⸨X⸩ c = HahnSeries.C c := by
  show (HahnSeries.ofPowerSeries ℤ ℂ) (algebraMap ℂ (PowerSeries ℂ) c) = _
  simp [HahnSeries.ofPowerSeries_C]

lemma sumEqAeval_2 {g : ℕ} (C : MvPolynomialPolynomialConstBallData ℂ g) (φ : C.ring) (a : Fin g → C.ring) (D : ℂ[X])
    (ha : ∀ i, SubmoduleFinrankBoundCondition φ (a i) D (subringMembership C i)) (c : Fin g → ℂ) :
    ((∑ i, c i • a i : C.ring) : ℂ⸨X⸩) * aevalEqPolynomial φ.1 = (aeval φ D).1 * ∑ i, c i • subringMembership C i := by
  rw [AddSubmonoidClass.coe_finsetSum, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Algebra.smul_def, Subalgebra.coe_mul, Subalgebra.coe_algebraMap,
    ← HahnSeries.C_mul_eq_smul, mul_assoc, (ha i).2, algebraMapEqHahnSeries_2]
  ring

lemma isAdicCompleteIdeal_3 (hl : ModelCondition) (he : DegreeMvPolynomialCondition) (hfl : SpaceContinuousOnCondition) (hfe : SubalgebraCoeffConditionCondition_4) {g k : ℕ}
    (C : MvPolynomialPolynomialConstBallData ℂ g) (φ f : C.ring) (a : Fin g → C.ring) (D : ℂ[X]) (F : SpaceMvPolynomialIsCoveringMapOnData Y 1)
    (x : Y → C.ring →ₐ[ℂ] ℂ) (h : Fin g → Y → ℂ) (hV : C.IsAdmissibleImpl) (hfinComp : IsIntegrallyClosed C.ring)
    (hk : 0 < k) (hφ : CoeffCondition_2 k φ.1) (hf : CoeffCondition_2 (k + 1) f.1)
    (ha : ∀ i, SubmoduleFinrankBoundCondition φ (a i) D (subringMembership C i)) (hF : F.MvPolynomialEvalCondition)
    (hx : ∀ T, MvPolynomial.eval T F.Δ ≠ 0 → BijOn x (F.detLogIff T) (pts φ (T 0)))
    (hmodImpl : F.MvPolynomialEvalCondition_3 fun y => x y f)
    (hh : ∀ i, F.OpensDifferentiableAtToMulData (h i) ∧ ∀ y ∈ F.Ω, h i y = x y (a i) / D.eval (F.p y 0))
    (u : Y → ℂ) (hu : u ∈ F.countableLeIntermediateField 0) : ∃ c : Fin g → ℂ, ∀ y ∈ F.Ω, u y = ∑ i, c i * h i y := by
  rcases F.Ω.eq_empty_or_nonempty with mvPowerSeriesPderiv | ⟨y0Impl, hy0⟩
  · exact ⟨0, fun y hy => by simp [mvPowerSeriesPderiv] at hy⟩
  have circleMapInProof_4 := hl.fderivIdentity_2 1 Y F hF
  have hxφ : ∀ y ∈ F.Ω, x y φ = F.p y 0 := fun y hy =>
    (hx _ (hF.2.1 y hy)).mapsTo (show y ∈ F.detLogIff (F.p y) from ⟨hy, rfl⟩)
  have hcard : ∀ T, MvPolynomial.eval T F.Δ ≠ 0 → (F.detLogIff T).ncard = F.asIdealEqP := circleMapInProof_4.2.1
  have hdegImpl : 0 < F.asIdealEqP := by
    rw [← hcard _ (hF.2.1 y0Impl hy0)]
    exact (Set.ncard_pos (hF.2.2.2 _)).2 ⟨y0Impl, hy0, rfl⟩
  obtain ⟨E, c0, hMvPolynomialEqZero_2⟩ := hl.pointwise 1 Y F (Fin 0) Fin.elim0 hF (fun i => Fin.elim0 i)
  have hb := hMvPolynomialEqZero_2 0 (Submodule.zero_mem _) u hu
  rw [zero_add] at hb
  have hVandermonde_2 : F.MvPolynomialEvalCondition_3 u := maxDetIdentity_2 F u E c0 hu.1 hb
  obtain ⟨P, N, hPNeBot, hPN⟩ := mvPolynomialDistinct_8 hl F hF hdegImpl (fun y => x y f) u hmodImpl hVandermonde_2
  have hMatrixBound : OrderEncardCondition C.ring g := he.arithmeticCondition_3.1 g C hV
  obtain ⟨-, ⟨cc, hcc, -⟩, -, hsep⟩ := he.leadingInProof_2 C.ring g k φ f hMatrixBound hk hφ hf
  have hsepT := (hsep 0 (cc, Fin.elim0) hcc).1
  obtain ⟨powerSeries, hCls, hPowerSeriesHsepT⟩ := (hsepT.and (mvPolynomialNeZero_51 hF.1)).exists
  have hinj : InjOn (fun y => x y f) (F.detLogIff (fun _ => powerSeries)) := by
    intro y1Impl hy1 y2 hy2 h12
    have hb0Impl := hx _ hPowerSeriesHsepT
    exact hb0Impl.injOn hy1 hy2 (((hsep 0 (cc, Fin.elim0) hcc).2 powerSeries).2.2 hCls |>.injOn
      (hb0Impl.mapsTo hy1) (hb0Impl.mapsTo hy2) h12)
  have hMvPolynomialDistinct_8 : MvPolynomial.eval (fun _ => powerSeries) P ≠ 0 := hPNeBot _ hPowerSeriesHsepT hinj
  have hMapZeroDistinct_5 : (up P).eval powerSeries ≠ 0 := by rwa [evalEqAlgebraMap_4] at hMvPolynomialDistinct_8
  have hNatDegreeLeN : up P ≠ 0 := fun h0 => hMapZeroDistinct_5 (by simp [h0])
  let b : C.ring := ∑ j ∈ Finset.range F.asIdealEqP, aeval φ (up (N j)) * f ^ j
  have hxb : ∀ y ∈ F.Ω, x y b = u y * (up P).eval (F.p y 0) := by
    intro y hy
    simp only [b, map_sum, map_mul, map_pow, aevalEqEval_80, hxφ y hy, ← evalEqAlgebraMap_4]
    exact (hPN y hy).symm
  obtain ⟨y1Impl, hy1⟩ : (F.detLogIff (fun _ => powerSeries)).Nonempty := by
    rw [← Set.ncard_pos (hF.2.2.2 _), hcard _ hPowerSeriesHsepT]; exact hdegImpl
  have hxP : x y1Impl (aeval φ (up P)) = (up P).eval powerSeries := by
    rw [aevalEqEval_80, hxφ y1Impl hy1.1, hy1.2]
  have hNeInProof : (aeval φ (up P)).1 ≠ 0 := by
    intro h0
    have h1 : aeval φ (up P) = 0 := Subtype.ext h0
    rw [h1, map_zero] at hxP
    exact hMapZeroDistinct_5 hxP.symm
  obtain ⟨ω, hElim_3⟩ : ∃ ω : ℂ⸨X⸩, ω = b.1 * aevalEqPolynomial φ.1 / (aeval φ (up P)).1 := ⟨_, rfl⟩
  have hrep : SubmoduleFinrankBoundCondition φ b (up P) ω := ⟨hNatDegreeLeN, by rw [hElim_3]; field_simp⟩
  have residueEqZero_2 : ballDetIdentity φ b (up P) < ⊤ := by
    rw [normIdentity_55 F hF φ b x hx (up P) hNatDegreeLeN u (fun y hy hp => by
      rw [hxb y hy, mul_div_cancel_right₀ _ hp])]
    have h2 := hu.2.2
    simpa using h2
  have hω : ω ∈ formsImpl C.ring := (hfe C.ring g k φ f b (up P) ω hMatrixBound hk hφ hf hfinComp hrep).1 residueEqZero_2
  have hVandermonde := ((hfl g C hV).2.1 ω).1 hω
  let c : Fin g → ℂ := fun i => ω.coeff (aIdentity C i - 1 : ℤ)
  have hMulEqAeval : b.1 * aevalEqPolynomial φ.1 = (aeval φ (up P)).1 * ∑ i, c i • subringMembership C i := by
    rw [hrep.2, ← hVandermonde]
  have hd := valueNeZero_79 hk φ.1 hφ
  refine ⟨c, ?_⟩
  by_cases hD : D = 0
  · have hg0 : IsEmpty (Fin g) := ⟨fun i => (ha i).1 hD⟩
    have hb0Impl : b = 0 := by
      apply Subtype.ext
      have h3 : b.1 * aevalEqPolynomial φ.1 = 0 := by rw [hMulEqAeval]; simp
      exact (mul_eq_zero.1 h3).resolve_right hd
    refine fderivIdentityHopenMem hl F hF u _ hu.1 (sumGt_70 F h c fun i => (hh i).1) (up P) hNatDegreeLeN ?_
    intro y hy hp
    have h4 := hxb y hy
    rw [hb0Impl, map_zero] at h4
    simp only [Finset.univ_eq_empty, Finset.sum_empty]
    exact (mul_eq_zero.1 h4.symm).resolve_right hp
  have hkeyImpl : aeval φ D * b = aeval φ (up P) * ∑ i, c i • a i := by
    apply Subtype.ext
    apply mul_right_cancel₀ hd
    have e2 : ((∑ i, c i • a i : C.ring) : ℂ⸨X⸩) * aevalEqPolynomial φ.1 =
        (aeval φ D).1 * ∑ i, c i • subringMembership C i := by
      rw [AddSubmonoidClass.coe_finsetSum, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Algebra.smul_def, Subalgebra.coe_mul, Subalgebra.coe_algebraMap,
        ← HahnSeries.C_mul_eq_smul, mul_assoc, (ha i).2, algebraMapEqHahnSeries_2]
      ring
    rw [Subalgebra.coe_mul, Subalgebra.coe_mul, mul_assoc, hMulEqAeval, mul_assoc (aeval φ (up P)).1, e2]
    ring
  refine fderivIdentityHopenMem hl F hF u _ hu.1 (sumGt_70 F h c fun i => (hh i).1) (up P * D)
    (mul_ne_zero hNatDegreeLeN hD) ?_
  intro y hy hp
  rw [Polynomial.eval_mul] at hp
  have hp1 := left_ne_zero_of_mul hp
  have hp2 := right_ne_zero_of_mul hp
  have h5 := congrArg (x y) hkeyImpl
  simp only [map_mul, map_sum, map_smul, smul_eq_mul, hxb y hy, aevalEqEval_80, hxφ y hy] at h5
  simp only [(hh _).2 y hy, mul_div_assoc']
  rw [← Finset.sum_div, eq_div_iff hp2]
  apply mul_left_cancel₀ hp1
  linear_combination h5

end hfinCompIsEmpty

theorem hfinCompIsEmpty : ModelConditionCondition_40 := by
  intro hl he hfl hfe g k C φ f a D H Y _ F x h hV hfinComp hk hφ hf ha hH hF hx hmodImpl hh
  refine ⟨hH.1, fun i => (hh i).1, hfinCompIsEmpty.isAdicCompleteIdeal_3 hl he hfl hfe C φ f a D F x h hV hfinComp
    hk hφ hf ha hF hx hmodImpl hh, ?_⟩
  intro c
  by_cases hD : D = 0
  · have hg0 : IsEmpty (Fin g) := ⟨fun i => (ha i).1 hD⟩
    simp [SpaceMvPolynomialIsCoveringMapOnData.eNNRealLeMetric]
  have hrep : SubmoduleFinrankBoundCondition φ (∑ i, c i • a i) D (∑ i, c i • subringMembership C i) :=
    ⟨hD, hfinCompIsEmpty.sumEqAeval_2 C φ a D ha c⟩
  rw [← hH.2 c φ (∑ i, c i • a i) D (hfinCompIsEmpty.algebraMapNeg hk _ hφ) hrep]
  symm
  refine hfinCompIsEmpty.normIdentity_55 F hF φ _ x hx D hrep.1 _ fun y hy _ => ?_
  simp only [map_sum, map_smul, smul_eq_mul, (hh _).2 y hy, Finset.sum_div, mul_div_assoc]

end Arithmetic.MilnorWood.FormsL2Norm
