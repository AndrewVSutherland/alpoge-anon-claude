import P.PointedCurveHeights.CurvesDiscsAndForms.ContainsSpecialLinearMatrixCondition

noncomputable section

open Metric Set

namespace Arithmetic.MilnorWood.TupleHeightInequality
open CoversAndRothBounds
open Hyperbolic (Space detIdentity)

section Values
variable {k K : Type} [Field k] [Field K] [Algebra k K] [Algebra k ℂ] {R : Subalgebra k K}

private lemma pointEq {s : K} (hs : s ∈ R) (φ : MvPolynomialAevalCondition R) : φ.val s = (show R →ₐ[k] ℂ from φ) ⟨s, hs⟩ := by
  simp [MvPolynomialAevalCondition.val, hs]

private lemma algebraMapInProof_2 {s t : K} (hs : s ∈ R) (ht : t ∈ R) (φ : MvPolynomialAevalCondition R) :
    φ.val (s * t) = φ.val s * φ.val t := by
  rw [pointEq hs, pointEq ht, pointEq (R.mul_mem hs ht)]
  exact map_mul (show R →ₐ[k] ℂ from φ) ⟨s, hs⟩ ⟨t, ht⟩

private lemma valuationEqUnder {s : K} (hs : s ∈ R) (e : ℕ) (φ : MvPolynomialAevalCondition R) : φ.val (s ^ e) = φ.val s ^ e := by
  rw [pointEq hs, pointEq (R.pow_mem hs e)]
  exact map_pow (show R →ₐ[k] ℂ from φ) ⟨s, hs⟩ e

private lemma valuationEqOne (φ : MvPolynomialAevalCondition R) : φ.val (1 : K) = 1 := by
  rw [pointEq R.one_mem]
  exact map_one (show R →ₐ[k] ℂ from φ)

private lemma valuationNeZero {s : K} (hs : s ∈ R) (hi : s⁻¹ ∈ R) (hNeInProof : s ≠ 0) (φ : MvPolynomialAevalCondition R) : φ.val s ≠ 0 := by
  intro h0
  have h1 := algebraMapInProof_2 hs hi φ
  rw [mul_inv_cancel₀ hNeInProof, valuationEqOne, h0, zero_mul] at h1
  exact one_ne_zero h1

end Values

section Growth
variable {n : ℕ}

private lemma detIdentityNonneg_2 {ι : Type} [Fintype ι] (v : ι → ℂ) : 0 ≤ detIdentity v :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

private lemma evalLeMultiset (P : MvPolynomial (Fin n) ℂ) :
    ∃ C : ℝ, ∀ ξ : Space n, ‖MvPolynomial.eval ξ P‖ ≤ C * (1 + detIdentity ξ) ^ P.totalDegree := by
  refine ⟨∑ s ∈ P.support, ‖P.coeff s‖, fun ξ => ?_⟩
  have h1 : (1 : ℝ) ≤ 1 + detIdentity ξ := le_add_of_nonneg_right (detIdentityNonneg_2 ξ)
  have hξ : ∀ i, ‖ξ i‖ ≤ 1 + detIdentity ξ := by
    intro i
    have h2 : ‖ξ i‖ ^ 2 ≤ detIdentity ξ :=
      Finset.single_le_sum (f := fun j => ‖ξ j‖ ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)
    nlinarith [sq_nonneg (‖ξ i‖ - 1), norm_nonneg (ξ i)]
  rw [MvPolynomial.eval_eq', Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun s hs => ?_)
  rw [norm_mul, norm_prod]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  calc ∏ i, ‖ξ i ^ s i‖ ≤ ∏ i, (1 + detIdentity ξ) ^ s i := by
        gcongr with i
        rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (hξ i) _
    _ = (1 + detIdentity ξ) ^ (∑ i, s i) := Finset.prod_pow_eq_pow_sum _ _ _
    _ ≤ (1 + detIdentity ξ) ^ P.totalDegree := by
        refine pow_le_pow_right₀ h1 ?_
        have := MvPolynomial.le_totalDegree hs
        rwa [Finsupp.sum_fintype _ _ (fun _ => rfl)] at this

private lemma hCTotalDegree {X ι : Type} [TopologicalSpace X] [Fintype ι] (U : SpaceMvPolynomialIsCoveringMapOnData X n)
    (g : ι → X → ℂ) (f : X → ℂ) (m : ℕ) (C : ℝ) (hg : ∀ i, U.MvPolynomialEvalCondition_3 (g i)) (hf : U.OpensDifferentiableAtToMulData f)
    (h : ∀ x ∈ U.Ω, ‖f x‖ ^ 2 ≤ C * detIdentity (fun i => g i x) ^ m) : U.MvPolynomialEvalCondition_3 f := by
  refine ⟨hf, ?_⟩
  obtain ⟨K, hK⟩ := evalLeMultiset U.Δ
  choose a C' hC' using fun i => (hg i).2
  set D := U.Δ.totalDegree
  set A := ∑ i, a i
  have hP : ∀ x : X, (1 : ℝ) ≤ 1 + detIdentity (U.p x) := fun x => le_add_of_nonneg_right (detIdentityNonneg_2 _)
  have primrecInProof_90 : ∀ i, ∀ x ∈ U.Ω, ‖MvPolynomial.eval (U.p x) U.Δ‖ ^ A * ‖g i x‖ ≤
      (max K 0 ^ (A - a i) * max (C' i) 0) * (1 + detIdentity (U.p x)) ^ (A * (D + 1)) := by
    intro i x hx
    have hai : a i ≤ A := Finset.single_le_sum (fun j _ => Nat.zero_le (a j)) (Finset.mem_univ i)
    have hQ : (0 : ℝ) ≤ 1 + detIdentity (U.p x) := zero_le_one.trans (hP x)
    have hΔ : ‖MvPolynomial.eval (U.p x) U.Δ‖ ≤ max K 0 * (1 + detIdentity (U.p x)) ^ (D + 1) :=
      calc _ ≤ K * (1 + detIdentity (U.p x)) ^ D := hK _
        _ ≤ max K 0 * (1 + detIdentity (U.p x)) ^ D := mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg hQ _)
        _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (hP x) (Nat.le_succ _)) (le_max_right _ _)
    have hgi : ‖MvPolynomial.eval (U.p x) U.Δ‖ ^ a i * ‖g i x‖ ≤
        max (C' i) 0 * (1 + detIdentity (U.p x)) ^ (a i * (D + 1)) :=
      (hC' i x hx).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg hQ _))
    calc ‖MvPolynomial.eval (U.p x) U.Δ‖ ^ A * ‖g i x‖
        = ‖MvPolynomial.eval (U.p x) U.Δ‖ ^ (A - a i) * (‖MvPolynomial.eval (U.p x) U.Δ‖ ^ a i * ‖g i x‖) := by
          rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hai]
      _ ≤ (max K 0 * (1 + detIdentity (U.p x)) ^ (D + 1)) ^ (A - a i) *
            (max (C' i) 0 * (1 + detIdentity (U.p x)) ^ (a i * (D + 1))) :=
          mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hΔ _) hgi (by positivity)
            (pow_nonneg (mul_nonneg (le_max_right _ _) (pow_nonneg hQ _)) _)
      _ = _ := by
          rw [mul_pow, ← pow_mul, mul_mul_mul_comm, ← pow_add]
          congr 2
          rw [mul_comm (D + 1), ← add_mul, Nat.sub_add_cancel hai]
  set S := ∑ i, (max K 0 ^ (A - a i) * max (C' i) 0) ^ 2
  have hS : 0 ≤ S := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hsum : ∀ x ∈ U.Ω, ‖MvPolynomial.eval (U.p x) U.Δ‖ ^ (2 * A) * detIdentity (fun i => g i x) ≤
      S * (1 + detIdentity (U.p x)) ^ (2 * (A * (D + 1))) := by
    intro x hx
    rw [show detIdentity (fun i => g i x) = ∑ i, ‖g i x‖ ^ 2 from rfl, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    calc ‖MvPolynomial.eval (U.p x) U.Δ‖ ^ (2 * A) * ‖g i x‖ ^ 2
        = (‖MvPolynomial.eval (U.p x) U.Δ‖ ^ A * ‖g i x‖) ^ 2 := by ring
      _ ≤ ((max K 0 ^ (A - a i) * max (C' i) 0) * (1 + detIdentity (U.p x)) ^ (A * (D + 1))) ^ 2 :=
          pow_le_pow_left₀ (by positivity) (primrecInProof_90 i x hx) 2
      _ = _ := by ring
  refine ⟨A * m, Real.sqrt (max C 0 * S ^ m), fun x hx => ?_⟩
  have hQ : (0 : ℝ) ≤ 1 + detIdentity (U.p x) := zero_le_one.trans (hP x)
  have hM : 0 ≤ max C 0 * S ^ m := mul_nonneg (le_max_right _ _) (pow_nonneg hS _)
  rw [← pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero]
  calc (‖MvPolynomial.eval (U.p x) U.Δ‖ ^ (A * m) * ‖f x‖) ^ 2
      = (‖MvPolynomial.eval (U.p x) U.Δ‖ ^ (2 * A)) ^ m * ‖f x‖ ^ 2 := by ring
    _ ≤ (‖MvPolynomial.eval (U.p x) U.Δ‖ ^ (2 * A)) ^ m * (max C 0 * detIdentity (fun i => g i x) ^ m) :=
        mul_le_mul_of_nonneg_left ((h x hx).trans
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg (detIdentityNonneg_2 _) _))) (by positivity)
    _ = max C 0 * (‖MvPolynomial.eval (U.p x) U.Δ‖ ^ (2 * A) * detIdentity (fun i => g i x)) ^ m := by ring
    _ ≤ max C 0 * (S * (1 + detIdentity (U.p x)) ^ (2 * (A * (D + 1)))) ^ m :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg (by positivity) (detIdentityNonneg_2 _))
          (hsum x hx) m) (le_max_right _ _)
    _ = _ := by rw [mul_pow (Real.sqrt _), Real.sq_sqrt hM]; ring

end Growth

private lemma sumLeCard_19 {ι : Type} [Fintype ι] [Nonempty ι] (x : ι → ℝ) (hx : ∀ i, 0 ≤ x i)
    (m : ℕ) : (∑ i, x i) ^ m ≤ (Fintype.card ι : ℝ) ^ m * ∑ i, x i ^ m := by
  rcases m with _ | j
  · simp only [pow_zero, one_mul, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    exact_mod_cast Fintype.card_pos
  have h1 := pow_sum_le_card_mul_sum_pow (s := Finset.univ) (fun i _ => hx i) j
  rw [Finset.card_univ] at h1
  refine h1.trans (mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun i _ => pow_nonneg (hx i) _))
  exact pow_le_pow_right₀ (by exact_mod_cast Fintype.card_pos) (Nat.le_succ j)

theorem hglueHzero_2 : ContainsSpecialLinearMatrixCondition_10 := by
  intro _ _ _ _ k K _ _ _ _ n d c y A R U _ _ hy1 hglue hElimIdentity_2 hRealEqTrue m j hh
  obtain ⟨h, ⟨t2SpaceInProof_4, hzeroImpl, C, hC⟩, hNeInProof⟩ := hh
  have hw : ∀ i, A.w i ∈ R := hElimIdentity_2.1
  have hyR : ∀ a, y a ∈ R := fun a => (hElimIdentity_2.2.1 a).1
  have hσ : ∀ b, A.σ b ∈ R := fun b => hw _
  have hring : ∀ b, A.ring b ≤ R := fun b => Algebra.adjoin_le (by
    rintro _ ⟨i, rfl⟩
    show A.w i / A.σ b ∈ R
    rw [div_eq_mul_inv]
    exact R.mul_mem (hw i) (hElimIdentity_2.2.2 b).1)
  have hz : ∀ b i, A.z b i ∈ R ∧ A.z b i ≠ 0 := fun b i =>
    ⟨hring b ((A.chartImpl b).2.mem i).1, ((A.chartImpl b).2.mem i).2⟩
  have hProdFilterIdentity : ∀ b, divNatInProof (A.a b) (A.z b) ∈ R ∧ (divNatInProof (A.a b) (A.z b))⁻¹ ∈ R ∧
      divNatInProof (A.a b) (A.z b) ≠ 0 := by
    intro b
    refine ⟨R.prod_mem fun i _ => (hz b i).1, ?_, Finset.prod_ne_zero_iff.2 fun i _ => (hz b i).2⟩
    rw [divNatInProof, ← Finset.prod_inv_distrib]
    exact R.prod_mem fun i _ => (hElimIdentity_2.2.2 b).2.2.2 i
  have hL : ∀ b, A.integralIdentity_3 b ∈ R ∧ (A.integralIdentity_3 b)⁻¹ ∈ R ∧ A.integralIdentity_3 b ≠ 0 := by
    intro b
    have h1 := hElimIdentity_2.2.2 b
    refine ⟨?_, ?_, div_ne_zero (hglue.2 b).1 (hProdFilterIdentity b).2.2⟩
    · show A.integralIdentity b / divNatInProof (A.a b) (A.z b) ∈ R
      rw [div_eq_mul_inv]
      exact R.mul_mem h1.2.1 (hProdFilterIdentity b).2.1
    · show (A.integralIdentity b / divNatInProof (A.a b) (A.z b))⁻¹ ∈ R
      rw [inv_div, div_eq_mul_inv]
      exact R.mul_mem (hProdFilterIdentity b).1 h1.2.2.1
  have hS : ∀ b, A.σ b ^ c * A.integralIdentity_3 b ∈ R ∧ (A.σ b ^ c * A.integralIdentity_3 b)⁻¹ ∈ R ∧
      A.σ b ^ c * A.integralIdentity_3 b ≠ 0 := by
    intro b
    refine ⟨R.mul_mem (R.pow_mem (hσ b) c) (hL b).1, ?_, mul_ne_zero (pow_ne_zero _ (A.ne b)) (hL b).2.2⟩
    rw [mul_inv, ← inv_pow]
    exact R.mul_mem (R.pow_mem (hElimIdentity_2.2.2 b).1 c) (hL b).2.1
  have hN : 0 < A.N := by
    obtain ⟨b, -⟩ := hglue.1 ⊤ (fun _ => ValuationSubring.mem_top _)
    exact Fin.pos b
  have : Nonempty (Fin A.N) := ⟨⟨0, hN⟩⟩
  have hu : ∀ φ : MvPolynomialAevalCondition R, detIdentity (φ.inlIdentity (A.w ∘ A.o)) = 1 + detIdentity (U.p φ) := by
    intro φ
    rw [hRealEqTrue.proj]
    simp only [detIdentity, MvPolynomialAevalCondition.inlIdentity, Fin.sum_univ_succ, Function.comp_apply, A.one, valuationEqOne, norm_one, one_pow]
    rfl
  have hP : ∀ φ : MvPolynomialAevalCondition R, 1 ≤ 1 + detIdentity (U.p φ) := fun φ =>
    le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hY : ∀ φ : MvPolynomialAevalCondition R, 1 ≤ detIdentity (φ.inlIdentity y) := by
    intro φ
    have := Finset.single_le_sum (f := fun j => ‖φ.inlIdentity y j‖ ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ 1)
    unfold detIdentity
    simpa [MvPolynomialAevalCondition.inlIdentity, hy1, valuationEqOne] using this
  have hV : ∀ φ : MvPolynomialAevalCondition R, 0 < detIdentity (φ.inlIdentity fun b => A.σ b ^ c * A.integralIdentity_3 b) := by
    intro φ
    have := Finset.single_le_sum (f := fun b => ‖φ.inlIdentity (fun b => A.σ b ^ c * A.integralIdentity_3 b) b‖ ^ 2)
      (fun j _ => sq_nonneg _) (Finset.mem_univ ⟨0, hN⟩)
    refine lt_of_lt_of_le ?_ this
    have := valuationNeZero (hS ⟨0, hN⟩).1 (hS ⟨0, hN⟩).2.1 (hS ⟨0, hN⟩).2.2 φ
    simp only [MvPolynomialAevalCondition.inlIdentity]
    positivity
  obtain ⟨hGrowth, hGrowth_2, hGrowth_3⟩ : ∃ B : ℝ, 0 ≤ B ∧ ∀ (φ : MvPolynomialAevalCondition R) b,
      ‖φ.val (A.σ b)‖ ^ 2 ≤ B * (1 + detIdentity (U.p φ)) := by
    have := fun b => hRealEqTrue.normLeEval (Fin (n + 1)) (A.w ∘ A.o) (A.σ b) (fun i => hw _) (hσ b) (A.dom (A.s b)).1
    choose B hB using this
    refine ⟨∑ b, max (B b) 0, Finset.sum_nonneg fun _ _ => le_max_right _ _, fun φ b => ?_⟩
    have hP : 0 ≤ 1 + detIdentity (U.p φ) := by rw [← hu]; exact Finset.sum_nonneg fun _ _ => sq_nonneg _
    calc ‖φ.val (A.σ b)‖ ^ 2 ≤ B b * (1 + detIdentity (U.p φ)) := by rw [← hu]; exact hB b φ
      _ ≤ max (B b) 0 * (1 + detIdentity (U.p φ)) := mul_le_mul_of_nonneg_right (le_max_left _ _) hP
      _ ≤ _ := mul_le_mul_of_nonneg_right
          (Finset.single_le_sum (f := fun b => max (B b) 0) (fun  b _ => le_max_right (B b) 0)
            (Finset.mem_univ b)) hP
  have hexpImpl : ∀ φ : MvPolynomialAevalCondition R,
      Real.exp ((((m : ℝ) • A.expBound U c - (j : ℝ) • maxLeRange (MvPolynomialAevalCondition.inlIdentity y)) : MvPolynomialAevalCondition R → ℝ) φ) *
        (detIdentity (φ.inlIdentity y) ^ j * (1 + detIdentity (U.p φ)) ^ (c * m)) =
          detIdentity (φ.inlIdentity fun b => A.σ b ^ c * A.integralIdentity_3 b) ^ m := by
    intro φ
    have hP0 : 0 < 1 + detIdentity (U.p φ) := one_pos.trans_le (hP φ)
    have hY0Impl : 0 < detIdentity (φ.inlIdentity y) := lt_of_lt_of_le one_pos (hY φ)
    rw [← Real.exp_log (hV φ), ← Real.exp_log hY0Impl, ← Real.exp_log hP0, ← Real.exp_nat_mul,
      ← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]
    congr 1
    simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, GenIndexLocRedData.expBound, maxLeRange, SpaceMvPolynomialIsCoveringMapOnData.α]
    push_cast
    ring
  have hmainImpl : ∀ φ ∈ U.Ω, ‖h φ‖ ^ 2 * (detIdentity (φ.inlIdentity y) ^ j * (1 + detIdentity (U.p φ)) ^ (c * m)) ≤
      max C 0 * detIdentity (φ.inlIdentity fun b => A.σ b ^ c * A.integralIdentity_3 b) ^ m := by
    intro φ hφ
    rw [← hexpImpl φ, ← mul_assoc (max C 0)]
    exact mul_le_mul_of_nonneg_right ((hC φ hφ).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le))
      (mul_nonneg (pow_nonneg (zero_le_one.trans (hY φ)) _) (pow_nonneg (zero_le_one.trans (hP φ)) _))
  have hbound : ∀ φ ∈ U.Ω, ‖h φ‖ ^ 2 ≤ max C 0 * detIdentity (φ.inlIdentity fun b => A.σ b ^ c * A.integralIdentity_3 b) ^ m := by
    intro φ hφ
    calc ‖h φ‖ ^ 2 ≤ ‖h φ‖ ^ 2 * (detIdentity (φ.inlIdentity y) ^ j * (1 + detIdentity (U.p φ)) ^ (c * m)) :=
          le_mul_of_one_le_right (sq_nonneg _)
            (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (hY φ)) (one_le_pow₀ (hP φ)))
      _ ≤ _ := hmainImpl φ hφ
  have hPowEqBy_141 : U.MvPolynomialEvalCondition_3 h :=
    hCTotalDegree U (fun b φ => φ.val (A.σ b ^ c * A.integralIdentity_3 b)) h m (max C 0)
      (fun b => hRealEqTrue.detIdentityZeroLeOne _ (hS b).1) t2SpaceInProof_4 hbound
  have hAlgebraMapDistinct : ∃ φ ∈ U.Ω, h φ ≠ 0 := by
    obtain ⟨φ, hφ⟩ : ∃ φ, h φ ≠ 0 := by
      by_contra H
      push Not at H
      exact hNeInProof (funext H)
    exact ⟨φ, by_contra fun h' => hφ (hzeroImpl φ h'), hφ⟩
  obtain ⟨f, rEqZero, hf⟩ := hRealEqTrue.descendsImpl h hPowEqBy_141 hAlgebraMapDistinct
  refine ⟨f, rEqZero, fun O b hO a => ?_⟩
  have hdom := hf (Fin A.N) (fun b' => (A.σ b' ^ c * A.integralIdentity_3 b') ^ m) (y a ^ j * A.σ b ^ (c * m))
    (hGrowth ^ (c * m) * (max C 0 * (A.N : ℝ) ^ m))
    (fun b' => R.pow_mem (hS b').1 _) (R.mul_mem (R.pow_mem (hyR a) _) (R.pow_mem (hσ b) _)) (fun φ hφ => ?_)
  · obtain ⟨b', hi⟩ := hdom O (fun x => hO _ ((A.ring b).algebraMap_mem x))
    set v := O.valuation
    have supportedInProof : v (A.σ b) ^ (c * m) ≠ 0 := pow_ne_zero _ ((Valuation.ne_zero_iff _).2 (A.ne b))
    have hkeyImpl : v (A.σ b' ^ c * A.integralIdentity_3 b') ≤ v (A.σ b ^ c * A.integralIdentity_3 b) := by
      have ht := (O.valuation_le_one_iff _).2 (hO _ ((hglue.2 b').2.2.2 b).2.2)
      have heq : A.σ b' ^ c * A.integralIdentity_3 b' =
          (A.σ b' / A.σ b) ^ c * (A.integralIdentity_3 b' / A.integralIdentity_3 b) * (A.σ b ^ c * A.integralIdentity_3 b) := by
        have hL0Impl := (hL b).2.2
        have algebraMapInProof_146 : A.σ b ≠ 0 := A.ne b
        rw [div_pow]
        field_simp
      rw [heq, map_mul]
      exact mul_le_of_le_one_left' ht
    have h2 : v (A.σ b) ^ (c * m) * v (y a ^ j * f) ≤ v (A.σ b) ^ (c * m) * v (A.integralIdentity_3 b) ^ m := by
      calc _ = v (f * (y a ^ j * A.σ b ^ (c * m))) := by simp only [map_mul, map_pow]; ac_rfl
        _ ≤ _ := hi
        _ = v (A.σ b' ^ c * A.integralIdentity_3 b') ^ m := map_pow _ _ _
        _ ≤ v (A.σ b ^ c * A.integralIdentity_3 b) ^ m := pow_le_pow_left' hkeyImpl m
        _ = _ := by rw [map_mul, map_pow, mul_pow, ← pow_mul]
    calc _ = (v (A.σ b) ^ (c * m))⁻¹ * (v (A.σ b) ^ (c * m) * v (y a ^ j * f)) :=
          (inv_mul_cancel_left₀ supportedInProof _).symm
      _ ≤ (v (A.σ b) ^ (c * m))⁻¹ * (v (A.σ b) ^ (c * m) * v (A.integralIdentity_3 b) ^ m) := mul_le_mul' le_rfl h2
      _ = _ := inv_mul_cancel_left₀ supportedInProof _
  have hg : detIdentity (φ.inlIdentity fun b' => (A.σ b' ^ c * A.integralIdentity_3 b') ^ m) =
      ∑ b', (‖φ.val (A.σ b' ^ c * A.integralIdentity_3 b')‖ ^ 2) ^ m := by
    simp only [detIdentity, MvPolynomialAevalCondition.inlIdentity]
    exact Finset.sum_congr rfl fun b' _ => by rw [valuationEqUnder (hS b').1, norm_pow, ← pow_mul, ← pow_mul, mul_comm 2 m]
  have hyjImpl : ‖φ.val (y a)‖ ^ 2 ≤ detIdentity (φ.inlIdentity y) :=
    Finset.single_le_sum (f := fun i => ‖φ.inlIdentity y i‖ ^ 2) (fun i _ => sq_nonneg _) (Finset.mem_univ a)
  have hVs : detIdentity (φ.inlIdentity fun b => A.σ b ^ c * A.integralIdentity_3 b) ^ m ≤
      (A.N : ℝ) ^ m * ∑ b', (‖φ.val (A.σ b' ^ c * A.integralIdentity_3 b')‖ ^ 2) ^ m := by
    have := sumLeCard_19 (fun b' : Fin A.N => ‖φ.val (A.σ b' ^ c * A.integralIdentity_3 b')‖ ^ 2)
      (fun _ => sq_nonneg _) m
    simpa [detIdentity, MvPolynomialAevalCondition.inlIdentity] using this
  have hH0 : 0 ≤ ‖h φ‖ ^ 2 := sq_nonneg _
  rw [algebraMapInProof_2 (R.pow_mem (hyR a) _) (R.pow_mem (hσ b) _), valuationEqUnder (hyR a), valuationEqUnder (hσ b), hg]
  calc ‖h φ * (φ.val (y a) ^ j * φ.val (A.σ b) ^ (c * m))‖ ^ 2
      = ‖h φ‖ ^ 2 * ((‖φ.val (y a)‖ ^ 2) ^ j * (‖φ.val (A.σ b)‖ ^ 2) ^ (c * m)) := by
        simp only [norm_mul, norm_pow]; ring
    _ ≤ ‖h φ‖ ^ 2 * (detIdentity (φ.inlIdentity y) ^ j * (hGrowth * (1 + detIdentity (U.p φ))) ^ (c * m)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul (pow_le_pow_left₀ (sq_nonneg _) hyjImpl j)
          (pow_le_pow_left₀ (sq_nonneg _) (hGrowth_3 φ b) _) (pow_nonneg (sq_nonneg _) _)
          (pow_nonneg (zero_le_one.trans (hY φ)) _)) hH0
    _ = hGrowth ^ (c * m) * (‖h φ‖ ^ 2 * (detIdentity (φ.inlIdentity y) ^ j * (1 + detIdentity (U.p φ)) ^ (c * m))) := by
        rw [mul_pow]; ring
    _ ≤ hGrowth ^ (c * m) * (max C 0 * detIdentity (φ.inlIdentity fun b => A.σ b ^ c * A.integralIdentity_3 b) ^ m) :=
        mul_le_mul_of_nonneg_left (hmainImpl φ hφ) (pow_nonneg hGrowth_2 _)
    _ ≤ hGrowth ^ (c * m) * (max C 0 * ((A.N : ℝ) ^ m * ∑ b', (‖φ.val (A.σ b' ^ c * A.integralIdentity_3 b')‖ ^ 2) ^ m)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hVs (le_max_right _ _)) (pow_nonneg hGrowth_2 _)
    _ = _ := by ring

end Arithmetic.MilnorWood.TupleHeightInequality
