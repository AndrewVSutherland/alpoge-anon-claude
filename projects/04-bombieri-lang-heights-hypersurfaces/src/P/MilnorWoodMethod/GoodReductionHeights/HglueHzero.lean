import P.MilnorWoodMethod.GoodReductionHeights.Target
import P.MilnorWoodMethod.GoodReductionHeights.SystemValuation

noncomputable section

open Metric Set

namespace Arithmetic.MilnorWood.Cone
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
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp only [pow_zero, one_mul, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    exact_mod_cast Fintype.card_pos
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_lt hm
  rw [zero_add]
  have h1 := pow_sum_le_card_mul_sum_pow (s := Finset.univ) (fun i _ => hx i) j
  rw [Finset.card_univ] at h1
  refine h1.trans (mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun i _ => pow_nonneg (hx i) _))
  exact pow_le_pow_right₀ (by exact_mod_cast Fintype.card_pos) (Nat.le_succ j)

private lemma detIdentityIdentity_8 {ι κ : Type} [Fintype ι] [Fintype κ] (a : ι → ℂ) (b : κ → ℂ) :
    detIdentity (fun p : ι × κ => a p.1 * b p.2) = detIdentity a * detIdentity b := by
  simp only [detIdentity, Fintype.sum_prod_type, norm_mul, mul_pow, Finset.sum_mul_sum]

private lemma detIdentityIdentity_36 {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ] (a : ι → ℂ) (b : κ → ℂ)
    (d : μ → ℂ) : detIdentity (fun p : ι × κ × μ => a p.1 * (b p.2.1 * d p.2.2)) = detIdentity a * (detIdentity b * detIdentity d) := by
  have h := detIdentityIdentity_8 a (fun q : κ × μ => b q.1 * d q.2)
  rw [detIdentityIdentity_8 b d] at h
  exact h

private lemma expEqPow_14 {V X₀ X₁ X₄ Q : ℝ} (hV : 0 < V) (h₀ : 0 < X₀) (h₁ : 0 < X₁) (h₄ : 0 < X₄)
    (hQ : 0 < Q) (c M j e r : ℕ) :
    Real.exp ((M : ℝ) * (Real.log V - c * Real.log Q) - j * (Real.log X₀ - Real.log X₁) - e * Real.log X₄ +
      r * Real.log (1 + X₄)) * (X₀ ^ j * X₄ ^ e * Q ^ (c * M)) = V ^ M * X₁ ^ j * (1 + X₄) ^ r := by
  have depCondition_6 : 0 < 1 + X₄ := by linarith
  have key : (M : ℝ) * (Real.log V - c * Real.log Q) - j * (Real.log X₀ - Real.log X₁) - e * Real.log X₄ +
      r * Real.log (1 + X₄) =
        Real.log (V ^ M * X₁ ^ j * (1 + X₄) ^ r) - Real.log (X₀ ^ j * X₄ ^ e * Q ^ (c * M)) := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity)]
    simp only [Real.log_pow]
    push_cast
    ring
  rw [key, Real.exp_sub, Real.exp_log (by positivity), Real.exp_log (by positivity)]
  exact div_mul_cancel₀ _ (by positivity)

section Values
variable {k K : Type} [Field k] [Field K] [Algebra k K] [Algebra k ℂ] {R : Subalgebra k K}

private lemma detIdentityPos_2 {ι : Type} [Fintype ι] (g : ι → K) (i : ι) (hg : g i ∈ R) (hi : (g i)⁻¹ ∈ R)
    (hNeInProof : g i ≠ 0) (φ : MvPolynomialAevalCondition R) : 0 < detIdentity (φ.inlIdentity g) := by
  have h1 := Finset.single_le_sum (f := fun j => ‖φ.inlIdentity g j‖ ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)
  refine lt_of_lt_of_le ?_ h1
  have := valuationNeZero hg hi hNeInProof φ
  simp only [MvPolynomialAevalCondition.inlIdentity]
  positivity

private lemma normLeDetIdentity_15 {ι : Type} [Fintype ι] (g : ι → K) (i : ι) (φ : MvPolynomialAevalCondition R) :
    ‖φ.val (g i)‖ ^ 2 ≤ detIdentity (φ.inlIdentity g) :=
  Finset.single_le_sum (f := fun j => ‖φ.inlIdentity g j‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)

end Values

theorem hglueHzero : SystemConditionCondition_3 := by
  intro _ _ k K _ _ _ _ n c P A a natDegreeEqQ R U elimSym_2 hglue hIdealIdentity_4 _ hElimIdentity_2 hLogLeR hRealEqTrue _ M j e r hex
  obtain ⟨h, ⟨t2SpaceInProof_4, hzeroImpl, C, hC⟩, hNeInProof⟩ := hex
  have hw : ∀ i, A.w i ∈ R := hElimIdentity_2.1
  have hσ : ∀ b, A.σ b ∈ R := fun b => hw _
  have hring : ∀ b, A.ring b ≤ R := fun b => Algebra.adjoin_le (by
    rintro _ ⟨i, rfl⟩
    show A.w i / A.σ b ∈ R
    rw [div_eq_mul_inv]
    exact R.mul_mem (hw i) (hElimIdentity_2.2.2 b).1)
  have hz : ∀ b i, A.z b i ∈ R := fun b i => hring b ((A.chartImpl b).2.mem i).1
  have hProdFilterIdentity : ∀ b, divNatInProof (a b) (A.z b) ∈ R ∧ (divNatInProof (a b) (A.z b))⁻¹ ∈ R := by
    intro b
    refine ⟨R.prod_mem fun i _ => hz b i, ?_⟩
    rw [divNatInProof, ← Finset.prod_inv_distrib]
    exact R.prod_mem fun i _ => (hElimIdentity_2.2.2 b).2.2.2 i
  have hL : ∀ b, integralIdentity_3 A a b ∈ R ∧ (integralIdentity_3 A a b)⁻¹ ∈ R := by
    intro b
    have h1 := hElimIdentity_2.2.2 b
    refine ⟨?_, ?_⟩
    · show A.integralIdentity b / divNatInProof (a b) (A.z b) ∈ R
      rw [div_eq_mul_inv]
      exact R.mul_mem h1.2.1 (hProdFilterIdentity b).2
    · show (A.integralIdentity b / divNatInProof (a b) (A.z b))⁻¹ ∈ R
      rw [inv_div, div_eq_mul_inv]
      exact R.mul_mem (hProdFilterIdentity b).1 h1.2.2.1
  set V : Fin A.N → K := fun b => A.σ b ^ c * integralIdentity_3 A a b with hVdef
  have hS : ∀ b, V b ∈ R ∧ (V b)⁻¹ ∈ R ∧ V b ≠ 0 := by
    intro b
    refine ⟨R.mul_mem (R.pow_mem (hσ b) c) (hL b).1, ?_, mul_ne_zero (pow_ne_zero _ (A.ne b)) (hIdealIdentity_4 b).1⟩
    show (A.σ b ^ c * integralIdentity_3 A a b)⁻¹ ∈ R
    rw [mul_inv, ← inv_pow]
    exact R.mul_mem (R.pow_mem (hElimIdentity_2.2.2 b).1 c) (hL b).2
  set W : Fin (P.len + 1) → K := Fin.cons 1 (P.w 4) with hWdef
  have extInProof_6 : ∀ p, W p ∈ R := by
    intro p
    rcases Fin.eq_zero_or_eq_succ p with rfl | ⟨p, rfl⟩
    · simp [W]
    · simpa [W] using (hLogLeR 4 p).1
  obtain ⟨b₀, -⟩ := hglue.1 ⊤ (fun _ => ValuationSubring.mem_top _)
  have hN : Nonempty (Fin A.N) := ⟨b₀⟩
  have hlen : Nonempty (Fin P.len) := ⟨natDegreeEqQ b₀ 0⟩
  have hu : ∀ φ : MvPolynomialAevalCondition R, detIdentity (φ.inlIdentity (A.w ∘ A.o)) = 1 + detIdentity (U.p φ) := by
    intro φ
    rw [hRealEqTrue.proj]
    simp only [detIdentity, MvPolynomialAevalCondition.inlIdentity, Fin.sum_univ_succ, Function.comp_apply, A.one, valuationEqOne, norm_one, one_pow]
    rfl
  have hP : ∀ φ : MvPolynomialAevalCondition R, 0 < 1 + detIdentity (U.p φ) := fun φ =>
    add_pos_of_pos_of_nonneg one_pos (detIdentityNonneg_2 _)
  have hW : ∀ φ : MvPolynomialAevalCondition R, detIdentity (φ.inlIdentity W) = 1 + detIdentity (φ.inlIdentity (P.w 4)) := by
    intro φ
    simp only [detIdentity, MvPolynomialAevalCondition.inlIdentity, W, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, valuationEqOne, norm_one, one_pow]
  have hV : ∀ φ : MvPolynomialAevalCondition R, 0 < detIdentity (φ.inlIdentity V) := fun φ => detIdentityPos_2 V b₀ (hS b₀).1 (hS b₀).2.1 (hS b₀).2.2 φ
  have hpos : ∀ i (φ : MvPolynomialAevalCondition R), 0 < detIdentity (φ.inlIdentity (P.w i)) := fun i φ =>
    detIdentityPos_2 _ (natDegreeEqQ b₀ i) (hLogLeR i _).1 (hLogLeR i _).2 ((elimSym_2 b₀).1 i).1 φ
  obtain ⟨hGrowth, hGrowth_2, hGrowth_3⟩ : ∃ B : ℝ, 0 ≤ B ∧ ∀ (φ : MvPolynomialAevalCondition R) b,
      ‖φ.val (A.σ b)‖ ^ 2 ≤ B * (1 + detIdentity (U.p φ)) := by
    have := fun b => hRealEqTrue.normLeEval (Fin (n + 1)) (A.w ∘ A.o) (A.σ b) (fun i => hw _) (hσ b) (A.dom (A.s b)).1
    choose B hB using this
    refine ⟨∑ b, max (B b) 0, Finset.sum_nonneg fun _ _ => le_max_right _ _, fun φ b => ?_⟩
    have hP0 := (hP φ).le
    calc ‖φ.val (A.σ b)‖ ^ 2 ≤ B b * (1 + detIdentity (U.p φ)) := by rw [← hu]; exact hB b φ
      _ ≤ max (B b) 0 * (1 + detIdentity (U.p φ)) := mul_le_mul_of_nonneg_right (le_max_left _ _) hP0
      _ ≤ _ := mul_le_mul_of_nonneg_right
          (Finset.single_le_sum (f := fun b => max (B b) 0) (fun  b _ => le_max_right (B b) 0)
            (Finset.mem_univ b)) hP0
  have hexpImpl : ∀ φ : MvPolynomialAevalCondition R, Real.exp (target A P a U c M j e r φ) *
      (detIdentity (φ.inlIdentity (P.w 0)) ^ j * detIdentity (φ.inlIdentity (P.w 4)) ^ e * (1 + detIdentity (U.p φ)) ^ (c * M)) =
        detIdentity (φ.inlIdentity V) ^ M * detIdentity (φ.inlIdentity (P.w 1)) ^ j * (1 + detIdentity (φ.inlIdentity (P.w 4))) ^ r := by
    intro φ
    have := expEqPow_14 (hV φ) (hpos 0 φ) (hpos 1 φ) (hpos 4 φ) (hP φ) c M j e r
    simp only [target, fieldEquivMatrixCondition, FilterCondition_2.vEqAlgebraicIndependent, FilterCondition_2.factorialBound, SpaceMvPolynomialIsCoveringMapOnData.α, Pi.add_apply, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul] at this ⊢
    exact this
  have hmainImpl : ∀ φ ∈ U.Ω, ‖h φ‖ ^ 2 *
      (detIdentity (φ.inlIdentity (P.w 0)) ^ j * detIdentity (φ.inlIdentity (P.w 4)) ^ e * (1 + detIdentity (U.p φ)) ^ (c * M)) ≤
        max C 0 * (detIdentity (φ.inlIdentity V) ^ M * detIdentity (φ.inlIdentity (P.w 1)) ^ j * (1 + detIdentity (φ.inlIdentity (P.w 4))) ^ r) := by
    intro φ hφ
    rw [← hexpImpl φ, ← mul_assoc (max C 0)]
    refine mul_le_mul_of_nonneg_right ((hC φ hφ).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)) ?_
    exact mul_nonneg (mul_nonneg (pow_nonneg (hpos 0 φ).le _) (pow_nonneg (hpos 4 φ).le _))
      (pow_nonneg (hP φ).le _)
  set u : K := P.w 0 (natDegreeEqQ b₀ 0) ^ j * P.w 4 (natDegreeEqQ b₀ 4) ^ e with hudef
  have hSpecEqFromSpec : u ∈ R := R.mul_mem (R.pow_mem (hLogLeR 0 _).1 _) (R.pow_mem (hLogLeR 4 _).1 _)
  have hByIdentity_365 : u⁻¹ ∈ R := by
    rw [hudef, mul_inv, ← inv_pow, ← inv_pow]
    exact R.mul_mem (R.pow_mem (hLogLeR 0 _).2 _) (R.pow_mem (hLogLeR 4 _).2 _)
  have hu0 : u ≠ 0 := mul_ne_zero (pow_ne_zero _ ((elimSym_2 b₀).1 0).1) (pow_ne_zero _ ((elimSym_2 b₀).1 4).1)
  set G : Fin A.N ⊕ Fin P.len ⊕ Fin (P.len + 1) ⊕ Unit → K :=
    Sum.elim V (Sum.elim (P.w 1) (Sum.elim W fun _ => u⁻¹)) with hGdef
  have emptyInProof_10 : ∀ i, G i ∈ R := by
    rintro (b | p | p | -)
    · exact (hS b).1
    · exact (hLogLeR 1 p).1
    · exact extInProof_6 p
    · exact hByIdentity_365
  have hRangeEqBy_4 : ∀ φ : MvPolynomialAevalCondition R, detIdentity (fun i => φ.val (G i)) =
      detIdentity (φ.inlIdentity V) + (detIdentity (φ.inlIdentity (P.w 1)) + (detIdentity (φ.inlIdentity W) + ‖φ.val u⁻¹‖ ^ 2)) := by
    intro φ
    simp only [detIdentity, Fintype.sum_sum_type, G, Sum.elim_inl, Sum.elim_inr, Finset.univ_unique,
      Finset.sum_singleton, MvPolynomialAevalCondition.inlIdentity]
  have hPowEqBy_141 : U.MvPolynomialEvalCondition_3 h := by
    refine hCTotalDegree U (fun i φ => φ.val (G i)) h (M + j + r + 1) (max C 0)
      (fun i => hRealEqTrue.detIdentityZeroLeOne _ (emptyInProof_10 i)) t2SpaceInProof_4 (fun φ hφ => ?_)
    set S := detIdentity (fun i => φ.val (G i))
    have hS0 : 0 ≤ S := detIdentityNonneg_2 _
    have hn1 := detIdentityNonneg_2 (φ.inlIdentity V)
    have hn2 := detIdentityNonneg_2 (φ.inlIdentity (P.w 1))
    have hn3 := detIdentityNonneg_2 (φ.inlIdentity W)
    have hLeTransIdentity : 0 ≤ ‖φ.val u⁻¹‖ ^ 2 := sq_nonneg _
    have hsum := hRangeEqBy_4 φ
    have hadmissible : detIdentity (φ.inlIdentity V) ≤ S := by linarith
    have hMatrixEqLeRfl : detIdentity (φ.inlIdentity (P.w 1)) ≤ S := by linarith
    have hBallMembership_2 : 1 + detIdentity (φ.inlIdentity (P.w 4)) ≤ S := by rw [← hW φ]; linarith
    have hiS : ‖φ.val u⁻¹‖ ^ 2 ≤ S := by linarith
    have hIdealGtElim : ‖φ.val u‖ ^ 2 * ‖φ.val u⁻¹‖ ^ 2 = 1 := by
      rw [← mul_pow, ← norm_mul, ← algebraMapInProof_2 hSpecEqFromSpec hByIdentity_365, mul_inv_cancel₀ hu0, valuationEqOne, norm_one, one_pow]
    have logHeightInProof_13 : ‖h φ‖ ^ 2 * ‖φ.val u‖ ^ 2 ≤
        max C 0 * (detIdentity (φ.inlIdentity V) ^ M * detIdentity (φ.inlIdentity (P.w 1)) ^ j * (1 + detIdentity (φ.inlIdentity (P.w 4))) ^ r) := by
      refine le_trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)) (hmainImpl φ hφ)
      have hvalImpl : ‖φ.val u‖ ^ 2 = (‖φ.val (P.w 0 (natDegreeEqQ b₀ 0))‖ ^ 2) ^ j * (‖φ.val (P.w 4 (natDegreeEqQ b₀ 4))‖ ^ 2) ^ e := by
        rw [hudef, algebraMapInProof_2 (R.pow_mem (hLogLeR 0 _).1 _) (R.pow_mem (hLogLeR 4 _).1 _), valuationEqUnder (hLogLeR 0 _).1,
          valuationEqUnder (hLogLeR 4 _).1, norm_mul, norm_pow, norm_pow]
        ring
      rw [hvalImpl]
      calc (‖φ.val (P.w 0 (natDegreeEqQ b₀ 0))‖ ^ 2) ^ j * (‖φ.val (P.w 4 (natDegreeEqQ b₀ 4))‖ ^ 2) ^ e
          ≤ detIdentity (φ.inlIdentity (P.w 0)) ^ j * detIdentity (φ.inlIdentity (P.w 4)) ^ e :=
            mul_le_mul (pow_le_pow_left₀ (sq_nonneg _) (normLeDetIdentity_15 _ _ φ) _)
              (pow_le_pow_left₀ (sq_nonneg _) (normLeDetIdentity_15 _ _ φ) _) (pow_nonneg (sq_nonneg _) _)
              (pow_nonneg (hpos 0 φ).le _)
        _ ≤ _ := le_mul_of_one_le_right (mul_nonneg (pow_nonneg (hpos 0 φ).le _) (pow_nonneg (hpos 4 φ).le _))
            (one_le_pow₀ (le_add_of_nonneg_right (detIdentityNonneg_2 _)))
    calc ‖h φ‖ ^ 2 = ‖h φ‖ ^ 2 * ‖φ.val u‖ ^ 2 * ‖φ.val u⁻¹‖ ^ 2 := by rw [mul_assoc, hIdealGtElim, mul_one]
      _ ≤ max C 0 * (detIdentity (φ.inlIdentity V) ^ M * detIdentity (φ.inlIdentity (P.w 1)) ^ j * (1 + detIdentity (φ.inlIdentity (P.w 4))) ^ r) *
          ‖φ.val u⁻¹‖ ^ 2 := mul_le_mul_of_nonneg_right logHeightInProof_13 hLeTransIdentity
      _ ≤ max C 0 * (S ^ M * S ^ j * S ^ r) * S := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul
            (pow_le_pow_left₀ hn1 hadmissible _) (pow_le_pow_left₀ hn2 hMatrixEqLeRfl _) (pow_nonneg hn2 _) (pow_nonneg hS0 _))
            (pow_le_pow_left₀ (by linarith [detIdentityNonneg_2 (φ.inlIdentity          (P.w 4))]) hBallMembership_2 _)
            (pow_nonneg (by linarith [detIdentityNonneg_2 (φ.inlIdentity (P.w           4))]) _)
            (mul_nonneg (pow_nonneg hS0 _) (pow_nonneg hS0 _))) (le_max_right _ _)) hiS hLeTransIdentity
            (mul_nonneg (le_max_right _ _) (by positivity))
      _ = max C 0 * S ^ (M + j + r + 1) := by ring
  have hAlgebraMapDistinct : ∃ φ ∈ U.Ω, h φ ≠ 0 := by
    obtain ⟨φ, hφ⟩ : ∃ φ, h φ ≠ 0 := by
      by_contra H
      push Not at H
      exact hNeInProof (funext H)
    exact ⟨φ, by_contra fun h' => hφ (hzeroImpl φ h'), hφ⟩
  obtain ⟨f, rEqZero, hf⟩ := hRealEqTrue.descendsImpl h hPowEqBy_141 hAlgebraMapDistinct
  refine ⟨f, rEqZero, fun O b hO B hB frameInProof_8 l p => ?_⟩
  have hdom := hf (Fin A.N × Fin P.len × Fin (P.len + 1))
    (fun q => V q.1 ^ M * (P.w 1 q.2.1 ^ j * W q.2.2 ^ r)) (P.w 0 l ^ j * P.w 4 p ^ e * A.σ b ^ (c * M))
    (hGrowth ^ (c * M) * (max C 0 * (((Fintype.card (Fin A.N) : ℝ) ^ M) * (((Fintype.card (Fin P.len) : ℝ) ^ j) *
      ((Fintype.card (Fin (P.len + 1)) : ℝ) ^ r)))))
    (fun q => R.mul_mem (R.pow_mem (hS q.1).1 _) (R.mul_mem (R.pow_mem (hLogLeR 1 _).1 _) (R.pow_mem (extInProof_6 _) _)))
    (R.mul_mem (R.mul_mem (R.pow_mem (hLogLeR 0 l).1 _) (R.pow_mem (hLogLeR 4 p).1 _)) (R.pow_mem (hσ b) _))
    (fun φ hφ => ?_)
  · obtain ⟨⟨b', l', p'⟩, hi⟩ := hdom O (fun x => hO _ ((A.ring b).algebraMap_mem x))
    refine ⟨l', ?_⟩
    set v := O.valuation
    have supportedInProof : v (A.σ b) ^ (c * M) ≠ 0 := pow_ne_zero _ ((Valuation.ne_zero_iff _).2 (A.ne b))
    have hkeyImpl : v (V b') ≤ v (V b) := by
      have ht := (O.valuation_le_one_iff _).2 (hO _ ((hIdealIdentity_4 b').2 b))
      have heq : V b' = (A.σ b' / A.σ b) ^ c * (integralIdentity_3 A a b' / integralIdentity_3 A a b) * V b := by
        have hL0Impl := (hIdealIdentity_4 b).1
        have algebraMapInProof_146 : A.σ b ≠ 0 := A.ne b
        simp only [V, div_pow]
        field_simp
      rw [heq, map_mul]
      exact mul_le_of_le_one_left' ht
    have hAlgebraMapCoeff : v (W p') ≤ B := by
      rcases Fin.eq_zero_or_eq_succ p' with rfl | ⟨p'', rfl⟩
      · simpa [W] using hB
      · simpa [W] using frameInProof_8 p''
    have h2 : v (A.σ b) ^ (c * M) * v (P.w 0 l ^ j * P.w 4 p ^ e * f) ≤
        v (A.σ b) ^ (c * M) * (v (P.w 1 l') ^ j * B ^ r * v (integralIdentity_3 A a b) ^ M) := by
      calc _ = v (f * (P.w 0 l ^ j * P.w 4 p ^ e * A.σ b ^ (c * M))) := by
            simp only [map_mul, map_pow]; ac_rfl
        _ ≤ _ := hi
        _ = v (V b') ^ M * (v (P.w 1 l') ^ j * v (W p') ^ r) := by simp only [map_mul, map_pow]
        _ ≤ v (V b) ^ M * (v (P.w 1 l') ^ j * B ^ r) :=
            mul_le_mul' (pow_le_pow_left' hkeyImpl M) (mul_le_mul' le_rfl (pow_le_pow_left' hAlgebraMapCoeff r))
        _ = _ := by
            simp only [V, map_mul, map_pow]
            rw [mul_pow, ← pow_mul, mul_comm c M]
            simp only [mul_comm, mul_left_comm, mul_assoc]
    calc _ = (v (A.σ b) ^ (c * M))⁻¹ * (v (A.σ b) ^ (c * M) * v (P.w 0 l ^ j * P.w 4 p ^ e * f)) :=
          (inv_mul_cancel_left₀ supportedInProof _).symm
      _ ≤ (v (A.σ b) ^ (c * M))⁻¹ * (v (A.σ b) ^ (c * M) * (v (P.w 1 l') ^ j * B ^ r * v (integralIdentity_3 A a b) ^ M)) :=
          mul_le_mul' le_rfl h2
      _ = _ := inv_mul_cancel_left₀ supportedInProof _
  have hg : detIdentity (φ.inlIdentity fun q : Fin A.N × Fin P.len × Fin (P.len + 1) => V q.1 ^ M * (P.w 1 q.2.1 ^ j * W q.2.2 ^ r)) =
      (∑ b, (‖φ.val (V b)‖ ^ 2) ^ M) * ((∑ l, (‖φ.val (P.w 1 l)‖ ^ 2) ^ j) * ∑ p, (‖φ.val (W p)‖ ^ 2) ^ r) := by
    have ev : (φ.inlIdentity fun q : Fin A.N × Fin P.len × Fin (P.len + 1) => V q.1 ^ M * (P.w 1 q.2.1 ^ j * W q.2.2 ^ r)) =
        fun q => φ.val (V q.1) ^ M * (φ.val (P.w 1 q.2.1) ^ j * φ.val (W q.2.2) ^ r) := by
      funext q
      simp only [MvPolynomialAevalCondition.inlIdentity]
      rw [algebraMapInProof_2 (R.pow_mem (hS q.1).1 _) (R.mul_mem (R.pow_mem (hLogLeR 1 _).1 _) (R.pow_mem (extInProof_6 _) _)),
        algebraMapInProof_2 (R.pow_mem (hLogLeR 1 _).1 _) (R.pow_mem (extInProof_6 _) _), valuationEqUnder (hS q.1).1, valuationEqUnder (hLogLeR 1 _).1,
        valuationEqUnder (extInProof_6 _)]
    rw [ev, detIdentityIdentity_36 (fun b => φ.val (V b) ^ M) (fun l => φ.val (P.w 1 l) ^ j) (fun p => φ.val (W p) ^ r)]
    simp only [detIdentity, norm_pow]
    congr 1
    · exact Finset.sum_congr rfl fun _ _ => by ring
    · congr 1 <;> exact Finset.sum_congr rfl fun _ _ => by ring
  have hV1 := sumLeCard_19 (fun b : Fin A.N => ‖φ.val (V b)‖ ^ 2) (fun _ => sq_nonneg _) M
  have hW1Impl := sumLeCard_19 (fun l : Fin P.len => ‖φ.val (P.w 1 l)‖ ^ 2) (fun _ => sq_nonneg _) j
  have hMulIdentity_14 := sumLeCard_19 (fun p : Fin (P.len + 1) => ‖φ.val (W p)‖ ^ 2) (fun _ => sq_nonneg _) r
  have eVImpl : detIdentity (φ.inlIdentity V) = ∑ b, ‖φ.val (V b)‖ ^ 2 := rfl
  have e1 : detIdentity (φ.inlIdentity (P.w 1)) = ∑ l, ‖φ.val (P.w 1 l)‖ ^ 2 := rfl
  have eW : 1 + detIdentity (φ.inlIdentity (P.w 4)) = ∑ p, ‖φ.val (W p)‖ ^ 2 := (hW φ).symm
  have hH0 : 0 ≤ ‖h φ‖ ^ 2 := sq_nonneg _
  have hs : ‖h φ * φ.val (P.w 0 l ^ j * P.w 4 p ^ e * A.σ b ^ (c * M))‖ ^ 2 =
      ‖h φ‖ ^ 2 * ((‖φ.val (P.w 0 l)‖ ^ 2) ^ j * (‖φ.val (P.w 4 p)‖ ^ 2) ^ e * (‖φ.val (A.σ b)‖ ^ 2) ^ (c * M)) := by
    rw [algebraMapInProof_2 (R.mul_mem (R.pow_mem (hLogLeR 0 l).1 _) (R.pow_mem (hLogLeR 4 p).1 _)) (R.pow_mem (hσ b) _),
      algebraMapInProof_2 (R.pow_mem (hLogLeR 0 l).1 _) (R.pow_mem (hLogLeR 4 p).1 _), valuationEqUnder (hLogLeR 0 l).1, valuationEqUnder (hLogLeR 4 p).1,
      valuationEqUnder (hσ b)]
    simp only [norm_mul, norm_pow]
    ring
  rw [hs, hg]
  have hn0Impl := (hpos 0 φ).le
  have hLeTransIdentity := (hpos 4 φ).le
  calc ‖h φ‖ ^ 2 * ((‖φ.val (P.w 0 l)‖ ^ 2) ^ j * (‖φ.val (P.w 4 p)‖ ^ 2) ^ e * (‖φ.val (A.σ b)‖ ^ 2) ^ (c * M))
      ≤ ‖h φ‖ ^ 2 * (detIdentity (φ.inlIdentity (P.w 0)) ^ j * detIdentity (φ.inlIdentity (P.w 4)) ^ e * (hGrowth * (1 + detIdentity (U.p φ))) ^ (c * M)) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul
          (pow_le_pow_left₀ (sq_nonneg _) (normLeDetIdentity_15 _ _ φ) _)
          (pow_le_pow_left₀ (sq_nonneg _) (normLeDetIdentity_15 _ _ φ) _) (pow_nonneg (sq_nonneg _) _)
          (pow_nonneg hn0Impl _)) (pow_le_pow_left₀ (sq_nonneg _) (hGrowth_3 φ b) _) (pow_nonneg (sq_nonneg _) _)
          (mul_nonneg (pow_nonneg hn0Impl _) (pow_nonneg hLeTransIdentity _))) hH0
    _ = hGrowth ^ (c * M) * (‖h φ‖ ^ 2 *
          (detIdentity (φ.inlIdentity (P.w 0)) ^ j * detIdentity (φ.inlIdentity (P.w 4)) ^ e * (1 + detIdentity (U.p φ)) ^ (c * M))) := by
        rw [mul_pow]; ring
    _ ≤ hGrowth ^ (c * M) * (max C 0 *
          (detIdentity (φ.inlIdentity V) ^ M * detIdentity (φ.inlIdentity (P.w 1)) ^ j * (1 + detIdentity (φ.inlIdentity (P.w 4))) ^ r)) :=
        mul_le_mul_of_nonneg_left (hmainImpl φ hφ) (pow_nonneg hGrowth_2 _)
    _ ≤ hGrowth ^ (c * M) * (max C 0 * (((Fintype.card (Fin A.N) : ℝ) ^ M * ∑ b, (‖φ.val (V b)‖ ^ 2) ^ M) *
          ((Fintype.card (Fin P.len) : ℝ) ^ j * ∑ l, (‖φ.val (P.w 1 l)‖ ^ 2) ^ j) *
          ((Fintype.card (Fin (P.len + 1)) : ℝ) ^ r * ∑ p, (‖φ.val (W p)‖ ^ 2) ^ r))) := by
        rw [eVImpl, e1, eW]
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (le_max_right _ _)) (pow_nonneg hGrowth_2 _)
        have hA : 0 ≤ ∑ b, ‖φ.val (V b)‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
        have hB' : 0 ≤ ∑ l, ‖φ.val (P.w 1 l)‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
        have hC' : 0 ≤ ∑ p, ‖φ.val (W p)‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
        exact mul_le_mul (mul_le_mul hV1 hW1Impl (pow_nonneg hB' _) (le_trans (pow_nonneg hA _) hV1)) hMulIdentity_14
          (pow_nonneg hC' _) (mul_nonneg (le_trans (pow_nonneg hA _) hV1) (le_trans (pow_nonneg hB' _) hW1Impl))
    _ = _ := by ring

end Arithmetic.MilnorWood.Cone
