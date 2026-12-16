import P.MilnorWoodMethod.TowerVolumeBounds.OrderOneCentersIsolated

noncomputable section

open Filter Topology

namespace Arithmetic.MilnorWood.Core.TopologicalSpaceCondition_3.DifferentiableApplyDifferentiableTheory

open Hyperbolic (Space detIdentity)

variable {X : Type} [TopologicalSpace X] {n : ℕ} {U : SpaceMvPolynomialIsCoveringMapOnData X n}

omit [TopologicalSpace X] in
private lemma valueNonneg_56 (x : X) : 0 ≤ U.α x := by
  unfold SpaceMvPolynomialIsCoveringMapOnData.α
  apply Real.log_nonneg
  have : 0 ≤ detIdentity (U.p x) := Finset.sum_nonneg fun i _ => sq_nonneg _
  linarith

theorem differentiableOnConstMem (φ : X → ℝ) : (fun _ => (0 : ℂ)) ∈ U.isBoundedAtImInftyGtModularForm φ :=
  ⟨fun _ _ _ => differentiableOn_const 0, fun _ _ => rfl, 0, fun x _ => by simp⟩

theorem addMembership_17 {φ : X → ℝ} {f g : X → ℂ} (hf : f ∈ U.isBoundedAtImInftyGtModularForm φ) (hg : g ∈ U.isBoundedAtImInftyGtModularForm φ) :
    (fun z => f z + g z) ∈ U.isBoundedAtImInftyGtModularForm φ := by
  obtain ⟨hfh, rEqZero, C₁, hC₁⟩ := hf
  obtain ⟨hgh, hg0, C₂, hC₂⟩ := hg
  refine ⟨fun O σ h => (hfh O σ h).add (hgh O σ h), fun x hx => by simp [rEqZero x hx, hg0 x hx],
    2 * C₁ + 2 * C₂, fun x hx => ?_⟩
  have h1 := hC₁ x hx
  have h2 := hC₂ x hx
  have h3 : ‖f x + g x‖ ^ 2 ≤ (‖f x‖ + ‖g x‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2
  nlinarith [sq_nonneg (‖f x‖ - ‖g x‖)]

theorem mulMembership_30 {φ : X → ℝ} (a : ℂ) {f : X → ℂ} (hf : f ∈ U.isBoundedAtImInftyGtModularForm φ) : (fun z => a * f z) ∈ U.isBoundedAtImInftyGtModularForm φ := by
  obtain ⟨hfh, rEqZero, C, hC⟩ := hf
  refine ⟨fun O σ h => (hfh O σ h).const_mul a, fun x hx => by simp [rEqZero x hx], ‖a‖ ^ 2 * C, fun x hx => ?_⟩
  rw [norm_mul, mul_pow, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hC x hx) (sq_nonneg _)

private lemma expNonneg_14 {φ : X → ℝ} {f : X → ℂ} (hf : f ∈ U.isBoundedAtImInftyGtModularForm φ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ U.Ω, ‖f x‖ ^ 2 ≤ C * Real.exp (φ x) := by
  obtain ⟨-, -, C, hC⟩ := hf
  exact ⟨max C 0, le_max_right _ _, fun x hx =>
    (hC x hx).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)⟩

theorem fMembership_8 {a b : ℕ} (hab : a ≤ b) : U.isBoundedAtImInftyGtModularForm ((a : ℝ) • U.α) ⊆ U.isBoundedAtImInftyGtModularForm ((b : ℝ) • U.α) := by
  intro f hf
  obtain ⟨C, hC0Impl, hC⟩ := expNonneg_14 hf
  refine ⟨hf.1, hf.2.1, C, fun x hx => (hC x hx).trans (mul_le_mul_of_nonneg_left ?_ hC0Impl)⟩
  simp only [Pi.smul_apply, smul_eq_mul]
  exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (by exact_mod_cast hab) (valueNonneg_56 x))

theorem mulMemAdd_8 {a b : ℕ} {f g : X → ℂ} (hf : f ∈ U.isBoundedAtImInftyGtModularForm ((a : ℝ) • U.α)) (hg : g ∈ U.isBoundedAtImInftyGtModularForm ((b : ℝ) • U.α)) :
    (fun z => f z * g z) ∈ U.isBoundedAtImInftyGtModularForm (((a + b : ℕ) : ℝ) • U.α) := by
  obtain ⟨C₁, hTransLeIdentity, hC₁⟩ := expNonneg_14 hf
  obtain ⟨C₂, hValueNonneg_73, hC₂⟩ := expNonneg_14 hg
  refine ⟨fun O σ h => (hf.1 O σ h).mul (hg.1 O σ h), fun x hx => by simp [hf.2.1 x hx], C₁ * C₂,
    fun x hx => ?_⟩
  rw [norm_mul, mul_pow]
  have := mul_le_mul (hC₁ x hx) (hC₂ x hx) (sq_nonneg _) (mul_nonneg hTransLeIdentity (Real.exp_pos _).le)
  refine this.trans (le_of_eq ?_)
  simp only [Pi.smul_apply, smul_eq_mul, Nat.cast_add, add_mul, Real.exp_add]
  ring

private lemma differentiableGtMvPolynomial_4 {n : ℕ} (mvPolynomialInProof_1018 : Space n) (s : MvPolynomial (Fin n) ℂ) :
    Differentiable ℂ fun ξ : Space n => MvPolynomial.eval (ξ - mvPolynomialInProof_1018) s := by
  induction s using MvPolynomial.induction_on with
  | C a =>
    simp only [MvPolynomial.eval_C]
    exact differentiable_const a
  | add p q hp hq =>
    simp only [map_add]
    exact hp.add hq
  | mul_X p i hp =>
    simp only [map_mul, MvPolynomial.eval_X, Pi.sub_apply]
    exact hp.mul ((differentiable_apply i).sub_const _)

private lemma spaceNonneg_2 {n T : ℕ} (mvPolynomialInProof_1018 : Space n) (s : MvPolynomial (Fin n) ℂ) (hs : s.totalDegree ≤ T) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ ξ : Space n, ‖MvPolynomial.eval (ξ - mvPolynomialInProof_1018) s‖ ≤ M * (1 + detIdentity ξ) ^ T := by
  set K : ℝ := 1 + ∑ i, ‖mvPolynomialInProof_1018 i‖
  have hK : 1 ≤ K := by
    have : 0 ≤ ∑ i, ‖mvPolynomialInProof_1018 i‖ := Finset.sum_nonneg fun i _ => norm_nonneg _
    linarith
  refine ⟨(∑ d ∈ s.support, ‖s.coeff d‖) * K ^ T,
    mul_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _) (pow_nonneg (by linarith) _), fun ξ => ?_⟩
  set ρ : ℝ := 1 + detIdentity ξ
  have hContDiffEqContDiffId : 0 ≤ detIdentity ξ := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hρ : 1 ≤ ρ := by linarith
  have hcoord : ∀ i, ‖(ξ - mvPolynomialInProof_1018) i‖ ≤ K * ρ := by
    intro i
    have h1 : ‖ξ i‖ ^ 2 ≤ detIdentity ξ :=
      Finset.single_le_sum (f := fun j => ‖ξ j‖ ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)
    have h2 : ‖ξ i‖ ≤ ρ := by nlinarith [sq_nonneg (‖ξ i‖ - 1)]
    have h3 : ‖mvPolynomialInProof_1018 i‖ ≤ K - 1 := by
      have := Finset.single_le_sum (f := fun j => ‖mvPolynomialInProof_1018 j‖) (fun j _ => norm_nonneg _) (Finset.mem_univ i)
      simp only [K]; linarith
    calc ‖(ξ - mvPolynomialInProof_1018) i‖ ≤ ‖ξ i‖ + ‖mvPolynomialInProof_1018 i‖ := by rw [Pi.sub_apply]; exact norm_sub_le _ _
      _ ≤ ρ + (K - 1) * ρ := by nlinarith
      _ = K * ρ := by ring
  have hPowEqMulNonneg_5 : 1 ≤ K * ρ := one_le_mul_of_one_le_of_one_le hK hρ
  rw [MvPolynomial.eval_eq', mul_assoc, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun d hd => ?_)
  rw [norm_mul, norm_prod]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  calc ∏ i, ‖(ξ - mvPolynomialInProof_1018) i ^ d i‖ ≤ ∏ i, (K * ρ) ^ d i := by
        refine Finset.prod_le_prod₀ (fun i _ => norm_nonneg _) fun i _ => ?_
        rw [norm_pow]
        exact pow_le_pow_left₀ (norm_nonneg _) (hcoord i) _
    _ = (K * ρ) ^ (∑ i, d i) := Finset.prod_pow_eq_pow_sum _ _ _
    _ ≤ (K * ρ) ^ T := by
        refine pow_le_pow_right₀ hPowEqMulNonneg_5 ((le_of_eq ?_).trans ((MvPolynomial.le_totalDegree hd).trans hs))
        rw [Finsupp.sum_fintype]
        intro; rfl
    _ = K ^ T * ρ ^ T := mul_pow _ _ _

private lemma indicatorMemMul {T : ℕ} (s : MvPolynomial (Fin n) ℂ) (mvPolynomialInProof_1018 : Space n) (hs : s.totalDegree ≤ T) :
    (fun z => U.Ω.indicator (fun z => MvPolynomial.eval (U.p z - mvPolynomialInProof_1018) s) z) ∈ U.isBoundedAtImInftyGtModularForm (((2 * T : ℕ) : ℝ) • U.α) := by
  obtain ⟨M, hM0Impl, hM⟩ := spaceNonneg_2 mvPolynomialInProof_1018 s hs
  refine ⟨fun O σ h => ?_, fun x hx => Set.indicator_of_notMem hx _, M ^ 2, fun x hx => ?_⟩
  · refine ((differentiableGtMvPolynomial_4 mvPolynomialInProof_1018 s).differentiableOn).congr fun ξ hξ => ?_
    obtain ⟨hMem_42, hCardEqLeAddRight⟩ := h.2.2 ξ hξ
    simp [Set.indicator_of_mem hMem_42, hCardEqLeAddRight]
  · dsimp only
    rw [Set.indicator_of_mem hx]
    have hρ : 0 < 1 + detIdentity (U.p x) := by
      have : 0 ≤ detIdentity (U.p x) := Finset.sum_nonneg fun i _ => sq_nonneg _
      linarith
    have hexpImpl : Real.exp ((((2 * T : ℕ) : ℝ) • U.α) x) = ((1 + detIdentity (U.p x)) ^ T) ^ 2 := by
      simp only [Pi.smul_apply, smul_eq_mul, SpaceMvPolynomialIsCoveringMapOnData.α]
      rw [Real.exp_nat_mul, Real.exp_log hρ, ← pow_mul, mul_comm T 2]
    rw [hexpImpl, ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (hM _) 2

private lemma powMemAdd_13 {c k : ℕ} {g h : X → ℂ} (hg : g ∈ U.isBoundedAtImInftyGtModularForm ((c : ℝ) • U.α))
    (hh : h ∈ U.isBoundedAtImInftyGtModularForm ((k : ℝ) • U.α)) (m : ℕ) : (fun z => h z * g z ^ m) ∈ U.isBoundedAtImInftyGtModularForm (((k + m * c : ℕ) : ℝ) • U.α) := by
  induction m with
  | zero => simpa using hh
  | succ m ih =>
    have := mulMemAdd_8 ih hg
    rw [show k + m * c + c = k + (m + 1) * c by ring] at this
    convert this using 2 with z
    ring

theorem indicatorMemSum {c r T : ℕ} {g : Fin r → X → ℂ} (hg : ∀ i, g i ∈ U.isBoundedAtImInftyGtModularForm ((c : ℝ) • U.α))
    (β : Fin r → ℕ) (s : MvPolynomial (Fin n) ℂ) (mvPolynomialInProof_1018 : Space n) (hs : s.totalDegree ≤ T) :
    (fun z => U.Ω.indicator (fun z => MvPolynomial.eval (U.p z - mvPolynomialInProof_1018) s) z * ∏ i, g i z ^ β i) ∈
      U.isBoundedAtImInftyGtModularForm ((((∑ i, β i) * c + 2 * T : ℕ) : ℝ) • U.α) := by
  have key : ∀ t : Finset (Fin r),
      (fun z => U.Ω.indicator (fun z => MvPolynomial.eval (U.p z - mvPolynomialInProof_1018) s) z * ∏ i ∈ t, g i z ^ β i) ∈
        U.isBoundedAtImInftyGtModularForm (((2 * T + (∑ i ∈ t, β i) * c : ℕ) : ℝ) • U.α) := by
    intro t
    induction t using Finset.induction_on with
    | empty => simpa using indicatorMemMul s mvPolynomialInProof_1018 hs
    | insert j t hj ih =>
      have := powMemAdd_13 (hg j) ih (β j)
      rw [show 2 * T + (∑ i ∈ t, β i) * c + β j * c = 2 * T + (∑ i ∈ insert j t, β i) * c by
        rw [Finset.sum_insert hj]; ring] at this
      convert this using 2 with z
      rw [Finset.prod_insert hj]
      ring
  have := key Finset.univ
  rwa [add_comm] at this

end Arithmetic.MilnorWood.Core.TopologicalSpaceCondition_3.DifferentiableApplyDifferentiableTheory
