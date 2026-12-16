import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Real.Pi.Bounds
import P.ExplicitAbelianVarieties.ThetaHeightBounds.AddSubgroupZmultiples

namespace ExplicitBounds.ThetaFunctions

open Complex Matrix Topology Filter

variable {n : Type} [Fintype n] [DecidableEq n] {Ω : Matrix n n ℂ}

theorem expIdentity_4 (s t : ℂ) : expInProof_3 (s + t) = expInProof_3 s * expInProof_3 t := by
  unfold expInProof_3; rw [mul_add, exp_add]

theorem expEqOne : expInProof_3 0 = 1 := by simp [expInProof_3]

theorem expNeZero (t : ℂ) : expInProof_3 t ≠ 0 := exp_ne_zero _

theorem expEqPow_4 (N : ℤ) : expInProof_3 N = (-1 : ℂ) ^ N := by
  unfold expInProof_3; rw [mul_comm, exp_int_mul, exp_pi_mul_I]

theorem expEqOne_3 (N : ℤ) : expInProof_3 (2 * N) = 1 := by
  unfold expInProof_3
  rw [← exp_int_mul_two_pi_mul_I N]; congr 1; ring

theorem expIdentity_31 {α : Type} (s : Finset α) (t : α → ℂ) :
    expInProof_3 (∑ i ∈ s, t i) = ∏ i ∈ s, expInProof_3 (t i) := by
  unfold expInProof_3; rw [Finset.mul_sum, exp_sum]

theorem expIdentity_25 (t : ℂ) : ‖expInProof_3 t‖ = Real.exp (-(Real.pi * t.im)) := by
  unfold expInProof_3; rw [norm_exp]; congr 1; simp

theorem differentiableExp : Differentiable ℂ expInProof_3 := by
  unfold expInProof_3; fun_prop

omit [Fintype n] [DecidableEq n] in
theorem explicitBoundsIdentity_6 (a b : n → ℝ) :
    explicitBounds_5 (a + b) = explicitBounds_5 a + explicitBounds_5 b := by
  funext i; simp [explicitBounds_5]

omit [Fintype n] [DecidableEq n] in
theorem explicitBoundsIdentity_10 (a : n → ℝ) : explicitBounds_5 (-a) = -explicitBounds_5 a := by
  funext i; simp [explicitBounds_5]

omit [Fintype n] [DecidableEq n] in
theorem explicitBoundsIdentity_4 (c : ℝ) (a : n → ℝ) :
    explicitBounds_5 (c • a) = (c : ℂ) • explicitBounds_5 a := by
  funext i; simp [explicitBounds_5]

omit [DecidableEq n] in
theorem dotProductEq_4 (a b : n → ℝ) :
    explicitBounds_5 a ⬝ᵥ explicitBounds_5 b = ((a ⬝ᵥ b : ℝ) : ℂ) := by
  simp [explicitBounds_5, dotProduct]

omit [DecidableEq n] in
theorem addIdentity_79 (a b : FinInProof n) :
    explicitBounds_3 Ω (a + b) = explicitBounds_3 Ω a + explicitBounds_3 Ω b := by
  simp only [explicitBounds_3, Prod.fst_add, Prod.snd_add, explicitBoundsIdentity_6, mulVec_add]; abel

omit [DecidableEq n] in
theorem fstNegSndNegEq_2 (a : FinInProof n) : explicitBounds_3 Ω (-a) = -explicitBounds_3 Ω a := by
  simp only [explicitBounds_3, Prod.fst_neg, Prod.snd_neg, explicitBoundsIdentity_10, mulVec_neg]; abel

omit [DecidableEq n] in
theorem smulFstSmulSndEq_2 (c : ℝ) (a : FinInProof n) :
    explicitBounds_3 Ω (c • a) = (c : ℂ) • explicitBounds_3 Ω a := by
  simp only [explicitBounds_3, Prod.smul_fst, Prod.smul_snd, explicitBoundsIdentity_4, mulVec_smul, smul_add]

omit [DecidableEq n] in
theorem dotProductMulVecDotProductCommEq (h : Ω.IsSymm) (x y : n → ℂ) :
    x ⬝ᵥ Ω *ᵥ y = y ⬝ᵥ Ω *ᵥ x := by
  rw [dotProduct_mulVec, ← mulVec_transpose, h.eq, dotProduct_comm]

omit [DecidableEq n] in
theorem addIdentity_156 (h : Ω.IsSymm) (a b : FinInProof n) :
    explicitBounds_5 a.1 ⬝ᵥ explicitBounds_3 Ω b = explicitBounds_5 b.1 ⬝ᵥ explicitBounds_3 Ω a + explicitBounds a
      b := by
  simp only [explicitBounds_3, dotProduct_add, explicitBounds, dotProductEq_4]
  rw [dotProductMulVecDotProductCommEq h (explicitBounds_5 a.1), dotProduct_comm b.1 a.2]
  push_cast; ring

omit [DecidableEq n] in
theorem dotProductCommEq_4 (a b : FinInProof n) : explicitBounds b a = -explicitBounds a b := by
  simp only [explicitBounds]; rw [dotProduct_comm b.1, dotProduct_comm b.2]; ring

omit [DecidableEq n] in
theorem addIdentity_353 (a b c : FinInProof n) :
    explicitBounds (a + b) c = explicitBounds a c + explicitBounds b c := by
  simp only [explicitBounds, Prod.fst_add, Prod.snd_add, add_dotProduct]; ring

omit [DecidableEq n] in
theorem addIdentity_349 (a b c : FinInProof n) :
    explicitBounds a (b + c) = explicitBounds a b + explicitBounds a c := by
  simp only [explicitBounds, Prod.fst_add, Prod.snd_add, dotProduct_add]; ring

omit [DecidableEq n] in
theorem mulIdentity_447 (c : ℝ) (a b : FinInProof n) :
    explicitBounds (c • a) b = c * explicitBounds a b := by
  simp only [explicitBounds, Prod.smul_fst, Prod.smul_snd, smul_dotProduct, smul_eq_mul]; ring

omit [DecidableEq n] in
theorem mulIdentity_409 (c : ℝ) (a b : FinInProof n) :
    explicitBounds a (c • b) = c * explicitBounds a b := by
  simp only [explicitBounds, Prod.smul_fst, Prod.smul_snd, dotProduct_smul, smul_eq_mul]; ring

omit [DecidableEq n] in
theorem subIdentity_86 (l l' : (n → ℤ) × (n → ℤ)) :
    explicitBounds (explicitBounds_2 l) (explicitBounds_2 l') =
      ((l.1 ⬝ᵥ l'.2 - l.2 ⬝ᵥ l'.1 : ℤ) : ℝ) := by
  simp [explicitBounds, explicitBounds_2, dotProduct]

omit [DecidableEq n] in
theorem dotProductGt (x : n → ℝ) (z : n → ℂ) :
    (explicitBounds_5 x ⬝ᵥ z).im = x ⬝ᵥ fun i => (z i).im := by
  simp [explicitBounds_5, dotProduct]

omit [DecidableEq n] in
theorem mulVecDotProductGt (x : n → ℝ) :
    (fun i => ((Ω *ᵥ explicitBounds_5 x) i).im) = Ω.map im *ᵥ x := by
  funext i; simp [explicitBounds_5, mulVec, dotProduct]

omit [DecidableEq n] in
theorem expIdentity_84 (h : Ω.IsSymm) (z : n → ℂ) (l : (n → ℤ) × (n → ℤ)) :
    expInProof_21 Ω (z + explicitBounds_3 Ω (explicitBounds_2 l)) =
      expInProof_3 (-(explicitBounds_5 (explicitBounds_2 l).1 ⬝ᵥ
        (Ω *ᵥ explicitBounds_5 (explicitBounds_2 l).1 + 2 • z))) * expInProof_21 Ω z := by
  unfold expInProof_21
  conv_rhs => rw [← (Equiv.addRight l.1).tsum_eq]
  rw [← tsum_mul_left]
  refine tsum_congr fun m => ?_
  rw [← expIdentity_4]
  have e1 : (fun i => (((Equiv.addRight l.1) m i : ℤ) : ℂ)) =
      (fun i => (m i : ℂ)) + explicitBounds_5 (explicitBounds_2 l).1 := by
    funext i; simp [explicitBounds_5, explicitBounds_2]
  have e2 : (fun i => (m i : ℂ)) ⬝ᵥ explicitBounds_5 (explicitBounds_2 l).2 = ((m ⬝ᵥ l.2 : ℤ) : ℂ) := by
    simp [explicitBounds_5, explicitBounds_2, dotProduct]
  rw [e1]
  have e3Impl : (fun i => (m i : ℂ)) ⬝ᵥ (Ω *ᵥ (fun i =>
    (m i : ℂ)) + 2 • (z + explicitBounds_3 Ω (explicitBounds_2 l))) =
      (-(explicitBounds_5 (explicitBounds_2 l).1 ⬝ᵥ (Ω *ᵥ explicitBounds_5 (explicitBounds_2 l).1 + 2 • z)) +
      ((fun i => (m i : ℂ)) + explicitBounds_5 (explicitBounds_2 l).1) ⬝ᵥ
        (Ω *ᵥ ((fun i => (m i : ℂ)) + explicitBounds_5 (explicitBounds_2 l).1) + 2 • z)) + 2 *
          ((m ⬝ᵥ l.2 : ℤ) : ℂ) := by
    rw [← e2]
    simp only [explicitBounds_3, two_smul, mulVec_add, dotProduct_add, add_dotProduct]
    rw [dotProductMulVecDotProductCommEq h (explicitBounds_5 (explicitBounds_2 l).1) (fun i => (m i : ℂ))]
    ring
  rw [e3Impl, expIdentity_4, expEqOne_3, mul_one]

omit [DecidableEq n] in
theorem expIdentity_78 (z : n → ℂ) : expInProof_21 Ω (-z) = expInProof_21 Ω z := by
  unfold expInProof_21
  rw [← (Equiv.neg (n → ℤ)).tsum_eq]
  refine tsum_congr fun m => ?_
  have e1 : (fun i => (((Equiv.neg (n → ℤ)) m i : ℤ) : ℂ)) = -(fun i => (m i : ℂ)) := by
    funext i; simp
  rw [e1]
  congr 1
  simp only [two_smul, mulVec_neg, dotProduct_add, neg_dotProduct, dotProduct_neg, neg_neg]

theorem expGt_3 : Summable fun l : n → ℤ => Real.exp (-∑ i, |(l i : ℝ)|) := by
  have h1 : Summable fun k : ℤ => Real.exp (-|(k : ℝ)|) := by
    apply Summable.of_nat_of_neg <;> simpa using Real.summable_exp_neg_nat
  refine summable_of_sum_le (c := ∏ _i : n, ∑' k : ℤ, Real.exp (-|(k : ℝ)|))
    (fun l => (Real.exp_pos _).le) fun s => ?_
  set t : Finset ℤ := s.biUnion fun l => Finset.univ.image l with ht
  have hs : s ⊆ Fintype.piFinset fun _ : n => t := by
    intro l hl
    rw [Fintype.mem_piFinset]
    intro i
    exact Finset.mem_biUnion.2 ⟨l, hl, Finset.mem_image.2 ⟨i, Finset.mem_univ _, rfl⟩⟩
  calc ∑ l ∈ s, Real.exp (-∑ i, |(l i : ℝ)|)
      ≤ ∑ l ∈ Fintype.piFinset fun _ : n => t, Real.exp (-∑ i, |(l i : ℝ)|) :=
        Finset.sum_le_sum_of_subset_of_nonneg hs fun _ _ _ => (Real.exp_pos _).le
    _ = ∏ _i : n, ∑ k ∈ t, Real.exp (-|(k : ℝ)|) := by
        rw [Finset.prod_univ_sum]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [← Finset.sum_neg_distrib, Real.exp_sum]
    _ ≤ _ := by
        refine Finset.prod_le_prod₀ (fun _ _ => Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le)
          fun _ _ => h1.sum_le_tsum _ fun _ _ => (Real.exp_pos _).le

omit [DecidableEq n] in
theorem sumBound_14 {Y : Matrix n n ℝ} (h : Y.PosDef) :
    ∃ c : ℝ, 0 < c ∧ ∀ x : n → ℝ, c * (∑ i, |x i|) ^ 2 ≤ x ⬝ᵥ Y *ᵥ x := by
  have hc : Continuous fun x : n → ℝ => x ⬝ᵥ Y *ᵥ x := by
    simp only [dotProduct, mulVec]; fun_prop
  obtain ⟨c, c0, hc⟩ := (isCompact_sphere (0 : n → ℝ) 1).exists_forall_le' (a := 0)
    hc.continuousOn fun x hx => by
      have : x ≠ 0 := by rintro rfl; simp at hx
      simpa using h.dotProduct_mulVec_pos this
  set N : ℝ := Fintype.card n + 1 with hN
  have inlInr_2 : 0 < N := by positivity
  refine ⟨c / N ^ 2, by positivity, fun x => ?_⟩
  by_cases hx : x = 0
  · subst hx; simp
  have tendstoGtAtTop : 0 < ‖x‖ := norm_pos_iff.2 hx
  have h1 := hc (‖x‖⁻¹ • x) (by simp [norm_smul, tendstoGtAtTop.ne'])
  simp only [mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul] at h1
  have h2 : c * ‖x‖ ^ 2 ≤ x ⬝ᵥ Y *ᵥ x := by
    have := mul_le_mul_of_nonneg_right h1 (sq_nonneg ‖x‖)
    refine this.trans (le_of_eq ?_)
    field_simp
  have h3 : ∑ i, |x i| ≤ N * ‖x‖ := by
    calc ∑ i, |x i| ≤ ∑ _i : n, ‖x‖ := Finset.sum_le_sum fun i _ => norm_le_pi_norm x i
      _ = Fintype.card n * ‖x‖ := by simp
      _ ≤ _ := by rw [hN]; nlinarith
  have h4 : (∑ i, |x i|) ^ 2 ≤ (N * ‖x‖) ^ 2 :=
    pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => abs_nonneg _) h3 2
  calc c / N ^ 2 * (∑ i, |x i|) ^ 2 ≤ c / N ^ 2 * (N * ‖x‖) ^ 2 :=
        mul_le_mul_of_nonneg_left h4 (by positivity)
    _ = c * ‖x‖ ^ 2 := by field_simp
    _ ≤ _ := h2

omit [DecidableEq n] in
theorem unfoldDotProduct (x y : n → ℝ) {R : ℝ} (h : ∀ i, |y i| ≤ R) :
    |x ⬝ᵥ y| ≤ R * ∑ i, |x i| := by
  unfold dotProduct
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [abs_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right (h i) (abs_nonneg _)

omit [DecidableEq n] in
theorem normLeExp_2 {Y : Matrix n n ℝ} {c R : ℝ} (c0 : 0 < c)
    (hY : ∀ x : n → ℝ, 2 * c * (∑ i, |x i|) ^ 2 ≤ x ⬝ᵥ Y *ᵥ x)
    (mvPowerSeriesPderiv : ∀ i j, |(Ω i j).im - Y i j| ≤ c) {z : n → ℂ} (hz : ∀ i, |(z i).im| ≤ R) (l : n → ℤ) :
    ‖expInProof_3 ((fun i => (l i : ℂ)) ⬝ᵥ (Ω *ᵥ (fun i => (l i : ℂ)) + 2 • z))‖ ≤
      Real.exp (Real.pi * ((2 * R + 1) ^ 2 / (4 * c))) * Real.exp (-∑ i, |(l i : ℝ)|) := by
  set x : n → ℝ := fun i => l i with hx
  have e : (fun i => (l i : ℂ)) = explicitBounds_5 x := by funext i; simp [explicitBounds_5, hx]
  rw [e, expIdentity_25, ← Real.exp_add, Real.exp_le_exp]
  change _ ≤ _ + -∑ i, |x i|
  set s := ∑ i, |x i| with hs
  have s0 : 0 ≤ s := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have e2 : (explicitBounds_5 x ⬝ᵥ (Ω *ᵥ explicitBounds_5 x + 2 • z)).im =
      x ⬝ᵥ Y *ᵥ x + x ⬝ᵥ (Ω.map im - Y) *ᵥ x + 2 * x ⬝ᵥ fun i => (z i).im := by
    rw [two_smul, dotProduct_add, dotProduct_add, add_im, add_im, dotProductGt,
      dotProductGt,
      mulVecDotProductGt, sub_mulVec, dotProduct_sub]
    ring
  have h1 := hY x
  have h2 : |x ⬝ᵥ (Ω.map im - Y) *ᵥ x| ≤ c * s * s := by
    refine unfoldDotProduct _ _ fun i => ?_
    change |(Ω.map im - Y) i ⬝ᵥ x| ≤ _
    rw [dotProduct_comm]
    exact unfoldDotProduct _ _ fun j => by simpa using mvPowerSeriesPderiv i j
  have h3 : |x ⬝ᵥ fun i => (z i).im| ≤ R * s := unfoldDotProduct _ _ hz
  have h4 : s - (2 * R + 1) ^ 2 / (4 * c) ≤ c * s ^ 2 - 2 * R * s := by
    have : 0 ≤ (2 * c * s - (2 * R + 1)) ^ 2 / (4 * c) := by positivity
    have e : (2 * c * s - (2 * R + 1)) ^ 2 / (4 * c) =
      c * s ^ 2 - (2 * R + 1) * s + (2 * R + 1) ^ 2 / (4 * c) := by field_simp; ring
    rw [e] at this; linarith
  have h5 : s - (2 * R + 1) ^ 2 / (4 * c) ≤
    (explicitBounds_5 x ⬝ᵥ (Ω *ᵥ explicitBounds_5 x + 2 • z)).im := by
    rw [e2]
    have := (abs_le.1 h2).1
    have := (abs_le.1 h3).1
    rw [← hs] at h1
    nlinarith
  have hp : 1 ≤ Real.pi := by linarith [Real.pi_gt_three]
  have := mul_le_mul_of_nonneg_left h5 Real.pi_pos.le
  nlinarith

end ExplicitBounds.ThetaFunctions

namespace ExplicitBounds.ThetaFunctions

open Matrix MvPolynomial
section
variable {n : Type} [Fintype n] [DecidableEq n] {k : Type} [Field k] {r : ℕ} {e : ℚ →
    k} {θ : ExplicitBoundsCarrier n → k}

def linearMapFstAdd_2 (n : Type) [Fintype n] : ExplicitBoundsCarrier n →ₗ[ℚ] ExplicitBoundsCarrier n →ₗ[ℚ] ℚ :=
  LinearMap.mk₂ ℚ explicitBounds_7
  (fun a b c => by simp only [explicitBounds_7, Prod.fst_add, Prod.snd_add, add_dotProduct]; ring)
  (fun s a b => by
    simp only [explicitBounds_7, Prod.smul_fst, Prod.smul_snd, smul_dotProduct, smul_eq_mul]; ring)
  (fun a b c => by simp only [explicitBounds_7, Prod.fst_add, Prod.snd_add, dotProduct_add]; ring)
  fun s a b => by
    simp only [explicitBounds_7, Prod.smul_fst, Prod.smul_snd, dotProduct_smul, smul_eq_mul]; ring

omit [DecidableEq n] in
theorem explicitBoundsIdentity_9 (a b : ExplicitBoundsCarrier n) :
    explicitBounds_7 a b = linearMapFstAdd_2 n a b := rfl

omit [DecidableEq n] in
theorem dotProductCommEq_5 (a b : ExplicitBoundsCarrier n) :
    linearMapFstAdd_2 n a b = -linearMapFstAdd_2 n b a := by
  simp only [← explicitBoundsIdentity_9, explicitBounds_7, dotProduct_comm a.1,
    dotProduct_comm a.2]; ring

def explicitBounds_62 (z : (n → ℤ) × (n → ℤ)) : ExplicitBoundsCarrier n := (fun i => z.1 i, fun i => z.2 i)

omit [Fintype n] [DecidableEq n] in
theorem submoduleIff_20 {l : ExplicitBoundsCarrier n} :
    l ∈ submoduleInProof_55 n ↔ ∃ z, l = explicitBounds_62 z := by
  simp only [submoduleInProof_55, AddSubgroup.mem_prod, AddSubgroup.mem_pi, Set.mem_univ, true_imp_iff,
    AddSubgroup.mem_zmultiples_iff, zsmul_one]
  constructor
  · rintro ⟨h1, h2⟩
    choose a ha using h1
    choose b hb using h2
    exact ⟨(a, b), Prod.ext (funext fun i => (ha i).symm) (funext fun i => (hb i).symm)⟩
  · rintro ⟨z, rfl⟩
    exact ⟨fun i => ⟨_, rfl⟩, fun i => ⟨_, rfl⟩⟩

omit [Fintype n] [DecidableEq n] in
theorem castNeZeroFieldSimpGt {m : ℕ} (hm : m ≠ 0) (b : FactorialCarrier n m) :
    m • explicitBounds_9 b = explicitBounds_62 (fun i => b.1 i, fun i => b.2 i) := by
  have : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hm
  ext i <;> simp [explicitBounds_9, explicitBounds_62] <;> field_simp

omit [Fintype n] [DecidableEq n] in
theorem submoduleMembership_13 {m : ℕ} (hm : m ≠ 0) (b : FactorialCarrier n m) :
    m • explicitBounds_9 b ∈ submoduleInProof_55 n :=
  submoduleIff_20.2 ⟨_, castNeZeroFieldSimpGt hm b⟩

omit [Fintype n] [DecidableEq n] in
theorem powMemSubmodule_9 {a : ExplicitBoundsCarrier n} (h : r • a ∈ submoduleInProof_55 n) :
    r ^ 2 • a ∈ submoduleInProof_55 n := by
  rw [sq, mul_smul]
  exact nsmul_mem h r

omit [Fintype n] [DecidableEq n] in
theorem submoduleIdentity_77 {m : ℕ} (hm : m ≠ 0) {z : (n → ℤ) × (n → ℤ)} {β : ExplicitBoundsCarrier n}
    (h : m • β = explicitBounds_62 z) :
    ∃ b : FactorialCarrier n m, β - explicitBounds_9 b ∈ submoduleInProof_55 n ∧ ∀ i,
      ((b.1 i : ℕ) : ℤ) = z.1 i % m ∧
      ((b.2 i : ℕ) : ℤ) = z.2 i % m := by
  have m0 : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hm
  have m1 : (0 : ℤ) < m := by omega
  let f : ℤ → Fin m := fun a => ⟨(a % m).toNat, by have := Int.emod_lt_of_pos a m1; omega⟩
  have hf : ∀ a, ((f a : ℕ) : ℤ) = a % m := fun a => Int.toNat_of_nonneg (Int.emod_nonneg _ m1.ne')
  have k : ∀ (a : ℤ) (x : ℚ), m * x = a → x - ((f a : ℕ) : ℚ) / m = (a / m : ℤ) := fun a x h => by
    have := congrArg (Int.cast : ℤ → ℚ) ((congrArg (· + m * (a / m)) (hf a)).trans
      (Int.emod_add_mul_ediv a m))
    push_cast at this
    field_simp
    linear_combination h - this
  refine ⟨(fun i => f (z.1 i), fun i => f (z.2 i)), submoduleIff_20.2
    ⟨(fun i => z.1 i / m, fun i => z.2 i / m), ?_⟩, fun i => ⟨hf _, hf _⟩⟩
  ext i
  · exact k _ _ (by simpa [explicitBounds_62] using congrFun (congrArg Prod.fst h) i)
  · exact k _ _ (by simpa [explicitBounds_62] using congrFun (congrArg Prod.snd h) i)

def explicitBounds_56 (e : ℚ → k) (θ : ExplicitBoundsCarrier n → k) (A β : ExplicitBoundsCarrier n) : k :=
  e (explicitBounds_7 β A) * θ (A + β)

variable (h : EvenSubmoduleCardAddSubgroupData r e θ)
include h

theorem oneIdentity_136 : e 0 = 1 := by
  have := h.add 1 0
  rw [add_zero, h.one] at this
  linear_combination this

theorem valueNeZero_154 (t : ℚ) : e t ≠ 0 :=
  left_ne_zero_of_mul_eq_one ((h.add t (-t)).symm.trans (by rw [add_neg_cancel, oneIdentity_136 h]))

theorem prodEqSum_41 {J : Type} (s : Finset J) (f : J → ℚ) :
    ∏ j ∈ s, e (f j) = e (∑ j ∈ s, f j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [oneIdentity_136 h]
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, h.add, ih]

theorem mulEqOne_47 (z : ℤ) : e (2 * z) = 1 := by
  have h2 : e 2 = 1 := by rw [← one_add_one_eq_two, h.add, h.one]; ring
  induction z with
  | zero => simp [oneIdentity_136 h]
  | succ i ih =>
    rw [Int.cast_add, Int.cast_one, mul_add, mul_one, h.add, ih, h2, mul_one]
  | pred i ih =>
    have := h.add (2 * ((-i - 1 : ℤ) : ℚ)) 2
    rw [h2, mul_one, show 2 * ((-i - 1 : ℤ) : ℚ) + 2 = 2 * ((-i : ℤ) : ℚ) by
      push_cast; ring] at this
    rw [← this, ih]

theorem negAddEvenEq_2 (A β : ExplicitBoundsCarrier n) :
    explicitBounds_56 e θ (-A) (-β) = explicitBounds_56 e θ A β := by
  rw [explicitBounds_56, explicitBounds_56, ← neg_add, h.even, explicitBoundsIdentity_9,
    explicitBoundsIdentity_9]
  simp

theorem mapZeroOneIdentityEq (β : ExplicitBoundsCarrier n) : explicitBounds_56 e θ 0 β = θ β := by
  rw [explicitBounds_56, explicitBoundsIdentity_9, map_zero, oneIdentity_136 h, zero_add, one_mul]

theorem uNeMul {β β' : ExplicitBoundsCarrier n} (hl : β - β' ∈ submoduleInProof_55 n) :
    ∃ u, u ≠ 0 ∧ ∀ A, explicitBounds_56 e θ A β = u * explicitBounds_56 e θ A β' := by
  obtain ⟨l, rfl⟩ : ∃ l, β = β' + l := ⟨β - β', by abel⟩
  rw [add_sub_cancel_left] at hl
  refine ⟨e (l.1 ⬝ᵥ l.2 + explicitBounds_7 β' l), valueNeZero_154 h _, fun A => ?_⟩
  rw [explicitBounds_56, explicitBounds_56, ← add_assoc, h.mapsToIdentity _ l hl, ← mul_assoc, ← mul_assoc, ← h.add,
    ← h.add]
  simp only [explicitBoundsIdentity_9, map_add, LinearMap.add_apply, dotProductCommEq_5 l A]
  congr 2
  ring

theorem prodEqSum_19 (hr : r ≠ 0) (h₀ : (r : k) ≠ 0) {J : Type} [Fintype J]
    (hJImpl : Fintype.card J = 2 * r)
    (β : J → ExplicitBoundsCarrier n) (h₁ : ∀ j, r ^ 2 • β j ∈ submoduleInProof_55 n) (h₂ : r • ∑ j,
      β j ∈ submoduleInProof_55 n) :
    ∃ (κ : FactorialCarrier n r → k) (ι : FactorialCarrier n r → J → FactorialCarrier n (r ^ 2)),
      ∀ (A : J → ExplicitBoundsCarrier n) (B : ExplicitBoundsCarrier n),
      ∑ j, A j = r • B → ∏ j, explicitBounds_56 e θ (A j) (β j) = ∑ b, κ b * ∏ j,
        explicitBounds_56 e θ (A j - B) (explicitBounds_9 (ι b j)) := by
  have tendstoGtAtTop : (r : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hr
  obtain ⟨c, hc⟩ := h.prodLeSum
  obtain ⟨δ, hδ⟩ : ∃ δ, ∑ j, β j = r • δ := ⟨(r : ℚ)⁻¹ • ∑ j, β j, by
    rw [← Nat.cast_smul_eq_nsmul ℚ, smul_inv_smul₀ tendstoGtAtTop]⟩
  have : ∀ (b : FactorialCarrier n r) j, ∃ i : FactorialCarrier n (r ^ 2), ∃ u, ∀ A,
      explicitBounds_56 e θ A (β j - δ + explicitBounds_9 b) = u * explicitBounds_56 e θ A
        (explicitBounds_9 i) := fun b j => by
    obtain ⟨z, hz⟩ :=
      submoduleIff_20.1
      (show r ^ 2 • (β j - δ + explicitBounds_9 b) ∈ submoduleInProof_55 n by
      rw [smul_add, smul_sub]
      exact add_mem (sub_mem (h₁ j) (by
        rwa [sq, mul_smul,
          ← hδ])) (powMemSubmodule_9 (submoduleMembership_13 hr b)))
    obtain ⟨i, h1, -⟩ := submoduleIdentity_77 (pow_ne_zero 2 hr) hz
    obtain ⟨u, -, hu⟩ := uNeMul h h1
    exact ⟨i, u, hu⟩
  choose ι u hu using this
  refine ⟨fun b => ((r : k) ^ Fintype.card n)⁻¹ * e (c b - explicitBounds_7 (explicitBounds_9 b)
    (r • δ)) * ∏ j, u b j, ι,
    fun A B hA => ?_⟩
  let q := (Fintype.equivFinOfCardEq hJImpl).symm
  have s1 : ∀ (A : J → ExplicitBoundsCarrier n) B, ∑ j, A j = r • B → ∑ j, (A j - B) = -(r • B) :=
    fun A B h => by
    rw [Finset.sum_sub_distrib, h, Finset.sum_const, Finset.card_univ, hJImpl]
    module
  have s2 : ∑ j, (A j - B + (β j - δ)) = -(r • (B + δ)) := by
    rw [Finset.sum_add_distrib, s1 A B hA, s1 β δ hδ]
    module
  have e1 := hc fun i => A (q i) - B + (β (q i) - δ)
  rw [q.sum_comp fun j => A j - B + (β j - δ), s2] at e1
  rw [q.prod_comp fun j => θ (A j - B + (β j - δ) - (r : ℚ)⁻¹ • -(r • (B + δ)))] at e1
  simp only [fun b => q.prod_comp fun j =>
    θ (A j - B + (β j - δ) + explicitBounds_9 (m := r) b)] at e1
  have e2 : ∀ j, A j - B + (β j - δ) - (r : ℚ)⁻¹ • -(r • (B + δ)) = A j + β j := fun j => by
    rw [smul_neg, ← Nat.cast_smul_eq_nsmul ℚ, inv_smul_smul₀ tendstoGtAtTop]
    abel
  simp only [e2] at e1
  simp only [explicitBounds_56, Finset.prod_mul_distrib, prodEqSum_41 h]
  rw [← (inv_mul_eq_iff_eq_mul₀ (pow_ne_zero _ h₀)).2 e1.symm, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  have e3Impl := Finset.prod_congr (rfl : (Finset.univ : Finset J) = _) fun j _ => hu b j (A j - B)
  simp only [explicitBounds_56, Finset.prod_mul_distrib, prodEqSum_41 h,
    ← add_assoc] at e3Impl
  simp only [add_sub_assoc'] at e3Impl ⊢
  rw [mul_assoc _ (∏ j, u b j), ← e3Impl]
  have e4 : ∑ j, explicitBounds_7 (β j) (A j) + (c b + explicitBounds_7 (explicitBounds_9 b)
    (-(r • (B + δ)))) =
      c b - explicitBounds_7 (explicitBounds_9 b) (r • δ) + ∑ j,
        explicitBounds_7 (β j - δ + explicitBounds_9 b) (A j - B) := by
    simp only [explicitBoundsIdentity_9, map_add, map_sub, LinearMap.add_apply,
      LinearMap.sub_apply,
      Finset.sum_add_distrib, Finset.sum_sub_distrib, ← map_sum, ← LinearMap.sum_apply, hA, hδ,
      map_neg, map_nsmul, LinearMap.smul_apply, Finset.sum_const, Finset.card_univ, hJImpl]
    simp only [nsmul_eq_mul]
    push_cast
    ring
  rw [mul_left_comm, ← mul_assoc (e _), ← h.add, e4, h.add]
  ring

end

end ExplicitBounds.ThetaFunctions
