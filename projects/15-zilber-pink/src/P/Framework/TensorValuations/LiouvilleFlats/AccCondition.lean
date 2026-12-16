module

public import P.Framework.TensorValuations.LiouvilleFlats.ExpLen

@[expose] public section

open Finset Filter Topology

namespace ArithmeticProofFramework

namespace IntegralPushTheory

section
variable {V : Type} {X X' Y : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [∀ v, Fintype (X' v)] [∀ v, Fintype (Y v)] {S : (∀ v, X v) → ℚ} {S' : (∀ v, X' v) → ℚ}
  {T : (∀ v, Y v) → ℚ} {θ acc J H : ℝ}

theorem accInProof_4 (h : CardAccCondition θ acc J H S' T) (g : ∀ v, X v → X' v)
    (hg : ∀ x, S x = S' fun v => g v (x v)) :
    CardAccCondition θ acc J H S T := by
  obtain ⟨ι, _, R, c, Z, hc, hR, h⟩ := h
  refine ⟨ι, _, fun i x => R i fun v => g v (x v), c, fun x => Z fun v => g v (x v), hc,
    fun i => ⟨(MaxCondition.sub' g fun _ => rfl).leMulOfOneLeRightZeroLeOne (hR i).1, fun _ => (hR i).2 _⟩, fun x => ?_⟩
  rw [hg]
  exact h _

def AccCondition (J H : ℝ) (P : (∀ v, X v) → ℚ) (T : (∀ v, Y v) → ℚ) : Prop :=
  ∃ (n : ℕ) (R : Fin n → (∀ v, X v) → ℚ), (n : ℝ) ≤ J ∧ P = ∑ t, R t ∧
    ∀ t, MaxConditionCondition H (R t) T ∧ ∀ x, |(R t x : ℝ)| ≤ H

omit [∀ v, Fintype (X v)] in
theorem accInProof_3 {κ : Type} (s : Finset κ) (P : κ → (∀ v, X v) → ℚ)
    (hP : ∀ τ ∈ s, AccCondition J H (P τ) T) (θ₁ : ℝ) (Z : (∀ v, X v) → ℤ)
    (h : ∀ x, |θ * S x - θ₁ * ∑ τ ∈ s, (P τ x : ℝ) - Z x| ≤ acc) :
    CardAccCondition θ acc (#s * J) H S T := by
  choose n R hn hsum hR using hP
  refine ⟨Σ τ : s, Fin (n τ.1 τ.2), inferInstance, fun i => R i.1.1 i.1.2 i.2, fun _ => θ₁, Z, ?_,
    fun i => hR _ _ _, fun x => ?_⟩
  · simp only [Fintype.card_sigma, Fintype.card_fin, Nat.cast_sum]
    exact (Finset.sum_le_sum (f := fun τ : s => (n τ.1 τ.2 : ℝ)) (g := fun _ => J)
      fun τ _ => hn τ.1 τ.2).trans (by simp)
  · convert h x using 3
    rw [Fintype.sum_sigma, ← Finset.sum_coe_sort s, Finset.mul_sum]
    simp [hsum, Finset.mul_sum]

theorem memUniv_3 [Nonempty V] (hT : Integral T)
    (h : ∀ η : ℝ, 0 < η → ∀ C : ℝ, 1 ≤ C → ∀ᶠ n : ℕ in atTop, ∀ θ : ℝ,
      CardAccCondition θ (Real.exp (-C * n)) (Real.exp (η * n)) (Real.exp (Real.exp (η * n)))
        (tensorPower n S) (tensorPower n T)) :
    MemExpCondition MemConstMaxMaxData.memUniv S T := by
  refine MemExpCondition.algebraMapIdentity_20 hT fun η hη => ⟨fun C => if hC : 1 ≤ C then
    ((eventually_atTop.1 (h η hη C hC)).choose : ℝ) else 0, trivial, fun C hC n hn θ => ?_⟩
  simp only [hC, dite_true] at hn
  exact (eventually_atTop.1 (h η hη C hC)).choose_spec n (by exact_mod_cast hn) θ

end

theorem sumLeExp {Λ : Type} [Fintype Λ] [DecidableEq Λ] [Nonempty Λ] {ι : Type} [Fintype ι]
    {W Y₁ Y₂ : Λ → Type} [∀ v, Fintype (W v)] [∀ v, Fintype (Y₁ v)] [∀ v, Fintype (Y₂ v)]
    (B : ι → (∀ v, W v) → ℚ) (T₁ : (∀ v, Y₁ v) → ℚ) (T₂ : (∀ v, Y₂ v) → ℚ)
    (h₁ : Integral T₁ ∧ T₁ ≠ 0) (h₂ : Integral T₂ ∧ T₂ ≠ 0) (a c : ι → ℝ) (ha : ∀ i, 0 ≤ a i)
    (hc : ∀ i, 0 ≤ c i)
    (h : ∀ i (F : TensorValuation Λ),
      F.val (labelledTensor (B i) id) ≤ a i * F.val (labelledTensor T₁ id) + c i * F.val (labelledTensor T₂ id)) :
    ∃ r : ℝ, ∀ᶠ j : ℕ in atTop, ∀ (ω : Fin j → ι) (α β : ℕ), ∑ i, a (ω i) + j ≤ α →
      ∑ i, c (ω i) + j ≤ β →
      AccCondition (Real.exp j) (Real.exp (r * (j + α + β))) (integralInProof (X := fun _ => W) fun i => B (ω i))
        (tensorKroneckerProduct (tensorPower α T₁) (tensorPower β T₂)) := by
  have hB : ∀ i (F : TensorValuation Λ), F.val (labelledTensor (B i) id) ≤
      ⌈a i⌉₊ * F.val (labelledTensor T₁ id) + ⌈c i⌉₊ * F.val (labelledTensor T₂ id) := fun i F => by
    have := h i F
    nlinarith [Nat.le_ceil (a i), Nat.le_ceil (c i), F.valueNonneg_3 (labelledTensor T₁ id), F.valueNonneg_3 (labelledTensor T₂ id)]
  obtain ⟨r, hr⟩ := expBound_48 B T₁ T₂ h₁ h₂ _ _ hB one_pos
  refine ⟨r, hr.mono fun j hj ω α β hα hβ => ?_⟩
  have key : ∀ e : ι → ℝ, (∀ i, 0 ≤ e i) → ∀ γ : ℕ, ∑ i, e (ω i) + j ≤ γ →
      ∑ i, ⌈e (ω i)⌉₊ ≤ γ := fun e he γ hγ => by
    have : ∑ i, (⌈e (ω i)⌉₊ : ℝ) ≤ ∑ i, (e (ω i) + 1) :=
      Finset.sum_le_sum fun i _ => (Nat.ceil_lt_add_one (he _)).le
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one] at this
    exact_mod_cast this.trans hγ
  obtain ⟨J, R, hJImpl, hs, hR⟩ := hj ω α β (key a ha α hα) (key c hc β hβ)
  exact ⟨J, R, by simpa using hJImpl, hs, hR⟩

theorem sumEqM_2 {ι : Type} [Fintype ι] (τ : ι → ℕ) {M : ℕ} (h : M ≤ ∑ i, τ i) :
    ∃ μ : ι → ℕ, (∀ i, μ i ≤ τ i) ∧ ∑ i, μ i = M := by
  classical
  induction M with
  | zero => exact ⟨0, fun _ => Nat.zero_le _, by simp⟩
  | succ M ih =>
    obtain ⟨μ, hμ, hs⟩ := ih (by omega)
    obtain ⟨i, -, hi⟩ := Finset.exists_lt_of_sum_lt (s := Finset.univ) (f := μ) (g := τ) (by omega)
    refine ⟨μ + Pi.single i 1, fun k => ?_, by simp [Finset.sum_add_distrib, hs]⟩
    rcases eq_or_ne k i with rfl | hk
    · simpa using hi
    · simpa [hk] using hμ k

theorem mulLeExp_6 (c : ℝ) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop, c * n ≤ Real.exp (η * n) := by
  filter_upwards [eventually_ge_atTop ⌈2 * |c| / η ^ 2⌉₊] with n hn
  have h0 : (0 : ℝ) ≤ n := n.cast_nonneg
  have h1 : 2 * |c| ≤ n * η ^ 2 := (div_le_iff₀ (by positivity)).1 (Nat.ceil_le.1 hn)
  nlinarith [Real.quadratic_le_exp_of_nonneg (mul_nonneg hη.le h0),
    mul_le_mul_of_nonneg_right h1 h0, mul_le_mul_of_nonneg_right (le_abs_self c) h0,
    mul_nonneg hη.le h0]

theorem logStrictBound (G : ℝ) (ϱ : ℕ) {η : ℝ} (hη : 0 < η) :
    ∃ k : ℕ, 2 ≤ k ∧ G * Real.log (k * ϱ + 1) + 1 ≤ η * k := by
  set δ := η / (2 * (|G| + 1)) with hδ
  have hValueNonneg : 0 < δ := by positivity
  obtain ⟨k, h1, h2, h3⟩ := ((mulLeExp_6 ((ϱ : ℝ) + 1) hValueNonneg).and
    ((eventually_ge_atTop 2).and (eventually_ge_atTop ⌈2 / η⌉₊))).exists
  refine ⟨k, h2, ?_⟩
  have hk : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
  have hk3 : 2 ≤ (k : ℝ) * η := (div_le_iff₀ hη).1 (Nat.ceil_le.1 h3)
  have hLamBound_3 : (0 : ℝ) ≤ ϱ := ϱ.cast_nonneg
  have hLogNonneg : 0 ≤ Real.log (k * ϱ + 1) := Real.log_nonneg (by nlinarith)
  have differentiableOnEqExp : Real.log (k * ϱ + 1) ≤ δ * k := by
    rw [← Real.log_exp (δ * k)]
    exact Real.log_le_log (by positivity) (by nlinarith)
  have hGδ : |G| * δ ≤ η / 2 := by
    rw [hδ, mul_div_assoc', div_le_div_iff₀ (by positivity) two_pos]
    nlinarith [abs_nonneg G]
  nlinarith [mul_le_mul_of_nonneg_right (le_abs_self G) hLogNonneg,
    mul_le_mul_of_nonneg_left differentiableOnEqExp (abs_nonneg G),
    mul_le_mul_of_nonneg_right hGδ (by linarith : (0 : ℝ) ≤ k)]

end IntegralPushTheory

end ArithmeticProofFramework
