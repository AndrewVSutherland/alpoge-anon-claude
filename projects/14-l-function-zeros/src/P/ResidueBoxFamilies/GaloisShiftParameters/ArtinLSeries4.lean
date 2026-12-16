module

public import P.ResidueBoxFamilies.GaloisShiftParameters.ArtinLSeries

@[expose] public section

namespace ArtinLSeries.SubTranscendentalCondition.RhsAddLeftTheory

open ZeroFreeHalfPlane ZeroFreeHalfPlane.Field.QuantitativeImpl Real

section FilterCondition

variable {G : Type*} [Group G] [Fintype G]

open Classical in
noncomputable def artinLSeries_71 (f : G → ℝ → ℝ) (mvPowerSeriesConstantCoeff_5 : G) : G → ℝ → ℝ :=
  fun τ u => if τ = mvPowerSeriesConstantCoeff_5 then f mvPowerSeriesConstantCoeff_5 u else 0

theorem lamInProof_72 {f : G → ℝ → ℝ} (hf : lamInProof f) (mvPowerSeriesConstantCoeff_5 : G) : lamInProof (artinLSeries_71 f mvPowerSeriesConstantCoeff_5) := by
  intro τ
  by_cases h : τ = mvPowerSeriesConstantCoeff_5
  · have e : artinLSeries_71 f mvPowerSeriesConstantCoeff_5 τ = f mvPowerSeriesConstantCoeff_5 := by funext u; simp [artinLSeries_71, h]
    rw [e]; exact hf mvPowerSeriesConstantCoeff_5
  · have e : artinLSeries_71 f mvPowerSeriesConstantCoeff_5 τ = fun _ => 0 := by funext u; simp [artinLSeries_71, h]
    rw [e]; exact ⟨measurable_const, 0, fun _ =>     by simp⟩

theorem cardRexp {f : G → ℝ → ℝ} (hf : lamInProof f) {n A w T : ℝ} (hw : 0 ≤ w)
    (hn : ∀ τ u, |f τ u| ≤ n) (hs : ∀ τ u, f τ u ≠ 0 → A ≤ u ∧ u < A + w) :
    |rexpInProof T f| ≤ Fintype.card G * (n * w * rexp (-A)) ∧
      |eNNRealLeMetric T f| ≤ Fintype.card G * (n * w) := by
  have hn0Impl : 0 ≤ n := (abs_nonneg _).trans (hn 1 0)
  have key : ∀ mvPowerSeriesConstantCoeff_5 : G, |∫ u in (0 : ℝ)..T, f mvPowerSeriesConstantCoeff_5 u * rexp (-u)| ≤ n * w * rexp (-A) ∧
      |∫ u in (0 : ℝ)..T, f mvPowerSeriesConstantCoeff_5 u| ≤ n * w := by
    intro mvPowerSeriesConstantCoeff_5
    obtain ⟨h1, h2⟩ := rexpAbsNonneg (T := T) (lamInProof_72 hf mvPowerSeriesConstantCoeff_5) hw
      (fun τ u => by
        by_cases h : τ = mvPowerSeriesConstantCoeff_5
        · rw [show artinLSeries_71 f mvPowerSeriesConstantCoeff_5 τ u = f mvPowerSeriesConstantCoeff_5 u by simp [artinLSeries_71, h]]; exact hn mvPowerSeriesConstantCoeff_5 u
        · rw [show artinLSeries_71 f mvPowerSeriesConstantCoeff_5 τ u = 0 by simp [artinLSeries_71, h], abs_zero]; exact hn0Impl)
      mvPowerSeriesConstantCoeff_5 (fun τ h u => by simp [artinLSeries_71, h])
      (fun u hu => hs mvPowerSeriesConstantCoeff_5 u (by simpa [artinLSeries_71] using hu))
    have e1 : rexpInProof T (artinLSeries_71 f mvPowerSeriesConstantCoeff_5) = ∫ u in (0 : ℝ)..T, f mvPowerSeriesConstantCoeff_5 u * rexp (-u) := by
      rw [rexpInProof, Finset.sum_eq_single mvPowerSeriesConstantCoeff_5 (fun τ _ h => by simp [artinLSeries_71, h]) (by simp)]
      simp [artinLSeries_71]
    have e2 : eNNRealLeMetric T (artinLSeries_71 f mvPowerSeriesConstantCoeff_5) = ∫ u in (0 : ℝ)..T, f mvPowerSeriesConstantCoeff_5 u := by
      rw [eNNRealLeMetric, Finset.sum_eq_single mvPowerSeriesConstantCoeff_5 (fun τ _ h => by simp [artinLSeries_71, h]) (by simp)]
      simp [artinLSeries_71]
    rw [← e1, ← e2]
    exact ⟨h1, h2⟩
  constructor
  · calc |rexpInProof T f| ≤ ∑ τ, |∫ u in (0 : ℝ)..T, f τ u * rexp (-u)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ sumLeSum : G, n * w * rexp (-A) := Finset.sum_le_sum fun τ _ => (key τ).1
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  · calc |eNNRealLeMetric T f| ≤ ∑ τ, |∫ u in (0 : ℝ)..T, f τ u| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ sumLeSum : G, n * w := Finset.sum_le_sum fun τ _ => (key τ).2
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {ι : Type} [Fintype ι] [DecidableEq ι]

theorem sumEqCard_8 (T : ℝ) (e : ι → F) (X : ι → F → G → ℝ → ℝ)
    (hX : ∀ i u, lamInProof (X i u)) :
    ∑ differentiableOnIdentity : F × F, rexpInProof T (artinLSeries_29 e X differentiableOnIdentity) =
      (Fintype.card F : ℝ) ^ 2 * rexpInProof T (∑ i, cardInProof_65 (X i)) := by
  have hc : (Fintype.card F : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have inner : ∀ i, ∑ differentiableOnIdentity : F × F, rexpInProof T (X i (differentiableOnIdentity.1 * e i + differentiableOnIdentity.2)) =
      Fintype.card F * ∑ u, rexpInProof T (X i u) := by
    intro i
    have h1 : ∀ a : F, ∑ b : F, rexpInProof T (X i (a * e i + b)) = ∑ u, rexpInProof T (X i u) :=
      fun a => Fintype.sum_equiv (Equiv.addLeft (a * e i)) _ _ fun b => rfl
    rw [Fintype.sum_prod_type' (fun a b => rexpInProof T (X i (a * e i + b)))]
    simp only [h1, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hm : ∀ i, lamInProof (cardInProof_65 (X i)) := fun i =>
    lamInProof.smul _ (lamGtSum _ _ fun u _ => hX i u)
  have rhs : rexpInProof T (∑ i, cardInProof_65 (X i)) =
      ∑ i, (Fintype.card F : ℝ)⁻¹ * ∑ u, rexpInProof T (X i u) := by
    rw [sumIdentity_99 T _ _ fun i _ => hm i]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [cardInProof_65, mulIdentity_422, sumIdentity_99 T _ _ fun u _ => hX i u]
  calc ∑ differentiableOnIdentity : F × F, rexpInProof T (artinLSeries_29 e X differentiableOnIdentity)
      = ∑ differentiableOnIdentity : F × F, ∑ i, rexpInProof T (X i (differentiableOnIdentity.1 * e i + differentiableOnIdentity.2)) :=
        Finset.sum_congr rfl fun differentiableOnIdentity _ => sumIdentity_99 T _ _ fun i _ => hX i _
    _ = ∑ i, ∑ differentiableOnIdentity : F × F, rexpInProof T (X i (differentiableOnIdentity.1 * e i + differentiableOnIdentity.2)) := Finset.sum_comm
    _ = ∑ i, (Fintype.card F : ℝ) * ∑ u, rexpInProof T (X i u) :=
        Finset.sum_congr rfl fun i _ => inner i
    _ = _ := by
        rw [rhs, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [sq, mul_assoc, mul_inv_cancel_left₀ hc]

theorem sumEqCard_6 (Φ : F × F → ℝ) :
    ∑ differentiableOnIdentity, Φ differentiableOnIdentity = (Fintype.card F : ℝ) ^ 2 * cardInProof_59 Φ := by
  have hc : (Fintype.card F : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [cardInProof_59, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hc, one_pow, one_mul]

end FilterCondition

section HyperbolicUniformPointsCondition

theorem valueEqZero_793 {naturalInProof_56 : ℕ} {η β₀ : ℝ} (hη : 0 < η) (hβ : (naturalInProof_56 : ℝ) * η ≤ β₀) {f : ℤ → ℕ}
    (hf : ∀ k, f k ≠ 0 → 0 ≤ k ∧ k < naturalInProof_56) (j : ℕ) (hj : β₀ < ((j : ℝ) + 1) * η) :
    (evalEqZero_8 naturalInProof_56 f j : ℝ) = 0 := by
  by_contra h
  have h' : f ((naturalInProof_56 : ℤ) - 1 - j) ≠ 0 := fun h0 => h (by simp [evalEqZero_8, h0])
  obtain ⟨h1, -⟩ := hf _ h'
  have h2 : ((j : ℝ) + 1) ≤ naturalInProof_56 := by exact_mod_cast (by omega : j + 1 ≤ naturalInProof_56)
  have := mul_le_mul_of_nonneg_right h2 hη.le
  linarith

theorem mulLeAdd_29 {naturalInProof_56 m : ℕ} {η β₀ : ℝ} (hη : 0 < η) (hβ : (naturalInProof_56 : ℝ) * η ≤ β₀) {f : ℤ → ℕ}
    (hf : ∀ k, f k ≠ 0 → 0 ≤ k ∧ k < naturalInProof_56) (hm : ∀ k, f k ≤ m) (s : ℕ) :
    Measurable (polyInProof η (fun j => (evalEqZero_8 naturalInProof_56 f j : ℝ)) s) ∧
      (∀ u, |polyInProof η (fun j => (evalEqZero_8 naturalInProof_56 f j : ℝ)) s u| ≤ m) ∧
      (∀ u, 0 ≤ polyInProof η (fun j => (evalEqZero_8 naturalInProof_56 f j : ℝ)) s u) ∧
      ∀ u, polyInProof η (fun j => (evalEqZero_8 naturalInProof_56 f j : ℝ)) s u ≠ 0 → (s : ℝ) * η ≤ u ∧ u < s * η + β₀ := by
  refine ⟨measurablePoly _ _ _, fun u => polyRange (Nat.cast_nonneg _) (fun j => ?_) _ _,
    fun u => ?_, fun u hu => mulLeAdd_26 hη (fun j hj => valueEqZero_793 hη hβ hf j hj) hu⟩
  · show |(evalEqZero_8 naturalInProof_56 f j : ℝ)| ≤ m
    rw [abs_of_nonneg (Nat.cast_nonneg _)]
    exact_mod_cast hm ((naturalInProof_56 : ℤ) - 1 - j)
  · unfold polyInProof
    split_ifs
    · exact Nat.cast_nonneg _
    · exact le_rfl

theorem expEqLog_2 {x η : ℝ} (hx : 0 < x) (hη : 0 < η) {K s naturalInProof_56 m : ℕ}
    (hK : (K : ℝ) * η = Real.log x) (hs : s + naturalInProof_56 ≤ K) (d : ℤ → ℕ)
    (hd : ∀ i, d i ≠ 0 → 0 ≤ i ∧ i < naturalInProof_56) (hdm : ∀ i, d i ≤ m) :
    Real.exp ((((K : ℤ) - s - naturalInProof_56 : ℤ) : ℝ) * η) * MatrixInProof.wt (MatrixInProof.matrixInProof_42 d) η m 0 naturalInProof_56 =
      x * ∫ u in (0 : ℝ)..Real.log x, polyInProof η (fun j => (evalEqZero_8 naturalInProof_56 d j : ℝ)) s u * Real.exp (-u) := by
  have h1 := matrixEqLog_4 hx hη hK (s := s) (m := m) (ψ := evalEqZero_8 naturalInProof_56 d) (fun j => hdm _)
    (fun j hj => by
      have hj' : d ((naturalInProof_56 : ℤ) - 1 - j) ≠ 0 := hj
      obtain ⟨h1, -⟩ := hd _ hj'
      omega)
  rw [← h1]
  have h2 : toNatInProof_2 K s (evalEqZero_8 naturalInProof_56 d) = fun i => d (i - ((K : ℤ) - s - naturalInProof_56)) :=
    subIdentity_95 K s naturalInProof_56 d hd hs
  rw [h2]
  show _ = MatrixInProof.wt (fun j k => MatrixInProof.matrixInProof_42 d j (k - ((K : ℤ) - s - naturalInProof_56))) η m 0 K
  rw [matrixIdentity_524 (fun j k => MatrixInProof.matrixInProof_42 d j (k - ((K : ℤ) - s - naturalInProof_56))) η m
    (k₀' := 0 + ((K : ℤ) - s - naturalInProof_56)) (k₁' := (naturalInProof_56 : ℤ) + ((K : ℤ) - s - naturalInProof_56)) (fun j k hjk => ?_),
    shiftLeCol]
  have hd0Impl : d (k - ((K : ℤ) - s - naturalInProof_56)) ≠ 0 := by
    intro h0
    apply hjk
    simp [MatrixInProof.matrixInProof_42, h0]
  obtain ⟨h3, h4⟩ := hd _ hd0Impl
  constructor <;> constructor <;> omega

end HyperbolicUniformPointsCondition

section Field

variable (L : Type) [Field L] [NumberField L] [IsGalois ℚ L]
variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {ι : Type} [Fintype ι] [DecidableEq ι]

open Classical in
theorem valueNonneg_179 (D : InjectiveNumData F) {naturalInProof_56 : ℕ}
    (hNBound_13 : ∀ n t k, D.g n t k ≤ n) (hNBound_14 : ∀ n t b k, D.g' n t b k ≤ n)
    (hg : ∀ n t k, D.g n t k ≠ 0 → 0 ≤ k ∧ k < naturalInProof_56)
    (hg' : ∀ n t b k, D.g' n t b k ≠ 0 → 0 ≤ k ∧ k < naturalInProof_56) (n : ℕ) (τ : L ≃ₐ[ℚ] L)
    (ν : Fin (D.CutOutInWeightContainsSpecial n) ⊕ Fin (D.Bc n)) (τ' : L ≃ₐ[ℚ] L) :
    (∀ k, inlInr_24 L (D.g n) (D.g' n) τ ν τ' k ≤ n) ∧
      ∀ k, inlInr_24 L (D.g n) (D.g' n) τ ν τ' k ≠ 0 → 0 ≤ k ∧ k < naturalInProof_56 := by
  rcases ν with t | t
  · by_cases h : τ' = τ
    · have e : inlInr_24 L (D.g n) (D.g' n) τ (.inl t) τ' = D.g n t := by simp [inlInr_24, h]
      rw [e]; exact ⟨hNBound_13 n t, hg n t⟩
    · have e : inlInr_24 L (D.g n) (D.g' n) τ (.inl t) τ' = fun _ => 0 := by simp [inlInr_24, h]
      rw [e]; exact ⟨fun _ => Nat.zero_le _, fun _ hk => absurd rfl hk⟩
  · exact ⟨hNBound_14 n t _, hg' n t _⟩

open Classical in
theorem numIdentity_2 (D : InjectiveNumData F) (num : ι → ℕ) (lab : ι → (L ≃ₐ[ℚ] L)) (naturalInProof_56 : ℕ) (k : ι) (a : F)
    (r : Fin (D.Q (num k))) (ν : Fin (D.CutOutInWeightContainsSpecial (num k)) ⊕ Fin (D.Bc (num k))) (τ' : L ≃ₐ[ℚ] L) :
    numCarrierNum L D num lab naturalInProof_56 ⟨k, a, r, ν⟩ τ' =
      evalEqZero_8 naturalInProof_56 (inlInr_24 L (D.g (num k)) (D.g' (num k)) (lab k) ν τ') := by
  rcases ν with t | t
  · funext j
    by_cases h : τ' = lab k
    · simp [numCarrierNum, inlInr_24, evalEqZero_8, h]
    · simp [numCarrierNum, inlInr_24, evalEqZero_8, h]
  · rfl

theorem measurableNeStart (D : InjectiveNumData F) (num : ι → ℕ) (lab : ι → (L ≃ₐ[ℚ] L)) (start : ι → ℕ)
    {naturalInProof_56 : ℕ} {η β₀ : ℝ} (hη : 0 < η) (hβ : (naturalInProof_56 : ℝ) * η ≤ β₀)
    (hNBound_13 : ∀ n t k, D.g n t k ≤ n) (hNBound_14 : ∀ n t b k, D.g' n t b k ≤ n)
    (hg : ∀ n t k, D.g n t k ≠ 0 → 0 ≤ k ∧ k < naturalInProof_56)
    (hg' : ∀ n t b k, D.g' n t b k ≠ 0 → 0 ≤ k ∧ k < naturalInProof_56) (n : NumCarrier D num) (τ : L ≃ₐ[ℚ] L) :
    Measurable (polyInProof η (fun j => (numCarrierNum L D num lab naturalInProof_56 n τ j : ℝ)) (start n.1)) ∧
      (∀ u, |polyInProof η (fun j => (numCarrierNum L D num lab naturalInProof_56 n τ j : ℝ)) (start n.1) u| ≤ num n.1) ∧
      (∀ u, 0 ≤ polyInProof η (fun j => (numCarrierNum L D num lab naturalInProof_56 n τ j : ℝ)) (start n.1) u) ∧
      ∀ u, polyInProof η (fun j => (numCarrierNum L D num lab naturalInProof_56 n τ j : ℝ)) (start n.1) u ≠ 0 →
        (start n.1 : ℝ) * η ≤ u ∧ u < start n.1 * η + β₀ := by
  obtain ⟨k, a, r, ν⟩ := n
  obtain ⟨hle, hsupp⟩ := valueNonneg_179 L D hNBound_13 hNBound_14 hg hg' (num k) (lab k) ν τ
  rw [numIdentity_2]
  exact mulLeAdd_29 hη hβ hsupp hle (start k)

theorem lamGtPoly (D : InjectiveNumData F) (num : ι → ℕ) (lab : ι → (L ≃ₐ[ℚ] L)) (start : ι → ℕ)
    {naturalInProof_56 : ℕ} {η β₀ : ℝ} (hη : 0 < η) (hβ : (naturalInProof_56 : ℝ) * η ≤ β₀)
    (hNBound_13 : ∀ n t k, D.g n t k ≤ n) (hNBound_14 : ∀ n t b k, D.g' n t b k ≤ n)
    (hg : ∀ n t k, D.g n t k ≠ 0 → 0 ≤ k ∧ k < naturalInProof_56)
    (hg' : ∀ n t b k, D.g' n t b k ≠ 0 → 0 ≤ k ∧ k < naturalInProof_56) (n : NumCarrier D num) :
    lamInProof (fun τ u => polyInProof η (fun j => (numCarrierNum L D num lab naturalInProof_56 n τ j : ℝ)) (start n.1) u) := fun τ =>
  let h := measurableNeStart L D num lab start hη hβ hNBound_13 hNBound_14 hg hg' n τ
  ⟨h.1, num n.1, h.2.1⟩

open Classical in
theorem startEqPoly {ν β : Type} [Fintype ν] [Fintype β] (T η : ℝ) (detEqFromCols : ν → β)
    (start : ν → ℕ) (ψ : ν → (L ≃ₐ[ℚ] L) → ℕ → ℕ)
    (hψ : ∀ n, lamInProof (fun τ u => polyInProof η (fun j => (ψ n τ j : ℝ)) (start n) u)) :
    ∑ b, rexpInProof T (univFilter_15 L η detEqFromCols start ψ b) =
      ∑ n, rexpInProof T (fun τ u => polyInProof η (fun j => (ψ n τ j : ℝ)) (start n) u) := by
  calc ∑ b, rexpInProof T (univFilter_15 L η detEqFromCols start ψ b)
      = ∑ b, ∑ n ∈ Finset.univ.filter (fun n => detEqFromCols n = b),
          rexpInProof T (fun τ u => polyInProof η (fun j => (ψ n τ j : ℝ)) (start n) u) := by
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [← sumIdentity_99 T _ _ fun n _ => hψ n]
        congr 1
        funext τ u
        simp only [univFilter_15, Finset.sum_apply]
    _ = _ := Finset.sum_fiberwise _ _ _

open Classical in
theorem numNonneg (D : InjectiveNumData F) (e : ι → F) (lab : ι → (L ≃ₐ[ℚ] L)) (num start : ι → ℕ)
    {naturalInProof_56 : ℕ} {η β₀ : ℝ} (hη : 0 < η) (hβ : (naturalInProof_56 : ℝ) * η ≤ β₀)
    (hNBound_14 : ∀ n t b k, D.g' n t b k ≤ n)
    (hg' : ∀ n t b k, D.g' n t b k ≠ 0 → 0 ≤ k ∧ k < naturalInProof_56) (T : ℝ)
    (x : Σ k : ι, F × Fin (D.Q (num k)) × Fin (D.Bc (num k))) :
    (0 ≤ T → 0 ≤ rexpInProof T
        (univFilter_15 L η (numCarrierNum_2 D e num) (fun n => start n.1) (numCarrierNum L D num lab naturalInProof_56) (.inr x))) ∧
      |rexpInProof T (univFilter_15 L η (numCarrierNum_2 D e num) (fun n => start n.1) (numCarrierNum L D num lab naturalInProof_56) (.inr x))| ≤
        Fintype.card (L ≃ₐ[ℚ] L) * (num x.1 * β₀ * rexp (-((start x.1 : ℝ) * η))) ∧
      |eNNRealLeMetric T (univFilter_15 L η (numCarrierNum_2 D e num) (fun n => start n.1) (numCarrierNum L D num lab naturalInProof_56) (.inr x))| ≤
        Fintype.card (L ≃ₐ[ℚ] L) * (num x.1 * β₀) := by
  obtain ⟨k, a, r, t⟩ := x
  rw [numEqPoly]
  have hw : 0 ≤ β₀ := le_trans (by positivity) hβ
  have fa := fun τ : L ≃ₐ[ℚ] L => mulLeAdd_29 hη hβ (hg' (num k) t (decide (τ = lab k)))
    (hNBound_14 (num k) t (decide (τ = lab k))) (start k)
  have hf : lamInProof (fun τ u => polyInProof η
      (fun j => (evalEqZero_8 naturalInProof_56 (D.g' (num k) t (decide (τ = lab k))) j : ℝ)) (start k) u) :=
    fun τ => ⟨(fa τ).1, num k, (fa τ).2.1⟩
  obtain ⟨h1, h2⟩ := cardRexp (T := T) hf hw (fun τ u => (fa τ).2.1 u)
    (fun τ u hu => (fa τ).2.2.2 u hu)
  refine ⟨fun hT => ?_, h1, h2⟩
  exact Finset.sum_nonneg fun τ _ => intervalIntegral.integral_nonneg hT fun u _ =>
    mul_nonneg ((fa τ).2.2.1 u) (Real.exp_pos _).le

open Classical in
theorem lamLeNum (D : InjectiveNumData F) {naturalInProof_56 : ℕ} {η β₀ : ℝ} (hη : 0 < η)
    (hβ : (naturalInProof_56 : ℝ) * η ≤ β₀) (hNBound_13 : ∀ n t k, D.g n t k ≤ n)
    (hg : ∀ n t k, D.g n t k ≠ 0 → 0 ≤ k ∧ k < naturalInProof_56) (lab : ι → (L ≃ₐ[ℚ] L))
    (num start : ι → ℕ) (T : ℝ) (i : ι) :
    (∀ u, lamInProof (addSubgroupMatrixZMod η (fun n => Fin (D.CutOutInWeightContainsSpecial n)) (artinLSeries_18 D naturalInProof_56) D.ρ lab num start i u)) ∧
      (∀ u τ v, 0 ≤ addSubgroupMatrixZMod η (fun n => Fin (D.CutOutInWeightContainsSpecial n)) (artinLSeries_18 D naturalInProof_56) D.ρ lab num start i u τ v) ∧
      ∑ u, rexpInProof T (addSubgroupMatrixZMod η (fun n => Fin (D.CutOutInWeightContainsSpecial n)) (artinLSeries_18 D naturalInProof_56) D.ρ lab num start i u) *
          eNNRealLeMetric T (addSubgroupMatrixZMod η (fun n => Fin (D.CutOutInWeightContainsSpecial n)) (artinLSeries_18 D naturalInProof_56) D.ρ lab num start i u) ≤
        (D.CutOutInWeightContainsSpecial (num i) * D.Q (num i) : ℕ) *
          ((num i : ℝ) ^ 2 * β₀ ^ 2 * rexp (-((start i : ℝ) * η))) := by
  set X := addSubgroupMatrixZMod η (fun n => Fin (D.CutOutInWeightContainsSpecial n)) (artinLSeries_18 D naturalInProof_56) D.ρ lab num start i with hAlgebraMapEqEval
  have hw : 0 ≤ β₀ := le_trans (by positivity) hβ
  have hopt : ∀ o : Option (Fin (D.CutOutInWeightContainsSpecial (num i))), (∀ j, |artinLSeries_31 (artinLSeries_18 D naturalInProof_56 (num i)) o j| ≤ num i) ∧
      (∀ j, 0 ≤ artinLSeries_31 (artinLSeries_18 D naturalInProof_56 (num i)) o j) ∧
      ∀ j : ℕ, β₀ < ((j : ℝ) + 1) * η → artinLSeries_31 (artinLSeries_18 D naturalInProof_56 (num i)) o j = 0 := by
    intro o
    cases o with
    | none => exact ⟨fun _ => by simp [artinLSeries_31], fun _ => le_rfl, fun _ _ => rfl⟩
    | some t =>
      refine ⟨fun j => ?_, fun j => Nat.cast_nonneg _, fun j hj => valueEqZero_793 hη hβ (hg _ t) j hj⟩
      show |(evalEqZero_8 naturalInProof_56 (D.g (num i) t) j : ℝ)| ≤ num i
      rw [abs_of_nonneg (Nat.cast_nonneg _)]
      exact_mod_cast hNBound_13 (num i) t ((naturalInProof_56 : ℤ) - 1 - j)
  have hX : ∀ u, lamInProof (X u) := by
    intro u τ
    refine ⟨?_, num i, fun v => ?_⟩
    · rw [hAlgebraMapEqEval]; unfold addSubgroupMatrixZMod
      split_ifs
      · exact measurablePoly _ _ _
      · exact measurable_const
    · rw [hAlgebraMapEqEval]; unfold addSubgroupMatrixZMod
      split_ifs
      · exact polyRange (Nat.cast_nonneg _) (hopt _).1 _ _
      · simp
  have hpos : ∀ u τ v, 0 ≤ X u τ v := by
    intro u τ v
    rw [hAlgebraMapEqEval]; unfold addSubgroupMatrixZMod
    split_ifs
    · unfold polyInProof
      split_ifs
      · exact (hopt _).2.1 _
      · exact le_rfl
    · exact le_rfl
  refine ⟨hX, hpos, ?_⟩
  set b := (num i : ℝ) ^ 2 * β₀ ^ 2 * rexp (-((start i : ℝ) * η)) with hb
  have hb0Impl : 0 ≤ b := by positivity
  have hP : ∀ u, rexpInProof T (X u) * eNNRealLeMetric T (X u) ≤ if (∃ p, D.y (num i) p = u) then b else 0 := by
    intro u
    split_ifs with hu
    · obtain ⟨h1, h2⟩ := rexpAbsNonneg (T := T) (hX u) hw (n := num i) (A := (start i : ℝ) * η)
        (fun τ v => by
          rw [hAlgebraMapEqEval]; unfold addSubgroupMatrixZMod
          split_ifs
          · exact polyRange (Nat.cast_nonneg _) (hopt _).1 _ _
          · simp)
        (lab i) (fun τ hτ v => by rw [hAlgebraMapEqEval]; simp [addSubgroupMatrixZMod, Ne.symm hτ])
        (fun v hvImpl => by
          rw [hAlgebraMapEqEval] at hvImpl; unfold addSubgroupMatrixZMod at hvImpl
          split_ifs at hvImpl
          · exact mulLeAdd_26 hη (hopt _).2.2 hvImpl
          · exact absurd rfl hvImpl)
      calc rexpInProof T (X u) * eNNRealLeMetric T (X u) ≤ |rexpInProof T (X u) * eNNRealLeMetric T (X u)| := le_abs_self _
        _ = |rexpInProof T (X u)| * |eNNRealLeMetric T (X u)| := abs_mul _ _
        _ ≤ (num i * β₀ * rexp (-((start i : ℝ) * η))) * (num i * β₀) :=
            mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
        _ = b := by rw [hb]; ring
    · have h0 : X u = 0 := by
        funext τ v
        rw [hAlgebraMapEqEval]
        simp [addSubgroupMatrixZMod, InjectiveNumData.ρ, hu, artinLSeries_31, polyInProof]
      simp [h0, rexpInProof, eNNRealLeMetric]
  have hcard : (Finset.univ.filter fun u => ∃ p, D.y (num i) p = u).card ≤
      D.CutOutInWeightContainsSpecial (num i) * D.Q (num i) := by
    calc _ ≤ (Finset.univ.image (D.y (num i))).card :=
          Finset.card_le_card fun u hu => by simpa using hu
      _ ≤ Finset.univ.card := Finset.card_image_le
      _ = _ := by simp
  calc ∑ u, rexpInProof T (X u) * eNNRealLeMetric T (X u)
      ≤ ∑ u, (if (∃ p, D.y (num i) p = u) then b else 0) := Finset.sum_le_sum fun u _ => hP u
    _ = ((Finset.univ.filter fun u => ∃ p, D.y (num i) p = u).card : ℝ) * b := by
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hb0Impl

end Field

end ArtinLSeries.SubTranscendentalCondition.RhsAddLeftTheory
