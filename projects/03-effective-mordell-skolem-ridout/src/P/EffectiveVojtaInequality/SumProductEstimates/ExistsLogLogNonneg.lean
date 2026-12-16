module
public import P.EffectiveVojtaInequality.SumProductEstimates.SuppImage

@[expose] public section

noncomputable section
namespace Corollaries.SumProduct.DisjointSubCondition
open Finset Real SuppLamTheory NegMulLogEqOrLtOfLeTheory SumPropSumProductRightTheory
open scoped Classical

variable {Ω Ω₁ Ω₂ α β : Type}

private theorem valueNonneg_148 (μ : matrixInProof_18 Ω) (hμ : μ.SuppCondition) (E : Ω → Prop) : 0 ≤ μ.arithmeticOrder E :=
  Finset.sum_nonneg fun ω _ => hμ.1 ω

private theorem unfoldMatrixLe_5 (μ : matrixInProof_18 Ω) (hμ : μ.SuppCondition) {E F : Ω → Prop} (h : ∀ ω, E ω → F ω) :
    μ.arithmeticOrder E ≤ μ.arithmeticOrder F := by
  unfold matrixInProof_18.arithmeticOrder
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (fun ω hω => by simp only [Finset.mem_filter] at hω ⊢; exact ⟨hω.1, h ω hω.2⟩) (fun ω _ _ => hμ.1 ω)

private theorem oneIdentity_400 (μ : matrixInProof_18 Ω) (hμ : μ.SuppCondition) : μ.arithmeticOrder (fun _ => True) = 1 := by
  unfold matrixInProof_18.arithmeticOrder
  simpa using hμ.2

private theorem suppInProof_5 (μ : matrixInProof_18 Ω) (hμ : μ.SuppCondition) : μ.supp.Nonempty :=
  Finset.nonempty_of_sum_ne_zero (by rw [hμ.2]; exact one_ne_zero)

theorem mulIdentity_438 (μ₁ : matrixInProof_18 Ω₁) (μ₂ : matrixInProof_18 Ω₂) (E : Ω₁ → Prop) (F : Ω₂ → Prop) :
    (μ₁.inlMemInr μ₂).arithmeticOrder (fun ω => E ω.1 ∧ F ω.2) = μ₁.arithmeticOrder E * μ₂.arithmeticOrder F := by
  simp only [matrixInProof_18.arithmeticOrder, matrixInProof_18.inlMemInr]
  rw [Finset.filter_product, Finset.sum_product, Finset.sum_mul_sum]

theorem mulIdentityAndTrueGt (μ₁ : matrixInProof_18 Ω₁) (μ₂ : matrixInProof_18 Ω₂) (h₂ : μ₂.SuppCondition) (E : Ω₁ → Prop) :
    (μ₁.inlMemInr μ₂).arithmeticOrder (fun ω => E ω.1) = μ₁.arithmeticOrder E := by
  have h := mulIdentity_438 μ₁ μ₂ E (fun _ => True)
  simp only [and_true] at h
  rw [h, oneIdentity_400 μ₂ h₂, mul_one]

theorem mulIdentityTrueAndGt (μ₁ : matrixInProof_18 Ω₁) (μ₂ : matrixInProof_18 Ω₂) (h₁ : μ₁.SuppCondition) (F : Ω₂ → Prop) :
    (μ₁.inlMemInr μ₂).arithmeticOrder (fun ω => F ω.2) = μ₂.arithmeticOrder F := by
  have h := mulIdentity_438 μ₁ μ₂ (fun _ => True) F
  simp only [true_and] at h
  rw [h, oneIdentity_400 μ₁ h₁, one_mul]

theorem mulNonnegMatrix (μ₁ : matrixInProof_18 Ω₁) (μ₂ : matrixInProof_18 Ω₂) (h₁ : μ₁.SuppCondition) (h₂ : μ₂.SuppCondition) : (μ₁.inlMemInr μ₂).SuppCondition := by
  refine ⟨fun ω => mul_nonneg (h₁.1 ω.1) (h₂.1 ω.2), ?_⟩
  simp only [matrixInProof_18.inlMemInr]
  rw [Finset.sum_product, ← Finset.sum_mul_sum, h₁.2, h₂.2, one_mul]

private theorem imageIdentity_13 {δ : Type} (s : Finset Ω₁) (t : Finset Ω₂) (ht : t.Nonempty) (h : Ω₁ → δ) :
    (s ×ˢ t).image (fun ω => h ω.1) = s.image h := by
  ext x
  simp only [Finset.mem_image, Finset.mem_product, Prod.exists]
  constructor
  · rintro ⟨a, b, ⟨ha, -⟩, rfl⟩
    exact ⟨a, ha, rfl⟩
  · rintro ⟨a, ha, rfl⟩
    obtain ⟨b, hb⟩ := ht
    exact ⟨a, b, ⟨ha, hb⟩, rfl⟩

private theorem imageIdentity_11 {δ : Type} (s : Finset Ω₁) (t : Finset Ω₂) (hs : s.Nonempty) (h : Ω₂ → δ) :
    (s ×ˢ t).image (fun ω => h ω.2) = t.image h := by
  ext x
  simp only [Finset.mem_image, Finset.mem_product, Prod.exists]
  constructor
  · rintro ⟨a, b, ⟨-, hb⟩, rfl⟩
    exact ⟨b, hb, rfl⟩
  · rintro ⟨b, hb, rfl⟩
    obtain ⟨a, ha⟩ := hs
    exact ⟨a, b, ⟨ha, hb⟩, rfl⟩

private theorem hsuppSuppGt (μ₁ : matrixInProof_18 Ω₁) (μ₂ : matrixInProof_18 Ω₂) (h₂ : μ₂.SuppCondition) {δ : Type} (h : Ω₁ → δ) :
    (μ₁.inlMemInr μ₂).existsNeZeroInjective (fun ω => h ω.1) = μ₁.existsNeZeroInjective h := by
  have hsupp : (μ₁.inlMemInr μ₂).supp = μ₁.supp ×ˢ μ₂.supp := rfl
  simp only [matrixInProof_18.existsNeZeroInjective]
  rw [hsupp, imageIdentity_13 _ _ (suppInProof_5 μ₂ h₂)]
  exact Finset.sum_congr rfl fun x _ => congrArg negMulLog (mulIdentityAndTrueGt μ₁ μ₂ h₂ (fun a => h a = x))

private theorem hsuppSuppGt_2 (μ₁ : matrixInProof_18 Ω₁) (μ₂ : matrixInProof_18 Ω₂) (h₁ : μ₁.SuppCondition) {δ : Type} (h : Ω₂ → δ) :
    (μ₁.inlMemInr μ₂).existsNeZeroInjective (fun ω => h ω.2) = μ₂.existsNeZeroInjective h := by
  have hsupp : (μ₁.inlMemInr μ₂).supp = μ₁.supp ×ˢ μ₂.supp := rfl
  simp only [matrixInProof_18.existsNeZeroInjective]
  rw [hsupp, imageIdentity_11 _ _ (suppInProof_5 μ₁ h₁)]
  exact Finset.sum_congr rfl fun x _ => congrArg negMulLog (mulIdentityTrueAndGt μ₁ μ₂ h₁ (fun a => h a = x))

theorem unfoldMatrixGt_6 (μ₁ : matrixInProof_18 Ω₁) (μ₂ : matrixInProof_18 Ω₂) (h₂ : μ₂.SuppCondition) (f : Ω₁ → α) (g : Ω₁ → β) :
    (μ₁.inlMemInr μ₂).suppInProof (fun ω => f ω.1) (fun ω => g ω.1) = μ₁.suppInProof f g := by
  unfold matrixInProof_18.suppInProof
  exact congrArg₂ (· - ·) (hsuppSuppGt μ₁ μ₂ h₂ (fun x => (f x, g x))) (hsuppSuppGt μ₁ μ₂ h₂ g)

theorem unfoldMatrixGt_4 (μ₁ : matrixInProof_18 Ω₁) (μ₂ : matrixInProof_18 Ω₂) (h₁ : μ₁.SuppCondition) (f : Ω₂ → α) (g : Ω₂ → β) :
    (μ₁.inlMemInr μ₂).suppInProof (fun ω => f ω.2) (fun ω => g ω.2) = μ₂.suppInProof f g := by
  unfold matrixInProof_18.suppInProof
  exact congrArg₂ (· - ·) (hsuppSuppGt_2 μ₁ μ₂ h₁ (fun x => (f x, g x))) (hsuppSuppGt_2 μ₁ μ₂ h₁ g)

theorem lamIdentity_25 (μ₁ : matrixInProof_18 Ω₁) (μ₂ : matrixInProof_18 Ω₂) (h₂ : μ₂.SuppCondition) (Z : Ω₁ → ℤ) (lam : Ω₁ → α)
    (t : ℝ) : suppImage (μ₁.inlMemInr μ₂) (fun ω => Z ω.1) (fun ω => lam ω.1) t = suppImage μ₁ Z lam t := by
  have hsupp : (μ₁.inlMemInr μ₂).supp = μ₁.supp ×ˢ μ₂.supp := rfl
  unfold suppImage
  rw [hsupp, imageIdentity_13 _ _ (suppInProof_5 μ₂ h₂)]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [show ((μ₁.inlMemInr μ₂).arithmeticOrder fun ω => lam ω.1 = l) = μ₁.arithmeticOrder fun ω => lam ω = l from
      mulIdentityAndTrueGt μ₁ μ₂ h₂ (fun a => lam a = l),
    show ((μ₁.inlMemInr μ₂).arithmeticOrder fun ω => lam ω.1 = l ∧ t < (Z ω.1 : ℝ)) = μ₁.arithmeticOrder fun ω => lam ω = l ∧ t < (Z ω : ℝ)
      from mulIdentityAndTrueGt μ₁ μ₂ h₂ (fun a => lam a = l ∧ t < (Z a : ℝ))]

theorem lamIdentity_27 (μ₁ : matrixInProof_18 Ω₁) (μ₂ : matrixInProof_18 Ω₂) (h₁ : μ₁.SuppCondition) (Z : Ω₂ → ℤ) (lam : Ω₂ → α)
    (t : ℝ) : suppImage (μ₁.inlMemInr μ₂) (fun ω => Z ω.2) (fun ω => lam ω.2) t = suppImage μ₂ Z lam t := by
  have hsupp : (μ₁.inlMemInr μ₂).supp = μ₁.supp ×ˢ μ₂.supp := rfl
  unfold suppImage
  rw [hsupp, imageIdentity_11 _ _ (suppInProof_5 μ₁ h₁)]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [show ((μ₁.inlMemInr μ₂).arithmeticOrder fun ω => lam ω.2 = l) = μ₂.arithmeticOrder fun ω => lam ω = l from
      mulIdentityTrueAndGt μ₁ μ₂ h₁ (fun a => lam a = l),
    show ((μ₁.inlMemInr μ₂).arithmeticOrder fun ω => lam ω.2 = l ∧ t < (Z ω.2 : ℝ)) = μ₂.arithmeticOrder fun ω => lam ω = l ∧ t < (Z ω : ℝ)
      from mulIdentityTrueAndGt μ₁ μ₂ h₁ (fun a => lam a = l ∧ t < (Z a : ℝ))]

private theorem aLeLog_3 {a m : ℝ} (ha : 0 ≤ a) (ham : a ≤ m) :
    a ≤ m * logInProof_22 (a / m) := by
  rcases eq_or_lt_of_le (ha.trans ham) with hm | hm
  · have : a = 0 := le_antisymm (hm ▸ ham) ha
    rw [this, ← hm]
    simp
  · have h1 : a / m ≤ 1 := (div_le_one hm).mpr ham
    have h2 := ConcaveOnIdConcaveOnTheory.pLeLog (div_nonneg ha hm.le) h1
    calc a = m * (a / m) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left h2 hm.le

theorem lamBound_37 (μ : matrixInProof_18 Ω) (hμ : μ.SuppCondition) (Z : Ω → ℤ) (lam : Ω → α) (t : ℝ) :
    μ.arithmeticOrder (fun ω => t < (Z ω : ℝ)) ≤ suppImage μ Z lam t := by
  unfold suppImage
  calc μ.arithmeticOrder (fun ω => t < (Z ω : ℝ))
      = ∑ l ∈ μ.supp.image lam, μ.arithmeticOrder (fun ω => lam ω = l ∧ t < (Z ω : ℝ)) := by
        rw [← ConcaveOnIdConcaveOnTheory.suppIdentity μ (fun ω => t < (Z ω : ℝ)) lam]
        refine Finset.sum_congr rfl fun l _ => ?_
        congr 1
        funext ω
        exact propext and_comm
    _ ≤ _ := Finset.sum_le_sum fun l _ =>
        aLeLog_3 (valueNonneg_148 μ hμ _) (unfoldMatrixLe_5 μ hμ fun ω h => h.1)

theorem lamBound_70 (μ : matrixInProof_18 Ω) (hμ : μ.SuppCondition) (Z : Ω → ℤ) (lam : Ω → α) {t t' : ℝ} (h : t ≤ t') :
    suppImage μ Z lam t' ≤ suppImage μ Z lam t := by
  unfold suppImage
  refine Finset.sum_le_sum fun l _ => mul_le_mul_of_nonneg_left ?_ (valueNonneg_148 μ hμ _)
  have hm := valueNonneg_148 μ hμ (fun ω => lam ω = l)
  exact ConcaveOnIdConcaveOnTheory.logBound_95 (div_nonneg (valueNonneg_148 μ hμ _) hm)
    (div_le_div_of_nonneg_right (unfoldMatrixLe_5 μ hμ fun ω hω => ⟨hω.1, lt_of_le_of_lt h hω.2⟩) hm)
    (div_le_one_of_le₀ (unfoldMatrixLe_5 μ hμ fun ω hω => hω.1) hm)

theorem logLeSqrt_10 {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    logInProof_22 x ≤ 3 * Real.sqrt x := by
  rcases eq_or_lt_of_le h0 with hx0 | hxpos
  · rw [← hx0]
    simp [logInProof_22]
  have hsq := Real.sqrt_pos.mpr hxpos
  have hss : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt h0
  have hle1 : Real.sqrt x ≤ 1 := by
    have := Real.sqrt_le_sqrt h1
    rwa [Real.sqrt_one] at this
  have differentiableOnEqExp : Real.log (Real.sqrt x) = Real.log x / 2 := Real.log_sqrt h0
  have hkeyImpl : Real.sqrt x * (-Real.log (Real.sqrt x)) ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hsq)
    rw [Real.log_inv] at h
    have e : Real.sqrt x * (Real.sqrt x)⁻¹ = 1 := mul_inv_cancel₀ hsq.ne'
    nlinarith
  have hneg : -(x * Real.log x) ≤ 2 * Real.sqrt x := by
    have e : -(x * Real.log x) = 2 * Real.sqrt x * (Real.sqrt x * (-Real.log (Real.sqrt x))) := by
      rw [differentiableOnEqExp]
      calc -(x * Real.log x) = -((Real.sqrt x * Real.sqrt x) * Real.log x) := by rw [hss]
        _ = _ := by ring
    rw [e]
    nlinarith
  have hxs : x ≤ Real.sqrt x := by nlinarith
  unfold logInProof_22
  linarith

theorem existsLogLogNonneg {ε : ℝ} (hε : 0 < ε) (hSubMemPow : ε ≤ 1) : ∃ θ : ℝ, LogCondition_28 ε θ := by
  have hL0Impl : 0 ≤ Real.log (256 / ε) := Real.log_nonneg (by rw [le_div_iff₀ hε]; linarith)
  set τ := Real.exp (-(256 / ε) * Real.log (256 / ε)) with hτ
  have inlInProof_57 : 0 < τ := Real.exp_pos _
  have hτ1 : τ ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [show (0 : ℝ) ≤ 256 / ε by positivity])
  set c := (ε / 9216) ^ 2 / 3 with hc
  have hc0 : 0 < c := by positivity
  have lamInProof_81 : 3 * c = (ε / 9216) ^ 2 := by rw [hc]; ring
  have hε' : ε / 9216 ≤ 1 / 9216 := by linarith
  have hc1 : 3 * c ≤ 1 / 1000 := by
    rw [lamInProof_81]
    have : 0 ≤ ε / 9216 := by positivity
    nlinarith
  have hφ : logInProof_22 (3 * c) ≤ ε / 3072 := by
    calc logInProof_22 (3 * c) ≤ 3 * Real.sqrt (3 * c) :=
          logLeSqrt_10 (by positivity) (by linarith)
      _ = ε / 3072 := by rw [lamInProof_81, Real.sqrt_sq (by positivity)]; ring
  have hmono : ∀ y, 0 ≤ y → y ≤ 3 * c → logInProof_22 y ≤ ε / 3072 := fun y hy h =>
    (ConcaveOnIdConcaveOnTheory.logBound_95 hy h (by linarith)).trans hφ
  have hdivImpl : τ * c / τ = c := by field_simp
  refine ⟨τ * c, ?_⟩
  unfold LogCondition_28
  refine ⟨by positivity, by nlinarith, ?_, τ, inlInProof_57, hτ1, ?_, ?_, ?_⟩
  · have := hmono (2 * (τ * c)) (by positivity) (by nlinarith)
    linarith
  · rw [one_div, Real.log_inv, hτ, Real.log_exp]
    apply le_of_eq
    field_simp
  · rw [hdivImpl]
    nlinarith
  · rw [hdivImpl]
    have := hmono (c + 2 * (τ * c)) (by positivity) (by nlinarith)
    linarith

end Corollaries.SumProduct.DisjointSubCondition
