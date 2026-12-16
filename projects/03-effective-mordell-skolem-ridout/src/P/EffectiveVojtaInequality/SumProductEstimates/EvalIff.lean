module
public import P.EffectiveVojtaInequality.SumProductEstimates.OneIdentity

@[expose] public section

noncomputable section
namespace Corollaries.SumProduct.MaxSubMinEqAbsLeMapSumTheory
open Finset Real SuppLamTheory ConcaveOnIdConcaveOnTheory LeMapSumFilterFilterTheory
open scoped Classical

variable {Ω γ : Type}

theorem addIff_17 (j a : ℤ) : ((j : ℝ) + 1 / 2 < a) ↔ j < a := by
  constructor
  · intro h
    have : (j : ℝ) < a := by linarith
    exact_mod_cast this
  · intro h
    have : (j : ℝ) + 1 ≤ a := by exact_mod_cast Int.add_one_le_iff.mpr h
    linarith

theorem rangeBound_73 (a b : ℤ) (r : ℕ) :
    (((Finset.range r).filter fun j : ℕ => ¬ (((j : ℝ) + 1 / 2 < a) ↔ ((j : ℝ) + 1 / 2 < b))).card : ℤ) ≤
      |a - b| := by
  have hsub := Finset.card_le_card_of_injOn (s := (Finset.range r).filter fun j : ℕ =>
      ¬ (((j : ℝ) + 1 / 2 < a) ↔ ((j : ℝ) + 1 / 2 < b)))
    (t := Finset.Ico (min a b) (max a b)) (fun j : ℕ => (j : ℤ)) (by
      intro j hj
      simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hj
      have h := hj.2
      have e1 := addIff_17 j a
      have e2 := addIff_17 j b
      push_cast at e1 e2
      rw [e1, e2] at h
      simp only [Finset.coe_Ico, Set.mem_Ico, min_le_iff, lt_max_iff]
      omega)
    (fun x _ y _ hxy => by simpa using hxy)
  rw [Int.card_Ico] at hsub
  have h0 : 0 ≤ max a b - min a b := by omega
  have : ((max a b - min a b).toNat : ℤ) = |a - b| := by
    rw [Int.toNat_of_nonneg h0, max_sub_min_eq_abs, abs_sub_comm]
  omega

theorem valueNonneg_72 (ν : matrixInProof_18 Ω) (hν : ν.SuppCondition) (W : Ω → γ) (p : Ω × Ω) : 0 ≤ (ν.mvPolynomialIffAeval_2 W).w p :=
  div_nonneg (mul_nonneg (hν.1 _) (hν.1 _)) (Finset.sum_nonneg fun ω _ => hν.1 ω)

theorem mulBoundInProof_216 (ν : matrixInProof_18 Ω) (hν : ν.SuppCondition) (W : Ω → γ) (D : Ω → ℤ) (r : ℕ) (hr : 1 ≤ r)
    (κ c : ℝ) (hκ : 0 < κ) (hOneStrictBound_3 : 2 * κ ≤ 1) (hc : logInProof_22 (2 * κ) ≤ c)
    (hCStrictBound_2 : ∀ j < r, c < ν.suppInProof (fun ω => (j : ℝ) + 1 / 2 < D ω) W) :
    κ ≤ (ν.mvPolynomialIffAeval_2 W).arithmeticOrder (fun p => (⌈κ * r⌉₊ : ℤ) ≤ |D p.1 - D p.2|) := by
  set isRelPrimeBind := ν.mvPolynomialIffAeval_2 W with hcop
  set Δ : ℕ := ⌈κ * r⌉₊ with hΔ
  set E : ℕ → Ω × Ω → Prop := fun j p => ¬ (((j : ℝ) + 1 / 2 < D p.1) ↔ ((j : ℝ) + 1 / 2 < D p.2)) with hE
  set q : ℕ → ℝ := fun j => isRelPrimeBind.arithmeticOrder (E j) with circleMapInProof_6
  have hw : ∀ p, 0 ≤ isRelPrimeBind.w p := valueNonneg_72 ν hν W
  have hq : ∀ j ∈ Finset.range r, c < logInProof_22 (q j) := fun j hj =>
    (hCStrictBound_2 j (Finset.mem_range.mp hj)).trans_le (logBound_280 ν hν _ W)
  have hq0Impl : ∀ j, 0 ≤ q j := fun j => Finset.sum_nonneg fun p _ => hw p
  by_contra hlt
  push Not at hlt
  have hCompletionIdentityEqUnfold : (0 : ℝ) < r := by exact_mod_cast hr
  have hsum : ∑ j ∈ Finset.range r, q j ≤ r * isRelPrimeBind.arithmeticOrder (fun p => (Δ : ℤ) ≤ |D p.1 - D p.2|) + κ * r := by
    have h1 : ∑ j ∈ Finset.range r, q j =
        ∑ p ∈ isRelPrimeBind.supp, isRelPrimeBind.w p * ((Finset.range r).filter fun j => E j p).card := by
      simp only [circleMapInProof_6, matrixInProof_18.arithmeticOrder, Finset.sum_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ => ?_
      simp [Finset.sum_ite, mul_comm]
      left
      congr
    have coeffInProof_52 : ∑ p ∈ isRelPrimeBind.supp, isRelPrimeBind.w p = 1 := by
      have := oneIdentity_157 ν hν W
      simpa [matrixInProof_18.arithmeticOrder] using this
    have h2 : ∀ p ∈ isRelPrimeBind.supp, isRelPrimeBind.w p * (((Finset.range r).filter fun j => E j p).card : ℝ) ≤
        r * (if (Δ : ℤ) ≤ |D p.1 - D p.2| then isRelPrimeBind.w p else 0) + κ * r * isRelPrimeBind.w p := by
      intro p _
      have hN := rangeBound_73 (D p.1) (D p.2) r
      have hLogBound : (((Finset.range r).filter fun j => E j p).card : ℝ) ≤ r := by
        exact_mod_cast (Finset.card_filter_le _ _).trans (Finset.card_range r).le
      have hNBound_6 := mul_le_mul_of_nonneg_left hLogBound (hw p)
      have hMulLeMulOfNonnegLeftIdentity_10 : 0 ≤ κ * r * isRelPrimeBind.w p := by have := hw p; positivity
      split_ifs with h
      · nlinarith [hw p]
      · push Not at h
        have hN' : (((Finset.range r).filter fun j => E j p).card : ℝ) ≤ Δ - 1 := by
          have : (((Finset.range r).filter fun j => E j p).card : ℤ) ≤ Δ - 1 := by
            simp only [hE] at hN ⊢; omega
          exact_mod_cast this
        have hAddEqCeilLtAddOne_7 : (Δ : ℝ) < κ * r + 1 := Nat.ceil_lt_add_one (by positivity)
        have := mul_le_mul_of_nonneg_left hN' (hw p)
        nlinarith [hw p]
    rw [h1]
    calc ∑ p ∈ isRelPrimeBind.supp, isRelPrimeBind.w p * (((Finset.range r).filter fun j => E j p).card : ℝ)
        ≤ ∑ p ∈ isRelPrimeBind.supp, (r * (if (Δ : ℤ) ≤ |D p.1 - D p.2| then isRelPrimeBind.w p else 0) + κ * r * isRelPrimeBind.w p) :=
          Finset.sum_le_sum h2
      _ = r * isRelPrimeBind.arithmeticOrder (fun p => (Δ : ℤ) ≤ |D p.1 - D p.2|) + κ * r := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, coeffInProof_52, ← Finset.sum_filter]
          simp [matrixInProof_18.arithmeticOrder]
  have hRangeIdentity_55 : ∑ _j ∈ Finset.range r, (1 / (r : ℝ)) = 1 := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; field_simp
  have hJImpl := concaveOnIci.le_map_sum (t := Finset.range r) (w := fun _ => 1 / (r : ℝ)) (p := q)
    (fun _ _ => by positivity) hRangeIdentity_55 (fun j _ => Set.mem_Ici.mpr (hq0Impl j))
  simp only [smul_eq_mul] at hJImpl
  have hlowImpl : c < ∑ j ∈ Finset.range r, 1 / (r : ℝ) * logInProof_22 (q j) := by
    have := Finset.sum_lt_sum_of_nonempty (s := Finset.range r) (f := fun _ => 1 / (r : ℝ) * c)
      (g := fun j => 1 / (r : ℝ) * logInProof_22 (q j)) (Finset.nonempty_range_iff.mpr (by omega))
      (fun j hj => mul_lt_mul_of_pos_left (hq j hj) (by positivity))
    rwa [← Finset.sum_mul, hRangeIdentity_55, one_mul] at this
  have spanUniv_33 : ∑ j ∈ Finset.range r, 1 / (r : ℝ) * q j ≤ 2 * κ := by
    rw [← Finset.mul_sum]
    have : 1 / (r : ℝ) * ∑ j ∈ Finset.range r, q j ≤ 1 / (r : ℝ) * (r * isRelPrimeBind.arithmeticOrder (fun p => (Δ : ℤ) ≤ |D p.1 - D p.2|) + κ * r) :=
      mul_le_mul_of_nonneg_left hsum (by positivity)
    have e : 1 / (r : ℝ) * (r * isRelPrimeBind.arithmeticOrder (fun p => (Δ : ℤ) ≤ |D p.1 - D p.2|) + κ * r) =
        isRelPrimeBind.arithmeticOrder (fun p => (Δ : ℤ) ≤ |D p.1 - D p.2|) + κ := by field_simp
    linarith
  have hm0 : 0 ≤ ∑ j ∈ Finset.range r, 1 / (r : ℝ) * q j :=
    Finset.sum_nonneg fun j _ => mul_nonneg (by positivity) (hq0Impl j)
  have := logBound_95 hm0 spanUniv_33 hOneStrictBound_3
  linarith

section UltrafilterTendstoAtTopRepData
variable {Ω₁ Ω₂ α β : Type}

theorem unfoldMatrixLe {Ω' : Type} (ν : matrixInProof_18 Ω') (hw : ∀ ω, 0 ≤ ν.w ω) {E F : Ω' → Prop}
    (h : ∀ ω ∈ ν.supp, E ω → F ω) : ν.arithmeticOrder E ≤ ν.arithmeticOrder F := by
  unfold matrixInProof_18.arithmeticOrder
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun ω _ _ => hw ω
  intro ω hω
  simp only [Finset.mem_filter] at hω ⊢
  exact ⟨hω.1, h ω hω.1 hω.2⟩

theorem addBound_91 {Ω' : Type} (ν : matrixInProof_18 Ω') (hw : ∀ ω, 0 ≤ ν.w ω) {E F G : Ω' → Prop}
    (h : ∀ ω ∈ ν.supp, G ω → E ω ∨ F ω) : ν.arithmeticOrder G ≤ ν.arithmeticOrder E + ν.arithmeticOrder F := by
  unfold matrixInProof_18.arithmeticOrder
  calc ∑ ω ∈ ν.supp.filter G, ν.w ω ≤ ∑ ω ∈ ν.supp.filter E ∪ ν.supp.filter F, ν.w ω := by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun ω _ _ => hw ω
        intro ω hω
        simp only [Finset.mem_filter, Finset.mem_union] at hω ⊢
        rcases h ω hω.1 hω.2 with h' | h'
        · exact Or.inl ⟨hω.1, h'⟩
        · exact Or.inr ⟨hω.1, h'⟩
    _ ≤ _ := by
        rw [← Finset.sum_union_inter]
        linarith [Finset.sum_nonneg fun ω (_ : ω ∈ ν.supp.filter E ∩ ν.supp.filter F) => hw ω]

theorem logLeMul_22 {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : logInProof_22 (t ^ 2) ≤ 3 * t := by
  rcases eq_or_lt_of_le h0 with rfl | ht
  · simp [logInProof_22]
  have hl : 1 - t⁻¹ ≤ Real.log t := Real.one_sub_inv_le_log_of_pos ht
  have hl2Impl : Real.log (t ^ 2) = 2 * Real.log t := by rw [Real.log_pow]; norm_num
  have : t ^ 2 * (1 - t⁻¹) ≤ t ^ 2 * Real.log t := mul_le_mul_of_nonneg_left hl (by positivity)
  have e : t ^ 2 * (1 - t⁻¹) = t ^ 2 - t := by field_simp
  simp only [logInProof_22, hl2Impl]
  nlinarith

theorem lamBound_49 (μ : matrixInProof_18 Ω₁) (hμ : μ.SuppCondition) (Z : Ω₁ → ℤ) (lam : Ω₁ → α)
    (hLamIdentity_15 : ∀ l, 2 * μ.arithmeticOrder (fun ω => lam ω = l ∧ 0 < Z ω) ≤ μ.arithmeticOrder fun ω => lam ω = l) (ρ : ℝ) (hρ : 0 < ρ) :
    μ.arithmeticOrder (fun ω => ρ < (Z ω : ℝ)) ≤ 2 * μ.suppInProof (fun ω => ρ < (Z ω : ℝ)) lam := by
  refine mulBoundInProof_201 μ hμ _ lam fun l => le_trans ?_ (hLamIdentity_15 l)
  have := unfoldMatrixLe μ hμ.1 (E := fun ω => ρ < (Z ω : ℝ) ∧ lam ω = l) (F := fun ω => lam ω = l ∧ 0 < Z ω)
    (fun ω _ h => ⟨h.2, by have : (0 : ℝ) < Z ω := hρ.trans h.1; exact_mod_cast this⟩)
  linarith

theorem evalIff (ε θ : ℝ) (hε : 0 < ε) (hSubMemPow : ε ≤ 1) (hθ : 0 < θ) (hIsNonarchimedeanBound : θ ≤ 1 / 2) :
    ∃ κ₁ : ℝ, 0 < κ₁ ∧ κ₁ ≤ 1 ∧
    ∀ {Ω₁ Ω₂ α β γ : Type} (μ₁ : matrixInProof_18 Ω₁) (μ₂ : matrixInProof_18 Ω₂) (X : Ω₁ → ℤ) (lam : Ω₁ → α) (Y : Ω₂ → ℤ) (mu : Ω₂ → β)
      (W : Ω₁ × Ω₂ → γ), LamCondition_10 ε μ₁ μ₂ X lam Y mu W → ∀ r : ℕ, 1 ≤ r → θ < arithmeticOrder_4 μ₁ μ₂ X Y (r - 1 : ℕ) →
      κ₁ ≤ ((μ₁.inlMemInr μ₂).mvPolynomialIffAeval_2 W).arithmeticOrder (fun p => (⌈κ₁ * r⌉₊ : ℤ) ≤ |Y p.1.2 - Y p.2.2|) := by
  set t := ε * θ / 24 with ht
  have ht0Impl : 0 < t := by positivity
  have ht1Impl : t ≤ 1 := by rw [ht]; nlinarith
  refine ⟨t ^ 2 / 2, by positivity, by nlinarith, ?_⟩
  intro Ω₁ Ω₂ α β γ μ₁ μ₂ X lam Y mu W H r hr hToNNRealEqNNReal
  obtain ⟨h₁, h₂, hm₁, hm₂, hW, hn₁, hn₂⟩ := H
  set ν := μ₁.inlMemInr μ₂ with logFinrankOrder
  have hν : ν.SuppCondition := by
    refine ⟨fun ω => mul_nonneg (h₁.1 _) (h₂.1 _), ?_⟩
    show ∑ ω ∈ μ₁.supp ×ˢ μ₂.supp, μ₁.w ω.1 * μ₂.w ω.2 = 1
    rw [Finset.sum_product, ← Finset.sum_mul_sum, h₁.2, h₂.2, one_mul]
  set c := ε * θ / 8 with submoduleInProof_696
  have hOneStrictBound_3 : 2 * (t ^ 2 / 2) ≤ 1 := by nlinarith
  have hPowBound_83 : logInProof_22 (2 * (t ^ 2 / 2)) ≤ c := by
    rw [show 2 * (t ^ 2 / 2) = t ^ 2 by ring]
    have := logLeMul_22 ht0Impl.le ht1Impl
    rw [submoduleInProof_696]; rw [ht] at this; linarith
  have hrrImpl : ((r - 1 : ℕ) : ℝ) = r - 1 := by rw [Nat.cast_sub hr]; simp
  have hsupp : ∀ p ∈ (ν.mvPolynomialIffAeval_2 W).supp, X p.1.1 + Y p.1.2 = X p.2.1 + Y p.2.2 := by
    intro p hp
    simp only [matrixInProof_18.mvPolynomialIffAeval_2, Finset.mem_filter, Finset.mem_product] at hp
    have := hW p.1 hp.1.1 p.2 hp.1.2 hp.2
    simp only [Prod.mk.injEq] at this
    exact this.2.2
  have algebraMapInProof_149 := valueNonneg_72 ν hν W
  have hCardEqMinIndexCard : μ₁.arithmeticOrder (fun ω => ((r - 1 : ℕ) : ℝ) < |(X ω : ℝ)|) ≤
      μ₁.arithmeticOrder (fun ω => (r : ℝ) - 1 / 2 < ((1 * X ω : ℤ) : ℝ)) +
        μ₁.arithmeticOrder (fun ω => (r : ℝ) - 1 / 2 < ((-1 * X ω : ℤ) : ℝ)) := by
    refine addBound_91 μ₁ h₁.1 fun ω _ h => ?_
    rw [hrrImpl] at h
    have hr' : (r : ℤ) - 1 < |X ω| := by exact_mod_cast h
    push_cast
    rcases le_or_gt 0 (X ω) with hx | hx
    · left; rw [abs_of_nonneg hx] at hr'; have : (r : ℝ) ≤ X ω := by exact_mod_cast (by omega : (r : ℤ) ≤ X ω)
      linarith
    · right; rw [abs_of_neg hx] at hr'; have : (r : ℝ) ≤ -X ω := by exact_mod_cast (by omega : (r : ℤ) ≤ -X ω)
      linarith
  have hArithmeticOrderBound : μ₂.arithmeticOrder (fun ω => ((r - 1 : ℕ) : ℝ) < |(Y ω : ℝ)|) ≤
      μ₂.arithmeticOrder (fun ω => (r : ℝ) - 1 / 2 < ((1 * Y ω : ℤ) : ℝ)) +
        μ₂.arithmeticOrder (fun ω => (r : ℝ) - 1 / 2 < ((-1 * Y ω : ℤ) : ℝ)) := by
    refine addBound_91 μ₂ h₂.1 fun ω _ h => ?_
    rw [hrrImpl] at h
    have hr' : (r : ℤ) - 1 < |Y ω| := by exact_mod_cast h
    push_cast
    rcases le_or_gt 0 (Y ω) with hx | hx
    · left; rw [abs_of_nonneg hx] at hr'; have : (r : ℝ) ≤ Y ω := by exact_mod_cast (by omega : (r : ℤ) ≤ Y ω)
      linarith
    · right; rw [abs_of_neg hx] at hr'; have : (r : ℝ) ≤ -Y ω := by exact_mod_cast (by omega : (r : ℤ) ≤ -Y ω)
      linarith
  have side : ∀ {Ω' δ : Type} (μ : matrixInProof_18 Ω') (hμ : μ.SuppCondition) (Z : Ω' → ℤ) (cl : Ω' → δ) (D : Ω₁ × Ω₂ → ℤ),
      (∀ l, 2 * μ.arithmeticOrder (fun ω => cl ω = l ∧ 0 < Z ω) ≤ μ.arithmeticOrder fun ω => cl ω = l) →
      (∀ ρ : ℝ, 0 < ρ → μ.suppInProof (fun ω => ρ < (Z ω : ℝ)) cl = 0 ∨
        ε * μ.suppInProof (fun ω => ρ < (Z ω : ℝ)) cl < ν.suppInProof (fun ω => ρ < (D ω : ℝ)) W) →
      θ / 4 < μ.arithmeticOrder (fun ω => (r : ℝ) - 1 / 2 < (Z ω : ℝ)) →
      t ^ 2 / 2 ≤ (ν.mvPolynomialIffAeval_2 W).arithmeticOrder (fun p => (⌈t ^ 2 / 2 * r⌉₊ : ℤ) ≤ |D p.1 - D p.2|) := by
    intro Ω' δ μ hμ Z cl D hLamIdentity_15 hnc hbig
    refine mulBoundInProof_216 ν hν W D r hr (t ^ 2 / 2) c (by positivity) hOneStrictBound_3 hPowBound_83 fun j hj => ?_
    have hρ : (0 : ℝ) < j + 1 / 2 := by positivity
    have hJNeR : (j : ℝ) + 1 / 2 ≤ r - 1 / 2 := by
      have : (j : ℝ) + 1 ≤ r := by exact_mod_cast hj
      linarith
    have hP := lamBound_49 μ hμ Z cl hLamIdentity_15 _ hρ
    have hmono := unfoldMatrixLe μ hμ.1 (E := fun ω => (r : ℝ) - 1 / 2 < (Z ω : ℝ))
      (F := fun ω => (j : ℝ) + 1 / 2 < (Z ω : ℝ)) (fun ω _ h => lt_of_le_of_lt hJNeR h)
    have hH : θ / 8 < μ.suppInProof (fun ω => (j : ℝ) + 1 / 2 < (Z ω : ℝ)) cl := by linarith
    rcases hnc _ hρ with h0 | hlt
    · linarith
    · have : c < ε * μ.suppInProof (fun ω => (j : ℝ) + 1 / 2 < (Z ω : ℝ)) cl := by
        rw [submoduleInProof_696]; nlinarith
      linarith
  have hSupp : ∀ (D : Ω₁ × Ω₂ → ℤ),
      (∀ p ∈ (ν.mvPolynomialIffAeval_2 W).supp, |D p.1 - D p.2| = |Y p.1.2 - Y p.2.2|) →
      t ^ 2 / 2 ≤ (ν.mvPolynomialIffAeval_2 W).arithmeticOrder (fun p => (⌈t ^ 2 / 2 * r⌉₊ : ℤ) ≤ |D p.1 - D p.2|) →
      t ^ 2 / 2 ≤ (ν.mvPolynomialIffAeval_2 W).arithmeticOrder (fun p => (⌈t ^ 2 / 2 * r⌉₊ : ℤ) ≤ |Y p.1.2 - Y p.2.2|) := by
    intro D hD h
    exact h.trans (unfoldMatrixLe _ algebraMapInProof_149 fun p hp hle => (hD p hp) ▸ hle)
  have hSupp_3 : ∀ s : ℤ, s = 1 ∨ s = -1 → ∀ p ∈ (ν.mvPolynomialIffAeval_2 W).supp,
      |s * X p.1.1 - s * X p.2.1| = |Y p.1.2 - Y p.2.2| := by
    intro s hs p hp
    have := hsupp p hp
    rw [← mul_sub, abs_mul, show X p.1.1 - X p.2.1 = Y p.2.2 - Y p.1.2 by linarith, abs_sub_comm]
    rcases hs with rfl | rfl <;> simp
  have hSupp_2 : ∀ s : ℤ, s = 1 ∨ s = -1 → ∀ p ∈ (ν.mvPolynomialIffAeval_2 W).supp,
      |s * Y p.1.2 - s * Y p.2.2| = |Y p.1.2 - Y p.2.2| := by
    intro s hs p _
    rw [← mul_sub, abs_mul]
    rcases hs with rfl | rfl <;> simp
  have hSIdentity_3 : ∀ s : ℤ, s = 1 ∨ s = -1 →
      ∀ l, 2 * μ₁.arithmeticOrder (fun ω => lam ω = l ∧ 0 < s * X ω) ≤ μ₁.arithmeticOrder fun ω => lam ω = l :=
    fun s hs l => hm₁ l s hs
  have hSIdentity_4 : ∀ s : ℤ, s = 1 ∨ s = -1 →
      ∀ l, 2 * μ₂.arithmeticOrder (fun ω => mu ω = l ∧ 0 < s * Y ω) ≤ μ₂.arithmeticOrder fun ω => mu ω = l :=
    fun s hs l => hm₂ l s hs
  have cardBaseChange : θ / 4 < μ₁.arithmeticOrder (fun ω => (r : ℝ) - 1 / 2 < ((1 * X ω : ℤ) : ℝ)) ∨
      θ / 4 < μ₁.arithmeticOrder (fun ω => (r : ℝ) - 1 / 2 < ((-1 * X ω : ℤ) : ℝ)) ∨
      θ / 4 < μ₂.arithmeticOrder (fun ω => (r : ℝ) - 1 / 2 < ((1 * Y ω : ℤ) : ℝ)) ∨
      θ / 4 < μ₂.arithmeticOrder (fun ω => (r : ℝ) - 1 / 2 < ((-1 * Y ω : ℤ) : ℝ)) := by
    unfold arithmeticOrder_4 at hToNNRealEqNNReal
    by_contra hno
    push Not at hno
    linarith [hno.1, hno.2.1, hno.2.2.1, hno.2.2.2]
  rcases cardBaseChange with h | h | h | h
  · exact hSupp (fun ω => 1 * X ω.1) (hSupp_3 1 (Or.inl rfl))
      (side μ₁ h₁ (fun ω => 1 * X ω) lam (fun ω => 1 * X ω.1) (hSIdentity_3 1 (Or.inl rfl))
        (fun ρ hρ => hn₁ 1 ρ (Or.inl rfl) hρ) h)
  · exact hSupp (fun ω => -1 * X ω.1) (hSupp_3 (-1) (Or.inr rfl))
      (side μ₁ h₁ (fun ω => -1 * X ω) lam (fun ω => -1 * X ω.1) (hSIdentity_3 (-1) (Or.inr rfl))
        (fun ρ hρ => hn₁ (-1) ρ (Or.inr rfl) hρ) h)
  · exact hSupp (fun ω => 1 * Y ω.2) (hSupp_2 1 (Or.inl rfl))
      (side μ₂ h₂ (fun ω => 1 * Y ω) mu (fun ω => 1 * Y ω.2) (hSIdentity_4 1 (Or.inl rfl))
        (fun ρ hρ => hn₂ 1 ρ (Or.inl rfl) hρ) h)
  · exact hSupp (fun ω => -1 * Y ω.2) (hSupp_2 (-1) (Or.inr rfl))
      (side μ₂ h₂ (fun ω => -1 * Y ω) mu (fun ω => -1 * Y ω.2) (hSIdentity_4 (-1) (Or.inr rfl))
        (fun ρ hρ => hn₂ (-1) ρ (Or.inr rfl) hρ) h)

end UltrafilterTendstoAtTopRepData

end Corollaries.SumProduct.MaxSubMinEqAbsLeMapSumTheory
