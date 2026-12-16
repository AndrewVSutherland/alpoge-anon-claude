module
public import P.EffectiveVojtaInequality.SumProductEstimates.Count2

@[expose] public section

noncomputable section
namespace Corollaries.SumProduct
open Finset Real NumberField IsDedekindDomain
open scoped Pointwise Classical

private lemma matrixEqLog_6 {Ω α : Type} (s : Finset Ω) (V : Ω → α) :
    (matrixInProof_18.iocLeB s).existsNeZeroInjective V = ∑ ω ∈ s, (Real.log #s - Real.log #{ω' ∈ s | V ω' = V ω}) / #s := by
  unfold matrixInProof_18.existsNeZeroInjective
  rw [Finset.sum_comp (fun x => (Real.log #s - Real.log #{ω' ∈ s | V ω' = x}) / #s) V]
  refine Finset.sum_congr rfl fun x hx => ?_
  obtain ⟨ω, hω, rfl⟩ := Finset.mem_image.mp hx
  have hpos : 0 < #{ω' ∈ s | V ω' = V ω} := Finset.card_pos.mpr ⟨ω, by simp [hω]⟩
  have hs : 0 < #s := Finset.card_pos.mpr ⟨ω, hω⟩
  have hIsProbabilityMeasureEqUnfold : (matrixInProof_18.iocLeB s).arithmeticOrder (fun ω' => V ω' = V ω) = #{ω' ∈ s | V ω' = V ω} / #s := by
    simp [matrixInProof_18.arithmeticOrder, matrixInProof_18.iocLeB, div_eq_mul_inv]
  rw [hIsProbabilityMeasureEqUnfold, nsmul_eq_mul, Real.negMulLog, Real.log_div (by positivity) (by positivity)]
  field_simp
  ring

private def corollariesSumProduct_4 {Ω β : Type} (s : Finset Ω) (Y : Ω → β) (ω : Ω) : ℕ := #{ω' ∈ s | Y ω' = Y ω}

private lemma matrixEqLog_8 {Ω α β : Type} (s : Finset Ω) (X : Ω → α) (Y : Ω → β) :
    (matrixInProof_18.iocLeB s).suppInProof X Y = (∑ ω ∈ s, (Real.log (corollariesSumProduct_4 s Y ω) -
      Real.log (corollariesSumProduct_4 s (fun ω => (X ω, Y ω)) ω))) / #s := by
  rw [matrixInProof_18.suppInProof, matrixEqLog_6, matrixEqLog_6, ← Finset.sum_sub_distrib, Finset.sum_div]
  refine Finset.sum_congr rfl fun ω _ => ?_
  simp only [corollariesSumProduct_4]
  rw [div_sub_div_same, sub_sub_sub_cancel_left]
  convert rfl using 4
  congr 2
  ext
  simp only [Finset.mem_filter]

private lemma matrixInProof_213 {Ω : Type} {s : Finset Ω} (hs : s.Nonempty) : (matrixInProof_18.iocLeB s).SuppCondition := by
  have h : (#s : ℝ) ≠ 0 := by exact_mod_cast hs.card_pos.ne'
  refine ⟨fun _ => by simp only [matrixInProof_18.iocLeB]; positivity, ?_⟩
  simp only [matrixInProof_18.iocLeB, Finset.sum_const, nsmul_eq_mul]
  field_simp

private lemma mulBoundInProof_361 {Ω β : Type} (s : Finset Ω) (t : Finset β) (f : Ω → β)
    (hf : ∀ ω ∈ s, f ω ∈ t) {M : ℝ} (hM : 0 ≤ M) :
    (#{ω ∈ s | (corollariesSumProduct_4 s f ω : ℝ) ≤ M} : ℝ) ≤ #t * M := by
  set S := {ω ∈ s | (corollariesSumProduct_4 s f ω : ℝ) ≤ M} with hSdef
  have hS : ∀ ω ∈ S, f ω ∈ t := fun ω hω => hf ω (Finset.mem_filter.mp hω).1
  rw [Finset.card_eq_sum_card_fiberwise hS, show (#t : ℝ) * M = ∑ _y ∈ t, M by simp]
  push_cast
  refine Finset.sum_le_sum fun y _ => ?_
  by_cases h : ∃ ω ∈ S, f ω = y
  · obtain ⟨ω, hω, rfl⟩ := h
    have hsub : {ω' ∈ S | f ω' = f ω} ⊆ {ω' ∈ s | f ω' = f ω} :=
      Finset.filter_subset_filter _ (Finset.filter_subset _ _)
    exact le_trans (by exact_mod_cast Finset.card_le_card hsub) (Finset.mem_filter.mp hω).2
  · push Not at h
    rw [Finset.filter_false_of_mem h]
    simpa using hM

private lemma logIdentity_70 {K : Type} [Field K] [NumberField K] (P : Finset (HeightOneSpectrum (𝓞 K)))
    (B C : Finset K) (σ : MvPolynomialSmallAevalIsLeftData K) (hC : (0 : K) ∉ C) :
    σ.logInProof P B C = (∑ ω ∈ σ.A' ×ˢ B ×ˢ C,
      (Real.log (corollariesSumProduct_4 (σ.A' ×ˢ B ×ˢ C) (fun ω => (ω.1 + ω.2.1, existsPresheafStalk P σ.n ω.1)) ω) +
        Real.log (corollariesSumProduct_4 (σ.A' ×ˢ B ×ˢ C)
          (fun ω => (ω.1 * ω.2.2, Quotient.mk σ.lam ω.1, Quotient.mk σ.mu ω.2.2)) ω) -
        Real.log #C - Real.log #B)) / #(σ.A' ×ˢ B ×ˢ C) := by
  rw [MvPolynomialSmallAevalIsLeftData.logInProof, MvPolynomialSmallAevalIsLeftData.castGtNeSec, matrixEqLog_8, matrixEqLog_8, ← add_div, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun ω hω => ?_
  obtain ⟨a₀, b₀, c₀⟩ := ω
  obtain ⟨ha, hb, hc⟩ : a₀ ∈ σ.A' ∧ b₀ ∈ B ∧ c₀ ∈ C := by simpa using hω
  have hc₀ : c₀ ≠ 0 := fun h => hC (h ▸ hc)
  have h1 : corollariesSumProduct_4 (σ.A' ×ˢ B ×ˢ C) (fun ω => (ω.1, ω.1 + ω.2.1, existsPresheafStalk P σ.n ω.1)) (a₀, b₀, c₀) = #C := by
    unfold corollariesSumProduct_4
    refine (congrArg Finset.card (?_ : _ = {a₀} ×ˢ {b₀} ×ˢ C)).trans (by simp)
    ext ⟨a, b, c⟩
    simp only [mem_filter, mem_product, mem_singleton, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨-, -, hc'⟩, h₁, h₂, -⟩
      subst h₁
      exact ⟨rfl, add_left_cancel h₂, hc'⟩
    · rintro ⟨rfl, rfl, hc'⟩
      exact ⟨⟨ha, hb, hc'⟩, rfl, rfl, rfl⟩
  have h2 : corollariesSumProduct_4 (σ.A' ×ˢ B ×ˢ C)
      (fun ω => (ω.2.2, ω.1 * ω.2.2, Quotient.mk σ.lam ω.1, Quotient.mk σ.mu ω.2.2)) (a₀, b₀, c₀) = #B := by
    unfold corollariesSumProduct_4
    refine (congrArg Finset.card (?_ : _ = {a₀} ×ˢ B ×ˢ {c₀})).trans (by simp)
    ext ⟨a, b, c⟩
    simp only [mem_filter, mem_product, mem_singleton, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨-, hb', -⟩, h₁, h₂, -, -⟩
      subst h₁
      exact ⟨mul_right_cancel₀ hc₀ h₂, hb', rfl⟩
    · rintro ⟨rfl, hb', rfl⟩
      exact ⟨⟨ha, hb', hc⟩, rfl, rfl, rfl, rfl⟩
  rw [h1, h2]
  ring

private lemma quotientEqSubmatrix {K : Type} [Field K] [NumberField K] (B C : Finset K) (σ : MvPolynomialSmallAevalIsLeftData K)
    (ω : K × K × K) :
    corollariesSumProduct_4 (σ.A' ×ˢ B ×ˢ C) (fun ω => (ω.1 * ω.2.2, Quotient.mk σ.lam ω.1, Quotient.mk σ.mu ω.2.2)) ω =
      #B * σ.submatrixInProof C ω.1 ω.2.2 := by
  have hq : ∀ (s : Setoid K) (x y : K), Quotient.mk s x = Quotient.mk s y ↔ s.r y x :=
    fun s x y => ⟨fun h => Setoid.symm (Quotient.exact h), fun h => Quotient.sound (Setoid.symm h)⟩
  unfold corollariesSumProduct_4 MvPolynomialSmallAevalIsLeftData.submatrixInProof
  rw [← Finset.card_product]
  refine Finset.card_nbij' (fun p => (p.2.1, p.1, p.2.2)) (fun p => (p.2.1, p.1, p.2.2)) ?_ ?_
    (fun _ _ => rfl) (fun _ _ => rfl)
  · rintro ⟨a, b, c⟩ h
    simp only [mem_coe, mem_filter, mem_product, Prod.mk.injEq, hq] at h ⊢
    exact ⟨h.1.2.1, ⟨⟨h.1.1, h.1.2.2⟩, h.2.1, h.2.2.1, h.2.2.2⟩⟩
  · rintro ⟨b, a, c⟩ h
    simp only [mem_coe, mem_filter, mem_product, Prod.mk.injEq, hq] at h ⊢
    exact ⟨⟨h.2.1.1, h.1, h.2.1.2⟩, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩

private lemma oneBound_276 {Ω β : Type} {s : Finset Ω} (Y : Ω → β) {ω : Ω} (h : ω ∈ s) :
    1 ≤ corollariesSumProduct_4 s Y ω :=
  Finset.card_pos.mpr ⟨ω, Finset.mem_filter.mpr ⟨h, rfl⟩⟩

private lemma cardLeCardMemFilterLe {Ω β γ : Type} {s t : Finset Ω} (hst : s ⊆ t) (Y : Ω → β) (Z : Ω → γ) (ω : Ω)
    (h : ∀ ω' ∈ s, Y ω' = Y ω → Z ω' = Z ω) : corollariesSumProduct_4 s Y ω ≤ corollariesSumProduct_4 t Z ω :=
  Finset.card_le_card fun ω' hScIdentity_4 => by
    rw [Finset.mem_filter] at hScIdentity_4 ⊢
    exact ⟨hst hScIdentity_4.1, h ω' hScIdentity_4.1 hScIdentity_4.2⟩

private lemma cardFilterCongrEq {Ω β γ : Type} {s : Finset Ω} (Y : Ω → β) (Z : Ω → γ) (ω : Ω)
    (h : ∀ ω' ∈ s, Y ω' = Y ω ↔ Z ω' = Z ω) : corollariesSumProduct_4 s Y ω = corollariesSumProduct_4 s Z ω :=
  congrArg Finset.card (Finset.filter_congr h)

theorem countImpl : CountImpl := by
  unfold CountImpl
  intro hE η κ R₀ K _ _ P A B C N n₀ setoidInProof_21 L hη hOneBound_22 hκ hCardBound_13 hR₀ hA hB hC hA0Impl hC0Impl hAN hBN hCNImpl hR hm hmuImpl hsum hprodImpl
    hres hL hdisj hcover hPowLeJ_5
  have hProductIdentity : (A ×ˢ B ×ˢ C).Nonempty := hA.product (hB.product hC)
  have hValuePos_45 : (0 : ℝ) < #(A ×ˢ B ×ˢ C) := by exact_mod_cast hProductIdentity.card_pos
  have hMulAssocIdentity_2 : (#(A ×ˢ B ×ˢ C) : ℝ) = #A * #B * #C := by simp [mul_assoc]
  have hToRealEqENNReal : (0 : ℝ) < #A := by exact_mod_cast hA.card_pos
  have hToRealEqENNReal_2 : (0 : ℝ) < #B := by exact_mod_cast hB.card_pos
  have hCPos : (0 : ℝ) < #C := by exact_mod_cast hC.card_pos
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hA.card_pos.trans_le hAN
  have hNpos : (0 : ℝ) < N := by linarith
  set m := Real.log N with hMEqAdd
  have hκη : 0 < κ * η := mul_pos hκ hη
  have hMulEqDivLeIff : 60 ≤ κ * η * m := by rw [div_le_iff₀ hκη] at hm; linarith
  have hm0 : 0 < m := by have := div_pos (by norm_num : (0 : ℝ) < 60) hκη; linarith
  have hMulLeOne_4 : 0 < η * m := mul_pos hη hm0
  set T := Real.exp (η * m) / 10 with hTdef
  have hT : 0 < T := by positivity
  have hLogBound_37 : Real.log T = η * m - Real.log 10 := by
    rw [hTdef, Real.log_div (Real.exp_pos _).ne' (by norm_num), Real.log_exp]
  have hSetoid_2 : (0 : ℝ) < R₀ := by exact_mod_cast hR₀
  have hLogIdentity_360 : Real.log (10 * R₀) = Real.log 10 + Real.log R₀ := Real.log_mul (by norm_num) hSetoid_2.ne'
  have hLogLePow_15 : 0 ≤ Real.log R₀ := Real.log_nonneg (by exact_mod_cast hR₀)
  set δ := η * m - Real.log (10 * R₀) with hAddIdentity_8
  have hδ : 9 / 10 * (η * m) ≤ δ := by rw [hAddIdentity_8]; linarith
  have hValueNonneg : 0 < δ := by linarith
  have hTBound_4 : δ ≤ Real.log T := by rw [hLogBound_37, hAddIdentity_8, hLogIdentity_360]; linarith
  have hPowEqLam : (N : ℝ) ^ (-η) = Real.exp (-(η * m)) := by
    rw [Real.rpow_def_of_pos hNpos]; congr 1; ring
  have hmem : ∀ ω ∈ A ×ˢ B ×ˢ C, ω.1 ∈ A ∧ ω.2.1 ∈ B ∧ ω.2.2 ∈ C := fun ω h => by simpa using h
  have htop : ∀ x y : K, Quotient.mk (⊤ : Setoid K) x = Quotient.mk ⊤ y := fun _ _ => Quotient.sound trivial
  obtain ⟨hSetoid_10, hSetoid_11⟩ : ∃ f : K × K × K → ℕ,
      ∀ ω, f ω = corollariesSumProduct_4 (A ×ˢ B ×ˢ C) (fun ω => ω.1 + ω.2.1) ω := ⟨_, fun _ => rfl⟩
  obtain ⟨hSetoid_12, hSetoid_9⟩ : ∃ f : K × K × K → ℕ,
      ∀ ω, f ω = corollariesSumProduct_4 (A ×ˢ B ×ˢ C) (fun ω => ω.1 * ω.2.2) ω := ⟨_, fun _ => rfl⟩
  obtain ⟨hSetoid_13, hSetoid_8⟩ : ∃ f : K × K × K → ℕ,
      ∀ ω, f ω = corollariesSumProduct_4 (A ×ˢ B ×ˢ C) (fun ω => (Quotient.mk setoidInProof_21 ω.2.2, ω.1 * ω.2.2)) ω := ⟨_, fun _ => rfl⟩
  obtain ⟨hSetoid_5, hSetoid_7⟩ : ∃ f : MvPolynomialSmallAevalIsLeftData K → K × K × K → ℕ, ∀ τ ω,
      f τ ω = corollariesSumProduct_4 (τ.A' ×ˢ B ×ˢ C) (fun ω => (ω.1 + ω.2.1, existsPresheafStalk P τ.n ω.1)) ω := ⟨_, fun _ _ => rfl⟩
  obtain ⟨hSetoid_4, hSetoid_6⟩ : ∃ f : MvPolynomialSmallAevalIsLeftData K → K × K × K → ℕ, ∀ τ ω,
      f τ ω = corollariesSumProduct_4 (τ.A' ×ˢ B ×ˢ C)
        (fun ω => (ω.1 * ω.2.2, Quotient.mk τ.lam ω.1, Quotient.mk τ.mu ω.2.2)) ω := ⟨_, fun _ _ => rfl⟩
  have nonnegativeLeMax : ∀ g : K × K × K → ℝ, ∑ ω ∈ A ×ˢ B ×ˢ C, g ω = ∑ τ ∈ L, ∑ ω ∈ τ.A' ×ˢ B ×ˢ C, g ω := by
    intro g
    have hU : A ×ˢ B ×ˢ C = L.biUnion fun τ => τ.A' ×ˢ B ×ˢ C := by
      ext ⟨a, b, c⟩
      simp only [mem_product, mem_biUnion]
      rw [← hcover, mem_biUnion]
      constructor
      · rintro ⟨⟨τ, hτ, ha⟩, hb, hc⟩
        exact ⟨τ, hτ, ha, hb, hc⟩
      · rintro ⟨τ, hτ, ha, hb, hc⟩
        exact ⟨⟨τ, hτ, ha⟩, hb, hc⟩
    rw [hU, Finset.sum_biUnion]
    intro τ hτ τ' hτ' hNeInProof
    exact Finset.disjoint_product.mpr (Or.inl (hdisj hτ hτ' hNeInProof))
  have hsub : ∀ τ ∈ L, τ.A' ×ˢ B ×ˢ C ⊆ A ×ˢ B ×ˢ C :=
    fun τ hτ => Finset.product_subset_product_left (hL τ hτ).1.1
  have hMatrixNonneg_4 : ∀ τ ∈ L, ∀ ω ∈ τ.A' ×ˢ B ×ˢ C, 1 ≤ hSetoid_5 τ ω ∧ hSetoid_5 τ ω ≤ hSetoid_10 ω := by
    intro τ hτ ω hω
    rw [hSetoid_7, hSetoid_11]
    exact ⟨oneBound_276 _ hω, cardLeCardMemFilterLe (hsub τ hτ) _ _ ω fun ω' _ h => congrArg Prod.fst h⟩
  have hByIdentity_561 : ∀ τ ∈ L, ∀ ω ∈ τ.A' ×ˢ B ×ˢ C, 1 ≤ hSetoid_4 τ ω ∧ hSetoid_4 τ ω ≤ hSetoid_12 ω := by
    intro τ hτ ω hω
    rw [hSetoid_6, hSetoid_9]
    exact ⟨oneBound_276 _ hω, cardLeCardMemFilterLe (hsub τ hτ) _ _ ω fun ω' _ h => congrArg Prod.fst h⟩
  have hmiss_2 : ∀ τ ∈ L, τ.SizesCondition P → ∀ ω ∈ τ.A' ×ˢ B ×ˢ C, hSetoid_5 τ ω ≤ #C := by
    intro τ hτ hd ω hω
    obtain ⟨a₀, b₀, c₀⟩ := ω
    obtain ⟨ha, hb, hc⟩ : a₀ ∈ τ.A' ∧ b₀ ∈ B ∧ c₀ ∈ C := by simpa using hω
    rw [hSetoid_7]
    unfold corollariesSumProduct_4
    refine (Finset.card_le_card (?_ : _ ⊆ {a₀} ×ˢ {b₀} ×ˢ C)).trans (by simp)
    rintro ⟨a, b, c⟩ h
    simp only [mem_filter, mem_product, mem_singleton, Prod.mk.injEq] at h ⊢
    have haaImpl : a = a₀ := hd a h.1.1 a₀ ha h.2.2
    subst haaImpl
    exact ⟨rfl, add_left_cancel h.2.1, h.1.2.2⟩
  have hrx : ∀ τ ∈ L, ∀ ω, hSetoid_4 τ ω = #B * τ.submatrixInProof C ω.1 ω.2.2 := fun τ _ ω => by
    rw [hSetoid_6, quotientEqSubmatrix]
  have hstart : (MvPolynomialSmallAevalIsLeftData.rangeIdentity_5 A n₀ setoidInProof_21).logInProof P B C = (∑ ω ∈ A ×ˢ B ×ˢ C, (Real.log (hSetoid_10 ω) +
      Real.log (hSetoid_13 ω) - Real.log #C - Real.log #B)) / #(A ×ˢ B ×ˢ C) := by
    rw [logIdentity_70 P B C _ hC0Impl]
    simp only [MvPolynomialSmallAevalIsLeftData.rangeIdentity_5]
    congr 1
    refine Finset.sum_congr rfl fun ω hω => ?_
    rw [hSetoid_11, hSetoid_8, cardFilterCongrEq (fun ω => (ω.1 + ω.2.1, existsPresheafStalk P n₀ ω.1)) (fun ω => ω.1 + ω.2.1) ω,
      cardFilterCongrEq (fun ω => (ω.1 * ω.2.2, Quotient.mk (⊤ : Setoid K) ω.1, Quotient.mk setoidInProof_21 ω.2.2))
        (fun ω => (Quotient.mk setoidInProof_21 ω.2.2, ω.1 * ω.2.2)) ω]
    · intro ω' _
      simp only [Prod.mk.injEq, htop ω'.1 ω.1, true_and]
      exact and_comm
    · intro ω' hScIdentity_4
      simp only [Prod.mk.injEq, hres ω'.1 (hmem ω' hScIdentity_4).1 ω.1 (hmem ω hω).1, and_true]
  have hLogEqSum : ∑ τ ∈ L, (#τ.A' / #A : ℝ) * τ.logInProof P B C = (∑ τ ∈ L, ∑ ω ∈ τ.A' ×ˢ B ×ˢ C,
      (Real.log (hSetoid_5 τ ω) + Real.log (hSetoid_4 τ ω) - Real.log #C - Real.log #B)) / #(A ×ˢ B ×ˢ C) := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun τ hτ => ?_
    rw [logIdentity_70 P B C τ hC0Impl]
    simp only [← hSetoid_7, ← hSetoid_6]
    have hA' : (0 : ℝ) < #τ.A' := by exact_mod_cast (hL τ hτ).1.2.1.card_pos
    simp only [card_product, Nat.cast_mul]
    field_simp
  rw [matrixEqLog_8] at hmuImpl
  simp only [← hSetoid_9, ← hSetoid_8] at hmuImpl
  have hLamIdentity_8 : (MvPolynomialSmallAevalIsLeftData.rangeIdentity_5 A n₀ setoidInProof_21).contDiffAtIdentity P B C ≤ 6 * m := by
    have hP := matrixInProof_213 hProductIdentity
    have hb : ∀ {α β : Type} (X : K × K × K → α) (Y : K × K × K → β) (t : Finset α) (M : ℝ),
        (∀ ω ∈ A ×ˢ B ×ˢ C, X ω ∈ t) → (#t : ℝ) ≤ M →
        (matrixInProof_18.iocLeB (A ×ˢ B ×ˢ C)).suppInProof X Y ≤ Real.log M := by
      intro α β X Y t M hX hM
      obtain ⟨-, h1, h2, -⟩ := hE (matrixInProof_18.iocLeB (A ×ˢ B ×ˢ C)) X Y Y hP
      have hsub : (A ×ˢ B ×ˢ C).image X ⊆ t := by
        intro x hx
        obtain ⟨ω, hω, rfl⟩ := Finset.mem_image.mp hx
        exact hX ω hω
      have hpos : (0 : ℝ) < #((A ×ˢ B ×ˢ C).image X) := by exact_mod_cast (hProductIdentity.image X).card_pos
      refine h1.trans (h2.trans (Real.log_le_log hpos ?_))
      exact (by exact_mod_cast Finset.card_le_card hsub : (#((A ×ˢ B ×ˢ C).image X) : ℝ) ≤ #t).trans hM
    have hMulBound_56 : (#A : ℝ) ≤ N := by exact_mod_cast hAN
    have hSetoid : (#B : ℝ) ≤ N := by exact_mod_cast hBN
    have hFieldIdentity_5 : (#C : ℝ) ≤ N := by exact_mod_cast hCNImpl
    have hAC : (#(A * C) : ℝ) ≤ N * N := by
      calc (#(A * C) : ℝ) ≤ #A * #C := by exact_mod_cast Finset.card_mul_le
        _ ≤ N * N := by gcongr
    have hLogEqLogMul : Real.log (N * N) = 2 * m := by rw [Real.log_mul hNpos.ne' hNpos.ne']; ring
    unfold MvPolynomialSmallAevalIsLeftData.contDiffAtIdentity MvPolynomialSmallAevalIsLeftData.castGtNeSec
    simp only [MvPolynomialSmallAevalIsLeftData.rangeIdentity_5]
    have t1 := hb (fun ω => ω.1) (fun ω => existsPresheafStalk P n₀ ω.1) A N (fun ω h => (hmem ω h).1) hMulBound_56
    have t2 := hb (fun ω => ω.2.1) (fun ω => existsPresheafStalk P n₀ ω.2.1) B N (fun ω h => (hmem ω h).2.1) hSetoid
    have t3Impl := hb (fun ω => ω.1) (fun ω => Quotient.mk (⊤ : Setoid K) ω.1) A N (fun ω h => (hmem ω h).1) hMulBound_56
    have univPiFinset := hb (fun ω => ω.2.2) (fun ω => Quotient.mk setoidInProof_21 ω.2.2) C N (fun ω h => (hmem ω h).2.2) hFieldIdentity_5
    have ltOfLeOfNeSubAddCancel := hb (fun ω => ω.1 * ω.2.2) (fun ω => Quotient.mk (Setoid.comap Prod.snd setoidInProof_21) (ω.1, ω.2.2)) (A * C)
      (N * N) (fun ω h => Finset.mul_mem_mul (hmem ω h).1 (hmem ω h).2.2) hAC
    rw [hLogEqLogMul] at ltOfLeOfNeSubAddCancel
    linarith
  have hPowIdentity_384 : (#{ω ∈ A ×ˢ B ×ˢ C | (hSetoid_10 ω : ℝ) ≤ #C * T} : ℝ) ≤ #(A ×ˢ B ×ˢ C) / 10 := by
    simp only [hSetoid_11]
    refine (mulBoundInProof_361 _ (A + B) _
      (fun ω hω => Finset.add_mem_add (hmem ω hω).1 (hmem ω hω).2.1) (by positivity)).trans ?_
    rw [hMulAssocIdentity_2]
    calc (#(A + B) : ℝ) * (#C * T) ≤ (#A * #B * (N : ℝ) ^ (-η)) * (#C * T) :=
          mul_le_mul_of_nonneg_right hsum (by positivity)
      _ = #A * #B * #C * (Real.exp (-(η * m)) * Real.exp (η * m)) / 10 := by rw [hPowEqLam, hTdef]; ring
      _ = #A * #B * #C / 10 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
  have hMulEqBy_120 : (#{ω ∈ A ×ˢ B ×ˢ C | (hSetoid_12 ω : ℝ) ≤ #B * T} : ℝ) ≤ #(A ×ˢ B ×ˢ C) / 10 := by
    simp only [hSetoid_9]
    refine (mulBoundInProof_361 _ (A * C) _
      (fun ω hω => Finset.mul_mem_mul (hmem ω hω).1 (hmem ω hω).2.2) (by positivity)).trans ?_
    rw [hMulAssocIdentity_2]
    calc (#(A * C) : ℝ) * (#B * T) ≤ (#A * #C * (N : ℝ) ^ (-η)) * (#B * T) :=
          mul_le_mul_of_nonneg_right hprodImpl (by positivity)
      _ = #A * #B * #C * (Real.exp (-(η * m)) * Real.exp (η * m)) / 10 := by rw [hPowEqLam, hTdef]; ring
      _ = #A * #B * #C / 10 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
  have hLogIdentity_261 : ∀ {x y : ℕ}, 1 ≤ x → x ≤ y → Real.log x ≤ Real.log y := fun hx hxy =>
    Real.log_le_log (by exact_mod_cast hx) (by exact_mod_cast hxy)
  have he : ∀ τ ∈ L, ∀ ω ∈ τ.A' ×ˢ B ×ˢ C, 0 ≤ Real.log (hSetoid_10 ω) - Real.log (hSetoid_5 τ ω) ∧
      0 ≤ Real.log (hSetoid_12 ω) - Real.log (hSetoid_4 τ ω) := fun τ hτ ω hω =>
    ⟨sub_nonneg.mpr (hLogIdentity_261 (hMatrixNonneg_4 τ hτ ω hω).1 (hMatrixNonneg_4 τ hτ ω hω).2),
      sub_nonneg.mpr (hLogIdentity_261 (hByIdentity_561 τ hτ ω hω).1 (hByIdentity_561 τ hτ ω hω).2)⟩
  have coreInProof_95 : ∀ τ ∈ L, (#(τ.A' ×ˢ B ×ˢ C) : ℝ) ≤ ∑ ω ∈ τ.A' ×ˢ B ×ˢ C,
      ((if (hSetoid_10 ω : ℝ) ≤ #C * T then (1 : ℝ) else 0) + 2 * (if (hSetoid_12 ω : ℝ) ≤ #B * T then (1 : ℝ) else 0) +
        2 / δ * ((Real.log (hSetoid_10 ω) - Real.log (hSetoid_5 τ ω)) +
          (Real.log (hSetoid_12 ω) - Real.log (hSetoid_4 τ ω)))) := by
    intro τ hτ
    have hg1 : ∀ ω, 0 ≤ (if (hSetoid_10 ω : ℝ) ≤ #C * T then (1 : ℝ) else 0) := fun ω => by split_ifs <;> norm_num
    have hg2 : ∀ ω, 0 ≤ (if (hSetoid_12 ω : ℝ) ≤ #B * T then (1 : ℝ) else 0) := fun ω => by split_ifs <;> norm_num
    rcases (hL τ hτ).2.2 with hd | hx
    · rw [Finset.card_eq_sum_ones, Nat.cast_sum]
      refine Finset.sum_le_sum fun ω hω => ?_
      obtain ⟨he1, he2Impl⟩ := he τ hτ ω hω
      have hpos : 0 ≤ 2 / δ * ((Real.log (hSetoid_10 ω) - Real.log (hSetoid_5 τ ω)) +
          (Real.log (hSetoid_12 ω) - Real.log (hSetoid_4 τ ω))) := by positivity
      by_cases h1 : (hSetoid_10 ω : ℝ) ≤ #C * T
      · simp only [h1, ↓reduceIte]
        linarith [hg2 ω]
      · push Not at h1
        have hl1Impl : Real.log (#C * T) < Real.log (hSetoid_10 ω) := Real.log_lt_log (by positivity) h1
        rw [Real.log_mul hCPos.ne' hT.ne'] at hl1Impl
        have hl2Impl : Real.log (hSetoid_5 τ ω) ≤ Real.log #C := hLogIdentity_261 (hMatrixNonneg_4 τ hτ ω hω).1 (hmiss_2 τ hτ hd ω hω)
        have hEvalIdentity_3 : δ ≤ (Real.log (hSetoid_10 ω) - Real.log (hSetoid_5 τ ω)) +
            (Real.log (hSetoid_12 ω) - Real.log (hSetoid_4 τ ω)) := by linarith
        have h2 : 2 ≤ 2 / δ * ((Real.log (hSetoid_10 ω) - Real.log (hSetoid_5 τ ω)) +
            (Real.log (hSetoid_12 ω) - Real.log (hSetoid_4 τ ω))) := by
          rw [div_mul_eq_mul_div, le_div_iff₀ hValueNonneg]
          linarith
        linarith [hg1 ω, hg2 ω]
    · have hx' : (#(τ.A' ×ˢ B ×ˢ C) : ℝ) ≤
          2 * #{ω ∈ τ.A' ×ˢ B ×ˢ C | τ.submatrixInProof C ω.1 ω.2.2 < R₀} := by
        rw [card_product, card_product, ← mul_assoc]
        exact_mod_cast hx
      refine hx'.trans ?_
      rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.mul_sum]
      have hnn : ∀ ω ∈ τ.A' ×ˢ B ×ˢ C, 0 ≤ 2 * ((if (hSetoid_12 ω : ℝ) ≤ #B * T then (1 : ℝ) else 0) +
          1 / δ * ((Real.log (hSetoid_10 ω) - Real.log (hSetoid_5 τ ω)) +
            (Real.log (hSetoid_12 ω) - Real.log (hSetoid_4 τ ω)))) := fun ω hω => by
        obtain ⟨he1, he2Impl⟩ := he τ hτ ω hω
        have := hg2 ω
        positivity
      calc ∑ ω ∈ τ.A' ×ˢ B ×ˢ C with τ.submatrixInProof C ω.1 ω.2.2 < R₀, 2 * ((1 : ℕ) : ℝ)
          ≤ ∑ ω ∈ τ.A' ×ˢ B ×ˢ C with τ.submatrixInProof C ω.1 ω.2.2 < R₀,
              2 * ((if (hSetoid_12 ω : ℝ) ≤ #B * T then (1 : ℝ) else 0) +
                1 / δ * ((Real.log (hSetoid_10 ω) - Real.log (hSetoid_5 τ ω)) +
                  (Real.log (hSetoid_12 ω) - Real.log (hSetoid_4 τ ω)))) := by
            refine Finset.sum_le_sum fun ω hScIdentity_4 => ?_
            obtain ⟨hω, hlt⟩ := Finset.mem_filter.mp hScIdentity_4
            obtain ⟨he1, he2Impl⟩ := he τ hτ ω hω
            have hpos : 0 ≤ 1 / δ * ((Real.log (hSetoid_10 ω) - Real.log (hSetoid_5 τ ω)) +
                (Real.log (hSetoid_12 ω) - Real.log (hSetoid_4 τ ω))) := by positivity
            by_cases h2 : (hSetoid_12 ω : ℝ) ≤ #B * T
            · simp only [h2, ↓reduceIte]
              push_cast
              linarith
            · push Not at h2
              have hl1Impl : Real.log (#B * T) < Real.log (hSetoid_12 ω) := Real.log_lt_log (by positivity) h2
              rw [Real.log_mul hToRealEqENNReal_2.ne' hT.ne'] at hl1Impl
              have hlt' : (hSetoid_4 τ ω : ℝ) < #B * R₀ := by
                rw [hrx τ hτ ω]
                push_cast
                exact mul_lt_mul_of_pos_left (by exact_mod_cast hlt) hToRealEqENNReal_2
              have hl2Impl : Real.log (hSetoid_4 τ ω) < Real.log (#B * R₀) :=
                Real.log_lt_log (by exact_mod_cast (hByIdentity_561 τ hτ ω hω).1) hlt'
              rw [Real.log_mul hToRealEqENNReal_2.ne' hSetoid_2.ne'] at hl2Impl
              have hEvalIdentity_3 : δ ≤ (Real.log (hSetoid_10 ω) - Real.log (hSetoid_5 τ ω)) +
                  (Real.log (hSetoid_12 ω) - Real.log (hSetoid_4 τ ω)) := by
                rw [hAddIdentity_8, hLogIdentity_360]
                linarith
              have h3 : 1 ≤ 1 / δ * ((Real.log (hSetoid_10 ω) - Real.log (hSetoid_5 τ ω)) +
                  (Real.log (hSetoid_12 ω) - Real.log (hSetoid_4 τ ω))) := by
                rw [div_mul_eq_mul_div, le_div_iff₀ hValueNonneg]
                linarith
              push_cast
              linarith [hg2 ω]
        _ ≤ ∑ ω ∈ τ.A' ×ˢ B ×ˢ C, 2 * ((if (hSetoid_12 ω : ℝ) ≤ #B * T then (1 : ℝ) else 0) +
                1 / δ * ((Real.log (hSetoid_10 ω) - Real.log (hSetoid_5 τ ω)) +
                  (Real.log (hSetoid_12 ω) - Real.log (hSetoid_4 τ ω)))) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun ω hω _ => hnn ω hω
        _ ≤ _ := by
            refine Finset.sum_le_sum fun ω _ => ?_
            rw [mul_add, ← mul_assoc, mul_one_div]
            linarith [hg1 ω]
  have hFactorialEqBy : (#(A ×ˢ B ×ˢ C) : ℝ) ≤ #(A ×ˢ B ×ˢ C) / 10 + 2 * (#(A ×ˢ B ×ˢ C) / 10) +
      2 / δ * ∑ τ ∈ L, ∑ ω ∈ τ.A' ×ˢ B ×ˢ C, ((Real.log (hSetoid_10 ω) - Real.log (hSetoid_5 τ ω)) +
        (Real.log (hSetoid_12 ω) - Real.log (hSetoid_4 τ ω))) := by
    have h1 : ∑ ω ∈ A ×ˢ B ×ˢ C, (if (hSetoid_10 ω : ℝ) ≤ #C * T then (1 : ℝ) else 0) ≤ #(A ×ˢ B ×ˢ C) / 10 := by
      rw [Finset.sum_boole]
      exact hPowIdentity_384
    have h2 : ∑ ω ∈ A ×ˢ B ×ˢ C, (if (hSetoid_12 ω : ℝ) ≤ #B * T then (1 : ℝ) else 0) ≤ #(A ×ˢ B ×ˢ C) / 10 := by
      rw [Finset.sum_boole]
      exact hMulEqBy_120
    rw [nonnegativeLeMax] at h1 h2
    calc (#(A ×ˢ B ×ˢ C) : ℝ) = ∑ τ ∈ L, (#(τ.A' ×ˢ B ×ˢ C) : ℝ) := by
          rw [Finset.card_eq_sum_ones, Nat.cast_sum, nonnegativeLeMax]
          simp
      _ ≤ _ := Finset.sum_le_sum coreInProof_95
      _ = ∑ τ ∈ L, ∑ ω ∈ τ.A' ×ˢ B ×ˢ C, (if (hSetoid_10 ω : ℝ) ≤ #C * T then (1 : ℝ) else 0) +
          2 * ∑ τ ∈ L, ∑ ω ∈ τ.A' ×ˢ B ×ˢ C, (if (hSetoid_12 ω : ℝ) ≤ #B * T then (1 : ℝ) else 0) +
          2 / δ * ∑ τ ∈ L, ∑ ω ∈ τ.A' ×ˢ B ×ˢ C, ((Real.log (hSetoid_10 ω) - Real.log (hSetoid_5 τ ω)) +
            (Real.log (hSetoid_12 ω) - Real.log (hSetoid_4 τ ω))) := by
          simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      _ ≤ _ := by gcongr
  have hSeq : ∑ τ ∈ L, ∑ ω ∈ τ.A' ×ˢ B ×ˢ C, ((Real.log (hSetoid_10 ω) - Real.log (hSetoid_5 τ ω)) +
        (Real.log (hSetoid_12 ω) - Real.log (hSetoid_4 τ ω))) =
      ∑ ω ∈ A ×ˢ B ×ˢ C, (Real.log (hSetoid_10 ω) + Real.log (hSetoid_13 ω) - Real.log #C - Real.log #B) -
      ∑ τ ∈ L, ∑ ω ∈ τ.A' ×ˢ B ×ˢ C,
        (Real.log (hSetoid_5 τ ω) + Real.log (hSetoid_4 τ ω) - Real.log #C - Real.log #B) +
      ∑ ω ∈ A ×ˢ B ×ˢ C, (Real.log (hSetoid_12 ω) - Real.log (hSetoid_13 ω)) := by
    rw [nonnegativeLeMax (fun ω => Real.log (hSetoid_10 ω) + Real.log (hSetoid_13 ω) - Real.log #C - Real.log #B),
      nonnegativeLeMax (fun ω => Real.log (hSetoid_12 ω) - Real.log (hSetoid_13 ω)), ← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ω _ => ?_
    ring
  rw [hstart, hLogEqSum] at hPowLeJ_5
  set S := ∑ τ ∈ L, ∑ ω ∈ τ.A' ×ˢ B ×ˢ C, ((Real.log (hSetoid_10 ω) - Real.log (hSetoid_5 τ ω)) +
    (Real.log (hSetoid_12 ω) - Real.log (hSetoid_4 τ ω))) with hSdef
  have hRangeIdentityIdentity_5 : η / 70 * (MvPolynomialSmallAevalIsLeftData.rangeIdentity_5 A n₀ setoidInProof_21).contDiffAtIdentity P B C ≤ η / 70 * (6 * m) :=
    mul_le_mul_of_nonneg_left hLamIdentity_8 (by positivity)
  have hLogEqBy_343 : S / #(A ×ˢ B ×ˢ C) ≤ η * m / 10 + 4 * Real.log 2 / κ := by
    rw [hSeq, add_div, sub_div]
    linarith
  have hS : S ≤ #(A ×ˢ B ×ˢ C) * (η * m / 10 + 4 * Real.log 2 / κ) := by
    rw [div_le_iff₀ hValuePos_45] at hLogEqBy_343
    linarith
  have h1 : 7 / 10 * #(A ×ˢ B ×ˢ C) ≤ 2 / δ * (#(A ×ˢ B ×ˢ C) * (η * m / 10 + 4 * Real.log 2 / κ)) :=
    (by linarith : 7 / 10 * (#(A ×ˢ B ×ˢ C) : ℝ) ≤ 2 / δ * S).trans
      (mul_le_mul_of_nonneg_left hS (by positivity))
  have h3 : 7 / 10 * δ ≤ 2 * (η * m / 10 + 4 * Real.log 2 / κ) := by
    have h1Impl : (#(A ×ˢ B ×ˢ C) : ℝ) * (7 / 10) ≤
        #(A ×ˢ B ×ˢ C) * (2 * (η * m / 10 + 4 * Real.log 2 / κ) / δ) := by
      calc _ = 7 / 10 * (#(A ×ˢ B ×ˢ C) : ℝ) := by ring
        _ ≤ _ := h1
        _ = _ := by ring
    have := le_of_mul_le_mul_left h1Impl hValuePos_45
    rwa [le_div_iff₀ hValueNonneg] at this
  have h5 := mul_le_mul_of_nonneg_right h3 hκ.le
  have h6Impl : 2 * (η * m / 10 + 4 * Real.log 2 / κ) * κ = η * m * κ / 5 + 8 * Real.log 2 := by
    field_simp
    ring
  have h7 : 9 / 10 * (η * m) * κ ≤ δ * κ := mul_le_mul_of_nonneg_right hδ hκ.le
  have h8Impl : κ * η * m = η * m * κ := by ring
  have hLogIdentity_3 : Real.log 2 < 0.7 := by have := Real.log_two_lt_d9; linarith
  linarith

end Corollaries.SumProduct
