module
public import P.EffectiveVojtaInequality.SumProductEstimates.Count2

@[expose] public section

noncomputable section
namespace Corollaries.SumProduct.UniformConcaveOnNegMulLogTheory
open Finset Real
open scoped Classical

theorem negMulLogBound {ι : Type} (s : Finset ι) (q : ι → ℝ) (k : ℕ) (hq : ∀ i ∈ s, 0 ≤ q i)
    (hk : #s ≤ k) :
    ∑ i ∈ s, negMulLog (q i) ≤ negMulLog (∑ i ∈ s, q i) + (∑ i ∈ s, q i) * Real.log k := by
  set Q := ∑ i ∈ s, q i with hQ
  have hAevalGtElim : 0 ≤ Q := Finset.sum_nonneg hq
  rcases hAevalGtElim.eq_or_lt with h0 | hpos
  · have hz : ∀ i ∈ s, q i = 0 := (Finset.sum_eq_zero_iff_of_nonneg hq).1 h0.symm
    rw [Finset.sum_congr rfl fun i hi => by rw [hz i hi], ← h0]
    simp
  have hNeInProof : s.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    simp [hQ, h] at hpos
  have hcard : (0 : ℝ) < #s := by exact_mod_cast hNeInProof.card_pos
  have hJImpl : ∑ i ∈ s, (1 / (#s : ℝ)) • negMulLog (q i / Q) ≤
      negMulLog (∑ i ∈ s, (1 / (#s : ℝ)) • (q i / Q)) :=
    Real.concaveOn_negMulLog.le_map_sum (fun _ _ => by positivity)
      (by rw [Finset.sum_const, nsmul_eq_mul]; field_simp)
      (fun i hi => Set.mem_Ici.2 (div_nonneg (hq i hi) hpos.le))
  have hInrMembership : ∑ i ∈ s, (1 / (#s : ℝ)) • (q i / Q) = 1 / #s := by
    simp only [smul_eq_mul, ← Finset.mul_sum, ← Finset.sum_div, ← hQ, div_self hpos.ne', mul_one]
  rw [hInrMembership] at hJImpl
  simp only [smul_eq_mul, ← Finset.mul_sum] at hJImpl
  have differentiableOnEqExp : ∑ i ∈ s, negMulLog (q i / Q) ≤ Real.log #s := by
    have h1 : negMulLog (1 / (#s : ℝ)) = 1 / #s * Real.log #s := by
      simp [negMulLog, Real.log_inv]
    rw [h1] at hJImpl
    exact le_of_mul_le_mul_left hJImpl (by positivity)
  have hexpImpl : ∀ i ∈ s, negMulLog (q i) = q i / Q * negMulLog Q + Q * negMulLog (q i / Q) := by
    intro i _
    rw [← negMulLog_mul]
    congr 1
    field_simp
  rw [Finset.sum_congr rfl hexpImpl, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, ← Finset.sum_div,
    ← hQ, div_self hpos.ne', one_mul]
  have hk' : Real.log #s ≤ Real.log k :=
    Real.log_le_log hcard (by exact_mod_cast hk)
  nlinarith

theorem negMulLogBound_2 {g h : ℝ} (hg : 0 ≤ g) (hh : 0 ≤ h) :
    negMulLog (g + h) ≤ negMulLog g + negMulLog h := by
  simp only [negMulLog]
  have h1 : g * Real.log g ≤ g * Real.log (g + h) := by
    rcases hg.eq_or_lt with h0 | h0
    · simp [← h0]
    · exact mul_le_mul_of_nonneg_left (Real.log_le_log h0 (by linarith)) hg
  have h2 : h * Real.log h ≤ h * Real.log (g + h) := by
    rcases hh.eq_or_lt with h0 | h0
    · simp [← h0]
    · exact mul_le_mul_of_nonneg_left (Real.log_le_log h0 (by linarith)) hh
  nlinarith

namespace matrixInProof_18
variable {Ω α β : Type}

theorem addIdentity_1121 (μ : Corollaries.SumProduct.matrixInProof_18 Ω) (P E : Ω → Prop) :
    μ.arithmeticOrder P = μ.arithmeticOrder (fun ω => P ω ∧ E ω) + μ.arithmeticOrder (fun ω => P ω ∧ ¬ E ω) := by
  simp only [Corollaries.SumProduct.matrixInProof_18.arithmeticOrder]
  rw [← Finset.sum_filter_add_sum_filter_not (μ.supp.filter P) E, Finset.filter_filter, Finset.filter_filter]

theorem suppIdentity_27 (μ : Corollaries.SumProduct.matrixInProof_18 Ω) (E : Ω → Prop) (Y : Ω → β) :
    ∑ y ∈ μ.supp.image Y, μ.arithmeticOrder (fun ω => E ω ∧ Y ω = y) = μ.arithmeticOrder E := by
  simp only [Corollaries.SumProduct.matrixInProof_18.arithmeticOrder]
  rw [← Finset.sum_fiberwise_of_maps_to (s := μ.supp.filter E) (t := μ.supp.image Y) (g := Y)
    (fun ω hω => Finset.mem_image_of_mem Y (Finset.mem_filter.1 hω).1)]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.filter_filter]

theorem oneIdentity_384 (μ : Corollaries.SumProduct.matrixInProof_18 Ω) (hμ : μ.SuppCondition) : μ.arithmeticOrder (fun _ => True) = 1 := by
  simp only [Corollaries.SumProduct.matrixInProof_18.arithmeticOrder]
  rw [Finset.filter_true_of_mem fun _ _ => trivial]
  exact hμ.2

theorem unfoldMatrixGt_2 {γ : Type} (μ : Corollaries.SumProduct.matrixInProof_18 Ω) (X : Ω → α) (e : α → γ)
    (he : Function.Injective e) : μ.existsNeZeroInjective (fun ω => e (X ω)) = μ.existsNeZeroInjective X := by
  simp only [Corollaries.SumProduct.matrixInProof_18.existsNeZeroInjective]
  have himgImpl : μ.supp.image (fun ω => e (X ω)) = (μ.supp.image X).image e := by
    rw [Finset.image_image]; rfl
  rw [himgImpl, Finset.sum_image fun x _ y _ h => he h]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [he.eq_iff]

theorem suppLeNegMulLog (μ : Corollaries.SumProduct.matrixInProof_18 Ω) (hμ : μ.SuppCondition) (X : Ω → α) (Y : Ω → β)
    (E : Ω → Prop) (y : β) (k : ℕ) (hk : #((μ.supp.filter fun ω => E ω ∧ Y ω = y).image X) ≤ k) :
    ∑ v ∈ (μ.supp.image fun ω => (X ω, Y ω)).filter (fun v => v.2 = y),
        negMulLog (μ.arithmeticOrder fun ω => (X ω, Y ω) = v ∧ E ω) ≤
      negMulLog (μ.arithmeticOrder fun ω => E ω ∧ Y ω = y) + μ.arithmeticOrder (fun ω => E ω ∧ Y ω = y) * Real.log k := by
  set F := (μ.supp.image fun ω => (X ω, Y ω)).filter (fun v => v.2 = y) with hF
  set V := (μ.supp.filter fun ω => E ω ∧ Y ω = y).image X with hV
  set s := F.filter fun v => v.1 ∈ V with hs
  have hzeroImpl : ∀ v ∈ F, v ∉ s → (μ.arithmeticOrder fun ω => (X ω, Y ω) = v ∧ E ω) = 0 := by
    intro v hFInProof_2 hvs
    simp only [Corollaries.SumProduct.matrixInProof_18.arithmeticOrder]
    refine Finset.sum_eq_zero fun ω hω => ?_
    exfalso
    obtain ⟨hω, hvImpl, hE⟩ := by simpa using hω
    apply hvs
    rw [hs, Finset.mem_filter]
    refine ⟨hFInProof_2, ?_⟩
    have hy : v.2 = y := (Finset.mem_filter.1 hFInProof_2).2
    rw [hV, Finset.mem_image]
    refine ⟨ω, Finset.mem_filter.2 ⟨hω, hE, ?_⟩, ?_⟩
    · rw [← hy, ← hvImpl]
    · rw [← hvImpl]
  have hsub : s ⊆ F := Finset.filter_subset _ _
  have h1 : ∑ v ∈ F, negMulLog (μ.arithmeticOrder fun ω => (X ω, Y ω) = v ∧ E ω) =
      ∑ v ∈ s, negMulLog (μ.arithmeticOrder fun ω => (X ω, Y ω) = v ∧ E ω) :=
    (Finset.sum_subset hsub fun v hFInProof_2 hvs => by rw [hzeroImpl v hFInProof_2 hvs, negMulLog_zero]).symm
  have h2 : ∑ v ∈ F, (μ.arithmeticOrder fun ω => (X ω, Y ω) = v ∧ E ω) =
      ∑ v ∈ s, (μ.arithmeticOrder fun ω => (X ω, Y ω) = v ∧ E ω) :=
    (Finset.sum_subset hsub fun v hFInProof_2 hvs => hzeroImpl v hFInProof_2 hvs).symm
  have h3 : ∑ v ∈ F, (μ.arithmeticOrder fun ω => (X ω, Y ω) = v ∧ E ω) = μ.arithmeticOrder fun ω => E ω ∧ Y ω = y := by
    simp only [Corollaries.SumProduct.matrixInProof_18.arithmeticOrder]
    rw [← Finset.sum_fiberwise_of_maps_to (s := μ.supp.filter fun ω => E ω ∧ Y ω = y) (t := F)
      (g := fun ω => (X ω, Y ω)) ?_]
    · refine Finset.sum_congr rfl fun v hvImpl => ?_
      rw [Finset.filter_filter]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext ω
      have hy : v.2 = y := (Finset.mem_filter.1 hvImpl).2
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨h, hv', hE⟩
        exact ⟨h, ⟨hE, by rw [← hy, ← hv']⟩, hv'⟩
      · rintro ⟨h, ⟨hE, _⟩, hv'⟩
        exact ⟨h, hv', hE⟩
    · intro ω hω
      obtain ⟨hω, _, hy⟩ := Finset.mem_filter.1 hω
      exact Finset.mem_filter.2 ⟨Finset.mem_image_of_mem _ hω, hy⟩
  have hcard : #s ≤ k := by
    refine le_trans (Finset.card_le_card_of_injOn Prod.fst (fun v hvImpl => ?_) ?_) hk
    · exact (Finset.mem_filter.1 hvImpl).2
    · intro v hvImpl v' hv' h
      have hy : v.2 = y := (Finset.mem_filter.1 (hsub hvImpl)).2
      have hy' : v'.2 = y := (Finset.mem_filter.1 (hsub hv')).2
      exact Prod.ext h (hy.trans hy'.symm)
  have hnn : ∀ v ∈ s, 0 ≤ μ.arithmeticOrder fun ω => (X ω, Y ω) = v ∧ E ω :=
    fun v _ => Finset.sum_nonneg fun ω _ => hμ.1 ω
  rw [h1, ← h3, h2]
  exact negMulLogBound s _ k hnn hcard

end matrixInProof_18

variable {Ω α β : Type}

theorem logBound_322 (μ : matrixInProof_18 Ω) (hμ : μ.SuppCondition) (X : Ω → α) (Y : Ω → β) (G : Ω → Prop)
    (M n : ℕ) (hM : 1 ≤ M) (hgood : ∀ y, #((μ.supp.filter fun ω => G ω ∧ Y ω = y).image X) ≤ M)
    (hallImpl : #(μ.supp.image X) ≤ n) :
    μ.suppInProof X Y ≤ Real.log 2 + Real.log M + μ.arithmeticOrder (fun ω => ¬ G ω) * Real.log n := by
  have hUnivGtGood : ∀ y, #((μ.supp.filter fun ω => ¬ G ω ∧ Y ω = y).image X) ≤ n := fun y =>
    le_trans (Finset.card_le_card (Finset.image_subset_image (Finset.filter_subset _ _))) hallImpl
  have hnn : ∀ P : Ω → Prop, 0 ≤ μ.arithmeticOrder P := fun P => Finset.sum_nonneg fun ω _ => hμ.1 ω
  set g : β → ℝ := fun y => μ.arithmeticOrder fun ω => G ω ∧ Y ω = y with hg
  set h : β → ℝ := fun y => μ.arithmeticOrder fun ω => ¬ G ω ∧ Y ω = y with hh
  have hSLeUniv : ∀ y ∈ μ.supp.image Y,
      ∑ v ∈ (μ.supp.image fun ω => (X ω, Y ω)).filter (fun v => v.2 = y),
          negMulLog (μ.arithmeticOrder fun ω => (X ω, Y ω) = v) - negMulLog (μ.arithmeticOrder fun ω => Y ω = y) ≤
        (g y + h y) * Real.log 2 + g y * Real.log M + h y * Real.log n := by
    intro y _
    have hsplit : ∀ v, negMulLog (μ.arithmeticOrder fun ω => (X ω, Y ω) = v) ≤
        negMulLog (μ.arithmeticOrder fun ω => (X ω, Y ω) = v ∧ G ω) +
          negMulLog (μ.arithmeticOrder fun ω => (X ω, Y ω) = v ∧ ¬ G ω) := by
      intro v
      rw [matrixInProof_18.addIdentity_1121 μ _ G]
      exact negMulLogBound_2 (hnn _) (hnn _)
    have hY : μ.arithmeticOrder (fun ω => Y ω = y) = g y + h y := by
      rw [matrixInProof_18.addIdentity_1121 μ _ G]
      simp only [hg, hh, Corollaries.SumProduct.matrixInProof_18.arithmeticOrder]
      congr 1 <;> exact Finset.sum_congr (Finset.filter_congr fun ω _ => and_comm) fun _ _ => rfl
    have h2 := negMulLogBound (Finset.univ : Finset Bool) (fun b => if b then g y else h y) 2
      (fun b _ => by cases b <;> simp only [Bool.false_eq_true, ite_true, ite_false] <;> exact hnn _)
      (by simp)
    simp only [Fintype.sum_bool, ite_true, Bool.false_eq_true, ite_false, Nat.cast_ofNat] at h2
    have hG := matrixInProof_18.suppLeNegMulLog μ hμ X Y G y M (hgood y)
    have hB := matrixInProof_18.suppLeNegMulLog μ hμ X Y (fun ω => ¬ G ω) y n (by convert hUnivGtGood y)
    have hS := Finset.sum_le_sum fun v (_ : v ∈ (μ.supp.image fun ω => (X ω, Y ω)).filter (fun v => v.2 = y)) =>
      hsplit v
    rw [Finset.sum_add_distrib] at hS
    rw [hY]
    simp only [hg, hh] at hG hB h2 ⊢
    linarith
  have hfw := Finset.sum_fiberwise_of_maps_to (s := μ.supp.image fun ω => (X ω, Y ω)) (t := μ.supp.image Y)
    (g := Prod.snd) (f := fun v => negMulLog (μ.arithmeticOrder fun ω => (X ω, Y ω) = v)) (by
      intro v hvImpl
      obtain ⟨ω, hω, rfl⟩ := Finset.mem_image.1 hvImpl
      exact Finset.mem_image_of_mem Y hω)
  have key := Finset.sum_le_sum hSLeUniv
  rw [Finset.sum_sub_distrib] at key
  simp only [Corollaries.SumProduct.matrixInProof_18.suppInProof, Corollaries.SumProduct.matrixInProof_18.existsNeZeroInjective]
  refine le_trans (le_of_eq ?_) (key.trans ?_)
  · congr 1
    convert hfw.symm
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, ← Finset.sum_mul,
    Finset.sum_add_distrib]
  have hsG : ∑ y ∈ μ.supp.image Y, g y = μ.arithmeticOrder G := matrixInProof_18.suppIdentity_27 μ G Y
  have hsB : ∑ y ∈ μ.supp.image Y, h y = μ.arithmeticOrder fun ω => ¬ G ω := matrixInProof_18.suppIdentity_27 μ _ Y
  have coeffInProof_52 := matrixInProof_18.addIdentity_1121 μ (fun _ => True) G
  simp only [true_and] at coeffInProof_52
  rw [matrixInProof_18.oneIdentity_384 μ hμ] at coeffInProof_52
  have hMeasureLeAdd : 0 ≤ Real.log M := Real.log_nonneg (by exact_mod_cast hM)
  have hLogIdentity_3 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  rw [hsG, hsB]
  have := hnn (fun ω => ¬ G ω)
  have hDetEqBy : μ.arithmeticOrder G ≤ 1 := by linarith
  nlinarith

theorem negMulLogIdentity_4 {p n : ℝ} (hn : 0 < n) : n * negMulLog (p / n) = negMulLog p + p * Real.log n := by
  rw [div_eq_mul_inv, negMulLog_mul]
  have h : negMulLog n⁻¹ = n⁻¹ * Real.log n := by simp only [negMulLog, Real.log_inv]; ring
  rw [h]
  have hn' : n * n⁻¹ = 1 := mul_inv_cancel₀ hn.ne'
  linear_combination (negMulLog p + p * Real.log n) * hn'

section Uniform
variable {γ δ ζ : Type}

attribute [local instance 2000] Classical.propDecidable

theorem matrixEqFilter (s : Finset Ω) (E : Ω → Prop) :
    (matrixInProof_18.iocLeB s).arithmeticOrder E = #(s.filter E) / #s := by
  simp only [Corollaries.SumProduct.matrixInProof_18.arithmeticOrder, Corollaries.SumProduct.matrixInProof_18.iocLeB, Finset.sum_const, nsmul_eq_mul]
  ring

theorem matrixInProof_213 (s : Finset Ω) (hs : s.Nonempty) : (matrixInProof_18.iocLeB s).SuppCondition := by
  refine ⟨fun _ => div_nonneg zero_le_one (Nat.cast_nonneg _), ?_⟩
  simp only [Corollaries.SumProduct.matrixInProof_18.iocLeB, Finset.sum_const, nsmul_eq_mul]
  have : (0 : ℝ) < #s := by exact_mod_cast hs.card_pos
  exact mul_one_div_cancel this.ne'

theorem filterIdentity_48 (A : Finset α) (B : Finset β) (C : Finset γ) (P : α × γ → Prop) :
    #((A ×ˢ B ×ˢ C).filter fun ω => P (ω.1, ω.2.2)) = #((A ×ˢ C).filter P) * #B := by
  rw [← Finset.card_product]
  refine Finset.card_nbij' (fun ω => ((ω.1, ω.2.2), ω.2.1)) (fun x => (x.1.1, x.2, x.1.2)) ?_ ?_ ?_ ?_
  · intro ω hω
    simp only [Finset.coe_filter, Finset.mem_product, Set.mem_ofPred_eq, Finset.coe_product, Set.mem_prod,
      Finset.mem_coe] at hω ⊢
    tauto
  · intro x hx
    simp only [Finset.coe_filter, Finset.mem_product, Set.mem_ofPred_eq, Finset.coe_product, Set.mem_prod,
      Finset.mem_coe] at hx ⊢
    tauto
  · intro ω _
    rfl
  · intro x _
    rfl

theorem filterIdentity_44 (A : Finset α) (B : Finset β) (C : Finset γ) (P : α × γ → Prop) {b : β}
    (hb : b ∈ B) :
    #((A ×ˢ B ×ˢ C).filter fun ω => P (ω.1, ω.2.2) ∧ ω.2.1 = b) = #((A ×ˢ C).filter P) := by
  refine Finset.card_nbij' (fun ω => (ω.1, ω.2.2)) (fun x => (x.1, b, x.2)) ?_ ?_ ?_ ?_
  · intro ω hω
    simp only [Finset.coe_filter, Finset.mem_product, Set.mem_ofPred_eq] at hω ⊢
    tauto
  · intro x hx
    simp only [Finset.coe_filter, Finset.mem_product, Set.mem_ofPred_eq] at hx ⊢
    tauto
  · intro ω hω
    simp only [Finset.coe_filter, Finset.mem_product, Set.mem_ofPred_eq] at hω
    ext <;> simp [hω.2.2]
  · intro x _
    rfl

theorem matrixIdentity_1075 (A : Finset α) (B : Finset β) (C : Finset γ) (hA : A.Nonempty)
    (hB : B.Nonempty) (hC : C.Nonempty) (F : α × γ → δ) :
    (matrixInProof_18.iocLeB (A ×ˢ B ×ˢ C)).existsNeZeroInjective (fun ω => (F (ω.1, ω.2.2), ω.2.1)) =
      (matrixInProof_18.iocLeB (A ×ˢ B ×ˢ C)).existsNeZeroInjective (fun ω => F (ω.1, ω.2.2)) + Real.log #B := by
  set S := A ×ˢ B ×ˢ C with hS
  have hSneImpl : S.Nonempty := hA.product (hB.product hC)
  have hToRealEqENNReal_2 : (0 : ℝ) < #B := by exact_mod_cast hB.card_pos
  have himgImpl : S.image (fun ω => (F (ω.1, ω.2.2), ω.2.1)) = S.image (fun ω => F (ω.1, ω.2.2)) ×ˢ B := by
    ext ⟨v, b⟩
    simp only [Finset.mem_image, Finset.mem_product, hS, Prod.mk.injEq, Prod.exists]
    constructor
    · rintro ⟨a, b', c, ⟨ha, hb', hc⟩, hvImpl, rfl⟩
      exact ⟨⟨a, b', c, ⟨ha, hb', hc⟩, hvImpl⟩, hb'⟩
    · rintro ⟨⟨a, b', c, ⟨ha, _, hc⟩, hvImpl⟩, hb⟩
      exact ⟨a, b, c, ⟨ha, hb, hc⟩, hvImpl, rfl⟩
  have hIsProbabilityMeasureEqUnfold : ∀ v, ∀ b ∈ B, (matrixInProof_18.iocLeB S).arithmeticOrder (fun ω => (F (ω.1, ω.2.2), ω.2.1) = (v, b)) =
      (matrixInProof_18.iocLeB S).arithmeticOrder (fun ω => F (ω.1, ω.2.2) = v) / #B := by
    intro v b hb
    rw [matrixEqFilter, matrixEqFilter]
    have e1 := filterIdentity_44 A B C (fun p => F p = v) hb
    have e2 := filterIdentity_48 A B C (fun p => F p = v)
    rw [← hS] at e1 e2
    have c1 : #(S.filter fun ω => (F (ω.1, ω.2.2), ω.2.1) = (v, b)) = #((A ×ˢ C).filter fun p => F p = v) := by
      rw [← e1]
      apply congrArg
      ext ω
      simp only [Finset.mem_filter, Prod.mk.injEq]
    have c2 : #(S.filter fun ω => F (ω.1, ω.2.2) = v) = #((A ×ˢ C).filter fun p => F p = v) * #B := by
      rw [← e2]
    rw [c1, c2]
    push_cast
    rw [mul_div_right_comm, mul_div_assoc, div_self hToRealEqENNReal_2.ne', mul_one]
  simp only [Corollaries.SumProduct.matrixInProof_18.existsNeZeroInjective]
  have hsupp : (matrixInProof_18.iocLeB S).supp = S := rfl
  rw [hsupp, himgImpl, Finset.sum_product]
  have htermImpl : ∀ v, ∑ b ∈ B, negMulLog ((matrixInProof_18.iocLeB S).arithmeticOrder fun ω => (F (ω.1, ω.2.2), ω.2.1) = (v, b)) =
      negMulLog ((matrixInProof_18.iocLeB S).arithmeticOrder fun ω => F (ω.1, ω.2.2) = v) +
        (matrixInProof_18.iocLeB S).arithmeticOrder (fun ω => F (ω.1, ω.2.2) = v) * Real.log #B := by
    intro v
    rw [Finset.sum_congr rfl fun b hb => by rw [hIsProbabilityMeasureEqUnfold v b hb], Finset.sum_const, nsmul_eq_mul,
      negMulLogIdentity_4 hToRealEqENNReal_2]
  rw [Finset.sum_congr rfl fun v _ => htermImpl v, Finset.sum_add_distrib, ← Finset.sum_mul]
  have hsum := matrixInProof_18.suppIdentity_27 (matrixInProof_18.iocLeB S) (fun _ => True) (fun ω => F (ω.1, ω.2.2))
  simp only [true_and] at hsum
  rw [hsupp] at hsum
  rw [hsum, matrixInProof_18.oneIdentity_384 _ (matrixInProof_213 S hSneImpl), one_mul]

end Uniform

theorem matrixIdentity_557 {α β γ δ ζ : Type} (A : Finset α) (B : Finset β) (C : Finset γ)
    (hA : A.Nonempty) (hB : B.Nonempty) (hC : C.Nonempty) (X : α × γ → δ) (Y : α × γ → ζ) :
    (matrixInProof_18.iocLeB (A ×ˢ B ×ˢ C)).suppInProof (fun ω => X (ω.1, ω.2.2)) (fun ω => (Y (ω.1, ω.2.2), ω.2.1)) =
      (matrixInProof_18.iocLeB (A ×ˢ B ×ˢ C)).suppInProof (fun ω => X (ω.1, ω.2.2)) (fun ω => Y (ω.1, ω.2.2)) := by
  simp only [Corollaries.SumProduct.matrixInProof_18.suppInProof]
  have hrel := matrixInProof_18.unfoldMatrixGt_2 (matrixInProof_18.iocLeB (A ×ˢ B ×ˢ C))
    (fun ω => ((X (ω.1, ω.2.2), Y (ω.1, ω.2.2)), ω.2.1)) (Equiv.prodAssoc δ ζ β) (Equiv.injective _)
  have h1 : (matrixInProof_18.iocLeB (A ×ˢ B ×ˢ C)).existsNeZeroInjective (fun ω => (X (ω.1, ω.2.2), (Y (ω.1, ω.2.2), ω.2.1))) =
      (matrixInProof_18.iocLeB (A ×ˢ B ×ˢ C)).existsNeZeroInjective (fun ω => ((X (ω.1, ω.2.2), Y (ω.1, ω.2.2)), ω.2.1)) := hrel
  rw [h1, matrixIdentity_1075 A B C hA hB hC (fun p => (X p, Y p)),
    matrixIdentity_1075 A B C hA hB hC Y]
  ring

end Corollaries.SumProduct.UniformConcaveOnNegMulLogTheory
