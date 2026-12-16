module
public import P.EffectiveVojtaInequality.SumProductEstimates.Count2

@[expose] public section

noncomputable section

namespace Corollaries.SumProduct
open Finset Real NumberField IsDedekindDomain
open scoped Classical

namespace matrixInProof_18
variable {Ω α β γ : Type}

private theorem suppIdentity_2 (μ : matrixInProof_18 Ω) (X : Ω → α) :
    μ.existsNeZeroInjective X = ∑ ω ∈ μ.supp, -(μ.w ω * Real.log (μ.arithmeticOrder fun ω' => X ω' = X ω)) := by
  unfold existsNeZeroInjective
  refine Finset.sum_image' _ fun ω _ => ?_
  have h : ∀ j ∈ μ.supp.filter (fun j => X j = X ω),
      -(μ.w j * Real.log (μ.arithmeticOrder fun ω' => X ω' = X j)) =
        -(μ.w j * Real.log (μ.arithmeticOrder fun ω' => X ω' = X ω)) := by
    intro j hj; rw [(Finset.mem_filter.1 hj).2]
  rw [Finset.sum_congr rfl h, Finset.sum_neg_distrib, ← Finset.sum_mul]
  simp only [Real.negMulLog, arithmeticOrder, neg_mul]

private theorem suppIdentitySumCongrEq (μ : matrixInProof_18 Ω) {X : Ω → α} {Y : Ω → β}
    (h : ∀ ω ∈ μ.supp, ∀ ω' ∈ μ.supp, X ω' = X ω ↔ Y ω' = Y ω) : μ.existsNeZeroInjective X = μ.existsNeZeroInjective Y := by
  rw [suppIdentity_2, suppIdentity_2]
  refine Finset.sum_congr rfl fun ω hω => ?_
  have : (μ.arithmeticOrder fun ω' => X ω' = X ω) = μ.arithmeticOrder fun ω' => Y ω' = Y ω := by
    unfold arithmeticOrder; rw [Finset.filter_congr fun ω' hScIdentity_4 => h ω hω ω' hScIdentity_4]
  rw [this]

private theorem matrixEqFilter (s : Finset Ω) (E : Ω → Prop) :
    (iocLeB s).arithmeticOrder E = (#(s.filter E) : ℝ) / #s := by
  simp [arithmeticOrder, iocLeB, div_eq_mul_inv]

private theorem matrixInProof_213 {s : Finset Ω} (hs : s.Nonempty) : (iocLeB s).SuppCondition := by
  refine ⟨fun _ => by simp [iocLeB], ?_⟩
  have : (0 : ℝ) < #s := by exact_mod_cast hs.card_pos
  simp [iocLeB]; field_simp

private theorem logEqNegMulLog (s u : Finset Ω) (Z : Ω → α) (hu : u ⊆ s) (hu0 : u.Nonempty)
    (hZImpl : ∀ ω ∈ s, ∀ ω' ∈ s, Z ω' = Z ω → (ω' ∈ u ↔ ω ∈ u)) :
    ∑ ω ∈ u, -((iocLeB s).w ω * Real.log ((iocLeB s).arithmeticOrder fun ω' => Z ω' = Z ω)) =
      negMulLog (#u / #s) + (#u / #s : ℝ) * (iocLeB u).existsNeZeroInjective Z := by
  have hs : (0:ℝ) < #s := by exact_mod_cast (hu0.mono hu).card_pos
  have hu' : (0:ℝ) < #u := by exact_mod_cast hu0.card_pos
  rw [suppIdentity_2, Finset.mul_sum]
  have key : ∀ ω ∈ u, -((iocLeB s).w ω * Real.log ((iocLeB s).arithmeticOrder fun ω' => Z ω' = Z ω)) =
      negMulLog (#u / #s) / #u +
        (#u / #s : ℝ) * -((iocLeB u).w ω * Real.log ((iocLeB u).arithmeticOrder fun ω' => Z ω' = Z ω)) := by
    intro ω hω
    have hf : s.filter (fun ω' => Z ω' = Z ω) = u.filter (fun ω' => Z ω' = Z ω) := by
      ext ω'; simp only [Finset.mem_filter]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨(hZImpl ω (hu hω) ω' h1 h2).2 hω, h2⟩
      · rintro ⟨h1, h2⟩; exact ⟨hu h1, h2⟩
    have hc : (0:ℝ) < #(u.filter fun ω' => Z ω' = Z ω) := by
      exact_mod_cast Finset.card_pos.2 ⟨ω, by simp [hω]⟩
    rw [matrixEqFilter, matrixEqFilter, hf]
    have : (#(u.filter fun ω' => Z ω' = Z ω) / #s : ℝ) =
        (#u / #s) * (#(u.filter fun ω' => Z ω' = Z ω) / #u) := by field_simp
    rw [this, Real.log_mul (by positivity) (by positivity)]
    simp only [iocLeB, Real.negMulLog]
    field_simp
    ring
  rw [Finset.sum_congr rfl key, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
  field_simp
  rfl

private theorem negMulLogIdentity_5 [DecidableEq Ω] (s t : Finset Ω) (Z : Ω → α) (ht : t ⊆ s) (ht0Impl : t.Nonempty)
    (hu0 : (s \ t).Nonempty) (hZImpl : ∀ ω ∈ s, ∀ ω' ∈ s, Z ω' = Z ω → (ω' ∈ t ↔ ω ∈ t)) :
    (iocLeB s).existsNeZeroInjective Z = negMulLog (#t / #s) + negMulLog (#(s \ t) / #s) +
      (#t / #s : ℝ) * (iocLeB t).existsNeZeroInjective Z + (#(s \ t) / #s : ℝ) * (iocLeB (s \ t)).existsNeZeroInjective Z := by
  have h1 := logEqNegMulLog s t Z ht ht0Impl hZImpl
  have h2 := logEqNegMulLog s (s \ t) Z Finset.sdiff_subset hu0 (fun ω hω ω' hScIdentity_4 he => by
    simp only [Finset.mem_sdiff, hω, hScIdentity_4, true_and]; exact not_congr (hZImpl ω hω ω' hScIdentity_4 he))
  rw [suppIdentity_2]
  change ∑ ω ∈ s, _ = _
  rw [← Finset.sum_sdiff ht, h1, h2]
  ring

private theorem addIdentity_652 [DecidableEq Ω] (s t : Finset Ω) (X : Ω → α) (Y : Ω → β) (ht : t ⊆ s)
    (ht0Impl : t.Nonempty) (hu0 : (s \ t).Nonempty) :
    (iocLeB s).suppInProof X (fun ω => (Y ω, ω ∈ t)) =
      (#t / #s : ℝ) * (iocLeB t).suppInProof X Y + (#(s \ t) / #s : ℝ) * (iocLeB (s \ t)).suppInProof X Y := by
  have d1 : ∀ ω ∈ s, ∀ ω' ∈ s, (X ω', (Y ω', ω' ∈ t)) = (X ω, (Y ω, ω ∈ t)) → (ω' ∈ t ↔ ω ∈ t) :=
    fun _ _ _ _ h => Iff.of_eq (congrArg (fun p => p.2.2) h)
  have d2 : ∀ ω ∈ s, ∀ ω' ∈ s, (Y ω', ω' ∈ t) = (Y ω, ω ∈ t) → (ω' ∈ t ↔ ω ∈ t) :=
    fun _ _ _ _ h => Iff.of_eq (congrArg (fun p => p.2) h)
  unfold suppInProof
  rw [negMulLogIdentity_5 s t _ ht ht0Impl hu0 d1, negMulLogIdentity_5 s t _ ht ht0Impl hu0 d2]
  have e1 : (iocLeB t).existsNeZeroInjective (fun ω => (X ω, (Y ω, ω ∈ t))) = (iocLeB t).existsNeZeroInjective (fun ω => (X ω, Y ω)) :=
    suppIdentitySumCongrEq _ fun ω hω ω' hScIdentity_4 => by
      have h1 : ω ∈ t := hω; have h2 : ω' ∈ t := hScIdentity_4
      simp [Prod.ext_iff, h1, h2]
  have e2 : (iocLeB t).existsNeZeroInjective (fun ω => (Y ω, ω ∈ t)) = (iocLeB t).existsNeZeroInjective Y :=
    suppIdentitySumCongrEq _ fun ω hω ω' hScIdentity_4 => by
      have h1 : ω ∈ t := hω; have h2 : ω' ∈ t := hScIdentity_4
      simp [Prod.ext_iff, h1, h2]
  have e3Impl : (iocLeB (s \ t)).existsNeZeroInjective (fun ω => (X ω, (Y ω, ω ∈ t))) =
      (iocLeB (s \ t)).existsNeZeroInjective (fun ω => (X ω, Y ω)) :=
    suppIdentitySumCongrEq _ fun ω hω ω' hScIdentity_4 => by
      have h1 : ω ∉ t := (Finset.mem_sdiff.1 hω).2; have h2 : ω' ∉ t := (Finset.mem_sdiff.1 hScIdentity_4).2
      simp [Prod.ext_iff, h1, h2]
  have e4 : (iocLeB (s \ t)).existsNeZeroInjective (fun ω => (Y ω, ω ∈ t)) = (iocLeB (s \ t)).existsNeZeroInjective Y :=
    suppIdentitySumCongrEq _ fun ω hω ω' hScIdentity_4 => by
      have h1 : ω ∉ t := (Finset.mem_sdiff.1 hω).2; have h2 : ω' ∉ t := (Finset.mem_sdiff.1 hScIdentity_4).2
      simp [Prod.ext_iff, h1, h2]
  rw [e1, e2, e3Impl, e4]; ring

private theorem logBound_589 (hE : MatrixLogCondition) (μ : matrixInProof_18 Ω) (hμ : μ.SuppCondition)
    (hNeInProof : μ.supp.Nonempty) (X : Ω → α) (Y : Ω → β) (b : Ω → Prop) :
    μ.suppInProof X Y ≤ Real.log 2 + μ.suppInProof X (fun ω => (Y ω, b ω)) := by
  have hA := (hE μ X Y b hμ).2.2.2.2.2
  have hB := (hE μ b Y X hμ).2.2.2.2.2
  have h0 := (hE μ b (fun ω => (Y ω, X ω)) X hμ).1
  have h1 := (hE μ b Y X hμ).2.1
  have h2 := (hE μ b Y X hμ).2.2.1
  have hMulMemAdjoin : μ.suppInProof (fun ω => (X ω, b ω)) Y = μ.suppInProof (fun ω => (b ω, X ω)) Y := by
    unfold suppInProof
    rw [suppIdentitySumCongrEq μ (X := fun ω => ((X ω, b ω), Y ω)) (Y := fun ω => ((b ω, X ω), Y ω))
      fun _ _ _ _ => by simp only [Prod.ext_iff]; tauto]
  have h3 : μ.existsNeZeroInjective b ≤ Real.log 2 := h2.trans (by
    have hp := (hNeInProof.image b).card_pos
    have hl := Finset.card_le_univ (μ.supp.image b)
    rw [Fintype.card_prop] at hl
    apply Real.log_le_log
    · norm_cast; convert hp
    · norm_cast; convert hl)
  rw [hMulMemAdjoin, hB] at hA
  linarith

private theorem filterIdentity_12 (s : Finset α) (t : Finset β) (p : α × β → Prop) [DecidablePred p] :
    #((s ×ˢ t).filter p) = ∑ a ∈ s, #(t.filter fun y => p (a, y)) := by
  rw [Finset.card_filter, Finset.sum_product]
  simp only [Finset.card_filter]

end matrixInProof_18

namespace MvPolynomialSmallAevalIsLeftData
variable {K : Type} [Field K] [NumberField K]

private def SubmoduleMatrixFrameData (P : Finset (HeightOneSpectrum (𝓞 K))) (A B C : Finset K) (ε κ : ℝ) (R₀ : ℕ)
    (σ : MvPolynomialSmallAevalIsLeftData K) (L : Finset (MvPolynomialSmallAevalIsLeftData K)) : Prop :=
  (∀ τ ∈ L, τ.IsAdmissibleImpl P A C ∧ σ.n ≤ τ.n ∧ τ.lam ≤ σ.lam ∧ τ.mu ≤ σ.mu ∧ τ.F ≤ σ.F ∧
      (τ.IsAdmissibleCondition P A B C ε κ R₀ ∨ τ.SizesCondition P ∨ τ.FilterSubmatrixCondition B C R₀)) ∧
    (L : Set (MvPolynomialSmallAevalIsLeftData K)).PairwiseDisjoint MvPolynomialSmallAevalIsLeftData.A' ∧ L.biUnion MvPolynomialSmallAevalIsLeftData.A' = σ.A'

private def logInProof_132 (P : Finset (HeightOneSpectrum (𝓞 K))) (B C : Finset K) (σ : MvPolynomialSmallAevalIsLeftData K)
    (L : Finset (MvPolynomialSmallAevalIsLeftData K)) : ℝ :=
  ∑ τ ∈ L, (#τ.A' / #σ.A' : ℝ) * τ.logInProof P B C

private def bound (P : Finset (HeightOneSpectrum (𝓞 K))) (A : Finset K) : ℤ :=
  ((P ×ˢ A ×ˢ A).sup fun t => (valuationIdentity t.1 (t.2.2 - t.2.1)).toNat : ℕ)

private def mvPolynomialLeCard (C : Finset K) (σ : MvPolynomialSmallAevalIsLeftData K) : ℕ :=
  #((σ.A' ×ˢ σ.A').filter fun p => σ.lam.r p.1 p.2) + #((C ×ˢ C).filter fun p => σ.mu.r p.1 p.2) +
    #(((σ.A' ×ˢ C) ×ˢ (σ.A' ×ˢ C)).filter fun p => σ.F.r p.1 p.2)

private def boundToNat (P : Finset (HeightOneSpectrum (𝓞 K))) (A : Finset K) (σ : MvPolynomialSmallAevalIsLeftData K) : ℕ :=
  ∑ q ∈ P, (bound P A + 1 - σ.n q).toNat

private theorem valueNonneg_355 (hE : MatrixLogCondition) (P : Finset (HeightOneSpectrum (𝓞 K))) {B C : Finset K}
    (σ : MvPolynomialSmallAevalIsLeftData K) (hA : σ.A'.Nonempty) (hB : B.Nonempty) (hC : C.Nonempty) : 0 ≤ σ.contDiffAtIdentity P B C := by
  have hμ : (σ.castGtNeSec B C).SuppCondition := matrixInProof_18.matrixInProof_213 (hA.product (hB.product hC))
  unfold contDiffAtIdentity
  refine add_nonneg (add_nonneg (add_nonneg (add_nonneg ?_ ?_) ?_) ?_) ?_ <;>
    exact (hE _ _ _ (fun _ => ()) hμ).1

private theorem logIdentity_198 (P : Finset (HeightOneSpectrum (𝓞 K))) (A B C : Finset K) (ε κ : ℝ) (R₀ : ℕ)
    (σ : MvPolynomialSmallAevalIsLeftData K) (hvImpl : σ.IsAdmissibleImpl P A C) (hk : σ.IsAdmissibleCondition P A B C ε κ R₀ ∨ σ.SizesCondition P ∨ σ.FilterSubmatrixCondition B C R₀) :
    SubmoduleMatrixFrameData P A B C ε κ R₀ σ {σ} ∧ logInProof_132 P B C σ {σ} = σ.logInProof P B C := by
  refine ⟨⟨fun τ hτ => ?_, by simp, by simp⟩, ?_⟩
  · rw [Finset.mem_singleton] at hτ
    subst hτ
    exact ⟨hvImpl, le_rfl, le_rfl, le_rfl, le_rfl, hk⟩
  · have : (0 : ℝ) < #σ.A' := by exact_mod_cast hvImpl.2.1.card_pos
    simp [logInProof_132, this.ne']

private theorem logIdentity_194 (P : Finset (HeightOneSpectrum (𝓞 K))) (A B C : Finset K) (ε κ : ℝ) (R₀ : ℕ)
    (σ τ : MvPolynomialSmallAevalIsLeftData K) (L : Finset (MvPolynomialSmallAevalIsLeftData K)) (hL : SubmoduleMatrixFrameData P A B C ε κ R₀ τ L) (hA : τ.A' = σ.A')
    (hr : σ.n ≤ τ.n ∧ τ.lam ≤ σ.lam ∧ τ.mu ≤ σ.mu ∧ τ.F ≤ σ.F) :
    SubmoduleMatrixFrameData P A B C ε κ R₀ σ L ∧ logInProof_132 P B C σ L = logInProof_132 P B C τ L := by
  obtain ⟨h1, h2, h3⟩ := hL
  obtain ⟨finrankIdentity_2, pderivGt, zMod_10, matrixZModEqEval_2⟩ := hr
  refine ⟨⟨fun τ' hτ' => ?_, h2, h3.trans hA⟩, by simp only [logInProof_132, hA]⟩
  obtain ⟨a1, a2, a3, a4Impl, ackBound_2, ackBound_3⟩ := h1 τ' hτ'
  exact ⟨a1, finrankIdentity_2.trans a2, a3.trans pderivGt, a4Impl.trans zMod_10, ackBound_2.trans matrixZModEqEval_2, ackBound_3⟩

private theorem logIdentity_227 (P : Finset (HeightOneSpectrum (𝓞 K))) (A B C : Finset K) (ε κ : ℝ) (R₀ : ℕ)
    (σ τ₁ τ₂ : MvPolynomialSmallAevalIsLeftData K) (L₁ L₂ : Finset (MvPolynomialSmallAevalIsLeftData K)) (h1 : SubmoduleMatrixFrameData P A B C ε κ R₀ τ₁ L₁)
    (h2 : SubmoduleMatrixFrameData P A B C ε κ R₀ τ₂ L₂) (hr1 : σ.n ≤ τ₁.n ∧ τ₁.lam ≤ σ.lam ∧ τ₁.mu ≤ σ.mu ∧ τ₁.F ≤ σ.F)
    (hr2Impl : σ.n ≤ τ₂.n ∧ τ₂.lam ≤ σ.lam ∧ τ₂.mu ≤ σ.mu ∧ τ₂.F ≤ σ.F) (hd : Disjoint τ₁.A' τ₂.A')
    (hu : τ₁.A' ∪ τ₂.A' = σ.A') (hn1 : τ₁.A'.Nonempty) (hn2 : τ₂.A'.Nonempty) :
    SubmoduleMatrixFrameData P A B C ε κ R₀ σ (L₁ ∪ L₂) ∧ logInProof_132 P B C σ (L₁ ∪ L₂) =
      (#τ₁.A' / #σ.A' : ℝ) * logInProof_132 P B C τ₁ L₁ + (#τ₂.A' / #σ.A' : ℝ) * logInProof_132 P B C τ₂ L₂ := by
  obtain ⟨a1, a2, a3⟩ := h1
  obtain ⟨b1Impl, b2Impl, b3Impl⟩ := h2
  have hsub1Impl : ∀ τ ∈ L₁, τ.A' ⊆ τ₁.A' := fun τ hτ => by
    rw [← a3]; exact Finset.subset_biUnion_of_mem MvPolynomialSmallAevalIsLeftData.A' hτ
  have hsub2 : ∀ τ ∈ L₂, τ.A' ⊆ τ₂.A' := fun τ hτ => by
    rw [← b3Impl]; exact Finset.subset_biUnion_of_mem MvPolynomialSmallAevalIsLeftData.A' hτ
  have hdisj : Disjoint L₁ L₂ := by
    rw [Finset.disjoint_left]
    intro τ h₁ h₂
    obtain ⟨x, hx⟩ := (a1 τ h₁).1.2.1
    exact Finset.disjoint_left.1 hd (hsub1Impl τ h₁ hx) (hsub2 τ h₂ hx)
  refine ⟨⟨fun τ hτ => ?_, ?_, ?_⟩, ?_⟩
  · rcases Finset.mem_union.1 hτ with hτ | hτ
    · obtain ⟨c1, c2, c3Impl, ofNatCond, ofNatCond_2, dvdRflAlg⟩ := a1 τ hτ
      exact ⟨c1, hr1.1.trans c2, c3Impl.trans hr1.2.1, ofNatCond.trans hr1.2.2.1, ofNatCond_2.trans hr1.2.2.2, dvdRflAlg⟩
    · obtain ⟨c1, c2, c3Impl, ofNatCond, ofNatCond_2, dvdRflAlg⟩ := b1Impl τ hτ
      exact ⟨c1, hr2Impl.1.trans c2, c3Impl.trans hr2Impl.2.1, ofNatCond.trans hr2Impl.2.2.1, ofNatCond_2.trans hr2Impl.2.2.2, dvdRflAlg⟩
  · rw [Finset.coe_union, Set.pairwiseDisjoint_union]
    exact ⟨a2, b2Impl, fun τ hτ τ' hτ' _ => hd.mono (hsub1Impl τ hτ) (hsub2 τ' hτ')⟩
  · rw [Finset.union_biUnion, a3, b3Impl, hu]
  · have h1Impl : (0 : ℝ) < #τ₁.A' := by exact_mod_cast hn1.card_pos
    have h2' : (0 : ℝ) < #τ₂.A' := by exact_mod_cast hn2.card_pos
    have hσ : (0 : ℝ) < #σ.A' := by
      rw [← hu]; exact_mod_cast (hn1.mono  Finset.subset_union_left).card_pos
    unfold logInProof_132
    rw [Finset.sum_union hdisj, Finset.mul_sum, Finset.mul_sum]
    congr 1 <;> refine Finset.sum_congr    rfl fun τ _ => ?_ <;> field_simp

private theorem lamBound_9 (P : Finset (HeightOneSpectrum (𝓞 K))) (A : Finset K) (σ : MvPolynomialSmallAevalIsLeftData K)
    (hA : σ.A' ⊆ A) (h : ¬ σ.SizesCondition P) : ∀ q ∈ P, σ.n q ≤ bound P A := by
  intro q hq
  by_contra hlt
  push Not at hlt
  apply h
  intro a ha a' ha' he
  have h1 := congrFun he q
  simp only [existsPresheafStalk, hq, ite_true] at h1
  have h2 : a' ∈ {y : K | y = a ∨ σ.n q ≤ valuationIdentity q (y - a)} := by rw [h1]; exact Or.inl rfl
  rcases h2 with h2 | h2
  · exact h2.symm
  · exfalso
    have hm : (q, a, a') ∈ P ×ˢ A ×ˢ A := by simp [hq, hA ha, hA ha']
    have := Finset.le_sup (f := fun t : HeightOneSpectrum (𝓞 K) × K × K => (valuationIdentity t.1 (t.2.2 - t.2.1)).toNat) hm
    have h3 : valuationIdentity q (a' - a) ≤ bound P A :=
      calc valuationIdentity q (a' - a) ≤ ((valuationIdentity q (a' - a)).toNat : ℤ) := Int.self_le_toNat _
        _ ≤ _ := by unfold bound; exact_mod_cast this
    omega

private theorem unfoldMatrixEq_5 {Ω α β β' : Type} (μ : matrixInProof_18 Ω) (X : Ω → α) {Y : Ω → β} {Y' : Ω → β'}
    (h : ∀ ω ∈ μ.supp, ∀ ω' ∈ μ.supp, Y ω' = Y ω ↔ Y' ω' = Y' ω) : μ.suppInProof X Y = μ.suppInProof X Y' := by
  unfold matrixInProof_18.suppInProof
  rw [matrixInProof_18.suppIdentitySumCongrEq μ (X := fun ω => (X ω, Y ω)) (Y := fun ω => (X ω, Y' ω)) fun ω hω ω' hScIdentity_4 => by
      simp only [Prod.mk.injEq, h ω hω ω' hScIdentity_4], matrixInProof_18.suppIdentitySumCongrEq μ h]

private theorem filterUpwardsInProof_3 (P : Finset (HeightOneSpectrum (𝓞 K))) (B C : Finset K) (σ τ : MvPolynomialSmallAevalIsLeftData K)
    (hA : τ.A' = σ.A') (hres : existsPresheafStalk P τ.n = existsPresheafStalk P σ.n)
    (hl : ∀ a ∈ σ.A', ∀ a' ∈ σ.A', τ.lam.r a a' ↔ σ.lam.r a a')
    (hm : ∀ c ∈ C, ∀ c' ∈ C, τ.mu.r c c' ↔ σ.mu.r c c')
    (hF : ∀ x ∈ σ.A' ×ˢ C, ∀ y ∈ σ.A' ×ˢ C, τ.F.r x y ↔ σ.F.r x y) : τ.contDiffAtIdentity P B C = σ.contDiffAtIdentity P B C := by
  have hPowEqMatrix : τ.castGtNeSec B C = σ.castGtNeSec B C := by unfold MvPolynomialSmallAevalIsLeftData.castGtNeSec; rw [hA]
  have hs : ∀ ω ∈ (σ.castGtNeSec B C).supp, ω.1 ∈ σ.A' ∧ ω.2.1 ∈ B ∧ ω.2.2 ∈ C := fun ω hω => by
    simpa [MvPolynomialSmallAevalIsLeftData.castGtNeSec, matrixInProof_18.iocLeB] using hω
  have t3Impl : (σ.castGtNeSec B C).suppInProof (fun ω => ω.1) (fun ω => Quotient.mk τ.lam ω.1) =
      (σ.castGtNeSec B C).suppInProof (fun ω => ω.1) (fun ω => Quotient.mk σ.lam ω.1) :=
    unfoldMatrixEq_5 _ _ fun ω hω ω' hScIdentity_4 => by
      rw [Quotient.eq, Quotient.eq]; exact hl _ (hs ω' hScIdentity_4).1 _ (hs ω hω).1
  have univPiFinset : (σ.castGtNeSec B C).suppInProof (fun ω => ω.2.2) (fun ω => Quotient.mk τ.mu ω.2.2) =
      (σ.castGtNeSec B C).suppInProof (fun ω => ω.2.2) (fun ω => Quotient.mk σ.mu ω.2.2) :=
    unfoldMatrixEq_5 _ _ fun ω hω ω' hScIdentity_4 => by
      rw [Quotient.eq, Quotient.eq]; exact hm _ (hs ω' hScIdentity_4).2.2 _ (hs ω hω).2.2
  have ltOfLeOfNeSubAddCancel : (σ.castGtNeSec B C).suppInProof (fun ω => ω.1 * ω.2.2) (fun ω => Quotient.mk τ.F (ω.1, ω.2.2)) =
      (σ.castGtNeSec B C).suppInProof (fun ω => ω.1 * ω.2.2) (fun ω => Quotient.mk σ.F (ω.1, ω.2.2)) :=
    unfoldMatrixEq_5 _ _ fun ω hω ω' hScIdentity_4 => by
      rw [Quotient.eq, Quotient.eq]
      exact hF (ω'.1, ω'.2.2) (Finset.mem_product.2 ⟨(hs ω' hScIdentity_4).1, (hs ω' hScIdentity_4).2.2⟩) (ω.1, ω.2.2)
        (Finset.mem_product.2 ⟨(hs ω hω).1, (hs ω hω).2.2⟩)
  unfold contDiffAtIdentity
  rw [hPowEqMatrix, hres, t3Impl, univPiFinset, ltOfLeOfNeSubAddCancel]

private theorem lexStrictBound (P : Finset (HeightOneSpectrum (𝓞 K))) (A B C : Finset K) (σ τ : MvPolynomialSmallAevalIsLeftData K)
    (hA : τ.A' = σ.A') (hr : σ.n ≤ τ.n ∧ τ.lam ≤ σ.lam ∧ τ.mu ≤ σ.mu ∧ τ.F ≤ σ.F)
    (hle : ∀ q ∈ P, σ.n q ≤ bound P A)
    (h : τ.contDiffAtIdentity P B C < σ.contDiffAtIdentity P B C ∨ ∃ q ∈ P, τ.n = Function.update σ.n q (σ.n q + 1)) :
    Prod.Lex (· < ·) (Prod.Lex (· < ·) (· < ·)) (#τ.A', mvPolynomialLeCard C τ, boundToNat P A τ)
      (#σ.A', mvPolynomialLeCard C σ, boundToNat P A σ) := by
  obtain ⟨hn, hl, hm, hF⟩ := hr
  have s1 : (τ.A' ×ˢ τ.A').filter (fun p => τ.lam.r p.1 p.2) ⊆
      (σ.A' ×ˢ σ.A').filter (fun p => σ.lam.r p.1 p.2) := by
    rw [hA]; intro x hx; simp only [Finset.mem_filter] at hx ⊢; exact ⟨hx.1, hl hx.2⟩
  have s2 : (C ×ˢ C).filter (fun p => τ.mu.r p.1 p.2) ⊆ (C ×ˢ C).filter (fun p => σ.mu.r p.1 p.2) := by
    intro x hx; simp only [Finset.mem_filter] at hx ⊢; exact ⟨hx.1, hm hx.2⟩
  have s3Impl : ((τ.A' ×ˢ C) ×ˢ (τ.A' ×ˢ C)).filter (fun p => τ.F.r p.1 p.2) ⊆
      ((σ.A' ×ˢ C) ×ˢ (σ.A' ×ˢ C)).filter (fun p => σ.F.r p.1 p.2) := by
    rw [hA]; intro x hx; simp only [Finset.mem_filter] at hx ⊢; exact ⟨hx.1, hF hx.2⟩
  have c1 := Finset.card_le_card s1
  have c2 := Finset.card_le_card s2
  have c3Impl := Finset.card_le_card s3Impl
  have hplImpl : mvPolynomialLeCard C τ ≤ mvPolynomialLeCard C σ := by unfold mvPolynomialLeCard; omega
  have hnl : ∀ q ∈ P, (bound P A + 1 - τ.n q).toNat ≤ (bound P A + 1 - σ.n q).toNat :=
    fun q _ => by have : σ.n q ≤ τ.n q := hn q; omega
  have hstrict : (∃ q ∈ P, σ.n q < τ.n q) → boundToNat P A τ < boundToNat P A σ := by
    rintro ⟨q, hq, hlt⟩
    exact Finset.sum_lt_sum hnl ⟨q, hq, by have := hle q hq; omega⟩
  rw [hA]
  rcases lt_or_eq_of_le hplImpl with hlt | heq
  · exact Prod.Lex.right _ (Prod.Lex.left _ _ hlt)
  rw [heq]
  refine Prod.Lex.right _ (Prod.Lex.right _ (hstrict ?_))
  rcases h with hLamIdentity_8 | ⟨q, hq, hupImpl⟩
  · by_contra hno
    push Not at hno
    have hneq : ∀ q ∈ P, τ.n q = σ.n q := fun q hq => le_antisymm (hno q hq) (hn q)
    have hres : existsPresheafStalk P τ.n = existsPresheafStalk P σ.n := by
      funext x q
      unfold existsPresheafStalk
      split_ifs with hq
      · rw [hneq q hq]
      · rfl
    unfold mvPolynomialLeCard at heq
    have E1Impl := Finset.eq_of_subset_of_card_le s1 (by omega)
    have E2 := Finset.eq_of_subset_of_card_le s2 (by omega)
    have E3 := Finset.eq_of_subset_of_card_le s3Impl (by omega)
    refine absurd (filterUpwardsInProof_3 P B C σ τ hA hres ?_ ?_ ?_) hLamIdentity_8.ne
    · intro a ha a' ha'
      refine ⟨fun h => hl h, fun h => ?_⟩
      have hx : (a, a') ∈ (σ.A' ×ˢ σ.A').filter (fun p => σ.lam.r p.1 p.2) :=
        Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨ha, ha'⟩, h⟩
      rw [← E1Impl] at hx
      exact (Finset.mem_filter.1 hx).2
    · intro c hc c' hc'
      refine ⟨fun h => hm h, fun h => ?_⟩
      have hx : (c, c') ∈ (C ×ˢ C).filter (fun p => σ.mu.r p.1 p.2) :=
        Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hc, hc'⟩, h⟩
      rw [← E2] at hx
      exact (Finset.mem_filter.1 hx).2
    · intro x hx y hy
      refine ⟨fun h => hF h, fun h => ?_⟩
      have hz : (x, y) ∈ ((σ.A' ×ˢ C) ×ˢ (σ.A' ×ˢ C)).filter (fun p => σ.F.r p.1 p.2) :=
        Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hx, hy⟩, h⟩
      rw [← E3] at hz
      exact (Finset.mem_filter.1 hz).2
  · exact ⟨q, hq, by rw [hupImpl, Function.update_self]; omega⟩

private theorem isAdmissibleHa (P : Finset (HeightOneSpectrum (𝓞 K))) (A C : Finset K) (σ : MvPolynomialSmallAevalIsLeftData K)
    (hvImpl : σ.IsAdmissibleImpl P A C) (D : Finset K) (hD : D ⊆ σ.A') (hD0 : D.Nonempty) :
    ({ σ with A' := D } : MvPolynomialSmallAevalIsLeftData K).IsAdmissibleImpl P A C := by
  obtain ⟨h1, -, h3, h4, h5⟩ := hvImpl
  exact ⟨hD.trans h1, hD0, fun a ha a' ha' c hc c' hc' h => h3 a (hD ha) a' (hD ha') c hc c' hc' h,
    fun a ha a' ha' c hc c' hc' h h' => h4 a (hD ha) a' (hD ha') c hc c' hc' h h',
    fun a ha a' ha' c hc h => h5 a (hD ha) a' (hD ha') c hc h⟩

private theorem unfoldMatrix_8 (B C : Finset K) (R₀ : ℕ) (σ : MvPolynomialSmallAevalIsLeftData K)
    (h : ∀ a ∈ σ.A', #B * #C ≤ 2 * #((B ×ˢ C).filter fun p => σ.submatrixInProof C a p.2 < R₀)) : σ.FilterSubmatrixCondition B C R₀ := by
  unfold FilterSubmatrixCondition
  rw [matrixInProof_18.filterIdentity_12, Finset.mul_sum, mul_assoc, ← smul_eq_mul, ← Finset.sum_const]
  exact Finset.sum_le_sum h

private theorem unfoldMatrixMemFilter_2 (B C : Finset K) (R₀ : ℕ) (σ : MvPolynomialSmallAevalIsLeftData K) :
    ({ σ with A' := σ.supportLeLog B C R₀ } : MvPolynomialSmallAevalIsLeftData K).FilterSubmatrixCondition B C R₀ := by
  refine unfoldMatrix_8 B C R₀ _ fun _ ha => ?_
  have hb := (Finset.mem_filter.1 ha).2
  refine hb.trans (Nat.mul_le_mul_left 2 (Finset.card_le_card fun p hp => ?_))
  simp only [Finset.mem_filter] at hp ⊢
  refine ⟨hp.1, lt_of_le_of_lt (Finset.card_le_card fun x hx => ?_) hp.2⟩
  simp only [Finset.mem_filter, Finset.mem_product] at hx ⊢
  exact ⟨⟨Finset.filter_subset _ _ hx.1.1, hx.1.2⟩, hx.2⟩

private theorem unfoldMatrixMemFilter (B C : Finset K) (R₀ : ℕ) (σ : MvPolynomialSmallAevalIsLeftData K) (h : σ.A' ⊆ σ.supportLeLog B C R₀) :
    σ.FilterSubmatrixCondition B C R₀ :=
  unfoldMatrix_8 B C R₀ σ fun _ ha => (Finset.mem_filter.1 (h ha)).2

private theorem logBound_677 (hE : MatrixLogCondition) {α β : Type} (B C : Finset K) (σ : MvPolynomialSmallAevalIsLeftData K) (D : Finset K)
    (hD : D ⊆ σ.A') (hD0 : D.Nonempty) (hR0Impl : (σ.A' \ D).Nonempty) (hB : B.Nonempty) (hC : C.Nonempty)
    (X : K × K × K → α) (Y : K × K × K → β) :
    (σ.castGtNeSec B C).suppInProof X Y ≤ Real.log 2 + (#D / #σ.A' : ℝ) * (matrixInProof_18.iocLeB (D ×ˢ B ×ˢ C)).suppInProof X Y +
        (#(σ.A' \ D) / #σ.A' : ℝ) * (matrixInProof_18.iocLeB ((σ.A' \ D) ×ˢ B ×ˢ C)).suppInProof X Y ∧
      (#(σ.A' \ D) / #σ.A' : ℝ) * (matrixInProof_18.iocLeB ((σ.A' \ D) ×ˢ B ×ˢ C)).suppInProof X Y ≤
        (σ.castGtNeSec B C).suppInProof X Y := by
  have hs : σ.A' ×ˢ B ×ˢ C \ D ×ˢ B ×ˢ C = (σ.A' \ D) ×ˢ B ×ˢ C := by
    ext ⟨a, b, c⟩; simp only [Finset.mem_sdiff, Finset.mem_product]; tauto
  have ht : D ×ˢ B ×ˢ C ⊆ σ.A' ×ˢ B ×ˢ C := Finset.product_subset_product_left hD
  have ht0Impl : (D ×ˢ B ×ˢ C).Nonempty := hD0.product (hB.product hC)
  have hu0 : (σ.A' ×ˢ B ×ˢ C \ D ×ˢ B ×ˢ C).Nonempty := by rw [hs]; exact hR0Impl.product (hB.product hC)
  have hA0Impl : (0 : ℝ) < #σ.A' := by exact_mod_cast (hD0.mono hD).card_pos
  have hB0 : (0 : ℝ) < #B := by exact_mod_cast hB.card_pos
  have hC0Impl : (0 : ℝ) < #C := by exact_mod_cast hC.card_pos
  have p1 : (#(D ×ˢ B ×ˢ C) / #(σ.A' ×ˢ B ×ˢ C) : ℝ) = #D / #σ.A' := by
    simp only [Finset.card_product, Nat.cast_mul]; field_simp
  have p2 : (#(σ.A' ×ˢ B ×ˢ C \ D ×ˢ B ×ˢ C) / #(σ.A' ×ˢ B ×ˢ C) : ℝ) = #(σ.A' \ D) / #σ.A' := by
    rw [hs]; simp only [Finset.card_product, Nat.cast_mul]; field_simp
  have hspImpl := matrixInProof_18.matrixInProof_213 (ht0Impl.mono ht)
  have split := matrixInProof_18.addIdentity_652 _ _ X Y ht ht0Impl hu0
  rw [p1, p2, hs] at split
  have h1 := matrixInProof_18.logBound_589 hE _ hspImpl (ht0Impl.mono ht) X Y (· ∈ D ×ˢ B ×ˢ C)
  have h2 := (hE (matrixInProof_18.iocLeB (σ.A' ×ˢ B ×ˢ C)) X Y (fun ω => (Y ω, ω ∈ D ×ˢ B ×ˢ C)) hspImpl).2.2.2.1
    fun _ _ _ _ h => congrArg Prod.fst h
  have h3 := (hE (matrixInProof_18.iocLeB (D ×ˢ B ×ˢ C)) X Y X (matrixInProof_18.matrixInProof_213 ht0Impl)).1
  have h4 : (0 : ℝ) ≤ #D / #σ.A' := by positivity
  show (matrixInProof_18.iocLeB (σ.A' ×ˢ B ×ˢ C)).suppInProof X Y ≤ _ ∧ _ ≤ (matrixInProof_18.iocLeB (σ.A' ×ˢ B ×ˢ C)).suppInProof X Y
  rw [split] at h1 h2
  exact ⟨by linarith, by nlinarith [mul_nonneg h4 h3]⟩

private theorem leSupRightLeRflLe (hE : MatrixLogCondition) (P : Finset (HeightOneSpectrum (𝓞 K))) (B C : Finset K)
    (σ : MvPolynomialSmallAevalIsLeftData K) (D : Finset K) (hD : D ⊆ σ.A') (hD0 : D.Nonempty) (hR0Impl : (σ.A' \ D).Nonempty)
    (hB : B.Nonempty) (hC : C.Nonempty) :
    σ.logInProof P B C ≤ (#D / #σ.A' : ℝ) * ({ σ with A' := D } : MvPolynomialSmallAevalIsLeftData K).logInProof P B C +
        (#(σ.A' \ D) / #σ.A' : ℝ) * ({ σ with A' := σ.A' \ D } : MvPolynomialSmallAevalIsLeftData K).logInProof P B C + 2 * Real.log 2 ∧
      (#(σ.A' \ D) / #σ.A' : ℝ) * ({ σ with A' := σ.A' \ D } : MvPolynomialSmallAevalIsLeftData K).contDiffAtIdentity P B C ≤ σ.contDiffAtIdentity P B C := by
  obtain ⟨a1, -⟩ := logBound_677 hE B C σ D hD hD0 hR0Impl hB hC (fun ω => ω.1) (fun ω => (ω.1 + ω.2.1, existsPresheafStalk P σ.n ω.1))
  obtain ⟨a2, -⟩ := logBound_677 hE B C σ D hD hD0 hR0Impl hB hC (fun ω => ω.2.2) (fun ω => (ω.1 * ω.2.2, Quotient.mk σ.lam ω.1, Quotient.mk σ.mu ω.2.2))
  obtain ⟨-, b1Impl⟩ := logBound_677 hE B C σ D hD hD0 hR0Impl hB hC (fun ω => ω.1) (fun ω => existsPresheafStalk P σ.n ω.1)
  obtain ⟨-, b2Impl⟩ := logBound_677 hE B C σ D hD hD0 hR0Impl hB hC (fun ω => ω.2.1) (fun ω => existsPresheafStalk P σ.n ω.2.1)
  obtain ⟨-, b3Impl⟩ := logBound_677 hE B C σ D hD hD0 hR0Impl hB hC (fun ω => ω.1) (fun ω => Quotient.mk σ.lam ω.1)
  obtain ⟨-, b4Impl⟩ := logBound_677 hE B C σ D hD hD0 hR0Impl hB hC (fun ω => ω.2.2) (fun ω => Quotient.mk σ.mu ω.2.2)
  obtain ⟨-, pointSubmoduleLePow⟩ := logBound_677 hE B C σ D hD hD0 hR0Impl hB hC (fun ω => ω.1 * ω.2.2) (fun ω => Quotient.mk σ.F (ω.1, ω.2.2))
  constructor
  · simp only [logInProof, castGtNeSec] at *; linarith
  · simp only [contDiffAtIdentity, castGtNeSec, mul_add] at *; linarith

end MvPolynomialSmallAevalIsLeftData

open MvPolynomialSmallAevalIsLeftData in
private theorem logBound_692 (hE : MatrixLogCondition) (ε κ : ℝ) (R₀ : ℕ) {K : Type} [Field K] [NumberField K]
    (P : Finset (HeightOneSpectrum (𝓞 K))) (A B C : Finset K) (hε : 0 < ε) (hκ : 0 < κ)
    (hB : B.Nonempty) (hC : C.Nonempty) (σ : MvPolynomialSmallAevalIsLeftData K) (hvImpl : σ.IsAdmissibleImpl P A C) :
    ∃ L, SubmoduleMatrixFrameData P A B C ε κ R₀ σ L ∧
      σ.logInProof P B C - ε * σ.contDiffAtIdentity P B C - 4 * Real.log 2 / κ ≤ logInProof_132 P B C σ L := by
  induction σ using (InvImage.wf (fun σ : MvPolynomialSmallAevalIsLeftData K => (#σ.A', mvPolynomialLeCard C σ, boundToNat P A σ))
    (WellFounded.prod_lex wellFounded_lt (WellFounded.prod_lex wellFounded_lt wellFounded_lt))).induction
    with
  | _ σ ih =>
  have hc0 : 0 ≤ 4 * Real.log 2 / κ := by positivity
  by_cases hk : σ.IsAdmissibleCondition P A B C ε κ R₀ ∨ σ.SizesCondition P ∨ σ.FilterSubmatrixCondition B C R₀
  · obtain ⟨h1, h2⟩ := logIdentity_198 P A B C ε κ R₀ σ hvImpl hk
    refine ⟨{σ}, h1, ?_⟩
    have := valueNonneg_355 hE P σ hvImpl.2.1 hB hC
    rw [h2]; nlinarith
  obtain ⟨hS, hdInProof, hXD⟩ : ¬ σ.IsAdmissibleCondition P A B C ε κ R₀ ∧ ¬ σ.SizesCondition P ∧ ¬ σ.FilterSubmatrixCondition B C R₀ := by tauto
  have hle := lamBound_9 P A σ hvImpl.1 hdInProof
  have pairInProof_27 : ∃ a ∈ σ.A', ∃ a' ∈ σ.A', a ≠ a' ∧ existsPresheafStalk P σ.n a = existsPresheafStalk P σ.n a' := by
    by_contra h
    push Not at h
    exact hdInProof fun a ha a' ha' he => by_contra fun hNeInProof => h a ha a' ha' hNeInProof he
  by_cases absoluteValueInProof_14 : ∃ τ₁ τ₂, DimSubmoduleCondition P A B C σ τ₁ τ₂ ε
  · obtain ⟨τ₁, τ₂, ⟨hv1, hv2Impl, hd, hu, hr⟩, hl, hp⟩ := absoluteValueInProof_14
    have hr1 := hr τ₁ (by simp)
    have hr2Impl := hr τ₂ (by simp)
    have algebraMapInProof_146 : (0 : ℝ) < #σ.A' := by exact_mod_cast hvImpl.2.1.card_pos
    rcases hv2Impl with h2InProof_5 | hv2Impl
    · have hA1 : τ₁.A' = σ.A' := by rw [← hu, h2InProof_5, Finset.union_empty]
      have hlt := lexStrictBound P A B C σ τ₁ hA1 hr1 hle (by
        rcases hp with hp | ⟨-, -, -, -, -, hq⟩
        · left; simpa [eNNRealLeBall, hA1, h2InProof_5, algebraMapInProof_146.ne'] using hp
        · exact Or.inr hq)
      obtain ⟨L, hL, hm⟩ := ih τ₁ hlt hv1
      obtain ⟨hL', he⟩ := logIdentity_194    P A B C ε κ R₀ σ τ₁ L hL hA1 hr1
      refine ⟨L, hL', ?_⟩
      rw [he]
      simp only [eNNRealLeBall, hA1, h2InProof_5, Finset.card_empty, Nat.cast_zero, zero_div, zero_mul, add_zero,
        div_self algebraMapInProof_146.ne', one_mul] at hl
      linarith
    · have hn1 := hv1.2.1
      have hn2 := hv2Impl.2.1
      have hs1 : τ₁.A' ⊂ σ.A' := by
        rw [← hu]; exact Finset.ssubset_iff_subset_ne.2 ⟨Finset.subset_union_left, fun h => by
          obtain ⟨x, hx⟩ := hn2
          exact Finset.disjoint_left.1 hd (h ▸ Finset.mem_union_right _ hx) hx⟩
      have hs2Impl : τ₂.A' ⊂ σ.A' := by
        rw [← hu]; exact Finset.ssubset_iff_subset_ne.2 ⟨Finset.subset_union_right, fun h => by
          obtain ⟨x, hx⟩ := hn1
          exact Finset.disjoint_right.1 hd (h ▸ Finset.mem_union_left _ hx) hx⟩
      obtain ⟨L₁, hL₁, hm₁⟩ := ih τ₁ (Prod.Lex.left _ _ (Finset.card_lt_card hs1)) hv1
      obtain ⟨L₂, hL₂, hm₂⟩ := ih τ₂ (Prod.Lex.left _ _ (Finset.card_lt_card hs2Impl)) hv2Impl
      obtain ⟨h, hsum⟩ := logIdentity_227 P A B C ε κ R₀ σ τ₁ τ₂ L₁ L₂ hL₁ hL₂ hr1 hr2Impl hd hu hn1 hn2
      refine ⟨L₁ ∪ L₂, h, ?_⟩
      rw [hsum]
      have hp1 : (0 : ℝ) ≤ #τ₁.A' / #σ.A' := by positivity
      have hp2 : (0 : ℝ) ≤ #τ₂.A' / #σ.A' := by positivity
      have hInrMembership : (#τ₁.A' / #σ.A' : ℝ) + #τ₂.A' / #σ.A' = 1 := by
        rw [← add_div, div_eq_one_iff_eq algebraMapInProof_146.ne', ← hu, Finset.card_union_of_disjoint hd, Nat.cast_add]
      unfold eNNRealLeBall at hl
      nlinarith [mul_le_mul_of_nonneg_left hm₁ hp1, mul_le_mul_of_nonneg_left hm₂ hp2]
  · have hUnivGtGood : κ / 2 * #σ.A' ≤ #(σ.supportLeLog B C R₀) := by
      by_contra h
      push Not at h
      exact hS ⟨hvImpl, pairInProof_27, h, fun τ₁ τ₂ hc => absoluteValueInProof_14 ⟨τ₁, τ₂, hc⟩⟩
    have algebraMapInProof_146 : (0 : ℝ) < #σ.A' := by exact_mod_cast hvImpl.2.1.card_pos
    have hDsub : σ.supportLeLog B C R₀ ⊆ σ.A' := Finset.filter_subset _ _
    have hD0 : (σ.supportLeLog B C R₀).Nonempty := by
      rw [← Finset.card_pos]
      have : (0 : ℝ) < #(σ.supportLeLog B C R₀) := lt_of_lt_of_le (by positivity) hUnivGtGood
      exact_mod_cast this
    have hR0Impl : (σ.A' \ σ.supportLeLog B C R₀).Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at h
      exact hXD (unfoldMatrixMemFilter B C R₀ σ h)
    have rationalInProof_3 := isAdmissibleHa P A C σ hvImpl _ hDsub hD0
    have aevalPderiv_4 := isAdmissibleHa P A C σ hvImpl _ Finset.sdiff_subset hR0Impl
    obtain ⟨RangeBoundLieSubalgebraCondition, indepInProof_39, hMultiplicityEqBy⟩ := ih { σ with A' := σ.A' \ σ.supportLeLog B C R₀ }
      (Prod.Lex.left _ _ (Finset.card_lt_card (Finset.sdiff_ssubset hDsub hD0))) aevalPderiv_4
    obtain ⟨hs1, hs2Impl⟩ := logIdentity_198 P A B C ε κ R₀ _ rationalInProof_3 (Or.inr (Or.inr (unfoldMatrixMemFilter_2 B C R₀ σ)))
    obtain ⟨h, hsum⟩ := logIdentity_227 P A B C ε κ R₀ σ _ _ _ RangeBoundLieSubalgebraCondition hs1 indepInProof_39
      ⟨le_rfl, le_rfl, le_rfl, le_rfl⟩ ⟨le_rfl, le_rfl, le_rfl, le_rfl⟩ Finset.disjoint_sdiff
      (Finset.union_sdiff_of_subset hDsub) hD0 hR0Impl
    refine ⟨_, h, ?_⟩
    rw [hsum, hs2Impl]
    obtain ⟨hc1, hc2Impl⟩ := leSupRightLeRflLe hE P B C σ _ hDsub hD0 hR0Impl hB hC
    have hValueEqZero_17 : (0 : ℝ) ≤ #(σ.A' \ σ.supportLeLog B C R₀) / #σ.A' := by positivity
    have hInrMembership : (#(σ.supportLeLog B C R₀) / #σ.A' : ℝ) + #(σ.A' \ σ.supportLeLog B C R₀) / #σ.A' = 1 := by
      rw [← add_div, div_eq_one_iff_eq algebraMapInProof_146.ne', ← Nat.cast_add, add_comm, Finset.card_sdiff_add_card_eq_card hDsub]
    have hpD : κ / 2 ≤ (#(σ.supportLeLog B C R₀) / #σ.A' : ℝ) := by rw [le_div_iff₀ algebraMapInProof_146]; exact hUnivGtGood
    have hMulLeMulOfNonnegLeftIdentity_2 : 2 * Real.log 2 ≤ 4 * Real.log 2 / κ * (#(σ.supportLeLog B C R₀) / #σ.A' : ℝ) := by
      have h2 : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
      calc 2 * Real.log 2 = 4 * Real.log 2 / κ * (κ / 2) := by field_simp; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hpD (by positivity)
    have hValueNonnegIdentity_19 := valueNonneg_355 hE P ({ σ with A' := σ.A' \ σ.supportLeLog B C R₀ } : MvPolynomialSmallAevalIsLeftData K) hR0Impl hB hC
    nlinarith [mul_le_mul_of_nonneg_left hMultiplicityEqBy hValueEqZero_17, mul_le_mul_of_nonneg_left hc2Impl hε.le]

theorem logBound_194 : NumberFieldHeightOneSpectrum_76 := by
  intro hE ε κ R₀ K _ _ P A B C σ₀ hε hκ _ hB hC _ hvImpl
  obtain ⟨L, ⟨h1, h2, h3⟩, h4⟩ := logBound_692 hE ε κ R₀ P A B C hε hκ hB hC σ₀ hvImpl
  exact ⟨L, h1, h2, h3, h4⟩

end Corollaries.SumProduct
