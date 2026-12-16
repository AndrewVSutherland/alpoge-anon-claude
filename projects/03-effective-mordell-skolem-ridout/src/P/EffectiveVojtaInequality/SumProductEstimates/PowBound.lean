module
public import P.EffectiveVojtaInequality.SumProductEstimates.Count2
public import P.EffectiveVojtaInequality.SumProductEstimates.AddSubgroup
public import P.EffectiveVojtaInequality.SumProductEstimates.PowIdentity
public import P.EffectiveVojtaInequality.SumProductEstimates.MulEdivAddEmodHeightOneSpectrum

@[expose] public section

noncomputable section
namespace Corollaries.SumProduct.IseqvProductTheory
open Finset NumberField IsDedekindDomain SubringOrderCondition MulEdivAddEmodEmodLtOfPosTheory
open scoped Classical

variable {K : Type} [Field K] [NumberField K]

theorem matrixInProof_584 {Ω : Type} {s : Finset Ω} (hs : s.Nonempty) : (matrixInProof_18.iocLeB s).SuppCondition := by
  refine ⟨fun _ => by simp [matrixInProof_18.iocLeB], ?_⟩
  have : (#s : ℝ) ≠ 0 := by exact_mod_cast hs.card_pos.ne'
  simp [matrixInProof_18.iocLeB, this]

theorem isProbabilityMeasureInProof {B C : Finset K} {σ : MvPolynomialSmallAevalIsLeftData K} (hA : σ.A'.Nonempty) (hB : B.Nonempty) (hC : C.Nonempty) :
    (σ.castGtNeSec B C).SuppCondition :=
  matrixInProof_584 (hA.product (hB.product hC))

theorem unfoldMatrixLe_3 {Ω : Type} (μ : matrixInProof_18 Ω) (hμ : ∀ ω, 0 ≤ μ.w ω) {E F : Ω → Prop}
    (h : ∀ ω ∈ μ.supp, E ω → F ω) : μ.arithmeticOrder E ≤ μ.arithmeticOrder F := by
  unfold matrixInProof_18.arithmeticOrder
  refine sum_le_sum_of_subset_of_nonneg ?_ fun ω _ _ => hμ ω
  intro ω hω
  rw [mem_filter] at hω ⊢
  exact ⟨hω.1, h ω hω.1 hω.2⟩

theorem valueNonneg_72 {Ω γ : Type} (μ : matrixInProof_18 Ω) (hμ : μ.SuppCondition) (W : Ω → γ) (p : Ω × Ω) : 0 ≤ (μ.mvPolynomialIffAeval_2 W).w p := by
  unfold matrixInProof_18.mvPolynomialIffAeval_2
  exact div_nonneg (mul_nonneg (hμ.1 _) (hμ.1 _)) (sum_nonneg fun ω _ => hμ.1 ω)

theorem submatrixIdentity_35 {C : Finset K} (σ : MvPolynomialSmallAevalIsLeftData K) {ω ω' : K × K × K} (h : σ.wxImpl ω = σ.wxImpl ω') :
    σ.submatrixInProof C ω.1 ω.2.2 = σ.submatrixInProof C ω'.1 ω'.2.2 := by
  simp only [MvPolynomialSmallAevalIsLeftData.wxImpl, Prod.mk.injEq, Quotient.eq] at h
  obtain ⟨hz, hl, hm⟩ := h
  unfold MvPolynomialSmallAevalIsLeftData.submatrixInProof
  congr 1
  ext p
  simp only [mem_filter]
  constructor
  · rintro ⟨hp, h1, h2, h3⟩
    exact ⟨hp, by rw [h1, hz], σ.lam.iseqv.trans (σ.lam.iseqv.symm hl) h2, σ.mu.iseqv.trans (σ.mu.iseqv.symm hm) h3⟩
  · rintro ⟨hp, h1, h2, h3⟩
    exact ⟨hp, by rw [h1, hz], σ.lam.iseqv.trans hl h2, σ.mu.iseqv.trans hm h3⟩


theorem powBoundInProof_760 {P : Finset (HeightOneSpectrum (𝓞 K))} {A B C : Finset K} {σ : MvPolynomialSmallAevalIsLeftData K}
    (hB : B.Nonempty) (hC : C.Nonempty) (muInProof : (0 : K) ∉ C) (hvImpl : σ.IsAdmissibleImpl P A C) (q : HeightOneSpectrum (𝓞 K))
    {Δ : ℕ} (hΔ : 1 ≤ Δ) (m : K → ℤ) (R₀ : ℕ) (τ : Quotient σ.F → ℤ × Set K) {κ' : ℝ} (hκ' : 0 ≤ κ')
    (h : κ' ≤ (σ.castGtNeSec B C).arithmeticOrder fun ω =>
      (existsLogCard q m Δ ω.2.2, addSubgroupInProof_21 q (lift Δ + existsLogCard q m Δ ω.2.2) ω.2.2) = τ (Quotient.mk σ.F (ω.1, ω.2.2)) ∧
        R₀ ≤ σ.submatrixInProof C ω.1 ω.2.2) :
    κ' ^ 2 ≤ σ.submatrixValuationIdentity B C q Δ R₀ := by
  set μ := σ.castGtNeSec B C with fractionalIdeal_5
  have hμ : μ.SuppCondition := isProbabilityMeasureInProof hvImpl.2.1 hB hC
  set T : K × K × K → ℤ × Set K := fun ω => (existsLogCard q m Δ ω.2.2, addSubgroupInProof_21 q (lift Δ + existsLogCard q m Δ ω.2.2) ω.2.2)
  let rep : K × Quotient σ.lam × Quotient σ.mu → K × K × K := fun w =>
    if hw : ∃ ω ∈ μ.supp, σ.wxImpl ω = w then hw.choose else (0, 0, 0)
  have hrep : ∀ ω ∈ μ.supp, rep (σ.wxImpl ω) ∈ μ.supp ∧ σ.wxImpl (rep (σ.wxImpl ω)) = σ.wxImpl ω := by
    intro ω hω
    have hw : ∃ ω' ∈ μ.supp, σ.wxImpl ω' = σ.wxImpl ω := ⟨ω, hω, rfl⟩
    simp only [rep, hw, ↓reduceDIte]
    exact hw.choose_spec
  let τ' : K × Quotient σ.lam × Quotient σ.mu → ℤ × Set K := fun w =>
    τ (Quotient.mk σ.F ((rep w).1, (rep w).2.2))
  let G : K × Quotient σ.lam × Quotient σ.mu → Prop := fun w => R₀ ≤ σ.submatrixInProof C (rep w).1 (rep w).2.2
  have hsupp : ∀ ω ∈ μ.supp, ω.1 ∈ σ.A' ∧ ω.2.1 ∈ B ∧ ω.2.2 ∈ C := by
    intro ω hω
    simpa [fractionalIdeal_5, MvPolynomialSmallAevalIsLeftData.castGtNeSec, matrixInProof_18.iocLeB, mem_product] using hω
  have hF : ∀ ω ∈ μ.supp, Quotient.mk σ.F ((rep (σ.wxImpl ω)).1, (rep (σ.wxImpl ω)).2.2) = Quotient.mk σ.F (ω.1, ω.2.2) := by
    intro ω hω
    obtain ⟨hr, hw⟩ := hrep ω hω
    have h1 := hsupp _ hr
    have h2 := hsupp ω hω
    simp only [MvPolynomialSmallAevalIsLeftData.wxImpl, Prod.mk.injEq, Quotient.eq] at hw
    exact Quotient.sound (hvImpl.2.2.2.1 _ h1.1 _ h2.1 _ h1.2.2 _ h2.2.2 hw.1 hw.2.2)
  have hG : ∀ ω ∈ μ.supp, G (σ.wxImpl ω) ↔ R₀ ≤ σ.submatrixInProof C ω.1 ω.2.2 := by
    intro ω hω
    simp only [G]
    rw [submatrixIdentity_35 σ (hrep ω hω).2]
  have h' : κ' ≤ μ.arithmeticOrder fun ω => T ω = τ' (σ.wxImpl ω) ∧ G (σ.wxImpl ω) := by
    refine h.trans (unfoldMatrixLe_3 μ hμ.1 fun ω hω hE => ?_)
    refine ⟨?_, (hG ω hω).2 hE.2⟩
    simp only [τ', T]
    rw [hF ω hω]
    exact hE.1
  have hsq := SqSumDivLeSumSqDivMonotoneFilterTheory.powIdentity_306 μ σ.wxImpl T τ' G hμ hκ' h'
  refine hsq.trans (unfoldMatrixLe_3 _ (valueNonneg_72 μ hμ σ.wxImpl) fun x hx hE => ?_)
  have hx' : x.1 ∈ μ.supp ∧ x.2 ∈ μ.supp := by
    simp only [matrixInProof_18.mvPolynomialIffAeval_2, mem_filter, mem_product] at hx
    exact hx.1
  refine ⟨(hG x.1 hx'.1).1 hE.2, ?_⟩
  have hc0 : x.1.2.2 ≠ 0 := fun h0 => muInProof (h0 ▸ (hsupp _ hx'.1).2.2)
  obtain ⟨hl, hs⟩ := Prod.mk.injEq _ _ _ _ ▸ hE.1
  have hmem : x.2.2.2 ∈ addSubgroupInProof_21 q (lift Δ + existsLogCard q m Δ x.1.2.2) x.1.2.2 := by
    rw [hs]
    simp [addSubgroupInProof_21]
  exact valuationIdentityIdentity_44 q m hΔ hc0 hmem

end Corollaries.SumProduct.IseqvProductTheory
