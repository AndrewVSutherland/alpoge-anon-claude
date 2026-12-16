module
public import P.EffectiveVojtaInequality.SumProductEstimates.Count2
public import P.EffectiveVojtaInequality.SumProductEstimates.AddSubgroup
public import P.EffectiveVojtaInequality.SumProductEstimates.OneLeTrace
public import P.EffectiveVojtaInequality.SumProductEstimates.MulEdivAddEmodHeightOneSpectrum
public import P.EffectiveVojtaInequality.SumProductEstimates.UnfoldMatrixGt
public import P.EffectiveVojtaInequality.SumProductEstimates.PowBound

@[expose] public section

noncomputable section
namespace Corollaries.SumProduct.LeAbsFxyTheory
open Finset Real NumberField IsDedekindDomain SubringOrderCondition MulEdivAddEmodEmodLtOfPosTheory
open scoped Classical

section Laws
variable {Ω α β γ : Type}

private lemma unfoldMatrixGt_2 (μ : matrixInProof_18 Ω) (X : Ω → α) (f : α → β) (hf : Function.Injective f) :
    μ.existsNeZeroInjective (fun ω => f (X ω)) = μ.existsNeZeroInjective X := by
  unfold matrixInProof_18.existsNeZeroInjective
  rw [show μ.supp.image (fun ω => f (X ω)) = (μ.supp.image X).image f by rw [Finset.image_image]; rfl,
    Finset.sum_image fun x _ y _ h => hf h]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [matrixInProof_18.arithmeticOrder, hf.eq_iff]

private lemma unfoldMatrixGt (μ : matrixInProof_18 Ω) (X : Ω → α) (Z : Ω → γ) (Y : Ω → β) :
    μ.suppInProof (fun ω => (Z ω, X ω)) Y = μ.suppInProof (fun ω => (X ω, Z ω)) Y := by
  unfold matrixInProof_18.suppInProof
  congr 1
  have h := unfoldMatrixGt_2 μ (fun ω => ((X ω, Z ω), Y ω)) (fun p => ((p.1.2, p.1.1), p.2))
    (fun p p' h => by
      simp only [Prod.mk.injEq] at h
      exact Prod.ext (Prod.ext h.1.2 h.1.1) h.2)
  exact h

private lemma corollariesSumProductLe (hE : MatrixLogCondition) (μ : matrixInProof_18 Ω) (hμ : μ.SuppCondition) (X : Ω → α) (Y : Ω → γ)
    (W : Ω → β) (h : μ.SuppCondition_2 (fun ω => (W ω, Y ω)) X) : μ.suppInProof X W ≤ μ.suppInProof Y W := by
  have h1 := (hE μ Y W X hμ).2.2.2.2.2
  have h2 := (hE μ X W Y hμ).2.2.2.2.2
  have h3 := (hE μ X (fun ω => (W ω, Y ω)) X hμ).2.2.2.2.1 h
  have h4 := (hE μ Y (fun ω => (W ω, X ω)) X hμ).1
  have h5 := unfoldMatrixGt μ X Y W
  linarith

private lemma subBound_49 (hE : MatrixLogCondition) (μ : matrixInProof_18 Ω) (hμ : μ.SuppCondition) {δ : Type} (X : Ω → α) (Y : Ω → β)
    (Y' : Ω → δ) (Z : Ω → γ) (hZImpl : μ.SuppCondition_2 (fun ω => (Y ω, X ω)) Z)
    (hY : μ.SuppCondition_2 (fun ω => (Y ω, Z ω)) Y') : μ.suppInProof X Y - μ.suppInProof X Y' ≤ μ.suppInProof Z Y := by
  have h1 := (hE μ Z Y X hμ).2.2.2.2.2
  have h2 := (hE μ X Y Z hμ).2.2.2.2.2
  have h3 := (hE μ Z (fun ω => (Y ω, X ω)) Z hμ).2.2.2.2.1 hZImpl
  have h4 := (hE μ X Y' (fun ω => (Y ω, Z ω)) hμ).2.2.2.1 hY
  have h5 := unfoldMatrixGt μ X Z Y
  linarith

private lemma subBound_36 (hE : MatrixLogCondition) (μ : matrixInProof_18 Ω) (hμ : μ.SuppCondition) {δ : Type} (X : Ω → α) (Y : Ω → β)
    (Y' : Ω → δ) (Z : Ω → γ) (hY : μ.SuppCondition_2 Y' (fun ω => (Y ω, Z ω))) :
    μ.suppInProof Z Y - μ.suppInProof Z (fun ω => (Y ω, X ω)) ≤ μ.suppInProof X Y - μ.suppInProof X Y' := by
  have h1 := (hE μ Z Y X hμ).2.2.2.2.2
  have h2 := (hE μ X Y Z hμ).2.2.2.2.2
  have h4 := (hE μ X (fun ω => (Y ω, Z ω)) Y' hμ).2.2.2.1 hY
  have h5 := unfoldMatrixGt μ X Z Y
  linarith

private lemma matrixInProof_213 (s : Finset Ω) (hs : s.Nonempty) : (matrixInProof_18.iocLeB s).SuppCondition := by
  refine ⟨fun _ => by simp [matrixInProof_18.iocLeB], ?_⟩
  simp only [matrixInProof_18.iocLeB, Finset.sum_const, nsmul_eq_mul]
  have : (#s : ℝ) ≠ 0 := by exact_mod_cast hs.card_pos.ne'
  field_simp

end Laws

variable {K : Type} [Field K] [NumberField K]

def logInProof_77 (K₁ : ℝ) : ℝ := 3 + Real.log (2 + 3 * K₁)

private lemma subIff_38 (q : HeightOneSpectrum (𝓞 K)) (k : ℤ) (x y : K) :
    addSubgroupInProof_21 q k x = addSubgroupInProof_21 q k y ↔ x - y ∈ addSubgroupInProof_16 q k := by
  constructor
  · intro h
    have hx : x ∈ addSubgroupInProof_21 q k x := by simp [addSubgroupInProof_21]
    rw [h] at hx
    exact hx
  · intro h
    ext z
    simp only [addSubgroupInProof_21, Set.mem_ofPred_eq]
    constructor
    · intro hz
      have := (addSubgroupInProof_16 q k).add_mem hz h
      simpa [sub_add_sub_cancel] using this
    · intro hz
      have := (addSubgroupInProof_16 q k).sub_mem hz h
      simpa [sub_sub_sub_cancel_left] using this

private lemma quotientLeLog (hE : MatrixLogCondition) {ε κ K₁ : ℝ} (hε : 0 < ε) (hK₁ : 0 < K₁) {R₀ : ℕ}
    {P : Finset (HeightOneSpectrum (𝓞 K))} {A B C : Finset K} {σ : MvPolynomialSmallAevalIsLeftData K} (hB : B.Nonempty)
    (hC : C.Nonempty) (muInProof : (0 : K) ∉ C) (hst : σ.IsAdmissibleCondition P A B C ε κ R₀) {q : HeightOneSpectrum (𝓞 K)}
    (hq : q ∈ P) {Δ : ℕ} {m : K → ℤ} {κ₁ : ℝ} (hscImpl : σ.ValuationIdentityCondition_3 B C q Δ m K₁ κ₁) :
    (σ.castGtNeSec B C).suppInProof (fun ω => (existsLogCard q m Δ ω.2.2, addSubgroupInProof_21 q (σ.n q + existsLogCard q m Δ ω.2.2) (ω.1 * ω.2.2)))
      (fun ω => Quotient.mk σ.F (ω.1, ω.2.2)) ≤ logInProof_77 K₁ + 2 * logInProof_77 K₁ / ε := by
  obtain ⟨hV, -, -, hnc⟩ := hst
  obtain ⟨hAdjoinIdentity_2, hMu_3, hMu_5, iooCarrier_4, hMu_4⟩ := hV
  obtain ⟨hΔ, hm, hexpImpl, -⟩ := hscImpl
  have hμ : (σ.castGtNeSec B C).SuppCondition := matrixInProof_213 _ (hMu_3.product (hB.product hC))
  have hsupp : ∀ ω ∈ (σ.castGtNeSec B C).supp, ω.1 ∈ σ.A' ∧ ω.2.1 ∈ B ∧ ω.2.2 ∈ C := fun ω hω => by
    simpa [MvPolynomialSmallAevalIsLeftData.castGtNeSec, matrixInProof_18.iocLeB, Finset.mem_product] using hω
  let integerInProof_28 : K × K → ℤ × Set K := fun p =>
    (existsLogCard q m Δ p.2, addSubgroupInProof_21 q (σ.n q + existsLogCard q m Δ p.2) (p.1 * p.2))
  let mu' : Setoid K := ⟨fun c c' => σ.mu.r c c' ∧ existsLogCard q m Δ c = existsLogCard q m Δ c',
    ⟨fun c => ⟨σ.mu.iseqv.refl c, rfl⟩, fun h => ⟨σ.mu.iseqv.symm h.1, h.2.symm⟩,
      fun h h' => ⟨σ.mu.iseqv.trans h.1 h'.1, h.2.trans h'.2⟩⟩⟩
  let F' : Setoid (K × K) := ⟨fun p p' => σ.F.r p p' ∧ integerInProof_28 p = integerInProof_28 p',
    ⟨fun p => ⟨σ.F.iseqv.refl p, rfl⟩, fun h => ⟨σ.F.iseqv.symm h.1, h.2.symm⟩,
      fun h h' => ⟨σ.F.iseqv.trans h.1 h'.1, h.2.trans h'.2⟩⟩⟩
  let τ₁ : MvPolynomialSmallAevalIsLeftData K := ⟨σ.A', σ.n, σ.lam, mu', F'⟩
  let τ₂ : MvPolynomialSmallAevalIsLeftData K := ⟨∅, σ.n, σ.lam, σ.mu, σ.F⟩
  have hVal : MvPolynomialSmallAevalIsLeftData.IsAdmissibleImpl P A C τ₁ := by
    refine ⟨hAdjoinIdentity_2, hMu_3, ?_, ?_, ?_⟩
    · intro a ha a' ha' c hc c' hc' h
      exact ⟨hMu_5 a ha a' ha' c hc c' hc' h.1, congrArg Prod.fst h.2⟩
    · intro a ha a' ha' c hc c' hc' hz hmuImpl
      refine ⟨iooCarrier_4 a ha a' ha' c hc c' hc' hz hmuImpl.1, ?_⟩
      show (existsLogCard q m Δ c, addSubgroupInProof_21 q (σ.n q + existsLogCard q m Δ c) (a * c)) =
        (existsLogCard q m Δ c', addSubgroupInProof_21 q (σ.n q + existsLogCard q m Δ c') (a' * c'))
      rw [hmuImpl.2, hz]
    · intro a ha a' ha' c hc h
      refine ⟨hMu_4 a ha a' ha' c hc h, ?_⟩
      show (existsLogCard q m Δ c, addSubgroupInProof_21 q (σ.n q + existsLogCard q m Δ c) (a * c)) =
        (existsLogCard q m Δ c, addSubgroupInProof_21 q (σ.n q + existsLogCard q m Δ c) (a' * c))
      have hc0 : c ≠ 0 := fun h0 => muInProof (h0 ▸ hc)
      have h2 := (addSubgroupIff_5 q σ.n a a' hq).1 (congrFun h q)
      have := mulMemAddSubgroup q h2 hc0
      rw [sub_mul] at this
      refine Prod.ext rfl ((subIff_38 _ _ _ _).2 ?_)
      exact addSubgroupBound q (by linarith [valuationIdentityBound_2 q m hΔ c]) this
  have hstepImpl : MvPolynomialSmallAevalIsLeftData.MatrixTranslateIsSymmPhaseCases P A C σ τ₁ τ₂ := by
    refine ⟨hVal, Or.inl rfl, Finset.disjoint_empty_right _, Finset.union_empty _, ?_⟩
    intro τ hτ
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hτ
    rcases hτ with rfl | rfl
    · exact ⟨le_rfl, le_rfl, Setoid.le_def.2 fun h => h.1, Setoid.le_def.2 fun h => h.1⟩
    · exact ⟨le_rfl, le_rfl, le_rfl, le_rfl⟩
  have hcard : (#σ.A' : ℝ) ≠ 0 := by exact_mod_cast hMu_3.card_pos.ne'
  have spanUniv_33 : ∀ f : MvPolynomialSmallAevalIsLeftData K → ℝ, MvPolynomialSmallAevalIsLeftData.eNNRealLeBall σ τ₁ τ₂ f = f τ₁ := by
    intro f
    show (#σ.A' / #σ.A' : ℝ) * f τ₁ + (#(∅ : Finset K) / #σ.A' : ℝ) * f τ₂ = f τ₁
    rw [div_self hcard]
    simp
  have absoluteValueInProof_14 := hnc τ₁ τ₂
  unfold MvPolynomialSmallAevalIsLeftData.DimSubmoduleCondition at absoluteValueInProof_14
  rw [spanUniv_33, spanUniv_33] at absoluteValueInProof_14
  set μ := σ.castGtNeSec B C with fractionalIdeal_5
  have hlevel : μ.suppInProof (fun ω => existsLogCard q m Δ ω.2.2) (fun ω => Quotient.mk σ.mu ω.2.2) ≤ logInProof_77 K₁ := by
    set J : K × K × K → ℤ := fun ω => (valuationIdentity q ω.2.2 - m ω.2.2) / analyticAtEqEval Δ with hJImpl
    have hd := valuePos_80 hΔ
    have h1 : μ.suppInProof (fun ω => existsLogCard q m Δ ω.2.2) (fun ω => Quotient.mk σ.mu ω.2.2) ≤
        μ.suppInProof J (fun ω => Quotient.mk σ.mu ω.2.2) := by
      refine corollariesSumProductLe hE μ hμ _ _ _ fun ω hω ω' hScIdentity_4 h => ?_
      obtain ⟨h1, h2⟩ := Prod.mk.inj h
      have hmcImpl : m ω.2.2 = m ω'.2.2 := hm _ (hsupp ω hω).2.2 _ (hsupp ω' hScIdentity_4).2.2 (Quotient.exact h1)
      show m ω.2.2 + analyticAtEqEval Δ * J ω = m ω'.2.2 + analyticAtEqEval Δ * J ω'
      rw [hmcImpl, h2]
    have h2 := (hE μ J (fun ω => Quotient.mk σ.mu ω.2.2) J hμ).2.1
    have h3 := DivLtDivOfPosLeftNatAbsEqNatAbsIffTheory.oneLeTrace μ J hμ
    have hptImpl : ∀ ω, |(J ω : ℝ)| ≤ |(valuationIdentity q ω.2.2 : ℝ) - m ω.2.2| / analyticAtEqEval Δ + 1 := by
      intro ω
      have e1 := Int.mul_ediv_add_emod (valuationIdentity q ω.2.2 - m ω.2.2) (analyticAtEqEval Δ)
      have e2 := Int.emod_nonneg (valuationIdentity q ω.2.2 - m ω.2.2) hd.ne'
      have e3Impl := Int.emod_lt_of_pos (valuationIdentity q ω.2.2 - m ω.2.2) hd
      have hdR : (0 : ℝ) < analyticAtEqEval Δ := by exact_mod_cast hd
      have key : (analyticAtEqEval Δ : ℝ) * |(J ω : ℝ)| ≤ |(valuationIdentity q ω.2.2 : ℝ) - m ω.2.2| + analyticAtEqEval Δ := by
        have e1' : (analyticAtEqEval Δ : ℝ) * (J ω : ℝ) + ((valuationIdentity q ω.2.2 - m ω.2.2) % analyticAtEqEval Δ : ℤ) =
            (valuationIdentity q ω.2.2 : ℝ) - m ω.2.2 := by exact_mod_cast e1
        have e2' : (0 : ℝ) ≤ ((valuationIdentity q ω.2.2 - m ω.2.2) % analyticAtEqEval Δ : ℤ) := by exact_mod_cast e2
        have e3' : (((valuationIdentity q ω.2.2 - m ω.2.2) % analyticAtEqEval Δ : ℤ) : ℝ) < analyticAtEqEval Δ := by exact_mod_cast e3Impl
        rw [← abs_of_pos hdR, ← abs_mul, abs_of_pos hdR]
        have : (analyticAtEqEval Δ : ℝ) * (J ω : ℝ) = ((valuationIdentity q ω.2.2 : ℝ) - m ω.2.2) -
            ((valuationIdentity q ω.2.2 - m ω.2.2) % analyticAtEqEval Δ : ℤ) := by linarith
        rw [this]
        refine (abs_sub _ _).trans ?_
        rw [abs_of_nonneg e2']
        linarith
      rw [div_add_one hdR.ne', le_div_iff₀ hdR]
      linarith
    have hExpEqExpLog : μ.suppInProof_3 (fun ω => |(J ω : ℝ)|) ≤ 1 + 3 * K₁ := by
      have hdR : (0 : ℝ) < analyticAtEqEval Δ := by exact_mod_cast hd
      have lamInProof_82 : (Δ : ℝ) ≤ 3 * analyticAtEqEval Δ := by
        have : (Δ : ℤ) ≤ 3 * analyticAtEqEval Δ := by unfold analyticAtEqEval; omega
        exact_mod_cast this
      have hle : μ.suppInProof_3 (fun ω => |(J ω : ℝ)|) ≤
          μ.suppInProof_3 (fun ω => |(valuationIdentity q ω.2.2 : ℝ) - m ω.2.2|) / analyticAtEqEval Δ + 1 := by
        unfold matrixInProof_18.suppInProof_3
        calc ∑ ω ∈ μ.supp, μ.w ω * |(J ω : ℝ)|
            ≤ ∑ ω ∈ μ.supp, μ.w ω * (|(valuationIdentity q ω.2.2 : ℝ) - m ω.2.2| / analyticAtEqEval Δ + 1) :=
              Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (hptImpl ω) (hμ.1 ω)
          _ = (∑ ω ∈ μ.supp, μ.w ω * |(valuationIdentity q ω.2.2 : ℝ) - m ω.2.2|) / analyticAtEqEval Δ + ∑ ω ∈ μ.supp, μ.w ω := by
              rw [Finset.sum_div, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun ω _ => ?_
              ring
          _ = _ := by rw [hμ.2]
      have hK : μ.suppInProof_3 (fun ω => |(valuationIdentity q ω.2.2 : ℝ) - m ω.2.2|) / analyticAtEqEval Δ ≤ 3 * K₁ := by
        rw [div_le_iff₀ hdR]
        nlinarith
      linarith
    have hE0 : 0 ≤ μ.suppInProof_3 (fun ω => |(J ω : ℝ)|) :=
      Finset.sum_nonneg fun ω _ => mul_nonneg (hμ.1 ω) (abs_nonneg _)
    have h4 : Real.log (1 + μ.suppInProof_3 fun ω => |(J ω : ℝ)|) ≤ Real.log (2 + 3 * K₁) :=
      Real.log_le_log (by linarith) (by linarith)
    unfold logInProof_77
    linarith
  have hLogNonneg_2 : σ.logInProof P B C - τ₁.logInProof P B C ≤ logInProof_77 K₁ := by
    have hl1Impl : σ.logInProof P B C = μ.suppInProof (fun ω => ω.1) (fun ω => (ω.1 + ω.2.1, existsPresheafStalk P σ.n ω.1)) +
        μ.suppInProof (fun ω => ω.2.2) (fun ω => (ω.1 * ω.2.2, Quotient.mk σ.lam ω.1, Quotient.mk σ.mu ω.2.2)) := rfl
    have hl2Impl : τ₁.logInProof P B C = μ.suppInProof (fun ω => ω.1) (fun ω => (ω.1 + ω.2.1, existsPresheafStalk P σ.n ω.1)) +
        μ.suppInProof (fun ω => ω.2.2) (fun ω => (ω.1 * ω.2.2, Quotient.mk σ.lam ω.1, Quotient.mk mu' ω.2.2)) := rfl
    have c2 := subBound_49 hE μ hμ (fun ω => ω.2.2)
      (fun ω => (ω.1 * ω.2.2, Quotient.mk σ.lam ω.1, Quotient.mk σ.mu ω.2.2))
      (fun ω => (ω.1 * ω.2.2, Quotient.mk σ.lam ω.1, Quotient.mk mu' ω.2.2)) (fun ω => existsLogCard q m Δ ω.2.2)
      (fun ω _ ω' _ h => by
        obtain ⟨-, h2⟩ := Prod.mk.inj h
        show existsLogCard q m Δ ω.2.2 = existsLogCard q m Δ ω'.2.2
        rw [h2])
      (fun ω _ ω' _ h => by
        obtain ⟨h1, h2⟩ := Prod.mk.inj h
        obtain ⟨h11Impl, h12⟩ := Prod.mk.inj h1
        obtain ⟨hPowIdentity_174, hValueEqZero_38⟩ := Prod.mk.inj h12
        have hr : mu'.r ω.2.2 ω'.2.2 := ⟨Quotient.exact hValueEqZero_38, h2⟩
        show (ω.1 * ω.2.2, Quotient.mk σ.lam ω.1, Quotient.mk mu' ω.2.2) =
          (ω'.1 * ω'.2.2, Quotient.mk σ.lam ω'.1, Quotient.mk mu' ω'.2.2)
        rw [h11Impl, hPowIdentity_174, Quotient.sound (s := mu') hr])
    have powBoundLeTrans := (hE μ (fun ω => existsLogCard q m Δ ω.2.2) (fun ω => Quotient.mk σ.mu ω.2.2)
      (fun ω => (ω.1 * ω.2.2, Quotient.mk σ.lam ω.1, Quotient.mk σ.mu ω.2.2)) hμ).2.2.2.1 (fun ω _ ω' _ h => by
        obtain ⟨-, h2⟩ := Prod.mk.inj h
        obtain ⟨-, memComplSingletonIff_2⟩ := Prod.mk.inj h2
        exact memComplSingletonIff_2)
    rw [hl1Impl, hl2Impl]
    linarith
  have hSphereMembership : μ.suppInProof (fun ω => (existsLogCard q m Δ ω.2.2, addSubgroupInProof_21 q (σ.n q + existsLogCard q m Δ ω.2.2) (ω.1 * ω.2.2)))
      (fun ω => Quotient.mk σ.F (ω.1, ω.2.2)) - logInProof_77 K₁ ≤ σ.contDiffAtIdentity P B C - τ₁.contDiffAtIdentity P B C := by
    have hp1 : σ.contDiffAtIdentity P B C = μ.suppInProof (fun ω => ω.1) (fun ω => existsPresheafStalk P σ.n ω.1) +
        μ.suppInProof (fun ω => ω.2.1) (fun ω => existsPresheafStalk P σ.n ω.2.1) +
        μ.suppInProof (fun ω => ω.1) (fun ω => Quotient.mk σ.lam ω.1) +
        μ.suppInProof (fun ω => ω.2.2) (fun ω => Quotient.mk σ.mu ω.2.2) +
        μ.suppInProof (fun ω => ω.1 * ω.2.2) (fun ω => Quotient.mk σ.F (ω.1, ω.2.2)) := rfl
    have hp2 : τ₁.contDiffAtIdentity P B C = μ.suppInProof (fun ω => ω.1) (fun ω => existsPresheafStalk P σ.n ω.1) +
        μ.suppInProof (fun ω => ω.2.1) (fun ω => existsPresheafStalk P σ.n ω.2.1) +
        μ.suppInProof (fun ω => ω.1) (fun ω => Quotient.mk σ.lam ω.1) +
        μ.suppInProof (fun ω => ω.2.2) (fun ω => Quotient.mk mu' ω.2.2) +
        μ.suppInProof (fun ω => ω.1 * ω.2.2) (fun ω => Quotient.mk F' (ω.1, ω.2.2)) := rfl
    have subgroupInProof_2 := (hE μ (fun ω => ω.2.2) (fun ω => Quotient.mk σ.mu ω.2.2) (fun ω => Quotient.mk mu' ω.2.2)
      hμ).2.2.2.1 (fun ω _ ω' _ h => by
        have hr : mu'.r ω.2.2 ω'.2.2 := Quotient.exact h
        exact Quotient.sound hr.1)
    have decayLog := subBound_36 hE μ hμ (fun ω => ω.1 * ω.2.2) (fun ω => Quotient.mk σ.F (ω.1, ω.2.2))
      (fun ω => Quotient.mk F' (ω.1, ω.2.2)) (fun ω => (existsLogCard q m Δ ω.2.2,
        addSubgroupInProof_21 q (σ.n q + existsLogCard q m Δ ω.2.2) (ω.1 * ω.2.2))) (fun ω _ ω' _ h => by
        have hr : F'.r (ω.1, ω.2.2) (ω'.1, ω'.2.2) := Quotient.exact h
        have hr2Impl : integerInProof_28 (ω.1, ω.2.2) = integerInProof_28 (ω'.1, ω'.2.2) := hr.2
        show (Quotient.mk σ.F (ω.1, ω.2.2), integerInProof_28 (ω.1, ω.2.2)) =
          (Quotient.mk σ.F (ω'.1, ω'.2.2), integerInProof_28 (ω'.1, ω'.2.2))
        rw [Quotient.sound (s := σ.F) hr.1, hr2Impl])
    have liftExistsNatGe : μ.suppInProof (fun ω => (existsLogCard q m Δ ω.2.2, addSubgroupInProof_21 q (σ.n q + existsLogCard q m Δ ω.2.2) (ω.1 * ω.2.2)))
        (fun ω => (Quotient.mk σ.F (ω.1, ω.2.2), ω.1 * ω.2.2)) ≤
        μ.suppInProof (fun ω => existsLogCard q m Δ ω.2.2) (fun ω => (Quotient.mk σ.F (ω.1, ω.2.2), ω.1 * ω.2.2)) :=
      corollariesSumProductLe hE μ hμ _ _ _ fun ω _ ω' _ h => by
        obtain ⟨h1, h2⟩ := Prod.mk.inj h
        obtain ⟨-, h12⟩ := Prod.mk.inj h1
        have h2' : existsLogCard q m Δ ω.2.2 = existsLogCard q m Δ ω'.2.2 := h2
        have hValuationIdentity_11 : ω.1 * ω.2.2 = ω'.1 * ω'.2.2 := h12
        show (existsLogCard q m Δ ω.2.2, addSubgroupInProof_21 q (σ.n q + existsLogCard q m Δ ω.2.2) (ω.1 * ω.2.2)) =
          (existsLogCard q m Δ ω'.2.2, addSubgroupInProof_21 q (σ.n q + existsLogCard q m Δ ω'.2.2) (ω'.1 * ω'.2.2))
        rw [h2', hValuationIdentity_11]
    have impLieMem := (hE μ (fun ω => existsLogCard q m Δ ω.2.2) (fun ω => Quotient.mk σ.mu ω.2.2)
      (fun ω => (Quotient.mk σ.F (ω.1, ω.2.2), ω.1 * ω.2.2)) hμ).2.2.2.1 (fun ω hω ω' hScIdentity_4 h => by
        obtain ⟨h1, -⟩ := Prod.mk.inj h
        exact Quotient.sound (hMu_5 _ (hsupp ω hω).1 _ (hsupp ω' hScIdentity_4).1 _ (hsupp ω hω).2.2 _ (hsupp ω' hScIdentity_4).2.2
          (Quotient.exact h1)))
    rw [hp1, hp2]
    linarith
  have hK₂ : 0 ≤ logInProof_77 K₁ := by
    unfold logInProof_77
    have := Real.log_nonneg (show (1 : ℝ) ≤ 2 + 3 * K₁ by linarith)
    linarith
  have hLogEqDivNonneg_2 : 0 ≤ logInProof_77 K₁ / ε := div_nonneg hK₂ hε.le
  by_cases hlt : τ₁.contDiffAtIdentity P B C < σ.contDiffAtIdentity P B C
  · have hc : ¬ (σ.logInProof P B C - τ₁.logInProof P B C ≤ ε * (σ.contDiffAtIdentity P B C - τ₁.contDiffAtIdentity P B C)) :=
      fun h => absoluteValueInProof_14 ⟨hstepImpl, h, Or.inl hlt⟩
    rw [not_le] at hc
    have h1 := mul_le_mul_of_nonneg_left hSphereMembership hε.le
    have h2 : μ.suppInProof (fun ω => (existsLogCard q m Δ ω.2.2, addSubgroupInProof_21 q (σ.n q + existsLogCard q m Δ ω.2.2) (ω.1 * ω.2.2)))
        (fun ω => Quotient.mk σ.F (ω.1, ω.2.2)) - logInProof_77 K₁ < logInProof_77 K₁ / ε := by
      rw [lt_div_iff₀ hε]
      linarith
    have : 2 * logInProof_77 K₁ / ε = 2 * (logInProof_77 K₁ / ε) := by ring
    linarith
  · rw [not_lt] at hlt
    have : 2 * logInProof_77 K₁ / ε = 2 * (logInProof_77 K₁ / ε) := by ring
    linarith

def logInProof_115 (ε K₁ : ℝ) : ℝ := logInProof_77 K₁ + 2 * logInProof_77 K₁ / ε

def expLog_6 (ε κ₁ K₁ : ℝ) : ℝ := κ₁ / 4 * Real.exp (-4 * logInProof_115 ε K₁ / κ₁)

section BlockCopies
variable {Ω γ : Type}

private lemma swapIdentity_16 (μ : matrixInProof_18 Ω) (W : Ω → γ) (E : Ω × Ω → Prop) :
    (μ.mvPolynomialIffAeval_2 W).arithmeticOrder (fun x => E x.swap) = (μ.mvPolynomialIffAeval_2 W).arithmeticOrder E := by
  unfold matrixInProof_18.arithmeticOrder matrixInProof_18.mvPolynomialIffAeval_2
  refine Finset.sum_nbij' Prod.swap Prod.swap ?_ ?_ (fun _ _ => rfl) (fun _ _ => rfl) ?_
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_product] at hx ⊢
    exact ⟨⟨⟨hx.1.1.2, hx.1.1.1⟩, hx.1.2.symm⟩, hx.2⟩
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_product] at hx ⊢
    exact ⟨⟨⟨hx.1.1.2, hx.1.1.1⟩, hx.1.2.symm⟩, hx.2⟩
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_product] at hx
    simp only [Prod.fst_swap, Prod.snd_swap]
    rw [hx.1.2, mul_comm]

private lemma unfoldMatrix_2 (μ : matrixInProof_18 Ω) (hμ : μ.SuppCondition) (W : Ω → γ) : (μ.mvPolynomialIffAeval_2 W).SuppCondition := by
  refine ⟨fun p => ?_, ?_⟩
  · unfold matrixInProof_18.mvPolynomialIffAeval_2
    exact div_nonneg (mul_nonneg (hμ.1 _) (hμ.1 _)) (Finset.sum_nonneg fun ω _ => hμ.1 ω)
  · have h := SndSwapFstSwapTheory.unfoldMatrixGt_3 μ W hμ (fun _ => True)
    simp only [matrixInProof_18.arithmeticOrder] at h
    rw [Finset.filter_true_of_mem (fun _ _ => trivial), Finset.filter_true_of_mem (fun _ _ => trivial)] at h
    rw [h, hμ.2]

private lemma addBound_549 (μ : matrixInProof_18 Ω) (hμ : μ.SuppCondition) (E F : Ω → Prop) :
    μ.arithmeticOrder (fun ω => E ω ∨ F ω) ≤ μ.arithmeticOrder E + μ.arithmeticOrder F := by
  simp only [matrixInProof_18.arithmeticOrder, Finset.sum_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun ω _ => ?_
  have := hμ.1 ω
  split_ifs <;> simp_all

end BlockCopies

theorem expLogLeFilter (hE : MatrixLogCondition) (hC' : MatrixExpCondition_4) {ε κ κ₁ K₁ : ℝ} (hε : 0 < ε) (hκ₁ : 0 < κ₁)
    (hK₁ : 0 < K₁) {R₀ : ℕ} {P : Finset (HeightOneSpectrum (𝓞 K))} {A B C : Finset K} {σ : MvPolynomialSmallAevalIsLeftData K}
    (hB : B.Nonempty) (hC : C.Nonempty) (muInProof : (0 : K) ∉ C) (hst : σ.IsAdmissibleCondition P A B C ε κ R₀)
    {q : HeightOneSpectrum (𝓞 K)} (hq : q ∈ P) {Δ : ℕ} {m : K → ℤ} (hscImpl : σ.ValuationIdentityCondition_3 B C q Δ m K₁ κ₁) :
    ∃ x₀ : (HeightOneSpectrum (𝓞 K) → Set K) → Set K, expLog_6 ε κ₁ K₁ * #σ.A' ≤
      #(σ.A'.filter fun a => addSubgroupInProof_21 q (σ.n q + lift Δ) a = x₀ (existsPresheafStalk P σ.n a)) := by
  have hK₃ := quotientLeLog hE hε hK₁ hB hC muInProof hst hq hscImpl
  obtain ⟨hV, -, -, -⟩ := hst
  obtain ⟨-, hMu_3, -, iooCarrier_4, hMu_4⟩ := hV
  obtain ⟨hΔ, -, -, hMu_6⟩ := hscImpl
  set μ := σ.castGtNeSec B C with fractionalIdeal_5
  have hμ : μ.SuppCondition := matrixInProof_213 _ (hMu_3.product (hB.product hC))
  have hsupp : ∀ ω ∈ μ.supp, ω.1 ∈ σ.A' ∧ ω.2.1 ∈ B ∧ ω.2.2 ∈ C := fun ω hω => by
    simpa [fractionalIdeal_5, MvPolynomialSmallAevalIsLeftData.castGtNeSec, matrixInProof_18.iocLeB, Finset.mem_product] using hω
  set ν := μ.mvPolynomialIffAeval_2 σ.wxImpl with hMaxSqrtIdentity
  have hν : ν.SuppCondition := unfoldMatrix_2 μ hμ σ.wxImpl
  have hFinitePlaceIdentity_10 : ∀ x ∈ ν.supp, x.1 ∈ μ.supp ∧ x.2 ∈ μ.supp ∧ σ.wxImpl x.1 = σ.wxImpl x.2 := fun x hx => by
    simp only [hMaxSqrtIdentity, matrixInProof_18.mvPolynomialIffAeval_2, Finset.mem_filter, Finset.mem_product] at hx
    exact ⟨hx.1.1, hx.1.2, hx.2⟩
  set AddSubgroupMatrixWIdentityData : K × K × K → ℤ × Set K := fun ω =>
    (existsLogCard q m Δ ω.2.2, addSubgroupInProof_21 q (σ.n q + existsLogCard q m Δ ω.2.2) (ω.1 * ω.2.2)) with supportInProof_11
  set V : (K × K × K) × (K × K × K) → (HeightOneSpectrum (𝓞 K) → Set K) × K :=
    fun x => (existsPresheafStalk P σ.n x.1.1, x.1.2.2) with hV
  have hNormLeX : ν.suppInProof (fun x => AddSubgroupMatrixWIdentityData x.2) V ≤ logInProof_115 ε K₁ := by
    have h1 : ν.suppInProof (fun x => AddSubgroupMatrixWIdentityData x.2) V ≤ ν.suppInProof (fun x => AddSubgroupMatrixWIdentityData x.2) (fun x => Quotient.mk σ.F (x.2.1, x.2.2.2)) :=
      (hE ν (fun x => AddSubgroupMatrixWIdentityData x.2) (fun x => Quotient.mk σ.F (x.2.1, x.2.2.2)) V hν).2.2.2.1 (fun x hx y hy h => by
        obtain ⟨hx1, hx2, hxw⟩ := hFinitePlaceIdentity_10 x hx
        obtain ⟨hy1, hy2, hyw⟩ := hFinitePlaceIdentity_10 y hy
        obtain ⟨hr, hc⟩ := Prod.mk.inj h
        have fx : σ.F.r (x.1.1, x.1.2.2) (x.2.1, x.2.2.2) := by
          simp only [MvPolynomialSmallAevalIsLeftData.wxImpl, Prod.mk.injEq, Quotient.eq] at hxw
          exact iooCarrier_4 _ (hsupp _ hx1).1 _ (hsupp _ hx2).1 _ (hsupp _ hx1).2.2 _ (hsupp _ hx2).2.2 hxw.1 hxw.2.2
        have xEqZero : σ.F.r (y.1.1, y.1.2.2) (y.2.1, y.2.2.2) := by
          simp only [MvPolynomialSmallAevalIsLeftData.wxImpl, Prod.mk.injEq, Quotient.eq] at hyw
          exact iooCarrier_4 _ (hsupp _ hy1).1 _ (hsupp _ hy2).1 _ (hsupp _ hy1).2.2 _ (hsupp _ hy2).2.2 hyw.1 hyw.2.2
        have hc' : x.1.2.2 = y.1.2.2 := hc
        have fxy : σ.F.r (x.1.1, x.1.2.2) (y.1.1, y.1.2.2) := by
          rw [← hc']
          exact hMu_4 _ (hsupp _ hx1).1 _ (hsupp _ hy1).1 _ (hsupp _ hx1).2.2 hr
        exact Quotient.sound (σ.F.iseqv.trans (σ.F.iseqv.symm fx) (σ.F.iseqv.trans fxy xEqZero)))
    have h2 : ν.suppInProof (fun x => AddSubgroupMatrixWIdentityData x.2) (fun x => Quotient.mk σ.F (x.2.1, x.2.2.2)) =
        μ.suppInProof AddSubgroupMatrixWIdentityData (fun ω => Quotient.mk σ.F (ω.1, ω.2.2)) :=
      SndSwapFstSwapTheory.unfoldMatrixEq ν μ _ _ _ _ fun E =>
        SndSwapFstSwapTheory.unfoldMatrixGt_5 μ σ.wxImpl hμ (fun ω => E (AddSubgroupMatrixWIdentityData ω, Quotient.mk σ.F (ω.1, ω.2.2)))
    rw [h2] at h1
    exact h1.trans hK₃
  set submonoidInProof : (K × K × K) × (K × K × K) → Prop := fun x => (Δ : ℤ) ≤ valuationIdentity q x.2.2.2 - valuationIdentity q x.1.2.2 with hG1Impl
  have hG1Impl : κ₁ / 2 ≤ ν.arithmeticOrder submonoidInProof := by
    have h1 : ν.arithmeticOrder (fun p => (Δ : ℤ) ≤ |valuationIdentity q p.1.2.2 - valuationIdentity q p.2.2.2|) ≤
        ν.arithmeticOrder (fun x => submonoidInProof x.swap) + ν.arithmeticOrder submonoidInProof := by
      refine le_trans (IseqvProductTheory.unfoldMatrixLe_3 ν hν.1 fun x _ hx => ?_) (addBound_549 ν hν _ _)
      show (Δ : ℤ) ≤ valuationIdentity q x.1.2.2 - valuationIdentity q x.2.2.2 ∨ (Δ : ℤ) ≤ valuationIdentity q x.2.2.2 - valuationIdentity q x.1.2.2
      rcases le_abs'.1 hx with h | h
      · right; omega
      · left; omega
    rw [swapIdentity_16] at h1
    linarith
  obtain ⟨τ, hτ⟩ := hC' ν (fun x => AddSubgroupMatrixWIdentityData x.2) V submonoidInProof (logInProof_115 ε K₁) (κ₁ / 2) hν (by positivity) hNormLeX hG1Impl
  let x₀' : (HeightOneSpectrum (𝓞 K) → Set K) × K → Set K := fun v =>
    addSubgroupInProof_21 q (σ.n q + lift Δ) (Classical.epsilon (fun s : K => s ∈ (τ v).2) / v.2)
  have hdec : ∀ x ∈ ν.supp, submonoidInProof x → AddSubgroupMatrixWIdentityData x.2 = τ (V x) →
      addSubgroupInProof_21 q (σ.n q + lift Δ) x.1.1 = x₀' (existsPresheafStalk P σ.n x.1.1, x.1.2.2) := by
    intro x hx hg ht
    obtain ⟨hx1, hx2, hxw⟩ := hFinitePlaceIdentity_10 x hx
    have hc0 : x.1.2.2 ≠ 0 := fun h0 => muInProof (h0 ▸ (hsupp _ hx1).2.2)
    have hz : x.1.1 * x.1.2.2 = x.2.1 * x.2.2.2 := by
      simp only [MvPolynomialSmallAevalIsLeftData.wxImpl, Prod.mk.injEq] at hxw
      exact hxw.1
    have hMulIdentity_12 : (τ (V x)).2 = addSubgroupInProof_21 q (σ.n q + existsLogCard q m Δ x.2.2.2) (x.2.1 * x.2.2.2) := by
      rw [← ht]
    have hNeInProof : ∃ s : K, s ∈ (τ (V x)).2 := ⟨x.2.1 * x.2.2.2, by rw [hMulIdentity_12]; simp [addSubgroupInProof_21]⟩
    have hs := Classical.epsilon_spec hNeInProof
    set s := Classical.epsilon (fun s : K => s ∈ (τ (V x)).2) with hsdef
    rw [hMulIdentity_12] at hs
    have hs' : s - x.1.1 * x.1.2.2 ∈ addSubgroupInProof_16 q (σ.n q + existsLogCard q m Δ x.2.2.2) := by
      rw [hz]; exact hs
    have hm1 := mulMemAddSubgroup q hs' (inv_ne_zero hc0)
    rw [orderIdentity] at hm1
    have hlv := valuationIdentityLtAdd q m hΔ x.2.2.2
    have hmem : s / x.1.2.2 - x.1.1 ∈ addSubgroupInProof_16 q (σ.n q + lift Δ) := by
      have e : s / x.1.2.2 - x.1.1 = (s - x.1.1 * x.1.2.2) * (x.1.2.2)⁻¹ := by field_simp
      rw [e]
      refine addSubgroupBound q ?_ hm1
      have hg' : (Δ : ℤ) ≤ valuationIdentity q x.2.2.2 - valuationIdentity q x.1.2.2 := hg
      unfold lift
      omega
    show addSubgroupInProof_21 q (σ.n q + lift Δ) x.1.1 = addSubgroupInProof_21 q (σ.n q + lift Δ) (s / x.1.2.2)
    rw [subIff_38]
    have := neg_mem hmem
    rwa [neg_sub] at this
  have hSmoothHypersurfacesEqIdx : expLog_6 ε κ₁ K₁ ≤
      μ.arithmeticOrder (fun ω => addSubgroupInProof_21 q (σ.n q + lift Δ) ω.1 = x₀' (existsPresheafStalk P σ.n ω.1, ω.2.2)) := by
    have e : κ₁ / 2 / 2 * Real.exp (-2 * logInProof_115 ε K₁ / (κ₁ / 2)) = expLog_6 ε κ₁ K₁ := by
      unfold expLog_6
      rw [show -2 * logInProof_115 ε K₁ / (κ₁ / 2) = -4 * logInProof_115 ε K₁ / κ₁ by field_simp; ring]
      ring
    rw [← e, ← SndSwapFstSwapTheory.unfoldMatrixGt_3 μ σ.wxImpl hμ]
    exact hτ.trans (IseqvProductTheory.unfoldMatrixLe_3 ν hν.1 fun x hx h => hdec x hx h.1 h.2)
  set g : K → ℕ := fun c => #(σ.A'.filter fun a => addSubgroupInProof_21 q (σ.n q + lift Δ) a = x₀' (existsPresheafStalk P σ.n a, c))
    with hg
  obtain ⟨c₀, hc₀, hmax⟩ := C.exists_max_image g hC
  refine ⟨fun r => x₀' (r, c₀), ?_⟩
  have hcountImpl : #((σ.A' ×ˢ B ×ˢ C).filter fun ω =>
      addSubgroupInProof_21 q (σ.n q + lift Δ) ω.1 = x₀' (existsPresheafStalk P σ.n ω.1, ω.2.2)) = #B * ∑ c ∈ C, g c := by
    simp only [hg, Finset.card_filter, Finset.sum_product]
    have hb : ∀ a, (∑ _b ∈ B, ∑ c ∈ C, if addSubgroupInProof_21 q (σ.n q + lift Δ) a = x₀' (existsPresheafStalk P σ.n a, c) then 1 else 0) =
        #B * ∑ c ∈ C, if addSubgroupInProof_21 q (σ.n q + lift Δ) a = x₀' (existsPresheafStalk P σ.n a, c) then 1 else 0 :=
      fun a => by rw [Finset.sum_const, smul_eq_mul]
    simp only [hb]
    rw [← Finset.mul_sum, Finset.sum_comm]
  have hsum : ∑ c ∈ C, g c ≤ #C * g c₀ := by
    calc ∑ c ∈ C, g c ≤ ∑ c ∈ C, g c₀ := Finset.sum_le_sum fun c hc => hmax c hc
      _ = #C * g c₀ := by rw [Finset.sum_const, smul_eq_mul]
  have hIsProbabilityMeasureEqUnfold : μ.arithmeticOrder (fun ω => addSubgroupInProof_21 q (σ.n q + lift Δ) ω.1 = x₀' (existsPresheafStalk P σ.n ω.1, ω.2.2)) =
      (#B * ∑ c ∈ C, g c : ℕ) / (#σ.A' * #B * #C : ℝ) := by
    rw [fractionalIdeal_5, MvPolynomialSmallAevalIsLeftData.castGtNeSec, SndSwapFstSwapTheory.matrixEqFilter, Finset.card_product, Finset.card_product]
    convert congrArg (fun k : ℕ => (k : ℝ) / (#σ.A' * (#B * #C) : ℕ)) hcountImpl using 2
    · ring_nf
    · push_cast; ring_nf
  have hHAIdentity : (0 : ℝ) < #σ.A' := by exact_mod_cast hMu_3.card_pos
  have hcardB : (0 : ℝ) < #B := by exact_mod_cast hB.card_pos
  have hCardIdentity_11 : (0 : ℝ) < #C := by exact_mod_cast hC.card_pos
  have h1 := hSmoothHypersurfacesEqIdx.trans (le_of_eq hIsProbabilityMeasureEqUnfold)
  rw [le_div_iff₀ (by positivity)] at h1
  have hMinEqCard : ((#B * ∑ c ∈ C, g c : ℕ) : ℝ) ≤ #B * (#C * g c₀) := by
    have := Nat.mul_le_mul_left #B hsum
    exact_mod_cast this
  show expLog_6 ε κ₁ K₁ * #σ.A' ≤ (g c₀ : ℝ)
  have h2 : expLog_6 ε κ₁ K₁ * #σ.A' * (#B * #C) ≤ g c₀ * (#B * #C) := by nlinarith
  exact le_of_mul_le_mul_right h2 (by positivity)

end Corollaries.SumProduct.LeAbsFxyTheory
