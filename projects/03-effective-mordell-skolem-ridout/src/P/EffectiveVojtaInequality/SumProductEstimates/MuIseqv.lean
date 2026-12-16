module
public import P.EffectiveVojtaInequality.SumProductEstimates.Count2
public import P.EffectiveVojtaInequality.SumProductEstimates.AddSubgroup
public import P.EffectiveVojtaInequality.SumProductEstimates.OneLeTrace
public import P.EffectiveVojtaInequality.SumProductEstimates.MulEdivAddEmodHeightOneSpectrum

@[expose] public section

noncomputable section
namespace Corollaries.SumProduct.IseqvMuTheory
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

theorem liftLeLog (hE : MatrixLogCondition) {ε κ K₁ mvPolynomialInProof_61 : ℝ} (hε : 0 < ε) (hK₁ : 0 < K₁) {R₀ : ℕ}
    {P : Finset (HeightOneSpectrum (𝓞 K))} {A B C : Finset K} {σ : MvPolynomialSmallAevalIsLeftData K} (hB : B.Nonempty)
    (hC : C.Nonempty) (muInProof : (0 : K) ∉ C) (hst : σ.IsAdmissibleCondition P A B C ε κ R₀) {q : HeightOneSpectrum (𝓞 K)}
    (hq : q ∈ P) {Δ : ℕ} {m : K → ℤ} {κ₁ : ℝ} (hscImpl : σ.ValuationIdentityCondition_3 B C q Δ m K₁ κ₁)
    (hy : (σ.castGtNeSec B C).suppInProof (fun ω => addSubgroupInProof_21 q (σ.n q + lift Δ) ω.2.1) (fun ω => existsPresheafStalk P σ.n ω.2.1) ≤ mvPolynomialInProof_61) :
    (σ.castGtNeSec B C).suppInProof (fun ω => (existsLogCard q m Δ ω.2.2, addSubgroupInProof_21 q (σ.n q + lift Δ + existsLogCard q m Δ ω.2.2) (ω.1 * ω.2.2)))
      (fun ω => Quotient.mk σ.F (ω.1, ω.2.2)) ≤ logInProof_77 K₁ + (logInProof_77 K₁ + mvPolynomialInProof_61) / ε := by
  obtain ⟨hV, -, -, hnc⟩ := hst
  obtain ⟨hAdjoinIdentity_2, hMu_3, hMu_5, iooCarrier_4, hMu_4⟩ := hV
  obtain ⟨hΔ, hm, hexpImpl, -⟩ := hscImpl
  have hμ : (σ.castGtNeSec B C).SuppCondition := matrixInProof_213 _ (hMu_3.product (hB.product hC))
  have hsupp : ∀ ω ∈ (σ.castGtNeSec B C).supp, ω.1 ∈ σ.A' ∧ ω.2.1 ∈ B ∧ ω.2.2 ∈ C := fun ω hω => by
    simpa [MvPolynomialSmallAevalIsLeftData.castGtNeSec, matrixInProof_18.iocLeB, Finset.mem_product] using hω
  have hg : 1 ≤ lift Δ := by simp only [lift, analyticAtEqEval]; omega
  set n' := Function.update σ.n q (σ.n q + lift Δ) with hn'
  have hMu : ∀ x q', q' ≠ q → existsPresheafStalk P n' x q' = existsPresheafStalk P σ.n x q' := by
    intro x q' hNeInProof
    simp only [existsPresheafStalk, hn', Function.update_of_ne hNeInProof]
  have hLiftIdentity_10 : ∀ x, existsPresheafStalk P n' x q = addSubgroupInProof_21 q (σ.n q + lift Δ) x := by
    intro x
    rw [addSubgroupIdentity_5 q n' x hq]
    simp [hn', addSubgroupInProof_21]
  have hres' : ∀ a a', existsPresheafStalk P n' a = existsPresheafStalk P n' a' →
      existsPresheafStalk P σ.n a = existsPresheafStalk P σ.n a' ∧ a - a' ∈ addSubgroupInProof_16 q (σ.n q + lift Δ) := by
    intro a a' h
    have hq' : a - a' ∈ addSubgroupInProof_16 q (σ.n q + lift Δ) := by
      have := congrFun h q
      rw [hLiftIdentity_10, hLiftIdentity_10, subIff_38] at this
      exact this
    refine ⟨funext fun q' => ?_, hq'⟩
    by_cases hNeInProof : q' = q
    · subst hNeInProof
      rw [addSubgroupIff_5 q' σ.n a a' hq]
      exact addSubgroupBound q' (by omega) hq'
    · rw [← hMu a q' hNeInProof, ← hMu a' q' hNeInProof, h]
  have hMu_2 : ∀ a a', existsPresheafStalk P σ.n a = existsPresheafStalk P σ.n a' →
      addSubgroupInProof_21 q (σ.n q + lift Δ) a = addSubgroupInProof_21 q (σ.n q + lift Δ) a' → existsPresheafStalk P n' a = existsPresheafStalk P n' a' := by
    intro a a' h1 h2
    funext q'
    by_cases hNeInProof : q' = q
    · subst hNeInProof
      rw [hLiftIdentity_10, hLiftIdentity_10, h2]
    · rw [hMu a q' hNeInProof, hMu a' q' hNeInProof, h1]
  let integerInProof_28 : K × K → ℤ × Set K := fun p =>
    (existsLogCard q m Δ p.2, addSubgroupInProof_21 q (σ.n q + lift Δ + existsLogCard q m Δ p.2) (p.1 * p.2))
  let mu' : Setoid K := ⟨fun c c' => σ.mu.r c c' ∧ existsLogCard q m Δ c = existsLogCard q m Δ c',
    ⟨fun c => ⟨σ.mu.iseqv.refl c, rfl⟩, fun h => ⟨σ.mu.iseqv.symm h.1, h.2.symm⟩,
      fun h h' => ⟨σ.mu.iseqv.trans h.1 h'.1, h.2.trans h'.2⟩⟩⟩
  let F' : Setoid (K × K) := ⟨fun p p' => σ.F.r p p' ∧ integerInProof_28 p = integerInProof_28 p',
    ⟨fun p => ⟨σ.F.iseqv.refl p, rfl⟩, fun h => ⟨σ.F.iseqv.symm h.1, h.2.symm⟩,
      fun h h' => ⟨σ.F.iseqv.trans h.1 h'.1, h.2.trans h'.2⟩⟩⟩
  let τ₁ : MvPolynomialSmallAevalIsLeftData K := ⟨σ.A', n', σ.lam, mu', F'⟩
  let τ₂ : MvPolynomialSmallAevalIsLeftData K := ⟨∅, σ.n, σ.lam, σ.mu, σ.F⟩
  have hVal : MvPolynomialSmallAevalIsLeftData.IsAdmissibleImpl P A C τ₁ := by
    refine ⟨hAdjoinIdentity_2, hMu_3, ?_, ?_, ?_⟩
    · intro a ha a' ha' c hc c' hc' h
      exact ⟨hMu_5 a ha a' ha' c hc c' hc' h.1, congrArg Prod.fst h.2⟩
    · intro a ha a' ha' c hc c' hc' hz hmuImpl
      refine ⟨iooCarrier_4 a ha a' ha' c hc c' hc' hz hmuImpl.1, ?_⟩
      show (existsLogCard q m Δ c, addSubgroupInProof_21 q (σ.n q + lift Δ + existsLogCard q m Δ c) (a * c)) =
        (existsLogCard q m Δ c', addSubgroupInProof_21 q (σ.n q + lift Δ + existsLogCard q m Δ c') (a' * c'))
      rw [hmuImpl.2, hz]
    · intro a ha a' ha' c hc h
      obtain ⟨h1, h2⟩ := hres' a a' h
      refine ⟨hMu_4 a ha a' ha' c hc h1, ?_⟩
      show (existsLogCard q m Δ c, addSubgroupInProof_21 q (σ.n q + lift Δ + existsLogCard q m Δ c) (a * c)) =
        (existsLogCard q m Δ c, addSubgroupInProof_21 q (σ.n q + lift Δ + existsLogCard q m Δ c) (a' * c))
      have hc0 : c ≠ 0 := fun h0 => muInProof (h0 ▸ hc)
      have := mulMemAddSubgroup q h2 hc0
      rw [sub_mul] at this
      refine Prod.ext rfl ((subIff_38 _ _ _ _).2 ?_)
      exact addSubgroupBound q (by linarith [valuationIdentityBound_2 q m hΔ c]) this
  have hstepImpl : MvPolynomialSmallAevalIsLeftData.MatrixTranslateIsSymmPhaseCases P A C σ τ₁ τ₂ := by
    refine ⟨hVal, Or.inl rfl, Finset.disjoint_empty_right _, Finset.union_empty _, ?_⟩
    intro τ hτ
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hτ
    rcases hτ with rfl | rfl
    · refine ⟨fun q' => ?_, le_rfl, Setoid.le_def.2 fun h => h.1, Setoid.le_def.2 fun h => h.1⟩
      by_cases hNeInProof : q' = q
      · subst hNeInProof
        show σ.n q' ≤ Function.update σ.n q' (σ.n q' + lift Δ) q'
        rw [Function.update_self]
        omega
      · show σ.n q' ≤ Function.update σ.n q (σ.n q + lift Δ) q'
        rw [Function.update_of_ne hNeInProof]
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
  have hLogNonneg_2 : σ.logInProof P B C - τ₁.logInProof P B C ≤ mvPolynomialInProof_61 + logInProof_77 K₁ := by
    have hl1Impl : σ.logInProof P B C = μ.suppInProof (fun ω => ω.1) (fun ω => (ω.1 + ω.2.1, existsPresheafStalk P σ.n ω.1)) +
        μ.suppInProof (fun ω => ω.2.2) (fun ω => (ω.1 * ω.2.2, Quotient.mk σ.lam ω.1, Quotient.mk σ.mu ω.2.2)) := rfl
    have hl2Impl : τ₁.logInProof P B C = μ.suppInProof (fun ω => ω.1) (fun ω => (ω.1 + ω.2.1, existsPresheafStalk P n' ω.1)) +
        μ.suppInProof (fun ω => ω.2.2) (fun ω => (ω.1 * ω.2.2, Quotient.mk σ.lam ω.1, Quotient.mk mu' ω.2.2)) := rfl
    have c1 := subBound_49 hE μ hμ (fun ω => ω.1) (fun ω => (ω.1 + ω.2.1, existsPresheafStalk P σ.n ω.1))
      (fun ω => (ω.1 + ω.2.1, existsPresheafStalk P n' ω.1)) (fun ω => addSubgroupInProof_21 q (σ.n q + lift Δ) ω.1)
      (fun ω _ ω' _ h => by
        obtain ⟨-, h2⟩ := Prod.mk.inj h
        show addSubgroupInProof_21 q _ ω.1 = addSubgroupInProof_21 q _ ω'.1
        rw [h2])
      (fun ω _ ω' _ h => by
        obtain ⟨h1, h2⟩ := Prod.mk.inj h
        obtain ⟨h11Impl, h12⟩ := Prod.mk.inj h1
        show (ω.1 + ω.2.1, existsPresheafStalk P n' ω.1) = (ω'.1 + ω'.2.1, existsPresheafStalk P n' ω'.1)
        rw [h11Impl, hMu_2 _ _ h12 h2])
    have coreInProof_50 : μ.suppInProof (fun ω => addSubgroupInProof_21 q (σ.n q + lift Δ) ω.1) (fun ω => (ω.1 + ω.2.1, existsPresheafStalk P σ.n ω.1)) ≤
        μ.suppInProof (fun ω => addSubgroupInProof_21 q (σ.n q + lift Δ) ω.2.1) (fun ω => (ω.1 + ω.2.1, existsPresheafStalk P σ.n ω.1)) :=
      corollariesSumProductLe hE μ hμ _ _ _ fun ω _ ω' _ h => by
        obtain ⟨h1, h2⟩ := Prod.mk.inj h
        obtain ⟨h11Impl, -⟩ := Prod.mk.inj h1
        show addSubgroupInProof_21 q _ ω.1 = addSubgroupInProof_21 q _ ω'.1
        have h2' : addSubgroupInProof_21 q (σ.n q + lift Δ) ω.2.1 = addSubgroupInProof_21 q (σ.n q + lift Δ) ω'.2.1 := h2
        rw [subIff_38] at h2' ⊢
        have e : ω.1 - ω'.1 = -(ω.2.1 - ω'.2.1) := by linear_combination h11Impl
        rw [e]
        exact neg_mem h2'
    have coreInProof_20 := (hE μ (fun ω => addSubgroupInProof_21 q (σ.n q + lift Δ) ω.2.1) (fun ω => existsPresheafStalk P σ.n ω.2.1)
      (fun ω => (ω.1 + ω.2.1, existsPresheafStalk P σ.n ω.1)) hμ).2.2.2.1 (fun ω _ ω' _ h => by
        obtain ⟨h11Impl, h12⟩ := Prod.mk.inj h
        show existsPresheafStalk P σ.n ω.2.1 = existsPresheafStalk P σ.n ω'.2.1
        funext q'
        by_cases hq' : q' ∈ P
        · rw [addSubgroupIff_5 q' σ.n _ _ hq']
          have := (addSubgroupIff_5 q' σ.n _ _ hq').1 (congrFun h12 q')
          have e : ω.2.1 - ω'.2.1 = -(ω.1 - ω'.1) := by linear_combination h11Impl
          rw [e]
          exact neg_mem this
        · simp [existsPresheafStalk, hq'])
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
  have hSphereMembership : μ.suppInProof (fun ω => (existsLogCard q m Δ ω.2.2, addSubgroupInProof_21 q (σ.n q + lift Δ + existsLogCard q m Δ ω.2.2) (ω.1 * ω.2.2))) (fun ω => Quotient.mk σ.F (ω.1, ω.2.2)) - logInProof_77 K₁ ≤
      σ.contDiffAtIdentity P B C - τ₁.contDiffAtIdentity P B C := by
    have hp1 : σ.contDiffAtIdentity P B C = μ.suppInProof (fun ω => ω.1) (fun ω => existsPresheafStalk P σ.n ω.1) +
        μ.suppInProof (fun ω => ω.2.1) (fun ω => existsPresheafStalk P σ.n ω.2.1) +
        μ.suppInProof (fun ω => ω.1) (fun ω => Quotient.mk σ.lam ω.1) +
        μ.suppInProof (fun ω => ω.2.2) (fun ω => Quotient.mk σ.mu ω.2.2) +
        μ.suppInProof (fun ω => ω.1 * ω.2.2) (fun ω => Quotient.mk σ.F (ω.1, ω.2.2)) := rfl
    have hp2 : τ₁.contDiffAtIdentity P B C = μ.suppInProof (fun ω => ω.1) (fun ω => existsPresheafStalk P n' ω.1) +
        μ.suppInProof (fun ω => ω.2.1) (fun ω => existsPresheafStalk P n' ω.2.1) +
        μ.suppInProof (fun ω => ω.1) (fun ω => Quotient.mk σ.lam ω.1) +
        μ.suppInProof (fun ω => ω.2.2) (fun ω => Quotient.mk mu' ω.2.2) +
        μ.suppInProof (fun ω => ω.1 * ω.2.2) (fun ω => Quotient.mk F' (ω.1, ω.2.2)) := rfl
    have g1 := (hE μ (fun ω => ω.1) (fun ω => existsPresheafStalk P σ.n ω.1) (fun ω => existsPresheafStalk P n' ω.1) hμ).2.2.2.1
      (fun ω _ ω' _ h => (hres' _ _ h).1)
    have g2 := (hE μ (fun ω => ω.2.1) (fun ω => existsPresheafStalk P σ.n ω.2.1) (fun ω => existsPresheafStalk P n' ω.2.1) hμ).2.2.2.1
      (fun ω _ ω' _ h => (hres' _ _ h).1)
    have subgroupInProof_2 := (hE μ (fun ω => ω.2.2) (fun ω => Quotient.mk σ.mu ω.2.2) (fun ω => Quotient.mk mu' ω.2.2)
      hμ).2.2.2.1 (fun ω _ ω' _ h => by
        have hr : mu'.r ω.2.2 ω'.2.2 := Quotient.exact h
        exact Quotient.sound hr.1)
    have decayLog := subBound_36 hE μ hμ (fun ω => ω.1 * ω.2.2) (fun ω => Quotient.mk σ.F (ω.1, ω.2.2))
      (fun ω => Quotient.mk F' (ω.1, ω.2.2)) (fun ω => (existsLogCard q m Δ ω.2.2, addSubgroupInProof_21 q (σ.n q + lift Δ + existsLogCard q m Δ ω.2.2) (ω.1 * ω.2.2))) (fun ω _ ω' _ h => by
        have hr : F'.r (ω.1, ω.2.2) (ω'.1, ω'.2.2) := Quotient.exact h
        have hr2Impl : integerInProof_28 (ω.1, ω.2.2) = integerInProof_28 (ω'.1, ω'.2.2) := hr.2
        show (Quotient.mk σ.F (ω.1, ω.2.2), integerInProof_28 (ω.1, ω.2.2)) = (Quotient.mk σ.F (ω'.1, ω'.2.2), integerInProof_28 (ω'.1, ω'.2.2))
        rw [Quotient.sound (s := σ.F) hr.1, hr2Impl])
    have liftExistsNatGe : μ.suppInProof (fun ω => (existsLogCard q m Δ ω.2.2, addSubgroupInProof_21 q (σ.n q + lift Δ + existsLogCard q m Δ ω.2.2) (ω.1 * ω.2.2))) (fun ω => (Quotient.mk σ.F (ω.1, ω.2.2), ω.1 * ω.2.2)) ≤
        μ.suppInProof (fun ω => existsLogCard q m Δ ω.2.2) (fun ω => (Quotient.mk σ.F (ω.1, ω.2.2), ω.1 * ω.2.2)) :=
      corollariesSumProductLe hE μ hμ _ _ _ fun ω _ ω' _ h => by
        obtain ⟨h1, h2⟩ := Prod.mk.inj h
        obtain ⟨-, h12⟩ := Prod.mk.inj h1
        have h2' : existsLogCard q m Δ ω.2.2 = existsLogCard q m Δ ω'.2.2 := h2
        have hValuationIdentity_11 : ω.1 * ω.2.2 = ω'.1 * ω'.2.2 := h12
        show (existsLogCard q m Δ ω.2.2, addSubgroupInProof_21 q (σ.n q + lift Δ + existsLogCard q m Δ ω.2.2) (ω.1 * ω.2.2)) =
          (existsLogCard q m Δ ω'.2.2, addSubgroupInProof_21 q (σ.n q + lift Δ + existsLogCard q m Δ ω'.2.2) (ω'.1 * ω'.2.2))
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
  have hMvPolynomialNonneg_2 : 0 ≤ mvPolynomialInProof_61 :=
    le_trans (hE μ (fun ω => addSubgroupInProof_21 q (σ.n q + lift Δ) ω.2.1) (fun ω => existsPresheafStalk P σ.n ω.2.1) (fun ω => ω) hμ).1 hy
  by_cases hlt : τ₁.contDiffAtIdentity P B C < σ.contDiffAtIdentity P B C
  · have hc : ¬ (σ.logInProof P B C - τ₁.logInProof P B C ≤ ε * (σ.contDiffAtIdentity P B C - τ₁.contDiffAtIdentity P B C)) :=
      fun h => absoluteValueInProof_14 ⟨hstepImpl, h, Or.inl hlt⟩
    rw [not_le] at hc
    have h1 := mul_le_mul_of_nonneg_left hSphereMembership hε.le
    have h2 : μ.suppInProof (fun ω => (existsLogCard q m Δ ω.2.2, addSubgroupInProof_21 q (σ.n q + lift Δ + existsLogCard q m Δ ω.2.2) (ω.1 * ω.2.2))) (fun ω => Quotient.mk σ.F (ω.1, ω.2.2)) - logInProof_77 K₁ < (logInProof_77 K₁ + mvPolynomialInProof_61) / ε := by
      rw [lt_div_iff₀ hε]
      linarith
    linarith
  · rw [not_lt] at hlt
    have : 0 ≤ (logInProof_77 K₁ + mvPolynomialInProof_61) / ε := div_nonneg (by linarith) hε.le
    linarith

end Corollaries.SumProduct.IseqvMuTheory
