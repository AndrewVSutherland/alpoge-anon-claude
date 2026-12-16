import P.ArithmeticMiyaokaYau.SlopeInequalities.DimNonunits
import P.ArithmeticMiyaokaYau.SlopeInequalities.ArithmeticCondition158Low

noncomputable section

namespace Arithmetic.Parshin.PluricanonicalDegree

open Module FunctionFieldCurves NumberField DynamicalSetting Polynomial Val
open scoped NNReal Classical

def FrameFinitePlaceCondition_4 : Prop := NumberFieldCondition_6 fun F K _ _ _ _ _ _ C => ∀ (X : Frame AlgebraicClosureCarrier K) (s N g ν : ℕ) (b : Fin s → AlgebraicClosureCarrier)
  (l : FinitePlace F) (W : Finset ℕ) (G : ∀ w, Fin (dim g w) → K), BranchPointsPointsDimData C X b N → genusImpl AlgebraicClosureCarrier K = g → 2 ≤ g →
  (∀ w ∈ W, 2 ≤ w) → l N.factorial = 1 → SubmoduleSpanCondition_41 C X g l ν G → ∀ v β, HermiteCondition v l → ⇑v = logHeightLeFinrank_2 β → ValuationCondition β X b W G ν

def FrameFinitePlaceCondition_3 : Prop := NumberFieldCondition_6 fun F K _ _ _ _ _ _ C => ∀ (X : Frame AlgebraicClosureCarrier K) (s g ν : ℕ) (b : Fin s → AlgebraicClosureCarrier)
  (l : FinitePlace F) (W : Finset ℕ) (e G : ∀ w, Fin (dim g w) → K) (v₀ : AbsoluteValue AlgebraicClosureCarrier ℝ) (t κ : ℝ),
  AnalyticOnNhdSubfieldCondition X b → genusImpl AlgebraicClosureCarrier K = g → 2 ≤ g → (∀ w ∈ W, 2 ≤ w) → 2 ∈ W → (∀ w ∈ W, ∀ j, C.RationalPointInProof F (e w j)) →
  (∀ w ∈ W, ∀ j, C.RationalPointInProof F (G w j)) → (∀ v β, HermiteCondition v l → ⇑v = logHeightLeFinrank_2 β → ValuationCondition β X b W G ν) → IsNonarchimedean v₀ → 0 < t →
  (∀ a : F, v₀ (up a) = l a ^ t) → (∀ w ∈ W, CondSuccCondition v₀ X b w (e w) (t * κ)) →
  ∃ c₀ : ∀ w, Matrix (Fin (dim g w)) (Fin (dim g w)) F, (∀ w i j, l (c₀ w i j) ≤ Real.exp κ) ∧
    ∀ (c : ∀ w, Matrix (Fin (dim g w)) (Fin (dim g w)) F) (ρ : F), l ρ < 1 →
      (∀ w ∈ W, ∀ i j, l (c w i j - c₀ w i j) * Real.exp κ ≤ l ρ) → (∀ w ∈ W, (c w).det ≠ 0) ∧
        (∀ v β, HermiteCondition v l → ⇑v = logHeightLeFinrank_2 β → ValuationCondition β X b W (valuationStrictBound e c) ν) ∧ ∀ v, HermiteCondition v l → ∀ w ∈ W,
          ∃ A : Matrix (Fin (dim g w)) (Fin (dim g w)) AlgebraicClosureCarrier,
            (∀ i j, v (A i j) ≤ v (up ρ)) ∧ ∀ i, valuationStrictBound e c w i = G w i + ∑ j, A i j • G w j

section

variable {K : Type} [Field K] [Algebra AlgebraicClosureCarrier K] {v : AbsoluteValue AlgebraicClosureCarrier ℝ} (hvImpl : IsNonarchimedean v) {N : ℕ}
  {e e' : Fin N → K} {t t' : ℕ → ℝ} {X : Frame AlgebraicClosureCarrier K} {s : ℕ} {b : Fin s → AlgebraicClosureCarrier}

include hvImpl

theorem infinitePlaceLeLogHeight {ι : Type} (s : Finset ι) (a : ι → AlgebraicClosureCarrier) {t : ℝ} (ht : 0 ≤ t) (h : ∀ i ∈ s, v (a i) ≤ t) :
    v (∑ i ∈ s, a i) ≤ t :=
  Finset.sum_induction a (fun y => v y ≤ t) (fun a b ha hb => (hvImpl a b).trans (max_le ha hb)) (by simpa) h

theorem affineIdentity_2 {r : ℕ} (c : Fin r → AlgebraicClosureCarrier) {ψ : K} {φ : Fin r → K} (h₀ : Parshin.ArithmeticRelativeFormCarrier v e N t ψ)
    (h : ∀ i, Parshin.ArithmeticRelativeFormCarrier v e N t' (φ i)) (hc : ∀ i j, v (c i) * t' j ≤ t j) : Parshin.ArithmeticRelativeFormCarrier v e N t (ψ + ∑ i, c i • φ i) := by
  choose a h1 h2 using h
  obtain ⟨a₀, rfl, h3⟩ := h₀
  refine ⟨fun j => a₀ j + ∑ i, c i * a i j, ?_, fun j hj => (hvImpl _ _).trans (max_le (h3 j hj)
    (infinitePlaceLeLogHeight hvImpl _ _ ((v.nonneg _).trans (h3 j hj)) fun i _ => ?_))⟩
  · simp only [h1, add_smul, Finset.sum_add_distrib, Finset.smul_sum, Finset.sum_smul, mul_smul]
    rw [Finset.sum_comm]
  · rw [map_mul]
    exact (mul_le_mul_of_nonneg_left (h2 i j hj) (v.nonneg _)).trans (hc i j)

theorem submoduleMemSpanRangeIffExistsFun_4 {w ν : ℕ} (li : LinearIndependent AlgebraicClosureCarrier e) (n1 : CondSuccCondition v X b w e 0) (n2Impl : CondSuccCondition v X b w e' 0)
    {A : Matrix (Fin N) (Fin N) AlgebraicClosureCarrier} (he : ∀ i, e' i = e i + ∑ j, A i j • e j) (ht : ∀ j, t j ≤ 1)
    (hA : ∀ i j, v (A i j) ≤ t j) (httImpl : ∀ j < ν, t j ≤ t' j) {φ : K} (h : Parshin.ArithmeticRelativeFormCarrier v e N t φ) : Parshin.ArithmeticRelativeFormCarrier v e' ν t' φ := by
  obtain ⟨c, rfl, hc⟩ := h
  obtain ⟨c', h'⟩ := (Submodule.mem_span_range_iff_exists_fun AlgebraicClosureCarrier).1
    (show ∑ j, c j • e j ∈ Submodule.span AlgebraicClosureCarrier (.range e') by
      rw [n2Impl.1, ← n1.1]; exact sum_mem fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩))
  have int : ∀ i, v (c' i) ≤ 1 := fun i => by
    have a1 := (n2Impl.2 c').1
    have a2 := (n1.2 c).2
    rw [Real.exp_zero, one_mul] at a1 a2
    rw [h'] at a1
    exact (le_ciSup (Finite.bddAbove_range fun i => v (c' i)) i).trans (a1.trans (a2.trans
      (Real.iSup_le (fun j => (hc j j.2).trans (ht j)) zero_le_one)))
  have eq : ∀ j, c' j + ∑ i, c' i * A i j = c j := Fintype.linearIndependent_iffₛ.1 li _ _ (by
    rw [← h']
    simp only [he, smul_add, add_smul, Finset.sum_add_distrib, Finset.smul_sum, Finset.sum_smul, mul_smul]
    rw [Finset.sum_comm])
  refine ⟨c', h'.symm, fun j hj => le_trans ?_ (httImpl j hj)⟩
  rw [eq_sub_of_add_eq (eq j), sub_eq_add_neg]
  refine (hvImpl _ _).trans (max_le (hc j j.2) ?_)
  rw [v.map_neg]
  refine infinitePlaceLeLogHeight hvImpl _ _ ((v.nonneg _).trans (hc j j.2)) fun i _ => ?_
  rw [map_mul]
  exact (mul_le_of_le_one_left (v.nonneg _) (int i)).trans (hA i j)

theorem powLeOnePowLePowOfLeOne {g n₀ n₁ ν T : ℕ} {G G' : ∀ w, Fin (dim g w) → K} {q : AlgebraicClosureCarrier} {m : ℕ → ℕ} (hq : v q ≤ 1)
    (hm : ∀ j, m j ≤ T + 1) (li : LinearIndependent AlgebraicClosureCarrier (G (2 * n₀ + n₁ + 1)))
    (n1 : CondSuccCondition v X b (2 * n₀ + n₁ + 1) (G (2 * n₀ + n₁ + 1)) 0)
    (n2Impl : CondSuccCondition v X b (2 * n₀ + n₁ + 1) (G' (2 * n₀ + n₁ + 1)) 0)
    (hA : ∀ w ∈ toNNRealIdentity n₀ n₁, ∃ A : Matrix (Fin (dim g w)) (Fin (dim g w)) AlgebraicClosureCarrier,
      (∀ i j, v (A i j) ≤ v q ^ (T + 1)) ∧ ∀ i, G' w i = G w i + ∑ j, A i j • G w j)
    (h : DisjointSubgroupEquivCondition v X n₀ n₁ G q ν m) : SecNilIsNilpotentSecData v X n₀ n₁ G' q ν m 0 := by
  have q0 := v.nonneg q
  have q1Impl : ∀ k, v q ^ k ≤ 1 := fun k => pow_le_one₀ q0 hq
  have q2Impl : v q ^ (T + 1) ≤ v q := by simpa using pow_le_pow_of_le_one q0 hq (Nat.le_add_left 1 T)
  have lin : ∀ w ∈ toNNRealIdentity n₀ n₁, ∀ (t t' : ℕ → ℝ) (f : K →ₗ[AlgebraicClosureCarrier] K) i, (∀ j, 0 ≤ t' j ∧ v q ^ (T + 1) * t' j ≤ t j) →
      Parshin.ArithmeticRelativeFormCarrier v (G (2 * n₀ + n₁ + 1)) _ t (f (G w i)) → (∀ j, Parshin.ArithmeticRelativeFormCarrier v (G (2 * n₀ + n₁ + 1)) _ t' (f (G w j))) →
        Parshin.ArithmeticRelativeFormCarrier v (G (2 * n₀ + n₁ + 1)) (dim g (2 * n₀ + n₁ + 1)) t (f (G' w i)) := fun w hw t t' f i ht h1 h2 => by
    obtain ⟨A, a1, a2⟩ := hA w hw
    simp only [a2, map_add, map_sum, map_smul]
    exact affineIdentity_2 hvImpl _ h1 h2 fun k j => (mul_le_mul_of_nonneg_right (a1 i k) (ht j).1).trans (ht j).2
  have analyticAtInProof_17 := fun w hw (t : ℕ → ℝ) (ht : ∀ j, 0 ≤ t j) f i h =>
    lin w hw t t f i (fun j => ⟨ht j, mul_le_of_le_one_left (ht j) (q1Impl _)⟩) (h i) h
  obtain ⟨A, a1, a2⟩ := hA (2 * n₀ + n₁ + 1) (by simp [toNNRealIdentity])
  refine ⟨fun i i' l => ?_, fun i l hi => ?_⟩
  · have t0 : ∀ j, 0 ≤ if j < ν then v q ^ m j else 1 := fun j => by split_ifs <;> positivity
    refine submoduleMemSpanRangeIffExistsFun_4 hvImpl li n1 n2Impl a2 (t := fun j => if j < ν then v q ^ m j else 1)
      (fun j => by split_ifs <;> simp [q1Impl]) (fun i j => (a1 i j).trans ?_) (fun j hj => by simp [hj]) ?_
    · split_ifs
      exacts [pow_le_pow_of_le_one q0 hq (hm j), q1Impl _]
    refine analyticAtInProof_17 n₁ (by simp [toNNRealIdentity]) _ t0 (.mulLeft AlgebraicClosureCarrier _) l fun l => ?_
    refine analyticAtInProof_17 n₀ (by simp [toNNRealIdentity]) _ t0 (.mulRight AlgebraicClosureCarrier (G n₁ l) ∘ₗ
      (.mulLeft AlgebraicClosureCarrier (G' n₀ i) ∘ₗ X.D - .mulRight AlgebraicClosureCarrier (X.D (G' n₀ i)))) i' fun i' => ?_
    exact analyticAtInProof_17 n₀ (by simp [toNNRealIdentity]) _ t0 (.mulRight AlgebraicClosureCarrier (G n₁ l) ∘ₗ
      (.mulRight AlgebraicClosureCarrier (X.D (G n₀ i')) - .mulLeft AlgebraicClosureCarrier (G n₀ i') ∘ₗ X.D)) i fun i => h.wr i i' l
  · have t1 : ∀ (p : Prop) [Decidable p], v q ≤ (if p then v q else 1) ∧ (if p then v q else 1) ≤ 1 := fun p _ => by
      split_ifs <;> simp [hq]
    refine submoduleMemSpanRangeIffExistsFun_4 hvImpl li n1 n2Impl a2 (t := fun j => if ν ≤ i ∧ j < ν then v q else 1) (fun j => (t1 _).2)
      (fun i j => (a1 i j).trans (q2Impl.trans (t1 _).1)) (fun j hj => by simp [hi, hj]) ?_
    refine analyticAtInProof_17 _ (by simp [toNNRealIdentity]) _ (fun j => q0.trans (t1 _).1) (.mulLeft AlgebraicClosureCarrier _) l fun l => ?_
    exact lin 2 (by simp [toNNRealIdentity]) _ (fun _ => 1) (.mulRight AlgebraicClosureCarrier (G _ l)) i
      (fun j => ⟨zero_le_one, (mul_one _).trans_le (q2Impl.trans (t1 _).1)⟩) (h.sq i l)
      fun i => (h.sq i l).imp fun c h => ⟨h.1, fun j hj => (h.2 j hj).trans (t1 _).2⟩

end

theorem factorialInProof_131 (hPL : NumberFieldPlaceCondition) (hSubmoduleLeM : SpaceContinuousOnCondition) (hBallMembership : FrameConditionAbsoluteValueCondition_3) (hunitInProof_6 : FrameValuationCondition_2) (hW : FrameGenusCondition) (hO : FrameConditionAbsoluteValueCondition_2) :
    FrameFinitePlaceCondition_4 := by
  intro F K _ _ _ _ _ _ n C X s N g ν b l W G hP hgen hg hW2Impl hGLeLamIdentity ⟨T, h1, h2⟩ v β hA hvImpl
  obtain ⟨P⟩ := hPL.idealNeZero F
  have hdegImpl : asIdealEqP X ≤ N := by have := hP.le; omega
  have hValuationDistinct_3 : ∀ x, v x = (β x : ℝ) := fun x => congrFun hvImpl x
  have hNMembership : v (N.factorial : AlgebraicClosureCarrier) = 1 := hA.factorizationIdentity hGLeLamIdentity
  have hNBound_10 : β (N.factorial : AlgebraicClosureCarrier) = 1 := by
    have := hNMembership; rw [hValuationDistinct_3] at this; exact_mod_cast this
  have hvp : v (P.p l : AlgebraicClosureCarrier) < 1 := hA.oneStrictBound_8 (P.lt l)
  have integerInProof_18 : β (P.p l : AlgebraicClosureCarrier) < 1 := by
    have := hvp; rw [hValuationDistinct_3] at this; exact_mod_cast this
  have hp0 : P.p l ≠ 0 := (P.prime l).ne_zero
  obtain ⟨hCA, hCB⟩ := h2 v (fun a => hA.finitePlaceLeOne a)
  have metricStrictBound : ∀ c, ∀ ρ > 0, ∀ μ, ValuationAlgebraMapNatTraceDualData β X.x c ρ μ → ∃ θ : K, θ ≠ 0 ∧ (μ θ : ℝ) * ρ ≤ 1 ∧
      (∀ w ≥ 2, ∀ j, μ (G w j / θ ^ w) ≤ 1) ∧ ({φ ∈ μ.valuationSubring | C.RationalPointInProof F φ} ∉ T →
        (∀ w ≥ 2, ∀ j, ∃ a, μ (G w j / θ ^ w - algebraMap AlgebraicClosureCarrier K a) < 1) ∧
        ∀ j : Fin (dim g 2), ν ≤ j → (μ (G 2 j) : ℝ) * ρ ^ 2 < 1) := by
    intro c ρ hρ μ hD
    obtain ⟨hL, -, hS⟩ := hBallMembership K X s b hP.branch v β N hvImpl hdegImpl c ρ hρ μ hD
    obtain ⟨θ, hValuePos_26, hIsIntegralIdentity_4, hPowLePowOfLeOne, expInProof_156⟩ := hCB _ hL
    have hE := μ.isEquiv_valuation_valuationSubring
    refine ⟨θ, hValuePos_26, ?_, fun w hw j => hPowLePowOfLeOne w hw j, fun hT => ?_⟩
    · have := (hS 1 θ).1 hIsIntegralIdentity_4
      rwa [hNMembership, one_pow, one_mul, pow_one] at this
    · obtain ⟨h3, h4⟩ := expInProof_156 hT
      refine ⟨fun w hw j => ?_, fun j hj => ?_⟩
      · obtain ⟨a, ha⟩ := h3 w hw j
        exact ⟨a, hE.lt_one_iff_lt_one.2 ((ValuationSubring.mem_nonunits_iff _).1 ha)⟩
      · have := (hS 2 (G 2 j)).2 (h4 j hj)
        rwa [hNMembership, one_pow, one_mul] at this
  refine ⟨fun w hw => ?_, fun w hw j c ρ hρ μ hD => ?_, fun i => ?_⟩
  · have hw2Impl := hW2Impl w hw
    rw [← hvImpl]
    refine hO K X s b hP.branch v β N w _ (P.p l) (G w) hvImpl hdegImpl hNMembership hp0 hvp (by omega)
      (((hSubmoduleLeM K X).1 g w hgen hg hw2Impl).2 _ (h1 w hw2Impl).1) (h1 w hw2Impl).1 (fun j c ρ hρ μ hD => ?_) (hCA w hw2Impl)
    obtain ⟨θ, hValuePos_26, hOneLeExp, hPowLePowOfLeOne, -⟩ := metricStrictBound c ρ hρ μ hD
    exact ArithmeticCondition_158.low hValuePos_26 hρ hOneLeExp (hPowLePowOfLeOne w hw2Impl j)
  · obtain ⟨θ, hValuePos_26, hOneLeExp, hPowLePowOfLeOne, -⟩ := metricStrictBound c ρ hρ μ hD
    exact ArithmeticCondition_158.low hValuePos_26 hρ hOneLeExp (hPowLePowOfLeOne w (hW2Impl w hw) j)
  · have hR := hunitInProof_6 F K n C X s N b β (P.p l) T i hP hp0 integerInProof_18
    refine ⟨hR.toFinset, fun ρ hρ aevalInProof_85 μ hD => ?_⟩
    have hT : {φ ∈ μ.valuationSubring | C.RationalPointInProof F φ} ∉ T := fun h => aevalInProof_85 (hR.mem_toFinset.2 ⟨hρ, μ, hD, h⟩)
    obtain ⟨θ, hValuePos_26, hOneLeExp, hPowLePowOfLeOne, expInProof_156⟩ := metricStrictBound (b i) ρ hρ μ hD
    obtain ⟨h3, h4⟩ := expInProof_156 hT
    refine ⟨fun w hw j j' => ?_, h4⟩
    have hw2Impl := hW2Impl w hw
    obtain ⟨a, ha⟩ := h3 w hw2Impl j
    obtain ⟨a', ha'⟩ := h3 w hw2Impl j'
    exact hW K X s b hP.branch β N w hdegImpl hNBound_10 (b i) ρ hρ μ hD θ (G w j) (G w j') a a' hValuePos_26 hOneLeExp
      (hPowLePowOfLeOne w hw2Impl j) (hPowLePowOfLeOne w hw2Impl j') ha ha'

theorem submonoidOneBound (T : Val.ModelCondition) (hR : FrameRationalPointCondition_2) (hF : SpaceContinuousOnCondition) (hM : FrameConditionValuationCondition_8) : FrameFinitePlaceCondition_3 := by
  intro F K _ _ _ _ _ _ n C X s g ν b l W e G v₀ t κ hP hg h2 hW hAddIdentity_15 he submonoidInProof G2 hvImpl ht hvl hn
  have a₀ : HermiteCondition v₀ l := ⟨hvImpl, t, ht, hvl⟩
  obtain ⟨β₀, hβ₀⟩ := T.valuationInProof_4 AlgebraicClosureCarrier v₀ (oneBound_29 hvImpl)
  have li := fun w hw => ((hF K X).1 g w hg h2 (hW w hw)).2
  have co : ∀ w ∈ W, ∀ (f f' : Fin (dim g w) → K) (δ δ' : ℝ), δ + δ' = t * κ → CondSuccCondition v₀ X b w f δ →
      CondSuccCondition v₀ X b w f' δ' → (∀ j, C.RationalPointInProof F (f j)) → (∀ j, C.RationalPointInProof F (f' j)) →
      ∃ c : Matrix (Fin (dim g w)) (Fin (dim g w)) F, (∀ i j, l (c i j) ≤ Real.exp κ) ∧
        ∀ i, f' i = ∑ j, up (c i j) • f j := by
    intro w hw f f' δ δ' hδ n1 n2Impl r1 r2
    have : ∀ i, ∃ c : Fin (dim g w) → F, (∀ j, l (c j) ≤ Real.exp κ) ∧ f' i = ∑ j, up (c j) • f j := fun i => by
      obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun AlgebraicClosureCarrier).1
        (show f' i ∈ Submodule.span AlgebraicClosureCarrier (.range f) by rw [n1.1, ← n2Impl.1]; exact Submodule.subset_span ⟨i, rfl⟩)
      choose c hc using (hR F K n C).2.1 _ f a (li w hw f n1.1) r1 (ha ▸ r2 i)
      refine ⟨c, fun j => ?_, by simp only [hc, ha]⟩
      have b1Impl := (le_ciSup (Finite.bddAbove_range fun j => v₀ (a j)) j).trans (n1.2 a).1
      have b2Impl := (n2Impl.2 (Pi.single i 1)).2
      rw [show ∑ j, (Pi.single i 1 : _ → AlgebraicClosureCarrier) j • f' j = f' i by simp [Pi.single_apply]] at b2Impl
      rw [ha] at b1Impl
      rw [← Real.rpow_le_rpow_iff (apply_nonneg _ _) (Real.exp_pos _).le ht, ← hvl, hc, ← Real.exp_mul, mul_comm, ← hδ,
        Real.exp_add]
      exact b1Impl.trans (mul_le_mul_of_nonneg_left (b2Impl.trans (mul_le_of_le_one_right (Real.exp_pos _).le
        (oneBound_118 v₀ i))) (Real.exp_pos _).le)
    choose c h1 h2 using this
    exact ⟨c, h1, h2⟩
  have realInProof_41 : ∀ w ∈ W, CondSuccCondition v₀ X b w (G w) 0 := fun w hw => hβ₀ ▸ (G2 v₀ β₀ a₀ hβ₀).isOpenMemTarget w hw
  have : ∀ w, ∃ c : Matrix (Fin (dim g w)) (Fin (dim g w)) F, (∀ i j, l (c i j) ≤ Real.exp κ) ∧
      (w ∈ W → ∀ i, G w i = ∑ j, up (c i j) • e w j) := fun w => by
    by_cases hw : w ∈ W
    · exact (co w hw _ _ _ 0 (add_zero _) (hn w hw) (realInProof_41 w hw) (he w hw) (submonoidInProof w hw)).imp fun c h => ⟨h.1, fun _ => h.2⟩
    · exact ⟨0, fun i j => by simpa using (Real.exp_pos _).le, fun h => absurd h hw⟩
  choose c₀ h₀ h₁ using this
  refine ⟨c₀, h₀, fun c ρ hρ hc => ?_⟩
  have mat : ∀ v, HermiteCondition v l → ∀ w ∈ W, ∃ A : Matrix (Fin (dim g w)) (Fin (dim g w)) AlgebraicClosureCarrier,
      (∀ i j, v (A i j) ≤ v (up ρ)) ∧ ∀ i, valuationStrictBound e c w i = G w i + ∑ j, A i j • G w j := fun v hvImpl w hw => by
    obtain ⟨c', b1Impl, b2Impl⟩ := co w hw _ _ 0 _ (zero_add _) (realInProof_41 w hw) (hn w hw) (submonoidInProof w hw) (he w hw)
    refine ⟨fun i k => ∑ j, up ((c w i j - c₀ w i j) * c' j k), fun i k => infinitePlaceLeLogHeight hvImpl.1 _ _ (v.nonneg _) fun j _ => ?_,
      fun i => ?_⟩
    · rw [hvImpl.valuationIffComap, map_mul]
      exact (mul_le_mul_of_nonneg_left (b1Impl j k) (apply_nonneg _ _)).trans (hc w hw i j)
    · simp only [Finset.sum_smul, map_mul, mul_smul]
      rw [Finset.sum_comm]
      simp only [← Finset.smul_sum, ← b2Impl]
      rw [h₁ w hw i, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by rw [← add_smul, ← map_add, add_sub_cancel]
  have good : ∀ v β, HermiteCondition v l → ⇑v = logHeightLeFinrank_2 β → ValuationCondition β X b W (valuationStrictBound e c) ν := fun v β hvImpl hβ =>
    hM K X s b hP β W g ν G _ hAddIdentity_15 (G2 v β hvImpl hβ) fun w hw => (mat v hvImpl w hw).imp fun A h => ⟨fun i j => by
      have := (h.1 i j).trans_lt ((hvImpl.valuationLtOne_8 ρ).2 hρ)
      rw [hβ] at this
      exact_mod_cast this, h.2⟩
  refine ⟨fun w hw h => ?_, good, mat⟩
  obtain ⟨a, a0, a1⟩ := Matrix.exists_vecMul_eq_zero_iff.2 h
  refine a0 (funext fun i => (map_eq_zero (algebraMap F AlgebraicClosureCarrier)).1 (Fintype.linearIndependent_iff.1
    (li w hw _ ((good v₀ β₀ a₀ hβ₀).isOpenMemTarget w hw).1) (fun i => up (a i)) ?_ i))
  simp only [Finset.smul_sum, smul_smul, ← map_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [← Finset.sum_smul, ← map_sum, show ∑ i, a i * c w i j = 0 from congrFun a1 j, map_zero, zero_smul]

end Arithmetic.Parshin.PluricanonicalDegree
