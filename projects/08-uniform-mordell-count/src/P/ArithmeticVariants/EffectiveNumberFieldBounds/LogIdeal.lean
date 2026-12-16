module
public import P.ArithmeticVariants.EffectiveNumberFieldBounds.FoundationsLemmas
public import P.EffectiveVojtaInequality.DegreeOneTransfer.LogProdAbsEqOne
public import P.ArithmeticVariants.EffectiveNumberFieldBounds.MvPolynomialLog

@[expose] public section

noncomputable section
namespace Corollaries.ModelValuationSubringFieldAdjoinData
open NumberField Height Module Arithmetic.V Arithmetic.V.EffectiveForm

namespace ProductSumLtSumOfNonemptyTheory

theorem valueNeZero_235 {F σ ι : Type} [Field F] [Fintype σ] [DecidableEq σ] {x : ι → F}
    {v : σ → ι → F} {I : σ → ι} (h : matrixDet_3 x v I ≠ 0) (t : σ) : x (I t) ≠ 0 := by
  intro h0
  apply h
  unfold matrixDet_3
  exact Matrix.det_eq_zero_of_column_eq_zero t fun s => by simp [h0]

variable {F : Type} [Field F] [NumberField F]

theorem logNonneg_3 (w : FinitePlace F) : 0 ≤ PairForm.normFinrank w := Real.log_natCast_nonneg _

theorem finitePlaceDistinct_5 (y : F) : {w : FinitePlace F | y ≠ 0 ∧ w y ≠ 1}.Finite := by
  rcases eq_or_ne y 0 with rfl | hy
  · simp
  · exact (FinitePlace.hasFiniteMulSupport hy).subset fun w hw => hw.2

section UnivGcdCondition
variable {Z σ ν : Type} [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν]

open Classical in
def normFinrank_4 (z : Z → F) (x : σ ⊕ ν → F) (I : σ → σ ⊕ ν) (w : FinitePlace F) : ℝ :=
  if (∀ j, z j ≠ 0 → w (z j) = 1) ∧ ∃ s, w (x (I s)) ≠ 1 then PairForm.normFinrank w else 0

def infinitePlaceMult_11 (z : Z → F) (x : σ ⊕ ν → F) (v : σ → σ ⊕ ν → F) (a : InfinitePlace F → σ → σ ⊕ ν)
    (b : FinitePlace F → σ → σ ⊕ ν) : ℝ :=
  ∑ w : InfinitePlace F, w.mult * Real.log (w (matrixDet_3 x v (a w))) +
    ∑ᶠ w : FinitePlace F, (Real.log (w (matrixDet_3 x v (b w))) - normFinrank_4 z x (b w) w)

theorem eBound_11 (z : Z → F) (x : σ ⊕ ν → F) (v : σ → σ ⊕ ν → F) (E : ℝ) :
    ValuationAevalCondition z x v E ↔ ∀ (a : InfinitePlace F → σ → σ ⊕ ν) (b : FinitePlace F → σ → σ ⊕ ν),
      (∀ w, matrixDet_3 x v (a w) ≠ 0) → (∀ w, matrixDet_3 x v (b w) ≠ 0) → infinitePlaceMult_11 z x v a b ≤ E := Iff.rfl

theorem normFinrankNonneg_4 (z : Z → F) (x : σ ⊕ ν → F) (I : σ → σ ⊕ ν) (w : FinitePlace F) :
    0 ≤ normFinrank_4 z x I w := by
  unfold normFinrank_4
  split_ifs
  · exact logNonneg_3 w
  · exact le_rfl

theorem normFinrankIdentity_3 {z : Z → F} {x : σ ⊕ ν → F} {I : σ → σ ⊕ ν} {w : FinitePlace F}
    (hz : ∀ j, z j ≠ 0 → w (z j) = 1) {s : σ} (hs : w (x (I s)) ≠ 1) : normFinrank_4 z x I w = PairForm.normFinrank w := by
  unfold normFinrank_4
  rw [if_pos ⟨hz, s, hs⟩]

theorem normFinrankEqZero_3 {z : Z → F} {x : σ ⊕ ν → F} {I : σ → σ ⊕ ν} {w : FinitePlace F}
    (hx : ∀ s, w (x (I s)) = 1) : normFinrank_4 z x I w = 0 := by
  unfold normFinrank_4
  rw [if_neg fun h => h.2.elim fun s hs => hs (hx s)]

open Classical in
def normFinrank_3 (z : Z → F) (w : FinitePlace F) : ℝ := if ∀ j, z j ≠ 0 → w (z j) = 1 then 0 else PairForm.normFinrank w

theorem normFinrankEqZero_2 {z : Z → F} {w : FinitePlace F} (h : ∀ j, z j ≠ 0 → w (z j) = 1) : normFinrank_3 z w = 0 := by
  unfold normFinrank_3
  rw [if_pos h]

theorem normFinrankIdentity_4 {z : Z → F} {w : FinitePlace F} (h : ¬ ∀ j, z j ≠ 0 → w (z j) = 1) :
    normFinrank_3 z w = PairForm.normFinrank w := by
  unfold normFinrank_3
  rw [if_neg h]

theorem normFinrankNonneg_3 (z : Z → F) (w : FinitePlace F) : 0 ≤ normFinrank_3 z w := by
  unfold normFinrank_3
  split_ifs
  · exact le_rfl
  · exact logNonneg_3 w

end UnivGcdCondition

open Classical in
def logIdeal_13 {B ι : Type} (u : B → ι → F) (I : B) (w : FinitePlace F) : ℝ :=
  if ∃ i, w (u I i) ≠ 1 then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0

theorem infinitePlaceIdentity_17 {B ι : Type} (j : B → F) (u : B → ι → F) (a : InfinitePlace F → B) (b : FinitePlace F → B) :
    infinitePlaceMult j u a b = ∑ v : InfinitePlace F, v.mult * Real.log (v (j (a v))) +
      ∑ᶠ w : FinitePlace F, (Real.log (w (j (b w))) - logIdeal_13 u (b w) w) := rfl

theorem logIdealEqNormFinrank {B ι : Type} {u : B → ι → F} {I : B} {w : FinitePlace F} (h : ∃ i, w (u I i) ≠ 1) :
    logIdeal_13 u I w = PairForm.normFinrank w := by
  unfold logIdeal_13
  rw [if_pos h]
  rfl

theorem logIdealEqZero {B ι : Type} {u : B → ι → F} {I : B} {w : FinitePlace F} (h : ¬ ∃ i, w (u I i) ≠ 1) :
    logIdeal_13 u I w = 0 := by
  unfold logIdeal_13
  rw [if_neg h]

theorem sumBound_160 {f : FinitePlace F → ℝ} (hf : Function.HasFiniteSupport f) (h0 : ∀ w, 0 ≤ f w)
    (s : Finset (FinitePlace F)) : ∑ w ∈ s, f w ≤ ∑ᶠ w, f w := by
  classical
  rw [finsum_eq_sum_of_support_subset f (s := s ∪ Set.Finite.toFinset hf)
    fun w hw => Finset.mem_coe.2 (Finset.mem_union_right _ ((Set.Finite.mem_toFinset hf).2 hw))]
  exact Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left fun w _ _ => h0 w

theorem normFinrankLePosLog {Z : Type} [Fintype Z] (z : Z → F) (w : FinitePlace F) :
    normFinrank_3 z w ≤ ∑ j, (Real.posLog (w (z j)) + Real.posLog (w (z j)⁻¹)) := by
  have h0 : ∀ j, 0 ≤ Real.posLog (w (z j)) + Real.posLog (w (z j)⁻¹) := fun j =>
    add_nonneg Real.posLog_nonneg Real.posLog_nonneg
  by_cases hg : ∀ j, z j ≠ 0 → w (z j) = 1
  · rw [normFinrankEqZero_2 hg]
    exact Finset.sum_nonneg fun j _ => h0 j
  · rw [normFinrankIdentity_4 hg]
    push Not at hg
    obtain ⟨j, hj, hw⟩ := hg
    exact (Arithmetic.SuperellipticCurves.Frame.ModelValuationSubringFieldAdjoinData.NumberFieldSeparableCondition.logBound_367 w hj hw).trans
      (Finset.single_le_sum (fun j _ => h0 j) (Finset.mem_univ j))

theorem normFinrankLeLogHeight {Z : Type} [Fintype Z] (z : Z → F) (s : Finset (FinitePlace F)) :
    ∑ w ∈ s, normFinrank_3 z w ≤ 2 * ∑ j, logHeight₁ (z j) := by
  calc ∑ w ∈ s, normFinrank_3 z w ≤ ∑ w ∈ s, ∑ j, (Real.posLog (w (z j)) + Real.posLog (w (z j)⁻¹)) :=
        Finset.sum_le_sum fun w _ => normFinrankLePosLog z w
    _ = ∑ j, (∑ w ∈ s, Real.posLog (w (z j)) + ∑ w ∈ s, Real.posLog (w (z j)⁻¹)) := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ => Finset.sum_add_distrib
    _ ≤ ∑ j, (logHeight₁ (z j) + logHeight₁ (z j)) := Finset.sum_le_sum fun j _ => add_le_add
        ((sumBound_160 (Arithmetic.SuperellipticCurves.Frame.ModelValuationSubringFieldAdjoinData.NumberFieldSeparableCondition.finitePlaceLog_3 (z j))
          (fun _ => Real.posLog_nonneg) s).trans (Arithmetic.SuperellipticCurves.Frame.ModelValuationSubringFieldAdjoinData.NumberFieldSeparableCondition.finitePlaceLeLogHeight (z j)))
        ((sumBound_160 (Arithmetic.SuperellipticCurves.Frame.ModelValuationSubringFieldAdjoinData.NumberFieldSeparableCondition.finitePlaceLog_3 (z j)⁻¹)
          (fun _ => Real.posLog_nonneg) s).trans
            (Arithmetic.SuperellipticCurves.Frame.ModelValuationSubringFieldAdjoinData.NumberFieldSeparableCondition.heightOneSpectrumLeLogHeight_3 (z j)))
    _ = 2 * ∑ j, logHeight₁ (z j) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by ring

theorem infLeSum {r : ℕ} {c : F} (hc : c ≠ 0) (s : Finset (FinitePlace F))
    (inf : Fin r → InfinitePlace F → ℝ) (infinitePlaceInProof_47 : InfinitePlace F → ℝ) (fin : Fin r → FinitePlace F → ℝ)
    (computablePredGt_6 supportLeLog : FinitePlace F → ℝ) (B : ℝ) (hinf : ∀ v, ∑ i, inf i v = infinitePlaceInProof_47 v + v.mult * Real.log (v c))
    (hfin : ∀ w, ∑ i, fin i w ≤ computablePredGt_6 w + Real.log (w c) + supportLeLog w)
    (hout : ∀ w ∉ s, (∀ i, fin i w = 0) ∧ computablePredGt_6 w = 0 ∧ w c = 1) (hUnivGtGood : ∑ w ∈ s, supportLeLog w ≤ B) :
    ∑ i, (∑ v, inf i v + ∑ᶠ w, fin i w) ≤ ∑ v, infinitePlaceInProof_47 v + ∑ᶠ w, computablePredGt_6 w + B := by
  have hs : ∀ f : FinitePlace F → ℝ, (∀ w ∉ s, f w = 0) → ∑ᶠ w, f w = ∑ w ∈ s, f w := fun f hf =>
    finsum_eq_sum_of_support_subset f fun w hw => by_contra fun h => hw (hf w h)
  have hpf := Arithmetic.Variants.DegreeOneTransferLemmas.NumberFieldFinrankCondition_10.logProdAbsEqOne F c hc
  rw [hs (fun w => Real.log (w c)) fun w hw => by rw [(hout w hw).2.2, Real.log_one]] at hpf
  have h1 : ∑ i, ∑ᶠ w, fin i w = ∑ w ∈ s, ∑ i, fin i w := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => hs (fin i) fun w hw => (hout w hw).1 i
  have h2 : ∑ i, ∑ v, inf i v = ∑ v, infinitePlaceInProof_47 v + ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (v c) := by
    rw [Finset.sum_comm, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun v _ => hinf v
  have h3 : ∑ w ∈ s, ∑ i, fin i w ≤ ∑ w ∈ s, (computablePredGt_6 w + Real.log (w c) + supportLeLog w) :=
    Finset.sum_le_sum fun w _ => hfin w
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at h3
  rw [Finset.sum_add_distrib, h1, h2, hs computablePredGt_6 fun w hw => (hout w hw).2.1]
  linarith

section Product
variable {Z σ ν ι : Type} [Fintype Z] [DecidableEq Z] [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν]
  {r : ℕ} {z : Z → F} {U : Finset Z} {x : Fin r → σ ⊕ ν → F} {v : Fin r → σ → σ ⊕ ν → F} {X : ι → F}
  {V : U ⊕ Fin r × σ → ι → F} {Φ : (Fin r → σ → σ ⊕ ν) → U ⊕ Fin r × σ → ι}

theorem matrixDetNeZero_4 (hz : ∀ j ∈ U, z j ≠ 0)
    (hJImpl : ∀ I, matrixDet_3 X V (Φ I) = (∏ j : U, (z j)⁻¹) * ∏ i, matrixDet_3 (x i) (v i) (I i))
    {I : Fin r → σ → σ ⊕ ν} (hI : ∀ i, matrixDet_3 (x i) (v i) (I i) ≠ 0) : matrixDet_3 X V (Φ I) ≠ 0 := by
  rw [hJImpl]
  exact mul_ne_zero (Finset.prod_ne_zero_iff.2 fun j _ => inv_ne_zero (hz j j.2))
    (Finset.prod_ne_zero_iff.2 fun i _ => hI i)

theorem logIdealLeNormFinrank (hz : ∀ j ∈ U, z j ≠ 0) (hX₁ : ∀ I j, X (Φ I (.inl j)) = z j)
    (hX₂ : ∀ I q, X (Φ I (.inr q)) = x q.1 (I q.1 q.2)) (I : Fin r → σ → σ ⊕ ν) (w : FinitePlace F) :
    logIdeal_13 (fun K s => X (K s)) (Φ I) w ≤ ∑ i, normFinrank_4 z (x i) (I i) w + normFinrank_3 z w := by
  have hsum := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => normFinrankNonneg_4 z (x i) (I i) w
  by_cases hk : ∃ k, w (X (Φ I k)) ≠ 1
  · rw [logIdealEqNormFinrank hk]
    by_cases hg : ∀ j, z j ≠ 0 → w (z j) = 1
    · obtain ⟨k, hk⟩ := hk
      rcases k with j | q
      · rw [hX₁] at hk
        exact absurd (hg j (hz j j.2)) hk
      · rw [hX₂] at hk
        have h1 := normFinrankIdentity_3 (x := x q.1) hg hk
        have h2 : normFinrank_4 z (x q.1) (I q.1) w ≤ ∑ i, normFinrank_4 z (x i) (I i) w :=
          Finset.single_le_sum (fun i _ => normFinrankNonneg_4 z (x i) (I i) w) (Finset.mem_univ q.1)
        linarith [normFinrankNonneg_3 z w]
    · rw [normFinrankIdentity_4 hg]
      linarith
  · rw [logIdealEqZero hk]
    linarith [normFinrankNonneg_3 z w]

theorem sumLeMatrixDet (hz : ∀ j ∈ U, z j ≠ 0) (hX₁ : ∀ I j, X (Φ I (.inl j)) = z j)
    (hX₂ : ∀ I q, X (Φ I (.inr q)) = x q.1 (I q.1 q.2))
    (hJImpl : ∀ I, matrixDet_3 X V (Φ I) = (∏ j : U, (z j)⁻¹) * ∏ i, matrixDet_3 (x i) (v i) (I i))
    (a : Fin r → InfinitePlace F → σ → σ ⊕ ν) (b : Fin r → FinitePlace F → σ → σ ⊕ ν)
    (ha : ∀ i w, matrixDet_3 (x i) (v i) (a i w) ≠ 0) (hb : ∀ i w, matrixDet_3 (x i) (v i) (b i w) ≠ 0) :
    ∑ i, infinitePlaceMult_11 z (x i) (v i) (a i) (b i) ≤ infinitePlaceMult (matrixDet_3 X V) (fun K s => X (K s))
      (fun w => Φ fun i => a i w) (fun w => Φ fun i => b i w) + 2 * ∑ j, logHeight₁ (z j) := by
  obtain ⟨c, submoduleInProof_696⟩ : ∃ c : F, c = ∏ j : U, z j := ⟨_, rfl⟩
  have hc : c ≠ 0 := submoduleInProof_696 ▸ Finset.prod_ne_zero_iff.2 fun j _ => hz j j.2
  have hJ' : ∀ I, matrixDet_3 X V (Φ I) = c⁻¹ * ∏ i, matrixDet_3 (x i) (v i) (I i) := fun I => by
    rw [hJImpl, Finset.prod_inv_distrib, submoduleInProof_696]
  obtain ⟨s, hs⟩ : ∃ s : Finset (FinitePlace F), ∀ w ∉ s, w c = 1 ∧ (∀ j, z j ≠ 0 → w (z j) = 1) ∧
      (∀ i l, x i l ≠ 0 → w (x i l) = 1) ∧
        ∀ i I, matrixDet_3 (x i) (v i) I ≠ 0 → w (matrixDet_3 (x i) (v i) I) = 1 := by
    have hfin := ((finitePlaceDistinct_5 c).union (Set.finite_iUnion fun j => finitePlaceDistinct_5 (z j))).union
      ((Set.finite_iUnion fun p : Fin r × (σ ⊕ ν) => finitePlaceDistinct_5 (x p.1 p.2)).union
        (Set.finite_iUnion fun p : Fin r × (σ → σ ⊕ ν) => finitePlaceDistinct_5 (matrixDet_3 (x p.1) (v p.1) p.2)))
    refine ⟨hfin.toFinset, fun w hw => ?_⟩
    simp only [Set.Finite.mem_toFinset, Set.mem_union, Set.mem_iUnion, Set.mem_setOf_eq, not_or, not_exists,
      not_and, not_not, Prod.forall] at hw
    exact ⟨hw.1.1 hc, hw.1.2, hw.2.1, hw.2.2⟩
  rw [infinitePlaceIdentity_17]
  unfold infinitePlaceMult_11
  refine infLeSum hc s _ _ _ _ (normFinrank_3 z) _ ?_ ?_ ?_ (normFinrankLeLogHeight z s)
  · intro w
    have hc' : w c ≠ 0 := by simpa using hc
    have hJi : ∀ i, w (matrixDet_3 (x i) (v i) (a i w)) ≠ 0 := fun i => by simpa using ha i w
    rw [hJ', map_mul, map_inv₀, map_prod, Real.log_mul (inv_ne_zero hc')
      (Finset.prod_ne_zero_iff.2 fun i _ => hJi i), Real.log_inv, Real.log_prod (fun i _ => hJi i), ← Finset.mul_sum]
    ring
  · intro w
    have hc' : w c ≠ 0 := by simpa using hc
    have hJi : ∀ i, w (matrixDet_3 (x i) (v i) (b i w)) ≠ 0 := fun i => by simpa using hb i w
    have hLogNonneg_2 := logIdealLeNormFinrank hz hX₁ hX₂ (fun i => b i w) w
    rw [hJ', map_mul, map_inv₀, map_prod, Real.log_mul (inv_ne_zero hc')
      (Finset.prod_ne_zero_iff.2 fun i _ => hJi i), Real.log_inv, Real.log_prod (fun i _ => hJi i),
      Finset.sum_sub_distrib]
    linarith
  · intro w hw
    obtain ⟨h1, h2, h3, h4⟩ := hs w hw
    have hx : ∀ i s, w (x i (b i w s)) = 1 := fun i s =>
      h3 i _ (valueNeZero_235 (hb i w) s)
    refine ⟨fun i => ?_, ?_, h1⟩
    · rw [h4 i _ (hb i w), Real.log_one, normFinrankEqZero_3 (hx i), sub_zero]
    · rw [hJ', map_mul, map_inv₀, h1, map_prod, Finset.prod_eq_one fun i _ => h4 i _ (hb i w), inv_one, one_mul,
        Real.log_one, logIdealEqZero, sub_zero]
      rintro ⟨k, hk⟩
      rcases k with j | q
      · rw [hX₁] at hk
        exact hk (h2 j (hz j j.2))
      · rw [hX₂] at hk
        exact hk (hx q.1 q.2)

end Product

theorem existsInfinitePlaceFinitePlace {Z σ ν : Type} [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] {r : ℕ}
    (hr : 0 < r) (z : Z → F) (x : Fin r → σ ⊕ ν → F) (v : Fin r → σ → σ ⊕ ν → F) (E : Fin r → ℝ)
    (h : ∀ (a : Fin r → InfinitePlace F → σ → σ ⊕ ν) (b : Fin r → FinitePlace F → σ → σ ⊕ ν),
      (∀ i w, matrixDet_3 (x i) (v i) (a i w) ≠ 0) → (∀ i w, matrixDet_3 (x i) (v i) (b i w) ≠ 0) →
        ∑ i, infinitePlaceMult_11 z (x i) (v i) (a i) (b i) ≤ ∑ i, E i) :
    ∃ i, ValuationAevalCondition z (x i) (v i) (E i) := by
  by_contra hNeInProof
  have hi : ∀ i, ∃ (a : InfinitePlace F → σ → σ ⊕ ν) (b : FinitePlace F → σ → σ ⊕ ν),
      (∀ w, matrixDet_3 (x i) (v i) (a w) ≠ 0) ∧ (∀ w, matrixDet_3 (x i) (v i) (b w) ≠ 0) ∧
        E i < infinitePlaceMult_11 z (x i) (v i) a b := by
    intro i
    have hs : ¬ ValuationAevalCondition z (x i) (v i) (E i) := fun hs => hNeInProof ⟨i, hs⟩
    rw [eBound_11] at hs
    push Not at hs
    exact hs
  choose a b ha hb hlt using hi
  have hsum := h a b ha hb
  have hlt' : ∑ i, E i < ∑ i, infinitePlaceMult_11 z (x i) (v i) (a i) (b i) :=
    Finset.sum_lt_sum_of_nonempty ⟨⟨0, hr⟩, Finset.mem_univ _⟩ fun i _ => hlt i
  linarith

end ProductSumLtSumOfNonemptyTheory

end Corollaries.ModelValuationSubringFieldAdjoinData
