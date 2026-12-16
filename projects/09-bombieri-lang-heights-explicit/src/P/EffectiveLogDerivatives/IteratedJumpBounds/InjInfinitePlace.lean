module
public import P.EffectiveLogDerivatives.TangentVectorBounds.Indep

@[expose] public section

noncomputable section
namespace Arithmetic.V.EffectiveLogDerivatives
open AbcStatement NumberField MvPolynomial Arithmetic.V Arithmetic.V.EffectiveForm Arithmetic.V.EffectiveForm.Field Arithmetic.Variants.LogDerivativeLemmas.WronskianSimpleTheory

section Point
variable {K F : Type} [Field K] [Field F] (z : PointImpl K F)

private theorem mvPolynomialIdentity_16 {ι : Type} (u : ι → K) (hu : ∀ l, u l ∈ z.A) (p : MvPolynomial ι ℤ) :
    aeval u p ∈ z.A ∧ z.val (aeval u p) = aeval (z.val ∘ u) p := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    simp only [eq_intCast, map_intCast]
    exact ⟨intCast_mem z.A a, padicValIntIdentity z a⟩
  | add p q hp hq =>
    simp only [map_add]
    exact ⟨z.A.add_mem hp.1 hq.1, by rw [addNePadicValRat z hp.1 hq.1, hp.2, hq.2]⟩
  | mul_X p i hp =>
    simp only [map_mul, aeval_X]
    exact ⟨z.A.mul_mem hp.1 (hu i), by rw [algebraMapInProof_2 z hp.1 (hu i), hp.2]; rfl⟩

private theorem specialisesInProof_7 {ι : Type} (u : ι → K) (hu : ∀ l, u l ∈ z.A) : Specialises u (z.val ∘ u) :=
  fun f hf => by rw [← (mvPolynomialIdentity_16 z u hu f).2, hf, valueEqZero_2]

private theorem xMemQuotOfSize (hz : SubmonoidEtaleCoordinatesIsOpenData z) {ι : Type} {u : ι → K} (hu : ∀ l, u l ∈ z.A) {e : ℕ} {x : K}
    {a b : MvPolynomial ι ℤ} (ha : Bounded e a) (hb : Bounded e b) (hb0Impl : aeval u b ≠ 0)
    (hx : aeval u b * x = aeval u a) (hvImpl : z.val (aeval u b) ≠ 0) :
    x ∈ z.A ∧ QuotOfSize e (z.val ∘ u) (z.val x) := by
  obtain ⟨hMem_21, hbv⟩ := mvPolynomialIdentity_16 z u hu b
  obtain ⟨haAImpl, hav⟩ := mvPolynomialIdentity_16 z u hu a
  have hxe : x = aeval u a / aeval u b := eq_div_of_mul_eq hb0Impl (by rw [mul_comm]; exact hx)
  obtain ⟨hxA, hxv⟩ := mvPolynomialIdentity_17 z hz haAImpl hMem_21 hvImpl
  rw [← hxe] at hxA hxv
  refine ⟨hxA, a, b, ha, hb, by rw [← hbv]; exact hvImpl, ?_⟩
  rw [← hbv, ← hav, hxv]
  field_simp

end Point

private theorem boundedDegreeMvPolynomial_2 {σ : Type} (k : ℕ) : Bounded k (1 : MvPolynomial σ ℤ) :=
  ⟨by simp, by simp [Nat.one_le_two_pow]⟩

namespace EtaleCoordinates
variable (X : EtaleCoordinates)

private def rangeEqTop : (X.γ ⊕ X.ι) ⊕ Fin X.s → X.K := Sum.elim (Sum.elim X.c X.w) X.T

variable {X}

private theorem exactsMemMem : ∀ l, X.rangeEqTop l ∈ X.z.A := by
  rintro ((k | l) | i)
  exacts [X.mem.1 k, X.mem.2.1 l, X.mem.2.2 i]

private theorem algOfSize_54 {g : ℕ} (hS : X.CardNatAbsCondition g) : ∀ l, AlgOfSize g X.y (X.rangeEqTop l) := by
  rintro ((k | l) | i)
  exacts [hS.size.1 k, hS.size.2.1 l, hS.size.2.2 i]

private theorem elimIdentity_86 : X.rangeEqTop ∘ Sum.elim (fun i => Sum.inl (Sum.inl (X.j i))) Sum.inr = X.y := by
  funext i
  rcases i with i | i <;> rfl

private theorem genEqTop_6 {g : ℕ} (hS : X.CardNatAbsCondition g) : gen X.rangeEqTop = ⊤ := by
  refine eq_top_iff.2 (hS.top ▸ IntermediateField.adjoin.mono _ _ _ ?_)
  rintro _ ⟨l, rfl⟩
  exact ⟨Sum.inl l, rfl⟩

private theorem cardLeG_5 {g : ℕ} (hS : X.CardNatAbsCondition g) : Fintype.card (Fin X.m ⊕ Fin X.s) ≤ g := by
  have := hS.card_le; omega

private theorem cardLeG_4 {g : ℕ} (hS : X.CardNatAbsCondition g) : Fintype.card ((X.γ ⊕ X.ι) ⊕ Fin X.s) ≤ g := by
  have := hS.card_le
  simp only [Fintype.card_sum, Fintype.card_fin] at this ⊢
  omega

variable {G : ℕ → ℕ}

private theorem quotOfSize_23 (bGt : SizeCalculus.ModelCondition G) {g : ℕ} (hS : X.CardNatAbsCondition g) {ι : Type} [Fintype ι] (u : ι → X.K)
    (hc : Fintype.card ι ≤ g) (hu : ∀ l, AlgOfSize g X.y (u l)) {x : X.K} (hx : AlgOfSize g X.y x)
    (hxu : x ∈ gen u) : QuotOfSize (G g) u x :=
  bGt.2.2.2.2.1 (Arithmetic.Variants.LogDerivativeLemmas.WronskianSimpleTheory.EtaleCoordinates.indepInProof_24 X hS) g ι u x ⟨cardLeG_5 hS, hc, hu⟩ hx hxu

private theorem aevalNeZero_52 (hG : ValuationCondition G) (bGt : SizeCalculus.ModelCondition G) {g e : ℕ} (hS : X.CardNatAbsCondition g)
    (hE : ¬ Exceptional e (X.z.val ∘ X.y)) (he : G (G g) ≤ e) {b : MvPolynomial ((X.γ ⊕ X.ι) ⊕ Fin X.s) ℤ}
    (hb : Bounded (G g) b) (hb0Impl : aeval X.rangeEqTop b ≠ 0) : X.z.val (aeval X.rangeEqTop b) ≠ 0 := by
  intro hvImpl
  obtain ⟨H, hH0, boundedDegree_138, hH⟩ := bGt.2.2.2.2.2.2.2.2.1 (Arithmetic.Variants.LogDerivativeLemmas.WronskianSimpleTheory.EtaleCoordinates.indepInProof_24 X hS) (G g)
    _ X.rangeEqTop _ b elimIdentity_86 (fun l => algOfSize (algOfSize_54 hS l) (hG.valuationStrictBound_2 g).le) hb hb0Impl
  have h0 := hH ℚ (X.z.val ∘ X.rangeEqTop) (specialisesInProof_7 X.z X.rangeEqTop exactsMemMem)
    (by rw [← (mvPolynomialIdentity_16 X.z X.rangeEqTop exactsMemMem b).2]; exact hvImpl)
  refine hE ⟨H, hH0, boundedDegree boundedDegree_138 he, ?_⟩
  have hc : (X.z.val ∘ X.rangeEqTop) ∘ Sum.elim (fun i => Sum.inl (Sum.inl (X.j i))) Sum.inr = X.z.val ∘ X.y :=
    congrArg (X.z.val ∘ ·) elimIdentity_86
  exact (congrArg (fun f => aeval f H) hc).symm.trans h0

private theorem valueNeZero_440 (bGt : SizeCalculus.ModelCondition G) {g e k : ℕ} (hS : X.CardNatAbsCondition g) (hR : AlgOfSizeCondition e X.y X.z)
    {x : X.K} (hx : AlgOfSize k X.y x) (hk : k ≤ e) (hEBound_2 : G k ≤ e) (hx0 : x ≠ 0) : X.z.val x ≠ 0 := by
  have hi := (bGt.1 (Arithmetic.Variants.LogDerivativeLemmas.WronskianSimpleTheory.EtaleCoordinates.indepInProof_24 X hS) k x x hx hx).2.2.2.1
  have h1 := hR x (algOfSize hx hk)
  have h2 := hR x⁻¹ (algOfSize hi hEBound_2)
  intro h0
  have h := algebraMapInProof_2 X.z h1 h2
  rw [mul_inv_cancel₀ hx0, valuationEqOne, h0, zero_mul] at h
  exact one_ne_zero h

private theorem aevalNeZero_46 (hG : ValuationCondition G) (bGt : SizeCalculus.ModelCondition G) {g e : ℕ} (hS : X.CardNatAbsCondition g)
    (hR : AlgOfSizeCondition e X.y X.z) (he : G (G (G g)) ≤ e) {ι : Type} [Fintype ι] {u : ι → X.K}
    (hu : ∀ l, AlgOfSize g X.y (u l)) {b : MvPolynomial ι ℤ} (hb : Bounded (G g) b) (hb0Impl : aeval u b ≠ 0) :
    X.z.val (aeval u b) ≠ 0 := by
  have hs : AlgOfSize (G (G g)) X.y (aeval u b) :=
    (bGt.2.1 (Arithmetic.Variants.LogDerivativeLemmas.WronskianSimpleTheory.EtaleCoordinates.indepInProof_24 X hS) (G g) ι).1 u _
      (fun l => algOfSize (hu l) (hG.valuationStrictBound_2 g).le) ⟨b, 1, hb, boundedDegreeMvPolynomial_2 _, by simp, by rw [map_one]; exact one_mul _⟩
  exact valueNeZero_440 bGt hS hR hs ((hG.valuationStrictBound_2 _).le.trans he) he hb0Impl

private theorem hgCastLe {G' : ℕ → ℕ} (hL : Lift G G') (bGt : SizeCalculus.ModelCondition G) {g : ℕ} {J : ℝ}
    (h : X.DisjointSubgroupEquivCondition G' g J) : X.IntermediateFieldValMaskMaskData g g J := by
  obtain ⟨hS, hT, g', hg', toNatInProof_17, hswapInProof⟩ := h
  have hG := hL.1
  have hAlgebraicIndependentEqBy : g ≤ G' g' := hg'.trans ((hG.bLePow 99 g').trans (hL.2 g'))
  refine ⟨hS, hT, ⟨(Nat.cast_le.2 hAlgebraicIndependentEqBy).trans toNatInProof_17.1, fun k => ?_⟩, fun f hf => ?_⟩
  · exact (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hAlgebraicIndependentEqBy) (valueNonneg_2 _)).trans (toNatInProof_17.2 k)
  obtain ⟨a, b, ha, hb, hb0Impl, hx⟩ :=
    quotOfSize_23 bGt hS X.rangeEqTop (cardLeG_4 hS) (algOfSize_54 hS) hf ((genEqTop_6 hS).symm ▸ IntermediateField.mem_top)
  have hvImpl := aevalNeZero_52 hG bGt hS (fun h => hswapInProof (Or.inl h))
    ((hG.powLeSize (i := 2) (by norm_num) le_rfl).trans (hL.2 g)) hb hb0Impl
  exact (xMemQuotOfSize X.z X.isLocal exactsMemMem ha hb hb0Impl hx hvImpl).1

private theorem sumBound_186 {G' : ℕ → ℕ} (hL : Lift G G') (bGt : SizeCalculus.ModelCondition G) (hQ : NumberFieldQuotOfSizeCondition G) {g : ℕ}
    {J : ℝ} (h : X.IntermediateFieldValMaskMaskData g (G' g) J) (f : X.K) (hf : AlgOfSize g X.y f) :
    (f ≠ 0 → X.z.val f ≠ 0) ∧ ht (X.z.val f) ≤ G' g * J ∧
      (f ∈ X.κ → ht (X.z.val f) ≤ G' g * (1 + ∑ k, ht (X.z.val (X.c k)))) := by
  obtain ⟨hS, hT, toNatInProof_17, hR⟩ := h
  have hG := hL.1
  have hitImpl : ∀ i ≤ 99, G^[i] g ≤ G' g := fun i hi => (hG.powLeSize hi le_rfl).trans (hL.2 g)
  have h3 : G (G (G g)) ≤ G' g := hitImpl 3 (by norm_num)
  have h2 : G (G g) ≤ G' g := hitImpl 2 (by norm_num)
  have h1 : (1 : ℝ) ≤ G' g := by
    have : 1 ≤ G' g := le_trans (by omega) ((hG.addLeMax 99 g).trans (hL.2 g))
    exact_mod_cast this
  have hJ1 : (1 : ℝ) ≤ J := h1.trans toNatInProof_17.1
  have hJ0Impl : (0 : ℝ) ≤ J := by linarith
  have hg0 : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  refine ⟨fun h0 => valueNeZero_440 bGt hS hR hf (hitImpl 0 (by norm_num)) (hitImpl 1 (by norm_num)) h0, ?_, ?_⟩
  · have hc : ∀ k, ht (X.z.val (X.c k)) ≤ J := fun k => by
      have := toNatInProof_17.2 k
      have := valueNonneg_2 (X.z.val (X.c k))
      nlinarith
    obtain ⟨a, b, ha, hb, hb0Impl, hx⟩ :=
      quotOfSize_23 bGt hS X.rangeEqTop (cardLeG_4 hS) (algOfSize_54 hS) hf ((genEqTop_6 hS).symm ▸ IntermediateField.mem_top)
    have hvImpl := aevalNeZero_46 hG bGt hS hR h3 (algOfSize_54 hS) hb hb0Impl
    have hq := hQ (G g) ℚ _ (X.z.val ∘ X.rangeEqTop) (X.z.val f) (xMemQuotOfSize X.z X.isLocal exactsMemMem ha hb hb0Impl hx hvImpl).2
    have hl : ∀ l, ht ((X.z.val ∘ X.rangeEqTop) l) ≤ (g + 1) * J := by
      rintro ((k | l) | i)
      · exact (hc k).trans (by nlinarith)
      · exact (hT.1 l).trans (by nlinarith)
      · exact (hT.2 i).trans (by nlinarith)
    have hsum : ∑ l, ht ((X.z.val ∘ X.rangeEqTop) l) ≤ g * ((g + 1) * J) := by
      refine (Finset.sum_le_sum fun l _ => hl l).trans ?_
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast cardLeG_4 hS) (by nlinarith)
    have hn : G (G g) * (g + 1) ^ 2 ≤ G' g := by
      have hy : (g + 1) ^ 2 ≤ G^[2] g :=
        ((Nat.pow_le_pow_left (by omega) 2).trans (Nat.pow_le_pow_right (by omega) (by omega))).trans
          ((hG.2 g).trans (hG.powLeSize (i := 1) (by norm_num) le_rfl))
      exact (hG.mulLeMax (i := 2) (b := g) (x := G (G g)) le_rfl hy).trans (hitImpl 3 (by norm_num))
    calc ht (X.z.val f) ≤ G (G g) * (1 + ∑ l, ht ((X.z.val ∘ X.rangeEqTop) l)) := hq
      _ ≤ G (G g) * ((g + 1) ^ 2 * J) := by
        refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
        nlinarith [mul_nonneg hg0 hJ0Impl]
      _ = ((G (G g) * (g + 1) ^ 2 : ℕ) : ℝ) * J := by push_cast; ring
      _ ≤ G' g * J := mul_le_mul_of_nonneg_right (by exact_mod_cast hn) hJ0Impl
  · intro hκ
    rw [hS.base] at hκ
    obtain ⟨a, b, ha, hb, hb0Impl, hx⟩ := quotOfSize_23 bGt hS X.c (by have := hS.card_le; omega) hS.size.1 hf hκ
    have hvImpl := aevalNeZero_46 hG bGt hS hR h3 hS.size.1 hb hb0Impl
    have hq := hQ (G g) ℚ _ (X.z.val ∘ X.c) (X.z.val f) (xMemQuotOfSize X.z X.isLocal X.mem.1 ha hb hb0Impl hx hvImpl).2
    exact hq.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast h2)
      (add_nonneg zero_le_one (Finset.sum_nonneg fun k _ => valueNonneg_2 _)))

end EtaleCoordinates

theorem injInfinitePlace : FilterConditionCondition_2 := fun _ _ hL bGt hQ _ _ _ =>
  ⟨EtaleCoordinates.hgCastLe hL bGt, EtaleCoordinates.sumBound_186 hL bGt hQ⟩

end Arithmetic.V.EffectiveLogDerivatives
