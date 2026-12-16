import P.AbcPolynomialMethod.SubspaceTheoremEstimates.Kappa3
import P.AbcPolynomialMethod.SubspaceTheoremEstimates.ConvexBodyLTFactor
import P.AbcPolynomialMethod.SubspaceTheoremEstimates.MinpolyNatDegree
import P.AbcPolynomialMethod.SubspaceTheoremHeights.HeightLogHeight

noncomputable section
namespace ExplicitBounds.SubspaceTheorem
open Arithmetic Arithmetic.Roth Arithmetic.Roth.Subspace
open _root_.NumberField Arithmetic

namespace IsRealIffConjugateCoeEqTheory

variable {F : Type} [Field F] [NumberField F]

theorem houseLeB_3 (x : F) {B : ℝ} (hB : 0 ≤ B) (h : ∀ w : InfinitePlace F, w x ≤ B) :
    house x ≤ B := by
  unfold house
  refine (pi_norm_le_iff_of_nonneg hB).2 fun φ => ?_
  have := h (InfinitePlace.mk φ)
  rwa [InfinitePlace.apply, ← NumberField.canonicalEmbedding.apply_at] at this

theorem houseBound_20 (w : InfinitePlace F) (x : F) : w x ≤ house x := by
  rw [← InfinitePlace.norm_embedding_eq]
  unfold house
  rw [← NumberField.canonicalEmbedding.apply_at]
  exact norm_le_pi_norm _ _

theorem expBound_36 (w : InfinitePlace F) (x : 𝓞 F) : w (x : F) ≤ Real.exp (modularFormCard.varLocalHeight x) := by
  unfold modularFormCard.varLocalHeight
  rw [Real.exp_log (lt_of_lt_of_le one_pos (le_max_left _ _))]
  exact (houseBound_20 w _).trans (le_max_right _ _)

theorem aBound_5 (x : 𝓞 F) {A : ℝ} (hA : 0 ≤ A)
    (h : ∀ w : InfinitePlace F, w (x : F) ≤ Real.exp A) : modularFormCard.varLocalHeight x ≤ A := by
  unfold modularFormCard.varLocalHeight
  have hh := houseLeB_3 (x : F) (Real.exp_pos A).le h
  calc Real.log (max 1 (house (x : F))) ≤ Real.log (Real.exp A) :=
        Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left _ _))
          (max_le (Real.one_le_exp hA) hh)
    _ = A := Real.log_exp A

theorem valueNonneg_7 (x : 𝓞 F) : 0 ≤ modularFormCard.varLocalHeight x :=
  Real.log_nonneg (le_max_left _ _)

theorem addBound_111 (w : InfinitePlace F) (x y : F) : w (x + y) ≤ w x + w y := by
  simp only [← InfinitePlace.norm_embedding_eq, map_add]
  exact norm_add_le _ _

theorem subLeAdd_12 (w : InfinitePlace F) (x y : F) : w (x - y) ≤ w x + w y := by
  simp only [← InfinitePlace.norm_embedding_eq, map_sub]
  exact norm_sub_le _ _

omit [NumberField F] in
theorem padicNormIdentity (w : InfinitePlace F) (n : ℕ) : w (n : F) = n := by
  rw [← InfinitePlace.norm_embedding_eq, map_natCast, Complex.norm_natCast]

omit [NumberField F] in
theorem embeddingEqZero_3 {w : InfinitePlace F} (hw : w.IsReal) (x : F) :
    (w.embedding x).im = 0 := by
  have h := ComplexEmbedding.isReal_iff.1 (InfinitePlace.isReal_iff.1 hw)
  have hx : (ComplexEmbedding.conjugate w.embedding) x = w.embedding x := by rw [h]
  rw [ComplexEmbedding.conjugate_coe_eq] at hx
  exact Complex.conj_eq_iff_im.1 hx

theorem fieldSimpDivPos (w : InfinitePlace F) (α α' : F) {m : ℝ} (hm : 0 < m)
    (hmax : m ≤ max (w α) (w α')) {d j₁ j₂ : ℕ} (hlt : j₁ < j₂) (h₁ : j₁ ≤ d)
    (hb₁ : w (α' + j₁ * α) < m / (2 * d + 2)) (hb₂ : w (α' + j₂ * α) < m / (2 * d + 2)) :
    False := by
  set q := m / (2 * (d : ℝ) + 2) with hq
  have hd2Impl : (0 : ℝ) < 2 * d + 2 := by positivity
  have hmqImpl : m = (2 * d + 2) * q := by rw [hq]; field_simp
  have hq0Impl : 0 < q := div_pos hm hd2Impl
  have hdiff : (((j₂ - j₁ : ℕ) : ℝ)) * w α ≤ w (α' + j₂ * α) + w (α' + j₁ * α) := by
    have e : ((j₂ - j₁ : ℕ) : F) * α = (α' + j₂ * α) - (α' + j₁ * α) := by
      rw [Nat.cast_sub hlt.le]; ring
    calc (((j₂ - j₁ : ℕ) : ℝ)) * w α = w (((j₂ - j₁ : ℕ) : F) * α) := by
          rw [map_mul, padicNormIdentity]
      _ = w ((α' + j₂ * α) - (α' + j₁ * α)) := by rw [e]
      _ ≤ _ := subLeAdd_12 w _ _
  have honeImpl : (1 : ℝ) ≤ ((j₂ - j₁ : ℕ) : ℝ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.sub_ne_zero_of_lt hlt)
  have hα0 : 0 ≤ w α := apply_nonneg w α
  have hαq : w α < 2 * q := by nlinarith
  have hByIdentity_128 : m ≤ w α' := by
    rcases le_total (w α) (w α') with h | h
    · rwa [max_eq_right h] at hmax
    · rw [max_eq_left h] at hmax
      nlinarith
  have htriImpl : w α' ≤ w (α' + j₁ * α) + j₁ * w α := by
    have e : α' = (α' + j₁ * α) - (j₁ : F) * α := by ring
    calc w α' = w ((α' + j₁ * α) - (j₁ : F) * α) := by rw [← e]
      _ ≤ w (α' + j₁ * α) + w ((j₁ : F) * α) := subLeAdd_12 w _ _
      _ = w (α' + j₁ * α) + j₁ * w α := by rw [map_mul, padicNormIdentity]
  have hj : (j₁ : ℝ) * w α ≤ d * (2 * q) := by
    have : (j₁ : ℝ) ≤ d := by exact_mod_cast h₁
    nlinarith
  nlinarith

theorem logBound_8 (d : ℕ) (hd : Module.finrank ℚ F = d) (α α' : F)
    (hpos : ∀ w : InfinitePlace F, 0 < max (w α) (w α')) :
    ∃ jjImpl : ℕ, jjImpl ≤ d ∧ ∀ w : InfinitePlace F, max (w α) (w α') / (2 * d + 2) ≤ w (α' + jjImpl * α) := by
  classical
  set B : InfinitePlace F → Finset ℕ := fun w => (Finset.range (d + 1)).filter
    (fun j => w (α' + j * α) < max (w α) (w α') / (2 * d + 2)) with hB
  have hB1 : ∀ w, (B w).card ≤ 1 := fun w => Finset.card_le_one.2 (fun j₁ hj₁ j₂ hj₂ => by
    simp only [hB, Finset.mem_filter, Finset.mem_range] at hj₁ hj₂
    rcases lt_trichotomy j₁ j₂ with h | h | h
    · exact (fieldSimpDivPos w α α' (hpos w) le_rfl h (by omega) hj₁.2 hj₂.2).elim
    · exact h
    · exact (fieldSimpDivPos w α α' (hpos w) le_rfl h (by omega) hj₂.2 hj₁.2).elim)
  have hMultisetEqNatDegree : Fintype.card (InfinitePlace F) ≤ d := by
    have hS : ∑ w : InfinitePlace F, w.mult = d := by rw [← hd]; exact InfinitePlace.sum_mult_eq
    calc Fintype.card (InfinitePlace F) = ∑ _w : InfinitePlace F, 1 := by simp
      _ ≤ ∑ w : InfinitePlace F, w.mult := Finset.sum_le_sum fun w _ => InfinitePlace.mult_pos
      _ = d := hS
  have hU : (Finset.univ.biUnion B).card < (Finset.range (d + 1)).card := by
    calc (Finset.univ.biUnion B).card ≤ ∑ w, (B w).card := Finset.card_biUnion_le
      _ ≤ ∑ _w : InfinitePlace F, 1 := Finset.sum_le_sum fun w _ => hB1 w
      _ = Fintype.card (InfinitePlace F) := by simp
      _ < (Finset.range (d + 1)).card := by rw [Finset.card_range]; omega
  obtain ⟨jjImpl, hJNeR, hjU⟩ := Finset.exists_mem_notMem_of_card_lt_card hU
  refine ⟨jjImpl, by simpa [Nat.lt_succ_iff] using hJNeR, fun w => ?_⟩
  by_contra hlt
  push_neg at hlt
  exact hjU (Finset.mem_biUnion.2 ⟨w, Finset.mem_univ _, Finset.mem_filter.2 ⟨hJNeR, hlt⟩⟩)

theorem mulBoundInProof_156 (d : ℕ) (hd : Module.finrank ℚ F = d) (L : InfinitePlace F → ℝ) {h u : ℝ}
    (logHeightInProof_13 : h ≤ u) (hsum : (d : ℝ) * h ≤ ∑ w, (w.mult : ℝ) * L w) (hle : ∀ w, L w ≤ u)
    (w : InfinitePlace F) : h - ((d : ℝ) - 1) * (u - h) ≤ L w := by
  classical
  have hS : ∑ w' : InfinitePlace F, (w'.mult : ℝ) = d := by
    rw [← hd]; exact_mod_cast InfinitePlace.sum_mult_eq
  have h1 : ∑ w', (w'.mult : ℝ) * L w' ≤ (w.mult : ℝ) * L w + ((d : ℝ) - w.mult) * u := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ w)]
    have h2 : ∑ w' ∈ Finset.univ.erase w, (w'.mult : ℝ) * L w' ≤
        ∑ w' ∈ Finset.univ.erase w, (w'.mult : ℝ) * u :=
      Finset.sum_le_sum fun w' _ => mul_le_mul_of_nonneg_left (hle w') (by positivity)
    have h3 : ∑ w' ∈ Finset.univ.erase w, (w'.mult : ℝ) * u = ((d : ℝ) - w.mult) * u := by
      rw [← Finset.sum_mul, ← hS, ← Finset.add_sum_erase _ _ (Finset.mem_univ w)]
      ring
    linarith
  have hm1 : (1 : ℝ) ≤ w.mult := InfinitePlace.one_le_mult
  have hd0Impl : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have key : (w.mult : ℝ) * (h - ((d : ℝ) - 1) * (u - h)) ≤ (w.mult : ℝ) * L w := by
    nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.2 hm1) hd0Impl) (sub_nonneg.2 logHeightInProof_13)]
  exact le_of_mul_le_mul_left key (by linarith)

omit [NumberField F] in
theorem infiniteNormEqMax (w : InfinitePlace F) (x : Fin 2 → F) : infiniteNorm w x = max (w (x 0)) (w (x 1)) := by
  unfold infiniteNorm
  apply le_antisymm
  · exact ciSup_le fun i => by fin_cases i <;> simp
  · exact max_le (le_ciSup (f := fun i => w (x i)) (Set.finite_range _).bddAbove 0)
      (le_ciSup (f := fun i => w (x i)) (Set.finite_range _).bddAbove 1)

theorem uNeIdeal (d : ℕ) (hd : Module.finrank ℚ F = d) (ξ₁ ξ₂ : 𝓞 F) (hξ : ξ₁ ≠ 0) :
    ∃ (μ : F) (a a' c₀ c₁ : 𝓞 F) (N : ℕ), μ ≠ 0 ∧ (a : F) = μ * ξ₁ ∧ (a' : F) = μ * ξ₂ ∧
      c₀ * a + c₁ * a' = (N : 𝓞 F) ∧ 1 ≤ N ∧
      Real.log N ≤ (2 * d + 2) * (1 + Real.log |(discr F : ℝ)|) ∧
      0 ≤ affineHeight (![(ξ₁ : F), (ξ₂ : F)] : Fin 2 → F) ∧
      (∀ w : InfinitePlace F, max (w (a : F)) (w (a' : F)) ≤
        Real.exp (affineHeight (![(ξ₁ : F), (ξ₂ : F)] : Fin 2 → F) + (2 * d + 2) * (1 + Real.log |(discr F
            : ℝ)|))) ∧
      (d : ℝ) * affineHeight (![(ξ₁ : F), (ξ₂ : F)] : Fin 2 → F) ≤
        ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (max (w (a : F)) (w (a' : F))) := by
  set X : Fin 2 → F := ![(ξ₁ : F), (ξ₂ : F)] with hAlgebraMapEqEval
  have hAdjoinSimpleIdentity : (ξ₁ : F) ≠ 0 := fun h => hξ (RingOfIntegers.ext (by simpa using h))
  have hX : X ≠ 0 := fun h => hAdjoinSimpleIdentity (by simpa [hAlgebraMapEqEval] using congrFun h 0)
  obtain ⟨μ, hμ, hint, hupImpl, hfin⟩ := logDiscr_8 2 d F hd X hX
  have hC : ((kappa36 d : ℕ) : ℝ) = 2 * d + 2 := by simp [kappa36]
  rw [hC] at hupImpl hfin
  set s0 := 1 + Real.log |(discr F : ℝ)| with hs0
  let a : 𝓞 F := ⟨μ * X 0, hint 0⟩
  let a' : 𝓞 F := ⟨μ * X 1, hint 1⟩
  have ha : (a : F) = μ * ξ₁ := rfl
  have ha' : (a' : F) = μ * ξ₂ := rfl
  have hSmulNeZeroDistinct : μ • X ≠ 0 := smul_ne_zero hμ hX
  have hY : (fun i => ((![a, a'] i : 𝓞 F) : F)) = μ • X := by
    funext i; fin_cases i <;> rfl
  have hY0Impl : (![a, a'] : Fin 2 → 𝓞 F) ≠ 0 := by
    intro h
    have h0 : a = 0 := by simpa using congrFun h 0
    have h1 : (a : F) = 0 := by rw [h0]; simp
    rw [ha] at h1
    exact mul_ne_zero hμ hAdjoinSimpleIdentity h1
  have hprodImpl := NumberField.absNorm_mul_finprod_finitePlace_eq_one hY0Impl
  have hmem : ((Ideal.absNorm (Ideal.span (Set.range ![a, a'])) : ℕ) : 𝓞 F) ∈
      Ideal.span (Set.range ![a, a']) := Ideal.absNorm_mem _
  set N := Ideal.absNorm (Ideal.span (Set.range ![a, a'])) with hXIdentity_2
  obtain ⟨c, hc⟩ := Ideal.mem_span_range_iff_exists_fun.1 hmem
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hc
  set P := ∏ᶠ v : FinitePlace F, finiteNorm v (μ • X) with hPdef
  have hPeq : (∏ᶠ v : FinitePlace F, ⨆ i, v ((![a, a'] i : 𝓞 F) : F)) = P := by
    rw [hPdef]
    congr 1
    funext v
    unfold finiteNorm
    rw [← hY]
  rw [hPeq] at hprodImpl
  have hP0 : 0 ≤ P := finprod_nonneg fun v => SpanFinsetEqZeroLtOfLeOfLtTheory.finiteNormNonneg v _
  have inlInr : N ≠ 0 := by
    intro h
    rw [h] at hprodImpl
    simp at hprodImpl
  have hN1 : 1 ≤ N := Nat.one_le_iff_ne_zero.2 inlInr
  have hInfinitePlace_18 : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  have hExpEqLtOfLtOfLe : (N : ℝ) ≤ Real.exp ((2 * d + 2) * s0) := by
    have h1 : (N : ℝ) * Real.exp (-((2 * d + 2) * s0)) ≤ 1 := by
      rw [← hprodImpl]
      exact mul_le_mul_of_nonneg_left hfin (Nat.cast_nonneg _)
    calc (N : ℝ) = ((N : ℝ) * Real.exp (-((2 * d + 2) * s0))) * Real.exp ((2 * d + 2) * s0) := by
          rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
      _ ≤ 1 * Real.exp ((2 * d + 2) * s0) :=
          mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
      _ = Real.exp ((2 * d + 2) * s0) := one_mul _
  have hLogBound_38 : Real.log N ≤ (2 * d + 2) * s0 := by
    rw [← Real.log_exp ((2 * d + 2) * s0)]
    exact Real.log_le_log (by linarith) hExpEqLtOfLtOfLe
  have hP1 : P ≤ 1 := by nlinarith [mul_le_mul_of_nonneg_right hInfinitePlace_18 hP0]
  have hPosOfMulPosRightIdentity : 0 < P := lt_of_le_of_ne hP0 (fun h => by rw [← h] at hprodImpl; simp at hprodImpl)
  have hrel := (heightLogHeight_2.2.2.1 F 2 (μ • X) hSmulNeZeroDistinct).1
  have listHeightLog := (heightLogHeight_2.2.2.1 F 2 X hX).2
  have hgsm := heightLogHeight_2.1 F 2 X μ hμ
  have hDPos : (0 : ℝ) < d := by rw [← hd]; exact_mod_cast Module.finrank_pos
  have hLogEqAffineHeight : Real.log (relativeLogHeight (μ • X)) = d * affineHeight X := by
    rw [← hgsm]
    unfold affineHeight
    rw [hd]
    field_simp
  have hm : ∀ w : InfinitePlace F, infiniteNorm w (μ • X) = max (w (a : F)) (w (a' : F)) := fun w => by
    rw [infiniteNormEqMax]
    rfl
  have hmpos : ∀ w : InfinitePlace F, 0 < max (w (a : F)) (w (a' : F)) := fun w => by
    rw [← hm]
    exact SpanFinsetEqZeroLtOfLeOfLtTheory.infiniteNormPos_2 w _ hSmulNeZeroDistinct
  have hRelativeLogHeightEqInfinitePlace : relativeLogHeight (μ • X) = (∏ w : InfinitePlace F, (max (w (a : F)) (w (a' : F))) ^
      w.mult) * P := by
    unfold relativeLogHeight
    rw [hPdef]
    congr 1
    exact Finset.prod_congr rfl fun w _ => by rw [hm]
  refine ⟨μ, a, a', c 0, c 1, N, hμ, ha, ha', hc, hN1, hLogBound_38, listHeightLog, fun w => by
      rw [← hm]; exact hupImpl w, ?_⟩
  have hInfinitePlaceIdentity_4 : 0 < ∏ w : InfinitePlace F, (max (w (a : F)) (w (a' : F))) ^ w.mult :=
    Finset.prod_pos fun w _ => pow_pos (hmpos w) _
  have hsplit : Real.log (relativeLogHeight (μ • X)) =
      (∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (max (w (a : F)) (w (a' :
          F)))) + Real.log P := by
    rw [hRelativeLogHeightEqInfinitePlace, Real.log_mul hInfinitePlaceIdentity_4.ne' hPosOfMulPosRightIdentity.ne',
      Real.log_prod (fun w _ => (pow_pos (hmpos w) _).ne')]
    congr 1
    exact Finset.sum_congr rfl fun w _ => by rw [Real.log_pow]
  have hLogLeS : Real.log P ≤ 0 := Real.log_nonpos hP0 hP1
  linarith

end IsRealIffConjugateCoeEqTheory

set_option maxHeartbeats 1000000 in
open IsRealIffConjugateCoeEqTheory in
theorem haAffineHeight : NumberFieldFinrankCondition_64 := by
  intro d F _ _ hd ξ₁ ξ₂ hξ
  obtain ⟨μ, a, a', c₀, c₁, N, hμ, ha, ha', hc, hN1, hLogBound_38, listHeightLog, hupImpl, hsum⟩ :=
    uNeIdeal d hd ξ₁ ξ₂ hξ
  set h := affineHeight (![(ξ₁ : F), (ξ₂ : F)] : Fin 2 → F) with isLocalInProof
  set s0 := 1 + Real.log |(discr F : ℝ)| with hs0
  have hSubNeSubNeZero : 1 ≤ s0 := by
    have := Real.log_nonneg (SpanFinsetEqZeroLtOfLeOfLtTheory.discrBound (K := F))
    linarith
  have hd1Impl : (1 : ℝ) ≤ d := by rw [← hd]; exact_mod_cast Module.finrank_pos
  have hS : logDiscr_4 F d = 16 * ((d : ℝ) + 1) ^ 2 * s0 := by
    simp only [logDiscr_4, kappa3]
    push_cast
    ring
  set C : ℝ := 2 * d + 2 with hCdef
  have hCPos : 0 < C := by positivity
  have hInfinitePlace_18 : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  have hExpEqLtOfLtOfLe : (N : ℝ) ≤ Real.exp (C * s0) := by
    rw [← Real.exp_log (by linarith : (0 : ℝ) < N)]
    exact Real.exp_le_exp.2 hLogBound_38
  have hAdjoinSimpleIdentity : (ξ₁ : F) ≠ 0 := fun h => hξ (RingOfIntegers.ext (by simpa using h))
  have hMulNeZeroDistinct_8 : (a : F) ≠ 0 := by rw [ha]; exact mul_ne_zero hμ hAdjoinSimpleIdentity
  set M : InfinitePlace F → ℝ := fun w => max (w (a : F)) (w (a' : F)) with hMdefImpl
  have hMPos : ∀ w, 0 < M w := fun w => lt_of_lt_of_le (w.pos_iff.2 hMulNeZeroDistinct_8) (le_max_left _ _)
  have hMLtA : ∀ w : InfinitePlace F, w (a : F) ≤ M w := fun w => le_max_left _ _
  have hLeMaxRightIdentity_22 : ∀ w : InfinitePlace F, w (a' : F) ≤ M w := fun w => le_max_right _ _
  have hExpEqBy_12 : ∀ w, M w ≤ Real.exp (h + C * s0) := hupImpl
  have hlowImpl : ∀ w, h - ((d : ℝ) - 1) * (C * s0) ≤ Real.log (M w) := by
    intro w
    have hCs : 0 ≤ C * s0 := by positivity
    have key := mulBoundInProof_156 d hd (fun w => Real.log (M w)) (u := h + C * s0) (by linarith) hsum
      (fun w => by
        rw [← Real.log_exp (h + C * s0)]
        exact Real.log_le_log (hMPos w) (hExpEqBy_12 w)) w
    have e : h + C * s0 - h = C * s0 := by ring
    rw [e] at key
    exact key
  have hExpIdentity_30 : ∀ w, Real.exp (h - ((d : ℝ) - 1) * (C * s0)) ≤ M w := fun w => by
    rw [← Real.exp_log (hMPos w)]
    exact Real.exp_le_exp.2 (hlowImpl w)
  obtain ⟨jjImpl, hjj, hgood⟩ := logBound_8 d hd (a : F) (a' : F) hMPos
  set cc : 𝓞 F := a' + (jjImpl : 𝓞 F) * a with antidiagonalTupleInProof_7
  have hAddIdentity_109 : (cc : F) = a' + (jjImpl : F) * a := by rw [antidiagonalTupleInProof_7]; push_cast; ring
  have hHgoodIdentity : ∀ w : InfinitePlace F, M w / C ≤ w (cc : F) := fun w => by rw [hAddIdentity_109]; exact hgood w
  have hLtOfLtOfLeIdentity_22 : ∀ w : InfinitePlace F, 0 < w (cc : F) := fun w => lt_of_lt_of_le (div_pos (hMPos
      w) hCPos) (hHgoodIdentity w)
  have hInfinitePlace_16 : (cc : F) ≠ 0 := by
    obtain ⟨w⟩ : Nonempty (InfinitePlace F) := inferInstance
    exact w.pos_iff.1 (hLtOfLtOfLeIdentity_22 w)
  have hcc0 : cc ≠ 0 := fun h => hInfinitePlace_16 (by rw [h]; simp)
  have hInfinitePlace_11 : (jjImpl : ℝ) ≤ d := by exact_mod_cast hjj
  have hAddEqBy_62 : ∀ w : InfinitePlace F, w (cc : F) ≤ ((d : ℝ) + 1) * M w := by
    intro w
    rw [hAddIdentity_109]
    calc w ((a' : F) + jjImpl * a) ≤ w (a' : F) + w ((jjImpl : F) * a) := addBound_111 w _ _
      _ = w (a' : F) + jjImpl * w (a : F) := by rw [map_mul, padicNormIdentity]
      _ ≤ M w + d * M w := by nlinarith [apply_nonneg w (a : F), hMLtA w, hLeMaxRightIdentity_22 w]
      _ = ((d : ℝ) + 1) * M w := by ring
  obtain ⟨s, t, hst⟩ : ∃ s t : 𝓞 F, s * a + t * cc = (N : 𝓞 F) :=
    ⟨c₀ - c₁ * jjImpl, c₁, by rw [← hc, antidiagonalTupleInProof_7]; ring⟩
  have hMonoIdentity_20 : (s : F) * a + t * cc = N := by
    have := congrArg (fun x : 𝓞 F => (x : F)) hst
    push_cast at this
    exact this
  obtain ⟨β, hTrueIdentity, hβ⟩ := minpolyNatDegree d F hd (fun w => w.embedding ((s : F) / cc))
    (fun w hw => embeddingEqZero_3 hw _)
  have hK : ((kappa32 d : ℕ) : ℝ) = 2 * d * (d + 1) := by simp [kappa32]
  rw [hK] at hβ
  set K : ℝ := 2 * d * (d + 1) with hLogIdentity_4
  obtain ⟨β', hβ'⟩ : ∃ β' : 𝓞 F, (β' : F) = β := ⟨⟨β, hTrueIdentity⟩, rfl⟩
  have hred : ∀ w : InfinitePlace F, w ((s : F) / cc - β) ≤ Real.exp (K * s0) := by
    intro w
    rw [← InfinitePlace.norm_embedding_eq, map_sub]
    exact hβ w
  obtain ⟨g, constantHImpl⟩ : ∃ g : 𝓞 F, (g : F) = ((s : F) + t * jjImpl) * ξ₁ + t * ξ₂ :=
    ⟨(s + t * jjImpl) * ξ₁ + t * ξ₂, by push_cast; ring⟩
  have hμg : μ * (g : F) = N := by
    rw [constantHImpl]
    rw [hAddIdentity_109, ha, ha'] at hMonoIdentity_20
    linear_combination hMonoIdentity_20
  have hHouse_5 : ((s - β' * cc : 𝓞 F) : F) = ((s : F) / cc - β) * cc := by
    rw [show ((s - β' * cc : 𝓞 F) : F) = (s : F) - (β' : F) * cc from rfl, hβ', sub_mul,
      div_mul_cancel₀ _ hInfinitePlace_16]
  have htF : (t : F) = N / cc - (s : F) / cc * a := by
    field_simp
    linear_combination hMonoIdentity_20
  have hAddEqMul_6 : ((t + β' * a : 𝓞 F) : F) = N / cc - ((s : F) / cc - β) * a := by
    rw [show ((t + β' * a : 𝓞 F) : F) = (t : F) + (β' : F) * a from rfl, hβ', htF]
    ring
  have hExpEqAddOneLeExp_6 : ((d : ℝ) + 1) ≤ Real.exp d := by linarith [Real.add_one_le_exp (d : ℝ)]
  have hLogDiscrEqHCdef_4 : C * s0 ≤ logDiscr_4 F d := by rw [hS, hCdef]; nlinarith
  have hLogDiscrEqHCdef_3 : C * s0 + d ≤ logDiscr_4 F d := by rw [hS, hCdef]; nlinarith
  have hLogDiscrEqHCdef : K * s0 + d + C * s0 ≤ logDiscr_4 F d := by rw [hS, hCdef, hLogIdentity_4]; nlinarith
  have hLogDiscrEqHCdef_2 : (K + C) * s0 + (2 * d + 2) ≤ logDiscr_4 F d := by rw [hS, hCdef, hLogIdentity_4]; nlinarith
  have hLogDiscrEqHCdef_5 : (d : ℝ) * (C * s0) ≤ logDiscr_4 F d := by rw [hS, hCdef]; nlinarith
  have hS0 : 0 ≤ logDiscr_4 F d := le_trans (by positivity) hLogDiscrEqHCdef_4
  have hA : 0 ≤ h + logDiscr_4 F d := by linarith
  have hExpEqBy_30 : ∀ w : InfinitePlace F, w (cc : F) ≤ Real.exp (h + C * s0 + d) := by
    intro w
    calc w (cc : F) ≤ ((d : ℝ) + 1) * M w := hAddEqBy_62 w
      _ ≤ Real.exp d * Real.exp (h + C * s0) :=
          mul_le_mul hExpEqAddOneLeExp_6 (hExpEqBy_12 w) (hMPos w).le (Real.exp_pos _).le
      _ = Real.exp (h + C * s0 + d) := by rw [← Real.exp_add]; ring_nf
  have hbig : ∀ x ∈ [a, cc, s - β' * cc, t + β' * a], modularFormCard.varLocalHeight x ≤ h + logDiscr_4 F d := by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · refine aBound_5 _ hA fun w => ?_
      exact (hMLtA w).trans ((hExpEqBy_12 w).trans (Real.exp_le_exp.2 (by linarith)))
    · refine aBound_5 _ hA fun w => ?_
      exact (hExpEqBy_30 w).trans (Real.exp_le_exp.2 (by linarith))
    · refine aBound_5 _ hA fun w => ?_
      rw [hHouse_5, map_mul]
      calc w ((s : F) / cc - β) * w (cc : F) ≤ Real.exp (K * s0) * Real.exp (h + C * s0 + d) :=
            mul_le_mul (hred w) (hExpEqBy_30 w) (apply_nonneg _ _) (Real.exp_pos _).le
        _ = Real.exp (h + (K * s0 + d + C * s0)) := by rw [← Real.exp_add]; ring_nf
        _ ≤ Real.exp (h + logDiscr_4 F d) := Real.exp_le_exp.2 (by linarith)
    · refine aBound_5 _ hA fun w => ?_
      rw [hAddEqMul_6]
      set E := Real.exp (h + (K + C) * s0 + (2 * d + 1)) with hE
      have hT2Impl : w (((s : F) / cc - β) * a) ≤ E := by
        rw [map_mul]
        calc w ((s : F) / cc - β) * w (a : F) ≤ Real.exp (K * s0) * Real.exp (h + C * s0) :=
              mul_le_mul (hred w) ((hMLtA w).trans (hExpEqBy_12 w)) (apply_nonneg _ _) (Real.exp_pos _).le
          _ = Real.exp (h + (K + C) * s0) := by rw [← Real.exp_add]; ring_nf
          _ ≤ E := Real.exp_le_exp.2 (by linarith)
      have coefficientNormInProof : w ((N : F) / cc) ≤ E := by
        rw [map_div₀, padicNormIdentity, div_le_iff₀ (hLtOfLtOfLeIdentity_22 w)]
        have hcomapImpl : C ≤ Real.exp (2 * d + 1) := by
          have := Real.add_one_le_exp (2 * (d : ℝ) + 1)
          rw [hCdef]; linarith
        have h1 : C * N ≤ E * Real.exp (h - ((d : ℝ) - 1) * (C * s0)) :=
          calc C * N ≤ Real.exp (2 * d + 1) * Real.exp (C * s0) :=
                mul_le_mul hcomapImpl hExpEqLtOfLtOfLe (by linarith) (Real.exp_pos _).le
            _ = Real.exp (2 * d + 1 + C * s0) := by rw [← Real.exp_add]
            _ ≤ Real.exp ((h + (K + C) * s0 + (2 * d + 1)) + (h - ((d : ℝ) - 1) * (C * s0))) :=
                Real.exp_le_exp.2 (by rw [hLogIdentity_4, hCdef]; nlinarith)
            _ = E * Real.exp (h - ((d : ℝ) - 1) * (C * s0)) := by rw [hE, ← Real.exp_add]
        have h2 : E * Real.exp (h - ((d : ℝ) - 1) * (C * s0)) ≤ E * (C * w (cc : F)) := by
          apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
          have := hHgoodIdentity w
          rw [div_le_iff₀ hCPos] at this
          linarith [hExpIdentity_30 w]
        have h3 : C * N ≤ C * (E * w (cc : F)) := by linarith [h1.trans h2]
        exact le_of_mul_le_mul_left h3 hCPos
      calc w ((N : F) / cc - ((s : F) / cc - β) * a) ≤ w ((N : F) / cc) + w (((s : F) / cc - β) *
             a) :=
            subLeAdd_12 w _ _
        _ ≤ E + E := add_le_add coefficientNormInProof hT2Impl
        _ ≤ Real.exp 1 * E := by
            nlinarith [Real.add_one_le_exp (1 : ℝ), Real.exp_pos (h + (K + C) * s0 + (2 * d + 1))]
        _ = Real.exp (h + ((K + C) * s0 + (2 * d + 2))) := by rw [hE, ← Real.exp_add]; ring_nf
        _ ≤ Real.exp (h + logDiscr_4 F d) := Real.exp_le_exp.2 (by linarith)
  have hgleImpl : modularFormCard.varLocalHeight g ≤ max (modularFormCard.varLocalHeight ξ₁) (modularFormCard.varLocalHeight ξ₂) + logDiscr_4 F d := by
    set L := max (modularFormCard.varLocalHeight ξ₁) (modularFormCard.varLocalHeight ξ₂) with hL
    have hL0Impl : 0 ≤ L := le_trans (valueNonneg_7 ξ₁) (le_max_left _ _)
    refine aBound_5 _ (by linarith) fun w => ?_
    have finsuppWeight_36 : 0 < w μ := w.pos_iff.2 hμ
    have hMaxEqMaxLe_4 : max (w (ξ₁ : F)) (w (ξ₂ : F)) ≤ Real.exp L := max_le
      ((expBound_36 w ξ₁).trans (Real.exp_le_exp.2 (le_max_left _ _)))
      ((expBound_36 w ξ₂).trans (Real.exp_le_exp.2 (le_max_right _ _)))
    have hInlIdentity_3 : M w = w μ * max (w (ξ₁ : F)) (w (ξ₂ : F)) := by
      simp only [hMdefImpl, ha, ha', map_mul]
      exact (mul_max_of_nonneg _ _ finsuppWeight_36.le).symm
    have hEvalEqZero : w (g : F) * M w ≤ Real.exp (C * s0) * Real.exp L := by
      have e : w (g : F) * M w = N * max (w (ξ₁ : F)) (w (ξ₂ : F)) := by
        rw [hInlIdentity_3, ← mul_assoc, mul_comm (w (g : F)), ← map_mul, hμg, padicNormIdentity]
      rw [e]
      exact mul_le_mul hExpEqLtOfLtOfLe hMaxEqMaxLe_4 (le_trans (apply_nonneg _ _) (le_max_left _ _)) (Real.exp_pos _).le
    have lamInProof_80 : Real.exp (-(((d : ℝ) - 1) * (C * s0))) ≤ M w :=
      (Real.exp_le_exp.2 (by linarith)).trans (hExpIdentity_30 w)
    calc w (g : F) = w (g : F) * M w / M w := by field_simp [(hMPos w).ne']
      _ ≤ Real.exp (C * s0) * Real.exp L / Real.exp (-(((d : ℝ) - 1) * (C * s0))) :=
          div_le_div₀ (by positivity) hEvalEqZero (Real.exp_pos _) lamInProof_80
      _ = Real.exp (L + (d : ℝ) * (C * s0)) := by
          rw [← Real.exp_add, ← Real.exp_sub]; ring_nf
      _ ≤ Real.exp (L + logDiscr_4 F d) := Real.exp_le_exp.2 (by linarith)
  have hLogDiscrEqBy_7 : (d : ℝ) * h - logDiscr_4 F d ≤ Real.log |((Algebra.norm ℤ cc : ℤ) : ℝ)| := by
    have hInfinitePlaceEqNorm : ∏ w : InfinitePlace F, w (cc : F) ^ w.mult = |((Algebra.norm ℤ cc : ℤ) : ℝ)| := by
      rw [InfinitePlace.prod_eq_abs_norm, ← Algebra.coe_norm_int]
      push_cast
      rfl
    rw [← hInfinitePlaceEqNorm, Real.log_prod (fun w _ => (pow_pos (hLtOfLtOfLeIdentity_22 w) _).ne')]
    simp_rw [Real.log_pow]
    have hlc : ∀ w : InfinitePlace F, Real.log (M w) - Real.log C ≤ Real.log (w (cc : F)) := by
      intro w
      rw [← Real.log_div (hMPos w).ne' hCPos.ne']
      exact Real.log_le_log (div_pos (hMPos w) hCPos) (hHgoodIdentity w)
    have hValuationIdentity_2 : ∑ w : InfinitePlace F, (w.mult : ℝ) = d := by
      rw [← hd]; exact_mod_cast InfinitePlace.sum_mult_eq
    have h1 : ∑ w : InfinitePlace F, (w.mult : ℝ) * (Real.log (M w) - Real.log C) ≤
        ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (w (cc : F)) :=
      Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (hlc w) (by positivity)
    have h2 : ∑ w : InfinitePlace F, (w.mult : ℝ) * (Real.log (M w) - Real.log C) =
        (∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (M w)) - d * Real.log C := by
      simp_rw [mul_sub]
      rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hValuationIdentity_2]
    have hLogDistinct : Real.log C ≤ 2 * d + 1 := by
      have := Real.log_le_sub_one_of_pos hCPos
      rw [hCdef] at this ⊢; linarith
    have h3 : (d : ℝ) * Real.log C ≤ logDiscr_4 F d := by
      rw [hS]
      nlinarith [mul_le_mul_of_nonneg_left hLogDistinct (Nat.cast_nonneg d)]
    have hsum' : (d : ℝ) * h ≤ ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (M w) := hsum
    linarith
  refine ⟨a, cc, g, s - β' * cc, t + β' * a, (N : ℤ), jjImpl, hjj, by exact_mod_cast (by omega : N ≠ 0),
    ?_, ?_, ?_, ?_, hcc0, hbig, hgleImpl, hLogDiscrEqBy_7⟩
  · unfold Arithmetic.intLogHeight
    have : |((N : ℤ) : ℝ)| = N := by push_cast; exact abs_of_nonneg (Nat.cast_nonneg _)
    rw [this, max_eq_right hInfinitePlace_18]
    linarith
  · apply RingOfIntegers.ext
    have key : ((N : ℕ) : F) * (ξ₁ : F) = (g : F) * (a : F) := by
      rw [ha]
      linear_combination (-(ξ₁ : F)) * hμg
    exact_mod_cast key
  · apply RingOfIntegers.ext
    have key : ((N : ℕ) : F) * ((ξ₂ : F) + jjImpl * ξ₁) = (g : F) * cc := by
      rw [hAddIdentity_109, ha, ha']
      linear_combination (-((ξ₂ : F) + jjImpl * ξ₁)) * hμg
    exact_mod_cast key
  · rw [Int.cast_natCast, ← hst]
    ring

end ExplicitBounds.SubspaceTheorem
