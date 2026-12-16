import P.VojtaSharpForm.GermDepthBounds.TowerConditionTowerCondition
import P.VojtaSharpForm.GermDepthBounds.GermCoeProp

noncomputable section
namespace Arithmetic.V.SharpForm
open NumberField Module Height Arithmetic.V.GrowthSteps Arithmetic.V.EffectiveForm Arithmetic.V.SchemeSetting Arithmetic.CompleteVarieties Variety
open MvPolynomial
open Arithmetic.WittVectorMethod.NumberFieldSide (MatrixDerivationCondition)
open Fintype (card)

namespace LangCondition_3

section Norms
variable (hL : NumberFieldPlaceCondition) {F : Type} [Field F] [NumberField F] (w : Place F)
include hL

private theorem oneLeBound (N : ℕ+) : 1 ≤ w.bound N := ((hL F).2.1 w N 1).1

private theorem logNonneg_62 (N : ℕ+) : 0 ≤ Real.log (w.bound N) :=
  Real.log_nonneg (oneLeBound hL w N)

private theorem logIdentity_127 (N M : ℕ+) :
    Real.log (w.bound (N * M)) = Real.log (w.bound N) + Real.log (w.bound M) := by
  rw [((hL F).2.1 w N M).2.1, Real.log_mul (zero_lt_one.trans_le (oneLeBound hL w N)).ne'
    (zero_lt_one.trans_le (oneLeBound hL w M)).ne']

private theorem logIdentity_53 (N : ℕ+) (k : ℕ) :
    Real.log (w.bound (N ^ k)) = k * Real.log (w.bound N) := by
  induction k with
  | zero =>
    have h := logIdentity_127 hL w 1 1
    rw [mul_one] at h
    simp only [pow_zero, Nat.cast_zero, zero_mul]
    linarith
  | succ k ih =>
    rw [pow_succ, logIdentity_127 hL w, ih]
    push_cast
    ring

private theorem boundBound {N N' : ℕ+} (h : (N : ℕ) ∣ N') : w.bound N ≤ w.bound N' := by
  obtain ⟨m, hm⟩ := h
  have hm0 : 0 < m := Nat.pos_of_ne_zero fun h0 => by simp [h0] at hm
  have he : N' = N * ⟨m, hm0⟩ := PNat.eq hm
  rw [he, ((hL F).2.1 w N ⟨m, hm0⟩).2.1]
  exact le_mul_of_one_le_right (zero_le_one.trans (oneLeBound hL w N)) (oneLeBound hL w _)

private theorem logBound_504 (N : ℕ+) {S S' : ℕ} (h : S ≤ S') :
    Real.log (w.bound (logInProof N S)) ≤ Real.log (w.bound (logInProof N S')) := by
  refine Real.log_le_log (zero_lt_one.trans_le (oneLeBound hL w _)) (boundBound hL w ?_)
  simp only [logInProof, PNat.pow_coe, PNat.mul_coe]
  refine (pow_dvd_pow_of_dvd (mul_dvd_mul_left _ ?_) S).trans (pow_dvd_pow _ h)
  simp only [factorial, PNat.mk_coe]
  exact Nat.factorial_dvd_factorial (Nat.pow_le_pow_right (by norm_num) h)

private theorem normIdentity_25 {ι : Type} [Fintype ι] (f : ι → F) :
    w.norm (∏ i, f i) = ∏ i, w.norm (f i) := by
  have h0 : w.norm 1 ≠ 0 := fun h => one_ne_zero ((((hL F).1 w 1 1).2.2.2.1).1 h)
  have h1 : w.norm 1 = 1 := by
    have h := ((hL F).1 w 1 1).1
    rw [one_mul] at h
    exact mul_left_cancel₀ h0 (h.symm.trans (mul_one _).symm)
  let φ : F →* ℝ := { toFun := w.norm, map_one' := h1, map_mul' := fun x y => ((hL F).1 w x y).1 }
  exact map_prod φ f Finset.univ

private theorem normPos {x : F} (hx : x ≠ 0) : 0 < w.norm x :=
  lt_of_le_of_ne ((hL F).1 w x 1).2.2.1 fun h => hx ((((hL F).1 w x 1).2.2.2.1).1 h.symm)

private theorem unfoldLeRflLe_3 {ι : Type} (x : ι → F) : normNormFinrank w x ≤ w.logNorm := by
  unfold normNormFinrank
  split_ifs
  · exact le_rfl
  · exact ((hL F).2.1 w 1 1).2.2.1

end Norms

private theorem addEqOne_4 {F : Type} [Field F] [NumberField F] (v : FinitePlace F) {y : F}
    (hy : v y < 1) : v (1 + y) = 1 := by
  have h1 : v 1 = 1 := by rw [FinitePlace.coe_apply]; exact map_one _
  have hn : v (-y) = v y := by
    rw [FinitePlace.coe_apply, FinitePlace.coe_apply]
    exact AbsoluteValue.map_neg _ y
  have hle : v (1 + y) ≤ 1 :=
    (FinitePlace.add_le v 1 y).trans (by rw [h1]; exact max_le le_rfl hy.le)
  refine le_antisymm hle (not_lt.1 fun hlt => ?_)
  have h2 := FinitePlace.add_le v (1 + y) (-y)
  rw [add_neg_cancel_right, h1, hn] at h2
  exact absurd (h2.trans_lt (max_lt hlt hy)) (lt_irrefl 1)

private theorem logBound_8 (hL : NumberFieldPlaceCondition) {F : Type} [Field F] [NumberField F] (w : Place F)
    (N : ℕ+) {n : ℕ} (y : Fin n → F) (hy : ∀ i, w.norm (y i) ≤ w.bound N) (hy0 : ∀ i, y i ≠ 0) :
    ∃ S : Finset (Fin n), (∀ i, (if i ∈ S then 1 + y i else y i) ≠ 0) ∧
      ∑ i, Real.log (w.norm (if i ∈ S then 1 + y i else y i)) +
        normNormFinrank w (fun i => if i ∈ S then 1 + y i else y i) ≤ (n + 1) * Real.log (w.bound N) := by
  have hB := logNonneg_62 hL w N
  by_cases hc : ∃ v : FinitePlace F, w = Sum.inr v ∧ w.bound N = 1
  · obtain ⟨v, rfl, hb1⟩ := hc
    set S : Finset (Fin n) := Finset.univ.filter fun i => v (y i) < 1 with hS
    have honeImpl : ∀ i, v (if i ∈ S then 1 + y i else y i) = 1 := by
      intro i
      by_cases hi : v (y i) < 1
      · rw [ite_eq_left_of_eq_true _ _ (eq_true (by simpa [hS] using hi))]
        exact addEqOne_4 v hi
      · rw [ite_eq_right_of_eq_false _ _ (eq_false (by simpa [hS] using hi))]
        have h := hy i
        rw [hb1] at h
        exact le_antisymm h (not_lt.1 hi)
    refine ⟨S, fun i => FinitePlace.pos_iff.1 (by rw [honeImpl i]; exact one_pos), ?_⟩
    have hch : normNormFinrank (Sum.inr v : Place F) (fun i => if i ∈ S then 1 + y i else y i) = 0 := by
      unfold normNormFinrank
      rw [ite_eq_right_of_eq_false _ _ (eq_false (not_exists.2 fun i h => h (honeImpl i)))]
    have hsum :
        ∑ i, Real.log (Place.norm (Sum.inr v : Place F) (if i ∈ S then 1 + y i else y i)) = 0 :=
      Finset.sum_eq_zero fun i _ => by
        rw [show Place.norm (Sum.inr v : Place F) _ = v _ from rfl, honeImpl i, Real.log_one]
    rw [hsum, hch]
    have := mul_nonneg (by positivity : (0 : ℝ) ≤ n + 1) hB
    linarith
  · refine ⟨∅, fun i => by simpa using hy0 i, ?_⟩
    simp only [Finset.notMem_empty, ↓reduceIte]
    have hsum : ∑ i, Real.log (w.norm (y i)) ≤ n * Real.log (w.bound N) := by
      calc ∑ i, Real.log (w.norm (y i)) ≤ ∑ _i : Fin n, Real.log (w.bound N) :=
            Finset.sum_le_sum fun i _ => Real.log_le_log (normPos hL w (hy0 i)) (hy i)
        _ = n * Real.log (w.bound N) := by simp
    have hch : normNormFinrank w (fun i => y i) ≤ Real.log (w.bound N) := by
      by_cases hb1 : w.bound N = 1
      · rcases w with v | v
        · unfold normNormFinrank
          split_ifs
          · exact hB
          · exact hB
        · exact absurd ⟨v, rfl, hb1⟩ hc
      · exact (unfoldLeRflLe_3 hL w _).trans (((hL F).2.1 w N 1).2.2.2 hb1)
    linarith

private theorem prodIdentity_174 {K : Type} [Field K] [CharZero K] {n : ℕ}
    (D : Fin n → Derivation ℚ K K) (u : Fin n → K) (hu : ∀ i, u i ≠ 0) :
    matrixDet_2 D u * ∏ i, u i = arithmeticEqMvPolynomial D u := by
  have hj : arithmeticEqMvPolynomial D u = (Matrix.of fun a i => D a (u i)).det := by
    rw [arithmeticEqMvPolynomial, ← Matrix.det_transpose]
    rfl
  have h : (Matrix.of fun a i => D a (u i)) = Matrix.of fun a i => u i * (D a (u i) / u i) := by
    ext a i
    simp [mul_div_cancel₀ _ (hu i)]
  have h' := Matrix.det_mul_row u (Matrix.of fun a i => D a (u i) / u i)
  simp only [Matrix.of_apply] at h'
  rw [hj, h, h', matrixDet_2, mul_comm]

private theorem dimBound_31 (a k : ℕ) : 1000 * dimInProof a k ≤ dimInProof a (k + 1) := by
  rw [dimIdentity_5]
  exact Nat.mul_le_mul_right _ (by omega)

private theorem sizeLeRfl_2 {F : Type} [Field F] {𝒢 : Germ F} {a X L L' k k' : ℕ}
    (h : 𝒢.IntermediateFieldValMaskMaskData a X L k) (hALeL : a ≤ L') (hle : L' + dimInProof a k' ≤ L + dimInProof a k) :
    𝒢.IntermediateFieldValMaskMaskData a X L' k' :=
  ⟨h.1, hALeL, h.2.2.1, fun H hH hs =>
    h.2.2.2 H hH (sizeInProof_2 (by have := h.2.2.1; omega) le_rfl (sizeBound_2 hle) hs)⟩

section PairFilterLogUpdateCommData
variable (hR : CharZeroGermCondition) {F : Type} [Field F] [CharZero F] (𝒢 : Germ F) {a L : ℕ}
include hR

private theorem leRfl_28 {L₁ L₂ : ℕ} (h : L₁ ≤ L₂) {f : 𝒢.K} (hf : 𝒢.CoeffEvalCondition 2 L₁ f) :
    𝒢.CoeffEvalCondition 2 L₂ f :=
  (hR F 𝒢 0 2 L₁).1 2 L₂ f (by norm_num) le_rfl h hf

private theorem dimInProof_15 (pNat_3 : 𝒢.IntermediateFieldValMaskMaskData a 2 L 3) {f : 𝒢.K} (hf : 𝒢.CoeffEvalCondition 2 L f)
    (k : Fin 𝒢.s) : 𝒢.CoeffEvalCondition 2 (L + dimInProof a 2) (𝒢.D k f) :=
  (hR F 𝒢 a 2 L).2.2.2.2.2.1 f (𝒢.D k) (𝒢.sizeDim (by norm_num) pNat_3) hf
    fun i => ((hR F 𝒢 a 2 L).2.1 le_rfl).1.2 k i

private theorem dimInProof_26 (hsa : 𝒢.s ≤ a) (ha : 0 < a) (hALeL : a ≤ L) {f g : 𝒢.K}
    (hf : 𝒢.CoeffEvalCondition 2 L f) (hg : 𝒢.CoeffEvalCondition 2 L g) : 𝒢.CoeffEvalCondition 2 (L + dimInProof a 1) (f * g) :=
  polynomialIdentity_5 𝒢 (hR F 𝒢 a 2 L).2.2.2.1 hsa ha hALeL le_rfl hf hg

omit hR in
private theorem isRegularDet_2 (hgateInProof : PrimeCharPCondition_4) (pNat_3 : 𝒢.IntermediateFieldValMaskMaskData a 2 L 3)
    (M : Matrix (Fin 𝒢.s) (Fin 𝒢.s) 𝒢.K) (hM : ∀ i j, 𝒢.CoeffEvalCondition 2 (L + dimInProof a 2 + dimInProof a 1) (M i j)) :
    𝒢.CoeffEvalCondition 2 (L + dimInProof a 2 + dimInProof a 1 + dimInProof a 2) M.det := by
  have c2 : 1000 * dimInProof a 2 ≤ dimInProof a 3 := dimBound_31 a 2
  have c1 : 1000 * dimInProof a 1 ≤ dimInProof a 2 := dimBound_31 a 1
  have hALeL := pNat_3.2.1
  have h := hgateInProof F 𝒢 a 2 (L + dimInProof a 2 + dimInProof a 1) (sizeLeRfl_2 pNat_3 (by omega) (by omega))
  exact (h.2.1 (Fin 𝒢.s) M (by simpa using pNat_3.1) hM).1

private theorem dimInProof_22 (hgateInProof : PrimeCharPCondition_4) (pNat_3 : 𝒢.IntermediateFieldValMaskMaskData a 2 L 3) (ha : 0 < a)
    {u : Fin 𝒢.s → 𝒢.K} (hu : ∀ i, 𝒢.CoeffEvalCondition 2 L (u i)) :
    𝒢.CoeffEvalCondition 2 (L + dimInProof a 2 + dimInProof a 1 + dimInProof a 2) (matrixDet_2 𝒢.D u) := by
  have hc := dimPos a 2
  have hALeL := pNat_3.2.1
  have h := isRegularDet_2 𝒢 hgateInProof pNat_3 (Matrix.of fun k i => 𝒢.D k (u i) / u i) fun k i => by
    have hinv := ((hR F 𝒢 a 2 L).2.2.2.2.1 (u i) (𝒢.sizeDim (by norm_num) pNat_3) (hu i)).2
    rw [Matrix.of_apply, div_eq_mul_inv]
    exact dimInProof_26 hR 𝒢 pNat_3.1 ha (by omega) (dimInProof_15 hR 𝒢 pNat_3 (hu i) k)
      (leRfl_28 hR 𝒢 (by omega) hinv)
  exact h

private theorem dimInProof_20 (hgateInProof : PrimeCharPCondition_4) (pNat_3 : 𝒢.IntermediateFieldValMaskMaskData a 2 L 3)
    {u : Fin 𝒢.s → 𝒢.K} (hu : ∀ i, 𝒢.CoeffEvalCondition 2 L (u i)) :
    𝒢.CoeffEvalCondition 2 (L + dimInProof a 2 + dimInProof a 1 + dimInProof a 2) (arithmeticEqMvPolynomial 𝒢.D u) := by
  have h := isRegularDet_2 𝒢 hgateInProof pNat_3 (Matrix.of fun i k => 𝒢.D k (u i)) fun i k =>
    leRfl_28 hR 𝒢 (by omega) (dimInProof_15 hR 𝒢 pNat_3 (hu i) k)
  exact h

end PairFilterLogUpdateCommData

end LangCondition_3

open LangCondition_3 in
theorem langCondition_7 : LangCondition_3 := by
  intro hPL hR hgateInProof hPdimT F _ _ 𝒢 a L s t b w N pNat_3 ht hb htwImpl
  dsimp only
  unfold Germ.LogNormCondition
  have hsa : 𝒢.s ≤ a := pNat_3.1
  have hALeL : a ≤ L := pNat_3.2.1
  have c1 : 1000 * dimInProof a 1 ≤ dimInProof a 2 := dimBound_31 a 1
  have c2 : 1000 * dimInProof a 2 ≤ dimInProof a 3 := dimBound_31 a 2
  have c3Impl : 1000 * dimInProof a 3 ≤ dimInProof a 4 := dimBound_31 a 3
  have ofNatCond : 1000 * dimInProof a 4 ≤ dimInProof a 5 := dimBound_31 a 4
  have c0 := dimPos a 1
  have hc0 : dimInProof a 0 = 1 := by simp [dimInProof]
  have hDimIdentity_20 : 𝒢.IntermediateFieldValMaskMaskData a 2 (L + dimInProof a 2 + dimInProof a 1 + dimInProof a 2 + dimInProof a 1) 0 :=
    sizeLeRfl_2 pNat_3 (by omega) (by omega)
  have hPowLeJ_5 := logBound_504 hPL w N (sizeBound_2
    (show L + dimInProof a 2 + dimInProof a 1 + dimInProof a 2 + dimInProof a 1 + dimInProof a 4 ≤ L + dimInProof a 5 by omega))
  have hN' : Real.log (w.bound (N ^ (𝒢.s + 1) * logInProof N (size (L + dimInProof a 5)))) =
      (𝒢.s + 1) * Real.log (w.bound N) + Real.log (w.bound (logInProof N (size (L + dimInProof a 5)))) := by
    rw [logIdentity_127 hPL w, logIdentity_53 hPL w]
    push_cast
    ring
  have hB := logNonneg_62 hPL w N
  have hB' := mul_nonneg (by positivity : (0 : ℝ) ≤ 𝒢.s + 1) hB
  have hΛ := oneLeBound hPL w
    (logInProof N (size (L + dimInProof a 2 + dimInProof a 1 + dimInProof a 2 + dimInProof a 1 + dimInProof a 4)))
  have htT : ∀ j, 𝒢.CoeffEvalCondition 2 (L + dimInProof a 2 + dimInProof a 1 + dimInProof a 2 + dimInProof a 1) (t j) :=
    fun j => leRfl_28 hR 𝒢 (by omega) (ht j)
  have hMem_21 : b ∈ 𝒢.z.A := hb.1
  have htA : ∀ j, t j ∈ 𝒢.z.A := fun j => (ht j).1
  have hl1Impl := (hPL F).1 w
  have hIdealIdentity_5 : w.norm 0 = 0 := ((hl1Impl 0 0).2.2.2.1).2 rfl
  refine ⟨fun Φ hΦ hcountImpl hByIdentity_146 hcountInProof_3 => ?_, fun hcountImpl hO => ?_⟩
  · have ha : 0 < a := by
      by_contra h0
      have h1 : 𝒢.s = 0 := by omega
      rw [h1, pow_zero] at hcountImpl
      omega
    have : Fintype Φ := hΦ.fintype
    have hcard : card (Fin s) + card (Fin 𝒢.s → Φ) ≤ a := by
      rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, ← Set.toFinset_card,
        ← Set.ncard_eq_toFinset_card']
      exact hcountImpl
    have hsize : ∀ j : Fin 𝒢.s → Φ, 𝒢.CoeffEvalCondition 2 (L + dimInProof a 2 + dimInProof a 1 + dimInProof a 2 + dimInProof a 1)
        (b * matrixDet_2 𝒢.D fun i => (j i : 𝒢.K)) := fun j =>
      dimInProof_26 hR 𝒢 hsa ha (by omega) (leRfl_28 hR 𝒢 (by omega) hb)
        (dimInProof_22 hR 𝒢 hgateInProof pNat_3 ha fun i => hByIdentity_146 _ (j i).2)
    obtain ⟨j, hj0, hj⟩ := hPdimT F (Fin s) (Fin 𝒢.s → Φ) 𝒢 a _ t
      (fun j => b * matrixDet_2 𝒢.D fun i => (j i : 𝒢.K)) hDimIdentity_20 hcard htT hsize
      (fun O hO => by
        obtain ⟨u, hu, h1⟩ := hcountInProof_3 O hO
        exact ⟨fun i => ⟨u i, hu i⟩, h1⟩) w N htwImpl
    set u : Fin 𝒢.s → 𝒢.K := fun i => (j i : 𝒢.K) with hu
    have hJA : matrixDet_2 𝒢.D u ∈ 𝒢.z.A := (dimInProof_22 hR 𝒢 hgateInProof pNat_3 ha fun i => hByIdentity_146 _ (j i).2).1
    have hJ0Impl : matrixDet_2 𝒢.D u ≠ 0 := right_ne_zero_of_mul hj0
    rw [algebraMapInProof_2 𝒢.z hMem_21 hJA, (hl1Impl _ _).1] at hj
    have hpos : 0 < w.norm (𝒢.z.val b) * w.norm (𝒢.z.val (matrixDet_2 𝒢.D u)) := by
      by_contra h
      push Not at h
      exact absurd (hj.trans (mul_nonpos_of_nonneg_of_nonpos (zero_le_one.trans hΛ) h))
        (by norm_num)
    have hb0Impl : 0 < w.norm (𝒢.z.val b) := lt_of_le_of_ne (hl1Impl _ 1).2.2.1 fun h => by
      rw [← h, zero_mul] at hpos
      exact lt_irrefl _ hpos
    have hFractionalIdealDistinct_3 : 0 < w.norm (𝒢.z.val (matrixDet_2 𝒢.D u)) := lt_of_le_of_ne (hl1Impl _ 1).2.2.1 fun h => by
      rw [← h, mul_zero] at hpos
      exact lt_irrefl _ hpos
    have differentiableOnEqExp := Real.log_le_log one_pos hj
    rw [Real.log_one, Real.log_mul (by linarith) (by positivity), Real.log_mul hb0Impl.ne' hFractionalIdealDistinct_3.ne']
      at differentiableOnEqExp
    refine ⟨u, fun i => (j i).2, hJ0Impl, ?_⟩
    have hch := unfoldLeRflLe_3 hPL w (𝒢.z.val ∘ u)
    rw [hN']
    linarith
  · have ha : 0 < a := by
      by_contra h0
      have h1 : 𝒢.s = 0 := by omega
      rw [h1, pow_zero] at hcountImpl
      omega
    have hcard : card (Fin s) + card (Fin 𝒢.s → Fin s) ≤ a := by
      simpa [Fintype.card_fun, Fintype.card_fin] using hcountImpl
    obtain ⟨I, hI0, hI⟩ := hPdimT F (Fin s) (Fin 𝒢.s → Fin s) 𝒢 a _ t
      (fun I => b * arithmeticEqMvPolynomial 𝒢.D (t ∘ I)) hDimIdentity_20 hcard htT
      (fun I => dimInProof_26 hR 𝒢 hsa ha (by omega) (leRfl_28 hR 𝒢 (by omega) hb)
        (dimInProof_20 hR 𝒢 hgateInProof pNat_3 fun i => ht (I i))) hO w N htwImpl
    set J := arithmeticEqMvPolynomial 𝒢.D (t ∘ I) with hJImpl
    have hJA : J ∈ 𝒢.z.A := (dimInProof_20 hR 𝒢 hgateInProof pNat_3 fun i => ht (I i)).1
    have hJ0Impl : J ≠ 0 := right_ne_zero_of_mul hI0
    have ht0Impl : ∀ i, t (I i) ≠ 0 := fun i h0 => hJ0Impl (by
      rw [hJImpl, arithmeticEqMvPolynomial]
      exact Matrix.det_eq_zero_of_row_eq_zero i fun k => by simp [h0])
    rw [algebraMapInProof_2 𝒢.z hMem_21 hJA, (hl1Impl _ _).1] at hI
    have hpos : 0 < w.norm (𝒢.z.val b) * w.norm (𝒢.z.val J) := by
      by_contra h
      push Not at h
      exact absurd (hI.trans (mul_nonpos_of_nonneg_of_nonpos (zero_le_one.trans hΛ) h))
        (by norm_num)
    have hb0Impl : 0 < w.norm (𝒢.z.val b) := lt_of_le_of_ne (hl1Impl _ 1).2.2.1 fun h => by
      rw [← h, zero_mul] at hpos
      exact lt_irrefl _ hpos
    have hFractionalIdealDistinct_3 : 0 < w.norm (𝒢.z.val J) := lt_of_le_of_ne (hl1Impl _ 1).2.2.1 fun h => by
      rw [← h, mul_zero] at hpos
      exact lt_irrefl _ hpos
    have differentiableOnEqExp := Real.log_le_log one_pos hI
    rw [Real.log_one, Real.log_mul (by linarith) (by positivity), Real.log_mul hb0Impl.ne' hFractionalIdealDistinct_3.ne']
      at differentiableOnEqExp
    have hzJ : 𝒢.z.val J ≠ 0 := fun h => by rw [h, hIdealIdentity_5] at hFractionalIdealDistinct_3; exact lt_irrefl _ hFractionalIdealDistinct_3
    have hMatrixDetIdentity_14 : matrixDet_2 𝒢.D (t ∘ I) ∈ 𝒢.z.A :=
      (dimInProof_22 hR 𝒢 hgateInProof pNat_3 ha fun i => ht (I i)).1
    have hy0 : ∀ i, 𝒢.z.val (t (I i)) ≠ 0 := by
      have hprodImpl : 𝒢.z.val J = 𝒢.z.val (matrixDet_2 𝒢.D (t ∘ I)) * ∏ i, 𝒢.z.val (t (I i)) := by
        rw [hJImpl, ← prodIdentity_174 𝒢.D (t ∘ I) ht0Impl,
          algebraMapInProof_2 𝒢.z hMatrixDetIdentity_14 (prodIdentity_4 𝒢.z Finset.univ (t ∘ I) fun i _ => htA _).1,
          (prodIdentity_4 𝒢.z Finset.univ (t ∘ I) fun i _ => htA _).2]
        rfl
      rw [hprodImpl] at hzJ
      exact fun i => Finset.prod_ne_zero_iff.1 (right_ne_zero_of_mul hzJ) i (Finset.mem_univ i)
    obtain ⟨S, hS0, hclosedInProof⟩ := logBound_8 hPL w N (fun i => 𝒢.z.val (t (I i)))
      (fun i => htwImpl (I i)) hy0
    set u : Fin 𝒢.s → 𝒢.K := fun i => if i ∈ S then 1 + t (I i) else t (I i) with hu
    have hMem_23 : ∀ i, u i ∈ 𝒢.z.A := fun i => by
      simp only [hu]
      split_ifs
      · exact 𝒢.z.A.add_mem 𝒢.z.A.one_mem (htA _)
      · exact htA _
    have hvalImpl : 𝒢.z.val ∘ u =
        fun i => if i ∈ S then 1 + 𝒢.z.val (t (I i)) else 𝒢.z.val (t (I i)) := by
      funext i
      simp only [Function.comp_apply, hu]
      split_ifs
      · rw [addNePadicValRat 𝒢.z 𝒢.z.A.one_mem (htA _), valuationEqOne]
      · rfl
    have hDetDistinct : ∀ i, 𝒢.z.val (u i) ≠ 0 := fun i => by
      have h := congrFun hvalImpl i
      simp only [Function.comp_apply] at h
      rw [h]
      exact hS0 i
    have hu0 : ∀ i, u i ≠ 0 := fun i h0 => hDetDistinct i (by rw [h0, valueEqZero_2])
    have hjacImpl : arithmeticEqMvPolynomial 𝒢.D u = J := by
      rw [hJImpl, arithmeticEqMvPolynomial, arithmeticEqMvPolynomial]
      congr 1
      ext i k
      simp only [Matrix.of_apply, hu, Function.comp_apply]
      split_ifs <;> simp
    have hkeyImpl : matrixDet_2 𝒢.D u * ∏ i, u i = J := (prodIdentity_174 𝒢.D u hu0).trans hjacImpl
    have hGenNeMulNeZero : ∏ i, u i ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => hu0 i
    have hLogLeAdd_3 : matrixDet_2 𝒢.D u ∈ 𝒢.z.A := by
      rw [eq_div_of_mul_eq hGenNeMulNeZero hkeyImpl, div_eq_mul_inv, ← Finset.prod_inv_distrib]
      exact 𝒢.z.A.mul_mem hJA (𝒢.z.A.prod_mem fun i _ => 𝒢.isLocal _ (hMem_23 i) (hDetDistinct i))
    have hLogNonneg : matrixDet_2 𝒢.D u ≠ 0 := fun h0 => hJ0Impl (by rw [← hkeyImpl, h0, zero_mul])
    have hSubmoduleIdentity_5 : 𝒢.z.val J = 𝒢.z.val (matrixDet_2 𝒢.D u) * ∏ i, 𝒢.z.val (u i) := by
      rw [← hkeyImpl, algebraMapInProof_2 𝒢.z hLogLeAdd_3 (prodIdentity_4 𝒢.z Finset.univ _ fun i _ => hMem_23 i).1,
        (prodIdentity_4 𝒢.z Finset.univ _ fun i _ => hMem_23 i).2]
    have hzlImpl : 𝒢.z.val (matrixDet_2 𝒢.D u) ≠ 0 := fun h => hzJ (by rw [hSubmoduleIdentity_5, h, zero_mul])
    have realInProof_56 : Real.log (w.norm (𝒢.z.val J)) = Real.log (w.norm (𝒢.z.val (matrixDet_2 𝒢.D u))) +
        ∑ i, Real.log (w.norm (𝒢.z.val (u i))) := by
      rw [hSubmoduleIdentity_5, (hl1Impl _ _).1, normIdentity_25 hPL w, Real.log_mul (normPos hPL w hzlImpl).ne'
        (Finset.prod_ne_zero_iff.2 fun i _ => (normPos hPL w (hDetDistinct i)).ne'),
        Real.log_prod fun i _ => (normPos hPL w (hDetDistinct i)).ne']
    have hsum : ∑ i, Real.log (w.norm (𝒢.z.val (u i))) =
        ∑ i, Real.log (w.norm (if i ∈ S then 1 + 𝒢.z.val (t (I i)) else 𝒢.z.val (t (I i)))) :=
      Finset.sum_congr rfl fun i _ => by rw [← Function.comp_apply (f := 𝒢.z.val), hvalImpl]
    refine ⟨u, fun i => ?_, hLogNonneg, ?_⟩
    · simp only [hu]
      split_ifs
      · exact Or.inr ⟨I i, rfl⟩
      · exact Or.inl ⟨I i, rfl⟩
    · rw [hvalImpl, hN']
      linarith

end Arithmetic.V.SharpForm
