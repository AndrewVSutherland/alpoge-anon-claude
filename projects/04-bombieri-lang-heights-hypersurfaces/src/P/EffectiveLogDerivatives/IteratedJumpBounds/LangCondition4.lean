module
public import P.EffectiveLogDerivatives.IteratedJumpBounds.ComputableCondition

public section

namespace Arithmetic.Variants.LogDerivativeLemmas.HGIterateSuccApplyTheory

open AbcStatement NumberField Height Module Arithmetic.V.EffectiveForm MvPolynomial

namespace LangCondition_15

theorem boundedDegree {g g' : ℕ} (h : g ≤ g') {σ : Type} {P : MvPolynomial σ ℤ} (hP : Bounded g P) :
    Bounded g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

theorem exceptionalInProof {e e' : ℕ} (h : e ≤ e') {σ F : Type} [CommRing F] {t : σ → F}
    (ht : Exceptional e t) : Exceptional e' t := by
  obtain ⟨H, h0, hb, hz⟩ := ht
  exact ⟨H, h0, boundedDegree h hb, hz⟩

theorem quotOfSize {g g' : ℕ} (h : g ≤ g') {τ K : Type} [CommRing K] {w : τ → K} {x : K}
    (hx : QuotOfSize g w x) : QuotOfSize g' w x := by
  obtain ⟨a, b, ha, hb, hNeInProof, heq⟩ := hx
  exact ⟨a, b, boundedDegree h ha, boundedDegree h hb, hNeInProof, heq⟩

theorem boundedDegree_9 {g g' : ℕ} (h : g ≤ g') {P : Pair} {T : Fin P.n → Fin (P.M + 1)}
    (hP : AlgebraicIndependentAlgOfSize g P T) : AlgebraicIndependentAlgOfSize g' P T :=
  ⟨hP.1.trans h, hP.2.1, fun b => exceptionalInProof h (hP.2.2.1 b), fun j => boundedDegree h (hP.2.2.2 j)⟩

theorem boundedDegree_49 {g g' : ℕ} (h : g ≤ g') {P : Pair} {m k N : ℕ} {f : Fin N → P.K}
    {𝒞 : Arithmetic.V.PairForm.UniformlyEncardCondition P m k f} (h𝒞 : DenBoundedDegreeCondition g 𝒞) : DenBoundedDegreeCondition g' 𝒞 :=
  ⟨h𝒞.1.trans h, fun t => ⟨boundedDegree h (h𝒞.2.1 t).1, boundedDegree h (h𝒞.2.1 t).2⟩,
    fun t i a => boundedDegree h (h𝒞.2.2.1 t i a), fun t a l i => quotOfSize h (h𝒞.2.2.2 t a l i)⟩

theorem xLeAdd_4 {X Y A t ε m B E C : ℝ} (hA : 0 < A) (ht : 0 ≤ t) (hMulLeOne_6 : 2 * A * ε ≤ 1)
    (hm : 0 ≤ m) (hB : 0 ≤ B) (h1 : X ≤ A * (1 + Y)) (h2 : Y ≤ m * t + ε * X + B) (hE : 2 * A * m ≤ E)
    (hC : 2 * A * (1 + B) ≤ C) : X ≤ E * t + C := by
  have hE0 : 0 ≤ E := le_trans (by positivity) hE
  have hC0Impl : 0 ≤ C := le_trans (by positivity) hC
  rcases lt_or_ge X 0 with hX | hX
  · have : 0 ≤ E * t := mul_nonneg hE0 ht
    linarith
  have h3 : A * Y ≤ A * (m * t) + (A * ε) * X + A * B := by nlinarith
  have h4 : (2 * A * ε) * X ≤ X := by nlinarith
  have h5 : 2 * A * m * t ≤ E * t := mul_le_mul_of_nonneg_right hE ht
  nlinarith

theorem valueNonneg_40 (P : Pair) {F : Type} [Field F] [NumberField F] (y : Fin (P.M + 1) → F) :
    0 ≤ P.heightOneSpectrumValuation y := by
  unfold Pair.heightOneSpectrumValuation
  exact div_nonneg (finsum_nonneg fun _ => finsum_nonneg fun _ => Real.log_natCast_nonneg _) (Nat.cast_nonneg _)

theorem logNonneg_2 (F : Type) [Field F] [NumberField F] : 0 ≤ Real.log |(discr F : ℝ)| := by
  apply Real.log_nonneg
  rw [← Int.cast_abs]
  exact_mod_cast Int.one_le_abs (discr_ne_zero F)

end LangCondition_15

open LangCondition_15 in
theorem langCondition_15 : LangCondition_15 := by
  intro G G' hL hS hV g P T m f 𝒞 hP h𝒞 hind hq F _ _ y hy
  have hG := hL.1
  set d := finrank ℚ F
  set c := g + d
  obtain ⟨p, q, hpq, hyS⟩ := hS g P T f hP hind hq
  have rangeConst : c ≤ G c := hG.bLePow 1 c
  have hgcImpl : G g ≤ G c := hG.1 (by omega)
  have hG1Impl : G g ≤ G^[1] c := hgcImpl
  have hHgIdentity_2 : 2 * G c ≤ G^[2] c := hG.mulLeMax (i := 1) (by have := hG.addBound_4 c; simp; omega) le_rfl
  have hHmono_3 : G (2 * G c) ≤ G^[3] c := hG.powBoundInProof_4 hHgIdentity_2
  rcases hyS F y hy with hE | hS1
  · exact Or.inl (exceptionalInProof (hL.le hG1Impl (by norm_num)) hE)
  rcases hV (2 * G c) P T m 0 (P.n + 1) f 𝒞 p q (boundedDegree_9 (by omega) hP)
      (boundedDegree_49 (by omega) h𝒞) (fun i => boundedDegree (by omega) (hpq i).1) (fun i => (hpq i).2)
      F (by omega) y hy with hE | hV1
  · exact Or.inl (exceptionalInProof (hL.le hHmono_3 (by norm_num)) hE)
  right
  have hd : (0 : ℝ) < d := by exact_mod_cast Module.finrank_pos
  have hA : (0 : ℝ) < G g := by have := hG.addBound_4 g; exact_mod_cast (show 0 < G g by omega)
  simp only [Nat.cast_zero, zero_add] at hV1
  refine xLeAdd_4 hA (by have := valueNonneg_40 P y; have := logNonneg_2 F; positivity)
    ?_ (Nat.cast_nonneg _) (Nat.cast_nonneg _) ?_ hV1 ?_ ?_
  · rw [mul_one_div, div_le_one (by positivity)]
    have : (G g : ℝ) ≤ G c := by exact_mod_cast hgcImpl
    push_cast
    linarith
  · rw [div_le_iff₀ hd]
    calc logHeight y ≤ (G g : ℝ) * ((d : ℝ) + logHeight fun i => aeval y (p i)) := hS1
      _ = (G g : ℝ) * (1 + (logHeight fun i => aeval y (p i)) / d) * d := by
        field_simp
  · have hm : m ≤ g := by have := h𝒞.1; omega
    have h2 : 2 * G g ≤ G^[2] g := hG.mulLeMax (i := 1) (by have := hG.addBound_4 g; simp; omega) le_rfl
    have hm2Impl : m ≤ G^[2] g := by have := hG.bLePow 2 g; omega
    have h3 : 2 * G g * m ≤ G' g := hL.le (hG.mulLeMax h2 hm2Impl) (by norm_num)
    exact_mod_cast h3
  · have h4 : 1 + G (2 * G c) ≤ G^[4] c := hG.add_memInProof (hG.up (show 1 ≤ G^[3] c by
      have := hG.bLePow 3 c; have := hG.addBound_4 c; have := hG.powLeSize (i := 1) (j := 3) (b := c) (by norm_num) le_rfl; simp at *; omega) le_rfl) hHmono_3
    have h5 : 2 * G g ≤ G^[5] c := hG.mulLeMax (hG.up (show 2 ≤ G^[1] c by have := hG.addBound_4 c; simp; omega)
      (by norm_num)) (hG.up hG1Impl (by norm_num))
    have h6Impl : 2 * G g * (1 + G (2 * G c)) ≤ G' c := hL.le (hG.mulLeMax h5 (hG.up h4 (by norm_num))) (by norm_num)
    exact_mod_cast h6Impl

end Arithmetic.Variants.LogDerivativeLemmas.HGIterateSuccApplyTheory
