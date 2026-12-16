module
public import P.EffectiveVojtaInequality.VojtaBoundAssembly.ArithmeticEffectiveFormCondition

@[expose] public section

noncomputable section
namespace Arithmetic.V.EffectiveForm.LangImpl
open AbcStatement NumberField Height MvPolynomial Module

private theorem boundedDegree {σ : Type} {P : MvPolynomial σ ℤ} {a b : ℕ} (h : Bounded a P)
    (hab : a ≤ b) : Bounded b P :=
  ⟨h.1.trans hab, h.2.trans (Nat.pow_le_pow_right (by norm_num) hab)⟩

private theorem exceptionalInProof {σ F : Type} [CommRing F] {t : σ → F} {a b : ℕ}
    (h : Exceptional a t) (hab : a ≤ b) : Exceptional b t :=
  let ⟨H, hH, hb, ht⟩ := h
  ⟨H, hH, boundedDegree hb hab, ht⟩

private theorem quotOfSize {τ K : Type} [CommRing K] {w : τ → K} {x : K} {a b : ℕ}
    (h : QuotOfSize a w x) (hab : a ≤ b) : QuotOfSize b w x :=
  let ⟨u, v, hu, hvImpl, hNeInProof, he⟩ := h
  ⟨u, v, boundedDegree hu hab, boundedDegree hvImpl hab, hNeInProof, he⟩

private theorem boundedDegree_9 {P : Pair} {T : Fin P.n → Fin (P.M + 1)} {a b : ℕ}
    (h : AlgebraicIndependentAlgOfSize a P T) (hab : a ≤ b) : AlgebraicIndependentAlgOfSize b P T :=
  ⟨h.1.trans hab, h.2.1, fun i => exceptionalInProof (h.2.2.1 i) hab,
    fun j => boundedDegree (h.2.2.2 j) hab⟩

private theorem boundedDegree_49 {P : Pair} {m k N : ℕ} {f : Fin N → P.K}
    {𝒞 : PairForm.UniformlyEncardCondition P m k f} {a b : ℕ} (h : DenBoundedDegreeCondition a 𝒞) (hab : a ≤ b) : DenBoundedDegreeCondition b 𝒞 :=
  ⟨h.1.trans hab, fun t => ⟨boundedDegree (h.2.1 t).1 hab, boundedDegree (h.2.1 t).2 hab⟩,
    fun t i c => boundedDegree (h.2.2.1 t i c) hab,
    fun t c l i => quotOfSize (h.2.2.2 t c l i) hab⟩

private theorem valueNonneg_40 (P : Pair) {F : Type} [Field F] [NumberField F]
    (y : Fin (P.M + 1) → F) : 0 ≤ P.heightOneSpectrumValuation y := by
  refine div_nonneg (finsum_nonneg fun v => finsum_nonneg fun _ => Real.log_nonneg ?_)
    (Nat.cast_nonneg _)
  exact_mod_cast Nat.one_le_iff_ne_zero.2 fun h => v.ne_bot (Ideal.absNorm_eq_zero_iff.1 h)

theorem langCondition_10 : LangCondition_11 := by
  intro G G' hGG' hS hV g P T m f 𝒞 hP h𝒞 hf hq F _ _ y hy
  have hG := hGG'.1
  obtain ⟨p, q, hp, hH⟩ := hS g P T f hP hf hq
  have hgg : g ≤ 2 * G g + g := Nat.le_add_left g _
  have hV' := hV (2 * G g + g) P T m 0 (P.n + 1) f 𝒞 p q (boundedDegree_9 hP hgg)
    (boundedDegree_49 h𝒞 hgg) (fun i => boundedDegree (hp i).1 (by omega)) (fun i => (hp i).2)
    F y hy
  have h2 : G g + G g ≤ G^[2] g := hG.add_memInProof (i := 1) le_rfl le_rfl
  have h3 : 2 * G g + g ≤ G^[3] g := by
    rw [two_mul]; exact hG.add_memInProof h2 (hG.bLePow 2 g)
  rcases hH F y hy with hE | hsecImpl
  · exact Or.inl (exceptionalInProof hE (hGG'.le (i := 1) le_rfl (by norm_num)))
  rcases hV' with hE | hHV_54
  · exact Or.inl (exceptionalInProof hE (hGG'.le (hG.powBoundInProof_4 h3) (by norm_num)))
  right
  set d := finrank ℚ F
  set b := g + d
  have hm : m ≤ G^[2] g := hG.up ((h𝒞.1.trans' (by omega)).trans (hG.bLePow 0 g)) (by norm_num)
  have hA : 2 * G g * m ≤ G' g := hGG'.le (hG.mulLeMax (by omega) hm) (by norm_num)
  have hb2 : G g + G g ≤ G^[2] b := h2.trans (hG.powLeSize le_rfl (by omega))
  have hR : G (2 * G g + g + d) ≤ G^[4] b := by
    refine hG.powBoundInProof_4 ?_
    rw [two_mul, add_assoc]; exact hG.add_memInProof hb2 (hG.bLePow 2 b)
  have hB : 2 * G g + 2 * G g * G (2 * G g + g + d) ≤ G' b := by
    have h4 : 2 * G g ≤ G^[4] b := hG.up (i := 2) (by omega) (by norm_num)
    have := hG.add_memInProof (hG.up h4 (by norm_num : 4 ≤ 5)) (hG.mulLeMax h4 hR)
    exact hGG'.le this (by norm_num)
  have hd : (0 : ℝ) < d := Nat.cast_pos.2 finrank_pos
  have hD : (1 : ℝ) ≤ 1 + Real.log |(discr F : ℝ)| :=
    le_add_of_nonneg_right (Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero F)))
  have htc := valueNonneg_40 P y
  have hA' : (2 * G g * m : ℝ) ≤ G' g := by exact_mod_cast hA
  have hB' : (2 * G g + 2 * G g * G (2 * G g + g + d) : ℝ) ≤ G' b := by exact_mod_cast hB
  simp only [atSum, Nat.cast_zero, zero_add] at hHV_54 ⊢
  push_cast at hHV_54 ⊢
  set h := logHeight y / d
  set L := logHeight (fun i => aeval y (p i)) / d
  set R : ℝ := ↑(G (2 * G g + g + d))
  set D := 1 + Real.log |(discr F : ℝ)|
  have h0 : 0 ≤ h := div_nonneg (logHeight_nonneg _) hd.le
  have hAddEqBy_95 : h ≤ G g * (1 + L) := by
    rw [div_le_iff₀ hd]
    calc logHeight y ≤ G g * (d + logHeight fun i => aeval y (p i)) := hsecImpl
      _ = G g * (1 + L) * d := by simp only [L]; field_simp
  have hε : (G g : ℝ) * (1 / (2 * G g + g + 1)) ≤ 1 / 2 := by
    rw [mul_one_div, div_le_iff₀ (by positivity)]; nlinarith [(Nat.cast_nonneg g : (0 : ℝ) ≤ g)]
  have hFInProof : (0 : ℝ) ≤ G g := Nat.cast_nonneg _
  have hR0Impl : (0 : ℝ) ≤ R := Nat.cast_nonneg _
  have hl : h ≤ 2 * G g + 2 * G g * m * P.heightOneSpectrumValuation y + 2 * G g * R * D := by
    nlinarith [mul_le_mul_of_nonneg_left hHV_54 hFInProof, mul_le_mul_of_nonneg_right hε h0]
  nlinarith [mul_le_mul_of_nonneg_right hA' htc,
    mul_le_mul_of_nonneg_right hB' (by linarith : (0 : ℝ) ≤ D),
    mul_nonneg hFInProof (by linarith : (0 : ℝ) ≤ D - 1)]

end Arithmetic.V.EffectiveForm.LangImpl
