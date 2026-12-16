module
public import P.SmallPlaneModels.SectionLatticeNorms.MulLePow

@[expose] public section

noncomputable section

open Arithmetic.V.EffectiveForm

namespace Arithmetic.CurveReduction.MatrixPosDefCondition_2

private lemma powBoundInProof_1539 (t e : ℕ) {x : ℝ} (hx : 1 ≤ x) :
    ((t : ℝ) * x) ^ e ≤ ((t ^ e + e : ℕ) : ℝ) * x ^ (t ^ e + e) := by
  rw [mul_pow]
  gcongr
  · push_cast
    linarith [show (0 : ℝ) ≤ e from e.cast_nonneg]
  · omega

private lemma powBoundInProof_1764 {n x y : ℝ} {k a : ℕ} (hn : n ≤ y) (hx : 0 ≤ x) (hxy : x ≤ y)
    (hy : 1 ≤ y) (hka : k < a) : n * x ^ k ≤ y ^ a :=
  calc n * x ^ k ≤ y * y ^ k := by gcongr
    _ = y ^ (k + 1) := by ring
    _ ≤ y ^ a := pow_le_pow_right₀ hy hka

private def subgroupEquivMvPolynomial (d hCardLeR_2 c' : ℕ) : ℕ :=
  d + 2 * (hCardLeR_2 + c' + 1) + (hCardLeR_2 + c' + 1 + 1) * (d + 1) + 3

private def arithmeticInProof_113 (d m hCardLeR_2 c' : ℕ) : ℕ :=
  (10 + hCardLeR_2 + c' + m) ^ subgroupEquivMvPolynomial d hCardLeR_2 c' + subgroupEquivMvPolynomial d hCardLeR_2 c'

private lemma powBoundInProof_1732 {d m hCardLeR_2 c' D : ℕ} {κ C' : ℝ} (hD : 1 ≤ D) (hOneStrictBound_3 : 1 ≤ κ)
    (hκ : κ ≤ hCardLeR_2 * (D : ℝ) ^ hCardLeR_2) (hcomapImpl : 1 ≤ C') (hC : C' ≤ c' * (D : ℝ) ^ c') :
    (2 ^ d * D : ℝ) * (1 + m * C' * ((2 + 8 * (⌈8 * κ⌉₊ ^ d : ℕ) * κ) * C')) ≤
        (arithmeticInProof_113 d m hCardLeR_2 c' : ℕ) * (D : ℝ) ^ arithmeticInProof_113 d m hCardLeR_2 c' ∧
      (2 ^ d * D : ℝ) * (c' * (D : ℝ) ^ c') ≤
        (arithmeticInProof_113 d m hCardLeR_2 c' : ℕ) * (D : ℝ) ^ arithmeticInProof_113 d m hCardLeR_2 c' := by
  set a := hCardLeR_2 + c' + 1
  set b := (a + 1) * (d + 1)
  set e := d + 2 * a + b + 3 with he
  set t := 10 + hCardLeR_2 + c' + m
  have hc : arithmeticInProof_113 d m hCardLeR_2 c' = t ^ e + e := rfl
  rw [hc]
  set x : ℝ := (D : ℝ)
  have hx : 1 ≤ x := Nat.one_le_cast.mpr hD
  set y : ℝ := t * x
  have ht : (10 + hCardLeR_2 + c' + m : ℝ) ≤ y := by
    have : ((10 + hCardLeR_2 + c' + m : ℕ) : ℝ) * 1 ≤ t * x := by gcongr
    push_cast at this
    linarith
  have hPowBound_83 : (hCardLeR_2 : ℝ) ≤ y := by linarith [(c' : ℕ).cast_nonneg (α := ℝ), m.cast_nonneg (α := ℝ)]
  have hc' : (c' : ℝ) ≤ y := by linarith [hCardLeR_2.cast_nonneg (α := ℝ), m.cast_nonneg (α := ℝ)]
  have hm : (m : ℝ) ≤ y := by linarith [hCardLeR_2.cast_nonneg (α := ℝ), c'.cast_nonneg (α := ℝ)]
  have hLeTransIdentity_50 : 10 ≤ y := by linarith [hCardLeR_2.cast_nonneg (α := ℝ), c'.cast_nonneg (α := ℝ)]
  have hy : 1 ≤ y := by linarith
  have hxy : x ≤ y := by
    have : 1 * x ≤ t * x := by gcongr; push_cast [t]; linarith
    linarith
  have hPowEqPowBound_7 : κ ≤ y ^ a := hκ.trans (powBoundInProof_1764 hPowBound_83 (by linarith) hxy hy (by omega))
  have hboundInProof : C' ≤ y ^ a := hC.trans (powBoundInProof_1764 hc' (by linarith) hxy hy (by omega))
  set Q : ℕ := ⌈8 * κ⌉₊ ^ d
  have hQ1Impl : (1 : ℝ) ≤ Q := by
    have : 0 < ⌈8 * κ⌉₊ := Nat.lt_ceil.mpr (by push_cast; linarith)
    exact_mod_cast Nat.one_le_pow _ _ this
  have complexInProof_11 : (Q : ℝ) ≤ y ^ ((a + 1) * d) := by
    have hceil : (⌈8 * κ⌉₊ : ℝ) ≤ y ^ (a + 1) :=
      calc (⌈8 * κ⌉₊ : ℝ) ≤ 9 * κ := by linarith [Nat.ceil_lt_add_one (by linarith : 0 ≤ 8 * κ)]
        _ ≤ y * y ^ a := by gcongr; linarith
        _ = y ^ (a + 1) := by ring
    rw [pow_mul]
    push_cast [Q]
    gcongr
  have hW : 2 + 8 * Q * κ ≤ y ^ b :=
    calc 2 + 8 * Q * κ ≤ 10 * Q * κ := by nlinarith
      _ ≤ y * y ^ ((a + 1) * d) * y ^ a := by gcongr
      _ = y ^ b := by ring
  have h2 : (2 : ℝ) ^ d * x ≤ y ^ (d + 1) :=
    calc (2 : ℝ) ^ d * x ≤ y ^ d * y := by gcongr; linarith
      _ = y ^ (d + 1) := by ring
  have hy1 : ∀ k : ℕ, (1 : ℝ) ≤ y ^ k := fun k => one_le_pow₀ hy
  have hC0Impl : 0 ≤ C' := by linarith
  have hPolynomialGtAlgebraMap : 0 ≤ 2 + 8 * (Q : ℝ) * κ := by positivity
  have hfinalImpl := powBoundInProof_1539 t e hx
  constructor
  · calc (2 : ℝ) ^ d * x * (1 + m * C' * ((2 + 8 * Q * κ) * C'))
        ≤ y ^ (d + 1) * (y ^ (2 * a + b + 1) + y ^ (2 * a + b + 1)) := by
          gcongr
          · exact hy1 _
          · calc (m : ℝ) * C' * ((2 + 8 * Q * κ) * C') ≤ y * y ^ a * (y ^ b * y ^ a) := by gcongr
              _ = y ^ (2 * a + b + 1) := by ring
      _ ≤ y ^ (d + 1) * (y * y ^ (2 * a + b + 1)) := by rw [← two_mul]; gcongr; linarith
      _ = y ^ e := by ring
      _ ≤ _ := hfinalImpl
  · calc (2 : ℝ) ^ d * x * (c' * x ^ c') ≤ y ^ (d + 1) * y ^ a := by
          gcongr
          exact powBoundInProof_1764 hc' (by linarith) hxy hy (by omega)
      _ = y ^ (d + 1 + a) := by ring
      _ ≤ y ^ e := pow_le_pow_right₀ hy (by omega)
      _ ≤ _ := hfinalImpl

private lemma powBoundInProof_1963 {G : ℕ → ℕ} (hG : ValuationCondition G) {i b d m hCardLeR_2 c' : ℕ} (hd : d ≤ G^[i] b)
    (hm : m ≤ G^[i] b) (hPowBound_83 : hCardLeR_2 ≤ G^[i] b) (hc' : c' ≤ G^[i] b) : arithmeticInProof_113 d m hCardLeR_2 c' ≤ G^[i + 12] b := by
  have h1 : hCardLeR_2 + c' ≤ G^[i + 1] b := hG.add_memInProof hPowBound_83 hc'
  have ha : hCardLeR_2 + c' + 1 ≤ G^[i + 2] b := hG.succLeCastSucc h1
  have ha1Impl : hCardLeR_2 + c' + 1 + 1 ≤ G^[i + 3] b := hG.succLeCastSucc ha
  have hd1Impl : d + 1 ≤ G^[i + 3] b := hG.up (hG.succLeCastSucc hd) (by omega)
  have hb : (hCardLeR_2 + c' + 1 + 1) * (d + 1) ≤ G^[i + 4] b := hG.mulLeMax ha1Impl hd1Impl
  have h2aImpl : 2 * (hCardLeR_2 + c' + 1) ≤ G^[i + 3] b := hG.mulLeMax (hG.subalgebraBound (by norm_num)) ha
  have hda : d + 2 * (hCardLeR_2 + c' + 1) ≤ G^[i + 4] b := hG.add_memInProof (hG.up hd (by omega)) h2aImpl
  have hDistEqBy_15 : d + 2 * (hCardLeR_2 + c' + 1) + (hCardLeR_2 + c' + 1 + 1) * (d + 1) ≤ G^[i + 5] b := hG.add_memInProof hda hb
  have he : subgroupEquivMvPolynomial d hCardLeR_2 c' ≤ G^[i + 6] b :=
    hG.add_memInProof hDistEqBy_15 (hG.subalgebraBound (i := i + 3) (by norm_num))
  have ht1Impl : 10 + hCardLeR_2 ≤ G^[i + 3] b := hG.add_memInProof (hG.subalgebraBound (by norm_num)) (hG.up hPowBound_83 (by omega))
  have ht2Impl : 10 + hCardLeR_2 + c' ≤ G^[i + 4] b := hG.add_memInProof ht1Impl (hG.up hc' (by omega))
  have ht : 10 + hCardLeR_2 + c' + m ≤ G^[i + 5] b := hG.add_memInProof ht2Impl (hG.up hm (by omega))
  have hp : (10 + hCardLeR_2 + c' + m) ^ subgroupEquivMvPolynomial d hCardLeR_2 c' ≤ G^[i + 7] b := hG.derivIdealSheafIterate_pow_le (hG.up ht (by omega)) he
  exact hG.up (hG.add_memInProof hp (hG.up he (by omega))) (by omega)

theorem powBoundInProof_863 {G : ℕ → ℕ} (hG : ValuationCondition G) {i b d m hCardLeR_2 c' D : ℕ} {κ C' : ℝ} (hd : d ≤ G^[i] b)
    (hm : m ≤ G^[i] b) (hPowBound_83 : hCardLeR_2 ≤ G^[i] b) (hc' : c' ≤ G^[i] b) (hD : 1 ≤ D) (hκ₁ : 1 ≤ κ)
    (hκ : κ ≤ hCardLeR_2 * (D : ℝ) ^ hCardLeR_2) (hC₁ : 1 ≤ C') (hC : C' ≤ c' * (D : ℝ) ^ c') :
    (2 ^ d * D : ℝ) * (1 + m * C' * ((2 + 8 * (⌈8 * κ⌉₊ ^ d : ℕ) * κ) * C')) ≤
        (G^[i + 12] b : ℕ) * (D : ℝ) ^ G^[i + 12] b ∧
      (2 ^ d * D : ℝ) * (c' * (D : ℝ) ^ c') ≤ (G^[i + 12] b : ℕ) * (D : ℝ) ^ G^[i + 12] b := by
  obtain ⟨h₁, h₂⟩ := powBoundInProof_1732 hD hκ₁ hκ hC₁ hC
  have hc := powBoundInProof_1963 hG hd hm hPowBound_83 hc'
  have hD1 : (1 : ℝ) ≤ D := Nat.one_le_cast.mpr hD
  have hmono : ((arithmeticInProof_113 d m hCardLeR_2 c' : ℕ) : ℝ) * (D : ℝ) ^ arithmeticInProof_113 d m hCardLeR_2 c' ≤
      (G^[i + 12] b : ℕ) * (D : ℝ) ^ G^[i + 12] b := by
    gcongr
  exact ⟨h₁.trans hmono, h₂.trans hmono⟩

end Arithmetic.CurveReduction.MatrixPosDefCondition_2
