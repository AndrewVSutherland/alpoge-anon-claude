module
public import P.DiophantineApplications.RationalDistanceHeights.LiftCondition

@[expose] public section

namespace Corollaries.EffectiveNumberFieldBounds

open Arithmetic.V.EffectiveForm

variable {G : ℕ → ℕ} {g i : ℕ} {x y : ℚ}

private theorem monoLeRfl_10 (hG : ValuationCondition G) (hx : NaiveHeightLE (G^[i] g) x) {j : ℕ} (hij : i ≤ j) :
    NaiveHeightLE (G^[j] g) x :=
  hx.mono (hG.powLeSize hij le_rfl)

private theorem monoLeRfl_14 (hG : ValuationCondition G) (hx : NaiveHeightLE (G^[i] g) x)
    (hy : NaiveHeightLE (G^[i] g) y) : NaiveHeightLE (G^[i + 1] g) (x * y) :=
  (hx.mul hy).mono (hG.mulLeMax le_rfl le_rfl)

private theorem corollariesInProof_373 (hG : ValuationCondition G) (hx : NaiveHeightLE (G^[i] g) x) :
    NaiveHeightLE (G^[i + 1] g) (x ^ 2) := by
  rw [sq]
  exact monoLeRfl_14 hG hx hx

private theorem monoLeRfl_11 (hG : ValuationCondition G) (hx : NaiveHeightLE (G^[i] g) x)
    (hy : NaiveHeightLE (G^[i] g) y) : NaiveHeightLE (G^[i + 1] g) (x / y) :=
  (hx.evalLePow hy).mono (hG.mulLeMax le_rfl le_rfl)

private theorem monoAddMem (hG : ValuationCondition G) (hx : NaiveHeightLE (G^[i] g) x)
    (hy : NaiveHeightLE (G^[i] g) y) : NaiveHeightLE (G^[i + 2] g) (x + y) := by
  refine (hx.add hy).mono ?_
  have h := hG.add_memInProof (hG.mulLeMax (i := i) (b := g) (x := G^[i] g) (y := G^[i] g) le_rfl le_rfl)
    (hG.mulLeMax (i := i) (b := g) (x := G^[i] g) (y := G^[i] g) le_rfl le_rfl)
  rw [mul_assoc, two_mul]
  exact h

private theorem subEqAddNeg_6 (hG : ValuationCondition G) (hx : NaiveHeightLE (G^[i] g) x)
    (hy : NaiveHeightLE (G^[i] g) y) : NaiveHeightLE (G^[i + 2] g) (x - y) := by
  rw [sub_eq_add_neg]
  exact monoAddMem hG hx hy.existsCharZeroIsAlgClosed

private theorem natCastMono_2 (hG : ValuationCondition G) {n : ℕ} (hn : n ≤ 999) :
    NaiveHeightLE (G^[2] g) n :=
  (NaiveHeightLE.natCast n).mono ((by omega : n + 1 ≤ 1000).trans (hG.powBoundInProof_7 g))

private theorem integrableOnEqIoi (p q : ℂ) : dist p q ^ 2 = (p.re - q.re) ^ 2 + (p.im - q.im) ^ 2 := by
  rw [Complex.dist_eq, Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
  ring

private theorem distIdentity_158 (u₀ u₁ z o : ℂ) :
    (2 * dist u₀ u₁ ^ 2 * (dist z u₀ ^ 2 + dist o u₀ ^ 2 - dist z o ^ 2) -
        (dist z u₀ ^ 2 + dist u₀ u₁ ^ 2 - dist z u₁ ^ 2) *
          (dist o u₀ ^ 2 + dist u₀ u₁ ^ 2 - dist o u₁ ^ 2)) ^ 2 =
      (4 * dist z u₀ ^ 2 * dist u₀ u₁ ^ 2 - (dist z u₀ ^ 2 + dist u₀ u₁ ^ 2 - dist z u₁ ^ 2) ^ 2) *
        (4 * dist o u₀ ^ 2 * dist u₀ u₁ ^ 2 -
          (dist o u₀ ^ 2 + dist u₀ u₁ ^ 2 - dist o u₁ ^ 2) ^ 2) := by
  simp only [integrableOnEqIoi]
  ring

theorem hGGDistEqZero : LiftCondition_142 := by
  rintro G G' hGG' g u₀ u₁ z o hNeInProof ⟨e, he, hde⟩ ⟨a, ha, hda⟩ ⟨c, hc, hdc⟩ ⟨b, hb, hdb⟩
    ⟨d, hd, hdd⟩ ⟨t, hdt⟩
  have hG := hGG'.1
  have he0 : e ≠ 0 := by
    rintro rfl
    exact hNeInProof (dist_eq_zero.1 (by exact_mod_cast hde))
  set A := a ^ 2 + e ^ 2 - c ^ 2 with hA
  set B := b ^ 2 + e ^ 2 - d ^ 2 with hB
  set P := (4 * a ^ 2 * e ^ 2 - A ^ 2) * (4 * b ^ 2 * e ^ 2 - B ^ 2) with hP
  set Q := 2 * e ^ 2 * (a ^ 2 + b ^ 2 - t ^ 2) - A * B with hQ
  have hQP : Q ^ 2 = P := by
    have h := distIdentity_158 u₀ u₁ z o
    rw [hde, hda, hdc, hdb, hdd, hdt] at h
    exact_mod_cast h
  have ht : t ^ 2 = a ^ 2 + b ^ 2 - (A * B + Q) / (2 * e ^ 2) := by
    rw [hQ]
    field_simp
    ring
  have hsq {x : ℚ} (hx : NaiveHeightLE g x) : NaiveHeightLE (G^[1] g) (x ^ 2) :=
    corollariesInProof_373 (i := 0) hG hx
  have hMap_10 : NaiveHeightLE (G^[5] g) A :=
    subEqAddNeg_6 hG (monoAddMem hG (hsq ha) (hsq he))
      (monoLeRfl_10 hG (hsq hc) (by norm_num))
  have hMap_12 : NaiveHeightLE (G^[5] g) B :=
    subEqAddNeg_6 hG (monoAddMem hG (hsq hb) (hsq he))
      (monoLeRfl_10 hG (hsq hd) (by norm_num))
  have h4 : NaiveHeightLE (G^[5] g) 4 :=
    monoLeRfl_10 hG (natCastMono_2 (n := 4) hG (by norm_num)) (by norm_num)
  have hfac {x X : ℚ} (hx : NaiveHeightLE g x) (hX : NaiveHeightLE (G^[5] g) X) :
      NaiveHeightLE (G^[8] g) (4 * x ^ 2 * e ^ 2 - X ^ 2) := by
    rw [mul_assoc]
    exact subEqAddNeg_6 hG (monoLeRfl_14 hG h4
      (monoLeRfl_10 hG (monoLeRfl_14 hG (hsq hx) (hsq he)) (by norm_num))) (corollariesInProof_373 hG hX)
  have hPowEqBy_38 : NaiveHeightLE (G^[9] g) Q := by
    refine NaiveHeightLE.heightIffHeight ?_
    rw [hQP, hP]
    exact monoLeRfl_14 hG (hfac ha hMap_10) (hfac hb hMap_12)
  have hnum : NaiveHeightLE (G^[11] g) (A * B + Q) :=
    monoAddMem hG (monoLeRfl_10 hG (monoLeRfl_14 hG hMap_10 hMap_12) (by norm_num)) hPowEqBy_38
  have hden : NaiveHeightLE (G^[11] g) (2 * e ^ 2) := by
    refine monoLeRfl_10 hG (monoLeRfl_14 hG (natCastMono_2 (n := 2) hG (by norm_num))
      (monoLeRfl_10 hG (hsq he) (by norm_num))) (by norm_num)
  have hPowEqOneLePow_32 : NaiveHeightLE (G^[14] g) t := by
    refine NaiveHeightLE.heightIffHeight ?_
    rw [ht]
    exact subEqAddNeg_6 hG (monoLeRfl_10 hG (monoAddMem hG (hsq ha) (hsq hb)) (by norm_num))
      (monoLeRfl_11 hG hnum hden)
  exact ⟨t, hPowEqOneLePow_32.mono (hGG'.le le_rfl (by norm_num)), hdt⟩

end Corollaries.EffectiveNumberFieldBounds
