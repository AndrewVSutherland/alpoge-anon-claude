import P.DiophantineApplications.PlaneOcticHeights.ExpInjWithZero
import P.DiophantineApplications.PlaneOcticHeights.ArithmeticCondition

noncomputable section

namespace Arithmetic.PlaneOctic

open NumberField IsDedekindDomain Height Module Arithmetic.LevelSeven Arithmetic.LevelSeven.Field Arithmetic.PadicValuationGraphs Arithmetic.TwoAdicEighthPowers

namespace birationalInProof_15

theorem sMemEval {K : Type} [Field K] [CharZero K] (F : Subfield K) (x y : K)
    (hP : y ^ 2 = x ^ 3 + x + 2) (h0 : (x ^ 2 + 3 - 2 * y) ^ 2 ∈ F)
    (h1 : (x ^ 2 + 3 + 2 * y) ^ 2 ∈ F) (h2 : -2 * (x + 1) ^ 4 ∈ F) (ht : x + 1 ≠ 0)
    (hq : x ^ 2 + 3 ≠ 0) (hA : (x + 1) ^ 2 + 4 ≠ 0) (hB : (x + 1) ^ 4 + 16 ≠ 0)
    (hL1Impl : (x - 1) ^ 4 + 8 * (x + 1) ^ 2 ≠ 0)
    (hL2 : (x - 1) ^ 4 + 8 * (x + 1) * (x - 1) ^ 2 + 32 * (x + 1) ^ 2 ≠ 0)
    (hL3 : (x - 1) ^ 4 + 2 * (x + 1) * (x - 1) ^ 2 + 2 * (x + 1) ^ 2 ≠ 0) :
    x ∈ F ∧ y ∈ F := by
  have hQ : ∀ q : ℚ, (q : K) ∈ F := fun q => SubfieldClass.ratCast_mem F q
  have c2 : (2 : K) ∈ F := by exact_mod_cast hQ 2
  have ofNatCond : (4 : K) ∈ F := by exact_mod_cast hQ 4
  have htFinrankBound : (8 : K) ∈ F := by exact_mod_cast hQ 8
  have hCardEqCardUnionLe : (16 : K) ∈ F := by exact_mod_cast hQ 16
  have hw : (x + 1) ^ 4 ∈ F := by
    have e : (x + 1) ^ 4 = -(-2 * (x + 1) ^ 4) / 2 := by ring
    rw [e]; exact F.div_mem (F.neg_mem h2) c2
  have iooCarrier_4 : (x ^ 2 + 3) * y ∈ F := by
    have e : (x ^ 2 + 3) * y = ((x ^ 2 + 3 + 2 * y) ^ 2 - (x ^ 2 + 3 - 2 * y) ^ 2) / 8 := by ring
    rw [e]; exact F.div_mem (F.sub_mem h1 h0) htFinrankBound
  have hm : (x ^ 2 + 3 - 2 * y) ^ 2 * (x ^ 2 + 3 + 2 * y) ^ 2 = (x - 1) ^ 8 := by
    linear_combination (-4 * (2 * (x ^ 2 + 3) ^ 2 - 4 * y ^ 2 - 4 * (x ^ 3 + x + 2))) * hP
  have hz2 : ((x ^ 2 + 3) * y) ^ 2 = (x ^ 2 + 3) ^ 2 * (x ^ 3 + x + 2) := by
    linear_combination (x ^ 2 + 3) ^ 2 * hP
  obtain ⟨W, hW⟩ : ∃ W : K, W = -(x - 1) ^ 2 / (2 * (x + 1)) := ⟨_, rfl⟩
  have hr : (x ^ 2 + 3 - 2 * y) ^ 2 * (x ^ 2 + 3 + 2 * y) ^ 2 / (16 * (x + 1) ^ 4) = W ^ 4 := by
    rw [hm, hW]; field_simp; ring
  have hc : 1 - ((x ^ 2 + 3) * y) ^ 2 / (4 * (x + 1) ^ 4) = 2 * W ^ 3 - 5 * W ^ 2 + 4 * W := by
    rw [hz2, hW]; field_simp; ring
  have primeFactorsInProof_7 : equivIdentityAlgebraMap.Lw W ≠ 0 := by
    have e : equivIdentityAlgebraMap.Lw W = ((x - 1) ^ 4 + 8 * (x + 1) ^ 2) *
        ((x - 1) ^ 4 + 8 * (x + 1) * (x - 1) ^ 2 + 32 * (x + 1) ^ 2) *
        ((x - 1) ^ 4 + 2 * (x + 1) * (x - 1) ^ 2 + 2 * (x + 1) ^ 2) / (32 * (x + 1) ^ 6) := by
      unfold equivIdentityAlgebraMap.Lw; rw [hW]; field_simp; ring
    rw [e]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero hL1Impl hL2) hL3)
      (mul_ne_zero (by norm_num) (pow_ne_zero _ ht))
  have hGt_12 : (x ^ 2 + 3 - 2 * y) ^ 2 * (x ^ 2 + 3 + 2 * y) ^ 2 / (16 * (x + 1) ^ 4) ∈ F :=
    F.div_mem (F.mul_mem h0 h1) (F.mul_mem hCardEqCardUnionLe hw)
  have hcF : 1 - ((x ^ 2 + 3) * y) ^ 2 / (4 * (x + 1) ^ 4) ∈ F :=
    F.sub_mem F.one_mem (F.div_mem (F.pow_mem iooCarrier_4 2) (F.mul_mem ofNatCond hw))
  have hOverEqArithmetic : W ∈ F := by
    rw [equivIdentityAlgebraMap.wEqPow_2 W _ _ hr hc primeFactorsInProof_7]
    generalize (x ^ 2 + 3 - 2 * y) ^ 2 * (x ^ 2 + 3 + 2 * y) ^ 2 / (16 * (x + 1) ^ 4) = r at hGt_12
    generalize 1 - ((x ^ 2 + 3) * y) ^ 2 / (4 * (x + 1) ^ 4) = c at hcF
    have ofNatCond_2 : (5 : K) ∈ F := by exact_mod_cast hQ 5
    have hDivMem_2 : (45 : K) ∈ F := by exact_mod_cast hQ 45
    have hMulBoundIdentity_3 : (40 : K) ∈ F := by exact_mod_cast hQ 40
    have hDimEqAdd_2 : (34 : K) ∈ F := by exact_mod_cast hQ 34
    have hDivMem : (64 : K) ∈ F := by exact_mod_cast hQ 64
    refine F.div_mem (F.neg_mem ?_) ?_
    · exact F.sub_mem (F.sub_mem (F.sub_mem (F.mul_mem ofNatCond_2 (F.pow_mem hcF 2))
        (F.mul_mem (F.mul_mem ofNatCond hcF) hGt_12)) (F.mul_mem hCardEqCardUnionLe hcF)) (F.mul_mem hDivMem_2 hGt_12)
    · exact F.add_mem (F.add_mem (F.sub_mem (F.mul_mem c2 (F.pow_mem hcF 2))
        (F.mul_mem hMulBoundIdentity_3 hcF)) (F.mul_mem hDimEqAdd_2 hGt_12)) hDivMem
  obtain ⟨a, ha⟩ : ∃ a : K, a = 4 - 2 * W := ⟨_, rfl⟩
  have haF : a ∈ F := by rw [ha]; exact F.sub_mem ofNatCond (F.mul_mem c2 hOverEqArithmetic)
  have ha' : a = ((x + 1) ^ 2 + 4) / (x + 1) := by rw [ha, hW]; field_simp; ring
  have hNeInProof : a ^ 3 - 8 * a ≠ 0 := by
    have e : a ^ 3 - 8 * a = ((x + 1) ^ 2 + 4) * ((x + 1) ^ 4 + 16) / (x + 1) ^ 3 := by
      rw [ha']; field_simp; ring
    rw [e]; exact div_ne_zero (mul_ne_zero hA hB) (pow_ne_zero _ ht)
  have hX : x + 1 = ((x + 1) ^ 4 + 4 * (a ^ 2 - 4)) / (a ^ 3 - 8 * a) := by
    rw [eq_div_iff hNeInProof, ha']; field_simp; ring
  have hxF : x ∈ F := by
    have e : x = ((x + 1) ^ 4 + 4 * (a ^ 2 - 4)) / (a ^ 3 - 8 * a) - 1 := by
      rw [← hX]; ring
    rw [e]
    refine F.sub_mem (F.div_mem (F.add_mem hw (F.mul_mem ofNatCond (F.sub_mem (F.pow_mem haF 2) ofNatCond))) ?_)
      F.one_mem
    exact F.sub_mem (F.pow_mem haF 3) (F.mul_mem htFinrankBound haF)
  refine ⟨hxF, ?_⟩
  have e : y = (x ^ 2 + 3) * y / (x ^ 2 + 3) := by field_simp
  rw [e]
  have c3Impl : (3 : K) ∈ F := by exact_mod_cast hQ 3
  exact F.div_mem iooCarrier_4 (F.add_mem (F.pow_mem hxF 2) c3Impl)

def d : Polynomial ℚ :=
  (Polynomial.X + 1) * (Polynomial.X ^ 2 + 3) * ((Polynomial.X + 1) ^ 2 + 4) *
    ((Polynomial.X + 1) ^ 4 + 16) * ((Polynomial.X - 1) ^ 4 + 8 * (Polynomial.X + 1) ^ 2) *
    ((Polynomial.X - 1) ^ 4 + 8 * (Polynomial.X + 1) * (Polynomial.X - 1) ^ 2 +
      32 * (Polynomial.X + 1) ^ 2) *
    ((Polynomial.X - 1) ^ 4 + 2 * (Polynomial.X + 1) * (Polynomial.X - 1) ^ 2 +
      2 * (Polynomial.X + 1) ^ 2)

end birationalInProof_15

theorem birationalInProof_15 : OcticParamBirational := by
  refine ⟨birationalInProof_15.d, ?_, ?_⟩
  · intro h
    have := congrArg (Polynomial.eval 0) h
    norm_num [birationalInProof_15.d] at this
  · rintro K _ _ F ⟨x, y⟩ hP hd hF
    simp only [birationalInProof_15.d, map_mul, map_add, map_sub, map_pow, Polynomial.aeval_X,
      map_ofNat, map_one] at hd
    simp only [mul_ne_zero_iff] at hd
    obtain ⟨⟨⟨⟨⟨⟨ht, hq⟩, hA⟩, hB⟩, hL1Impl⟩, hL2⟩, hL3⟩ := hd
    have h0 := hF 0
    have h1 := hF 1
    have h2 := hF 2
    simp only [octicParam, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      Matrix.cons_val_two, Matrix.tail_cons] at h0 h1 h2
    exact birationalInProof_15.sMemEval F x y hP h0 h1 h2 ht hq hA hB hL1Impl hL2 hL3

end Arithmetic.PlaneOctic
