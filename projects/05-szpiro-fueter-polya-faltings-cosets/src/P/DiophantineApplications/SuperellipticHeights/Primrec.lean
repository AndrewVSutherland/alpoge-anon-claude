module
public import P.DiophantineApplications.SuperellipticHeights.MaxCondition
public import P.DiophantineApplications.SuperellipticHeights.Corollaries

@[expose] public section

namespace NatMulToCompTheory

open NumberField IsDedekindDomain Module AbcStatement Corollaries Polynomial

def primrecInProof_25 (c : ℕ → ℕ) (d : ℕ) : ℕ := 28 * c d + 20

theorem unfoldLe_14 {c c' : ℕ → ℕ} (h : ∀ d, c d ≤ c' d) (d : ℕ) :
    primrecInProof_25 c d ≤ primrecInProof_25 c' d := by
  unfold primrecInProof_25
  have := h d
  omega

theorem computableInProof_23 {c : ℕ → ℕ} (hc : Computable c) :
    Computable (primrecInProof_25 c) := by
  have h : Primrec fun n : ℕ => 28 * n + 20 :=
    Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 28) Primrec.id) (Primrec.const 20)
  exact h.to_comp.comp hc

variable {F : Type} [Field F] [NumberField F]

private theorem valuationEqOne_32 {v : HeightOneSpectrum (𝓞 F)} {a b e : F}
    (ha : v.valuation F a ≤ 1) (hb : v.valuation F b ≤ 1) (he : v.valuation F e = 1)
    (h : a ^ 2 - b ^ 2 = e) : v.valuation F (a - b) = 1 := by
  have h1 : v.valuation F (a - b) ≤ 1 := Valuation.map_sub_le _ ha hb
  have h2 : v.valuation F (a + b) ≤ 1 := Valuation.map_add_le _ ha hb
  have h3 : v.valuation F (a - b) * v.valuation F (a + b) = 1 := by
    rw [← map_mul, ← he, ← h]; congr 1; ring
  refine le_antisymm h1 ?_
  calc (1 : _) = v.valuation F (a - b) * v.valuation F (a + b) := h3.symm
    _ ≤ v.valuation F (a - b) * 1 := by gcongr
    _ = v.valuation F (a - b) := mul_one _

private theorem valuationEqOne_62 {x : F} (hx : x ≠ 0) {v : HeightOneSpectrum (𝓞 F)}
    (hvImpl : v ∉ heightOneSpectrum x) : v.valuation F x = 1 := by
  by_contra h
  exact hvImpl ((valuationIff_6 hx).mpr h)

theorem castAddCastMul {c : ℕ → ℕ} (hc : MaxCondition_19 c) :
    MaxCondition_27 (primrecInProof_25 c) := by
  classical
  intro d F _ _ hd S e₁ e₂ e₃ x α₁ α₂ α₃ _ _ _ h12 h13 h23 hα₁ hα₂ hα₃ hx₁ hx₂ hx₃
  simp only [primrecInProof_25, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  set c₀ : ℝ := (c d : ℝ) with expLtExp
  have hc₀ : 0 ≤ c₀ := Nat.cast_nonneg _
  have hNeInProof : ∀ {a b e e' : F}, a ^ 2 = x - e → b ^ 2 = x - e' → e ≠ e' → a - b ≠ 0 := by
    intro a b e e' ha hb hee h
    apply hee
    have : a = b := sub_eq_zero.mp h
    have : x - e = x - e' := by rw [← ha, ← hb, this]
    linear_combination -this
  have derivationMatrixGt : α₁ - α₂ ≠ 0 := hNeInProof hx₁ hx₂ h12
  have hWittVectorEqBy : α₁ - α₃ ≠ 0 := hNeInProof hx₁ hx₃ h13
  have hWittVectorEqBy_2 : α₂ - α₃ ≠ 0 := hNeInProof hx₂ hx₃ h23
  have hUnionIdentity_3 : e₁ - e₂ ≠ 0 := sub_ne_zero.mpr h12
  have hSubNeSubNeZero_4 : e₁ - e₃ ≠ 0 := sub_ne_zero.mpr h13
  have hSubNeSubNeZero_3 : e₂ - e₃ ≠ 0 := sub_ne_zero.mpr h23
  set T := S ∪ heightOneSpectrum (e₁ - e₂) ∪ heightOneSpectrum (e₁ - e₃) ∪ heightOneSpectrum (e₂ - e₃) with hTdef
  have hunit : ∀ v ∉ T, v.valuation F (α₁ - α₂) = 1 ∧ v.valuation F (α₁ - α₃) = 1 ∧
      v.valuation F (α₂ - α₃) = 1 := by
    intro v hvImpl
    simp only [hTdef, Finset.mem_union, not_or] at hvImpl
    obtain ⟨⟨⟨hvSImpl, hEquivIdentity_7⟩, hBne⟩, hAddEqLinearCombination⟩ := hvImpl
    refine ⟨?_, ?_, ?_⟩
    · refine valuationEqOne_32 (hα₁ v hvSImpl) (hα₂ v hvSImpl)
        (e := -(e₁ - e₂)) ?_ (by rw [hx₁, hx₂]; ring)
      rw [Valuation.map_neg, valuationEqOne_62 hUnionIdentity_3 hEquivIdentity_7]
    · refine valuationEqOne_32 (hα₁ v hvSImpl) (hα₃ v hvSImpl)
        (e := -(e₁ - e₃)) ?_ (by rw [hx₁, hx₃]; ring)
      rw [Valuation.map_neg, valuationEqOne_62 hSubNeSubNeZero_4 hBne]
    · refine valuationEqOne_32 (hα₂ v hvSImpl) (hα₃ v hvSImpl)
        (e := -(e₂ - e₃)) ?_ (by rw [hx₂, hx₃]; ring)
      rw [Valuation.map_neg, valuationEqOne_62 hSubNeSubNeZero_3 hAddEqLinearCombination]
  have SubDegCondition : (α₁ - α₂) * (α₁ + α₂) = e₂ - e₁ := by linear_combination hx₁ - hx₂
  have matrixFromBlocks : (α₁ - α₃) * (α₁ + α₃) = e₃ - e₁ := by linear_combination hx₁ - hx₃
  set u := (α₁ - α₂) / (α₁ - α₃) with starProjectionInProof
  set w := (α₂ - α₃) / (α₁ - α₃) with algebraMapInProof_188
  have hu : ValuationCondition_11 T u := by
    refine ⟨div_ne_zero derivationMatrixGt hWittVectorEqBy, fun v hvImpl => ?_⟩
    obtain ⟨h1, h2, -⟩ := hunit v hvImpl
    rw [starProjectionInProof, map_div₀, h1, h2, div_one]
  have hw : ValuationCondition_11 T w := by
    refine ⟨div_ne_zero hWittVectorEqBy_2 hWittVectorEqBy, fun v hvImpl => ?_⟩
    obtain ⟨-, h2, h3⟩ := hunit v hvImpl
    rw [algebraMapInProof_188, map_div₀, h3, h2, div_one]
  have huw : 1 * u + 1 * w = 1 := by
    rw [starProjectionInProof, algebraMapInProof_188, one_mul, one_mul, ← add_div, div_eq_one_iff_eq hWittVectorEqBy]; ring
  have hOneNeZeroIdentity_3 := hc d F hd T 1 1 u w one_ne_zero one_ne_zero hu hw huw
  simp only [singleIdentity_7, add_zero] at hOneNeZeroIdentity_3
  have hw' : 1 - u = w := by linear_combination -huw
  have hu0 : u ≠ 0 := hu.1
  have hw0 : w ≠ 0 := hw.1
  have hq1Impl : (e₂ - e₁) / u = (α₁ + α₂) * (α₁ - α₃) := by
    rw [← SubDegCondition, starProjectionInProof]; field_simp
  have htwImpl : (α₁ - α₃) ^ 2 * w = (α₁ - α₃) * (α₂ - α₃) := by
    rw [algebraMapInProof_188]; field_simp
  have hPowEqSub : (α₁ - α₃) ^ 2 = ((e₂ - e₁) / u - (e₃ - e₁)) / (1 - u) := by
    rw [hw', eq_div_iff hw0, htwImpl, hq1Impl, ← matrixFromBlocks]; ring
  have hAddIdentity_118 : α₁ = ((α₁ - α₃) + (e₃ - e₁) / (α₁ - α₃)) / 2 := by
    rw [← matrixFromBlocks]; field_simp; ring
  have hIdealIdentity_14 : x = α₁ ^ 2 + e₁ := by linear_combination -hx₁
  set t := α₁ - α₃ with adicAbvAddLeMax_2
  have L2 : ht (2 : F) = Real.log 2 := by
    have := natAbsBound (F := F) 2
    simp only [Int.cast_ofNat] at this
    rw [this]; norm_num
  have hL0Impl : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hL1Impl : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num); linarith
  have h21 := subLeLog e₂ e₁
  have h31 := subLeLog e₃ e₁
  have hq : ht ((e₂ - e₁) / u - (e₃ - e₁)) ≤ ht (e₂ - e₁) + ht u + ht (e₃ - e₁) + Real.log 2 :=
    (subLeLog _ _).trans (by linarith [logBound_11 (e₂ - e₁) u])
  have hUnitsGt : ht (1 - u) ≤ ht u + Real.log 2 := by
    have := subLeLog (1 : F) u; rw [singleIdentity_7] at this; linarith
  have htsImpl : 2 * ht t ≤ ht (e₂ - e₁) + ht (e₃ - e₁) + 2 * ht u + 2 * Real.log 2 := by
    have h := powEqMul_3 t 2
    rw [hPowEqSub] at h
    have := logBound_11 ((e₂ - e₁) / u - (e₃ - e₁)) (1 - u)
    push_cast at h
    linarith
  have hα : ht α₁ ≤ 2 * ht t + ht (e₃ - e₁) + 2 * Real.log 2 := by
    rw [hAddIdentity_118]
    have a1 := logBound_11 (t + (e₃ - e₁) / t) 2
    have a2 := addLeLog_2 t ((e₃ - e₁) / t)
    have a3 := logBound_11 (e₃ - e₁) t
    linarith
  have hLamIdentity_2 : ht x ≤ 2 * ht α₁ + ht e₁ + Real.log 2 := by
    rw [hIdealIdentity_14]
    have b1Impl := addLeLog_2 (α₁ ^ 2) e₁
    have b2Impl := powEqMul_3 α₁ 2
    push_cast at b2Impl
    linarith
  have hT : logIdeal_2 T ≤ logIdeal_2 S + 2 * ht (e₁ - e₂) + 2 * ht (e₁ - e₃) +
      2 * ht (e₂ - e₃) := by
    have k1Impl := logIdealBound (S ∪ heightOneSpectrum (e₁ - e₂) ∪ heightOneSpectrum (e₁ - e₃))
      (heightOneSpectrum (e₂ - e₃))
    have k2Impl := logIdealBound (S ∪ heightOneSpectrum (e₁ - e₂)) (heightOneSpectrum (e₁ - e₃))
    have k3 := logIdealBound S (heightOneSpectrum (e₁ - e₂))
    have p1 := logIdealLeMul (e₁ - e₂)
    have p2 := logIdealLeMul (e₁ - e₃)
    have p3Impl := logIdealLeMul (e₂ - e₃)
    rw [hTdef]
    linarith
  have hValuationIdentity_11 := subLeLog e₁ e₂
  have hValuation_2 := subLeLog e₁ e₃
  have hMulEqZeroIdentity_2 := subLeLog e₂ e₃
  have hD : 0 ≤ Real.log |(discr F : ℝ)| := by
    apply Real.log_nonneg
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  have n1 := valueNonneg_2 e₁
  have n2Impl := valueNonneg_2 e₂
  have toNNRealSubmodule := valueNonneg_2 e₃
  have boxSubmoduleZMod := logIdealNonneg S
  set X := 1 + ht e₁ + ht e₂ + ht e₃ + Real.log |(discr F : ℝ)| + logIdeal_2 S with hX
  have hT0Impl : 0 ≤ 1 + Real.log |(discr F : ℝ)| + logIdeal_2 T :=
    by linarith [logIdealNonneg T]
  have isometryInProof_8 : 1 + Real.log |(discr F : ℝ)| + logIdeal_2 T ≤ 7 * X := by linarith
  have hu_le : ht u ≤ c₀ * (7 * X) := hOneNeZeroIdentity_3.trans (mul_le_mul_of_nonneg_left isometryInProof_8 hc₀)
  have hX1 : 1 ≤ X := by linarith
  nlinarith

end NatMulToCompTheory
