import P.TranscendenceValuations.ProjectiveLineMaps.HcoordEach

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace ProjectiveLineDynamics.mvPolynomialInProof_2
open Polynomial NumberField Finset Module Height
open Polynomial.Bivariate (swap)
open scoped Classical

namespace Pt
variable {K : Type} [Field K]

theorem valueNeZero_10 (x : Option K) : homogeneousCoords x ≠ 0 := by
  cases x with
  | none => exact fun h => one_ne_zero (congrFun h 0)
  | some a => exact fun h => one_ne_zero (congrFun h 1)

theorem sizeEqX (x : Option K) : abelianVarietyGrpProper (homogeneousCoords x) = x := by cases x <;> simp [abelianVarietyGrpProper, homogeneousCoords]

theorem mulDivMulLeftEq_2 {c : K} (hc : c ≠ 0) (v : Fin 2 → K) : abelianVarietyGrpProper (c • v) = abelianVarietyGrpProper v := by
  simp [abelianVarietyGrpProper, hc, mul_div_mul_left]

theorem existsAlgebraMapRange {v : Fin 2 → K} (hvImpl : v ≠ 0) : ∃ c : K, c ≠ 0 ∧ homogeneousCoords (abelianVarietyGrpProper v) = c • v := by
  by_cases h : v 1 = 0
  · have h0 : v 0 ≠ 0 := fun h0 => hvImpl (funext fun i => by fin_cases i <;> simp [h, h0])
    exact ⟨(v 0)⁻¹, inv_ne_zero h0, funext fun i => by fin_cases i <;> simp [abelianVarietyGrpProper, homogeneousCoords, h, h0]⟩
  · exact ⟨(v 1)⁻¹, inv_ne_zero h, funext fun i => by fin_cases i <;> simp [abelianVarietyGrpProper, homogeneousCoords, h, div_eq_inv_mul]⟩

theorem equivEqZero (u : GL (Fin 2) K) (v : Fin 2 → K) : (u⁻¹).1.mulVec (u.1.mulVec v) = v := by
  rw [Matrix.mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mulVec]

theorem mulVecDistinct (u : GL (Fin 2) K) {v : Fin 2 → K} (hvImpl : v ≠ 0) : u.1.mulVec v ≠ 0 := fun h =>
  hvImpl (by rw [← equivEqZero u v, h, Matrix.mulVec_zero])

def valuationStrictBound (u : GL (Fin 2) K) (x : Option K) : Option K := abelianVarietyGrpProper (u.1.mulVec (homogeneousCoords x))

theorem mulVecIdentity_2 (u : GL (Fin 2) K) {v : Fin 2 → K} (hvImpl : v ≠ 0) : valuationStrictBound u (abelianVarietyGrpProper v) = abelianVarietyGrpProper (u.1.mulVec v) := by
  obtain ⟨c, hc, h⟩ := existsAlgebraMapRange hvImpl
  rw [valuationStrictBound, h, Matrix.mulVec_smul, mulDivMulLeftEq_2 hc]

theorem injectiveInProof_81 (u : GL (Fin 2) K) : Function.Injective (valuationStrictBound u) :=
  Function.LeftInverse.injective (g := valuationStrictBound u⁻¹) fun x => by
    rw [valuationStrictBound.eq_1 u, mulVecIdentity_2 _ (mulVecDistinct u (valueNeZero_10 x)), equivEqZero, sizeEqX]

end Pt

theorem mvPolynomialIInfNonnegMap : M3Impl → NumberFieldValuationCondition → NumberFieldFinrankCondition_80 := by
  intro maxLeMaxRightMap modelInProof de hde K _ _ f T
  obtain ⟨C, -, maxLeMaxRightMap⟩ := maxLeMaxRightMap de hde
  have i0 : 0 ≤ ⨅ u : GL (Fin 2) K, formsHeight de (conjugateForms u f.F f.G) := Real.iInf_nonneg fun _ => logHeight_nonneg _
  obtain ⟨u, hu⟩ := exists_lt_of_ciInf_lt (lt_add_one (⨅ u : GL (Fin 2) K, formsHeight de (conjugateForms u f.F f.G)))
  obtain ⟨g, h₁, h₂, h₃⟩ := modelInProof de hde K f u
  have d1 : (1 : ℝ) ≤ finrank ℚ K := by exact_mod_cast finrank_pos
  refine ⟨le_add_of_nonneg_right i0, g, T.image (Pt.valuationStrictBound u), h₂, ?_, card_image_of_injective _ (Pt.injectiveInProof_81 u),
    fun x' hx' => ?_⟩
  · rw [h₁, h₂, size]; linarith
  · obtain ⟨x, hx, rfl⟩ := mem_image.1 hx'
    refine ⟨x, hx, ?_⟩
    rw [sizeIdentity_5, sizeIdentity_5, Pt.valuationStrictBound, (maxLeMaxRightMap K g _ (Pt.mulVecDistinct u (Pt.valueNeZero_10 x))).2.2.2.2.2,
      (h₃ _).2 (Pt.valueNeZero_10 x)]

theorem pairEqBase : hcoordEach := by
  intro K L _ _ σ σ' a b c e X hX hNeInProof h
  obtain ⟨p, hp, q, hq, r, hr, natDegreeEqEval, pr, matrixInProof_4⟩ := two_lt_card.1 hX
  have d : (!![q - r, -p * (q - r); q - p, -r * (q - p)] : Matrix (Fin 2) (Fin 2) K).det ≠ 0 := by
    rw [Matrix.det_fin_two_of, show (q - r) * (-r * (q - p)) - -p * (q - r) * (q - p) = (q - r) * (q - p) * (p - r) by
      ring]
    exact mul_ne_zero (mul_ne_zero (sub_ne_zero.2 matrixInProof_4) (sub_ne_zero.2 natDegreeEqEval.symm)) (sub_ne_zero.2 pr)
  refine ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero _ d, fun x hx t ht => ?_⟩
  have v0 : (Matrix.GeneralLinearGroup.mkOfDetNeZero _ d).1.mulVec ![x, 1] 0 = (x - p) * (q - r) := by
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
  have v1 : (Matrix.GeneralLinearGroup.mkOfDetNeZero _ d).1.mulVec ![x, 1] 1 = (x - r) * (q - p) := by
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
  rw [abelianVarietyGrpProper, v0, v1] at ht
  split_ifs at ht with h0
  obtain rfl := Option.some.inj ht
  have z : (!![σ x * σ' x, σ x, σ' x, 1; σ p * σ' p, σ p, σ' p, 1; σ q * σ' q, σ q, σ' q, 1; σ r * σ' r, σ r, σ' r, 1] :
      Matrix (Fin 4) (Fin 4) L).det = 0 := by
    refine Matrix.exists_mulVec_eq_zero_iff.1 ⟨![a, b, c, e], fun h0 => hNeInProof
      ⟨congrFun h0 0, congrFun h0 1, congrFun h0 2, congrFun h0 3⟩, funext fun i => ?_⟩
    fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four]
    · linear_combination h x hx
    · linear_combination h p hp
    · linear_combination h q hq
    · linear_combination h r hr
  rw [map_div₀, map_div₀, div_eq_div_iff ((_root_.map_ne_zero σ).2 h0) ((_root_.map_ne_zero σ').2 h0)]
  simp only [map_mul, map_sub]
  simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove] at z
  first | linear_combination z | linear_combination -z

theorem f3Impl : MvPolynomialCondition_2 → ContainsSpecialLinearNumberField_3 → NumberFieldAlgebraicNumbersCondition_14 → NumberFieldFinrankCondition_80 → ∀ de, ContainsSpecialLinearNumberField de := by
  intro modelInProof_4 powBoundCardGtMap centerInvariantModel mvPolynomialIInfNonnegMap de hde factorialBound
  obtain ⟨C, hC, sup⟩ := modelInProof_4 de hde
  obtain ⟨c₀, ha⟩ := powBoundCardGtMap de C hde hC sup factorialBound
  have hb := centerInvariantModel de C hde hC sup
  set c₁ := c₀ + 1024 with hc₁
  obtain ⟨A, hA⟩ : ∃ A, A = (de * c₁) ^ 1080 := ⟨_, rfl⟩
  have A0Impl : 0 < A := by rw [hA]; exact pow_pos (Nat.mul_pos (by omega) (by omega)) _
  refine ⟨2 * A, by omega, ?_⟩
  suffices h : ∀ (d : ℕ) (K : Type) [Field K] [NumberField K] (f : ProjectiveLineEndomorphism K de) (T : Finset (Option K)),
      finrank ℚ K = d → (∀ x ∈ T, canonicalHeight f x ≤ size f / (2 * A * d ^ 1080 : ℕ)) → T.card ≤ 2 * A * d ^ 1080 by
    intro K _ _ f T hT
    exact_mod_cast h _ K f T rfl fun x hx => by simpa using hT x hx
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
  intro K _ _ f₀ T₀ hd hT₀
  obtain ⟨hs, f, T, e₁, e₂, e₃, e₄⟩ := mvPolynomialIInfNonnegMap de hde K f₀ T₀
  have d0 : 0 < d := hd ▸ finrank_pos
  have hT : ∀ x ∈ T, canonicalHeight f x ≤ size f / (2 * A * d ^ 1080 : ℕ) := fun x hx => by
    obtain ⟨y, hy, e⟩ := e₄ x hx
    rw [e, e₁]; exact hT₀ y hy
  have s0 : 0 ≤ size f := by rw [e₁]; exact (Nat.cast_nonneg _).trans hs
  rw [← e₃]
  obtain ⟨W, hW⟩ : ∃ W, W = de ^ (Nat.log de (c₁ * d) + 1) := ⟨_, rfl⟩
  have W₁ : c₁ * d ≤ W := by rw [hW]; exact (Nat.lt_pow_succ_log_self (by omega) _).le
  have W₂ : W ≤ de * c₁ * d := by
    rw [hW, pow_succ', mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.pow_log_le_self _ (Nat.mul_pos (by omega) d0).ne')
  have submoduleInProof_24 : 0 < W := lt_of_lt_of_le (Nat.mul_pos (by omega) d0) W₁
  have W₃ : ∀ j ≤ 1080, W ^ j ≤ A * d ^ 1080 := fun j hj =>
    (Nat.pow_le_pow_right submoduleInProof_24 hj).trans (by rw [hA, ← mul_pow]; exact Nat.pow_le_pow_left W₂ _)
  have smImpl : ∀ x ∈ T, canonicalHeight f x ≤ size f / W ^ 1000 := fun x hx => (hT x hx).trans (by
    refine div_le_div_of_nonneg_left s0 (pow_pos (Nat.cast_pos.2 submoduleInProof_24) _) ?_
    rw [← Nat.cast_pow, Nat.cast_le, mul_assoc]
    have := W₃ 1000 (by norm_num)
    omega)
  rw [mul_assoc]
  by_cases polynomialMvPolynomial : ∀ σ σ' : K →+* AlgebraicNumbersImpl, σ ≠ σ' → ¬ SecNilIsNilpotentSecData σ σ' (W ^ 513) (2 * C * size f / finrank ℚ K / W ^ 5)
  · have a := ha K f T _ W hW (by rw [hd]; exact (Nat.mul_le_mul_right _ (by omega)).trans W₁) e₂ smImpl polynomialMvPolynomial
    have b := W₃ 1041 (by norm_num)
    omega
  push Not at polynomialMvPolynomial
  obtain ⟨σ, σ', hσ, polynomialMvPolynomial⟩ := polynomialMvPolynomial
  rcases hb K f T _ W σ σ' hW (by rw [hd]; exact (Nat.mul_le_mul_right _ (by omega)).trans W₁) e₂ smImpl hσ polynomialMvPolynomial with
    a | ⟨K', _, _, f', T', k₁, k₂, k₃⟩
  · have b := W₃ 673 (by norm_num)
    omega
  have hFinrankEqFinrankPos_11 : 0 < finrank ℚ K' := finrank_pos
  have p : 2 * finrank ℚ K' ^ 1080 ≤ d ^ 1080 := by
    rw [pow_succ' _ 1079, pow_succ' d 1079, ← mul_assoc]
    exact Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (by omega) _)
  have p' : 2 * A * finrank ℚ K' ^ 1080 ≤ A * d ^ 1080 := by
    rw [mul_comm 2 A, mul_assoc]; exact Nat.mul_le_mul_left _ p
  have q := ih _ (by omega) K' f' T' rfl fun x hx => by
    refine (k₃ ((2 * A * d ^ 1080 : ℕ) : ℝ)⁻¹ (inv_nonneg.2 (Nat.cast_nonneg _))
      (fun x hx => by rw [← div_eq_inv_mul]; exact hT x hx) x hx).trans ?_
    rw [← div_eq_inv_mul]
    refine div_le_div_of_nonneg_left ((Nat.cast_nonneg _).trans (mvPolynomialIInfNonnegMap de hde K' f' ∅).1)
      (Nat.cast_pos.2 (Nat.mul_pos (by omega) (pow_pos hFinrankEqFinrankPos_11 _))) (Nat.cast_le.2 (p'.trans ?_))
    rw [mul_assoc]; omega
  have b := W₃ 672 (by norm_num)
  omega

end ProjectiveLineDynamics.mvPolynomialInProof_2
