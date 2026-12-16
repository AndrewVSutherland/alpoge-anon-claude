import P.DiophantineApplications.FourTermFunctionFields.TacticVr

noncomputable section
namespace Arithmetic.FourTermFunctionFields
open Classical Arithmetic.FourTermSeventhPowers Arithmetic.PadicValuationGraphs Arithmetic.LevelSeven

variable {K F : Type} [Field K] [Field F] [Algebra K F] (E : Derivation K F F) (u θ η : Fin 4 → F) (δ : F → F)
def subringIdentityColIdentity (i j : Fin 4) : F := subringIdentity E (u i) - subringIdentity E (u j)
def psImpl (i j : Fin 4) : F := subringIdentityColIdentity E u i j - (θ i - θ j)
def germFilter (i : Fin 4) : F := -u i / u 3
def adjugateEqDet : F := subringIdentityColIdentity E u 0 3 - subringIdentityColIdentity E u 1 3 + subringIdentityColIdentity E u 2 3
def colIdentity (x y : F) : F := x * E y - y * E x
def morSubalgebraEndGt (i j : Fin 4) : F := η i - η j + δ (psImpl E u θ i j)
def subalgebraInProof_6 : F := colIdentity E (subringIdentityColIdentity E u 1 3) (subringIdentityColIdentity E u 2 3)
def submoduleInProof_19 : F := δ (adjugateEqDet E u) * subalgebraInProof_6 E u - morSubalgebraEndGt E u θ η δ 1 3 * colIdentity E (adjugateEqDet E u) (subringIdentityColIdentity E u 2 3) +
  morSubalgebraEndGt E u θ η δ 2 3 * colIdentity E (adjugateEqDet E u) (subringIdentityColIdentity E u 1 3)
def submoduleSubfieldGermFilter : F := subringIdentityColIdentity E u 1 3 * morSubalgebraEndGt E u θ η δ 2 3 - subringIdentityColIdentity E u 2 3 * morSubalgebraEndGt E u θ η δ 1 3
def submoduleSubfield (i : Fin 4) : F := δ (germFilter u i) / germFilter u i - submoduleSubfieldGermFilter E u θ η δ / subalgebraInProof_6 E u * subringIdentityColIdentity E u i 3
def Yc : F := submoduleInProof_19 E u θ η δ + subalgebraInProof_6 E u * adjugateEqDet E u * submoduleSubfield E u θ η δ 0 / 7
def NumberFieldIsCMCondition : F := δ (germFilter u 0) / germFilter u 0 * subringIdentityColIdentity E u 1 3 - δ (germFilter u 1) / germFilter u 1 * subringIdentityColIdentity E u 0 3
def colIdentity_3 : F := colIdentity E (subringIdentityColIdentity E u 1 3) (subringIdentityColIdentity E u 0 3) + subringIdentityColIdentity E u 0 3 * subringIdentityColIdentity E u 1 3 * (subringIdentityColIdentity E u 0 3 - subringIdentityColIdentity E u 1 3)
def ZcImpl : F := colIdentity_3 E u - 6 / 7 * subringIdentityColIdentity E u 1 3 * psImpl E u θ 0 3 ^ 2
def inrEqPow : F := germFilter u 0 * germFilter u 1 / germFilter u 2 ^ 3
def algebraMapMemV {α : Type} (m : Fin 4) (x : Fin 4 → α) : Fin 4 → α :=
  ![x, ![x 1, x 0, x 3, x 2], ![x 2, x 3, x 0, x 1], ![x 3, x 2, x 1, x 0]] m
structure Dt : Prop where
  sum : u 0 + u 1 + u 2 + u 3 = 0
  ne : ∀ i, u i ≠ 0
  polynomialMvPolynomial : θ 0 + θ 2 = θ 1 + θ 3
  etaleLam : η 0 + η 2 = η 1 + η 3
  coeffEqSupport : ∀ i, E (θ i) = 0
variable {E u θ η δ} {w : Valuation F Γ}
theorem castAddEqV {P : Fin 4 → Prop} (a : P 0) (b : P 1) (c : P 2) (d : P 3) (i : Fin 4) : P i := by
  fin_cases i
  exacts [a, b, c, d]
theorem finCasesInProof_9 {α : Type} {P : α → Prop} {x : Fin 4 → α} (h : ∀ i, P (x i)) : ∀ m i, P (algebraMapMemV m x i) :=
  castAddEqV h (castAddEqV (h 1) (h 0) (h 3) (h 2)) (castAddEqV (h 2) (h 3) (h 0) (h 1)) (castAddEqV (h 3) (h 2) (h 1) (h 0))
theorem finCasesEq {α : Type} (x : Fin 4 → α) (m i : Fin 4) : algebraMapMemV m x i = x (algebraMapMemV m id i) := by
  fin_cases m <;> fin_cases i <;> rfl
theorem finCasesFinCasNe : ∀ m i j : Fin 4, i ≠ j → algebraMapMemV m id i ≠ algebraMapMemV m id j := by decide
theorem mIdentity_7 : ∀ m : Fin 4, algebraMapMemV m id 0 = m := by decide
namespace Dt
variable (h : Dt E u θ η)
include h
theorem algebraMapMemV (m : Fin 4) : Dt E (algebraMapMemV m u) (algebraMapMemV m θ) (algebraMapMemV m η) := by
  refine ⟨?_, finCasesInProof_9 (P := (· ≠ 0)) h.ne m, ?_, ?_, finCasesInProof_9 (P := fun x => E x = 0) h.coeffEqSupport m⟩ <;> fin_cases m <;>
    simp [FourTermFunctionFields.algebraMapMemV] <;>
    first | linear_combination h.sum | linear_combination h.polynomialMvPolynomial | linear_combination -h.polynomialMvPolynomial | linear_combination h.etaleLam | linear_combination -h.etaleLam
theorem g0Impl (i : Fin 4) : germFilter u i ≠ 0 := div_ne_zero (neg_ne_zero.2 (h.ne i)) (h.ne 3)
theorem existsIsIntegralStar (i : Fin 4) : subringIdentity E (germFilter u i) = subringIdentityColIdentity E u i 3 := by
  rw [germFilter, subringIdentityIdentity_6 (neg_ne_zero.2 (h.ne i)) (h.ne 3), map_neg, neg_div_neg_eq]; rfl
theorem AevalCondition_6 (i : Fin 4) : E (germFilter u i) = germFilter u i * subringIdentityColIdentity E u i 3 := by rw [← h.existsIsIntegralStar, subringIdentity, mul_div_cancel₀ _ (h.g0Impl i)]
theorem subringIdentityIdentity_14 (i : Fin 4) : E (u i) = u i * subringIdentity E (u i) := by rw [subringIdentity, mul_div_cancel₀ _ (h.ne i)]
theorem tendstoGtAtTop : germFilter u 0 + germFilter u 1 + germFilter u 2 = 1 := by
  have := h.ne 3
  simp only [germFilter]; field_simp; linear_combination -h.sum
theorem residueIffSub : germFilter u 0 * subringIdentityColIdentity E u 0 3 + germFilter u 1 * subringIdentityColIdentity E u 1 3 + germFilter u 2 * subringIdentityColIdentity E u 2 3 = 0 := by
  simpa only [map_add, h.AevalCondition_6, Derivation.map_one_eq_zero] using congrArg E h.tendstoGtAtTop
theorem rangeInclusionGen : germFilter u 0 * (E (subringIdentityColIdentity E u 0 3) + subringIdentityColIdentity E u 0 3 ^ 2) + germFilter u 1 * (E (subringIdentityColIdentity E u 1 3) + subringIdentityColIdentity E u 1 3 ^ 2) +
    germFilter u 2 * (E (subringIdentityColIdentity E u 2 3) + subringIdentityColIdentity E u 2 3 ^ 2) = 0 := by
  have := congrArg E h.residueIffSub
  simp only [map_add, Derivation.leibniz, smul_eq_mul, h.AevalCondition_6, map_zero] at this
  linear_combination this
theorem AbsInvData (i j : Fin 4) : E (psImpl E u θ i j) = E (subringIdentityColIdentity E u i j) := by
  rw [psImpl, map_sub, map_sub E (θ i), h.coeffEqSupport, h.coeffEqSupport, sub_zero, sub_zero]
theorem addIdentity_62 : psImpl E u θ 0 3 = adjugateEqDet E u + psImpl E u θ 1 3 - psImpl E u θ 2 3 := by
  simp only [psImpl, adjugateEqDet]; linear_combination -h.polynomialMvPolynomial
theorem colIdentityIdentity_5 (m : Fin 4) : inrEqPow (FourTermFunctionFields.algebraMapMemV m u) * colIdentity_3 E (FourTermFunctionFields.algebraMapMemV m u) ^ 4 = inrEqPow u * colIdentity_3 E u ^ 4 := by
  have a1 := congrArg E h.sum
  simp only [map_add, h.subringIdentityIdentity_14, map_zero] at a1
  have a2 := congrArg E a1
  simp only [map_add, Derivation.leibniz, smul_eq_mul, h.subringIdentityIdentity_14, map_zero] at a2
  have key : ∀ i j : Fin 4, ∑ k, u k * ((subringIdentity E (u i) * (subringIdentity E (u j) ^ 2 + E (subringIdentity E (u j))) -
      subringIdentity E (u j) * (subringIdentity E (u i) ^ 2 + E (subringIdentity E (u i)))) + (subringIdentity E (u i) ^ 2 + E (subringIdentity E (u i)) -
      (subringIdentity E (u j) ^ 2 + E (subringIdentity E (u j)))) * subringIdentity E (u k) + (subringIdentity E (u j) - subringIdentity E (u i)) * (subringIdentity E (u k) ^ 2 + E (subringIdentity E (u k)))) = 0 :=
    fun i j => by
      rw [Fin.sum_univ_four]
      linear_combination (subringIdentity E (u i) * (subringIdentity E (u j) ^ 2 + E (subringIdentity E (u j))) -
        subringIdentity E (u j) * (subringIdentity E (u i) ^ 2 + E (subringIdentity E (u i)))) * h.sum + (subringIdentity E (u i) ^ 2 + E (subringIdentity E (u i)) -
        (subringIdentity E (u j) ^ 2 + E (subringIdentity E (u j)))) * a1 + (subringIdentity E (u j) - subringIdentity E (u i)) * a2
  simp only [Fin.sum_univ_four] at key
  have e : colIdentity_3 E (FourTermFunctionFields.algebraMapMemV m u) = FourTermFunctionFields.algebraMapMemV m u 2 * colIdentity_3 E u / u 2 := by
    rw [eq_div_iff (h.ne 2)]
    revert m
    refine castAddEqV ?_ ?_ ?_ ?_ <;> simp only [FourTermFunctionFields.algebraMapMemV, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, colIdentity_3, colIdentity, subringIdentityColIdentity, map_sub]
    · ring
    · linear_combination key 0 1
    · linear_combination key 1 3
    · linear_combination -key 0 3
  have := h.ne 0; have := h.ne 1; have := h.ne 2; have := h.ne 3
  refine (congrArg (fun z => inrEqPow (FourTermFunctionFields.algebraMapMemV m u) * z ^ 4) e).trans ?_
  clear e
  revert m
  refine castAddEqV ?_ ?_ ?_ ?_ <;> simp only [FourTermFunctionFields.algebraMapMemV, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, inrEqPow, germFilter] <;> field_simp
end Dt

theorem totalDegreeEqElim (h : IsHomogeneousSubalgebraCondition 2 w δ) : δ 0 = 0 := by simpa using h.add 0 0
theorem addEqG (h : IsHomogeneousSubalgebraCondition 2 w δ) {x y z : F} (a : w x ≤ w z) (b : w y ≤ w z) :
    ∃ r ∈ w.valuationSubring, δ (x + y) = δ x + δ y + 2 * z * r := by
  obtain ⟨r, hr, e⟩ := polynomialDvdP (x := δ (x + y) - δ x - δ y) (y := 2 * z) ((h.add x y).trans (by
    rw [map_mul, Nat.cast_ofNat]; exact mul_le_mul' le_rfl (max_le a b)))
  exact ⟨r, hr, by linear_combination e⟩
theorem totalDegreeLeMax (h : IsHomogeneousSubalgebraCondition 2 w δ) {x y z : F} (a : w x ≤ w z) (b : w y ≤ w z) :
    ∃ r ∈ w.valuationSubring, δ (x - y) = δ x - δ y + 2 * z * r := by
  obtain ⟨r, hr, e⟩ := addEqG h (w.map_sub_le a b) b
  rw [sub_add_cancel] at e
  exact ⟨-r, neg_mem hr, by linear_combination -e⟩
theorem totalDegreeLeP (h : IsHomogeneousSubalgebraCondition 2 w δ) {y z : F} (b : w y ≤ w z) : ∃ r ∈ w.valuationSubring, δ (-y) = -δ y + 2 * z * r := by
  simpa [totalDegreeEqElim h] using totalDegreeLeMax h (x := 0) (by simp) b
theorem totalDegreeEqAeval_4 (h : IsHomogeneousSubalgebraCondition 2 w δ) (x y : F) : ∃ r ∈ w.valuationSubring, δ (x * y) = x * δ y + y * δ x + 2 * (x * y) * r := by
  obtain ⟨r, hr, e⟩ := polynomialDvdP (x := δ (x * y) - x * δ y - y * δ x) (y := 2 * (x * y)) ((h.mul x y).trans_eq (by
    rw [map_mul, map_mul, Nat.cast_ofNat]))
  exact ⟨r, hr, by linear_combination e⟩
theorem oneIdentity_53 (h2 : w 2 < 1) {x y : F} (a : w y = 1) (b : w (x - y) ≤ w 2) : w x = 1 :=
  (w.map_eq_of_sub_lt ((b.trans_lt h2).trans_eq a.symm)).trans a

variable (E u θ η w) in
structure Pt (x : F) : Prop extends Dt E u θ η where
  two : w 2 < 1
  hXMemValuationSubring : x ∈ w.valuationSubring
  mvPolynomialInProof_10 : w (germFilter u 0) = w (x ^ 28)
  g1 : w (germFilter u 1) = 1
  g2 : w (germFilter u 2) = 1
  un : ∀ i j, i ≠ j → w (θ i - θ j) = 1
  p1 : w (psImpl E u θ 1 3) ≤ w 2
  p2 : w (psImpl E u θ 2 3) ≤ w 2
  subringInProof_22 : w (x ^ 4 * adjugateEqDet E u) ≤ w 2
namespace Pt
variable [CharZero F] {x : F} (h : Pt E u θ η w x)
include h
omit [CharZero F] in
theorem valuationSubringMembership : (7 : F)⁻¹ ∈ w.valuationSubring :=
  subsemiringDepEqMul (oneIdentity_53 h.two w.map_one (xLeY (r := 3) (ofNat_mem _ _) (by norm_num)))
omit [CharZero F] in
theorem hasDerivAtGtAeval : w (subringIdentityColIdentity E u 1 3) = 1 := oneIdentity_53 h.two (h.un 1 3 (by decide)) h.p1
omit [CharZero F] in
theorem b1Impl : w (subringIdentityColIdentity E u 2 3) = 1 := oneIdentity_53 h.two (h.un 2 3 (by decide)) h.p2
omit [CharZero F] in
theorem valuationBound_7 : w (x ^ 4 * psImpl E u θ 0 3) ≤ w 2 := by
  rw [h.toDt.addIdentity_62, mul_sub, mul_add]
  exact w.map_sub_le (w.map_add_le h.subringInProof_22 ((xLeY (pow_mem h.hXMemValuationSubring 4) (mul_comm _ _)).trans h.p1))
    ((xLeY (pow_mem h.hXMemValuationSubring 4) (mul_comm _ _)).trans h.p2)
variable (hz : w (x ^ 7 * ZcImpl E u θ) ≤ w 8)
include hz
theorem coreInProof_2 : w (subalgebraInProof_6 E u - -(subringIdentityColIdentity E u 1 3 * subringIdentityColIdentity E u 2 3 * (subringIdentityColIdentity E u 2 3 - subringIdentityColIdentity E u 1 3))) ≤ w 2 := by
  obtain ⟨r, hr, e1⟩ := polynomialDvdP h.mvPolynomialInProof_10.le
  obtain ⟨s, hs, e2⟩ := polynomialDvdP h.valuationBound_7
  obtain ⟨t, ht, e3Impl⟩ := polynomialDvdP hz
  have := h.hXMemValuationSubring; have := h.valuationSubringMembership
  have subInProof_48 : subringIdentityColIdentity E u 1 3 ∈ w.valuationSubring := h.hasDerivAtGtAeval.le
  · rw [← one_mul (w _), ← h.g2, ← map_mul]
    refine xLeY (r := -(r * (4 * x ^ 21 * t + 12 * 7⁻¹ * subringIdentityColIdentity E u 1 3 * x ^ 20 * s ^ 2))) (by vr) ?_
    simp only [ZcImpl, colIdentity_3, subalgebraInProof_6, colIdentity] at e3Impl ⊢
    linear_combination subringIdentityColIdentity E u 1 3 * h.toDt.rangeInclusionGen - (E (subringIdentityColIdentity E u 1 3) + subringIdentityColIdentity E u 1 3 ^ 2) * h.toDt.residueIffSub -
      (subringIdentityColIdentity E u 1 3 * E (subringIdentityColIdentity E u 0 3) - subringIdentityColIdentity E u 0 3 * E (subringIdentityColIdentity E u 1 3) + subringIdentityColIdentity E u 0 3 * subringIdentityColIdentity E u 1 3 * (subringIdentityColIdentity E u 0 3 - subringIdentityColIdentity E u 1 3)) * e1 -
      r * x ^ 21 * e3Impl - r * x ^ 20 * (6 / 7 * subringIdentityColIdentity E u 1 3) * (x ^ 4 * psImpl E u θ 0 3 + 2 * s) * e2
theorem M1Impl : w (subalgebraInProof_6 E u) = 1 := oneIdentity_53 h.two (by
  rw [Valuation.map_neg, map_mul, map_mul, h.hasDerivAtGtAeval, h.b1Impl, oneIdentity_53 h.two (h.un 2 1 (by decide))
    ((congrArg w (by simp only [psImpl]; ring)).trans_le (w.map_sub_le h.p2 h.p1)), one_mul, one_mul]) (h.coreInProof_2 hz)
theorem colIdentityMemValuationSubring : x ^ 7 * (colIdentity E (adjugateEqDet E u) (subringIdentityColIdentity E u 1 3) - subringIdentityColIdentity E u 1 3 * adjugateEqDet E u * subringIdentityColIdentity E u 0 3 / 7) ∈ w.valuationSubring ∧
    x ^ 7 * (colIdentity E (adjugateEqDet E u) (subringIdentityColIdentity E u 2 3) - subringIdentityColIdentity E u 2 3 * adjugateEqDet E u * subringIdentityColIdentity E u 0 3 / 7) ∈ w.valuationSubring := by
  have := h.hXMemValuationSubring; have := h.valuationSubringMembership; have := subsemiringDepEqMul h.hasDerivAtGtAeval
  have subInProof_48 : subringIdentityColIdentity E u 1 3 ∈ w.valuationSubring := h.hasDerivAtGtAeval.le
  have subInProof_39 : subringIdentityColIdentity E u 2 3 ∈ w.valuationSubring := h.b1Impl.le
  have monomialOrder : subalgebraInProof_6 E u ∈ w.valuationSubring := (h.M1Impl hz).le
  have matrixMembership_4 : x ^ 7 * ZcImpl E u θ ∈ w.valuationSubring := hz.trans (show (8 : F) ∈ w.valuationSubring by vr)
  have toSubringInProof_2 : x ^ 4 * adjugateEqDet E u ∈ w.valuationSubring := h.subringInProof_22.trans h.two.le
  have evalAtomInProof : θ 0 - θ 3 ∈ w.valuationSubring := (h.un 0 3 (by decide)).le
  have a0 : subringIdentityColIdentity E u 1 3 ≠ 0 := fun z => by simpa [z] using h.hasDerivAtGtAeval
  have c1 : x ^ 7 * (colIdentity E (adjugateEqDet E u) (subringIdentityColIdentity E u 1 3) - subringIdentityColIdentity E u 1 3 * adjugateEqDet E u * subringIdentityColIdentity E u 0 3 / 7) ∈ w.valuationSubring := by
    rw [show x ^ 7 * (colIdentity E (adjugateEqDet E u) (subringIdentityColIdentity E u 1 3) - subringIdentityColIdentity E u 1 3 * adjugateEqDet E u * subringIdentityColIdentity E u 0 3 / 7) = -(x ^ 7 * ZcImpl E u θ) -
      x ^ 7 * subalgebraInProof_6 E u - subringIdentityColIdentity E u 1 3 * 7⁻¹ * x ^ 3 * ((6 * subringIdentityColIdentity E u 1 3 + subringIdentityColIdentity E u 2 3 - 12 * (θ 0 - θ 3)) *
        (x ^ 4 * adjugateEqDet E u + x ^ 4 * (subringIdentityColIdentity E u 1 3 - subringIdentityColIdentity E u 2 3)) + 6 * x ^ 4 * (θ 0 - θ 3) ^ 2) by
      simp only [ZcImpl, colIdentity_3, subalgebraInProof_6, colIdentity, adjugateEqDet, psImpl, map_add, map_sub]; ring]
    vr
  refine ⟨c1, ?_⟩
  rw [show x ^ 7 * (colIdentity E (adjugateEqDet E u) (subringIdentityColIdentity E u 2 3) - subringIdentityColIdentity E u 2 3 * adjugateEqDet E u * subringIdentityColIdentity E u 0 3 / 7) = (subringIdentityColIdentity E u 1 3)⁻¹ *
    (subringIdentityColIdentity E u 2 3 * (x ^ 7 * (colIdentity E (adjugateEqDet E u) (subringIdentityColIdentity E u 1 3) - subringIdentityColIdentity E u 1 3 * adjugateEqDet E u * subringIdentityColIdentity E u 0 3 / 7)) +
      x ^ 3 * (x ^ 4 * adjugateEqDet E u) * subalgebraInProof_6 E u) by simp only [subalgebraInProof_6, colIdentity]; field_simp; ring]
  vr
theorem shift {δ' : F → F} {φ : F} (hc : ∀ g, w (δ' g - δ g - φ * E g) ≤ w 2 * w g) :
    w (submoduleSubfield E u θ η δ' 1 - submoduleSubfield E u θ η δ 1) ≤ w 2 ∧ w (x ^ 7 * (Yc E u θ η δ' - Yc E u θ η δ)) ≤ w 4 ∧
      (x = 1 → w (submoduleInProof_19 E u θ η δ' - submoduleInProof_19 E u θ η δ) ≤ w 4) ∧ w (NumberFieldIsCMCondition E u δ' - NumberFieldIsCMCondition E u δ) ≤ w 2 * max 1 (w (subringIdentityColIdentity E u 0 3)) := by
  have f : ∀ g, ∃ r ∈ w.valuationSubring, δ' g = δ g + φ * E g + 2 * g * r := fun g => by
    obtain ⟨r, hr, e⟩ := polynomialDvdP ((hc g).trans_eq (map_mul w _ _).symm)
    exact ⟨r, hr, by linear_combination e⟩
  obtain ⟨tendstoGtAtTop, _, e0⟩ := f (adjugateEqDet E u)
  obtain ⟨r1, _, e1⟩ := f (psImpl E u θ 1 3)
  obtain ⟨r2, _, e2⟩ := f (psImpl E u θ 2 3)
  obtain ⟨addBound, _, e3Impl⟩ := f (germFilter u 0)
  obtain ⟨zMod_4, _, e4⟩ := f (germFilter u 1)
  obtain ⟨s1, _, f1⟩ := polynomialDvdP h.p1
  obtain ⟨s2, _, f2⟩ := polynomialDvdP h.p2
  obtain ⟨s0, _, pairIdentity⟩ := polynomialDvdP h.subringInProof_22
  obtain ⟨n1, n2Impl⟩ := h.colIdentityMemValuationSubring hz
  have := h.hXMemValuationSubring; have := h.valuationSubringMembership; have := subsemiringDepEqMul (h.M1Impl hz)
  have subInProof_48 : subringIdentityColIdentity E u 1 3 ∈ w.valuationSubring := h.hasDerivAtGtAeval.le
  have subInProof_39 : subringIdentityColIdentity E u 2 3 ∈ w.valuationSubring := h.b1Impl.le
  have monomialOrder : subalgebraInProof_6 E u ∈ w.valuationSubring := (h.M1Impl hz).le
  have M0 : subalgebraInProof_6 E u ≠ 0 := fun z => by simpa [z] using h.M1Impl hz
  rw [h.toDt.AbsInvData] at e1 e2
  have d1 : morSubalgebraEndGt E u θ η δ' 1 3 = morSubalgebraEndGt E u θ η δ 1 3 + φ * E (subringIdentityColIdentity E u 1 3) + 4 * s1 * r1 := by
    simp only [morSubalgebraEndGt]; linear_combination e1 + 2 * r1 * f1
  have d2 : morSubalgebraEndGt E u θ η δ' 2 3 = morSubalgebraEndGt E u θ η δ 2 3 + φ * E (subringIdentityColIdentity E u 2 3) + 4 * s2 * r2 := by
    simp only [morSubalgebraEndGt]; linear_combination e2 + 2 * r2 * f2
  have d3 : ∀ {i r}, δ' (germFilter u i) = δ (germFilter u i) + φ * E (germFilter u i) + 2 * germFilter u i * r →
      δ' (germFilter u i) / germFilter u i = δ (germFilter u i) / germFilter u i + φ * subringIdentityColIdentity E u i 3 + 2 * r := fun {i r} e => by
    have := h.toDt.g0Impl i
    rw [e, h.toDt.AevalCondition_6]; field_simp
  have inrGt : submoduleSubfieldGermFilter E u θ η δ' / subalgebraInProof_6 E u = submoduleSubfieldGermFilter E u θ η δ / subalgebraInProof_6 E u + φ +
      4 * (subringIdentityColIdentity E u 1 3 * s2 * r2 - subringIdentityColIdentity E u 2 3 * s1 * r1) * (subalgebraInProof_6 E u)⁻¹ := by
    field_simp
    simp only [submoduleSubfieldGermFilter, d1, d2, subalgebraInProof_6, colIdentity]; ring
  have matrixIdentityToLieHom : submoduleInProof_19 E u θ η δ' = submoduleInProof_19 E u θ η δ + 2 * adjugateEqDet E u * tendstoGtAtTop * subalgebraInProof_6 E u - 4 * s1 * r1 * colIdentity E (adjugateEqDet E u) (subringIdentityColIdentity E u 2 3) +
      4 * s2 * r2 * colIdentity E (adjugateEqDet E u) (subringIdentityColIdentity E u 1 3) := by simp only [submoduleInProof_19, e0, d1, d2, subalgebraInProof_6, colIdentity]; ring
  refine ⟨xLeY (r := zMod_4 - 2 * (subringIdentityColIdentity E u 1 3 * s2 * r2 - subringIdentityColIdentity E u 2 3 * s1 * r1) * (subalgebraInProof_6 E u)⁻¹ * subringIdentityColIdentity E u 1 3) (by vr)
    (by simp only [submoduleSubfield, d3 e4, inrGt]; ring), xLeY (r := x ^ 3 * s0 * subalgebraInProof_6 E u * (tendstoGtAtTop + addBound * 7⁻¹) - s1 * r1 *
      (x ^ 7 * (colIdentity E (adjugateEqDet E u) (subringIdentityColIdentity E u 2 3) - subringIdentityColIdentity E u 2 3 * adjugateEqDet E u * subringIdentityColIdentity E u 0 3 / 7)) + s2 * r2 *
      (x ^ 7 * (colIdentity E (adjugateEqDet E u) (subringIdentityColIdentity E u 1 3) - subringIdentityColIdentity E u 1 3 * adjugateEqDet E u * subringIdentityColIdentity E u 0 3 / 7))) (by vr) ?_, ?_, ?_⟩
  · simp only [Yc, submoduleSubfield, d3 e3Impl, inrGt, matrixIdentityToLieHom]
    linear_combination 2 * x ^ 3 * subalgebraInProof_6 E u * (tendstoGtAtTop + addBound * 7⁻¹) * pairIdentity - 4 / 7 * x ^ 7 * adjugateEqDet E u * subringIdentityColIdentity E u 0 3 *
      (subringIdentityColIdentity E u 1 3 * s2 * r2 - subringIdentityColIdentity E u 2 3 * s1 * r1) * mul_inv_cancel₀ M0
  · rintro rfl
    refine xLeY (r := s0 * tendstoGtAtTop * subalgebraInProof_6 E u - s1 * r1 *
      (1 ^ 7 * (colIdentity E (adjugateEqDet E u) (subringIdentityColIdentity E u 2 3) - subringIdentityColIdentity E u 2 3 * adjugateEqDet E u * subringIdentityColIdentity E u 0 3 / 7)) + s2 * r2 *
      (1 ^ 7 * (colIdentity E (adjugateEqDet E u) (subringIdentityColIdentity E u 1 3) - subringIdentityColIdentity E u 1 3 * adjugateEqDet E u * subringIdentityColIdentity E u 0 3 / 7)) + 7⁻¹ * (2 * s0) *
      (2 * s0 + subringIdentityColIdentity E u 1 3 - subringIdentityColIdentity E u 2 3) * (subringIdentityColIdentity E u 1 3 * s2 * r2 - subringIdentityColIdentity E u 2 3 * s1 * r1)) (by vr) ?_
    rw [matrixIdentityToLieHom, ← pairIdentity]
    have : subringIdentityColIdentity E u 0 3 = adjugateEqDet E u + subringIdentityColIdentity E u 1 3 - subringIdentityColIdentity E u 2 3 := by rw [adjugateEqDet]; ring
    linear_combination 2 * tendstoGtAtTop * subalgebraInProof_6 E u * pairIdentity + 4 / 7 * adjugateEqDet E u * (subringIdentityColIdentity E u 1 3 * s2 * r2 - subringIdentityColIdentity E u 2 3 * s1 * r1) * this
  · rw [show NumberFieldIsCMCondition E u δ' - NumberFieldIsCMCondition E u δ = 2 * (addBound * subringIdentityColIdentity E u 1 3 - subringIdentityColIdentity E u 0 3 * zMod_4) by simp only [NumberFieldIsCMCondition, d3 e3Impl, d3 e4]; ring, map_mul]
    exact mul_le_mul' le_rfl (w.map_sub_le (le_max_of_le_left (show _ ∈ w.valuationSubring by vr))
      (le_max_of_le_right (xLeY (by assumption) rfl)))
end Pt
theorem Pt.submoduleBound_3 [CharZero F] (h : Pt E u θ η w 1) (hz : w (1 ^ 7 * ZcImpl E u θ) ≤ w 8) (ap : IsHomogeneousSubalgebraCondition 2 w δ) (m : Fin 4) :
    w (submoduleInProof_19 E (algebraMapMemV m u) (algebraMapMemV m θ) (algebraMapMemV m η) δ - submoduleInProof_19 E u θ η δ) ≤ w 4 := by
  have subringInProof_22 : w (adjugateEqDet E u) ≤ w 2 := by simpa using h.subringInProof_22
  have := h.valuationSubringMembership
  have subInProof_48 : subringIdentityColIdentity E u 1 3 ∈ w.valuationSubring := h.hasDerivAtGtAeval.le
  have subInProof_39 : subringIdentityColIdentity E u 2 3 ∈ w.valuationSubring := h.b1Impl.le
  have monomialOrder : subalgebraInProof_6 E u ∈ w.valuationSubring := (h.M1Impl hz).le
  have toSubringInProof_2 : adjugateEqDet E u ∈ w.valuationSubring := subringInProof_22.trans h.two.le
  have n : ∀ {y}, y ∈ w.valuationSubring → 1 ^ 7 * (colIdentity E (adjugateEqDet E u) y - y * adjugateEqDet E u * subringIdentityColIdentity E u 0 3 / 7) ∈ w.valuationSubring →
      colIdentity E (adjugateEqDet E u) y ∈ w.valuationSubring := fun {y} a b => by
    have : y * adjugateEqDet E u * (adjugateEqDet E u + subringIdentityColIdentity E u 1 3 - subringIdentityColIdentity E u 2 3) * 7⁻¹ ∈ w.valuationSubring := by vr
    convert add_mem b this using 1
    simp only [adjugateEqDet]; ring
  have n1 := n subInProof_48 (h.colIdentityMemValuationSubring hz).1
  have n2Impl := n subInProof_39 (h.colIdentityMemValuationSubring hz).2
  have q1Impl := w.map_sub_le subringInProof_22 h.p2
  have q2Impl := w.map_add_le q1Impl h.p1
  have q3Impl := w.map_sub_le q2Impl h.p2
  obtain ⟨r1, _, e1⟩ := totalDegreeLeMax ap subringInProof_22 h.p2
  obtain ⟨r2, _, e2⟩ := addEqG ap q1Impl h.p1
  obtain ⟨addBound, _, e3Impl⟩ := totalDegreeLeMax ap q2Impl h.p2
  obtain ⟨zMod_4, _, e4⟩ := totalDegreeLeP ap subringInProof_22
  obtain ⟨hboundaryEq, _, e5⟩ := totalDegreeLeP ap h.p1
  obtain ⟨hideal, _, e6⟩ := totalDegreeLeP ap h.p2
  obtain ⟨baseInProof_2, _, e7Impl⟩ := totalDegreeLeP ap q1Impl
  obtain ⟨baseInProof_4, _, e8⟩ := totalDegreeLeP ap q3Impl
  have polynomialMvPolynomial := h.polynomialMvPolynomial
  have etaleLam : η 0 = η 1 + η 3 - η 2 := by linear_combination h.etaleLam
  have key : ∀ (m : Fin 4) (g p q r : F), r ∈ w.valuationSubring → adjugateEqDet E (algebraMapMemV m u) = g → psImpl E (algebraMapMemV m u) (algebraMapMemV m θ) 1 3 = p →
      psImpl E (algebraMapMemV m u) (algebraMapMemV m θ) 2 3 = q → δ g * subalgebraInProof_6 E (algebraMapMemV m u) - (algebraMapMemV m η 1 - algebraMapMemV m η 3 + δ p) * colIdentity E g (subringIdentityColIdentity E (algebraMapMemV m u) 2 3) +
        (algebraMapMemV m η 2 - algebraMapMemV m η 3 + δ q) * colIdentity E g (subringIdentityColIdentity E (algebraMapMemV m u) 1 3) - submoduleInProof_19 E u θ η δ = 4 * r →
      w (submoduleInProof_19 E (algebraMapMemV m u) (algebraMapMemV m θ) (algebraMapMemV m η) δ - submoduleInProof_19 E u θ η δ) ≤ w 4 := by
    rintro m _ _ _ r hr rfl rfl rfl e
    exact xLeY hr e
  revert m
  refine castAddEqV (by simp [algebraMapMemV]) ?_ ?_ ?_
  · refine key 1 (-adjugateEqDet E u) (adjugateEqDet E u - psImpl E u θ 2 3 + psImpl E u θ 1 3 - psImpl E u θ 2 3) (-psImpl E u θ 2 3)
      (-(zMod_4 * (subalgebraInProof_6 E u + colIdentity E (adjugateEqDet E u) (subringIdentityColIdentity E u 2 3))) - (r1 + r2 + addBound) * colIdentity E (adjugateEqDet E u) (subringIdentityColIdentity E u 2 3) -
        hideal * (colIdentity E (adjugateEqDet E u) (subringIdentityColIdentity E u 1 3) - 2 * colIdentity E (adjugateEqDet E u) (subringIdentityColIdentity E u 2 3))) (by vr)
      (by simp only [FourTermFunctionFields.algebraMapMemV, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, adjugateEqDet, subringIdentityColIdentity]; ring) (by simp only [FourTermFunctionFields.algebraMapMemV, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, adjugateEqDet, psImpl, subringIdentityColIdentity]; linear_combination -polynomialMvPolynomial) (by simp only [FourTermFunctionFields.algebraMapMemV, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, psImpl, subringIdentityColIdentity]; ring) ?_
    rw [e4, e3Impl, e2, e1, e6, submoduleInProof_19, morSubalgebraEndGt, morSubalgebraEndGt]
    generalize δ (adjugateEqDet E u) = d0, δ (psImpl E u θ 1 3) = d1, δ (psImpl E u θ 2 3) = d2
    simp only [FourTermFunctionFields.algebraMapMemV, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, subalgebraInProof_6, colIdentity, adjugateEqDet, subringIdentityColIdentity, etaleLam, map_sub, map_add, map_neg]; ring
  · refine key 2 (adjugateEqDet E u) (-psImpl E u θ 1 3) (adjugateEqDet E u - psImpl E u θ 2 3)
      (hboundaryEq * colIdentity E (adjugateEqDet E u) (subringIdentityColIdentity E u 2 3) - r1 * colIdentity E (adjugateEqDet E u) (subringIdentityColIdentity E u 1 3)) (by vr)
      (by simp only [FourTermFunctionFields.algebraMapMemV, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, adjugateEqDet, subringIdentityColIdentity]; ring) (by simp only [FourTermFunctionFields.algebraMapMemV, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, psImpl, subringIdentityColIdentity]; ring) (by simp only [FourTermFunctionFields.algebraMapMemV, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, adjugateEqDet, psImpl, subringIdentityColIdentity]; linear_combination -polynomialMvPolynomial) ?_
    rw [e5, e1, submoduleInProof_19, morSubalgebraEndGt, morSubalgebraEndGt]
    generalize δ (adjugateEqDet E u) = d0, δ (psImpl E u θ 1 3) = d1, δ (psImpl E u θ 2 3) = d2
    simp only [FourTermFunctionFields.algebraMapMemV, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, subalgebraInProof_6, colIdentity, adjugateEqDet, subringIdentityColIdentity, etaleLam, map_sub, map_add, map_neg]; ring
  · refine key 3 (-adjugateEqDet E u) (-(adjugateEqDet E u - psImpl E u θ 2 3 + psImpl E u θ 1 3 - psImpl E u θ 2 3)) (-(adjugateEqDet E u - psImpl E u θ 2 3))
      (zMod_4 * (colIdentity E (adjugateEqDet E u) (subringIdentityColIdentity E u 2 3) - colIdentity E (adjugateEqDet E u) (subringIdentityColIdentity E u 1 3) - subalgebraInProof_6 E u) +
        (baseInProof_4 - r1 - r2 - addBound) * colIdentity E (adjugateEqDet E u) (subringIdentityColIdentity E u 2 3) +
        (baseInProof_2 - r1) * (colIdentity E (adjugateEqDet E u) (subringIdentityColIdentity E u 1 3) - 2 * colIdentity E (adjugateEqDet E u) (subringIdentityColIdentity E u 2 3))) (by vr)
      (by simp only [FourTermFunctionFields.algebraMapMemV, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, adjugateEqDet, subringIdentityColIdentity]; ring) (by simp only [FourTermFunctionFields.algebraMapMemV, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, adjugateEqDet, psImpl, subringIdentityColIdentity]; linear_combination polynomialMvPolynomial)
      (by simp only [FourTermFunctionFields.algebraMapMemV, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, adjugateEqDet, psImpl, subringIdentityColIdentity]; linear_combination polynomialMvPolynomial) ?_
    rw [e4, e8, e7Impl, e3Impl, e2, e1, submoduleInProof_19, morSubalgebraEndGt, morSubalgebraEndGt]
    generalize δ (adjugateEqDet E u) = d0, δ (psImpl E u θ 1 3) = d1, δ (psImpl E u θ 2 3) = d2
    simp only [FourTermFunctionFields.algebraMapMemV, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, subalgebraInProof_6, colIdentity, adjugateEqDet, subringIdentityColIdentity, etaleLam, map_sub, map_add, map_neg]; ring

end Arithmetic.FourTermFunctionFields
