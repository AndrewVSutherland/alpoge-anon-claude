module
public import P.DiophantineApplications.BinaryPolynomialValues.Quantitative

@[expose] public section

noncomputable section
namespace Arithmetic.Deduction.BinaryValues
open MvPolynomial

namespace CoeIdOfAlgHomTheory

def cardInProof_7 (a b : ℤ) : Fin 2 → BinaryPolynomial := ![C (a : ℚ) * X 0, C (b : ℚ) * X 1]

theorem aevalEqAlgHom_3 (a b : ℤ) (ha : a * a = 1) (hb : b * b = 1) :
    (aeval (cardInProof_7 a b)).comp (aeval (cardInProof_7 a b)) = AlgHom.id ℚ BinaryPolynomial := by
  refine MvPolynomial.algHom_ext fun i => ?_
  fin_cases i
  · simp only [cardInProof_7]
    simp only [map_intCast, Fin.isValue, aeval_eq_bind₁, Fin.zero_eta, AlgHom.coe_comp,
      Function.comp_apply, bind₁_X_right, Matrix.cons_val_zero, map_mul, AlgHom.coe_id, id_eq,
      ← mul_assoc]
    rw [← Int.cast_mul, ha, Int.cast_one, one_mul]
  · simp only [cardInProof_7]
    simp only [map_intCast, Fin.isValue, aeval_eq_bind₁, Fin.mk_one, AlgHom.coe_comp,
      Function.comp_apply, bind₁_X_right, Matrix.cons_val_one, Matrix.cons_val_fin_one, map_mul,
      AlgHom.coe_id, id_eq, ← mul_assoc]
    rw [← Int.cast_mul, hb, Int.cast_one, one_mul]

def binaryPolynomial_42 (a b : ℤ) (ha : a * a = 1) (hb : b * b = 1) : BinaryPolynomial ≃ₐ[ℚ] BinaryPolynomial :=
  AlgEquiv.ofAlgHom (aeval (cardInProof_7 a b)) (aeval (cardInProof_7 a b))
    (aevalEqAlgHom_3 a b ha hb) (aevalEqAlgHom_3 a b ha hb)

theorem binaryPolynomialEqMul (a b : ℤ) (ha : a * a = 1) (hb : b * b = 1) (z : ℚ × ℚ) :
    finsuppEqAdd (binaryPolynomial_42 a b ha hb) z = ((a : ℚ) * z.1, (b : ℚ) * z.2) := by
  simp [finsuppEqAdd, binaryPolynomial_42, ev, cardInProof_7]

theorem inlInr_117 {f : BinaryPolynomial} {S S' : Set (ℚ × ℚ)} (hS : S ⊆ S') (h : ArithmeticActionCondition f S) :
    ArithmeticActionCondition f S' := by
  rcases h with ⟨σ, c₀, h0, hd, hl⟩ | consValFinOne | ⟨hq, hb⟩
  · refine Or.inl ⟨σ, c₀, h0, hd, fun c hc => ?_⟩
    obtain ⟨t₀, ht⟩ := hl c hc
    exact ⟨t₀, fun t httImpl => hS (ht t httImpl)⟩
  · exact Or.inr (Or.inl consValFinOne)
  · refine Or.inr (Or.inr ⟨hq, fun ⟨M, b, hM, hb'⟩ => hb ⟨M, b, hM, fun z hz => hb' z (hS hz)⟩⟩)

theorem univInProof_38 {g : BinaryPolynomial} (h : g.degreeOf 0 ≤ 1) : ArithmeticActionCondition g Set.univ :=
  Or.inl ⟨AlgEquiv.refl, 0, by simp [finsuppEqAdd, ev], h, fun _ _ => ⟨0, fun _ _ => trivial⟩⟩

theorem univInProof_34 (hL : BinaryPolynomialTotalDegreeCondition_4) {g : BinaryPolynomial} (h : g.totalDegree ≤ 2) : ArithmeticActionCondition g Set.univ := by
  rcases hL g Set.univ h fun _ => ⟨0, fun _ _ _ => trivial⟩ with hl | ht | hd
  · exact Or.inl hl
  · exact Or.inr (Or.inl ht)
  · exact univInProof_38 hd

theorem univInProof_12 (hT : MatrixCondition_5) (hL : BinaryPolynomialTotalDegreeCondition_4) (hM : QuantitativeImpl) (f : BinaryPolynomial) (a b : ℤ) (ha : a * a = 1)
    (hb : b * b = 1) : ArithmeticActionCondition f Set.univ ∨ IsHomogeneousEvalCondition_2 f (finsuppEqAdd (binaryPolynomial_42 a b ha hb) '' arithmeticAbelianHeights_3) := by
  have ha' : (a : ℚ) * a = 1 := by exact_mod_cast ha
  have hb' : (b : ℚ) * b = 1 := by exact_mod_cast hb
  set σ := binaryPolynomial_42 a b ha hb
  have h0 : finsuppEqAdd σ 0 = 0 := by simp [σ, binaryPolynomialEqMul]
  have jInvInProof_2 : ArithmeticActionCondition (σ f) Set.univ → ArithmeticActionCondition f Set.univ := fun h =>
    (hT σ f Set.univ h0).2.2.2.2.2.1 (by simpa using h)
  rcases le_or_gt (σ f).totalDegree 2 with hd | hd
  · exact Or.inl (jInvInProof_2 (univInProof_34 hL hd))
  rcases hM (σ f) hd with hs | hs
  · refine Or.inr ((hT σ f arithmeticAbelianHeights_3 h0).2.2.2.2.2.2 (fun z => ⟨(a * z.1, b * z.2), ?_⟩) hs)
    simp only [σ, binaryPolynomialEqMul]
    push_cast
    rw [← mul_assoc, ← mul_assoc, ha', hb', one_mul, one_mul]
  · exact Or.inl (jInvInProof_2 (inlInr_117 (Set.subset_univ _) hs))

theorem mulSubsetBinaryPolynomial (a b : ℤ) (ha : a * a = 1) (hb : b * b = 1) :
    {z : ℚ × ℚ | 0 ≤ (a : ℚ) * z.1 ∧ 0 ≤ (b : ℚ) * z.2} ⊆ finsuppEqAdd (binaryPolynomial_42 a b ha hb) '' arithmeticAbelianHeights_3 := by
  have ha' : (a : ℚ) * a = 1 := by exact_mod_cast ha
  have hb' : (b : ℚ) * b = 1 := by exact_mod_cast hb
  intro z hz
  refine ⟨((a : ℚ) * z.1, (b : ℚ) * z.2), hz, ?_⟩
  rw [binaryPolynomialEqMul, ← mul_assoc, ← mul_assoc, ha', hb', one_mul, one_mul]

end CoeIdOfAlgHomTheory

open CoeIdOfAlgHomTheory in
theorem keyUniv : MatrixConditionQuantitativeCondition := by
  intro hS hT hL hM f
  have key : ∀ a b : ℤ, a * a = 1 → b * b = 1 →
      ArithmeticActionCondition f Set.univ ∨ IsHomogeneousEvalCondition_2 f {z : ℚ × ℚ | 0 ≤ (a : ℚ) * z.1 ∧ 0 ≤ (b : ℚ) * z.2} :=
    fun a b ha hb =>
      (univInProof_12 hT hL hM f a b ha hb).imp_right ((hS f).1 _ _ (mulSubsetBinaryPolynomial a b ha hb))
  rcases key 1 1 (by norm_num) (by norm_num) with h₁ | h₁
  · exact Or.inr h₁
  rcases key 1 (-1) (by norm_num) (by norm_num) with h₂ | h₂
  · exact Or.inr h₂
  rcases key (-1) 1 (by norm_num) (by norm_num) with h₃ | h₃
  · exact Or.inr h₃
  rcases key (-1) (-1) (by norm_num) (by norm_num) with h₄ | h₄
  · exact Or.inr h₄
  have hu := (hS f).2.1 _ _ ((hS f).2.1 _ _ ((hS f).2.1 _ _ h₁ h₂) h₃) h₄
  refine Or.inl ((hS f).1 _ _ (fun z _ => ?_) hu)
  rcases le_total 0 z.1 with h | h <;> rcases le_total 0 z.2 with h' | h' <;> simp [h, h']

end Arithmetic.Deduction.BinaryValues
