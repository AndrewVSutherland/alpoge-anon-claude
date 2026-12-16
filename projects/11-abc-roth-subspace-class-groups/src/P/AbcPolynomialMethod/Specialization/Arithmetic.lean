import P.AbcPolynomialMethod.AbcStatements.SharpInequalityAt
import P.EffectiveVojtaInequality.VojtaBoundAssembly.FoundationsLemmas
import P.AbcPolynomialMethod.NumberFieldAbcTriples.InrInlEqInr

noncomputable section
namespace ExplicitBounds.NumberFieldAbc.NumberFieldAbelianVarietyCondition.ArithmeticCondition_3
open Arithmetic ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial _root_.NumberField Module _root_.AbcStatement
  Height V V.EffectiveForm
open Fintype (card)

section HyperbolicUniformPointsCondition
variable {F : Type} [Field F] [NumberField F] {G : ℕ → ℕ}

private theorem valueNonneg_123 (x : F) : 0 ≤ ht x :=
  div_nonneg (zero_le_logHeight₁ x) (Nat.cast_nonneg _)

private theorem powLeMul_16 (x : F) (m : ℕ) : ht (x ^ m) ≤ m * ht x := by
  induction m with
  | zero => simp [AbcStatement.ht]
  | succ m ih =>
    rw [pow_succ]
    have := AbcToolkit.AlgOfSizeQuotOfSizeCondition.mulLeAdd_2 (x ^ m) x
    push_cast
    linarith

private theorem sumLeCard_2 {ι : Type} (s : Finset ι) (y : ι → F) :
    ht (∑ i ∈ s, y i) ≤ ∑ i ∈ s, (Real.log 2 + ht (y i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [AbcToolkit.AlgOfSizeQuotOfSizeCondition.valueEqZero_19]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have := AbcToolkit.AlgOfSizeQuotOfSizeCondition.addLeLog_2 (y a) (∑ i ∈ s, y i)
    linarith

private theorem derivationLeCard (hQ : Arithmetic.V.EffectiveForm.NumberFieldQuotOfSizeCondition G) {γ ι : Type} [Fintype γ]
    [Fintype ι] {g : ℕ}
    {P : MvPolynomial (γ ⊕ ι) ℤ} (hP : Bounded g P) (c : γ → F) (x : ι → F) :
    ht (mvPolynomialInProof_13 c x P) ≤ G g * (1 + (∑ j, ht (c j) + ∑ l, ht (x l))) := by
  have h1 : Bounded g (1 : MvPolynomial (γ ⊕ ι) ℤ) := ⟨by simp, by simp [Nat.one_le_two_pow]⟩
  have h := hQ g F (γ ⊕ ι) (Sum.elim c x) (mvPolynomialInProof_13 c x P) ⟨P, 1, hP, h1, by simp, by
    rw [map_one, one_mul]; rfl⟩
  simpa [Fintype.sum_sum_type] using h

private theorem cardBound_98 (hQ : Arithmetic.V.EffectiveForm.NumberFieldQuotOfSizeCondition G) {γ ι : Type} [Fintype γ]
    [Fintype ι] {g : ℕ}
    {P : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)} (hP : NatDegreeBoundedDegreeCondition g P) (c : γ → F) (x : ι → F)
    (ϑ : F) : ht (evalMvPolynomial c x ϑ P) ≤
      (g + 1) * (Real.log 2 + G g * (1 + (∑ j, ht (c j) + ∑ l, ht (x l))) + g * ht ϑ) := by
  unfold evalMvPolynomial
  rw [Polynomial.eval₂_eq_sum_range]
  refine (sumLeCard_2 _ _).trans ?_
  have hValuePos_4 := valueNonneg_123 ϑ
  have hS : 0 ≤ ∑ j, ht (c j) + ∑ l, ht (x l) :=
    add_nonneg (Finset.sum_nonneg fun j _ => valueNonneg_123 _)
        (Finset.sum_nonneg fun l _ => valueNonneg_123 _)
  have differentiableOnEqExp : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hX : 0 ≤ Real.log 2 + G g * (1 + (∑ j, ht (c j) + ∑ l, ht (x l))) + g * ht ϑ := by
    positivity
  calc ∑ i ∈ Finset.range (P.natDegree + 1),
        (Real.log 2 + ht (mvPolynomialInProof_13 c x (P.coeff i) * ϑ ^ i))
      ≤ ∑ _i ∈ Finset.range (P.natDegree + 1),
          (Real.log 2 + G g * (1 + (∑ j, ht (c j) + ∑ l, ht (x l))) + g * ht ϑ) := by
        refine Finset.sum_le_sum fun i hi => ?_
        have h1 := AbcToolkit.AlgOfSizeQuotOfSizeCondition.mulLeAdd_2 (mvPolynomialInProof_13 c x (P.coeff i)) (ϑ ^ i)
        have h2 := derivationLeCard hQ (hP.2 i) c x
        have h3 := powLeMul_16 ϑ i
        have hi' : (i : ℝ) ≤ g := by
          have := Finset.mem_range.1 hi
          have := hP.1
          exact_mod_cast (by omega : i ≤ g)
        have h4 : (i : ℝ) * ht ϑ ≤ g * ht ϑ := mul_le_mul_of_nonneg_right hi' hValuePos_4
        linarith
    _ = (P.natDegree + 1 : ℕ) * (Real.log 2 + G g *
        (1 + (∑ j, ht (c j) + ∑ l, ht (x l))) + g * ht ϑ) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ ≤ _ := by
        refine mul_le_mul_of_nonneg_right ?_ hX
        have := hP.1
        push_cast
        exact_mod_cast (by omega : P.natDegree + 1 ≤ g + 1)

end HyperbolicUniformPointsCondition

def arithmeticInProof_111 (G : ℕ → ℕ) (g : ℕ) : ℕ :=
  (g + 1) * (1 + G g * (1 + g + g * g) + g * g) + G g * (1 + g + g * g)

theorem derivationLeMul {F : Type} [Field F] [NumberField F] {G : ℕ → ℕ}
    (hQ : Arithmetic.V.EffectiveForm.NumberFieldQuotOfSizeCondition G)
    {γ ι : Type} [Fintype γ] [Fintype ι] {g : ℕ} {D : MvPolynomial (γ ⊕ ι) ℤ}
    {P : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)} (hD : Bounded g D) (hP : NatDegreeBoundedDegreeCondition g P)
    (hγ : card γ ≤ g) (hι : card ι ≤ g) (c : γ → F) (x : ι → F) (ϑ : F) (J : ℝ) (hJImpl : 1 ≤ J)
    (hc : ∀ j, ht (c j) ≤ J) (hx : ∀ l, ht (x l) ≤ g * J) (hValuePos_4 : ht ϑ ≤ g * J) :
    ht (evalMvPolynomial c x ϑ P / mvPolynomialInProof_13 c x D) ≤ arithmeticInProof_111 G g * J := by
  have hJ0Impl : 0 ≤ J := by linarith
  have hg0 : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  have hγ' : (card γ : ℝ) ≤ g := by exact_mod_cast hγ
  have hι' : (card ι : ℝ) ≤ g := by exact_mod_cast hι
  have hSc : ∑ j, ht (c j) ≤ g * J := by
    calc ∑ j, ht (c j) ≤ ∑ _j : γ, J := Finset.sum_le_sum fun j _ => hc j
      _ = card γ * J := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ g * J := mul_le_mul_of_nonneg_right hγ' hJ0Impl
  have hSLeStep : ∑ l, ht (x l) ≤ g * (g * J) := by
    calc ∑ l, ht (x l) ≤ ∑ _l : ι, (g : ℝ) * J := Finset.sum_le_sum fun l _ => hx l
      _ = card ι * (g * J) := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ g * (g * J) := mul_le_mul_of_nonneg_right hι' (by positivity)
  have hA : 1 + (∑ j, ht (c j) + ∑ l, ht (x l)) ≤ (1 + g + g * g) * J := by nlinarith
  have hG0Impl : (0 : ℝ) ≤ G g := Nat.cast_nonneg _
  have encodeInProof_10 := mul_le_mul_of_nonneg_left hA hG0Impl
  have hD' := derivationLeCard hQ hD c x
  have hR := cardBound_98 hQ hP c x ϑ
  have differentiableOnEqExp : Real.log 2 ≤ 1 := by
    have := Real.log_two_lt_d9
    linarith
  have hMulEqMulLeMulOfNonnegLeft_7 : (g : ℝ) * ht ϑ ≤ g * (g * J) := mul_le_mul_of_nonneg_left hValuePos_4 hg0
  have hinImpl : Real.log 2 + G g * (1 + (∑ j, ht (c j) + ∑ l, ht (x l))) + g * ht ϑ ≤
      (1 + G g * (1 + g + g * g) + g * g) * J := by nlinarith
  have hR' :
      ht (evalMvPolynomial c x ϑ P) ≤ (g + 1) * ((1 + G g * (1 + g + g * g) + g * g) * J) :=
    hR.trans (mul_le_mul_of_nonneg_left hinImpl (by positivity))
  calc ht (evalMvPolynomial c x ϑ P / mvPolynomialInProof_13 c x D)
        ≤ ht (evalMvPolynomial c x ϑ P) + ht (mvPolynomialInProof_13 c x D) :=
        AbcToolkit.AlgOfSizeQuotOfSizeCondition.logBound_11 _ _
    _ ≤ (g + 1) * ((1 + G g * (1 + g + g * g) + g * g) * J) + G g * ((1 + g + g * g) * J) :=
        add_le_add hR' (hD'.trans encodeInProof_10)
    _ = arithmeticInProof_111 G g * J := by unfold arithmeticInProof_111; push_cast; ring

end ExplicitBounds.NumberFieldAbc.NumberFieldAbelianVarietyCondition.ArithmeticCondition_3
