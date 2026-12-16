module
public import P.AbcPolynomialMethod.BinaryFormValueBounds.LogCondition
public import P.AbcPolynomialMethod.BinaryFormValueBounds.SqrtCondition
public import P.AbcPolynomialMethod.BinaryFormValueBounds.ComputableHT

@[expose] public section

noncomputable section
namespace Arithmetic.Roth

theorem nLeAdd_5 (n d t : ℕ) : n ≤ factorialInProof_27 n d t ∧ 3 ≤ factorialInProof_27 n d t ∧ 4 * (d + 2) ≤ factorialInProof_27 n d t := by
  unfold factorialInProof_27 factorialInProof_9
  generalize factorialInProof_5 (2 * (n - 1)) (arithmeticRoth_13 n d t) = a
  generalize arithmeticRoth_12 n d t = b
  generalize arithmeticRoth_13 n d t = c
  omega

theorem arithmeticRoth_93 {d : ℕ} {κ β C : ℝ} {F : MvPolynomial (Fin 2) ℤ} (h : DerivationLamCondition_2 d (κ + β) 0 C F) :
    DerivationLamCondition_2 d κ β C F := by
  intro x y hxy hm hH
  have e : (d : ℝ) - κ - β = d - (κ + β) - 0 := by ring
  rw [e]
  exact h x y hxy hm hH

theorem logLeTrans {d : ℕ} {κ β β' C : ℝ} {F : MvPolynomial (Fin 2) ℤ} (hC : 0 ≤ C) (hβ : β' ≤ β)
    (h : DerivationLamCondition_2 d κ β' C F) : DerivationLamCondition_2 d κ β C F := by
  intro x y hxy hm hH
  have hL := logNonneg_13 F
  have h0 : 0 ≤ Real.log (maxInProof_14 x y) := le_trans (mul_nonneg hC (by linarith)) hH
  have h1 := h x y hxy hm hH
  nlinarith [mul_nonneg (sub_nonneg.2 hβ) h0]

theorem admGt {adm : ℕ → ℕ → ℝ → Prop} {J₀ Q : ℕ → ℕ → ℕ}
    (hC : ∀ n d t : ℕ, 2 ≤ n → 3 ≤ d →
      IntegerPrimeVanishingCriterion (Fin 3) Unit (Fin 2) n 2 (factorialInProof_27 n d t) (J₀ n (factorialInProof_27 n d t)) (Q n (factorialInProof_27 n d t)))
    (hP : AdmFactorialCondition adm) (hL : MvPolynomialCondition_10) (hS : MvPolynomialCondition_9) :
    AdmMvPolynomialCondition adm fun n d t => arithmeticRoth_20 (arithmeticRoth_10 (J₀ n (factorialInProof_27 n d t)) (Q n (factorialInProof_27 n d t)) (factorialInProof_27 n d t)) d := by
  intro n d t hn hd κ hκ hβ F hF
  obtain ⟨K, h, e, t₀, hG, hN⟩ := hP n d t hn hd κ hκ hβ
  exact arithmeticRoth_93 (hS d _ _ hd
    (fun F' hF' ha => hL n d _ K h e t₀ _ _ _ hd hG hN (hC n d t hn hd) F' hF' ha) F hF)

theorem cardFinCardUnit_2 {B : ℕ → ℕ} (hB : CardCondition_5 B) (n d t : ℕ) (hn : 2 ≤ n) :
    IntegerPrimeVanishingCriterion (Fin 3) Unit (Fin 2) n 2 (factorialInProof_27 n d t) (B (factorialInProof_27 n d t)) (B (factorialInProof_27 n d t)) :=
  hB (Fin 3) Unit (Fin 2) n 2 (factorialInProof_27 n d t)
    (by rw [Fintype.card_fin]; exact (nLeAdd_5 n d t).2.1)
    (by rw [Fintype.card_unit]; have := (nLeAdd_5 n d t).2.1; omega)
    (by rw [Fintype.card_fin]; have := (nLeAdd_5 n d t).2.1; omega)
    (by omega) (nLeAdd_5 n d t).1 (by have := (nLeAdd_5 n d t).2.1; omega)

theorem existsNatOneDivLtCastNonneg {C : ℕ → ℕ → ℕ → ℕ} (h : RangeConditionMvPolynomialCondition_2 C) : RangeConditionMvPolynomialCondition := by
  intro n d hn hd β hβ _
  obtain ⟨t, ht⟩ := exists_nat_one_div_lt hβ
  exact ⟨C n d t, fun κ hκ admInProof_2 F hF =>
    logLeTrans (Nat.cast_nonneg _) ht.le (h n d t hn hd κ hκ (by linarith) F hF)⟩

theorem existsNatOneDivLtLtOfLeOfLt {C : ℕ → ℕ → ℕ} (h : RothThresholds C) : ArithmeticRothCondition_16 := by
  intro d hd ε hε _
  obtain ⟨t, ht⟩ := exists_nat_one_div_lt hε
  refine ⟨C d t, fun f hf hirr α hα x y hy hY => ?_⟩
  have h1 : (1 : ℝ) ≤ y := by exact_mod_cast hy
  exact lt_of_le_of_lt (Real.rpow_le_rpow_of_exponent_le h1 (by linarith)) (h d t hd f hf hirr α hα x y hy hY)

theorem existsCardFinCardUnit_2 {constantSizeCImpl : ℕ → ℕ} (hM : ComputableMonotoneCondition) (hC : CardConstantSizeCCondition constantSizeCImpl) (n k : ℕ) (hn : 0 < n) (hnk : n ≤ k)
    (hk : 3 ≤ k) : ∃ J₀ Q : ℕ, IntegerPrimeVanishingCriterion (Fin 3) Unit (Fin 2) n 2 k J₀ Q := by
  obtain ⟨𝒯, hT, h⟩ := hC (Fin 3) Unit (Fin 2) n 2 k (by rw [Fintype.card_fin]; omega)
    (by rw [Fintype.card_unit]; omega) (by rw [Fintype.card_fin]; omega) hn hnk (by omega)
  obtain ⟨J₀, Q, hH⟩ := existsNilCons hM 𝒯 fun T hT' => (hT T hT').1
  exact ⟨_, _, h J₀ Q hH⟩

theorem factorialBound_59 {constantSizeCImpl : ℕ → ℕ} (hM : ComputableMonotoneCondition) (hC : CardConstantSizeCCondition constantSizeCImpl) :
    ∃ J₀ Q : ℕ → ℕ → ℕ, ∀ n d t : ℕ, 2 ≤ n → 3 ≤ d →
      IntegerPrimeVanishingCriterion (Fin 3) Unit (Fin 2) n 2 (factorialInProof_27 n d t) (J₀ n (factorialInProof_27 n d t)) (Q n (factorialInProof_27 n d t)) := by
  choose! J₀ Q isCoprimeIdeal_4 using existsCardFinCardUnit_2 hM hC
  exact ⟨J₀, Q, fun n d t hn _ => isCoprimeIdeal_4 n _ (by omega) (nLeAdd_5 n d t).1 (nLeAdd_5 n d t).2.1⟩

theorem admGt_6 {constantSizeCImpl : ℕ → ℕ} (hM : ComputableMonotoneCondition) (hC : CardConstantSizeCCondition constantSizeCImpl) (hPCImpl : AdmFactorialCondition IsRothExponentAdmissible)
    (hL : MvPolynomialCondition_10) (hS : MvPolynomialCondition_9) (hR : LogCondition_13) : ArithmeticRothCondition_16 := by
  obtain ⟨J₀, Q, hk⟩ := factorialBound_59 hM hC
  exact existsNatOneDivLtLtOfLeOfLt (hR _ (admGt hk hPCImpl hL hS))

theorem admGt_3 {constantSizeCImpl : ℕ → ℕ} (hM : ComputableMonotoneCondition) (hC : CardConstantSizeCCondition constantSizeCImpl) (hP : RangeConditionCondition) (hL : MvPolynomialCondition_10)
    (hS : MvPolynomialCondition_9) : RangeConditionMvPolynomialCondition := by
  obtain ⟨J₀, Q, hk⟩ := factorialBound_59 hM hC
  exact existsNatOneDivLtCastNonneg (admGt hk hP hL hS)

theorem admGt_10 {B : ℕ → ℕ} (hB : CardCondition_5 B) (hP : RangeConditionCondition) (hL : MvPolynomialCondition_10) (hS : MvPolynomialCondition_9) :
    RangeConditionMvPolynomialCondition_2 (factorialInProof_103 B) :=
  admGt (J₀ := fun _ k => B k) (Q := fun _ k => B k) (fun n d t hn _ => cardFinCardUnit_2 hB n d t hn)
    hP hL hS

theorem admGt_4 {B : ℕ → ℕ} (hB : CardCondition_5 B) (hPCImpl : AdmFactorialCondition IsRothExponentAdmissible) (hL : MvPolynomialCondition_10)
    (hS : MvPolynomialCondition_9) (hR : LogCondition_13) : RothThresholds (logInProof_40 (factorialInProof_103 B)) :=
  hR _ (admGt (J₀ := fun _ k => B k) (Q := fun _ k => B k)
    (fun n d t hn _ => cardFinCardUnit_2 hB n d t hn) hPCImpl hL hS)

def ComputableCondition_113 : Prop := ∀ B : ℕ → ℕ, Computable B →
  Computable (fun a : ℕ × ℕ × ℕ => factorialInProof_103 B a.1 a.2.1 a.2.2) ∧
    Computable (fun a : ℕ × ℕ => logInProof_40 (factorialInProof_103 B) a.1 a.2)

theorem admGt_5 {B : ℕ → ℕ} (hB : CardCondition_5 B) (cBImpl : Computable B) (hc : ComputableCondition_113)
    (hPCImpl : AdmFactorialCondition IsRothExponentAdmissible) (hL : MvPolynomialCondition_10) (hS : MvPolynomialCondition_9) (hR : LogCondition_13) : ComputableCondition_21 :=
  ⟨_, (hc B cBImpl).2, admGt_4 hB hPCImpl hL hS hR⟩

theorem admGt_8 {B : ℕ → ℕ} (hB : CardCondition_5 B) (cBImpl : Computable B) (hc : ComputableCondition_113) (hP : RangeConditionCondition)
    (hL : MvPolynomialCondition_10) (hS : MvPolynomialCondition_9) : ComputableCondition_27 :=
  ⟨_, (hc B cBImpl).1, admGt_10 hB hP hL hS⟩

end Arithmetic.Roth
