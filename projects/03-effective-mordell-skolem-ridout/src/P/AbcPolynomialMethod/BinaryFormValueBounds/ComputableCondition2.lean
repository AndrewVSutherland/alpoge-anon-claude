module
public import P.AbcPolynomialMethod.BinaryFormValueBounds.SqrtConditionCondition
public import P.AbcPolynomialMethod.BinaryFormValueBounds.SqrtCondition
public import P.AbcPolynomialMethod.BinaryFormValueBounds.ComputableHT

@[expose] public section

noncomputable section
namespace Arithmetic.Roth

theorem nLePow_16 (n d t : ℕ) :
    n ≤ factorialInProof_37 n d t ∧ 3 ≤ factorialInProof_37 n d t ∧ 2 * arithmeticRoth_23 n d t ^ 2 + 7 ≤ factorialInProof_37 n d t := by
  have h : n ≤ factorialInProof_27 n d t := by
    unfold factorialInProof_27 factorialInProof_9
    generalize factorialInProof_5 (2 * (n - 1)) (arithmeticRoth_13 n d t) = a
    generalize arithmeticRoth_12 n d t = b
    generalize arithmeticRoth_13 n d t = c
    omega
  unfold factorialInProof_37
  generalize arithmeticRoth_23 n d t ^ 2 = a
  generalize factorialInProof_27 n d t = b at h ⊢
  generalize (d + 2 * arithmeticRoth_24 d t + 2) ^ 8 = c
  refine ⟨?_, by omega, by omega⟩
  nlinarith

theorem cardBound_269 (n d t : ℕ) :
    Fintype.card (ArithmeticRothCarrier (arithmeticRoth_23 n d t ^ 2 + 1)) ≤ factorialInProof_37 n d t ∧
      Fintype.card (ArithmeticRothCarrier_2 (arithmeticRoth_23 n d t ^ 2 + 1)) ≤ factorialInProof_37 n d t ∧
      Fintype.card (ArithmeticRothCarrier_3 (arithmeticRoth_23 n d t ^ 2 + 1)) ≤ factorialInProof_37 n d t := by
  have hk := (nLePow_16 n d t).2.2
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  generalize arithmeticRoth_23 n d t ^ 2 = a at hk ⊢
  omega

theorem logMax_15 {n d : ℕ} {κ β β' C : ℝ} {F : MvPolynomial (Fin 2) ℤ} (hC : 0 ≤ C) (hβ : β' ≤ β)
    (h : IsCoprimeLogCondition_2 n d κ β' C F) : IsCoprimeLogCondition_2 n d κ β C F := by
  intro x y hxy hm hH
  have hL := logNonneg_13 F
  have h0 : 0 ≤ Real.log (maxInProof_14 x y) := le_trans (mul_nonneg hC (by linarith)) hH
  have h1 := h x y hxy hm hH
  nlinarith [mul_nonneg (sub_nonneg.2 hβ) h0]

theorem logMax_13 {n d : ℕ} {κ β β' C : ℝ} {F : MvPolynomial (Fin 2) ℤ} (hC : 0 ≤ C) (hβ : β' ≤ β)
    (h : PrimeIsCoprimeCondition_2 n d κ β' C F) : PrimeIsCoprimeCondition_2 n d κ β C F := by
  intro S hS x y hxy hm hH
  have hL := logNonneg_13 F
  have h0 : 0 ≤ Real.log (maxInProof_14 x y) := le_trans (mul_nonneg hC (by linarith)) hH
  have h1 := h S hS x y hxy hm hH
  nlinarith [mul_nonneg (sub_nonneg.2 hβ) h0]

theorem inlLog_3 {n d : ℕ} {κ β β' C : ℝ} {F : MvPolynomial (Fin 2) ℤ} (hC : 0 ≤ C) (hβ : β' ≤ β)
    (h : PrimeIsCoprimeCondition_3 n d κ β' C F) : PrimeIsCoprimeCondition_3 n d κ β C F := by
  intro S hS x y hxy hm hValuationIdentity_2
  rcases h S hS x y hxy hm hValuationIdentity_2 with h1 | h1
  · exact Or.inl h1
  · by_cases hH : C * (1 + Real.log (IsOpenIsConnectedCondition F)) ≤ Real.log (maxInProof_14 x y)
    · have hL := logNonneg_13 F
      have h0 : 0 ≤ Real.log (maxInProof_14 x y) := le_trans (mul_nonneg hC (by linarith)) hH
      exact Or.inr (by nlinarith [mul_nonneg (sub_nonneg.2 hβ) h0])
    · exact Or.inl (not_le.mp hH)

theorem logMax_17 {n d : ℕ} {κ β C : ℝ} {F : MvPolynomial (Fin 2) ℤ} (hC : 1 ≤ C)
    (hneg : (d : ℝ) - κ - 2 * β < 0) : IsCoprimeLogCondition_2 n d κ β C F := by
  intro x y _ _ hH
  have hL := logNonneg_13 F
  have h0 : 0 < Real.log (maxInProof_14 x y) := by nlinarith
  have hN : 0 ≤ heightOneSpectrumValuation (n - 1) (optionEquivLeftEqAeval_2 F x y) := Finset.sum_nonneg fun l hl =>
    mul_nonneg (Nat.cast_nonneg _)
      (Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primeFactors hl).one_lt.le))
  nlinarith [mul_neg_of_neg_of_pos hneg h0]

theorem existsNatOneDivLtLogMax {C : ℕ → ℕ → ℕ → ℕ} (h : MvPolynomialCondition_17 C) : MvPolynomialCondition_27 := by
  intro n d hn hd β hβ _
  obtain ⟨t, ht⟩ := exists_nat_one_div_lt hβ
  exact ⟨C n d t, fun κ hκ F hF => logMax_15 (Nat.cast_nonneg _) ht.le (h n d t hn hd κ hκ F hF)⟩

theorem existsNatOneDivLtLogMax_2 {C : ℕ → ℕ → ℕ → ℕ} (h : MvPolynomialCondition_15 C) : MvPolynomialCondition_32 := by
  intro n d hn hd β hβ _
  obtain ⟨t, ht⟩ := exists_nat_one_div_lt hβ
  exact ⟨C n d t, fun κ hκ F hF => logMax_13 (Nat.cast_nonneg _) ht.le (h n d t hn hd κ hκ F hF)⟩

theorem existsNatOneDivLtInlLog {C : ℕ → ℕ → ℕ → ℕ} (h : MvPolynomialCondition_14 C) : MvPolynomialCondition_33 := by
  intro n d hn hd β hβ _
  obtain ⟨t, ht⟩ := exists_nat_one_div_lt hβ
  exact ⟨C n d t, fun κ hκ F hF => inlLog_3 (Nat.cast_nonneg _) ht.le (h n d t hn hd κ hκ F hF)⟩

theorem existsNatOneDivLtLtOfLeOfLt_2 {C : ℕ → ℕ → ℕ} (h : RidoutWith C) : RidoutBoundCondition := by
  intro d hd ε hε _
  obtain ⟨t, ht⟩ := exists_nat_one_div_lt hε
  refine ⟨C d t, fun f hf hirr α hα S hS x y hx hy hxy hY => ?_⟩
  have h1 : (1 : ℝ) ≤ y := by exact_mod_cast hy
  exact lt_of_le_of_lt (Real.rpow_le_rpow_of_exponent_le h1 (by linarith))
    (h d t hd f hf hirr α hα S hS x y hx hy hxy hY)

theorem existsNatOneDivLtPrimeFactors {C : ℕ → ℕ} (h : ArithmeticRothCondition_17 C) : ArithmeticRothCondition_19 := by
  intro ε hε
  obtain ⟨t, ht⟩ := exists_nat_one_div_lt hε
  refine ⟨C t, fun a b c ha hb hab hc hC => ?_⟩
  have hr : (1 : ℝ) ≤ ((∏ p ∈ (a * b * c).primeFactors, p : ℕ) : ℝ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.2
      (Finset.prod_ne_zero_iff.2 fun p hp => (Nat.prime_of_mem_primeFactors hp).ne_zero)
  exact lt_of_lt_of_le (h t a b c ha hb hab hc hC) (Real.rpow_le_rpow_of_exponent_le hr (by linarith))

theorem admGt_9 {adm : ℕ → ℕ → ℝ → Prop} {J₀ Q : ℕ → ℕ → ℕ → ℕ}
    (hC : ∀ n d t : ℕ, 2 ≤ n → 3 ≤ d →
      IntegerPrimeVanishingCriterion (ArithmeticRothCarrier (arithmeticRoth_23 n d t ^ 2 + 1)) (ArithmeticRothCarrier_2 (arithmeticRoth_23 n d t ^ 2 + 1)) (ArithmeticRothCarrier_3 (arithmeticRoth_23 n d t ^ 2 + 1))
        n 2 (factorialInProof_37 n d t) (J₀ n d t) (Q n d t))
    (hP : AdmFactorialCondition_2 adm) (hL : MvPolynomialCondition_18) (hS : MvPolynomialCondition_28) :
    AdmMvPolynomialCondition_4 adm fun n d t => arithmeticRoth_20 (arithmeticRoth_10 (J₀ n d t) (Q n d t) (factorialInProof_37 n d t)) d := by
  intro n d t hn hd κ hκ F hF
  by_cases hβ : 2 * (1 / ((t : ℝ) + 1)) ≤ d - κ
  swap
  · exact logMax_17 (by unfold arithmeticRoth_20; exact_mod_cast Nat.one_le_iff_ne_zero.2 (by positivity))
      (by linarith)
  obtain ⟨K, h, e, t₀, hG, hN⟩ := hP n d t hn hd κ hκ hβ
  exact hS n d _ κ _ hd
    (fun F' hF' ha => hL n d _ _ K h e t₀ _ _ κ _ hd hG hN (hC n d t hn hd) F' hF' ha) F hF

theorem existsCardBoundHT {constantSizeCImpl : ℕ → ℕ} (hM : ComputableMonotoneCondition) (hC : CardConstantSizeCCondition constantSizeCImpl) (n d t : ℕ) (hn : 0 < n) :
    ∃ J₀ Q : ℕ, IntegerPrimeVanishingCriterion (ArithmeticRothCarrier (arithmeticRoth_23 n d t ^ 2 + 1)) (ArithmeticRothCarrier_2 (arithmeticRoth_23 n d t ^ 2 + 1))
      (ArithmeticRothCarrier_3 (arithmeticRoth_23 n d t ^ 2 + 1)) n 2 (factorialInProof_37 n d t) J₀ Q := by
  have hk := nLePow_16 n d t
  have hc := cardBound_269 n d t
  obtain ⟨𝒯, hT, h⟩ := hC (ArithmeticRothCarrier _) (ArithmeticRothCarrier_2 _) (ArithmeticRothCarrier_3 _) n 2 (factorialInProof_37 n d t) hc.1 hc.2.1 hc.2.2 hn
    hk.1 (by omega)
  obtain ⟨J₀, Q, hH⟩ := existsNilCons hM 𝒯 fun T hT' => (hT T hT').1
  exact ⟨_, _, h J₀ Q hH⟩

theorem arithmeticRoth_123 {adm hMulVecLinIdentity : ℕ → ℕ → ℝ → Prop} {C : ℕ → ℕ → ℕ → ℕ} (hA : ∀ n d κ, hMulVecLinIdentity n d κ → adm n d κ)
    (h : AdmMvPolynomialCondition_4 adm C) : AdmMvPolynomialCondition_4 hMulVecLinIdentity C :=
  fun n d t hn hd κ hκ F hF => h n d t hn hd κ (hA n d κ hκ) F hF

theorem arithmeticRoth_117 {adm hMulVecLinIdentity : ℕ → ℕ → ℝ → Prop} {C : ℕ → ℕ → ℕ → ℕ} (hA : ∀ n d κ, hMulVecLinIdentity n d κ → adm n d κ)
    (h : AdmMvPolynomialCondition_2 adm C) : AdmMvPolynomialCondition_2 hMulVecLinIdentity C :=
  fun n d t hn hd κ hκ F hF => h n d t hn hd κ (hA n d κ hκ) F hF

theorem admGt_2 {constantSizeCImpl : ℕ → ℕ} (hM : ComputableMonotoneCondition) (hC : CardConstantSizeCCondition constantSizeCImpl) (hP : ArithmeticRothCondition_23) (hL : MvPolynomialCondition_18)
    (hS : MvPolynomialCondition_28) (hCS : AdmCondition_3) (symplecticGroupInProof_18 : AdmCondition_2) (hR : SqrtConditionRidoutWithCondition) (hA : SqrtConditionCondition_2) (hK : SqrtConditionCondition_4) :
    MvPolynomialCondition_27 ∧ MvPolynomialCondition_32 ∧ MvPolynomialCondition_33 ∧ RidoutBoundCondition ∧ ArithmeticRothCondition_19 := by
  choose! J₀ Q isCoprimeIdeal_4 using existsCardBoundHT hM hC
  have h := admGt_9 (J₀ := J₀) (Q := Q) (fun n d t hn _ => isCoprimeIdeal_4 n d t (by omega)) hP hL hS
  have hs := hCS _ _ h
  exact ⟨existsNatOneDivLtLogMax h, existsNatOneDivLtLogMax_2 hs, existsNatOneDivLtInlLog (symplecticGroupInProof_18 _ _ hs), existsNatOneDivLtLtOfLeOfLt_2 (hR _ (arithmeticRoth_117 hK hs)),
    existsNatOneDivLtPrimeFactors (hA _ (arithmeticRoth_123 hK h))⟩

theorem sqrtCondition_8 {constantSizeCImpl : ℕ → ℕ} (hM : ComputableMonotoneCondition) (hC : CardConstantSizeCCondition constantSizeCImpl) (hP : AdmFactorialCondition_2 SqrtCondition)
    (hL : MvPolynomialCondition_18) (hS : MvPolynomialCondition_28) (hCS : AdmCondition_3) (symplecticGroupInProof_18 : AdmCondition_2) (hR : SqrtConditionRidoutWithCondition) (hA : SqrtConditionCondition_2) :
    (∃ C : ℕ → ℕ → ℕ → ℕ, AdmMvPolynomialCondition_4 SqrtCondition C ∧ AdmMvPolynomialCondition_2 SqrtCondition C ∧ AdmMvPolynomialCondition_3 SqrtCondition C) ∧
      RidoutBoundCondition ∧ ArithmeticRothCondition_19 := by
  choose! J₀ Q isCoprimeIdeal_4 using existsCardBoundHT hM hC
  have h := admGt_9 (J₀ := J₀) (Q := Q) (fun n d t hn _ => isCoprimeIdeal_4 n d t (by omega)) hP hL hS
  have hs := hCS _ _ h
  exact ⟨⟨_, h, hs, symplecticGroupInProof_18 _ _ hs⟩, existsNatOneDivLtLtOfLeOfLt_2 (hR _ hs), existsNatOneDivLtPrimeFactors (hA _ h)⟩

theorem ridoutWith {B : ℕ → ℕ} (hB : CardCondition_5 B) (hP : ArithmeticRothCondition_23) (hL : MvPolynomialCondition_18)
    (hS : MvPolynomialCondition_28) (hCS : AdmCondition_3) (symplecticGroupInProof_18 : AdmCondition_2) (hR : SqrtConditionRidoutWithCondition) (hA : SqrtConditionCondition_2) (hK : SqrtConditionCondition_4) :
    MvPolynomialCondition_17 (factorialInProof_72 B) ∧ MvPolynomialCondition_15 (factorialInProof_72 B) ∧ MvPolynomialCondition_14 (factorialInProof_72 B) ∧ RidoutWith (logInProof_48 (factorialInProof_72 B)) ∧
      ArithmeticRothCondition_17 (arithmeticRoth_52 (factorialInProof_72 B)) := by
  have h : MvPolynomialCondition_17 (factorialInProof_72 B) := admGt_9 (J₀ := fun n d t => B (factorialInProof_37 n d t))
    (Q := fun n d t => B (factorialInProof_37 n d t))
    (fun n d t hn _ => hB _ _ _ n 2 (factorialInProof_37 n d t) (cardBound_269 n d t).1 (cardBound_269 n d t).2.1
      (cardBound_269 n d t).2.2 (by omega) (nLePow_16 n d t).1 (by have := (nLePow_16 n d t).2.1; omega))
    hP hL hS
  have hs := hCS _ _ h
  exact ⟨h, hs, symplecticGroupInProof_18 _ _ hs, hR _ (arithmeticRoth_117 hK hs), hA _ (arithmeticRoth_123 hK h)⟩

theorem cardBound_267 {B : ℕ → ℕ} (hB : CardCondition_5 B) (n d t : ℕ) (hn : 2 ≤ n) :
    IntegerPrimeVanishingCriterion (ArithmeticRothCarrier (arithmeticRoth_23 n d t ^ 2 + 1)) (ArithmeticRothCarrier_2 (arithmeticRoth_23 n d t ^ 2 + 1)) (ArithmeticRothCarrier_3 (arithmeticRoth_23 n d t ^ 2 + 1))
      n 2 (factorialInProof_37 n d t) (B (factorialInProof_37 n d t)) (B (factorialInProof_37 n d t)) :=
  hB _ _ _ n 2 (factorialInProof_37 n d t) (cardBound_269 n d t).1 (cardBound_269 n d t).2.1 (cardBound_269 n d t).2.2
    (by omega) (nLePow_16 n d t).1 (by have := (nLePow_16 n d t).2.1; omega)

theorem sqrtConditionRidoutWith {B : ℕ → ℕ} (hB : CardCondition_5 B) (hP : AdmFactorialCondition_2 SqrtCondition) (hL : MvPolynomialCondition_18)
    (hS : MvPolynomialCondition_28) (hCS : AdmCondition_3) (symplecticGroupInProof_18 : AdmCondition_2) (hR : SqrtConditionRidoutWithCondition) (hA : SqrtConditionCondition_2) :
    AdmMvPolynomialCondition_4 SqrtCondition (factorialInProof_72 B) ∧ AdmMvPolynomialCondition_2 SqrtCondition (factorialInProof_72 B) ∧ AdmMvPolynomialCondition_3 SqrtCondition (factorialInProof_72 B) ∧
      RidoutWith (logInProof_48 (factorialInProof_72 B)) ∧ ArithmeticRothCondition_17 (arithmeticRoth_52 (factorialInProof_72 B)) := by
  have h : AdmMvPolynomialCondition_4 SqrtCondition (factorialInProof_72 B) := admGt_9 (J₀ := fun n d t => B (factorialInProof_37 n d t))
    (Q := fun n d t => B (factorialInProof_37 n d t)) (fun n d t hn _ => cardBound_267 hB n d t hn) hP hL hS
  have hs := hCS _ _ h
  exact ⟨h, hs, symplecticGroupInProof_18 _ _ hs, hR _ hs, hA _ h⟩

def ComputableCondition_123 : Prop := ∀ B : ℕ → ℕ, Computable B →
  Computable (fun a : ℕ × ℕ × ℕ => factorialInProof_72 B a.1 a.2.1 a.2.2) ∧
    Computable (fun a : ℕ × ℕ => logInProof_48 (factorialInProof_72 B) a.1 a.2)

theorem ridoutWith_2 {B : ℕ → ℕ} (hB : CardCondition_5 B) (cBImpl : Computable B) (hc : ComputableCondition_123)
    (hP : ArithmeticRothCondition_23) (hL : MvPolynomialCondition_18) (hS : MvPolynomialCondition_28) (hCS : AdmCondition_3) (symplecticGroupInProof_18 : AdmCondition_2)
    (hR : SqrtConditionRidoutWithCondition) (hA : SqrtConditionCondition_2) (hK : SqrtConditionCondition_4) : ComputableCondition_88 ∧ ComputableCondition_66 ∧ ComputableRidoutWithCondition := by
  obtain ⟨h1, -, h3, h4, -⟩ := ridoutWith hB hP hL hS hCS symplecticGroupInProof_18 hR hA hK
  exact ⟨⟨_, (hc B cBImpl).1, h1⟩, ⟨_, (hc B cBImpl).1, h3⟩, ⟨_, (hc B cBImpl).2, h4⟩⟩

theorem logGt_5 {B : ℕ → ℕ} (hB : CardCondition_5 B) (hP : AdmFactorialCondition_2 SqrtCondition) (hL : MvPolynomialCondition_18)
    (hS : MvPolynomialCondition_28) (hCS : AdmCondition_3) (symplecticGroupInProof_18 : AdmCondition_2) (hR : SqrtConditionRidoutWithCondition) (hA : SqrtConditionCondition_2) (hTB : SqrtConditionLogCondition) :
    MvPolynomialCondition_25 logInProof_29 (fun d t => factorialInProof_72 B (logInProof_29 d t) d (arithmeticRoth_9 t)) ∧
      MvPolynomialCondition_16 logInProof_29 (fun d t => factorialInProof_72 B (logInProof_29 d t) d (arithmeticRoth_9 t)) := by
  obtain ⟨h1, h2, -⟩ := sqrtConditionRidoutWith hB hP hL hS hCS symplecticGroupInProof_18 hR hA
  exact hTB _ h1 h2

theorem arithmeticRoth_78 {B : ℕ → ℕ} (hB : CardCondition_5 B) (cBImpl : Computable B) (hc : ComputableCondition_123)
    (hP : AdmFactorialCondition_2 SqrtCondition) (hL : MvPolynomialCondition_18) (hS : MvPolynomialCondition_28) (hCS : AdmCondition_3) (symplecticGroupInProof_18 : AdmCondition_2)
    (hR : SqrtConditionRidoutWithCondition) (hA : SqrtConditionCondition_2) : ComputableSqrtConditionCondition ∧ ComputableRidoutWithCondition := by
  obtain ⟨h1, -, -, h4, -⟩ := sqrtConditionRidoutWith hB hP hL hS hCS symplecticGroupInProof_18 hR hA
  exact ⟨⟨_, (hc B cBImpl).1, h1⟩, ⟨_, (hc B cBImpl).2, h4⟩⟩

end Arithmetic.Roth
