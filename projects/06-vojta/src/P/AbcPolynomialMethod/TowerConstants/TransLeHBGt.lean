import P.NumberFieldHouses.SlopeTwoReduction.ArithmeticAllDegreesForm6
import P.AbcPolynomialMethod.TowerConstants.CardCondition2

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.KeepKeepData
open ArithmeticProofFramework MvPolynomial NumberField modularFormCard Module WeightedHomogenization.SizeCondition

private theorem elimIdentity_40 {R S : Type} [CommRing R] [CommRing S] (σ : R →+* S) {ι : Type} {s : ℕ} (z : ι → R)
    (U V : Fin s → R) : (fun l => σ (elimInProof_25 z U V l)) = elimInProof_25 (fun l => σ (z l)) (fun j => σ (U j)) fun j => σ (V j) := by
  funext l
  rcases l with l | j | j <;> rfl

private theorem mvPolynomialIdentity_179 {R S : Type} [CommRing R] [CommRing S] (σ : R →+* S) {ι κ : Type} {s : ℕ}
    (ρ : κ → MvPolynomial ι R) (u : ℕ → ι) (m : Fin s → R) :
    (fun i => MvPolynomial.map σ (mvPolynomialInProof_129 ρ u m i)) = mvPolynomialInProof_129 (fun i => MvPolynomial.map σ (ρ i)) u fun j => σ (m j) := by
  funext i
  rcases i with i | j
  · simp [mvPolynomialInProof_129, map_rename]
  · simp [mvPolynomialInProof_129]

private theorem isUnitInProof_33 {S : Type} [CommRing S] {s : ℕ} (f : Fin s → S) (h : IsUnit (∏ j, f j))
    (j : Fin s) : IsUnit (f j) := by
  rw [← Finset.mul_prod_erase Finset.univ f (Finset.mem_univ j)] at h
  exact isUnit_of_mul_isUnit_left h

variable {e₀ : ℕ} (he : 1 ≤ e₀)
include he

open WeightedHomogenization.SizeCondition.AffineOpensIdealSheafDataTheory in
theorem logBound_454 :
  ∀ (F : Type) [Field F] [NumberField F] (B : ℕ → ℕ) (k : ℕ) (J : ℝ), 1 ≤ k →
    existsLogCard e₀ (arithmeticAllDegreesForm_9 B k) F ≤ J →
    2 ≤ finrankExp_3 F ∧ 0 < J ∧ existsLogCard e₀ (B (arithmeticAllDegreesForm_12 k)) F ≤ 2 * J ∧
    (B (arithmeticAllDegreesForm_12 k) : ℝ) * Real.log (9 * finrankExp_3 F ^ 2) ≤ 2 * J ∧
    k * Real.log (9 * finrankExp_3 F ^ 2) ≤ J ∧ Real.log (9 * finrankExp_3 F) ≤ J / 4 := by
  intro F _ _ B k J hk hJImpl
  obtain ⟨hb, hmono, -, hlowImpl, -⟩ := logBound_18 e₀ F
  have hd : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have ha : 0 ≤ Real.log (finrank ℚ F) := Real.log_nonneg hd
  have hk1Impl : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hβ : (0 : ℝ) ≤ B (arithmeticAllDegreesForm_12 k) := Nat.cast_nonneg _
  have hq : (arithmeticAllDegreesForm_9 B k : ℝ) = 100 * (k : ℝ) ^ 2 * (B (arithmeticAllDegreesForm_12 k) + 1) := by
    simp only [arithmeticAllDegreesForm_9, arithmeticAllDegreesForm_12]
    push_cast
    ring
  have hq1Impl : 100 * ((B (arithmeticAllDegreesForm_12 k) : ℝ) + 1) ≤ arithmeticAllDegreesForm_9 B k := by
    rw [hq]
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ (B (arithmeticAllDegreesForm_12 k) : ℝ) + 1) (by nlinarith : (0 : ℝ) ≤ (k : ℝ) ^ 2 - 1)]
  have hq2Impl : 100 * (k : ℝ) ≤ arithmeticAllDegreesForm_9 B k := by
    rw [hq]
    nlinarith [mul_nonneg (by nlinarith : (0 : ℝ) ≤ (k : ℝ) ^ 2) hβ]
  have hFinrank := hlowImpl (arithmeticAllDegreesForm_9 B k) 1 he
  rw [pow_one] at hFinrank
  have hab : 0 ≤ Real.log (finrank ℚ F) * cfInProof F := mul_nonneg ha hb
  have hP1 : 1 + Real.log (finrank ℚ F) + cfInProof F ≤ (1 + Real.log (finrank ℚ F) + cfInProof F) := by
    nlinarith
  have hqPImpl : (arithmeticAllDegreesForm_9 B k : ℝ) * (1 + Real.log (finrank ℚ F) + cfInProof F) ≤ J := by
    linarith
  have realInProof_31 : 100 * (1 + Real.log (finrank ℚ F) + cfInProof F) ≤
      (arithmeticAllDegreesForm_9 B k : ℝ) * (1 + Real.log (finrank ℚ F) + cfInProof F) :=
    mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  have hJ0Impl : 0 < J := by linarith
  have hμ := valuePos_53 F
  have hLogIdentity_23 := logIdentity_44 F
  have hLogIdentity_3 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  have hLogEqBy_34 : Real.log 9 ≤ 8 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 9)
    linarith
  have hL : Real.log (9 * finrankExp_3 F ^ 2) ≤ 10 * (1 + Real.log (finrank ℚ F) + cfInProof F) := by
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
    push_cast
    nlinarith
  have hL1Impl : Real.log (9 * finrankExp_3 F) ≤ 9 * (1 + Real.log (finrank ℚ F) + cfInProof F) := by
    rw [Real.log_mul (by norm_num) hμ.ne']
    nlinarith
  refine ⟨?_, hJ0Impl, ?_, ?_, ?_, by linarith⟩
  · have h1 : (1 : ℝ) ≤ (finrank ℚ F : ℝ) ^ 2 := one_le_pow₀ hd
    have h2 : (1 : ℝ) ≤ Real.exp (cfInProof F) := Real.one_le_exp hb
    unfold finrankExp_3
    nlinarith
  · have hle : B (arithmeticAllDegreesForm_12 k) ≤ arithmeticAllDegreesForm_9 B k := by
      have : (B (arithmeticAllDegreesForm_12 k) : ℝ) ≤ arithmeticAllDegreesForm_9 B k := by linarith
      exact_mod_cast this
    have := hmono _ _ hle
    linarith
  · have h1 := mul_le_mul_of_nonneg_left hL hβ
    have h2 : 10 * (B (arithmeticAllDegreesForm_12 k) : ℝ) * (1 + Real.log (finrank ℚ F) + cfInProof F) ≤
        (arithmeticAllDegreesForm_9 B k : ℝ) * (1 + Real.log (finrank ℚ F) + cfInProof F) :=
      mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    linarith
  · have h1 := mul_le_mul_of_nonneg_left hL (by linarith : (0 : ℝ) ≤ k)
    have h2 : 10 * (k : ℝ) * (1 + Real.log (finrank ℚ F) + cfInProof F) ≤
        (arithmeticAllDegreesForm_9 B k : ℝ) * (1 + Real.log (finrank ℚ F) + cfInProof F) :=
      mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    linarith

theorem transLeHBGt (hE : NumberFieldFractionalIdealCondition) {n a : ℕ} {B : ℕ → ℕ} (hn : 0 < n) (hna : n ≤ a)
    (hB : NumberFieldCardCondition_4 (fun F _ _ ι κ _ _ => HouseCondition F ι κ) e₀ n (3 * a) B) :
    NumberFieldCardCondition_4 (fun F _ _ ι κ _ _ => ArithmeticAllDegreesFormCondition_6 F ι κ) e₀ n a (arithmeticAllDegreesForm_9 B) := by
  intro F _ _ ι κ _ _ s k J hι hκ hsa hak hJImpl
  have hnk := hna.trans hak
  have hs := hsa.trans hak
  intro z ρ u g τ γ M hz hρ hu hM hMJ
  have hk : 1 ≤ k := hn.trans_le hnk
  obtain ⟨-, hJ0Impl, hFieldTermLeMul, hB', hKStrictBound, frameInProof_13⟩ := logBound_454 he F B k J hk hJImpl
  have hMonomialIdentity : ∀ j : Fin s, ∃ U V m : 𝓞 F, m * z (u j) = U * V ∧ m ≠ 0 ∧
      (∀ φ : F →+* ℂ, house (U : F) ≤ 3 * ‖φ U‖) ∧ normFinrank (z (u j)) ≤ normFinrank U ∧
      varLocalHeight U ≤ varLocalHeight (z (u j)) + Real.log (9 * finrankExp_3 F) ∧ varLocalHeight V ≤ varLocalHeight (z (u j)) + Real.log (9 * finrankExp_3 F) ∧
      varLocalHeight m ≤ Real.log (9 * finrankExp_3 F ^ 2) ∧ normFinrank m ≤ Real.log (9 * finrankExp_3 F ^ 2) :=
    fun j => expOneLeExp (fractionalIdealSpanSingleton hE) hconjInfinitePlace F (z (u j)) (hu j j.2).2.1
  choose U V m isUnitOfMulIsUnitLeft using hMonomialIdentity
  have hKBound : k ≤ arithmeticAllDegreesForm_12 k := by unfold arithmeticAllDegreesForm_12; nlinarith
  have hMulEqUnfold : 3 * k ≤ arithmeticAllDegreesForm_12 k := by unfold arithmeticAllDegreesForm_12; nlinarith
  have hCardEqHbound : Fintype.card (ArithmeticAllDegreesFormCarrier_2 ι s) ≤ 3 * a := by
    simp only [ArithmeticAllDegreesFormCarrier_2, Fintype.card_sum, Fintype.card_fin]
    omega
  have hCardIdentity_8 : Fintype.card (ArithmeticAllDegreesFormCarrier_3 κ s) ≤ 3 * a := by
    simp only [ArithmeticAllDegreesFormCarrier_3, Fintype.card_sum, Fintype.card_fin]
    omega
  have hQ : B (arithmeticAllDegreesForm_12 k) ≤ arithmeticAllDegreesForm_9 B k := by
    unfold arithmeticAllDegreesForm_9 arithmeticAllDegreesForm_12
    exact (Nat.le_succ _).trans (Nat.le_mul_of_pos_left _ (Nat.mul_pos (by norm_num) (pow_pos hk 2)))
  have heightLeFinrank := arithmeticAllDegreesForm_19 F ι s J z u τ U V hJ0Impl frameInProof_13 hz fun j => ⟨(isUnitOfMulIsUnitLeft j).2.2.2.2.1, (isUnitOfMulIsUnitLeft j).2.2.2.2.2.1⟩
  have hslImpl := renameInlMvPolynomial F ι κ s k (arithmeticAllDegreesForm_9 B k) (B (arithmeticAllDegreesForm_12 k)) J z ρ u U V m hk hQ hJ0Impl hρ fun j =>
    ⟨(isUnitOfMulIsUnitLeft j).1, (mul_le_mul_of_nonneg_left (isUnitOfMulIsUnitLeft j).2.2.2.2.2.2.1 (Nat.cast_nonneg _)).trans hB'⟩
  obtain ⟨hst, hM', hLogNonneg_7⟩ := mulNeZeroProdNeZeroIff_2 F ι s k J z u g γ M U V m hk hs hJ0Impl hKStrictBound
    (fun j hj => ⟨(hu j hj).1, (hu j hj).2.2.1, (hu j hj).2.2.2⟩) hM hMJ
    fun j => ⟨(isUnitOfMulIsUnitLeft j).2.1, (isUnitOfMulIsUnitLeft j).2.2.1, (isUnitOfMulIsUnitLeft j).2.2.2.1, (isUnitOfMulIsUnitLeft j).2.2.2.2.2.2.2⟩
  obtain ⟨p, hp, σ, hunit, hkp, hkill⟩ := hB F (ArithmeticAllDegreesFormCarrier_2 ι s) (ArithmeticAllDegreesFormCarrier_3 κ s) s (arithmeticAllDegreesForm_12 k) (2 * J) hCardEqHbound hCardIdentity_8
    (by omega) (by omega) hFieldTermLeMul (elimInProof_25 z U V) (mvPolynomialInProof_129 ρ u m) (inrInl_11 u s) g (elimInProof_28 τ)
    (fun j => γ j / 2) (M * ∏ j, m j) heightLeFinrank hslImpl hst hM' hLogNonneg_7
  rw [map_mul] at hunit
  refine ⟨p, hp, σ, isUnit_of_mul_isUnit_left hunit, lt_of_le_of_lt hKBound hkp, ?_⟩
  rw [elimIdentity_40, mvPolynomialIdentity_179] at hkill
  refine subfieldInl keyNull memRestrictSupportIffFinsupp (zeroLeOneOneMul memRestrictSupportIffFinsupp aevalRename) depIdentityCoeff aevalRename grpOverAevalX
    mvPolynomialInductionOn_2 p ι κ n s k (arithmeticAllDegreesForm_12 k) (fun l => σ (z l)) (fun i => MvPolynomial.map σ (ρ i)) u g τ γ (fun j => σ (U j))
    (fun j => σ (V j)) (fun j => σ (m j)) hn hMulEqUnfold ?_ (fun j hj => (hu j hj).1) hkill
  have hprodImpl : IsUnit (∏ j, σ (m j)) := by
    rw [← map_prod]
    exact isUnit_of_mul_isUnit_right hunit
  exact isUnitInProof_33 _ hprodImpl

end Arithmetic.AllDegreesForm.KeepKeepData
