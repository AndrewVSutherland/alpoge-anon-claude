import P.NumberFieldHouses.SlopeTwoReduction.NumberFieldLogCondition
import P.NumberFieldHouses.SlopeTwoReduction.PrimeMvPolynomialCondition
import P.NumberFieldHouses.SlopeTwoReduction.NumberFieldLogCondition2

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.WeightedHomogenization.SizeCondition
open ArithmeticProofFramework MvPolynomial NumberField modularFormCard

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

theorem transLeHB (hP : NumberFieldHouseCondition_5) (hN : NumberFieldLogCondition_25) (hLogLeZ : NumberFieldLogCondition_12) (toBlocksInProof_2 : NumberFieldMvPolynomialCondition_57)
    (hSt : NumberFieldLogCondition_11) (hK : PrimeMvPolynomialCondition_20) : ArithmeticAllDegreesFormCondition_63 := by
  intro B hB F _ _ ι κ _ _ n s k J hι hκ hn hnk hs hJImpl
  intro z ρ u g τ γ M hz hρ hu hM hMJ
  have hk : 1 ≤ k := hn.trans_le hnk
  obtain ⟨-, hJ0Impl, hFieldTermLeMul, hB', hKStrictBound, frameInProof_13⟩ := hN F B k J hk hJImpl
  have hMonomialIdentity : ∀ j : Fin s, ∃ U V m : 𝓞 F, m * z (u j) = U * V ∧ m ≠ 0 ∧
      (∀ φ : F →+* ℂ, house (U : F) ≤ 3 * ‖φ U‖) ∧ normFinrank (z (u j)) ≤ normFinrank U ∧
      varLocalHeight U ≤ varLocalHeight (z (u j)) + Real.log (9 * finrankExp_3 F) ∧ varLocalHeight V ≤ varLocalHeight (z (u j)) + Real.log (9 * finrankExp_3 F) ∧
      varLocalHeight m ≤ Real.log (9 * finrankExp_3 F ^ 2) ∧ normFinrank m ≤ Real.log (9 * finrankExp_3 F ^ 2) :=
    fun j => hP F (z (u j)) (hu j j.2).2.1
  choose U V m isUnitOfMulIsUnitLeft using hMonomialIdentity
  have hKBound : k ≤ arithmeticAllDegreesForm_12 k := by unfold arithmeticAllDegreesForm_12; nlinarith
  have hMulEqUnfold : 3 * k ≤ arithmeticAllDegreesForm_12 k := by unfold arithmeticAllDegreesForm_12; nlinarith
  have hCardEqHbound : Fintype.card (ArithmeticAllDegreesFormCarrier_2 ι s) ≤ arithmeticAllDegreesForm_12 k := by
    simp only [ArithmeticAllDegreesFormCarrier_2, Fintype.card_sum, Fintype.card_fin]
    omega
  have hCardIdentity_8 : Fintype.card (ArithmeticAllDegreesFormCarrier_3 κ s) ≤ arithmeticAllDegreesForm_12 k := by
    simp only [ArithmeticAllDegreesFormCarrier_3, Fintype.card_sum, Fintype.card_fin]
    omega
  have hQ : B (arithmeticAllDegreesForm_12 k) ≤ arithmeticAllDegreesForm_9 B k := by
    unfold arithmeticAllDegreesForm_9 arithmeticAllDegreesForm_12
    exact (Nat.le_succ _).trans (Nat.le_mul_of_pos_left _ (Nat.mul_pos (by norm_num) (pow_pos hk 2)))
  have heightLeFinrank := hLogLeZ F ι s J z u τ U V hJ0Impl frameInProof_13 hz fun j => ⟨(isUnitOfMulIsUnitLeft j).2.2.2.2.1, (isUnitOfMulIsUnitLeft j).2.2.2.2.2.1⟩
  have hslImpl := toBlocksInProof_2 F ι κ s k (arithmeticAllDegreesForm_9 B k) (B (arithmeticAllDegreesForm_12 k)) J z ρ u U V m hk hQ hJ0Impl hρ fun j =>
    ⟨(isUnitOfMulIsUnitLeft j).1, (mul_le_mul_of_nonneg_left (isUnitOfMulIsUnitLeft j).2.2.2.2.2.2.1 (Nat.cast_nonneg _)).trans hB'⟩
  obtain ⟨hst, hM', hLogNonneg_7⟩ := hSt F ι s k J z u g γ M U V m hk hs hJ0Impl hKStrictBound
    (fun j hj => ⟨(hu j hj).1, (hu j hj).2.2.1, (hu j hj).2.2.2⟩) hM hMJ
    fun j => ⟨(isUnitOfMulIsUnitLeft j).2.1, (isUnitOfMulIsUnitLeft j).2.2.1, (isUnitOfMulIsUnitLeft j).2.2.2.1, (isUnitOfMulIsUnitLeft j).2.2.2.2.2.2.2⟩
  obtain ⟨p, hp, σ, hunit, hkp, hkill⟩ := hB F (ArithmeticAllDegreesFormCarrier_2 ι s) (ArithmeticAllDegreesFormCarrier_3 κ s) n s (arithmeticAllDegreesForm_12 k) (2 * J) hCardEqHbound hCardIdentity_8 hn
    (hnk.trans hKBound) (hs.trans hKBound) hFieldTermLeMul (elimInProof_25 z U V) (mvPolynomialInProof_129 ρ u m) (inrInl_11 u s) g (elimInProof_28 τ)
    (fun j => γ j / 2) (M * ∏ j, m j) heightLeFinrank hslImpl hst hM' hLogNonneg_7
  rw [map_mul] at hunit
  refine ⟨p, hp, σ, isUnit_of_mul_isUnit_left hunit, lt_of_le_of_lt hKBound hkp, ?_⟩
  rw [elimIdentity_40, mvPolynomialIdentity_179] at hkill
  refine hK p ι κ n s k (arithmeticAllDegreesForm_12 k) (fun l => σ (z l)) (fun i => MvPolynomial.map σ (ρ i)) u g τ γ (fun j => σ (U j))
    (fun j => σ (V j)) (fun j => σ (m j)) hn hMulEqUnfold ?_ (fun j hj => (hu j hj).1) hkill
  have hprodImpl : IsUnit (∏ j, σ (m j)) := by
    rw [← map_prod]
    exact isUnit_of_mul_isUnit_right hunit
  exact isUnitInProof_33 _ hprodImpl

end Arithmetic.AllDegreesForm.WeightedHomogenization.SizeCondition
