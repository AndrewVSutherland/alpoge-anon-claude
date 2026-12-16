module
public import P.VojtaSharpForm.SizedDerivations.MulGt

@[expose] public section

noncomputable section
namespace Arithmetic.V.SharpForm.MatrixConditionCondition_5
open Matrix Height Arithmetic.V.EffectiveForm Arithmetic.V.UltrafilterLogDerivatives
open Fintype (card)

private theorem sizeDim_5 {F : Type} [Field F] {𝒢 : Germ F} {a X L : ℕ} (h : 𝒢.IntermediateFieldValMaskMaskData a X L 2) : 𝒢.IntermediateFieldValMaskMaskData a X L 0 := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨h1, h2, h3, fun H hH hS => h4 H hH ?_⟩
  obtain ⟨hd, hn⟩ := hS
  have heightLeFinrank : size (L + dimInProof a 0) ≤ size (L + dimInProof a 2) :=
    SizedCommutatorApplyTheory.sizeBound_2 (Nat.add_le_add_left (SizedCommutatorApplyTheory.dimBound_2 a (by norm_num)) L)
  exact ⟨hd.trans heightLeFinrank, hn.trans (Nat.pow_le_pow_right (by omega) heightLeFinrank)⟩

open MvPolynomial in
private theorem supportCoeffBound_3 {σ : Type} (P Q : MvPolynomial σ ℤ) :
    WittVectorMethod.NumberFieldSide.supportCoeff (P + Q) ≤ WittVectorMethod.NumberFieldSide.supportCoeff P + WittVectorMethod.NumberFieldSide.supportCoeff Q := by
  classical
  have key : ∀ (R : MvPolynomial σ ℤ) (S : Finset (σ →₀ ℕ)), R.support ⊆ S →
      WittVectorMethod.NumberFieldSide.supportCoeff R = ∑ m ∈ S, (R.coeff m).natAbs := fun R S hS =>
    Finset.sum_subset hS fun m _ hm => by rw [mem_support_iff, not_not] at hm; rw [hm, Int.natAbs_zero]
  rw [key _ _ (support_add (p := P) (q := Q)), key P _ Finset.subset_union_left,
    key Q _ Finset.subset_union_right, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun m _ => by simpa using Int.natAbs_add_le (P.coeff m) (Q.coeff m)

open MvPolynomial in
private theorem submoduleMatrixSize {κ : Type} [Fintype κ] {X L : ℕ} (hX : 2 ≤ X) (hL : 1 ≤ L) (hκ : card κ ≤ 2 ^ L) :
    WittVectorMethod.NumberFieldSide.MatrixDerivationCondition X (size L) (∑ i : κ, MvPolynomial.X (Sum.inl i) * MvPolynomial.X (Sum.inr (Sum.inl i)) * MvPolynomial.X (Sum.inr (Sum.inr i)) :
      MvPolynomial (κ ⊕ κ ⊕ κ) ℤ) := by
  classical
  have h4 : 4 ≤ size L := SizedCommutatorApplyTheory.sizeBound_2 hL
  constructor
  · refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun i _ => ?_)
    refine (totalDegree_mul _ _).trans ?_
    refine (Nat.add_le_add_right (totalDegree_mul _ _) _).trans ?_
    simp only [totalDegree_X]
    omega
  · have htermImpl : ∀ i : κ, WittVectorMethod.NumberFieldSide.supportCoeff (MvPolynomial.X (Sum.inl i) * MvPolynomial.X (Sum.inr (Sum.inl i)) * MvPolynomial.X (Sum.inr (Sum.inr i)) :
        MvPolynomial (κ ⊕ κ ⊕ κ) ℤ) ≤ 1 := by
      intro i
      simp only [MvPolynomial.X, monomial_mul_monomial, mul_one]
      unfold WittVectorMethod.NumberFieldSide.supportCoeff
      rw [support_monomial]
      split_ifs <;> simp [coeff_monomial]
    have hsum : ∀ s : Finset κ, WittVectorMethod.NumberFieldSide.supportCoeff (∑ i ∈ s, MvPolynomial.X (Sum.inl i) * MvPolynomial.X (Sum.inr (Sum.inl i)) *
        MvPolynomial.X (Sum.inr (Sum.inr i)) : MvPolynomial (κ ⊕ κ ⊕ κ) ℤ) ≤ s.card := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp [WittVectorMethod.NumberFieldSide.supportCoeff]
      | insert j s hj ih =>
        rw [Finset.sum_insert hj, Finset.card_insert_of_notMem hj]
        exact (supportCoeffBound_3 _ _).trans (by have := htermImpl j; omega)
    have hBaseChangeIdentity_2 : L ≤ size L := by
      unfold size
      exact (Nat.lt_two_pow_self).le.trans (Nat.pow_le_pow_right (by norm_num) (Nat.lt_two_pow_self).le)
    calc WittVectorMethod.NumberFieldSide.supportCoeff _ ≤ (Finset.univ : Finset κ).card := hsum _
      _ = card κ := Finset.card_univ
      _ ≤ 2 ^ L := hκ
      _ ≤ X ^ L := Nat.pow_le_pow_left hX L
      _ ≤ X ^ size L := Nat.pow_le_pow_right (by omega) hBaseChangeIdentity_2

theorem dimAeval (injectiveAlgebraMap_25 : CharZeroGermCondition) {F : Type} [Field F] [CharZero F] {𝒢 : Germ F} {a X L : ℕ} {κ : Type}
    [Fintype κ] (t g : κ → 𝒢.K) (d : Derivation ℚ 𝒢.K 𝒢.K) (hR : 𝒢.IntermediateFieldValMaskMaskData a X L 2) (hκ : 3 * card κ ≤ 2 ^ a)
    (ht : ∀ i, 𝒢.CoeffEvalCondition X L (t i)) (hg : ∀ i, 𝒢.CoeffEvalCondition X L (g i)) (hd : ∀ i, 𝒢.CoeffEvalCondition X L (d (𝒢.T i))) :
    𝒢.CoeffEvalCondition X (L + dimInProof a 3) (aevalInProof_2 t g d) := by
  classical
  obtain ⟨hsa, hALeL, hX, -⟩ := id hR
  have hframesInProof := injectiveAlgebraMap_25 F 𝒢 a X L
  have hc1 : 1 ≤ dimInProof a 2 := SizedCommutatorApplyTheory.oneLeLog_3 a 2
  set L₁ := L + dimInProof a 2 with hL₁
  let y : κ ⊕ κ ⊕ κ → 𝒢.K := Sum.elim g (Sum.elim (fun i => d (t i)) fun i => (t i)⁻¹)
  have hy : ∀ l, 𝒢.CoeffEvalCondition X L₁ (y l) := by
    rintro (i | i | i)
    · exact SizedCommutatorApplyTheory.sizedInProof_2 (by omega) le_rfl (by omega) (hg i)
    · exact hframesInProof.2.2.2.2.2.1 (t i) d hR (ht i) hd
    ·
      exact SizedCommutatorApplyTheory.sizedInProof_2 (by omega) le_rfl (by omega) (hframesInProof.2.2.2.2.1 (t i) (sizeDim_5 hR) (ht i)).2
  have hcard : card (κ ⊕ κ ⊕ κ) ≤ 2 ^ a := by simp only [Fintype.card_sum]; omega
  have h2aImpl : card κ ≤ 2 ^ L₁ := (by omega : card κ ≤ 2 ^ a).trans (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hP := (injectiveAlgebraMap_25 F 𝒢 a X L₁).2.2.2.1 (κ ⊕ κ ⊕ κ) y _ hsa (by omega) hX hcard hy
    (submoduleMatrixSize hX (by omega) h2aImpl)
  have heq : MvPolynomial.aeval y (∑ i : κ, MvPolynomial.X (Sum.inl i) * MvPolynomial.X (Sum.inr (Sum.inl i)) *
      MvPolynomial.X (Sum.inr (Sum.inr i)) : MvPolynomial (κ ⊕ κ ⊕ κ) ℤ) = aevalInProof_2 t g d := by
    simp [aevalInProof_2, y, div_eq_mul_inv, mul_assoc]
  rw [heq] at hP
  have hLogNonneg_2 : dimInProof a 2 + dimInProof a 1 ≤ dimInProof a 3 := SizedCommutatorApplyTheory.dimBound_12 a 2 1
  exact SizedCommutatorApplyTheory.sizedInProof_2 (by omega) le_rfl (by omega) hP

theorem submatrixEqMatrix_2 {m m' n : Type} [Fintype m] [DecidableEq m] (M : Matrix m n ℚ) (σ : m' → m) :
    M.submatrix σ id = (Matrix.of fun y i => if i = σ y then (1 : ℚ) else 0) * M := by
  ext y l
  simp [Matrix.mul_apply]

theorem submatrixInProof_7 (logMax_19 : MatrixCondition_19) {ι ι' κ β : Type} [Fintype κ] [Fintype β] [DecidableEq β] (e : ι' ≃ ι)
    {x : ι → ℚ} {V : Matrix κ ι ℚ} {U : Matrix β ι ℚ} {G : ℝ} (h : ComputableFactorialCondition x V U G) :
    ComputableFactorialCondition (x ∘ e) (V.submatrix id e) (U.submatrix id e) G := by
  classical
  have hx : (x ∘ e) ∘ e.symm = x := by funext l; simp
  refine logMax_19.1 ι ι' κ κ β β (x ∘ e) e.symm V U (V.submatrix id e) (U.submatrix id e) 1 0 1 (Equiv.refl β) G G
    le_rfl ?_ ?_ (by simp) (by rw [hx]; exact h)
  · ext k l; simp
  · ext k l; simp

theorem hcardCardCongr {𝒢 : Germ ℚ} {a X L : ℕ} {J : ℝ} {ι ι' β : Type} [Fintype ι] [Fintype ι'] [Fintype β]
    [DecidableEq β] {r : ℕ} {f : ι → 𝒢.K} {v : Fin r → Derivation ℚ 𝒢.K 𝒢.K} {u : β → Derivation ℚ 𝒢.K 𝒢.K}
    (e : ι' ≃ ι) (h : 𝒢.LinearIndependentRowCondition a X L J f v u) : 𝒢.LinearIndependentRowCondition a X L J (f ∘ e) v u := by
  obtain ⟨⟨⟨hcard, hreg⟩, hsum⟩, hind, hB, hinv⟩ := h
  refine ⟨⟨⟨(Fintype.card_congr e).le.trans hcard, fun l => hreg (e l)⟩, ?_⟩, ?_, hB, hinv⟩
  · rw [show (∑ l : ι', Height.logHeight₁ (𝒢.z.val ((f ∘ e) l))) = ∑ l : ι, Height.logHeight₁ (𝒢.z.val (f l)) from
      Equiv.sum_comp e fun l => Height.logHeight₁ (𝒢.z.val (f l))]
    exact hsum
  · have hkerImpl : LinearMap.ker (LinearMap.funLeft ℚ ℚ e) = ⊥ :=
      LinearMap.ker_eq_bot.2 (LinearMap.funLeft_injective_of_surjective ℚ ℚ e e.surjective)
    exact hind.map' (LinearMap.funLeft ℚ ℚ e) hkerImpl

end Arithmetic.V.SharpForm.MatrixConditionCondition_5
