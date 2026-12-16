module
public import P.BombieriLangHeights.IdealSheafHeights.ArithmeticCondition
public import P.BombieriLangHeights.IdealSheafHeights.Derivation2
public import P.BombieriLangHeights.IdealSheafHeights.DualHcard
public import P.BombieriLangHeights.IdealSheafHeights.IntermediateFieldGen

@[expose] public section

noncomputable section
namespace Arithmetic.CompleteVarieties.IdealSheafHeights.LiftLiftConditionCondition
open AbcStatement Arithmetic.V Arithmetic.V.EffectiveForm

def matrixInProof_459 {K L : Type} [Field K] [Field L] [CharZero L] [Algebra K L] {n : ℕ}
    (F : Fin n → Derivation ℚ L L) (w : Fin n → K) : Matrix (Fin n) (Fin n) L :=
  Matrix.of fun a j => F j (algebraMap K L (w a)) / algebraMap K L (w a)

theorem algebraMapIdentity_456 (ext : DerivationCharZeroTheory.CharZeroIntermediateFieldCondition_3) {g : ℕ} {P : Pair}
    {T : Fin P.n → Fin (P.M + 1)} (hP : AlgebraicIndependentAlgOfSize g P T) (hT : HeightBounds.ArithmeticEffectiveFormCondition P T) {L : Type} [Field L]
    [CharZero L] [Algebra P.K L] (F : Derivation ℚ L L) (w : P.K) :
    F (algebraMap P.K L w) = ∑ c, F (algebraMap P.K L (P.x (T c))) * algebraMap P.K L (P.aevalEqPolynomial c w) := by
  classical
  have hTB := (DerivationCharZeroTheory.ArithmeticAbelianHeightsCondition_15.isTranscendenceBasisIff _).2 (isTranscendenceBasisInProof_7 hP)
  let d₁ : Fin P.n → Derivation ℚ P.K L := fun c => (Algebra.linearMap P.K L).compDer (P.aevalEqPolynomial c)
  have hd₁ : ∀ c v, d₁ c v = algebraMap P.K L (P.aevalEqPolynomial c v) := fun _ _ => rfl
  let d : Derivation ℚ P.K L :=
    F.compAlgebraMap P.K - ∑ c, F (algebraMap P.K L (P.x (T c))) • d₁ c
  have hd : ∀ v, d v = F (algebraMap P.K L v) -
      ∑ c, F (algebraMap P.K L (P.x (T c))) * algebraMap P.K L (P.aevalEqPolynomial c v) := by
    intro v
    have hs : ∀ s : Finset (Fin P.n), (∑ c ∈ s, F (algebraMap P.K L (P.x (T c))) • d₁ c) v =
        ∑ c ∈ s, F (algebraMap P.K L (P.x (T c))) * algebraMap P.K L (P.aevalEqPolynomial c v) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert c s hc ih => rw [Finset.sum_insert hc, Finset.sum_insert hc, Derivation.add_apply, ih,
          Derivation.smul_apply, smul_eq_mul, hd₁]
    simp only [d, Derivation.sub_apply, Derivation.compAlgebraMap_apply, hs]
  have h0 := ext P.K ⊥ L (Fin P.n) (P.x ∘ T) hTB d ?_ ?_
  · have := hd w
    rw [h0, Derivation.zero_apply] at this
    exact sub_eq_zero.1 this.symm
  · intro v hvImpl
    obtain ⟨q, rfl⟩ := IntermediateField.mem_bot.1 hvImpl
    exact Derivation.map_algebraMap _ q
  · intro b
    rw [hd, sub_eq_zero, Finset.sum_eq_single b]
    · simp [hT b b]
    · intro c _ hcb
      simp [hT b c, Ne.symm hcb]
    · intro hb
      exact absurd (Finset.mem_univ b) hb

theorem derivationEqSum_2 (dual : DerivationCharZeroTheory.CharZeroIntermediateFieldCondition_5) (ext : DerivationCharZeroTheory.CharZeroIntermediateFieldCondition_3)
    {M ι : Type} [Field M] [CharZero M] [Fintype ι] [DecidableEq ι] (ξ : ι → M)
    (hξ : IsTranscendenceBasis ℚ ξ) :
    ∃ F : ι → Derivation ℚ M M, (∀ j k, F j (ξ k) = if j = k then ξ k else 0) ∧
      ∀ (D : Derivation ℚ M M) (z : M), D z = ∑ j, D (ξ j) / ξ j * F j z := by
  obtain ⟨Dd, -, hDd⟩ := dual M ⊥ ι ξ ((DerivationCharZeroTheory.ArithmeticAbelianHeightsCondition_15.isTranscendenceBasisIff ξ).2 hξ)
  have hValueNeZero_17 : ∀ j, ξ j ≠ 0 := fun j => hξ.1.ne_zero j
  let F : ι → Derivation ℚ M M := fun j => ξ j • Dd j
  have hDerivation_2 : ∀ j k, F j (ξ k) = if j = k then ξ k else 0 := by
    intro j k
    change ξ j * Dd j (ξ k) = _
    rw [hDd]
    split_ifs with hjk
    · rw [hjk, mul_one]
    · rw [mul_zero]
  refine ⟨F, hDerivation_2, fun D z => ?_⟩
  have hsum : D = ∑ j, (D (ξ j) / ξ j) • F j := by
    have h0 := ext M ⊥ M ι ξ ((DerivationCharZeroTheory.ArithmeticAbelianHeightsCondition_15.isTranscendenceBasisIff ξ).2 hξ)
      (D - ∑ j, (D (ξ j) / ξ j) • F j) ?_ ?_
    · exact sub_eq_zero.1 h0
    · intro x hx
      obtain ⟨q, rfl⟩ := IntermediateField.mem_bot.1 hx
      exact Derivation.map_algebraMap _ q
    · intro k
      rw [Derivation.sub_apply, DerivationCharZeroTheory.ArithmeticAbelianHeightsCondition_15.sumIdentity_9, sub_eq_zero]
      simp_rw [hDerivation_2]
      rw [Finset.sum_eq_single k (fun j _ hjk => by rw [ite_eq_right_iff.2 (fun h => absurd h hjk), mul_zero])
        (fun hk => absurd (Finset.mem_univ k) hk), ite_eq_left_iff.2 (fun h => absurd rfl h),
        div_mul_cancel₀ _ (hValueNeZero_17 k)]
  conv_lhs => rw [hsum]
  rw [DerivationCharZeroTheory.ArithmeticAbelianHeightsCondition_15.sumIdentity_9]

theorem matrixEqAlgebraMap_4 (ext : DerivationCharZeroTheory.CharZeroIntermediateFieldCondition_3) {g : ℕ} {P : Pair}
    {T : Fin P.n → Fin (P.M + 1)} (hP : AlgebraicIndependentAlgOfSize g P T) (hT : HeightBounds.ArithmeticEffectiveFormCondition P T) {L : Type} [Field L]
    [CharZero L] [Algebra P.K L] (F : Fin P.n → Derivation ℚ L L) (w : Fin P.n → P.K) :
    (matrixInProof_459 F w).det = algebraMap P.K L (P.matrixDet w) *
      (∏ c, algebraMap P.K L (P.x (T c))) * (matrixInProof_459 F (P.x ∘ T)).det := by
  have h : matrixInProof_459 F w = (algebraMap P.K L).mapMatrix (CharZeroIntermediateFieldCondition_4.TagMatrixIccData.matrixInProof_224 P w) *
      Matrix.diagonal (fun c => algebraMap P.K L (P.x (T c))) * matrixInProof_459 F (P.x ∘ T) := by
    ext a j
    rw [Matrix.mul_apply]
    simp only [Matrix.mul_diagonal, matrixInProof_459, Matrix.of_apply, RingHom.mapMatrix_apply, Matrix.map_apply,
      CharZeroIntermediateFieldCondition_4.TagMatrixIccData.matrixInProof_224, Function.comp_apply]
    rw [algebraMapIdentity_456 ext hP hT (F j) (w a), Finset.sum_div]
    refine Finset.sum_congr rfl fun c _ => ?_
    have hc : algebraMap P.K L (P.x (T c)) ≠ 0 := (map_ne_zero _).2 (P.x_ne _)
    rw [map_div₀]
    field_simp
  rw [h, Matrix.det_mul, Matrix.det_mul, ← RingHom.map_det, Matrix.det_diagonal]
  rfl

theorem matrixEqAlgebraMap_3 {P : Pair} (u : Fin P.n → P.K) (hu : P.matrixDet u ≠ 0) {L : Type}
    [Field L] [CharZero L] [Algebra P.K L] (D : Fin P.n → Derivation ℚ L L)
    (hD : ∀ l a, D l (algebraMap P.K L a) = algebraMap P.K L (CharZeroIntermediateFieldCondition_4.TagMatrixIccData.derivationInProof_17 P u l a))
    (w : Fin P.n → P.K) :
    (matrixInProof_459 D w).det = algebraMap P.K L (P.matrixDet w / P.matrixDet u) := by
  have h : matrixInProof_459 D w = (algebraMap P.K L).mapMatrix
      (Matrix.of fun l i => CharZeroIntermediateFieldCondition_4.TagMatrixIccData.derivationInProof_17 P u i (w l) / w l) := by
    ext l i
    simp [matrixInProof_459, hD, map_div₀]
  rw [h, ← RingHom.map_det, CharZeroIntermediateFieldCondition_4.TagMatrixIccData.matrixDetEqMatrix P u hu w, mul_div_assoc,
    div_self hu, mul_one]

theorem matrixIdentity_437 {K L : Type} [Field K] [Field L] [CharZero L] [Algebra K L] {n : ℕ}
    (F D : Fin n → Derivation ℚ L L) (ξ : Fin n → L)
    (hD : ∀ l z, D l z = ∑ k, D l (ξ k) / ξ k * F k z) (w : Fin n → K) :
    matrixInProof_459 D w = matrixInProof_459 F w * matrixInProof_459 D ξ := by
  ext a l
  simp only [matrixInProof_459, Matrix.mul_apply, Matrix.of_apply, Algebra.algebraMap_self, RingHom.id_apply]
  rw [hD l, Finset.sum_div]
  exact Finset.sum_congr rfl fun k _ => by ring

end Arithmetic.CompleteVarieties.IdealSheafHeights.LiftLiftConditionCondition
