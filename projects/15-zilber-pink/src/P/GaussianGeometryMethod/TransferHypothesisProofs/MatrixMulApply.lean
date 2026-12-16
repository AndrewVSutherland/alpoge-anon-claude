import P.GaussianGeometryMethod.DependencyLiftSteps.BirationalData

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.BoundedDegreeImpl
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits
open ArithmeticProofFramework.ResidueGeometry (PrimeFieldClosure)

section WittCoordinateVanishing

variable {σ : Type} [Fintype σ] [DecidableEq σ] {R : Type*} [CommRing R]

private def MatrixCondition_33 (s : Finset σ) (g : Matrix σ σ R) : Prop :=
  ∀ i ∉ s, ∀ j, g i j = (1 : Matrix σ σ R) i j

private def ArithmeticAllDegreesFormCondition_86 (o : σ → ℕ) (g : Matrix σ σ R) : Prop := ∀ i j, g i j ≠ 0 → o i ≤ o j

private lemma matrixMulAssoc {o : σ → ℕ} {Q : Matrix σ σ R → Prop}
    (hT : ∀ a b (x : R), a ≠ b → o a ≤ o b → Q (Matrix.transvection a b x))
    (hmul : ∀ g h, Q g → Q h → Q (g * h)) {a b : σ} (hab : a ≠ b) (aMemB : o a ≤ o b) (c : R)
    {g : Matrix σ σ R} (h : Q (Matrix.transvection a b c * g)) : Q g := by
  have := hmul _ _ (hT a b (-c) hab aMemB) h
  rwa [← Matrix.mul_assoc, Matrix.transvection_mul_transvection_same _ _ hab, neg_add_cancel,
    Matrix.transvection_zero, Matrix.one_mul] at this

private lemma matrixMulAssoc_3 {o : σ → ℕ} {Q : Matrix σ σ R → Prop}
    (hT : ∀ a b (x : R), a ≠ b → o a ≤ o b → Q (Matrix.transvection a b x))
    (hmul : ∀ g h, Q g → Q h → Q (g * h)) {a b : σ} (hab : a ≠ b) (aMemB : o a ≤ o b) (c : R)
    {g : Matrix σ σ R} (h : Q (g * Matrix.transvection a b c)) : Q g := by
  have := hmul _ _ h (hT a b (-c) hab aMemB)
  rwa [Matrix.mul_assoc, Matrix.transvection_mul_transvection_same _ _ hab, add_neg_cancel,
    Matrix.transvection_zero, Matrix.mul_one] at this

private lemma matrixConditionMatrix_3 {s : Finset σ} {g : Matrix σ σ R} (hg : MatrixCondition_33 s g) {a : σ}
    (ha : a ∈ s) (b : σ) (c : R) : MatrixCondition_33 s (Matrix.transvection a b c * g) := by
  intro i hi j
  rw [Matrix.transvection_mul_apply_of_ne _ _ _ _ (by rintro rfl; exact hi ha)]
  exact hg i hi j

private lemma matrixTransvection_5 {o : σ → ℕ} {g : Matrix σ σ R} (hg : ArithmeticAllDegreesFormCondition_86 o g)
    {a b : σ} (hab : o a ≤ o b) (c : R) : ArithmeticAllDegreesFormCondition_86 o (Matrix.transvection a b c * g) := by
  intro i j h
  by_cases hi : i = a
  · subst hi
    rw [Matrix.transvection_mul_apply_same] at h
    by_cases h0 : g i j = 0
    · rw [h0, zero_add] at h
      exact hab.trans (hg b j (right_ne_zero_of_mul h))
    · exact hg i j h0
  · rw [Matrix.transvection_mul_apply_of_ne _ _ _ _ hi] at h
    exact hg i j h

private lemma matrixTransvection_7 {o : σ → ℕ} {g : Matrix σ σ R} (hg : ArithmeticAllDegreesFormCondition_86 o g)
    {a b : σ} (hab : o a ≤ o b) (c : R) : ArithmeticAllDegreesFormCondition_86 o (g * Matrix.transvection a b c) := by
  intro i j h
  by_cases hj : j = b
  · subst hj
    rw [Matrix.mul_transvection_apply_same] at h
    by_cases h0 : g i j = 0
    · rw [h0, zero_add] at h
      exact (hg i a (right_ne_zero_of_mul h)).trans hab
    · exact hg i j h0
  · rw [Matrix.mul_transvection_apply_of_ne _ _ _ _ hj] at h
    exact hg i j h

private lemma matrixEqDet_2 {a b : σ} (hab : a ≠ b) (c : R) (g : Matrix σ σ R) :
    (Matrix.transvection a b c * g).det = g.det := by
  simp [Matrix.det_mul, hab]

private lemma matrixEqDet {a b : σ} (hab : a ≠ b) (c : R) (g : Matrix σ σ R) :
    (g * Matrix.transvection a b c).det = g.det := by
  simp [Matrix.det_mul, hab]

variable {K : Type*} [Field K]

private lemma pushNotInProof_4 {o : σ → ℕ} {Q : Matrix σ σ R → Prop}
    (hT : ∀ a b (x : R), a ≠ b → o a ≤ o b → Q (Matrix.transvection a b x))
    (hmul : ∀ g h, Q g → Q h → Q (g * h)) (φ : R →+* K) (hφ : ∀ x, φ x ≠ 0 → IsUnit x) {k : σ}
    {s : Finset σ} (hk : k ∈ s) (hminImpl : ∀ i ∈ s, o k ≤ o i)
    (H : ∀ g : Matrix σ σ R, MatrixCondition_33 s g → IsUnit g.det → ArithmeticAllDegreesFormCondition_86 o g → IsUnit (g k k) → Q g)
    (g : Matrix σ σ R) (hg : MatrixCondition_33 s g) (hd : IsUnit g.det) (ho : ArithmeticAllDegreesFormCondition_86 o g) : Q g := by
  obtain ⟨i, hi⟩ : ∃ i, φ (g i k) ≠ 0 := by
    by_contra h
    push Not at h
    have h1 := RingHom.map_det φ g
    rw [Matrix.det_eq_zero_of_column_eq_zero (A := φ.mapMatrix g) k fun i => by simpa using h i]
      at h1
    exact (hd.map φ).ne_zero h1
  by_cases hkkImpl : φ (g k k) = 0
  · have hik : i ≠ k := fun h => hi (h ▸ hkkImpl)
    have hmem : i ∈ s := by
      by_contra hn
      exact hi (by rw [hg i hn k, Matrix.one_apply_ne hik, map_zero])
    have aMemB : o k ≤ o i := hminImpl i hmem
    apply matrixMulAssoc hT hmul (Ne.symm hik) aMemB 1
    refine H _ (matrixConditionMatrix_3 hg hk _ _)
      (by rw [matrixEqDet_2 (Ne.symm hik)]; exact hd)
      (matrixTransvection_5 ho aMemB _) (hφ _ ?_)
    rw [Matrix.transvection_mul_apply_same, map_add, hkkImpl, one_mul, zero_add]
    exact hi
  · exact H g hg hd ho (hφ _ hkkImpl)

omit [Field K] in
private lemma matrixMatrixCondition {o : σ → ℕ} {Q : Matrix σ σ R → Prop}
    (hT : ∀ a b (x : R), a ≠ b → o a ≤ o b → Q (Matrix.transvection a b x))
    (hmul : ∀ g h, Q g → Q h → Q (g * h)) {k : σ} {s : Finset σ} (hk : k ∈ s) {u : R}
    (hu : IsUnit u)
    (H : ∀ g : Matrix σ σ R, MatrixCondition_33 s g → IsUnit g.det → ArithmeticAllDegreesFormCondition_86 o g → g k k = u →
      (∀ j, j ≠ k → g k j = 0) → Q g)
    (t : Finset σ) : ∀ g : Matrix σ σ R, MatrixCondition_33 s g → IsUnit g.det → ArithmeticAllDegreesFormCondition_86 o g →
      g k k = u → (∀ j, j ≠ k → j ∉ t → g k j = 0) → Q g := by
  induction t using Finset.induction_on with
  | empty =>
    exact fun g hg hd ho hkkImpl h0 => H g hg hd ho hkkImpl fun j hj => h0 j hj (Finset.notMem_empty j)
  | insert j t hjtImpl ih =>
    intro g hg hd ho hkkImpl h0
    by_cases hz : j = k ∨ g k j = 0
    · refine ih g hg hd ho hkkImpl fun l hl hlt => ?_
      by_cases hlj : l = j
      · subst hlj; exact hz.resolve_left hl
      · exact h0 l hl (by simp [hlj, hlt])
    push Not at hz
    have aMemB : o k ≤ o j := ho k j hz.2
    apply matrixMulAssoc_3 hT hmul (Ne.symm hz.1) aMemB (-(Ring.inverse u * g k j))
    have hcol : ∀ i b, b ≠ j →
        (g * Matrix.transvection k j (-(Ring.inverse u * g k j))) i b = g i b :=
      fun i b hb => Matrix.mul_transvection_apply_of_ne _ _ _ _ hb _ _
    refine ih _ ?_ (by rw [matrixEqDet (Ne.symm hz.1)]; exact hd)
      (matrixTransvection_7 ho aMemB _) (by rw [hcol _ _ (Ne.symm hz.1), hkkImpl]) ?_
    · intro i hi b
      have hik : i ≠ k := fun h => hi (h ▸ hk)
      by_cases hb : b = j
      · subst hb
        rw [Matrix.mul_transvection_apply_same, hg i hi k, Matrix.one_apply_ne hik, mul_zero,
          add_zero]
        exact hg i hi _
      · rw [hcol _ _ hb]; exact hg i hi b
    · intro l hl hlt
      by_cases hlj : l = j
      · subst hlj
        rw [Matrix.mul_transvection_apply_same, hkkImpl, neg_mul, mul_right_comm,
          Ring.inverse_mul_cancel _ hu, one_mul, add_neg_cancel]
      · rw [hcol _ _ hlj]; exact h0 l hl (by simp [hlj, hlt])

omit [Field K] in
private lemma updateInverse {o : σ → ℕ} {Q : Matrix σ σ R → Prop}
    (hD : ∀ d : σ → R, (∀ i, IsUnit (d i)) → Q (Matrix.diagonal d))
    (hmul : ∀ g h, Q g → Q h → Q (g * h)) {k : σ} {s : Finset σ}
    (H : ∀ g : Matrix σ σ R, MatrixCondition_33 (s.erase k) g → IsUnit g.det → ArithmeticAllDegreesFormCondition_86 o g → Q g)
    (g : Matrix σ σ R) (hg : MatrixCondition_33 s g) (hd : IsUnit g.det) (ho : ArithmeticAllDegreesFormCondition_86 o g)
    (hu : IsUnit (g k k)) (hr : ∀ j, j ≠ k → g k j = 0) : Q g := by
  set d : σ → R := Function.update 1 k (g k k) with hSubEqD
  set e : σ → R := Function.update 1 k (Ring.inverse (g k k)) with measurableEquivPiFinSuccAbove
  have hdU : ∀ i, IsUnit (d i) := fun i => by
    by_cases hi : i = k
    · subst hi; simpa [d] using hu
    · simp [d, hi]
  have heU : ∀ i, IsUnit (e i) := fun i => by
    by_cases hi : i = k
    · subst hi; simpa [e] using hu.ringInverse
    · simp [e, hi]
  have hde : (fun i => d i * e i) = fun _ => 1 := by
    funext i
    by_cases hi : i = k
    · subst hi; simp [d, e, Ring.mul_inverse_cancel _ hu]
    · simp [d, e, hi]
  have hrows : MatrixCondition_33 (s.erase k) (Matrix.diagonal e * g) := by
    intro i hi j
    rw [Matrix.diagonal_mul]
    by_cases hik : i = k
    · subst hik
      by_cases hj : j = i
      · subst hj; simp [e, Ring.inverse_mul_cancel _ hu]
      · simp [hr j hj, Matrix.one_apply_ne (Ne.symm hj)]
    · have his : i ∉ s := fun h => hi (Finset.mem_erase.2 ⟨hik, h⟩)
      simp [e, hik, hg i his j]
  have hdetImpl : IsUnit (Matrix.diagonal e * g).det := by
    rw [Matrix.det_mul, Matrix.det_diagonal]
    exact (IsUnit.prod_univ_iff.2 heU).mul hd
  have hresp : ArithmeticAllDegreesFormCondition_86 o (Matrix.diagonal e * g) := by
    intro i j h
    rw [Matrix.diagonal_mul] at h
    exact ho i j (right_ne_zero_of_mul h)
  have := hmul _ _ (hD d hdU) (H _ hrows hdetImpl hresp)
  rwa [← Matrix.mul_assoc, Matrix.diagonal_mul_diagonal, hde, Matrix.diagonal_one, Matrix.one_mul]
    at this

private theorem matrixMatrixCondition_3 {o : σ → ℕ} {Q : Matrix σ σ R → Prop}
    (hT : ∀ a b (x : R), a ≠ b → o a ≤ o b → Q (Matrix.transvection a b x))
    (hD : ∀ d : σ → R, (∀ i, IsUnit (d i)) → Q (Matrix.diagonal d))
    (hmul : ∀ g h, Q g → Q h → Q (g * h)) (φ : R →+* K) (hφ : ∀ x, φ x ≠ 0 → IsUnit x)
    (g : Matrix σ σ R) (hd : IsUnit g.det) (ho : ArithmeticAllDegreesFormCondition_86 o g) : Q g := by
  suffices ∀ s : Finset σ, ∀ g : Matrix σ σ R, MatrixCondition_33 s g → IsUnit g.det → ArithmeticAllDegreesFormCondition_86 o g →
      Q g from
    this Finset.univ g (fun i hi => absurd (Finset.mem_univ i) hi) hd ho
  intro s
  induction s using Finset.strongInduction with
  | H s ih =>
    intro g hg hd ho
    rcases s.eq_empty_or_nonempty with rfl | hNeInProof
    · have : g = 1 := Matrix.ext fun i j => hg i (Finset.notMem_empty i) j
      subst this
      simpa using hD 1 fun _ => isUnit_one
    obtain ⟨k, hk, hminImpl⟩ := s.exists_min_image o hNeInProof
    refine pushNotInProof_4 hT hmul φ hφ hk hminImpl (fun g hg hd ho hu => ?_) g hg hd ho
    refine matrixMatrixCondition hT hmul hk hu (fun g hg hd ho hkkImpl hr => ?_) Finset.univ g hg hd ho rfl
      fun _ _ h => absurd (Finset.mem_univ _) h
    exact updateInverse hD hmul (ih _ (Finset.erase_ssubset hk)) g hg hd ho (hkkImpl ▸ hu) hr

end WittCoordinateVanishing

section Witt

variable {p : ℕ} [Fact p.Prime] [NeZero p]

omit [NeZero p] in
private lemma wittVectorConstantCoeff_2 {B σ : Type} [Fintype σ] [DecidableEq σ] {G : Matrix σ σ (WittVectorSubfieldCarrier p)}
    (hG : IsUnit G.det) {M : Matrix σ B (WittVectorSubfieldCarrier p)} (hM : OrthonormalCondition M) : OrthonormalCondition (G * M) := by
  let φ : WittVectorSubfieldCarrier p →+* PrimeFieldClosure p := WittVector.constantCoeff
  have hc : ∀ x : WittVectorSubfieldCarrier p, x.coeff 0 = φ x := fun _ => rfl
  have hIsUnitEqBy_4 : IsUnit (G.map φ) := by
    rw [Matrix.isUnit_iff_isUnit_det, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
    exact hG.map φ
  have hLinearIndependentEqHM : LinearIndependent (PrimeFieldClosure p) (M.map φ).row := hM
  have hinj : LinearMap.ker (Matrix.vecMulLinear (M.map φ)) = ⊥ :=
    LinearMap.ker_eq_bot.2 (Matrix.vecMul_injective_iff.2 hLinearIndependentEqHM)
  have h := (Matrix.linearIndependent_rows_of_isUnit hIsUnitEqBy_4).map' _ hinj
  unfold OrthonormalCondition
  convert h using 1
  funext α l
  simp only [hc, Matrix.mul_apply, map_sum, map_mul]
  rfl

private theorem mulIdentity_139 {W : ResidueGeometry.ResidueGaussianGeometry p} {n : ℕ} {ζ : BotStepLinesCases W n} {ξ : SubmoduleZModCarrier W n} {κ : ℝ}
    (hξ : BaseSubmoduleZModBotData ζ ξ κ) {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ] [DecidableEq σ]
    (Z : 𝒜 → MixedSampleSpace → ZMod (p ^ n)) (hZImpl : IsUniformLocal fun ω α => Z α ω) (a : σ × Fin n → ℝ≥0) (o : σ → ℕ)
    (hlev : ∀ α γ, o α ≤ o γ → ∀ m, subMembership (fun j => a (α, j)) m ≤ subMembership (fun j => a (γ, j)) m)
    (G : Matrix σ σ (WittVectorSubfieldCarrier p)) (hG : IsUnit G.det) (ho : ∀ α β, G α β ≠ 0 → o α ≤ o β)
    (M : Matrix σ 𝒜 (WittVectorSubfieldCarrier p)) (hM : OrthonormalCondition M) : ξ Z (G * M) a = ξ Z M a := by
  let Q : Matrix σ σ (WittVectorSubfieldCarrier p) → Prop := fun G =>
    IsUnit G.det ∧ ∀ M : Matrix σ 𝒜 (WittVectorSubfieldCarrier p), OrthonormalCondition M → ξ Z (G * M) a = ξ Z M a
  have hT : ∀ b c (x : WittVectorSubfieldCarrier p), b ≠ c → o b ≤ o c → Q (Matrix.transvection b c x) := by
    intro b c x hbc aMemB
    refine ⟨by rw [Matrix.det_transvection_of_ne _ _ hbc]; exact isUnit_one, fun M hM => ?_⟩
    have hM' : Matrix.transvection b c x * M =
        M.updateRow b (M b + ((p : WittVectorSubfieldCarrier p) ^ 0 * x) • M c) := by
      ext i l
      by_cases hi : i = b
      · subst hi; simp [Matrix.transvection_mul_apply_same]
      · simp [Matrix.transvection_mul_apply_of_ne _ _ _ _ hi, hi]
    rw [hM']
    exact hξ.mvPolynomialDvdAeval Z M a b c 0 x hbc hZImpl hM fun m => hlev b c aMemB m
  have hD : ∀ d : σ → WittVectorSubfieldCarrier p, (∀ i, IsUnit (d i)) → Q (Matrix.diagonal d) := by
    intro d hd
    refine ⟨by rw [Matrix.det_diagonal]; exact IsUnit.prod_univ_iff.2 hd, fun M hM => ?_⟩
    have hM' : Matrix.diagonal d * M = Matrix.of fun α l => d α * M α l := by
      ext i l
      simp [Matrix.diagonal_mul]
    rw [hM']
    exact hξ.unit Z M a d hZImpl hM hd
  have hmul : ∀ g h, Q g → Q h → Q (g * h) := fun g h hg hh =>
    ⟨by rw [Matrix.det_mul]; exact hg.1.mul hh.1, fun M hM => by
      rw [Matrix.mul_assoc, hg.2 _ (wittVectorConstantCoeff_2 hh.1 hM), hh.2 M hM]⟩
  exact (matrixMatrixCondition_3 hT hD hmul WittVector.constantCoeff
    (fun x hx => WittVector.isUnit_of_coeff_zero_ne_zero x hx) G hG ho).2 M hM

end Witt

theorem matrixMulApply_4 : TypConditionCondition_2 := by
  intro hAdjoinEqBy_2 A n S P 𝒜 σ _ _ _ _ w E o g hP hw hE ho hdetImpl hg
  have hmapImpl : (Matrix.of fun α l => P.2 ((g * Matrix.of w) α l)) =
      g.map P.2 * Matrix.of fun α l => P.2 (w α l) := by
    ext α l
    simp [Matrix.mul_apply, map_sum]
  have hG : IsUnit (g.map P.2).det := by
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]
    exact hdetImpl
  have hMapRingHomIdentity : ∀ α β, g.map P.2 α β ≠ 0 → o α ≤ o β := fun α β h =>
    hg α β fun h0 => h (by simp [h0])
  have hlev : ∀ α γ, o α ≤ o γ → ∀ m,
      subMembership (fun j : Fin n => cardIffValuationIdentity o (α, j)) m ≤ subMembership (fun j : Fin n => cardIffValuationIdentity o (γ, j)) m := by
    intro α γ hαγ m
    rw [(hAdjoinEqBy_2 S o ho).2.2.1 α m, (hAdjoinEqBy_2 S o ho).2.2.1 γ m]
    split_ifs with h1 h2
    · exact le_rfl
    · exact absurd (lt_of_lt_of_le h1 hαγ) h2
    · exact zero_le
    · exact le_rfl
  refine ⟨?_, ?_⟩
  · unfold MatrixCondition_2
    rw [hmapImpl]
    exact wittVectorConstantCoeff_2 hG hw
  · unfold SubReadSurjReadData.mvPolynomialEqAeval
    rw [hmapImpl]
    exact mulIdentity_139 (S.cont P hP).matrixNeZero E hE (cardIffValuationIdentity o) o hlev _ hG hMapRingHomIdentity _ hw

end Arithmetic.AllDegreesForm.GaussianGeometryMethod.BoundedDegreeImpl
