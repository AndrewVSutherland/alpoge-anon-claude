module

public import P.GaloisPrimeEstimates.GaloisConjugateShifts.ArtinLSeries
public import P.GaloisPrimeEstimates.GaloisConjugateShifts.PrimesZModIdentity
public import P.GaloisPrimeEstimates.GaloisConjugateShifts.Primes
public import P.GaloisPrimeEstimates.GaloisConjugateShifts.MatrixZMod
public import P.ResidueConePoints.TransvectionCones.Reindex

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField

noncomputable section

namespace ArtinLSeries.GaloisConjugateShifts.CurryArrowCongrTheory

open ZeroFreeHalfPlane ZeroFreeHalfPlane.Field ZeroFreeHalfPlane.Field.QuantitativeImpl ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

private theorem distBound_300 {X : Type} [MetricSpace X] [RadialMetricAction X] [IsCompleteCAT0 X] (u v a b c d : X) :
    dist ((((u ⊞₂ a) ⊞₂ b) ⊞₂ c) ⊞₂ d) ((((v ⊞₂ a) ⊞₂ b) ⊞₂ c) ⊞₂ d) ≤ dist u v := by
  have h1 := distBound (((u ⊞₂ a) ⊞₂ b) ⊞₂ c) d (((v ⊞₂ a) ⊞₂ b) ⊞₂ c) d
  have h2 := distBound ((u ⊞₂ a) ⊞₂ b) c ((v ⊞₂ a) ⊞₂ b) c
  have h3 := distBound (u ⊞₂ a) b (v ⊞₂ a) b
  have h4 := distBound u a v a
  simp only [dist_self, add_zero] at h1 h2 h3 h4
  linarith

open Classical in
theorem zModGtDepth {w : PairMemDomUpperData L} {ω : TotalDegreeRegularCondition} {S G : ℝ} (hreg : w.UltrafilterFilterAtTopUniformOnData ω S G) {n : ℕ} {σ : Type}
    [Fintype σ] {a : Nat.Primes → σ × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} (ha : MeasurableConditionCardCondition ω S n a)
    (hσ : 2 * (Fintype.card (σ × (L ≃ₐ[ℚ] L)) : ℝ) ≤ S) {q q' : σ → ℕ} [∀ α, NeZero (q α)]
    [∀ α, NeZero (q' α)] (hq : w.MatrixPosCardBitsData ω S n q) (hq' : w.MatrixPosCardBitsData ω S n q') (hqqImpl : ∀ α, (q' α : ℝ) * S ^ 20 ≤ q α)
    (hbig : ∀ α, ∀ P ∈ ω.S, (Fintype.card w.D : ℝ) * (P : ℝ) ^ n * S ^ 20 ≤ q' α)
    {θ T : ℝ≥0} (hθ : (θ : ℝ) ≤ S) (hTS : (T : ℝ) = S)
    {Z : MixedSampleSpace → (α : σ) → expIdentity w.D (q α)} {X' : MixedSampleSpace → (α : σ) → expIdentity w.D (q' α)} {I I' : Finset MixedAlphabetIndex}
    (hd : Disjoint I I') (setoidInProof_19 : IsUniformLocal (pairVariables Z X')) (submoduleSize_26 : IsDeterminedBy Z (submoduleSize I)) (hIZ : IsDeterminedBy (submoduleSize I) Z)
    (hXI : IsDeterminedBy X' (submoduleSize I')) (hIX : IsDeterminedBy (submoduleSize I') X') {y₀ : w.W.M.F} {f₀ : Nat.Primes → ℝ}
    (rationalInProof_6 : ∀ P ∈ ω.S, ∀ E : σ × (L ≃ₐ[ℚ] L) → MixedSampleSpace → ZMod ((P : ℕ) ^ n),
      w.SubmoduleCondition_2 P n (rankLeMinpoly S) E (eqvInProof_8 w fun α o => expIdentity_3 (w.linearIndependentMemSubmodule 1) (Z o α) (lieLeNorm (w.linearIndependentMemSubmodule 1) (X' o α))) →
        dist (w.polynomialIdentity P y₀) (w.derivationInProof.lNeCard P n (a P) E) ≤ f₀ P)
    (y : w.W.M.F) {P : Nat.Primes} (hP : P ∈ ω.S) :
    ∃ E : (σ ⊕ σ) × (L ≃ₐ[ℚ] L) → MixedSampleSpace → ZMod ((P : ℕ) ^ n),
      w.SubmoduleCondition_2 P n (4 * rankLeMinpoly S) E (eqvInProof_8 w fun γ o => ArithmeticCondition.submoduleExpIdentity_12 Z X' γ o) ∧
      (dist (w.polynomialIdentity P y) ((((w.polynomialIdentity P y₀ ⊞₂ θ • entropyFiltration (w.A.res P) X') ⊞₂ T • entropyFiltration (w.A.res P) Z) ⊞₂
          T • negCoordinateFiltration (w.A.res P) I) ⊞₂ θ • negCoordinateFiltration (w.A.res P) I') ≤ S⁻¹ ^ 8 →
        dist (w.polynomialIdentity P y) (w.derivationInProof.lNeCard P n (primesInProof_14 a θ P) E) ≤ f₀ P + S⁻¹ ^ 2) := by
  classical
  have hSBound_3 : (100 : ℝ) ≤ S := hreg.1.1
  have hS0 : (0 : ℝ) < S := by linarith
  have hω : w.subalgebraInProof ω := hreg.2.1
  have hD : (Fintype.card w.D : ℝ) ≤ S := hreg.finrankLeNcard
  have hCardEqHbound : (Fintype.card (σ × (L ≃ₐ[ℚ] L)) : ℝ) ≤ S := by
    have := (Nat.cast_nonneg (Fintype.card (σ × (L ≃ₐ[ℚ] L))) : (0 : ℝ) ≤ _); linarith
  have hcard : (Fintype.card σ : ℝ) ≤ S := by
    have hG : 1 ≤ Fintype.card (L ≃ₐ[ℚ] L) := Fintype.card_pos
    have h1 : (Fintype.card σ : ℝ) ≤ Fintype.card (σ × (L ≃ₐ[ℚ] L)) := by
      rw [Fintype.card_prod]; exact_mod_cast Nat.le_mul_of_pos_right _ hG
    linarith
  have hUnfoldIdentity : 0 ≤ ZeroFreeHalfPlane.rankLeMinpoly S := by unfold ZeroFreeHalfPlane.rankLeMinpoly; positivity
  have hByIdentity_27 : ZeroFreeHalfPlane.rankLeMinpoly S ≤ 1 / 10 := by
    have hinv : S⁻¹ ≤ 1 / 100 := by rw [inv_le_comm₀ hS0 (by norm_num)]; linarith
    unfold ZeroFreeHalfPlane.rankLeMinpoly
    calc S⁻¹ ^ 20 ≤ S⁻¹ ^ 1 := pow_le_pow_of_le_one (by positivity) (by linarith) (by norm_num)
      _ ≤ 1 / 10 := by rw [pow_one]; linarith
  have hMulEqBy_48 : S * ZeroFreeHalfPlane.rankLeMinpoly S ≤ 1 / 100 := by
    have hinv : S⁻¹ ≤ 1 / 100 := by rw [inv_le_comm₀ hS0 (by norm_num)]; linarith
    have : S * ZeroFreeHalfPlane.rankLeMinpoly S = S⁻¹ ^ 19 := by unfold ZeroFreeHalfPlane.rankLeMinpoly; field_simp
    rw [this]
    calc S⁻¹ ^ 19 ≤ S⁻¹ ^ 1 := pow_le_pow_of_le_one (by positivity) (by linarith) (by norm_num)
      _ ≤ 1 / 100 := by rw [pow_one]; linarith
  have hMulEqLeMulOfOneLeLeft_10 : ZeroFreeHalfPlane.rankLeMinpoly S ≤ S * ZeroFreeHalfPlane.rankLeMinpoly S := le_mul_of_one_le_left hUnfoldIdentity (by linarith)
  have hValueNonneg_28 : (1 : ℝ) ≤ S ^ 20 := one_le_pow₀ (by linarith)
  have hdivImpl : ∀ x y : ℝ, 0 ≤ x → x * S ^ 20 ≤ y → x / y ≤ ZeroFreeHalfPlane.rankLeMinpoly S := by
    intro x y hx hxy
    rcases eq_or_lt_of_le hx with hx0 | hx0
    · rw [← hx0, zero_div]; exact hUnfoldIdentity
    have hy : 0 < y := lt_of_lt_of_le (by positivity) hxy
    rw [div_le_iff₀ hy]
    unfold ZeroFreeHalfPlane.rankLeMinpoly
    rw [inv_pow]
    calc x = (S ^ 20)⁻¹ * (x * S ^ 20) := by field_simp
      _ ≤ (S ^ 20)⁻¹ * y := mul_le_mul_of_nonneg_left hxy (by positivity)
  have hSp : P ∈ w.submoduleAddSubmonoid := hω hP
  have naturalInProof_35 : 7 ≤ (P : ℕ) := ω.naturalInProof P hP
  haveI hm0 : NeZero ((P : ℕ) ^ n) := ⟨pow_ne_zero n P.2.ne_zero⟩
  have hZu : IsUniformLocal Z := (indepIff.1 setoidInProof_19).1
  have hXLeExp : IsUniformLocal X' := (indepIff.1 setoidInProof_19).2.1
  have realInProof_54 : ∀ α, (q' α : ℝ) ≤ q α := fun α =>
    (le_mul_of_one_le_right (Nat.cast_nonneg _) hValueNonneg_28).trans (hqqImpl α)
  have hCardIdentity_124 : ∀ α, (Fintype.card w.D : ℝ) * (((P : ℕ) ^ n : ℕ) : ℝ) * S ^ 20 ≤ q' α := fun α => by
    rw [Nat.cast_pow]; exact hbig α P hP
  have hCardIdentity_175 : ∀ α, (Fintype.card w.D : ℝ) * (((P : ℕ) ^ n : ℕ) : ℝ) / q' α ≤ ZeroFreeHalfPlane.rankLeMinpoly S := fun α =>
    hdivImpl _ _ (by positivity) (hCardIdentity_124 α)
  have hCardIdentity_134 : ∀ α, (Fintype.card w.D : ℝ) * (((P : ℕ) ^ n : ℕ) : ℝ) / q α ≤ ZeroFreeHalfPlane.rankLeMinpoly S := fun α =>
    hdivImpl _ _ (by positivity) ((hCardIdentity_124 α).trans (realInProof_54 α))
  have hInrGt_2 : ∀ α, (Fintype.card w.D : ℝ) * q' α / q α ≤ S * ZeroFreeHalfPlane.rankLeMinpoly S := fun α => by
    rw [mul_div_assoc]
    exact mul_le_mul hD (hdivImpl _ _ (Nat.cast_nonneg _) (hqqImpl α)) (by positivity) hS0.le
  have hPowIdentity_56 : ∀ α, 4 * (((P : ℕ) ^ n : ℕ) : ℝ) * S ^ 20 ≤ q α := fun α => by
    rw [Nat.cast_pow]; exact (hq α).2 P hP
  have hPowIdentity_71 : ∀ α, 4 * (((P : ℕ) ^ n : ℕ) : ℝ) * S ^ 20 ≤ q' α := fun α => by
    rw [Nat.cast_pow]; exact (hq' α).2 P hP
  obtain ⟨Θ, carrierInProof, _, _, _, _, _, _, dec, bIdentity, F, F', Q, Q', hinj, hinjImpl, hdec, bIdentity_56, hU, hZF, indepInProof_44⟩ :=
    injectiveIdentity_8 setoidInProof_19 (m := (P : ℕ) ^ n) (fun α => ZeroFreeHalfPlane.ArithmeticCondition.mLeQ hSBound_3 (hPowIdentity_56 α))
      (fun α => ZeroFreeHalfPlane.ArithmeticCondition.mLeQ hSBound_3 (hPowIdentity_71 α))
  have hE0 := NcardLeCardMeasureRealBiUnionTheory.elimGt_13 w hSp hdec bIdentity_56 hU (t := 4 * ZeroFreeHalfPlane.rankLeMinpoly S)
    (fun α => (hZF α).trans ((hCardIdentity_134 α).trans (by linarith)))
    (fun α => (indepInProof_44 α).trans ((hCardIdentity_175 α).trans (by linarith)))
  refine ⟨_, hE0, fun hgood => ?_⟩
  obtain ⟨hA, -, differentiableOnEqExp⟩ := id ha
  have hPrimesGt_2 : ∀ i, MeasurableCondition n (a P i) := (hA P hP).1
  have hbdP : ∀ i j μ, (a P i j μ : ℝ) ≤ S := (hA P hP).2
  have naturalInProof_40 : (n : ℝ) * Real.log P ≤ S := differentiableOnEqExp P hP
  have realInProof_31 : ∀ α, ∀ P' ∈ ω.S, (P' : ℕ) ^ n ≤ q α := fun α P' hP' =>
    ZeroFreeHalfPlane.ArithmeticCondition.mLeQ hSBound_3 (by rw [Nat.cast_pow]; exact (hq α).2 P' hP')
  have hCardEqHP : ∀ α, ∀ P' ∈ ω.S, (Fintype.card w.D : ℝ) * (P' : ℝ) ^ n * S ^ 20 ≤ q α := fun α P' hP' =>
    (hbig α P' hP').trans (realInProof_54 α)
  obtain ⟨-, -, htP⟩ := lamInProof_38 (by linarith) hω ha realInProof_31 hCardEqHP
    (X := fun α o => expIdentity_3 (w.linearIndependentMemSubmodule 1) (Z o α) (ZeroFreeHalfPlane.Field.lieLeNorm (w.linearIndependentMemSubmodule 1) (X' o α))) (ArithmeticCondition.expIdentityGt_2 (w.linearIndependentMemSubmodule 1) setoidInProof_19)
  obtain ⟨-, -, -, E'', hE''⟩ := htP P hP
  obtain ⟨hsuImpl, derivationInProof_135⟩ := NcardLeCardMeasureRealBiUnionTheory.matrixZModLeCard w hSp hdec bIdentity_56 setoidInProof_19 hU hZF indepInProof_44
  have hLogLeS : 0 ≤ (n : ℝ) * Real.log P :=
    mul_nonneg (Nat.cast_nonneg n) (Real.log_nonneg (by exact_mod_cast (Nat.Prime.one_lt P.2).le))
  have realInProof_51 : ∀ t h : ℝ, 0 ≤ toFunToLex t h := fun t h => Real.sqrt_nonneg _
  have h1 : dist (w.polynomialIdentity P y₀) (w.derivationInProof.lNeCard P n (a P) (fun i o => euclideanSpaceSpace (w.linearIndependentMemSubmodule 1) (NcardLeCardMeasureRealBiUnionTheory.matrixZMod w P hSp n) (F o i.1) i.2 + euclideanSpaceSpace (w.linearIndependentMemSubmodule 1) (NcardLeCardMeasureRealBiUnionTheory.matrixZMod w P hSp n) (F' o i.1) i.2)) ≤
      f₀ P + S⁻¹ ^ 4 := by
    have isSymmInProof_33 : ∀ i : σ × (L ≃ₐ[ℚ] L), eventProbability (fun o => E'' i o ≠ euclideanSpaceSpace (w.linearIndependentMemSubmodule 1) (NcardLeCardMeasureRealBiUnionTheory.matrixZMod w P hSp n) (F o i.1) i.2 + euclideanSpaceSpace (w.linearIndependentMemSubmodule 1) (NcardLeCardMeasureRealBiUnionTheory.matrixZMod w P hSp n) (F' o i.1) i.2) ≤
        ZeroFreeHalfPlane.rankLeMinpoly S + (ZeroFreeHalfPlane.rankLeMinpoly S + ZeroFreeHalfPlane.rankLeMinpoly S + S * ZeroFreeHalfPlane.rankLeMinpoly S) := fun i =>
      (ZeroFreeHalfPlane.ArithmeticCondition.addBound_66 (E'' i)
        (fun o => w.fractionRingAlgebraMap P n (i.2 • ZeroFreeHalfPlane.Field.lieLeNorm (w.linearIndependentMemSubmodule 1)
          (expIdentity_3 (w.linearIndependentMemSubmodule 1) (Z o i.1) (ZeroFreeHalfPlane.Field.lieLeNorm (w.linearIndependentMemSubmodule 1) (X' o i.1)))))
        (fun o => euclideanSpaceSpace (w.linearIndependentMemSubmodule 1) (NcardLeCardMeasureRealBiUnionTheory.matrixZMod w P hSp n) (F o i.1) i.2 + euclideanSpaceSpace (w.linearIndependentMemSubmodule 1) (NcardLeCardMeasureRealBiUnionTheory.matrixZMod w P hSp n) (F' o i.1) i.2)).trans
          (add_le_add (hE''.2 i) ((derivationInProof_135 i.1 i.2).trans (by linarith [hCardIdentity_134 i.1, hCardIdentity_175 i.1, hInrGt_2 i.1])))
    have hfarImpl := w.derivationInProof.distLeCard P hPrimesGt_2 hbdP hE''.1 hsuImpl (by positivity) (by linarith) isSymmInProof_33
    have hAlgebraMapIdentity_15 : dist (w.derivationInProof.lNeCard P n (a P) E'')
        (w.derivationInProof.lNeCard P n (a P) (fun i o => euclideanSpaceSpace (w.linearIndependentMemSubmodule 1) (NcardLeCardMeasureRealBiUnionTheory.matrixZMod w P hSp n) (F o i.1) i.2 + euclideanSpaceSpace (w.linearIndependentMemSubmodule 1) (NcardLeCardMeasureRealBiUnionTheory.matrixZMod w P hSp n) (F' o i.1) i.2)) ≤ S⁻¹ ^ 4 := by
      refine hfarImpl.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hCardEqHbound (by linarith))
        (realInProof_51 _ _)).trans ?_)
      exact RpowLeRpowOfExponentGeInvLeOfInvLeTheory.mulLePow_28 hSBound_3 (by positivity) (by linarith) hLogLeS naturalInProof_40
    calc dist (w.polynomialIdentity P y₀) (w.derivationInProof.lNeCard P n (a P) (fun i o => euclideanSpaceSpace (w.linearIndependentMemSubmodule 1) (NcardLeCardMeasureRealBiUnionTheory.matrixZMod w P hSp n) (F o i.1) i.2 + euclideanSpaceSpace (w.linearIndependentMemSubmodule 1) (NcardLeCardMeasureRealBiUnionTheory.matrixZMod w P hSp n) (F' o i.1) i.2))
        ≤ dist (w.polynomialIdentity P y₀) (w.derivationInProof.lNeCard P n (a P) E'') + dist (w.derivationInProof.lNeCard P n (a P) E'')
            (w.derivationInProof.lNeCard P n (a P) (fun i o => euclideanSpaceSpace (w.linearIndependentMemSubmodule 1) (NcardLeCardMeasureRealBiUnionTheory.matrixZMod w P hSp n) (F o i.1) i.2 + euclideanSpaceSpace (w.linearIndependentMemSubmodule 1) (NcardLeCardMeasureRealBiUnionTheory.matrixZMod w P hSp n) (F' o i.1) i.2)) :=
          dist_triangle _ _ _
      _ ≤ f₀ P + S⁻¹ ^ 4 := add_le_add (rationalInProof_6 P hP E'' hE'') hAlgebraMapIdentity_15
  have hToSubringIdentity : S⁻¹ ^ 19 ≤ 1 := pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ (by linarith))
  have hct : (Fintype.card σ : ℝ) * ZeroFreeHalfPlane.rankLeMinpoly S ≤ S⁻¹ ^ 19 := by
    calc (Fintype.card σ : ℝ) * ZeroFreeHalfPlane.rankLeMinpoly S ≤ S * ZeroFreeHalfPlane.rankLeMinpoly S := mul_le_mul_of_nonneg_right hcard hUnfoldIdentity
      _ = S⁻¹ ^ 19 := by unfold ZeroFreeHalfPlane.rankLeMinpoly; field_simp
  have hRangeEqBy_6 : ∑ α, (Fintype.card w.D : ℝ) * (((P : ℕ) ^ n : ℕ) : ℝ) / q α ≤ S⁻¹ ^ 19 :=
    (Finset.sum_le_sum fun α _ => hCardIdentity_134 α).trans (by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; exact hct)
  have hCardIdentity_29 : ∑ α, (Fintype.card w.D : ℝ) * (((P : ℕ) ^ n : ℕ) : ℝ) / q' α ≤ S⁻¹ ^ 19 :=
    (Finset.sum_le_sum fun α _ => hCardIdentity_175 α).trans (by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; exact hct)
  have hHZ := ArithmeticCondition.expIdentityLePow_2 hZu hS0.le (fun α => (hq α).1) hcard
  have hHLeAdd := ArithmeticCondition.expIdentityLePow_2 hXLeExp hS0.le (fun α => (hq' α).1) hcard
  have hLogCard : 0 ≤ Real.log (Fintype.card ((α : σ) → expIdentity w.D (q α))) :=
    Real.log_nonneg (by exact_mod_cast Fintype.card_pos)
  have hZModIdentity_22 : 0 ≤ Real.log (Fintype.card ((α : σ) → expIdentity w.D (q' α))) :=
    Real.log_nonneg (by exact_mod_cast Fintype.card_pos)
  have hInjectiveIdentity_24 := (w.bijectiveGtMulSemiringAction hSp n).1
  have hη := (NcardLeCardMeasureRealBiUnionTheory.distLog (w.core P).W' (w.linearIndependentMemSubmodule 1) (NcardLeCardMeasureRealBiUnionTheory.matrixZMod w P hSp n) hInjectiveIdentity_24
    hZu hinj (indepIff.1 hU).1 hZF (hRangeEqBy_6.trans hToSubringIdentity)).trans
      (ZeroFreeHalfPlane.ArithmeticCondition.mulLePow_20 hSBound_3 (Finset.sum_nonneg fun α _ => by positivity) hRangeEqBy_6 hLogCard hHZ.2)
  have existsCongr := (NcardLeCardMeasureRealBiUnionTheory.distLog (w.core P).W' (w.linearIndependentMemSubmodule 1) (NcardLeCardMeasureRealBiUnionTheory.matrixZMod w P hSp n) hInjectiveIdentity_24
    hXLeExp hinjImpl (indepIff.1 hU).2.1 indepInProof_44 (hCardIdentity_29.trans hToSubringIdentity)).trans
      (ZeroFreeHalfPlane.ArithmeticCondition.mulLePow_20 hSBound_3 (Finset.sum_nonneg fun α _ => by positivity) hCardIdentity_29 hZModIdentity_22 hHLeAdd.2)
  have hMatrixZModGt : IsUniformLocal (pairVariables (pairVariables (fun o (i : σ × (L ≃ₐ[ℚ] L)) => euclideanSpaceSpace (w.linearIndependentMemSubmodule 1) (NcardLeCardMeasureRealBiUnionTheory.matrixZMod w P hSp n) (F o i.1) i.2) Q)
      (pairVariables (fun o (i : σ × (L ≃ₐ[ℚ] L)) => euclideanSpaceSpace (w.linearIndependentMemSubmodule 1) (NcardLeCardMeasureRealBiUnionTheory.matrixZMod w P hSp n) (F' o i.1) i.2) Q')) := by
    let eRImpl : expIdentity w.D ((P : ℕ) ^ n) ≃ ((L ≃ₐ[ℚ] L) → ZMod ((P : ℕ) ^ n)) :=
      Equiv.ofBijective _ (w.bijectiveGtMulSemiringAction hSp n)
    let Φ : (σ → expIdentity w.D ((P : ℕ) ^ n)) ≃ (σ × (L ≃ₐ[ℚ] L) → ZMod ((P : ℕ) ^ n)) :=
      (Equiv.arrowCongr (Equiv.refl σ) eRImpl).trans (Equiv.curry _ _ _).symm
    convert ExportDependsOnTheory.submoduleIndep hU
      ((Φ.prodCongr (Equiv.refl _)).prodCongr (Φ.prodCongr (Equiv.refl _))) using 1 <;> (funext o; rfl)
  have hTleImpl : ∀ i j μ, a P i j μ ≤ T := fun i j μ => by
    rw [← NNReal.coe_le_coe, hTS]; exact hbdP i j μ
  have h3 := w.derivationInProof.distLeCard_7 P naturalInProof_35 (θ := θ) hPrimesGt_2 (fun i μ => hTleImpl i 0 μ) hTleImpl hd hZu.1 hXLeExp.1 submoduleSize_26 hIZ
    hXI hIX hMatrixZModGt hη existsCongr
    (f := fun i z => w.fractionRingAlgebraMap P n (i.2 • ZeroFreeHalfPlane.Field.lieLeNorm (w.linearIndependentMemSubmodule 1) (z i.1)))
    (f' := fun i z => w.fractionRingAlgebraMap P n (i.2 • ZeroFreeHalfPlane.Field.lieLeNorm (w.linearIndependentMemSubmodule 1) (z i.1))) (τ' := ZeroFreeHalfPlane.rankLeMinpoly S) hUnfoldIdentity (by linarith)
    (fun i => (NcardLeCardMeasureRealBiUnionTheory.matrixZModLeDec w hSp hdec (Q := Q) i.1 i.2).trans ((hZF i.1).trans (hCardIdentity_134 i.1)))
    (fun i => (NcardLeCardMeasureRealBiUnionTheory.matrixZModLeDec w hSp bIdentity_56 (Q := Q') i.1 i.2).trans ((indepInProof_44 i.1).trans (hCardIdentity_175 i.1)))
  have h4 : 4 * S * Fintype.card (σ × (L ≃ₐ[ℚ] L)) * toFunToLex (2 * ZeroFreeHalfPlane.rankLeMinpoly S) (n * Real.log P) ≤ S⁻¹ ^ 4 := by
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hCardEqHbound (by linarith)) (realInProof_51 _ _)).trans ?_
    exact mulLePow_5 hSBound_3 (by positivity) (by linarith) hLogLeS naturalInProof_40
  have hsplit : w.derivationInProof.lNeCard P n (primesInProof_14 a θ P) (fun i o => euclideanSpaceSpace (w.linearIndependentMemSubmodule 1) (NcardLeCardMeasureRealBiUnionTheory.matrixZMod w P hSp n)
        (Sum.elim (fun α => F o α) (fun α => F' o α) i.1) i.2) =
      w.derivationInProof.lNeCard P n (fun i j μ => min (a P i j μ) θ) (fun i o => euclideanSpaceSpace (w.linearIndependentMemSubmodule 1) (NcardLeCardMeasureRealBiUnionTheory.matrixZMod w P hSp n) (F o i.1) i.2) ⊞₂
        w.derivationInProof.lNeCard P n (fun i j μ => a P i j μ - θ) (fun i o => euclideanSpaceSpace (w.linearIndependentMemSubmodule 1) (NcardLeCardMeasureRealBiUnionTheory.matrixZMod w P hSp n) (F' o i.1) i.2) := by
    have hCardEqBy_10 := ((elimGt_15 ha hσ θ).1 P hP).1
    rw [← ZeroFreeHalfPlane.PairMemDomUpperData.coneIdentity_12 w.derivationInProof P n (Equiv.sumProdDistrib σ σ (L ≃ₐ[ℚ] L)).symm hCardEqBy_10 hE0.1]
    rw [ZeroFreeHalfPlane.PairMemDomUpperData.inlIdentity_7 w.derivationInProof P naturalInProof_35 (fun k => hCardEqBy_10 _) ?_]
    · rfl
    · convert ExportDependsOnTheory.submoduleIndep hE0.1
        (Equiv.arrowCongr (Equiv.sumProdDistrib σ σ (L ≃ₐ[ℚ] L)) (Equiv.refl (ZMod ((P : ℕ) ^ n)))) using 1 <;>
        (funext o; rfl)
  rw [hsplit]
  have h2 := distBound_300 (w.polynomialIdentity P y₀)
    (w.derivationInProof.lNeCard P n (a P) (fun i o => euclideanSpaceSpace (w.linearIndependentMemSubmodule 1) (NcardLeCardMeasureRealBiUnionTheory.matrixZMod w P hSp n) (F o i.1) i.2 + euclideanSpaceSpace (w.linearIndependentMemSubmodule 1) (NcardLeCardMeasureRealBiUnionTheory.matrixZMod w P hSp n) (F' o i.1) i.2))
    (θ • entropyFiltration (w.A.res P) X') (T • entropyFiltration (w.A.res P) Z) (T • negCoordinateFiltration (w.A.res P) I) (θ • negCoordinateFiltration (w.A.res P) I')
  have hfin := ZeroFreeHalfPlane.ArithmeticCondition.logLeMax (f := f₀ P) hSBound_3 θ.2 hθ
  have hCombIdentity := dist_triangle4 (w.polynomialIdentity P y)
    ((((w.polynomialIdentity P y₀ ⊞₂ θ • entropyFiltration (w.A.res P) X') ⊞₂ T • entropyFiltration (w.A.res P) Z) ⊞₂ T • negCoordinateFiltration (w.A.res P) I) ⊞₂
      θ • negCoordinateFiltration (w.A.res P) I')
    ((((w.derivationInProof.lNeCard P n (a P) (fun i o => euclideanSpaceSpace (w.linearIndependentMemSubmodule 1) (NcardLeCardMeasureRealBiUnionTheory.matrixZMod w P hSp n) (F o i.1) i.2 + euclideanSpaceSpace (w.linearIndependentMemSubmodule 1) (NcardLeCardMeasureRealBiUnionTheory.matrixZMod w P hSp n) (F' o i.1) i.2) ⊞₂
      θ • entropyFiltration (w.A.res P) X') ⊞₂ T • entropyFiltration (w.A.res P) Z) ⊞₂ T • negCoordinateFiltration (w.A.res P) I) ⊞₂ θ • negCoordinateFiltration (w.A.res P) I')
    (w.derivationInProof.lNeCard P n (fun i j μ => min (a P i j μ) θ) (fun i o => euclideanSpaceSpace (w.linearIndependentMemSubmodule 1) (NcardLeCardMeasureRealBiUnionTheory.matrixZMod w P hSp n) (F o i.1) i.2) ⊞₂
      w.derivationInProof.lNeCard P n (fun i j μ => a P i j μ - θ) (fun i o => euclideanSpaceSpace (w.linearIndependentMemSubmodule 1) (NcardLeCardMeasureRealBiUnionTheory.matrixZMod w P hSp n) (F' o i.1) i.2))
  rw [hTS] at h3
  have h5 := hCombIdentity.trans (add_le_add (add_le_add hgood h2) h3)
  have h6Impl := h5.trans (add_le_add (add_le_add le_rfl h1)
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left h4 (by norm_num))))
  exact h6Impl.trans hfin

end ArtinLSeries.GaloisConjugateShifts.CurryArrowCongrTheory
