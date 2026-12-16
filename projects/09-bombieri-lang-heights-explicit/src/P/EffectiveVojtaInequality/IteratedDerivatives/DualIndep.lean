module
public import P.EffectiveVojtaInequality.IteratedDerivatives.LiftCondition2
public import P.EffectiveFunctionFields.DivisorialForms.IterateIterateSuccApply
public import P.EffectiveVojtaInequality.IteratedDerivatives.SumSmulDerivationApply

@[expose] public section

noncomputable section
namespace Arithmetic.V.EffectiveLogDerivatives.IteratedDerivatives
open Arithmetic.V.EffectiveForm Arithmetic.V.UltrafilterLogDerivatives Arithmetic.V.SpaceAnalyticAtCondition Arithmetic.V.UltrafilterLogDerivatives.DerivationCondition_2.AlgebraicIndependentOfFiniteTypeTheory Matrix

section PairFilterLogUpdateCommData
variable {τ K : Type} [Field K]

private theorem algOfSize (y : τ → K) {a a' : ℕ} {x : K} (h : AlgOfSize a y x)
    (ha : a ≤ a') : AlgOfSize a' y x := by
  obtain ⟨H, hH, ⟨hd, hs⟩, he⟩ := h
  exact ⟨H, hH, ⟨hd.trans ha, hs.trans (Nat.pow_le_pow_right (by norm_num) ha)⟩, he⟩

private theorem algOfSize_2 (y : τ → K) : AlgOfSize 1 y 0 := by
  classical
  refine ⟨MvPolynomial.X none, MvPolynomial.X_ne_zero _, ⟨by simp, ?_⟩, by simp⟩
  rw [MvPolynomial.support_X, Finset.sum_singleton, MvPolynomial.coeff_X]
  norm_num

end PairFilterLogUpdateCommData

variable {G : ℕ → ℕ}

private theorem algOfSize_86 (hL : SizeCalculus.ModelCondition G) (hG : ValuationCondition G) (E : FieldCharZeroCharZeroQuotData) {a : ℕ} (ha : G 1 ≤ a) :
    AlgOfSize a E.y 0 ∧ AlgOfSize a E.y 1 := by
  have h0 := algOfSize_2 E.y
  have h1 := (hL.1 E 1 0 0 h0 h0).2.2.2.2.2 1 (by norm_num)
  rw [Int.cast_one] at h1
  exact ⟨algOfSize E.y h0 ((hG.valuationStrictBound_2 1).trans_le ha).le, algOfSize E.y h1 ha⟩

private theorem detIdentity_12 (hL : SizeCalculus.ModelCondition G) (hG : ValuationCondition G) (E : FieldCharZeroCharZeroQuotData) {n a : ℕ}
    (M : Matrix (Fin n) (Fin n) E.K) (hn : n ≤ a) (h01Impl : AlgOfSize a E.y 0 ∧ AlgOfSize a E.y 1)
    (hM : ∀ i j, AlgOfSize a E.y (M i j)) (i j : Fin n) :
    AlgOfSize (G (G (G a))) E.y (M⁻¹ i j) := by
  have hn' : Fintype.card (Fin n) ≤ a := by simpa using hn
  have hadj : AlgOfSize (G a) E.y (M.adjugate i j) := by
    rw [adjugate_apply]
    refine (hL.2.1 E a (Fin n)).2 _ hn' fun k l => ?_
    rw [updateRow_apply]
    split_ifs
    · rw [Pi.single_apply]
      split_ifs
      exacts [h01Impl.2, h01Impl.1]
    · exact hM k l
  have hdetImpl : AlgOfSize (G a) E.y M.det := (hL.2.1 E a (Fin n)).2 M hn' hM
  have hinv := (hL.1 E (G a) _ _ hdetImpl hdetImpl).2.2.2.1
  have hIntermediateFieldEqTop_5 := algOfSize E.y hadj (hG.valuationStrictBound_2 (G a)).le
  rw [inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv']
  exact (hL.1 E (G (G a)) _ _ hinv hIntermediateFieldEqTop_5).2.1

private theorem cardLeG_7 (X : EtaleCoordinates) {g : ℕ} (hS : X.CardNatAbsCondition g) :
    Fintype.card (Fin X.m ⊕ Fin X.s) ≤ g := by
  have := hS.card_le
  simp only [Fintype.card_sum, Fintype.card_fin] at this ⊢
  omega

private theorem algOfSize_89 (hL : SizeCalculus.ModelCondition G) (hG : ValuationCondition G) (X : EtaleCoordinates) {g : ℕ}
    (hS : X.CardNatAbsCondition g) (a : Fin X.s) {x : X.K} (hx : AlgOfSize g X.y x) :
    AlgOfSize (G (G g)) X.y (X.D a x) := by
  let E : FieldCharZeroCharZeroQuotData := ⟨X.K, Fin X.m ⊕ Fin X.s, X.y, hS.indep⟩
  have hcard := cardLeG_7 X hS
  have hcardImpl : Fintype.card E.τ ≤ G g := hcard.trans (hG.valuationStrictBound_2 g).le
  refine (hL.2.2.2.2.2.2.2.1 E (G g) (X.D a) x ⟨hcardImpl, hcardImpl, fun l => ?_⟩
    (algOfSize X.y hx (hG.valuationStrictBound_2 g).le))
  have hg : 1 ≤ g := le_trans (Fintype.card_pos_iff.mpr ⟨l⟩) hcard
  have h01Impl := algOfSize_86 hL hG E (hG.1 hg)
  change AlgOfSize (G g) X.y (X.D a (X.y l))
  rcases l with k | i
  · have hk : X.y (.inl k) ∈ X.κ := by
      rw [hS.base]
      exact IntermediateField.subset_adjoin _ _ ⟨X.j k, rfl⟩
    rw [X.vertical a _ hk]
    exact h01Impl.1
  · change AlgOfSize (G g) X.y (X.D a (X.T i))
    rw [X.dual]
    split_ifs
    exacts [h01Impl.2, h01Impl.1]

private theorem linearIndependentInProof_35 {K ι : Type} [Field K] [CharZero K] [Fintype ι]
    [DecidableEq ι] (D : ι → Derivation ℚ K K) (u w : ι → K) (hw : ∀ l, w l ≠ 0)
    (h : ∀ k l, D k (u l) = if k = l then w l else 0) : LinearIndependent K D := by
  refine Fintype.linearIndependent_iff.mpr fun c hc l => ?_
  have h1 := congrArg (fun d : Derivation ℚ K K => d (u l)) hc
  simp only [sum_smul_derivation_apply, h, mul_ite, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte, Derivation.zero_apply] at h1
  exact (mul_eq_zero.mp h1).resolve_right (hw l)

private theorem aevalNeZero_2 {K : Type} [Field K] {m n : ℕ} (N : Matrix (Fin n) (Fin m) K)
    (P : Matrix (Fin m) (Fin n) K) (h : N * P = 1) :
    ∃ R : Fin n → Fin m, (P.submatrix R id).det ≠ 0 := by
  have mulLeAdd : N * P = fun i => ∑ j, N i j • P j := by
    ext i l
    simp [mul_apply, Finset.sum_apply]
  have key :
      (N * P).det = ∑ f : Fin n → Fin m, (∏ i, N i (f i)) * (P.submatrix f id).det := by
    rw [mulLeAdd]
    change (detRowAlternating : (Fin n → K) [⋀^Fin n]→ₗ[K] K).toMultilinearMap
      (fun i => ∑ j, N i j • P j) = _
    rw [MultilinearMap.map_sum]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [MultilinearMap.map_smul_univ, smul_eq_mul]
    rfl
  have h1 : ∑ f : Fin n → Fin m, (∏ i, N i (f i)) * (P.submatrix f id).det ≠ 0 := by
    rw [← key, h, det_one]
    exact one_ne_zero
  obtain ⟨f, -, hf⟩ := Finset.exists_ne_zero_of_sum_ne_zero h1
  exact ⟨f, right_ne_zero_of_mul hf⟩

theorem dualIndep_2 : LiftHeightTransferCondition_3 := by
  intro dual hzInProof G G' liftInProof_39 hL X g hS
  have hG := liftInProof_39.1
  let E : FieldCharZeroCharZeroQuotData := ⟨X.K, Fin X.m ⊕ Fin X.s, X.y, hS.indep⟩
  have hcard := cardLeG_7 X hS
  have hsg : X.s ≤ g := le_trans (by simp) hcard
  have hupImpl : ∀ {x : X.K} (i : ℕ), i ≤ 99 → AlgOfSize (G^[i] g) X.y x →
      AlgOfSize (G' g) X.y x :=
    fun i hi hx => algOfSize X.y hx (liftInProof_39.le le_rfl hi)
  refine ⟨fun ξ hξ hdetImpl => ?_, fun b t ht hind => ?_⟩
  · set M : Matrix (Fin X.s) (Fin X.s) X.K := Matrix.of fun a i => X.D a (ξ i) / ξ i with hM
    have hdet' : M.det ≠ 0 := hdetImpl
    let D : Fin X.s → Derivation ℚ X.K X.K := fun c => ∑ a, M⁻¹ c a • X.D a
    have hD : ArithmeticCondition_45 X.κ D ξ := by
      refine ⟨fun c x hx => ?_, fun c j => ?_⟩
      · change (∑ a, M⁻¹ c a • X.D a) x = 0
        rw [sum_smul_derivation_apply]
        exact Finset.sum_eq_zero fun a _ => by rw [X.vertical a x hx, mul_zero]
      · change (∑ a, M⁻¹ c a • X.D a) (ξ j) / ξ j = _
        have h2 := congrFun (congrFun (nonsing_inv_mul M (isUnit_iff_ne_zero.mpr hdet')) c) j
        rw [mul_apply, one_apply] at h2
        rw [sum_smul_derivation_apply, Finset.sum_div]
        simp_rw [mul_div_assoc]
        exact h2
    have hValueNeZero_17 : ∀ j, ξ j ≠ 0 := fun j hj => by
      have h1 := hD.2 j j
      rw [hj, div_zero] at h1
      simp at h1
    have aevalInProof_89 : ∀ c j, D c (ξ j) = if c = j then ξ j else 0 := fun c j => by
      have h1 := hD.2 c j
      rw [div_eq_iff (hValueNeZero_17 j)] at h1
      rw [h1]
      split_ifs <;> simp
    refine ⟨D, hD, hD.1, linearIndependentInProof_35 D ξ ξ hValueNeZero_17 aevalInProof_89, fun c i => ?_⟩
    have hvalImpl : D c (X.T i) = M⁻¹ c i := by
      change (∑ a, M⁻¹ c a • X.D a) (X.T i) = _
      simp [X.dual]
    rw [hvalImpl]
    have hg1 : 1 ≤ g := le_trans (Nat.one_le_iff_ne_zero.mpr (Fin.pos c).ne') hsg
    have hNormLeX : ∀ a i, AlgOfSize (G (G (G (G g)))) X.y (M a i) := fun a i => by
      have hDa := algOfSize_89 hL hG X hS a (hξ i)
      have hAevalIffEval := algOfSize X.y (hξ i) (hG.bLePow 2 g)
      have hinv := (hL.1 E (G (G g)) _ _ hAevalIffEval hAevalIffEval).2.2.2.1
      have hMulMemIdentity_4 := algOfSize X.y hDa (hG.valuationStrictBound_2 _).le
      have := (hL.1 E (G (G (G g))) _ _ hMulMemIdentity_4 hinv).2.1
      rw [hM, of_apply, div_eq_mul_inv]
      exact this
    have h01Impl := algOfSize_86 hL hG E (a := G (G (G (G g))))
      ((hG.1 hg1).trans (hG.bLePow 3 (G g)))
    exact hupImpl 7 (by norm_num) (detIdentity_12 hL hG E M (hsg.trans (hG.bLePow 4 g)) h01Impl hNormLeX c i)
  · classical
    obtain ⟨B, hsub, hB⟩ :=
      exists_isTranscendenceBasis_superset (R := X.κ) (s := Set.range t) hind.to_subtype_range
    obtain ⟨D', hD'⟩ := dual X.K X.κ B Subtype.val hB
    let F : Fin b → Derivation ℚ X.K X.K := fun k => D' ⟨t k, hsub ⟨k, rfl⟩⟩
    have hF : ∀ k l, F k (t l) = if k = l then 1 else 0 := fun k l => by
      have h := hD'.2 ⟨t k, hsub ⟨k, rfl⟩⟩ ⟨t l, hsub ⟨l, rfl⟩⟩
      by_cases existsDenCast : k = l
      · subst existsDenCast
        simpa using h
      · have hNeInProof : (⟨t k, hsub ⟨k, rfl⟩⟩ : B) ≠ ⟨t l, hsub ⟨l, rfl⟩⟩ :=
          fun e => existsDenCast (hind.injective (congrArg Subtype.val e))
        simpa [existsDenCast, hNeInProof] using h
    have hexpImpl := hzInProof X.K X.κ X.s X.T X.D X.basis ⟨X.vertical, X.dual⟩
    let P : Matrix (Fin X.s) (Fin b) X.K := Matrix.of fun j l => X.D j (t l)
    let N : Matrix (Fin b) (Fin X.s) X.K := Matrix.of fun k j => F k (X.T j)
    have wittVector_115 : N * P = 1 := by
      ext k l
      have h := congrArg (fun d : Derivation ℚ X.K X.K => d (t l)) (hexpImpl (F k) (hD'.1 _))
      simp only [sum_smul_derivation_apply] at h
      rw [mul_apply, one_apply, ← hF, h]
      rfl
    obtain ⟨R, hR⟩ := aevalNeZero_2 N P wittVector_115
    have hInjectiveIdentity_24 : Function.Injective R := by
      intro r₁ r₂ h
      by_contra hNeInProof
      exact hR (det_zero_of_row_eq hNeInProof (by ext l; simp [h]))
    have hbs : b ≤ X.s := by simpa using Fintype.card_le_of_injective R hInjectiveIdentity_24
    set Q := P.submatrix R id with hQ
    let D : Fin b → Derivation ℚ X.K X.K := fun k => ∑ r, Q⁻¹ k r • X.D (R r)
    have hDt : ∀ k l, D k (t l) = if k = l then 1 else 0 := fun k l => by
      have h2 := congrFun (congrFun (nonsing_inv_mul Q (isUnit_iff_ne_zero.mpr hR)) k) l
      rw [mul_apply, one_apply] at h2
      change (∑ r, Q⁻¹ k r • X.D (R r)) (t l) = _
      rw [sum_smul_derivation_apply]
      exact h2
    refine ⟨D, ⟨fun k x hx => ?_, hDt⟩, fun k x hx => ?_,
      linearIndependentInProof_35 D t 1 (fun _ => one_ne_zero) (by simpa using hDt), fun k i => ?_⟩
    · change (∑ r, Q⁻¹ k r • X.D (R r)) x = 0
      rw [sum_smul_derivation_apply]
      exact Finset.sum_eq_zero fun r _ => by rw [X.vertical _ x hx, mul_zero]
    · change (∑ r, Q⁻¹ k r • X.D (R r)) x = 0
      rw [sum_smul_derivation_apply]
      exact Finset.sum_eq_zero fun r _ => by rw [X.vertical _ x hx, mul_zero]
    · have hg1 : 1 ≤ g := le_trans (Nat.one_le_iff_ne_zero.mpr (Fin.pos i).ne') hsg
      by_cases h : ∃ r, R r = i
      · obtain ⟨r₀, rfl⟩ := h
        have hvalImpl : D k (X.T (R r₀)) = Q⁻¹ k r₀ := by
          change (∑ r, Q⁻¹ k r • X.D (R r)) (X.T (R r₀)) = _
          simp [X.dual, hInjectiveIdentity_24.eq_iff]
        rw [hvalImpl]
        have hNormLeX : ∀ r l, AlgOfSize (G (G g)) X.y (Q r l) := fun r l =>
          algOfSize_89 hL hG X hS (R r) (ht l)
        have h01Impl := algOfSize_86 hL hG E (a := G (G g)) ((hG.1 hg1).trans (hG.valuationStrictBound_2 _).le)
        exact hupImpl 5 (by norm_num)
          (detIdentity_12 hL hG E Q ((hbs.trans hsg).trans (hG.bLePow 2 g)) h01Impl hNormLeX k r₀)
      · simp only [not_exists] at h
        have hvalImpl : D k (X.T i) = 0 := by
          change (∑ r, Q⁻¹ k r • X.D (R r)) (X.T i) = _
          rw [sum_smul_derivation_apply]
          exact Finset.sum_eq_zero fun r _ => by simp [X.dual, h r]
        rw [hvalImpl]
        exact algOfSize X.y (algOfSize_2 X.y)
          (liftInProof_39.le (i := 0) hg1 (by norm_num))

end Arithmetic.V.EffectiveLogDerivatives.IteratedDerivatives
