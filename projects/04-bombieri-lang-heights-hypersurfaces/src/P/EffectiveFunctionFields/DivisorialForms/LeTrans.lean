import P.EffectiveFunctionFields.DivisorialForms.IterateIterateSuccApply
import P.EffectiveFunctionFields.DivisorialForms.BoundedDegree
import P.EffectiveFunctionFields.DivisorialForms.DegreeOfLeE
import P.EffectiveFunctionFields.DivisorialForms.TraceMemAdjoin
import P.EffectiveFunctionFields.DivisorialForms.IntermediateFieldIdentity
import P.EffectiveFunctionFields.DivisorialForms.AvoidsCenters

noncomputable section

namespace Arithmetic.MilnorWood.Cone

open MvPolynomial Module Arithmetic.V Arithmetic.V.EffectiveForm TupleHeightInequality
open MvPolynomial Module Arithmetic.V Arithmetic.V.EffectiveForm TupleHeightInequality

namespace leTransInProof_8

theorem boundedDegree {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g') (hP : Bounded g P) :
    Bounded g' P :=
  (boundedDegree_2 σ σ g g' P P).1 h hP

theorem mvPolynomialBound_3 {σ : Type} (i : σ) : Bounded 1 (MvPolynomial.X i : MvPolynomial σ ℤ) :=
  (boundedDegree_2 σ σ 0 0 0 0).2.2.1 i

theorem boundedDegreeMvPolynomial_6 {σ : Type} {g : ℕ} (c : ℤ) (h : c.natAbs ≤ 2 ^ g) :
    Bounded g (MvPolynomial.C c : MvPolynomial σ ℤ) :=
  (boundedDegree_2 σ σ g g 0 0).2.2.2.1 c h

theorem boundedDegree_86 {σ : Type} {g : ℕ} {P : MvPolynomial σ ℤ} (h : Bounded g P) : Bounded g (-P) :=
  (boundedDegree_2 σ σ g g P P).2.2.2.2.1 h

theorem boundedDegree_39 {σ : Type} {g : ℕ} {P Q : MvPolynomial σ ℤ} (hP : Bounded g P) (hQ : Bounded g Q) :
    Bounded (g + 1) (P + Q) :=
  (boundedDegree_2 σ σ g g P Q).2.2.2.2.2.1 hP hQ

theorem boundedDegree_11 {σ : Type} {g g' : ℕ} {P Q : MvPolynomial σ ℤ} (hP : Bounded g P) (hQ : Bounded g' Q) :
    Bounded (g + g') (P * Q) :=
  (boundedDegree_2 σ σ g g' P Q).2.2.2.2.2.2.1 hP hQ

theorem algOfSize {ι K : Type} [CommRing K] {y : ι → K} {x : K} {g g' : ℕ} (h : g ≤ g')
    (hx : AlgOfSize g y x) : AlgOfSize g' y x := by
  unfold AlgOfSize Exceptional at *
  obtain ⟨H, hH, hb, hz⟩ := hx
  exact ⟨H, hH, boundedDegree h hb, hz⟩

theorem famInProof_5 {n r : ℕ} (F : submoduleInProof_4 n) {s s' : ℕ} {e : Fin r → F.K} (h : s ≤ s') (he : F.FamImpl s e) :
    F.FamImpl s' e := by
  unfold submoduleInProof_4.FamImpl at *
  exact ⟨he.1.trans h, fun i => algOfSize h (he.2 i)⟩

theorem huInProof_2 {K : Type} [Field K] [CharZero K] {n g g' : ℕ} {z : Fin n → K} (h : g ≤ g')
    (hz : TupleHeightInequality.IndexMatrixCondition g z) : TupleHeightInequality.IndexMatrixCondition g' z := by
  obtain ⟨hi, hn, s, hs, w, hw, hg⟩ := hz
  exact ⟨hi, hn.trans h, s, hs.trans h, w, fun l => algOfSize h (hw l), hg⟩

theorem unfoldInProof_7 {K : Type} [Field K] [CharZero K] {n s s' : ℕ} {τ : Fin n → K}
    {O : ValuationSubring K} (h : s ≤ s') (hO : ValuationFilterCondition_3 s τ O) : ValuationFilterCondition_3 s' τ O := by
  unfold ValuationFilterCondition_3 at *
  obtain ⟨z, hz, hs, hu⟩ := hO
  exact ⟨z, hz, fun i => algOfSize h (hs i), hu⟩

theorem unfoldInProof_18 {n : ℕ} (F : submoduleInProof_4 n) {s s' : ℕ} {b : F.K} {S : Set F.K} (h : s ≤ s')
    (hb : F.MvPolynomialTotalDegreeCondition_7 s b S) : F.MvPolynomialTotalDegreeCondition_7 s' b S := by
  unfold submoduleInProof_4.MvPolynomialTotalDegreeCondition_7 at *
  obtain ⟨O, l, hO, hl, hbl, hS⟩ := hb
  exact ⟨O, l, unfoldInProof_7 h hO, algOfSize h hl, hbl, hS⟩

theorem valuationLePow_11 {n : ℕ} (F : submoduleInProof_4 n) (O : ValuationSubring F.K) (i : Fin n) :
    ∃ u d : F.K, O.valuation u = 1 ∧ AlgOfSize 4 F.τ u ∧ d ≠ 0 ∧
      (∀ a, F.D a u = if a = i then d else 0) ∧
      ∀ B, 1 ≤ B → O.valuation (F.τ i) ≤ B → (O.valuation d)⁻¹ ≤ B ^ 2 := by
  have inlInProof_57 : F.τ i ≠ 0 := F.basis.1.ne_zero i
  rcases lt_trichotomy (O.valuation (F.τ i)) 1 with h | h | h
  · refine ⟨1 + F.τ i, 1, Valuation.map_one_add_of_lt _ h, ?_, one_ne_zero, ?_, ?_⟩
    · refine ⟨(MvPolynomial.X none + -MvPolynomial.X (some i)) + MvPolynomial.C (-1), ?_, ?_, ?_⟩
      · intro h0
        have := congrArg (MvPolynomial.eval (fun _ => (0 : ℤ))) h0
        simp at this
      · exact boundedDegree (by norm_num)
          (boundedDegree_39 (boundedDegree_39 (mvPolynomialBound_3 _) (boundedDegree_86 (mvPolynomialBound_3 _))) (boundedDegreeMvPolynomial_6 (-1) (by norm_num)))
      · simp
    · intro a
      rw [map_add, Derivation.map_one_eq_zero, F.dual a i, zero_add]
    · intro B hB _
      rw [map_one, inv_one]
      exact one_le_pow_of_one_le' hB 2
  · refine ⟨F.τ i, 1, h, ?_, one_ne_zero, fun a => F.dual a i, ?_⟩
    · refine ⟨MvPolynomial.X none + -MvPolynomial.X (some i), ?_, ?_, ?_⟩
      · intro h0
        have := congrArg (MvPolynomial.eval (fun o : Option (Fin n) => o.elim (1 : ℤ) 0)) h0
        simp at this
      · exact boundedDegree (by norm_num) (boundedDegree_39 (mvPolynomialBound_3 _) (boundedDegree_86 (mvPolynomialBound_3 _)))
      · simp
    · intro B hB _
      rw [map_one, inv_one]
      exact one_le_pow_of_one_le' hB 2
  · have hvImpl : O.valuation (F.τ i)⁻¹ < 1 := by
      rw [map_inv₀]
      exact inv_lt_one_of_one_lt₀ h
    refine ⟨1 + (F.τ i)⁻¹, -((F.τ i)⁻¹ ^ 2), Valuation.map_one_add_of_lt _ hvImpl, ?_,
      neg_ne_zero.mpr (pow_ne_zero _ (inv_ne_zero inlInProof_57)), ?_, ?_⟩
    · refine ⟨(MvPolynomial.X none * MvPolynomial.X (some i) + -MvPolynomial.X (some i)) +
        MvPolynomial.C (-1), ?_, ?_, ?_⟩
      · intro h0
        have := congrArg (MvPolynomial.eval (fun _ => (0 : ℤ))) h0
        simp at this
      · exact boundedDegree (by norm_num)
          (boundedDegree_39 (boundedDegree_39 (boundedDegree_11 (mvPolynomialBound_3 _) (mvPolynomialBound_3 _)) (boundedDegree (by norm_num) (boundedDegree_86 (mvPolynomialBound_3 _))))
            (boundedDegreeMvPolynomial_6 (-1) (by norm_num)))
      · simp
        field_simp
        ring
    · intro a
      rw [map_add, Derivation.map_one_eq_zero, Derivation.leibniz_inv, F.dual a i, zero_add]
      split_ifs <;> simp
    · intro B _ hB
      rw [Valuation.map_neg, map_pow, map_inv₀, inv_pow, inv_inv]
      exact pow_le_pow_left' hB 2

theorem eNNRealEqProd_4 {n : ℕ} (F : submoduleInProof_4 n) (u d : Fin n → F.K)
    (hD : ∀ i a, F.D a (u i) = if a = i then d i else 0) :
    eNNReal_2 F.D u = ∏ i, d i / u i := by
  unfold eNNReal_2
  have : (Matrix.of fun a i => F.D a (u i) / u i) = Matrix.diagonal fun i => d i / u i := by
    ext a i
    rw [Matrix.of_apply, hD i a, Matrix.diagonal_apply]
    split_ifs with h
    · subst h; rfl
    · simp
  rw [this, Matrix.det_diagonal]

theorem rangeIdentity_5 {n : ℕ} (F : submoduleInProof_4 n) (O : ValuationSubring F.K) {s : ℕ} (hn : n ≤ s) (h4 : 4 ≤ s) :
    ∃ u : Fin n → F.K, F.FamImpl s u ∧ (∀ i, O.valuation (u i) = 1) ∧ eNNReal_2 F.D u ≠ 0 ∧
      F.ValuationConditionCondition O (2 * n) (eNNReal_2 F.D u)⁻¹ := by
  choose u d hu hs hd hD hB using valuationLePow_11 F O
  have hlv := eNNRealEqProd_4 F u d hD
  have hu0 : ∀ i, u i ≠ 0 := fun i h0 => by
    have := hu i
    rw [h0, map_zero] at this
    exact zero_ne_one this
  refine ⟨u, ⟨by simpa using hn, fun i => algOfSize h4 (hs i)⟩, hu, ?_, ?_⟩
  · rw [hlv]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => div_ne_zero (hd i) (hu0 i)
  · intro B hB1 hτ
    rw [hlv, map_inv₀, map_prod]
    simp only [map_div₀, hu, div_one]
    rw [← Finset.prod_inv_distrib]
    calc ∏ i, (O.valuation (d i))⁻¹ ≤ ∏ _i : Fin n, B ^ 2 :=
          Finset.prod_le_prod fun i _ => hB i B hB1 (hτ i)
      _ = B ^ (2 * n) := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul]

theorem valuationDistinct_13 {K : Type} [Field K] {O : ValuationSubring K} {k : ℕ} {π a a' : K}
    (primrecSuccPolynomial : O.valuation π < 1) (hk : π ^ k * a ≠ 0) (ha' : a' ≠ 0)
    (hlt : O.valuation a < O.valuation a') :
    ∃ π' : K, O.valuation π' < 1 ∧ π' ^ (k + 1) * a' ≠ 0 ∧
      O.valuation (π ^ k * a) ≤ O.valuation (π' ^ (k + 1) * a') := by
  have ha : a ≠ 0 := right_ne_zero_of_mul hk
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = a / a' := ⟨_, rfl⟩
  have hMulEqMulNonneg_3 : a = ρ * a' := by rw [hρ, div_mul_cancel₀ _ ha']
  have kInProof : ρ ≠ 0 := by rw [hρ]; exact div_ne_zero ha ha'
  have algebraMapInProof_148 : O.valuation ρ < 1 := by
    by_contra hc
    rw [not_lt] at hc
    apply (not_le.mpr hlt)
    rw [hMulEqMulNonneg_3, map_mul]
    calc O.valuation a' = 1 * O.valuation a' := (one_mul _).symm
      _ ≤ O.valuation ρ * O.valuation a' := mul_le_mul_left hc _
  rw [hMulEqMulNonneg_3]
  rcases lt_or_ge (O.valuation ρ) (O.valuation π) with h | h
  · have hπ : π ≠ 0 := by
      rintro rfl
      rw [map_zero] at h
      exact not_lt_zero h
    refine ⟨π, primrecSuccPolynomial, mul_ne_zero (pow_ne_zero _ hπ) ha', ?_⟩
    rw [map_mul, map_mul, map_mul, map_pow, map_pow, pow_succ, mul_assoc]
    exact mul_le_mul_right (mul_le_mul_left h.le _) _
  · refine ⟨ρ, algebraMapInProof_148, mul_ne_zero (pow_ne_zero _ kInProof) ha', ?_⟩
    rw [map_mul, map_mul, map_mul, map_pow, map_pow, pow_succ, mul_assoc]
    exact mul_le_mul_left (pow_le_pow_left' h k) _

theorem leTransMapInv {n : ℕ} (F : submoduleInProof_4 n) {O : ValuationSubring F.K} {e : ℕ} {x x' : F.K}
    (hx : x ≠ 0) (hle : O.valuation x ≤ O.valuation x') (hP : F.ValuationConditionCondition O e x⁻¹) :
    F.ValuationConditionCondition O e x'⁻¹ := by
  intro B hB hτ
  refine le_trans ?_ (hP B hB hτ)
  rw [map_inv₀, map_inv₀]
  exact inv_anti₀ ((Valuation.pos_iff _).mpr hx) hle

end leTransInProof_8

open leTransInProof_8 in
theorem leTransInProof_8 : LiftLogConditionCondition := by
  intro G G' hJImpl hR s n L m r X t b O hspImpl ht hBaseChangeIdentity_2 hms hb hO
  have hG := hJImpl.1
  have hsG : ∀ k ≤ L + 1, G^[k + 1] s ≤ G' s := fun k hk =>
    (hG.powLeJump_2 (by have := hG.addLeMax 99 s; omega)).trans (by simpa using hJImpl.2 s)
  have h4 : 4 ≤ G s := by
    refine le_trans ?_ (hG.2 s)
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ (s + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      _ ≤ (s + 2) ^ (s + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have hn : n ≤ G s := hspImpl.2.1.trans (hG.bLePow 1 s)
  have key : ∀ k ≤ L, X.ValuationENNRealCondition O L m b ∨ X.MvPolynomialTotalDegreeCondition_7 (G' s) b {f | X.IsDivisorialValuationCondition t m f} ∨
      ∃ u : Fin n → X.K, X.FamImpl (G^[k + 1] s) u ∧ (∀ i, O.valuation (u i) = 1) ∧
        ∃ π : X.K, O.valuation π < 1 ∧ π ^ k * eNNReal_2 X.D u ≠ 0 ∧
          X.ValuationConditionCondition O (2 * n) (π ^ k * eNNReal_2 X.D u)⁻¹ := by
    intro k hk
    induction k with
    | zero =>
      obtain ⟨u, hu, hu1, hu0, hP⟩ := rangeIdentity_5 X O hn h4
      refine Or.inr (Or.inr ⟨u, by simpa using hu, hu1, 0, by rw [map_zero]; exact zero_lt_one,
        by simpa using hu0, by simpa using hP⟩)
    | succ k ih =>
      rcases ih (by omega) with h | h | ⟨u, hu, hu1, π, primrecSuccPolynomial, hValueNeZero, hP⟩
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      have hsk : s ≤ G^[k + 1] s := hG.bLePow (k + 1) s
      have hu0 : eNNReal_2 X.D u ≠ 0 := right_ne_zero_of_mul hValueNeZero
      rcases hR (G^[k + 1] s) n m r X t b O u (huInProof_2 hsk hspImpl) (famInProof_5 X hsk ht)
          (hms.trans hsk) (algOfSize hsk hb) hO hu hu1 hu0 with
        hle | ⟨u', hu', hAlgOfSizeIdentity_2, hlt⟩ | hsep
      · exact Or.inl ⟨u, hu1, Or.inl hle⟩
      · have hCoeffEqHu : eNNReal_2 X.D u' ≠ 0 := by
          intro h
          rw [h, map_zero] at hlt
          exact not_lt_zero hlt
        obtain ⟨π', h1, h2, h3⟩ := valuationDistinct_13 primrecSuccPolynomial hValueNeZero hCoeffEqHu hlt
        refine Or.inr (Or.inr ⟨u', ?_, hAlgOfSizeIdentity_2, π', h1, h2, leTransMapInv X hValueNeZero h3 hP⟩)
        rw [Function.iterate_succ_apply']
        exact hu'
      · refine Or.inr (Or.inl (unfoldInProof_18 X ?_ hsep))
        rw [← Function.iterate_succ_apply' G (k + 1) s]
        exact hsG (k + 1) (by omega)
  rcases key L le_rfl with h | h | ⟨u, -, hu1, π, primrecSuccPolynomial, hValueNeZero, hP⟩
  · exact Or.inl h
  · exact Or.inr h
  · exact Or.inl ⟨u, hu1, Or.inr ⟨π, primrecSuccPolynomial, hValueNeZero, hP⟩⟩

end Arithmetic.MilnorWood.Cone
