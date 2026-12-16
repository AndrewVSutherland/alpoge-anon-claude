import P.PointedCurveHeights.MarkedCurveCells.TableLinear
import P.EffectiveFunctionFields.DivisorialForms.BoundedDegree

noncomputable section

open MvPolynomial Arithmetic.V.EffectiveForm

namespace Arithmetic.MilnorWood.MarkedCurves.ProofTable
open GenusImpl

private theorem monotoneGenus : Monotone ex := fun a b h =>
  (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (by omega))

private theorem nBound_16 (a : ℕ) : a ≤ ex a :=
  (Nat.le_add_right a 2).trans (Nat.le_self_pow (by omega) _)

private theorem yLeGenus (k a : ℕ) : a ≤ ex^[k] a := by
  induction k with
  | zero => simp
  | succ k ih => rw [Function.iterate_succ_apply']; exact ih.trans (nBound_16 _)

private theorem genusBound_3 {k k' a a' : ℕ} (hk : k ≤ k') (ha : a ≤ a') : ex^[k] a ≤ ex^[k'] a' := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [Function.iterate_add_apply]
  exact (monotoneGenus.iterate k ha).trans (monotoneGenus.iterate k (yLeGenus d a'))

private theorem powLeAdd_24 (g n : ℕ) :
    powLeAck_2 g * (4 * g + 1) ^ (n * n) ≤ arithmeticGeneratorsCondition g n ∧ powLeAck_2 g + n * n * 2 ≤ arithmeticGeneratorsCondition g n := by
  set m := powLeAck_2 (g + n) with hm
  have hg : powLeAck_2 g ≤ m := genusBound_3 (monotoneGenus.iterate 9 (Nat.le_add_right g n)) (Nat.le_add_right g n)
  have hn : g + n ≤ m := yLeGenus _ _
  set Z := ex m with hZImpl
  have hsq : (m + 2) ^ 2 ≤ Z := Nat.pow_le_pow_right (by omega) (by omega)
  have h4 : 4 * m + 1 ≤ Z := by nlinarith
  have hmm : m * m ≤ Z := by nlinarith
  have realInProof_34 : m ≤ Z := by nlinarith
  have hZ1 : 1 ≤ Z := by omega
  have hPowEqPowLePowRight_95 : (Z + 2) ^ 2 ≤ ex Z := Nat.pow_le_pow_right (by omega) (by omega)
  have hHvalid_2 : arithmeticGeneratorsCondition g n = ex (ex Z) := rfl
  have hNBoundIdentity_3 : ex Z ≤ ex (ex Z) := nBound_16 _
  refine ⟨?_, ?_⟩
  · rw [hHvalid_2]
    refine le_trans ?_ hNBoundIdentity_3
    calc powLeAck_2 g * (4 * g + 1) ^ (n * n) ≤ Z * Z ^ Z := by
          apply Nat.mul_le_mul (hg.trans realInProof_34)
          calc (4 * g + 1) ^ (n * n) ≤ Z ^ (n * n) := Nat.pow_le_pow_left (by omega) _
            _ ≤ Z ^ Z := Nat.pow_le_pow_right hZ1 (by nlinarith)
      _ = Z ^ (Z + 1) := by ring
      _ ≤ (Z + 2) ^ (Z + 2) := (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (by omega))
  · rw [hHvalid_2]
    refine le_trans ?_ hNBoundIdentity_3
    have : n * n ≤ m * m := Nat.mul_le_mul (by omega) (by omega)
    nlinarith


section Bounds
variable {σ : Type}

private theorem boundedDegree {a b : ℕ} {P : MvPolynomial σ ℤ} (h : a ≤ b) (hP : Bounded a P) : Bounded b P :=
  (boundedDegree_2 σ σ a b P P).1 h hP

private theorem boundedDegreeMvPolynomial_3 (a : ℕ) : Bounded a (0 : MvPolynomial σ ℤ) :=
  (boundedDegree_2 σ σ a a 0 0).2.1

private theorem boundedDegreeMvPolynomial_105 (i i' : σ) : Bounded 2 (X i - X i' : MvPolynomial σ ℤ) := by
  have h := boundedDegree_2 σ σ 1 1 (X i) (-X i')
  rw [sub_eq_add_neg]
  exact h.2.2.2.2.2.1 (h.2.2.1 i) ((boundedDegree_2 σ σ 1 1 (X i') 0).2.2.2.2.1 (h.2.2.1 i'))

private theorem boundedDegreeRename {τ : Type} {a : ℕ} {P : MvPolynomial σ ℤ} (hP : Bounded a P) (f : σ → τ) :
    Bounded a (rename f P) :=
  (boundedDegree_2 σ τ a a P P).2.2.2.2.2.2.2.2.2.1 hP f

private theorem boundedDegree_3 {a b : ℕ} {P Q : MvPolynomial σ ℤ} (hP : Bounded a P) (hQ : Bounded b Q) :
    Bounded (a + b) (P * Q) :=
  (boundedDegree_2 σ σ a b P Q).2.2.2.2.2.2.1 hP hQ

private theorem boundedDegreeMembership_3 {ι : Type} {a : ℕ} (s : Finset ι) (f : ι → MvPolynomial σ ℤ)
    (h : ∀ i ∈ s, Bounded a (f i)) : Bounded (s.card * a) (∏ i ∈ s, f i) :=
  ((boundedDegree_2 σ ι a a 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 s f h).2

end Bounds

private theorem addDistinct_18 {L : Type} [Field L] {n k : ℕ} (x : Fin n → ℕ → L) :
    (∃ c : Fin n → Fin n → Fin (k + 1), ∏ q ∈ Finset.univ.filter (fun q : Fin n × Fin n => q.1 < q.2),
      (x q.1 ((c q.1 q.2).1 + 1) - x q.2 ((c q.1 q.2).1 + 1)) ≠ 0) ↔
      ∀ i i', i < i' → ∃ j : Fin (k + 1), x i (j.1 + 1) ≠ x i' (j.1 + 1) := by
  classical
  constructor
  · rintro ⟨c, hc⟩ i i' h
    exact ⟨c i i', sub_ne_zero.1 (Finset.prod_ne_zero_iff.1 hc (i, i') (by simp [h]))⟩
  · intro h
    refine ⟨fun i i' => if hi : i < i' then (h i i' hi).choose else 0, Finset.prod_ne_zero_iff.2 fun q hq => ?_⟩
    have hq' : q.1 < q.2 := (Finset.mem_filter.1 hq).2
    simp only [hq', ↓reduceDIte]
    exact sub_ne_zero.2 (h _ _ hq').choose_spec

private theorem addDistinct_15 (coreInProof_3 : DegreeMvPolynomialCondition) (freeRingFilterCondition : MetricDistPData) {R L : Type} [CommRing R] [Field L]
    {g n : ℕ} (D : CellData R g n) (hD : D.IsAdmissibleImpl) (ρ : R →+* L) :
    Function.Injective (D.map ρ).val ↔
      ∀ i i', i < i' → ∃ j : Fin (4 * g + 1), ρ (D.val i (j.1 + 1)) ≠ ρ (D.val i' (j.1 + 1)) := by
  constructor
  · intro hinj i i' hii'
    by_contra hallImpl
    push Not at hallImpl
    have hC : (D.toMvPolynomialPolynomialConstBallData.map ρ).IsAdmissibleImpl :=
      ((coreInProof_3.cells.rootIff.genusInProof R g D.toMvPolynomialPolynomialConstBallData hD.1).2.2.2.2.2.1 L ρ).1
    have hp : ∀ i, IsPointInProof (D.toMvPolynomialPolynomialConstBallData.map ρ) (ρ ∘ D.val i) := fun i =>
      (((freeRingFilterCondition R g D.toMvPolynomialPolynomialConstBallData hD.1).2 (D.val i) (hD.2 i)).2.2.2.2.1 L ρ).1
    have heq := ((freeRingFilterCondition L g _ hC).2 _ (hp i)).2.2.1 (ρ ∘ D.val i') (hp i') fun j hj => by
      obtain ⟨h1, h2⟩ := Set.mem_Icc.1 hj
      have := hallImpl ⟨j - 1, by omega⟩
      rw [show j - 1 + 1 = j by omega] at this
      exact this.symm
    exact hii'.ne (hinj heq.symm)
  · intro h i i' heq
    by_contra hNeInProof
    rcases lt_or_gt_of_ne hNeInProof with hlt | hlt
    · obtain ⟨j, hj⟩ := h i i' hlt
      exact hj (congrFun heq (j.1 + 1))
    · obtain ⟨j, hj⟩ := h i' i hlt
      exact hj (congrFun heq (j.1 + 1)).symm

private theorem extendIff_2 {α β γ : Type} [Zero γ] (e : α ↪ β) (f : α → γ) (φ : γ → Prop) (h0 : ¬ φ 0) :
    (∃ b, φ (Function.extend e f 0 b)) ↔ ∃ a, φ (f a) := by
  classical
  constructor
  · rintro ⟨b, hb⟩
    by_cases h : ∃ a, e a = b
    · obtain ⟨a, rfl⟩ := h
      exact ⟨a, by rwa [e.injective.extend_apply] at hb⟩
    · rw [Function.extend_apply' _ _ _ h] at hb
      exact absurd hb h0
  · rintro ⟨a, ha⟩
    exact ⟨e a, by rwa [e.injective.extend_apply]⟩


theorem coreHrange : ArithmeticGeneratorsCondition_15 := by
  intro coreInProof_3 freeRingFilterCondition g n N S co hg hS hcoImpl hrange
  classical
  set B := GenusImpl.rangeIccInProof g
  let cardEquivFin_10 : Fin B.card → ℕ × ℤ := fun k => (B.equivFin.symm k : ℕ × ℤ)
  have hInjectiveEqSubtype_7 : Function.Injective cardEquivFin_10 := Subtype.val_injective.comp B.equivFin.symm.injective
  have hRangeIdentity_53 : Set.range cardEquivFin_10 = B := by
    ext p
    exact ⟨fun ⟨k, hk⟩ => hk ▸ (B.equivFin.symm k).2, fun hp => ⟨B.equivFin ⟨p, hp⟩, by simp [cardEquivFin_10]⟩⟩
  obtain ⟨δ₀, hδ₀, hCoreDiscr⟩ := coreInProof_3.discr g B.card S cardEquivFin_10 hg hS hInjectiveEqSubtype_7 hRangeIdentity_53
  have hmem : ∀ p ∈ rangeIccInProof g n, ∃ k, co k = p := fun p hp => by
    rw [← Finset.mem_coe, ← hrange] at hp
    exact hp
  have hFamIdentity_8 : ∀ k, (Sum.inl (cardEquivFin_10 k) : CardCarrier n) ∈ rangeIccInProof g n := fun k =>
    Finset.inl_mem_disjSum.2 (B.equivFin.symm k).2
  let cardInProof_145 : Fin B.card → Fin N := fun k => (hmem _ (hFamIdentity_8 k)).choose
  have hInlIdentity_55 : ∀ k, co (cardInProof_145 k) = Sum.inl (cardEquivFin_10 k) := fun k => (hmem _ (hFamIdentity_8 k)).choose_spec
  have prodMulDistribHprod : ∀ (i : Fin n) (j : Fin (4 * g + 1)), (Sum.inr (i, j.1 + 1) : CardCarrier n) ∈ rangeIccInProof g n := fun i j => by
    simp only [rangeIccInProof, Finset.inr_mem_disjSum, Finset.mem_product, Finset.mem_univ, Finset.mem_Icc, true_and]
    omega
  let idx₁ : Fin n → Fin (4 * g + 1) → Fin N := fun i j => (hmem _ (prodMulDistribHprod i j)).choose
  have hIdxEqInr : ∀ i j, co (idx₁ i j) = Sum.inr (i, j.1 + 1) := fun i j => (hmem _ (prodMulDistribHprod i j)).choose_spec
  let P : Finset (Fin n × Fin n) := Finset.univ.filter fun q => q.1 < q.2
  let natDegreeLeIffCoeffEqZeroCoeffEq : Fin (powLeAck_2 g) × (Fin n → Fin n → Fin (4 * g + 1)) → MvPolynomial (Fin N) ℤ := fun t =>
    rename cardInProof_145 (δ₀ t.1) * ∏ q ∈ P, (X (idx₁ q.1 (t.2 q.1 q.2)) - X (idx₁ q.2 (t.2 q.1 q.2)))
  obtain ⟨hcountImpl, hsize⟩ := powLeAdd_24 g n
  have hcard : Fintype.card (Fin (powLeAck_2 g) × (Fin n → Fin n → Fin (4 * g + 1))) ≤ arithmeticGeneratorsCondition g n := by
    simpa [Fintype.card_prod, Fintype.card_fun, ← pow_mul] using hcountImpl
  let e := (Fintype.equivFin _).toEmbedding.trans (Fin.castLEEmb hcard)
  refine ⟨Function.extend e natDegreeLeIffCoeffEqZeroCoeffEq 0, fun l => ?_, ?_⟩
  · by_cases h : ∃ t, e t = l
    · obtain ⟨t, rfl⟩ := h
      rw [e.injective.extend_apply]
      have hP : P.card ≤ n * n := (Finset.card_filter_le _ _).trans (by simp)
      exact boundedDegree (by omega) (boundedDegree_3 (boundedDegreeRename (hδ₀ t.1) cardInProof_145)
        (boundedDegreeMembership_3 P _ fun q _ => boundedDegreeMvPolynomial_105 _ _))
    · rw [Function.extend_apply' _ _ _ h]
      exact boundedDegreeMvPolynomial_3 _
  · intro R _ D hunit hvalid hnormal hOrderDistinct L _ _ ρ
    have hPolynomialMembership : (∃ l, ρ (aeval (D.imLmEqReLm cardEquivFin_10) (δ₀ l)) ≠ 0) ↔ IsIntegrallyClosed (D.toMvPolynomialPolynomialConstBallData.map ρ).ring :=
      hCoreDiscr R D.toMvPolynomialPolynomialConstBallData hunit hvalid.1 hnormal hOrderDistinct L ρ
    have heval : ∀ t, ρ (aeval (D.evalIdentity_2 ∘ co) (natDegreeLeIffCoeffEqZeroCoeffEq t)) = ρ (aeval (D.imLmEqReLm cardEquivFin_10) (δ₀ t.1)) *
        ∏ q ∈ P, (ρ (D.val q.1 ((t.2 q.1 q.2).1 + 1)) - ρ (D.val q.2 ((t.2 q.1 q.2).1 + 1))) := fun t => by
      have h₀ : (D.evalIdentity_2 ∘ co) ∘ cardInProof_145 = D.imLmEqReLm cardEquivFin_10 := funext fun k => by
        simp [hInlIdentity_55, CellData.evalIdentity_2, MvPolynomialPolynomialConstBallData.imLmEqReLm]
      simp only [natDegreeLeIffCoeffEqZeroCoeffEq, map_mul, map_prod, map_sub, aeval_rename, aeval_X, h₀, Function.comp_apply, hIdxEqInr]
      rfl
    show (∃ l, ρ (aeval (D.evalIdentity_2 ∘ co) (Function.extend e natDegreeLeIffCoeffEqZeroCoeffEq 0 l)) ≠ 0) ↔
      IsIntegrallyClosed (D.toMvPolynomialPolynomialConstBallData.map ρ).ring ∧ Function.Injective (D.map ρ).val
    refine (extendIff_2 e natDegreeLeIffCoeffEqZeroCoeffEq (fun P => ρ (aeval (D.evalIdentity_2 ∘ co) P) ≠ 0) (by simp)).trans ?_
    rw [addDistinct_15 coreInProof_3 freeRingFilterCondition D hvalid ρ]
    refine Iff.trans ?_ (and_congr hPolynomialMembership (addDistinct_18 (k := 4 * g) fun i j => ρ (D.val i j)))
    simp only [heval, Prod.exists, mul_ne_zero_iff]
    exact ⟨fun ⟨l, c, h₁, h₂⟩ => ⟨⟨l, h₁⟩, c, h₂⟩, fun ⟨⟨l, h₁⟩, c, h₂⟩ => ⟨l, c, h₁, h₂⟩⟩

end Arithmetic.MilnorWood.MarkedCurves.ProofTable
