import P.EffectiveFunctionFields.SpecialisationHeights.ValuationConditionCondition
import P.EffectiveFunctionFields.SpecialisationHeights.Height

noncomputable section

namespace Arithmetic.MilnorWood.Cone
open NumberField Module Real Arithmetic.V Arithmetic.V.EffectiveForm TupleHeightInequality

section PairFilterLogUpdateCommData

private lemma boundedDegree {σ : Type} {g g' : ℕ} (h : g ≤ g') {P : MvPolynomial σ ℤ} (hP : Bounded g P) :
    Bounded g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

private lemma algOfSize {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (h : g ≤ g')
    (hx : AlgOfSize g y x) : AlgOfSize g' y x := by
  obtain ⟨H, hH, hb, hz⟩ := hx
  exact ⟨H, hH, boundedDegree h hb, hz⟩

private lemma bBound_2 {G : ℕ → ℕ} (hG : ValuationCondition G) (b : ℕ) : b ≤ G b :=
  (Nat.le_add_right b 2).trans ((Nat.le_self_pow (by omega) _).trans (hG.2 b))

private lemma powBoundInProof_173 {G : ℕ → ℕ} (hG : ValuationCondition G) {i j : ℕ} (h : i ≤ j) (b : ℕ) :
    G^[i] b ≤ G^[j] b := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (by rw [Function.iterate_succ_apply']; exact bBound_2 hG _)

private lemma algOfSizeENNReal {G : ℕ → ℕ} (hG : ValuationCondition G) (hL : SizeCalculus.ModelCondition G) {n : ℕ} (Y : submoduleInProof_4 n) {g : ℕ}
    (hn : n ≤ g) {x₀ : Y.K} (hx₀ : AlgOfSize g Y.τ x₀) (u : Fin n → Y.K)
    (hu : ∀ l, AlgOfSize g Y.τ (u l)) :
    AlgOfSize (G^[4] g) Y.τ (eNNReal_2 Y.D u) := by
  let B : FieldCharZeroCharZeroQuotData := { K := Y.K, τ := Fin n, y := Y.τ, indep := Y.basis.1 }
  obtain ⟨phiInProof_4, toSInProof, -, -, -, -, -, ofSymmApply, -⟩ := hL
  have hg1 : g ≤ G g := bBound_2 hG g
  have hg2 : G g ≤ G (G g) := bBound_2 hG _
  have hg3 : G (G g) ≤ G (G (G g)) := bBound_2 hG _
  have hRestriction := phiInProof_4 B g x₀ x₀ hx₀ hx₀
  have honeImpl : AlgOfSize (G g) Y.τ ((1 : ℤ) : Y.K) := hRestriction.2.2.2.2.2 1 (by simp [Nat.one_le_two_pow])
  have hzeroImpl : AlgOfSize (G g) Y.τ ((0 : ℤ) : Y.K) := hRestriction.2.2.2.2.2 0 (by simp)
  rw [Int.cast_one] at honeImpl
  rw [Int.cast_zero] at hzeroImpl
  have hfam : ∀ a, B.FamImpl (G g) (fun i => Y.D a (B.y i)) := fun a =>
    ⟨(Fintype.card_fin n).le.trans (hn.trans hg1), (Fintype.card_fin n).le.trans (hn.trans hg1), fun i => by
      show AlgOfSize (G g) Y.τ (Y.D a (Y.τ i))
      rw [Y.dual a i]
      split_ifs
      exacts [honeImpl, hzeroImpl]⟩
  have hNormLeX : ∀ a i, AlgOfSize (G (G (G g))) Y.τ (Y.D a (u i) / u i) := fun a i => by
    have hd : AlgOfSize (G (G g)) Y.τ (Y.D a (u i)) :=
      ofSymmApply B (G g) (Y.D a) (u i) (hfam a) (algOfSize hg1 (hu i))
    have hinv : AlgOfSize (G (G g)) Y.τ (u i)⁻¹ :=
      algOfSize hg2 (phiInProof_4 B g (u i) (u i) (hu i) (hu i)).2.2.2.1
    rw [div_eq_mul_inv]
    exact (phiInProof_4 B (G (G g)) _ _ hd hinv).2.1
  exact (toSInProof B (G (G (G g))) (Fin n)).2 (Matrix.of fun a i => Y.D a (u i) / u i)
    (by simpa using ((hn.trans hg1).trans hg2).trans hg3) (fun a i => hNormLeX a i)

end PairFilterLogUpdateCommData

section Restriction
variable {K L E : Type} [Field K] [Field L] [Field E]

private lemma arithmeticConeEq_3 (z : FieldPointAbsoluteValueStrictData K E) {y : K} (h : y ∈ z.A) : z.val y = z.φ ⟨y, h⟩ := by
  simp [FieldPointAbsoluteValueStrictData.val, h]

private lemma addIdentity_1088 (z : FieldPointAbsoluteValueStrictData K E) {x y : K} (hx : x ∈ z.A) (hy : y ∈ z.A) :
    z.val (x + y) = z.val x + z.val y := by
  rw [arithmeticConeEq_3 z (z.A.add_mem hx hy), arithmeticConeEq_3 z hx, arithmeticConeEq_3 z hy, ← map_add]
  rfl

private lemma mulIdentity_1373 (z : FieldPointAbsoluteValueStrictData K E) {x y : K} (hx : x ∈ z.A) (hy : y ∈ z.A) :
    z.val (x * y) = z.val x * z.val y := by
  rw [arithmeticConeEq_3 z (z.A.mul_mem hx hy), arithmeticConeEq_3 z hx, arithmeticConeEq_3 z hy, ← map_mul]
  rfl

private lemma negMemMapNegEq (z : FieldPointAbsoluteValueStrictData K E) {x : K} (hx : x ∈ z.A) : z.val (-x) = -z.val x := by
  rw [arithmeticConeEq_3 z (z.A.neg_mem hx), arithmeticConeEq_3 z hx, ← map_neg]
  rfl

private lemma oneIdentity_179 (z : FieldPointAbsoluteValueStrictData K E) : z.val 1 = 1 := by
  rw [arithmeticConeEq_3 z z.A.one_mem, ← map_one z.φ]
  rfl

private lemma valueEqZero_200 (z : FieldPointAbsoluteValueStrictData K E) : z.val 0 = 0 := by
  rw [arithmeticConeEq_3 z z.A.zero_mem, ← map_zero z.φ]
  rfl

private def carrierMulMem_2 [CharZero E] (z : FieldPointAbsoluteValueStrictData K E) (ι : L →+* K) (M : IntermediateField ℚ E) : FieldPointAbsoluteValueStrictData L M where
  A :=
    { carrier := {y | ι y ∈ z.A ∧ z.val (ι y) ∈ M}
      mul_mem' := fun {a b} ha hb => by
        simp only [Set.mem_ofPred_eq, map_mul] at *
        exact ⟨z.A.mul_mem ha.1 hb.1, by rw [mulIdentity_1373 z ha.1 hb.1]; exact M.mul_mem ha.2 hb.2⟩
      one_mem' := by
        simp only [Set.mem_ofPred_eq, map_one]
        exact ⟨z.A.one_mem, by rw [oneIdentity_179]; exact M.one_mem⟩
      add_mem' := fun {a b} ha hb => by
        simp only [Set.mem_ofPred_eq, map_add] at *
        exact ⟨z.A.add_mem ha.1 hb.1, by rw [addIdentity_1088 z ha.1 hb.1]; exact M.add_mem ha.2 hb.2⟩
      zero_mem' := by
        simp only [Set.mem_ofPred_eq, map_zero]
        exact ⟨z.A.zero_mem, by rw [valueEqZero_200]; exact M.zero_mem⟩
      neg_mem' := fun {a} ha => by
        simp only [Set.mem_ofPred_eq, map_neg] at *
        exact ⟨z.A.neg_mem ha.1, by rw [negMemMapNegEq z ha.1]; exact M.neg_mem ha.2⟩ }
  φ :=
    { toFun := fun y => ⟨z.val (ι y), y.2.2⟩
      map_one' := Subtype.ext (by simp [oneIdentity_179])
      map_mul' := fun a b => Subtype.ext (by
        show z.val (ι (a * b)) = z.val (ι a) * z.val (ι b)
        rw [map_mul, mulIdentity_1373 z a.2.1 b.2.1])
      map_zero' := Subtype.ext (by simp [valueEqZero_200])
      map_add' := fun a b => Subtype.ext (by
        show z.val (ι (a + b)) = z.val (ι a) + z.val (ι b)
        rw [map_add, addIdentity_1088 z a.2.1 b.2.1]) }

private lemma diteTrueMem [CharZero E] (z : FieldPointAbsoluteValueStrictData K E) (ι : L →+* K) (M : IntermediateField ℚ E) {y : L}
    (hy : ι y ∈ z.A) (hM : z.val (ι y) ∈ M) :
    y ∈ (carrierMulMem_2 z ι M).A ∧ ((carrierMulMem_2 z ι M).val y : E) = z.val (ι y) := by
  have h : y ∈ (carrierMulMem_2 z ι M).A := ⟨hy, hM⟩
  refine ⟨h, ?_⟩
  simp only [FieldPointAbsoluteValueStrictData.val, h, dite_true]
  rfl

end Restriction

private lemma oneBound_13 {E : Type} [Field E] [NumberField E] (v : FinitePlace E) (N : ℕ) :
    v (N : E) ≤ 1 := by
  rw [← FinitePlace.norm_embedding_eq]
  simpa using FinitePlace.norm_le_one (K := E) (v := FinitePlace.maximalIdeal v) (N : 𝓞 E)

theorem liftCondition_104 : LiftCondition_133 := by
  intro hzInProof_2 hclosedInProof_4 G G' liftInProof_39 logHeightInProof_12 hVal formHeightImpl s n m X b F E _ _ _ _ z v hns hms hgen hfac hreg
  obtain ⟨Y, ι, r, w, b', hInvZpow_6, hw, hAevalIdentity_54, hValuationIff, rfl, hb'⟩ := hreg
  have hG := liftInProof_39.1
  have hGG' : ∀ i ≤ 99, G^[i] s ≤ G' s := fun i hi =>
    (powBoundInProof_173 hG hi s).trans (liftInProof_39.2 s)
  obtain ⟨-, comonInProof, modelCondition_11, -⟩ := (hzInProof_2 n X).1 Y ι hInvZpow_6
  set g := G^[5] s with hg
  have hsg : s ≤ g := powBoundInProof_173 hG (i := 0) (by norm_num) s
  have hPowBoundIdentity_27 : G s ≤ g := powBoundInProof_173 hG (i := 1) (by norm_num) s
  have hAddEqLeSelfPow : g ≤ G' s := hGG' 5 (by norm_num)
  have hHliftIdentity : G g ≤ G' s := by
    rw [hg, ← Function.iterate_succ_apply' G 5 s]; exact hGG' 6 (by norm_num)
  have hRestriction_2 : G s ≤ G' s := hPowBoundIdentity_27.trans hAddEqLeSelfPow
  set T : Set E := Set.range (z.val ∘ ι ∘ w)
  let M : IntermediateField ℚ E :=
    (IntermediateField.adjoin F T).toSubfield.toIntermediateField (fun q => by simp)
  have hIdealIdentity_11 : ∀ x, x ∈ M ↔ x ∈ IntermediateField.adjoin F T := fun x => Iff.rfl
  have hGenEqBy_8 : ∀ y : Y.K, ι y ∈ gen (ι ∘ w) := by
    intro y
    have hy : y ∈ gen w := by rw [hAevalIdentity_54]; trivial
    have key : (gen w).map ι.toRatAlgHom = gen (ι ∘ w) := by
      rw [IntermediateField.adjoin_map, ← Set.range_comp]; rfl
    rw [← key]
    exact ⟨y, hy, rfl⟩
  have finsuppSingle_53 : ∀ y : Y.K, AlgOfSize g Y.τ y → ι y ∈ z.A ∧ z.val (ι y) ∈ M := by
    intro y hy
    have distInProof_15 : AlgOfSize g X.τ (ι y) := (modelCondition_11 g y).2 hy
    have hFilterConditionIdentity_4 : X.FilterCondition z (G g) := fun f hf => hgen f (algOfSize hHliftIdentity hf)
    have hVMemL := hVal g n X E z (hns.trans hsg) hFilterConditionIdentity_4
    refine ⟨hgen _ (algOfSize hAddEqLeSelfPow distInProof_15), ?_⟩
    have hclImpl := (hVMemL.2.2 (Fin r) (ι ∘ w)
      (fun i => algOfSize hsg ((modelCondition_11 s (w i)).2 (hw.2 i)))).2
      (by simpa using hw.1.trans hsg) (ι y) (hGenEqBy_8 y) distInProof_15
    have hle : Subfield.closure (Set.range (z.val ∘ (ι ∘ w))) ≤ (IntermediateField.adjoin F T).toSubfield :=
      Subfield.closure_le.mpr (IntermediateField.subset_adjoin F T)
    exact hle hclImpl
  set z' := carrierMulMem_2 z ι M
  have hvalImpl : ∀ y, AlgOfSize g Y.τ y → y ∈ z'.A ∧ (z'.val y : E) = z.val (ι y) := fun y hy =>
    diteTrueMem z ι M (finsuppSingle_53 y hy).1 (finsuppSingle_53 y hy).2
  obtain ⟨w', k, hk, -, zMod_270⟩ := (hclosedInProof_4 E v).2 M
  obtain ⟨ϖ, hValueNeZero_16, hOneStrictBound_5, hRestriction_5, -⟩ := (hclosedInProof_4 M w').1
  have hPowIdentity_256 : ∀ x : M, v (x : E) = w' x ^ k := zMod_270
  have hnorm : ∀ y, AlgOfSize g Y.τ y → v (z.val (ι y)) = w' (z'.val y) ^ k := fun y hy => by
    rw [← hPowIdentity_256, (hvalImpl y hy).2]
  have differentiableOnEqExp : ∀ y, AlgOfSize g Y.τ y → log (v (z.val (ι y))) = k * log (w' (z'.val y)) := fun y hy => by
    rw [hnorm y hy, Real.log_pow]
  have hLogIdentity_249 : ∀ y, AlgOfSize g Y.τ y → log⁺ (v (z.val (ι y))) = k * log⁺ (w' (z'.val y)) := fun y hy => by
    rw [hnorm y hy, Real.posLog_pow]
  have hFactorialIdentity_29 : v (((G s).factorial : ℕ) : E) = 1 := by
    obtain ⟨q, hq⟩ := Nat.factorial_dvd_factorial hRestriction_2
    have h := hfac
    rw [hq, Nat.cast_mul, map_mul] at h
    have h1 := oneBound_13 v (G s).factorial
    have h2 := oneBound_13 v q
    have h3 : 0 ≤ v (q : E) := apply_nonneg _ _
    have h4 : 0 ≤ v ((G s).factorial : E) := apply_nonneg _ _
    nlinarith
  have hFactorialIdentity_23 : w' (((G s).factorial : ℕ) : M) = 1 := by
    have h := hPowIdentity_256 ((G s).factorial : M)
    rw [show (((G s).factorial : M) : E) = ((G s).factorial : E) by push_cast; rfl, hFactorialIdentity_29] at h
    exact (pow_eq_one_iff_of_nonneg (apply_nonneg _ _) hk.ne').mp h.symm
  have hbound : log (Place.bound (Sum.inr w' : Place M) (factorial (G s))) = 0 := by
    simp [Place.bound, Place.norm, factorial, hFactorialIdentity_23]
  have hBasisIdentity_2 : IndexMatrixCondition s Y.τ := ⟨Y.basis.1, hns, r, hw.1, w, hw.2, hAevalIdentity_54⟩
  have hFilterConditionIdentity_6 : Y.FilterCondition z' (G s) := fun f hf => (hvalImpl f (algOfSize hPowBoundIdentity_27 hf)).1
  obtain ⟨hb0Impl, hbs, r₂, t, ht, htv, hRegAtEqSubsetAdjoin⟩ := hb'
  have isIntegralInProof_181 : Y.HasPlaceIntegralWitness Y.IsDivisorialValuationCondition z'.val (.inr w') s m b' := by
    refine ⟨hb0Impl, hbs, r₂, t, ht, fun j => ?_, hRegAtEqSubsetAdjoin⟩
    have h1 := htv j
    change v (z.val (ι (t j))) ≤ 1 at h1
    change w' (z'.val (t j)) ≤ 1
    rw [hnorm _ (algOfSize hsg (ht.2 j))] at h1
    exact (pow_le_one_iff_of_nonneg (apply_nonneg _ _) hk.ne').mp h1
  obtain ⟨u', ⟨hHineqFormHeight, hCoeffEqHu⟩, hineq⟩ := (formHeightImpl s n m Y b' M z' (.inr w') hBasisIdentity_2 hms hFilterConditionIdentity_6).2 isIntegralInProof_181
  have hbg : AlgOfSize g Y.τ b' := algOfSize hsg hbs
  have hAlgOfSizeIdentity_63 : ∀ l, AlgOfSize g Y.τ (u' l) := fun l => algOfSize hPowBoundIdentity_27 (hHineqFormHeight l)
  let B : FieldCharZeroCharZeroQuotData := { K := Y.K, τ := Fin n, y := Y.τ, indep := Y.basis.1 }
  have ltAddIffPosRight : ∀ l, AlgOfSize g Y.τ (Y.τ l) := fun l =>
    algOfSize hPowBoundIdentity_27 ((logHeightInProof_12.1 B s b' b' hbs hbs).2.2.2.2.1 l)
  have hIntegralIdentityIdentity_2 : AlgOfSize g Y.τ (eNNReal_2 Y.D u') := by
    have h := algOfSizeENNReal hG logHeightInProof_12 Y (hns.trans (bBound_2 hG s))
      (algOfSize (bBound_2 hG s) hbs) u' hHineqFormHeight
    rwa [← Function.iterate_succ_apply G 4 s] at h
  set zeroLocusSubsetClosure_2 := Place.normNormFinrank (.inr v) (z.val ∘ (ι ∘ u')) with placeInr
  set sInfProdIdentity := Place.normNormFinrank (.inr w') (z'.val ∘ u') with hFinitePlace_18
  have hk0Impl : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have key : ∀ c : ℝ, zeroLocusSubsetClosure_2 ≤ k * sInfProdIdentity + c → log (v (z.val (ι b'))) ≤
      m * (X.logNormInProof z (.inr v) (ι ∘ u') + c) + X.rangeMemNonunits z (.inr v) m (ι b') / (s + 1) := by
    intro c hc
    have eSImpl : X.logNormInProof z (.inr v) (ι ∘ u') = k * log (w' (z'.val (eNNReal_2 Y.D u'))) - zeroLocusSubsetClosure_2 := by
      unfold submoduleInProof_4.logNormInProof
      rw [← comonInProof]
      change log (v _) - _ = _
      rw [differentiableOnEqExp _ hIntegralIdentityIdentity_2]
    have ePImpl : X.rangeMemNonunits z (.inr v) m (ι b') = k * Y.rangeMemNonunits z' (.inr w') m b' := by
      unfold submoduleInProof_4.rangeMemNonunits
      change log⁺ (v _) + 2 * m * ∑ l, log⁺ (v (z.val (X.τ l))) =
        k * (log⁺ (w' _) + 2 * m * ∑ l, log⁺ (w' (z'.val (Y.τ l))))
      have hτ : ∀ l, log⁺ (v (z.val (X.τ l))) = k * log⁺ (w' (z'.val (Y.τ l))) := fun l => by
        rw [← hLogIdentity_249 _ (ltAddIffPosRight l), ← congrFun hInvZpow_6 l]; rfl
      rw [hLogIdentity_249 _ hbg, Finset.sum_congr rfl (fun l _ => hτ l), ← Finset.mul_sum]
      ring
    have hHeightBound : log (w' (z'.val b')) ≤ m * (log (w' (z'.val (eNNReal_2 Y.D u'))) - sInfProdIdentity) +
        Y.rangeMemNonunits z' (.inr w') m b' / (s + 1) := by
      have h := hineq
      unfold submoduleInProof_4.logNormInProof at h
      rw [hbound, add_zero] at h
      exact h
    rw [eSImpl, ePImpl, differentiableOnEqExp _ hbg, mul_div_assoc]
    have h1 := mul_le_mul_of_nonneg_left hHeightBound hk0Impl
    have h2 := mul_le_mul_of_nonneg_left hc hm0
    nlinarith
  have hframe : X.OrthonormalCondition (G' s) (ι ∘ u') :=
    ⟨fun l => (modelCondition_11 _ _).2 (algOfSize hRestriction_2 (hHineqFormHeight l)), by
      rw [← comonInProof]; exact (map_ne_zero ι).mpr hCoeffEqHu⟩
  have hsvImpl : IntermediateFieldAdjoinCondition_14 F v (Set.range (z.val ∘ (ι ∘ u'))) := by
    intro a ha
    refine hValuationIff a ((IntermediateField.adjoin_le_iff.mpr ?_) ha)
    rintro _ ⟨l, rfl⟩
    exact (hIdealIdentity_11 _).1 (finsuppSingle_53 (u' l) (hAlgOfSizeIdentity_63 l)).2
  by_cases hallImpl : ∀ l, w' (z'.val (u' l)) = 1
  · have hunit : ∀ l, v (z.val ((ι ∘ u') l)) = 1 := fun l => by
      change v (z.val (ι (u' l))) = 1
      rw [hnorm _ (hAlgOfSizeIdentity_63 l), hallImpl l, one_pow]
    have hRestriction_3 : sInfProdIdentity = 0 := by
      have hex : ¬ ∃ i, Place.norm (Sum.inr w' : Place M) ((z'.val ∘ u') i) ≠ 1 :=
        fun ⟨i, hi⟩ => hi (hallImpl i)
      simp only [hFinitePlace_18, Place.normNormFinrank, hex, ↓reduceIte]
    have hRestriction_4 : zeroLocusSubsetClosure_2 = 0 := by
      have hex : ¬ ∃ i, Place.norm (Sum.inr v : Place E) ((z.val ∘ (ι ∘ u')) i) ≠ 1 :=
        fun ⟨i, hi⟩ => hi (hunit i)
      simp only [placeInr, Place.normNormFinrank, hex, ↓reduceIte]
    exact ⟨ι ∘ u', 0, hframe, hsvImpl, Or.inl ⟨rfl, hunit⟩, key 0 (by rw [hRestriction_3, hRestriction_4]; simp)⟩
  · simp only [not_forall] at hallImpl
    have hPlaceIdentity_10 : sInfProdIdentity = Place.normFinrank (.inr w') := by
      have hex : ∃ i, Place.norm (Sum.inr w' : Place M) ((z'.val ∘ u') i) ≠ 1 := hallImpl
      simp only [hFinitePlace_18, Place.normNormFinrank, hex, ↓reduceIte]
    have hPlaceEqInr : 0 ≤ Place.normFinrank (.inr v : Place E) := Real.log_natCast_nonneg _
    have hPlaceEqBy_4 : zeroLocusSubsetClosure_2 ≤ Place.normFinrank (.inr v) := by
      rw [placeInr, Place.normNormFinrank]
      split_ifs
      exacts [le_rfl, hPlaceEqInr]
    obtain ⟨a, ha⟩ := hValuationIff (ϖ : E) ((hIdealIdentity_11 _).1 ϖ.2)
    have hElimEqWithZero_2 : v (ϖ : E) = w' ϖ ^ k := hPowIdentity_256 ϖ
    have hFinitePlaceIdentity_19 : 0 < w' ϖ := FinitePlace.pos_iff.mpr hValueNeZero_16
    refine ⟨ι ∘ u', Place.normFinrank (.inr v) - k * Place.normFinrank (.inr w'), hframe, hsvImpl, Or.inr ⟨a, ?_, ?_, ?_⟩,
      key _ (by rw [hPlaceIdentity_10]; linarith)⟩
    · rintro rfl
      rw [map_zero, map_zero, hElimEqWithZero_2] at ha
      exact (pow_ne_zero _ hFinitePlaceIdentity_19.ne') ha
    · rw [← ha, hElimEqWithZero_2]
      exact pow_lt_one₀ hFinitePlaceIdentity_19.le hOneStrictBound_5 hk.ne'
    · rw [← ha, hElimEqWithZero_2, Real.log_pow, hRestriction_5]
      linarith

end Arithmetic.MilnorWood.Cone
