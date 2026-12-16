module
public import P.ArithmeticVariants.EtaleCoordinateSystems.ValuationStrictBound
public import P.EffectiveFunctionFields.DivisorialForms.IterateIterateSuccApply
public import P.EffectiveVojtaInequality.IteratedDerivatives.SumSmulDerivationApply

@[expose] public section

noncomputable section
namespace Arithmetic.V.EffectiveLogDerivatives.HeightTransferImpl
open AbcStatement Arithmetic.V.EffectiveForm Arithmetic.V.SpaceAnalyticAtCondition Arithmetic.V.SpaceAnalyticAtCondition.FamIsAlgebraicCondition Arithmetic.V.UltrafilterLogDerivatives DerivationCharZeroTheory EtaleCoordinatesDerivationCondition_6.FramesImpl
open Arithmetic.V.UltrafilterLogDerivatives.DerivationCondition_2.LocalImpl (absoluteValueInProof absoluteValueIdentity valueNonneg_92)
open Arithmetic.V.UltrafilterLogDerivatives.DerivationCondition_2.AlgebraicIndependentOfFiniteTypeTheory (sum_smul_derivation_apply algebraicIndependent_22)

theorem liftCondition_63 : LiftCondition_124 := by
  intro dual ext lift powMemO G G' hL hS hC hE hV X g b J ξ D t hR hSupportEqBy_9 transcendentalAlgebraMap_9 hξ ht ht' w
  classical
  obtain ⟨hAdd, toSInProof, -, -, -, -, -, ofSymmApply, -⟩ := hS
  have hG : ValuationCondition G := hL.1
  obtain ⟨heightLeFinrank, -, -, hgen⟩ := hR
  let E₀ : FieldCharZeroCharZeroQuotData := { K := X.K, τ := Fin X.m ⊕ Fin X.s, y := X.y, indep := heightLeFinrank.indep }
  have hcard := heightLeFinrank.card_le
  have hyg : Fintype.card (Fin X.m ⊕ Fin X.s) ≤ g := by omega
  have hsg : X.s ≤ g := by omega
  have hValueNeZero_22 : IsTranscendenceBasis X.κ ξ :=
    (algebraicIndependent_22 X.κ hSupportEqBy_9).isTranscendenceBasis_of_trdeg_le_of_finite
      (by rw [← X.basis.cardinalMk_eq_trdeg])
  have hbs : b ≤ X.s := by
    have h := ht.cardinalMk_le_trdeg
    rw [← X.basis.cardinalMk_eq_trdeg] at h
    simpa using h
  have hitImpl : ∀ k, G (G^[k] g) = G^[k + 1] g := fun k => (Function.iterate_succ_apply' G k g).symm
  have hlev : ∀ {k k' : ℕ}, k ≤ k' → G^[k] g ≤ G^[k'] g := fun h => hG.powLeSize h le_rfl
  have hmono : ∀ {k k' : ℕ} {x : X.K}, k ≤ k' → AlgOfSize (G^[k] g) X.y x → AlgOfSize (G^[k'] g) X.y x :=
    fun h hx => algOfSize (hlev h) hx
  have mvPolynomialCastRingHom_6 : ∀ {k : ℕ} {x : X.K}, k ≤ 99 → AlgOfSize (G^[k] g) X.y x → x ∈ X.z.A :=
    fun hk hx => hgen _ (algOfSize (hL.le le_rfl hk) hx)
  have hzeroImpl : ∀ {k : ℕ}, 1 ≤ k → AlgOfSize (G^[k] g) X.y 0 := fun hk =>
    algOfSize_2 ((show 1 ≤ G^[1] g from (hG.addBound_4 g).trans' (by omega)).trans (hlev hk))
  have hinv : ∀ {k : ℕ} {x : X.K}, AlgOfSize (G^[k] g) X.y x → AlgOfSize (G^[k + 1] g) X.y x⁻¹ := by
    intro k x hx
    have h := (hAdd E₀ _ x x hx hx).2.2.2.1
    rwa [hitImpl] at h
  have hmul : ∀ {k : ℕ} {x x' : X.K}, AlgOfSize (G^[k] g) X.y x → AlgOfSize (G^[k] g) X.y x' →
      AlgOfSize (G^[k + 1] g) X.y (x * x') := by
    intro k x x' hx hx'
    have h := (hAdd E₀ _ x x' hx hx').2.1
    rwa [hitImpl] at h
  have hdivImpl : ∀ {k : ℕ} {x x' : X.K}, AlgOfSize (G^[k] g) X.y x → AlgOfSize (G^[k] g) X.y x' →
      AlgOfSize (G^[k + 2] g) X.y (x / x') := by
    intro k x x' hx hx'
    rw [div_eq_mul_inv]
    exact hmul (hmono (Nat.le_succ k) hx) (hinv hx')
  have hDy : ∀ j i, AlgOfSize (G^[1] g) X.y (D j (X.y i)) := by
    intro j i
    cases i with
    | inl k =>
      have hc : X.c (X.j k) ∈ X.κ := by
        rw [heightLeFinrank.base]
        exact IntermediateField.subset_adjoin _ _ ⟨_, rfl⟩
      change AlgOfSize _ _ (D j (X.c (X.j k)))
      rw [hSupportEqBy_9.1 j _ hc]
      exact hzeroImpl le_rfl
    | inr i => exact hmono (Nat.zero_le 1) (transcendentalAlgebraMap_9.2.2 j i)
  have hDx : ∀ {k : ℕ} {x : X.K} (j : Fin X.s), 1 ≤ k → AlgOfSize (G^[k] g) X.y x →
      AlgOfSize (G^[k + 1] g) X.y (D j x) := by
    intro k x j hk hx
    have h := ofSymmApply E₀ (G^[k] g) (D j) x ⟨hyg.trans (hG.bLePow k g), hyg.trans (hG.bLePow k g),
      fun i => hmono hk (hDy j i)⟩ hx
    rwa [hitImpl] at h
  have hjacImpl : ∀ (u : Fin b → X.K) (B : Fin b → Fin X.s), (∀ k, AlgOfSize (G^[1] g) X.y (u k)) →
      AlgOfSize (G^[5] g) X.y (matrixDet_2 (D ∘ B) u) := by
    intro u B hu
    have hNormLeX : ∀ a i, AlgOfSize (G^[4] g) X.y ((D ∘ B) a (u i) / u i) := fun a i =>
      hdivImpl (hDx (B a) le_rfl (hu i)) (hmono (by norm_num) (hu i))
    have h := (toSInProof E₀ (G^[4] g) (Fin b)).2 (Matrix.of fun a i => (D ∘ B) a (u i) / u i)
      (by rw [Fintype.card_fin]; exact hbs.trans (hsg.trans (hG.bLePow 4 g))) fun a i => hNormLeX a i
    rwa [hitImpl] at h
  obtain ⟨hFinrankEqNatDegree, hNcardEqBy⟩ := hC E₀ (G^[1] g) (hyg.trans (hG.bLePow 1 g))
  have hSfinImpl : {f : X.K | f ∈ intermediateFieldInProof_19 X.κ t ∧ f ≠ 0 ∧ AlgOfSize (G^[1] g) X.y f}.Finite :=
    hFinrankEqNatDegree.subset fun f hf => hf.2.2
  let hSfinToFinset : Finset X.K := hSfinImpl.toFinset
  have hIntermediateFieldIff : ∀ f, f ∈ hSfinToFinset ↔ f ∈ intermediateFieldInProof_19 X.κ t ∧ f ≠ 0 ∧ AlgOfSize (G^[1] g) X.y f := fun f =>
    hSfinImpl.mem_toFinset
  have hCardEqBy_88 : Fintype.card hSfinToFinset ≤ G^[2] g := by
    rw [Fintype.card_coe, ← Set.ncard_eq_toFinset_card _ hSfinImpl, ← hitImpl]
    exact (Set.ncard_le_ncard (fun f hf => hf.2.2) hFinrankEqNatDegree).trans hNcardEqBy
  have ht0Impl : ∀ k, t k ≠ 0 := ht.ne_zero
  obtain ⟨B₀, hB₀⟩ : ∃ B₀ : Fin b → Fin X.s, matrixDet_2 (D ∘ B₀) t ≠ 0 := by
    obtain ⟨BsImpl, hBallEqBallSubsetBall_4, hBs⟩ :=
      exists_isTranscendenceBasis_superset (R := X.κ) (s := Set.range t) ht.to_subtype_range
    obtain ⟨hDualSubtype, hPeriodPairIdentity_4⟩ := dual X.K X.κ BsImpl Subtype.val hBs
    have hDt : ∀ k l, hDualSubtype ⟨t k, hBallEqBallSubsetBall_4 ⟨k, rfl⟩⟩ (t l) = if k = l then 1 else 0 := by
      intro k l
      have h := hPeriodPairIdentity_4.2 ⟨t k, hBallEqBallSubsetBall_4 ⟨k, rfl⟩⟩ ⟨t l, hBallEqBallSubsetBall_4 ⟨l, rfl⟩⟩
      by_cases existsDenCast : k = l
      · subst existsDenCast
        simpa using h
      · have hNeInProof : (⟨t k, hBallEqBallSubsetBall_4 ⟨k, rfl⟩⟩ : BsImpl) ≠ ⟨t l, hBallEqBallSubsetBall_4 ⟨l, rfl⟩⟩ :=
          fun e => existsDenCast (ht.injective (congrArg Subtype.val e))
        simpa [existsDenCast, hNeInProof] using h
    have h := matrixAlgebraMap_2 X.κ ext hValueNeZero_22 hSupportEqBy_9 (L := X.K) (fun k => hDualSubtype ⟨t k, hBallEqBallSubsetBall_4 ⟨k, rfl⟩⟩)
      (fun k => hPeriodPairIdentity_4.1 _) t
    have hdiag : (Matrix.of fun a i => hDualSubtype ⟨t a, hBallEqBallSubsetBall_4 ⟨a, rfl⟩⟩ (t i) / algebraMap X.K X.K (t i)) =
        Matrix.diagonal fun i => (t i)⁻¹ := by
      ext a i
      rw [Matrix.of_apply, hDt, Matrix.diagonal_apply, Algebra.algebraMap_self, RingHom.id_apply]
      split_ifs with hai <;> simp [hai]
    rw [hdiag, Matrix.det_diagonal] at h
    obtain ⟨B, -, hB⟩ := Finset.exists_ne_zero_of_sum_ne_zero
      (h ▸ Finset.prod_ne_zero_iff.2 fun i _ => inv_ne_zero (ht0Impl i))
    exact ⟨B, fun h0 => hB (by rw [h0, map_zero, mul_zero])⟩
  have hLeSupRightIdentity_5 : ∀ k, t k ∈ hSfinToFinset := fun k => (hIntermediateFieldIff _).2 ⟨(le_sup_right : _ ≤ intermediateFieldInProof_19 X.κ t)
    (IntermediateField.subset_adjoin ℚ _ ⟨k, rfl⟩), ht0Impl k, hmono (Nat.zero_le 1) (ht' k)⟩
  have hMatrixDetIdentity_4 : ∀ u : Fin b → X.K, (∀ k, u k ∈ hSfinToFinset) →
      matrixDet_2 (D ∘ B₀) u ∈ X.z.A ∧ (matrixDet_2 (D ∘ B₀) u)⁻¹ ∈ X.z.A := fun u hu =>
    have h := hjacImpl u B₀ fun k => ((hIntermediateFieldIff _).1 (hu k)).2.2
    ⟨mvPolynomialCastRingHom_6 (by norm_num) h, mvPolynomialCastRingHom_6 (by norm_num) (hinv h)⟩
  let fIff : (Fin b → hSfinToFinset) → ℚ := fun σ => X.z.val (matrixDet_2 (D ∘ B₀) fun k => (σ k : X.K))
  have hj : fIff ≠ 0 := by
    intro h
    exact valuationNeZero X.z (hMatrixDetIdentity_4 t hLeSupRightIdentity_5).1 (hMatrixDetIdentity_4 t hLeSupRightIdentity_5).2 hB₀ (congrFun h fun k => ⟨t k, hLeSupRightIdentity_5 k⟩)
  obtain ⟨σ, algebraMapInProof_146, hσ⟩ := powMemO ℚ hSfinToFinset (absoluteValueInProof w) b (fun f => X.z.val (f : X.K)) fIff hj
  let finiteIndexInProof_31 : Fin b → X.K := fun k => (σ k : X.K)
  have hMemPiFinsetIdentity : ∀ k, finiteIndexInProof_31 k ∈ hSfinToFinset := fun k => (σ k).2
  have inlInProof_57 : ∀ k, finiteIndexInProof_31 k ≠ 0 := fun k => ((hIntermediateFieldIff _).1 (hMemPiFinsetIdentity k)).2.1
  have hupd : ∀ a (f : hSfinToFinset), (fun k => (Function.update σ a f k : X.K)) = Function.update finiteIndexInProof_31 a (f : X.K) := by
    intro a f
    funext k
    by_cases hk : k = a
    · subst hk
      simp [finiteIndexInProof_31]
    · simp [finiteIndexInProof_31, Function.update_of_ne hk]
  have hUpdateEqBy_3 : ∀ a (f : hSfinToFinset) k, Function.update finiteIndexInProof_31 a (f : X.K) k ∈ hSfinToFinset := by
    intro a f k
    rw [← hupd]
    exact (Function.update σ a f k).2
  have hMatrixDetDistinct_5 : matrixDet_2 (D ∘ B₀) finiteIndexInProof_31 ≠ 0 := fun h => algebraMapInProof_146 (by
    change X.z.val (matrixDet_2 (D ∘ B₀) finiteIndexInProof_31) = 0
    rw [h, valueEqZero_2])
  let r : Fin b → hSfinToFinset → X.K := fun a f => matrixDet_2 (D ∘ B₀) (Function.update finiteIndexInProof_31 a (f : X.K)) / matrixDet_2 (D ∘ B₀) finiteIndexInProof_31
  have hAlgOfSizeIdentity_21 : ∀ a f, AlgOfSize (G^[7] g) X.y (r a f) := fun a f =>
    hdivImpl (hjacImpl _ B₀ fun k => ((hIntermediateFieldIff _).1 (hUpdateEqBy_3 a f k)).2.2) (hjacImpl finiteIndexInProof_31 B₀ fun k => ((hIntermediateFieldIff _).1 (hMemPiFinsetIdentity k)).2.2)
  have hAbsoluteValueIdentity : ∀ a f, absoluteValueInProof w (X.z.val (r a f)) =
      absoluteValueInProof w (fIff (Function.update σ a f)) / absoluteValueInProof w (fIff σ) := by
    intro a f
    rw [mvPolynomialIdentity_17 X.z (hMatrixDetIdentity_4 _ (hUpdateEqBy_3 a f)).1 (hMatrixDetIdentity_4 finiteIndexInProof_31 hMemPiFinsetIdentity).1 (hMatrixDetIdentity_4 finiteIndexInProof_31 hMemPiFinsetIdentity).2, map_div₀]
    simp only [fIff, hupd]
    rfl
  have hFIffEqPos : 0 < absoluteValueInProof w (fIff σ) := (absoluteValueInProof w).pos algebraMapInProof_146
  have hrle : ∀ a f, absoluteValueInProof w (X.z.val (r a f)) ≤ 1 := fun a f => by
    rw [hAbsoluteValueIdentity, div_le_one hFIffEqPos]
    exact (hσ a f).1
  have hrltImpl : ∀ a (f : hSfinToFinset), absoluteValueInProof w (X.z.val (f : X.K)) = 1 → absoluteValueInProof w (X.z.val (finiteIndexInProof_31 a)) ≠ 1 →
      absoluteValueInProof w (X.z.val (r a f)) < 1 := fun a f h1 h2 => by
    rw [hAbsoluteValueIdentity, div_lt_one hFIffEqPos]
    exact (hσ a f).2 h1 h2
  let matrixInProof_19 : Matrix (Fin b) (Fin b) X.K := Matrix.of fun c i => D (B₀ c) (finiteIndexInProof_31 i) / finiteIndexInProof_31 i
  let algebraicClosureInProof_4 : Fin b → Derivation ℚ X.K X.K := fun a => ∑ c, matrixInProof_19⁻¹ a c • D (B₀ c)
  have algebraMapInProof_152 : ∀ a y, algebraicClosureInProof_4 a y / y = matrixDet_2 (D ∘ B₀) (Function.update finiteIndexInProof_31 a y) / matrixDet_2 (D ∘ B₀) finiteIndexInProof_31 := by
    intro a y
    have h1 : algebraicClosureInProof_4 a y / y = Matrix.mulVec matrixInProof_19⁻¹ (fun c => D (B₀ c) y / y) a := by
      simp only [algebraicClosureInProof_4, sum_smul_derivation_apply, Finset.sum_div, Matrix.mulVec, dotProduct, mul_div_assoc]
    rw [h1, Matrix.inv_def, Matrix.smul_mulVec, ← Matrix.cramer_eq_adjugate_mulVec, Pi.smul_apply,
      smul_eq_mul, Matrix.cramer_apply, Ring.inverse_eq_inv', inv_mul_eq_div]
    simp only [matrixDet_2]
    congr 2
    ext c i
    by_cases hi : i = a
    · subst hi
      simp [matrixInProof_19]
    · simp [hi, matrixInProof_19]
  have hAlgebraicClosureIdentity_4 : ∀ a, ∀ x ∈ X.κ, algebraicClosureInProof_4 a x = 0 := by
    intro a x hx
    simp only [algebraicClosureInProof_4, sum_smul_derivation_apply]
    exact Finset.sum_eq_zero fun c _ => by rw [hSupportEqBy_9.1 _ x hx, mul_zero]
  have hAlgebraicClosureIdentity_9 : ∀ a i, algebraicClosureInProof_4 a (finiteIndexInProof_31 i) = if a = i then finiteIndexInProof_31 i else 0 := by
    intro a i
    have h := algebraMapInProof_152 a (finiteIndexInProof_31 i)
    by_cases hai : a = i
    · subst hai
      rw [Function.update_eq_self, div_self hMatrixDetDistinct_5] at h
      rw [ite_eq_left rfl]
      exact (div_eq_one_iff_eq (inlInProof_57 a)).1 h
    · have hz : matrixDet_2 (D ∘ B₀) (Function.update finiteIndexInProof_31 a (finiteIndexInProof_31 i)) = 0 := by
        simp only [matrixDet_2]
        exact Matrix.det_zero_of_column_eq hai fun k => by simp [Function.update_apply]
      rw [hz, zero_div, div_eq_zero_iff] at h
      rw [ite_eq_right hai]
      exact h.resolve_right (inlInProof_57 i)
  choose TrdegOverCondition hMaxBound_2 using fun a => lift X.K (algebraicClosureInProof_4 a)
  let M := AlgebraicClosure X.K
  let c' : X.γ ⊕ Fin b → M := fun o => algebraMap X.K M (Sum.elim X.c t o)
  have hAlgebraMapEqMapAlgebraMap : gen c' = (intermediateFieldInProof_19 X.κ t).map (IsScalarTower.toAlgHom ℚ X.K M) := by
    rw [intermediateFieldInProof_19, heightLeFinrank.base, ← IntermediateField.adjoin_union, ← Set.Sum.elim_range,
      IntermediateField.adjoin_map, ← Set.range_comp]
    rfl
  have hAlgebraMapIdentity_145 : ∀ y ∈ intermediateFieldInProof_19 X.κ t, algebraMap X.K M y ∈ gen c' := fun y hy => by
    rw [hAlgebraMapEqMapAlgebraMap]
    exact (IntermediateField.mem_map _).2 ⟨y, hy, rfl⟩
  have hIntermediateFieldIdentity_34 : ∀ f ∈ gen c', ∃ f' ∈ intermediateFieldInProof_19 X.κ t, algebraMap X.K M f' = f := fun f hf => by
    rw [hAlgebraMapEqMapAlgebraMap] at hf
    exact (IntermediateField.mem_map _).1 hf
  let SubfieldAlgebraicIndependent : FieldCharZeroCharZeroQuotData :=
    { K := M, τ := Fin X.m ⊕ Fin X.s, y := algebraMap X.K M ∘ X.y,
      indep := heightLeFinrank.indep.map' (f := IsScalarTower.toAlgHom ℚ X.K M) (algebraMap X.K M).injective }
  have : IsAlgClosed SubfieldAlgebraicIndependent.K := inferInstanceAs (IsAlgClosed (AlgebraicClosure X.K))
  have hAlgOfSizeIff_2 : ∀ {k : ℕ} {x : X.K}, AlgOfSize k SubfieldAlgebraicIndependent.y (algebraMap X.K M x) ↔ AlgOfSize k X.y x :=
    algOfSizeIff_2 (algebraMap X.K M) (algebraMap X.K M).injective
  have finInfLeD : SubfieldAlgebraicIndependent.FamImpl g c' := ⟨hyg, by rw [Fintype.card_sum, Fintype.card_fin]; omega, fun o => hAlgOfSizeIff_2.2 (by
    cases o with
    | inl k => exact heightLeFinrank.size.1 k
    | inr k => exact ht' k)⟩
  have polynomialPadicAlgCl_2 : ∀ O : ValuationSubring M, (∀ q : ℚ, (q : M) ∈ O) → ∀ S : Fin b → Prop,
      (∀ a (f : hSfinToFinset), O.valuation (algebraMap X.K M (r a f)) ≤ 1 ∧
        (S a → O.valuation (algebraMap X.K M f) = 1 → O.valuation (algebraMap X.K M (r a f)) < 1)) →
      (∃ B : Fin b → Fin X.s, 1 ≤ O.valuation (algebraMap X.K M (matrixDet_2 (D ∘ B) finiteIndexInProof_31))) ∧
        ∀ a₀, S a₀ → (∀ j, O.valuation (algebraMap X.K M (ξ j)) = 1) →
          ∃ B : Fin b → Fin X.s, 1 < O.valuation (algebraMap X.K M (matrixDet_2 (D ∘ B) finiteIndexInProof_31)) := by
    intro O hQ S hr
    have hbound : ∀ a, AlgOfSizeStrictCondition SubfieldAlgebraicIndependent O (S a) (TrdegOverCondition a) (gen c') (G g) := by
      intro a f hf hfsImpl
      obtain ⟨f', hf', rfl⟩ := hIntermediateFieldIdentity_34 f hf
      by_cases h0 : f' = 0
      · subst h0
        refine ⟨?_, fun _ h => ?_⟩
        · rw [map_zero, div_zero, map_zero]
          exact zero_le
        · rw [map_zero, map_zero] at h
          exact absurd h zero_ne_one
      · have hHfIdentity_3 : f' ∈ hSfinToFinset := (hIntermediateFieldIff f').2 ⟨hf', h0, hAlgOfSizeIff_2.1 hfsImpl⟩
        have heq : TrdegOverCondition a (algebraMap X.K M f') / algebraMap X.K M f' = algebraMap X.K M (r a ⟨f', hHfIdentity_3⟩) := by
          rw [hMaxBound_2, ← map_div₀, algebraMapInProof_152]
        refine ⟨?_, fun hs hu => ?_⟩
        · rw [heq]
          exact (hr a ⟨f', hHfIdentity_3⟩).1
        · rw [heq]
          exact (hr a ⟨f', hHfIdentity_3⟩).2 hs hu
    choose D'' hagreeImpl hbdImpl using fun a => hE SubfieldAlgebraicIndependent O g (X.γ ⊕ Fin b) c' hQ finInfLeD (S a) (TrdegOverCondition a) (hbound a)
    refine valuationStrictBound_5 X.κ ext hValueNeZero_22 hSupportEqBy_9 O finiteIndexInProof_31 inlInProof_57 S D'' (fun a x hx => ?_) (fun a i => ?_) fun a j => ?_
    · rw [hagreeImpl a _ (hAlgebraMapIdentity_145 x ((le_sup_left : X.κ ≤ intermediateFieldInProof_19 X.κ t) hx)), hMaxBound_2, hAlgebraicClosureIdentity_4 a x hx, map_zero]
    · rw [hagreeImpl a _ (hAlgebraMapIdentity_145 _ ((hIntermediateFieldIff _).1 (hMemPiFinsetIdentity i)).1), hMaxBound_2, hAlgebraicClosureIdentity_9]
      split_ifs <;> simp
    · exact hbdImpl a _ (Set.mem_univ _) (hAlgOfSizeIff_2.2 (hξ j))
  have hCardLePow_6 : ∀ {α : Type} [Fintype α] (a : α → X.K), Fintype.card α ≤ G^[7] g →
      (∀ i, AlgOfSize (G^[7] g) X.y (a i)) → E₀.FamImpl (G^[7] g) a := fun _ hc hs =>
    ⟨hyg.trans (hG.bLePow 7 g), hc, hs⟩
  have hcard1 : Fintype.card (Fin b × hSfinToFinset) ≤ G^[3] g := by
    rw [Fintype.card_prod, Fintype.card_fin]
    exact hG.mulLeMax (hbs.trans (hsg.trans (hG.bLePow 2 g))) hCardEqBy_88
  have hcard2 : Fintype.card (Fin b → Fin X.s) ≤ G^[1] g := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    exact hG.derivIdealSheafIterate_pow_le (i := 0) hsg (hbs.trans hsg)
  have hAlgOfSizeIdentity_41 : ∀ B : Fin b → Fin X.s, AlgOfSize (G^[7] g) X.y (matrixDet_2 (D ∘ B) finiteIndexInProof_31) := fun B =>
    hmono (by norm_num) (hjacImpl finiteIndexInProof_31 B fun k => ((hIntermediateFieldIff _).1 (hMemPiFinsetIdentity k)).2.2)
  have hPowIdentity_608 : AlgOfSizeCondition (G (G^[7] g)) E₀.y X.z := fun f hf => mvPolynomialCastRingHom_6 (k := 8) (by norm_num) (by rwa [hitImpl] at hf)
  obtain ⟨N, hNle, hNpos, B₁, hB₁⟩ := hV E₀ (G^[7] g) (Fin b × hSfinToFinset) (Fin b → Fin X.s) (fun p => r p.1 p.2)
    (fun B => matrixDet_2 (D ∘ B) finiteIndexInProof_31) (hCardLePow_6 _ (hcard1.trans (hlev (by norm_num))) fun p => hAlgOfSizeIdentity_21 p.1 p.2)
    (hCardLePow_6 _ (hcard2.trans (hlev (by norm_num))) hAlgOfSizeIdentity_41)
    (fun O hQ hO => (polynomialPadicAlgCl_2 O hQ (fun _ => False) fun a f =>
      ⟨(O.valuation_le_one_iff _).2 (hO (a, f)), fun h => h.elim⟩).1)
    ℚ X.z (absoluteValueInProof w) hPowIdentity_608 fun p => hrle p.1 p.2
  simp only [absoluteValueIdentity] at hB₁
  have hOneBound_40 : (1 : ℝ) ≤ G' g := by
    have h := (hG.addLeMax 99 g).trans (hL.2 g)
    exact_mod_cast (show 1 ≤ G' g by omega)
  have hMatrixDetEqBy : 1 ≤ (G' g : ℝ) * elimPadicNorm w (X.z.val (matrixDet_2 (D ∘ B₁) finiteIndexInProof_31)) := by
    have hslImpl : evalNeTop (absoluteValueInProof w) (G (G^[7] g) : ℝ) ≤ G (G^[7] g) ∧ 0 ≤ evalNeTop (absoluteValueInProof w) (G (G^[7] g) : ℝ) := by
      have h1 : (1 : ℝ) ≤ G (G^[7] g) := by
        have := hG.addBound_4 (G^[7] g)
        exact_mod_cast (show 1 ≤ G (G^[7] g) by omega)
      unfold evalNeTop
      split_ifs <;> constructor <;> linarith
    have hprodImpl : (N : ℝ) * evalNeTop (absoluteValueInProof w) (G (G^[7] g) : ℝ) ≤ G' g := by
      have h := hG.mulLeMax (i := 8) (hitImpl 7 ▸ hNle) (le_refl (G^[8] g))
      have h' : ((N * G^[8] g : ℕ) : ℝ) ≤ G' g := by exact_mod_cast hL.le h (by norm_num)
      push_cast at h'
      have h8Impl : (G (G^[7] g) : ℝ) = G^[8] g := by rw [hitImpl]
      calc (N : ℝ) * evalNeTop (absoluteValueInProof w) (G (G^[7] g) : ℝ) ≤ N * G (G^[7] g) :=
            mul_le_mul_of_nonneg_left hslImpl.1 (Nat.cast_nonneg N)
        _ = N * G^[8] g := by rw [h8Impl]
        _ ≤ G' g := h'
    have h1 := oneLeMul_5 hNpos w
    have hj0 := valueNonneg_92 w (X.z.val (matrixDet_2 (D ∘ B₁) finiteIndexInProof_31))
    calc (1 : ℝ) ≤ N * elimPadicNorm w N := h1
      _ ≤ N * (evalNeTop (absoluteValueInProof w) (G (G^[7] g) : ℝ) * elimPadicNorm w (X.z.val (matrixDet_2 (D ∘ B₁) finiteIndexInProof_31))) :=
        mul_le_mul_of_nonneg_left hB₁ (Nat.cast_nonneg N)
      _ = N * evalNeTop (absoluteValueInProof w) (G (G^[7] g) : ℝ) * elimPadicNorm w (X.z.val (matrixDet_2 (D ∘ B₁) finiteIndexInProof_31)) := by ring
      _ ≤ G' g * elimPadicNorm w (X.z.val (matrixDet_2 (D ∘ B₁) finiteIndexInProof_31)) := mul_le_mul_of_nonneg_right hprodImpl hj0
  have hMatrixDetEqBy_2 : ∀ q : Nat.Primes, w = some q → G' g < q → 1 ≤ elimPadicNorm w (X.z.val (matrixDet_2 (D ∘ B₁) finiteIndexInProof_31)) := by
    intro q hw hq
    subst hw
    have hLogBound_45 : N < q := lt_of_le_of_lt (by rw [hitImpl] at hNle; exact hL.le hNle (by norm_num)) hq
    rw [show evalNeTop (absoluteValueInProof (some q)) (G (G^[7] g) : ℝ) = 1 by simp [evalNeTop, isNonarchimedeanAbsoluteValue_3 q], one_mul,
      oneIdentity_193 hNpos hLogBound_45] at hB₁
    exact hB₁
  have hstrict : ∀ q : Nat.Primes, w = some q → G' g < q → (∀ i, elimPadicNorm w (X.z.val (ξ i)) = 1) →
      (∀ B : Fin b → Fin X.s, elimPadicNorm w (X.z.val (matrixDet_2 (D ∘ B) finiteIndexInProof_31)) ≤ 1) →
      ∀ a₀, elimPadicNorm w (X.z.val (finiteIndexInProof_31 a₀)) ≠ 1 → False := by
    intro q hw hq inrInProof_41 hValuationIdentity_43 a₀ ha₀
    have hAMembership_2 : ∀ j, ξ j ∈ X.z.A ∧ (ξ j)⁻¹ ∈ X.z.A := fun j =>
      ⟨mvPolynomialCastRingHom_6 (k := 0) (by norm_num) (hξ j), mvPolynomialCastRingHom_6 (k := 1) (by norm_num) (hinv (k := 0) (hξ j))⟩
    have hHmono_13 : ∀ f : hSfinToFinset, (f : X.K) ∈ X.z.A ∧ (f : X.K)⁻¹ ∈ X.z.A := fun f =>
      have h := ((hIntermediateFieldIff _).1 f.2).2.2
      ⟨mvPolynomialCastRingHom_6 (by norm_num) h, mvPolynomialCastRingHom_6 (k := 2) (by norm_num) (hinv h)⟩
    let a₂ : (Fin b × hSfinToFinset) ⊕ ((Fin X.s ⊕ Fin X.s) ⊕ (Fin b → Fin X.s)) → X.K :=
      Sum.elim (fun p => r p.1 p.2) (Sum.elim (Sum.elim ξ fun j => (ξ j)⁻¹) fun B => matrixDet_2 (D ∘ B) finiteIndexInProof_31)
    let b₂ : (Fin b × hSfinToFinset) ⊕ hSfinToFinset → X.K :=
      Sum.elim (fun p => if elimPadicNorm w (X.z.val (finiteIndexInProof_31 p.1)) ≠ 1 ∧ elimPadicNorm w (X.z.val (p.2 : X.K)) = 1 then r p.1 p.2 else 0)
        fun f => if elimPadicNorm w (X.z.val (f : X.K)) < 1 then (f : X.K)
          else if 1 < elimPadicNorm w (X.z.val (f : X.K)) then (f : X.K)⁻¹ else 0
    have hCNotMemAdjoin : Fintype.card ((Fin b × hSfinToFinset) ⊕ ((Fin X.s ⊕ Fin X.s) ⊕ (Fin b → Fin X.s))) ≤ G^[7] g := by
      rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_sum, Fintype.card_fin]
      have hEquivIdentity : X.s ≤ G^[3] g := hsg.trans (hG.bLePow 3 g)
      exact (hG.add_memInProof (hcard1.trans (hlev (by norm_num))) (hG.add_memInProof (hG.add_memInProof hEquivIdentity hEquivIdentity)
        (hcard2.trans (hlev (by norm_num))))).trans (hlev (by norm_num))
    have hCBound_2 : Fintype.card ((Fin b × hSfinToFinset) ⊕ hSfinToFinset) ≤ G^[7] g := by
      rw [Fintype.card_sum]
      exact (hG.add_memInProof hcard1 (hCardEqBy_88.trans (hlev (by norm_num)))).trans (hlev (by norm_num))
    have hsA : ∀ i, AlgOfSize (G^[7] g) X.y (a₂ i) := by
      rintro ((⟨a, f⟩) | ((j | j) | B))
      · exact hAlgOfSizeIdentity_21 a f
      · exact hmono (k := 0) (by norm_num) (hξ j)
      · exact hmono (by norm_num) (hinv (k := 0) (hξ j))
      · exact hAlgOfSizeIdentity_41 B
    have hsB : ∀ i, AlgOfSize (G^[7] g) X.y (b₂ i) := by
      rintro (⟨a, f⟩ | f)
      · change AlgOfSize _ _ (ite _ _ _)
        split_ifs
        · exact hAlgOfSizeIdentity_21 a f
        · exact hzeroImpl (by norm_num)
      · have h := ((hIntermediateFieldIff _).1 f.2).2.2
        change AlgOfSize _ _ (ite _ _ _)
        split_ifs
        · exact hmono (by norm_num) h
        · exact hmono (by norm_num) (hinv h)
        · exact hzeroImpl (by norm_num)
    have hAbsoluteValueEqBy : ∀ i, absoluteValueInProof w (X.z.val (a₂ i)) ≤ 1 := by
      rintro ((⟨a, f⟩) | ((j | j) | B))
      · exact hrle a f
      · exact (inrInProof_41 j).le
      · change elimPadicNorm w (X.z.val (ξ j)⁻¹) ≤ 1
        rw [eqOrNeInvZeroEq X.z (hAMembership_2 j).1 (hAMembership_2 j).2, ← absoluteValueIdentity, map_inv₀, absoluteValueIdentity, inrInProof_41 j, inv_one]
      · exact hValuationIdentity_43 B
    have hvalImpl : ∀ O : ValuationSubring (AlgebraicClosure E₀.K), (∀ q : ℚ, (q : AlgebraicClosure E₀.K) ∈ O) →
        (∀ i, algebraMap E₀.K _ (a₂ i) ∈ O) → ∃ k, 1 ≤ O.valuation (algebraMap E₀.K _ (b₂ k)) := by
      intro O hQ hO
      by_contra hno
      push Not at hno
      have hunit : ∀ f : hSfinToFinset, O.valuation (algebraMap X.K M f) = 1 → elimPadicNorm w (X.z.val (f : X.K)) = 1 := by
        intro f hf
        by_contra hNeInProof
        have h := hno (Sum.inr f)
        rcases lt_or_gt_of_ne hNeInProof with hlt | hgt
        · simp only [b₂, Sum.elim_inr, hlt, ↓reduceIte] at h
          rw [hf] at h
          exact lt_irrefl _ h
        · simp only [b₂, Sum.elim_inr, not_lt.2 hgt.le, hgt, ↓reduceIte, map_inv₀] at h
          rw [hf, inv_one] at h
          exact lt_irrefl _ h
      have hValuationIdentity_10 : ∀ j, O.valuation (algebraMap X.K M (ξ j)) = 1 := by
        intro j
        have h1 := (O.valuation_le_one_iff _).2 (hO (Sum.inr (Sum.inl (Sum.inl j))))
        have h2 := (O.valuation_le_one_iff _).2 (hO (Sum.inr (Sum.inl (Sum.inr j))))
        change O.valuation (algebraMap X.K M (ξ j)⁻¹) ≤ 1 at h2
        have hx0 : algebraMap X.K M (ξ j) ≠ 0 := (map_ne_zero _).2 (hValueNeZero_22.1.ne_zero j)
        have hm : O.valuation (algebraMap X.K M (ξ j)) * O.valuation (algebraMap X.K M (ξ j)⁻¹) = 1 := by
          rw [← map_mul, ← map_mul, mul_inv_cancel₀ (hValueNeZero_22.1.ne_zero j), map_one, map_one]
        refine le_antisymm h1 (not_lt.1 fun hlt => ?_)
        have h3 := (mul_le_of_le_one_right' h2).trans_lt hlt
        rw [hm] at h3
        exact lt_irrefl _ h3
      obtain ⟨B, hB⟩ := (polynomialPadicAlgCl_2 O hQ (fun a => elimPadicNorm w (X.z.val (finiteIndexInProof_31 a)) ≠ 1) fun a f =>
        ⟨(O.valuation_le_one_iff _).2 (hO (Sum.inl (a, f))), fun hs hu => by
          have h := hno (Sum.inl (a, f))
          simpa [b₂, hs, hunit f hu] using h⟩).2 a₀ ha₀ hValuationIdentity_10
      exact not_le.2 hB ((O.valuation_le_one_iff _).2 (hO (Sum.inr (Sum.inr B))))
    obtain ⟨N₂, hPowEqOneLePow_49, hHmono_27, k, hk⟩ := hV E₀ (G^[7] g) _ _ a₂ b₂ (hCardLePow_6 _ hCNotMemAdjoin hsA) (hCardLePow_6 _ hCBound_2 hsB) hvalImpl
      ℚ X.z (absoluteValueInProof w) hPowIdentity_608 hAbsoluteValueEqBy
    subst hw
    have hLogBound_45 : N₂ < q := lt_of_le_of_lt (by rw [hitImpl] at hPowEqOneLePow_49; exact hL.le hPowEqOneLePow_49 (by norm_num)) hq
    rw [show evalNeTop (absoluteValueInProof (some q)) (G (G^[7] g) : ℝ) = 1 by simp [evalNeTop, isNonarchimedeanAbsoluteValue_3 q], one_mul,
      absoluteValueIdentity, oneIdentity_193 hHmono_27 hLogBound_45, absoluteValueIdentity] at hk
    have finsuppSingle_53 : elimPadicNorm (some q) (X.z.val (b₂ k)) < 1 := by
      rcases k with ⟨a, f⟩ | f
      · change elimPadicNorm _ (X.z.val (ite _ _ _)) < 1
        split_ifs with hc
        · exact hrltImpl a f hc.2 hc.1
        · rw [valueEqZero_2]
          simp [elimPadicNorm]
      · change elimPadicNorm _ (X.z.val (ite _ _ _)) < 1
        split_ifs with h1 h2
        · exact h1
        · rw [eqOrNeInvZeroEq X.z (hHmono_13 f).1 (hHmono_13 f).2, ← absoluteValueIdentity, map_inv₀, absoluteValueIdentity]
          exact inv_lt_one_of_one_lt₀ h2
        · rw [valueEqZero_2]
          simp [elimPadicNorm]
    exact not_le.2 finsuppSingle_53 hk
  have hFixingSubgroupMembership : ∀ k, finiteIndexInProof_31 k ∈ intermediateFieldInProof_19 X.κ t ∧ AlgOfSize (G' g) X.y (finiteIndexInProof_31 k) := fun k =>
    ⟨((hIntermediateFieldIff _).1 (hMemPiFinsetIdentity k)).1, algOfSize (hL.le le_rfl (by norm_num)) ((hIntermediateFieldIff _).1 (hMemPiFinsetIdentity k)).2.2⟩
  by_cases hcaseImpl : ∃ q : Nat.Primes, w = some q ∧ G' g < q ∧ (∀ i, elimPadicNorm w (X.z.val (ξ i)) = 1) ∧
      ∃ B : Fin b → Fin X.s, 1 < elimPadicNorm w (X.z.val (matrixDet_2 (D ∘ B) finiteIndexInProof_31))
  · obtain ⟨q, hw, hq, inrInProof_41, B, hB⟩ := hcaseImpl
    exact ⟨finiteIndexInProof_31, B, hFixingSubgroupMembership, by nlinarith, fun _ _ _ => ⟨hB.le, fun _ => Or.inl hB⟩⟩
  · refine ⟨finiteIndexInProof_31, B₁, hFixingSubgroupMembership, hMatrixDetEqBy, fun q hw hq => ⟨hMatrixDetEqBy_2 q hw hq, fun inrInProof_41 => Or.inr ?_⟩⟩
    by_contra hnot
    push Not at hnot
    obtain ⟨a₀, ha₀⟩ := hnot
    exact hstrict q hw hq inrInProof_41 (fun B => not_lt.1 fun h => hcaseImpl ⟨q, hw, hq, inrInProof_41, B, h⟩) a₀ ha₀

end Arithmetic.V.EffectiveLogDerivatives.HeightTransferImpl
