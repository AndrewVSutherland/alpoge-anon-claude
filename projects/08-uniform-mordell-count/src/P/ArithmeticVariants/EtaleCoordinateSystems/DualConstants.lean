module
public import P.EffectiveLogDerivatives.TangentVectorBounds.DualConditionCondition
public import P.EffectiveFunctionFields.DivisorialForms.IterateIterateSuccApply
public import P.ArithmeticVariants.EtaleCoordinateSystems.ExistsLift
public import P.EffectiveVojtaInequality.SizeArithmetic.AlgebraMapIdentity
public import P.ArithmeticVariants.EtaleCoordinateSystems.IsUnitDet
public import P.ArithmeticVariants.EtaleCoordinateSystems.HGGHc
public import P.ArithmeticVariants.EtaleCoordinateSystems.SupportCoeff

@[expose] public section

noncomputable section
namespace Arithmetic.V.EffectiveLogDerivatives.mvPolynomialMatrix.EtaleCoordinatesCharZeroCondition_2
open AbcStatement NumberField MvPolynomial Module Arithmetic.V.EffectiveForm
open Fintype (card)

theorem aevalIdentity_102 {τ K L : Type} [CommRing K] [CommRing L] (f : K →+* L) (y : τ → K)
    (H : MvPolynomial τ ℤ) : aeval (fun i => f (y i)) H = f (aeval y H) := by
  rw [map_aeval, RingHom.ext_int (f.comp (algebraMap ℤ K)) (algebraMap ℤ L)]
  rfl

theorem algOfSizeGtAlgebraMap {τ K L : Type} [CommRing K] [CommRing L] (f : K →+* L) {y : τ → K} {x : K} {g : ℕ}
    (h : AlgOfSize g y x) : AlgOfSize g (fun i => f (y i)) (f x) := by
  obtain ⟨H, hH, hb, he⟩ := h
  refine ⟨H, hH, hb, ?_⟩
  have : (fun o : Option τ => o.elim (f x) fun i => f (y i)) = fun o => f (o.elim x y) := by
    funext o
    cases o <;> rfl
  rw [this, aevalIdentity_102, he, map_zero]

theorem algOfSize_14 {τ K L : Type} [CommRing K] [CommRing L] (f : K →+* L) (hf : Function.Injective f)
    {y : τ → K} {x : K} {g : ℕ} (h : AlgOfSize g (fun i => f (y i)) (f x)) : AlgOfSize g y x := by
  obtain ⟨H, hH, hb, he⟩ := h
  refine ⟨H, hH, hb, hf ?_⟩
  have : (fun o : Option τ => o.elim (f x) fun i => f (y i)) = fun o => f (o.elim x y) := by
    funext o
    cases o <;> rfl
  rw [this, aevalIdentity_102] at he
  rw [he, map_zero]

theorem algOfSize_104 {ρ τ K : Type} [CommRing K] {y' : ρ → K} {y : τ → K} (e : ρ → τ)
    (he : Function.Injective e) (hy : ∀ j, y (e j) = y' j) {x : K} {g : ℕ} (h : AlgOfSize g y' x) :
    AlgOfSize g y x := by
  obtain ⟨H, hH, hb, logHeightLeFinrank⟩ := h
  refine ⟨rename (Option.map e) H, ?_, ?_, ?_⟩
  · exact fun h0 => hH (rename_injective _ (Option.map_injective he) (h0.trans (map_zero _).symm))
  · exact Arithmetic.V.EffectiveForm.HeightBounds.PairCardCondition.boundedDegreeRename (Option.map_injective he) hb
  · have hc : ((fun o : Option τ => o.elim x y) ∘ Option.map e) = fun o => o.elim x y' := by
      funext o
      cases o
      · rfl
      · exact hy _
    rw [aeval_rename, hc]
    exact logHeightLeFinrank

theorem algOfSize_3 {τ K : Type} [CommRing K] (y : τ → K) (i : τ) : AlgOfSize 2 y (y i) := by
  refine ⟨X none + -X (some i), fun h => ?_, MvPolynomialBoundedDegreeCondition.boundedDegree_6 (MvPolynomialBoundedDegreeCondition.boundedDegreeMvPolynomial _)
    (MvPolynomialBoundedDegreeCondition.boundedDegree_5 (MvPolynomialBoundedDegreeCondition.boundedDegreeMvPolynomial _)), by simp⟩
  have := congrArg (MvPolynomial.eval fun o : Option τ => o.elim (1 : ℤ) fun _ => 0) h
  simp at this

theorem algOfSize_5 {τ K : Type} [CommRing K] (y : τ → K) : AlgOfSize 2 y 1 := by
  refine ⟨X none + C (-1), fun h => ?_, MvPolynomialBoundedDegreeCondition.boundedDegree_6 (MvPolynomialBoundedDegreeCondition.boundedDegreeMvPolynomial _)
    (MvPolynomialBoundedDegreeCondition.boundedDegreeMvPolynomial_4 (by norm_num)), by simp⟩
  have := congrArg (MvPolynomial.eval fun _ : Option τ => (0 : ℤ)) h
  simp at this

theorem valueNeZero_36 {K ι : Type} [Field K] [CharZero K] [Fintype ι] [DecidableEq ι]
    {d : ι → Derivation ℚ K K} {u : ι → K} (h : matrixDet_2 d u ≠ 0) (i : ι) : u i ≠ 0 := by
  intro h0
  apply h
  unfold matrixDet_2
  exact Matrix.det_eq_zero_of_column_eq_zero i fun a => by simp [h0]

theorem algOfSizeIdentity_3 {G : ℕ → ℕ} (hG : ValuationCondition G) (phiInProof_4 : SizeCalculus.AlgOfSizeNatAbsCondition G) (hR : SizeCalculus.AlgOfSizeQuotOfSizeCondition G) (E : FieldCharZeroCharZeroQuotData)
    (g : ℕ) {μ ι : Type} [Fintype ι] (A : μ → ι → E.K) (b : μ → E.K) (hι : card ι ≤ g)
    (hA : ∀ m j, AlgOfSize g E.y (A m j)) (hb : ∀ m, AlgOfSize g E.y (b m))
    (aevalElim_16 : ∃ c : ι → E.K, ∀ m, ∑ j, A m j * c j = b m) :
    ∃ c : ι → E.K, (∀ j, AlgOfSize (G (G (G g))) E.y (c j)) ∧ ∀ m, ∑ j, A m j * c j = b m := by
  classical
  obtain ⟨c', hc'⟩ := aevalElim_16
  obtain ⟨r, f, e, hdetImpl, hspanImpl⟩ := SizeCalculus.MatrixMvPolynomialCondition_2.matrixNeSubmodule A
  set M : Matrix (Fin r) (Fin r) E.K := Matrix.of fun k k' => A (f k) (e k')
  have he : Function.Injective e := by
    intro k k' hkkImpl
    by_contra hNeInProof
    exact hdetImpl (Matrix.det_zero_of_column_eq hNeInProof fun i => by simp [M, hkkImpl])
  let c0 : Fin r → E.K := M.det⁻¹ • M.cramer (b ∘ f)
  let c : ι → E.K := Function.extend e c0 0
  have hsum : ∀ v : ι → E.K, ∑ j, v j * c j = ∑ k, v (e k) * c0 k := by
    intro v
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map ⟨e, he⟩)), Finset.sum_map]
    · simp [c, he.extend_apply]
    · intro j _ hj
      have hj' : ¬∃ k, e k = j := by
        rintro ⟨k, rfl⟩
        exact hj (by simp)
      simp [c, Function.extend_apply' _ _ _ hj']
  have mulLeAdd : ∀ k, ∑ j, A (f k) j * c j = b (f k) := by
    intro k
    have hmul : M.mulVec c0 = b ∘ f := by
      rw [Matrix.mulVec_smul, Matrix.mulVec_cramer, inv_smul_smul₀ hdetImpl]
    have hk := congrFun hmul k
    rw [hsum]
    simpa [M, Matrix.mulVec, dotProduct] using hk
  refine ⟨c, fun j => ?_, fun m => ?_⟩
  · by_cases hj : ∃ k, e k = j
    · obtain ⟨k, rfl⟩ := hj
      have hcard : Fintype.card (Fin r) ≤ g := (Fintype.card_le_of_injective e he).trans hι
      have hAlgOfSizeIdentity_18 : ∀ k₁ k₂, AlgOfSize g E.y (M k₁ k₂) := fun k₁ k₂ => hA (f k₁) (e k₂)
      have hentry : ∀ k₁ k₂, AlgOfSize g E.y (M.updateCol k (b ∘ f) k₁ k₂) := by
        intro k₁ k₂
        rw [Matrix.updateCol_apply]
        split_ifs
        · exact hb (f k₁)
        · exact hAlgOfSizeIdentity_18 k₁ k₂
      have hvalImpl : c (e k) = M.det⁻¹ * (M.updateCol k (b ∘ f)).det := by
        simp [c, he.extend_apply, c0, Matrix.cramer_apply]
      rw [hvalImpl]
      have hd := (hR E g (Fin r)).2 M hcard hAlgOfSizeIdentity_18
      have hn := (hR E g (Fin r)).2 _ hcard hentry
      have hinv := (phiInProof_4 E (G g) _ _ hd hd).2.2.2.1
      have hn' := SizeCalculus.MatrixMvPolynomialCondition_2.algOfSize (SizeCalculus.MatrixMvPolynomialCondition_2.addBound_9 hG (G g)) hn
      exact (phiInProof_4 E (G (G g)) _ _ hinv hn').2.1
    · have hc : c j = 0 := by
        simp [c, Function.extend_apply' _ _ _ hj]
      rw [hc]
      exact SizeCalculus.MatrixMvPolynomialCondition_2.algOfSize_2 _ (by have := hG.addBound_4 (G (G g)); omega)
  · obtain ⟨l, hl⟩ := (Submodule.mem_span_range_iff_exists_fun E.K).mp (hspanImpl m)
    have hlinImpl : ∀ v : ι → E.K, ∑ j, A m j * v j = ∑ k, l k * ∑ j, A (f k) j * v j := by
      intro v
      rw [← hl]
      simp only [Finset.sum_apply, Pi.smul_apply, Function.comp_apply, smul_eq_mul, Finset.sum_mul,
        Finset.mul_sum, mul_assoc]
      exact Finset.sum_comm
    rw [hlinImpl, ← hc', hlinImpl]
    simp only [mulLeAdd, hc']

theorem algOfSize_65 {G : ℕ → ℕ} (hG : ValuationCondition G) (hD : SizeCalculus.InrInlCarrier G) {K τ ρ : Type} [Field K] [CharZero K]
    [Fintype τ] [Fintype ρ] {y : τ → K} (hy : AlgebraicIndependent ℚ y) {y' : ρ → K}
    (hy' : AlgebraicIndependent ℚ y') {g : ℕ} (hcard : card τ + card ρ + 1 ≤ g)
    (hsize : ∀ j, AlgOfSize g y (y' j)) {f : K} (hf : AlgOfSize (G g) y' f) : AlgOfSize (G (G g)) y f := by
  classical
  set t : Set K := Set.range y' ∪ Set.range y with ht
  have hAlgOfSizeEqBy_28 : ∀ v ∈ t, AlgOfSize g y v := by
    rintro v (⟨j, rfl⟩ | ⟨i, rfl⟩)
    · exact hsize j
    · exact SizeCalculus.AppSubMatrixDistribSMulData.algOfSize (by have := Fintype.card_pos_iff.mpr ⟨i⟩; omega) (algOfSize_3 y i)
  obtain ⟨u, hsuImpl, hu⟩ := exists_maximal_algebraicIndependent (R := ℚ) (Set.range y') t Set.subset_union_left
    hy'.to_subtype_range
  have hut : u ⊆ t := hu.prop.2
  have hind : AlgebraicIndependent ℚ ((↑) : u → K) := hu.prop.1
  have hfin : u.Finite := ((Set.finite_range y').union (Set.finite_range y)).subset hut
  let _ : Fintype u := hfin.fintype
  have halg : ∀ v ∈ t, IsAlgebraic (Algebra.adjoin ℚ (Set.range ((↑) : u → K))) v := by
    intro v hvImpl
    rw [Subtype.range_coe]
    by_contra h
    have hvu : v ∉ u := fun hvu => h (isAlgebraic_algebraMap
      (⟨v, Algebra.subset_adjoin hvu⟩ : Algebra.adjoin ℚ u))
    have hinsImpl : AlgebraicIndepOn ℚ id (insert v u) := AlgebraicIndepOn.insert hu.prop.1 (by rw [Set.image_id]; exact h)
    exact hvu (hu.2 ⟨hinsImpl, Set.insert_subset hvImpl hut⟩ (Set.subset_insert v u) (Set.mem_insert v u))
  have hcu : card u ≤ card τ := SizeCalculus.AppSubMatrixDistribSMulData.cardBound_195 hy hind fun v =>
    SizeCalculus.AppSubMatrixDistribSMulData.isAlgebraicIntermediateField hy (hAlgOfSizeEqBy_28 v (hut v.2))
  let MoreCondition : FieldCharZeroCharZeroQuotData := { K := K, τ := τ, y := y, indep := hy }
  let subringIdentityIdentity_14 : FieldCharZeroCharZeroQuotData := { K := K, τ := u, y := ((↑) : u → K), indep := hind }
  have hyuImpl : ∀ i, AlgOfSize (G g) ((↑) : u → K) (y i) := by
    intro i
    refine hD MoreCondition g (Option u) (fun o => o.elim (y i) (↑)) ⟨show card τ ≤ g by omega,
      by rw [Fintype.card_option]; omega, ?_⟩ fun hi => ?_
    · rintro (_ | v)
      · exact hAlgOfSizeEqBy_28 _ (Set.mem_union_right _ ⟨i, rfl⟩)
      · exact hAlgOfSizeEqBy_28 _ (hut v.2)
    · exact (hind.option_iff_transcendental (y i)).mp hi (halg _ (Set.mem_union_right _ ⟨i, rfl⟩))
  have hfu : AlgOfSize (G g) ((↑) : u → K) f :=
    algOfSize_104 (y' := y') (y := ((↑) : u → K)) (fun j => ⟨y' j, hsuImpl ⟨j, rfl⟩⟩)
          (fun j j' h => hy'.injective (congrArg Subtype.val h))
      (fun _ => rfl) hf
  have hDerivativeIdentity_2 : g ≤ G g := by have := hG.addBound_4 g; omega
  refine hD subringIdentityIdentity_14 (G g) (Option τ) (fun o => o.elim f y) ⟨show card u ≤ G g by omega,
    by rw [Fintype.card_option]; omega, ?_⟩ fun hi => ?_
  · rintro (_ | i)
    · exact hfu
    · exact hyuImpl i
  · have hle := SizeCalculus.AppSubMatrixDistribSMulData.cardBound_195 hind hi fun o => by
      cases o with
      | none => exact SizeCalculus.AppSubMatrixDistribSMulData.isAlgebraicIntermediateField hind hfu
      | some i => exact SizeCalculus.AppSubMatrixDistribSMulData.isAlgebraicIntermediateField hind (hyuImpl i)
    rw [Fintype.card_option] at hle
    change card τ + 1 ≤ card u at hle
    omega

end Arithmetic.V.EffectiveLogDerivatives.mvPolynomialMatrix.EtaleCoordinatesCharZeroCondition_2

namespace Arithmetic.V.EffectiveLogDerivatives.mvPolynomialMatrix
open AbcStatement NumberField Module MvPolynomial Arithmetic.V.EffectiveForm Arithmetic.V.EffectiveForm.Field Arithmetic.V.UltrafilterLogDerivatives.mvPolynomialMatrix EtaleCoordinatesCharZeroCondition_2
open Arithmetic.V.UltrafilterLogDerivatives.mvPolynomialMatrix.DualConditionLiftCondition_2 (aevalIdentity_94 linearIndependentGt_3 exists_liftImpl algebraicIndependentAlgebraMap
  pointInProof_3 pointIdentity)
open Fintype (card)

theorem dualConstants : DualConditionLiftCondition_2 := by
  intro dual ext compare G G' hL hframesInProof hquot hcon X g K₁ _ _ _ 𝒯 K₀ μ _ _ _ ι x n aevalEqPolynomial B _ u hX hoverImpl hgen hcard
    hxs hus hjs
  classical
  obtain ⟨phiInProof_4, hR, integralNormalizationInProof, -, quotInProof_4, -, -, ofSymmApply, -, -, -, -⟩ := hframesInProof
  have hG : ValuationCondition G := hL.1
  have hle1 : ∀ b, b ≤ G b := fun b => by have := hG.addBound_4 b; omega
  have h4 : ∀ b, 4 * b + 2 ≤ G b := fun b => by
    have h1 := hG.2 b
    have h2 : (b + 2) ^ 2 ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    nlinarith
  have hLe : ∀ {v : ℕ} (i : ℕ), v ≤ G^[i] g → i ≤ 99 → v ≤ G' g := fun i hvImpl hi => hL.le hvImpl hi
  have hXs : SizedImpl g X.toFieldCharZeroCharZeroContractionData X.y X.c X.w := hX
  have hCardLeIdentity := hXs.card_le
  set ContainsSpecialLinearPtsCondition : Fin X.m ⊕ Fin X.s → K₁ := algebraMap X.K K₁ ∘ X.y with hY0Impl
  have hAlgebraicIndependentIdentity_22 : AlgebraicIndependent ℚ ContainsSpecialLinearPtsCondition :=
    hXs.indep.map' (f := IsScalarTower.toAlgHom ℚ X.K K₁) (algebraMap X.K K₁).injective
  let SubmonoidSubmoduleCondition : FieldCharZeroCharZeroQuotData := { K := K₁, τ := Fin X.m ⊕ Fin X.s, y := ContainsSpecialLinearPtsCondition, indep := hAlgebraicIndependentIdentity_22 }
  have hcs : ∀ k, AlgOfSize g ContainsSpecialLinearPtsCondition (algebraMap X.K K₁ (X.c k)) := fun k =>
    algOfSizeGtAlgebraMap (algebraMap X.K K₁) (hXs.size.1 k)
  let M : IntermediateField ℚ K₁ := IntermediateField.adjoin ℚ
    (Set.range (fun k => algebraMap X.K K₁ (X.c k)) ∪ Set.range fun l => ι (x l))
  let ratFunc_6 : X.γ → M := fun k => ⟨algebraMap X.K K₁ (X.c k), IntermediateField.subset_adjoin ℚ _ (Or.inl ⟨k, rfl⟩)⟩
  let intermediateFieldSubsetAdjoin_3 : μ → M := fun l => ⟨ι (x l), IntermediateField.subset_adjoin ℚ _ (Or.inr ⟨l, rfl⟩)⟩
  have hIntermediateFieldEqTop_25 : IntermediateField.adjoin ℚ (Set.range (Sum.elim ratFunc_6 intermediateFieldSubsetAdjoin_3)) = ⊤ := by
    have hmapImpl : (IntermediateField.adjoin ℚ (Set.range (Sum.elim ratFunc_6 intermediateFieldSubsetAdjoin_3))).map M.val = M := by
      rw [IntermediateField.adjoin_map, ← Set.range_comp, Sum.comp_elim, Set.Sum.elim_range]
      rfl
    rw [eq_top_iff]
    intro v _
    have hvImpl : (v : K₁) ∈ (IntermediateField.adjoin ℚ (Set.range (Sum.elim ratFunc_6 intermediateFieldSubsetAdjoin_3))).map M.val := by
      rw [hmapImpl]
      exact v.2
    obtain ⟨w, hw, hwv⟩ := (IntermediateField.mem_map _).mp hvImpl
    rwa [show w = v from Subtype.ext hwv] at hw
  let intermediateFieldAdjoin_58 : IntermediateField ℚ M := IntermediateField.adjoin ℚ (Set.range ratFunc_6)
  have hIntermediateFieldEqTop_22 : IntermediateField.adjoin intermediateFieldAdjoin_58 (Set.range intermediateFieldSubsetAdjoin_3) = ⊤ := by
    rw [← IntermediateField.restrictScalars_eq_top_iff (K := ℚ), IntermediateField.adjoin_adjoin_left,
      ← Set.Sum.elim_range, hIntermediateFieldEqTop_25]
  have : Algebra.IsAlgebraic (Algebra.adjoin intermediateFieldAdjoin_58 (Set.range intermediateFieldSubsetAdjoin_3)) M := by
    rw [← IntermediateField.isAlgebraic_adjoin_iff_top, hIntermediateFieldEqTop_22, Algebra.isAlgebraic_iff_isIntegral]
    exact Algebra.isIntegral_of_surjective IntermediateField.topEquiv.surjective
  obtain ⟨mvPowerSeries_4, htS, hbSImpl⟩ := exists_isTranscendenceBasis_subset (R := intermediateFieldAdjoin_58) (Set.range intermediateFieldSubsetAdjoin_3)
  have : Finite mvPowerSeries_4 := ((Set.finite_range intermediateFieldSubsetAdjoin_3).subset htS).to_subtype
  let n' := Nat.card mvPowerSeries_4
  let eSImpl : Fin n' ≃ mvPowerSeries_4 := (Finite.equivFin mvPowerSeries_4).symm
  have hpre : ∀ k, ∃ l, intermediateFieldSubsetAdjoin_3 l = (eSImpl k : M) := fun k => htS (eSImpl k).2
  choose t mulIdentity_19 using hpre
  let YT : Fin n' → M := fun k => intermediateFieldSubsetAdjoin_3 (t k)
  have logInProof_158 : IsTranscendenceBasis intermediateFieldAdjoin_58 YT := by
    have h := hbSImpl.comp_equiv eSImpl
    convert h using 1
    funext k
    exact mulIdentity_19 k
  have hCardEqBy_105 : n' ≤ card μ := by
    have hinj : Function.Injective t := fun a b h => logInProof_158.1.injective (by simp only [YT, h])
    simpa using Fintype.card_le_of_injective t hinj
  have : Algebra.IsAlgebraic (Algebra.adjoin ℚ (Set.range (Sum.elim ratFunc_6 intermediateFieldSubsetAdjoin_3))) M := by
    rw [← IntermediateField.isAlgebraic_adjoin_iff_top, hIntermediateFieldEqTop_25, Algebra.isAlgebraic_iff_isIntegral]
    exact Algebra.isIntegral_of_surjective IntermediateField.topEquiv.surjective
  obtain ⟨algebraMapTrace, htY, hAlgebraMapEqHb⟩ := exists_isTranscendenceBasis_subset (R := ℚ) (Set.range (Sum.elim ratFunc_6 intermediateFieldSubsetAdjoin_3))
  have hFiniteRangeIdentity_3 : algebraMapTrace.Finite := (Set.finite_range _).subset htY
  let _ : Fintype algebraMapTrace := hFiniteRangeIdentity_3.fintype
  have hCardEqBy_54 : card algebraMapTrace ≤ card X.γ + card μ := by
    have hpre' : ∀ v : algebraMapTrace, ∃ q, Sum.elim ratFunc_6 intermediateFieldSubsetAdjoin_3 q = v := fun v => htY v.2
    choose σ hσ using hpre'
    have hinj : Function.Injective σ := fun a b h => Subtype.ext ((hσ a).symm.trans ((congrArg _ h).trans (hσ b)))
    simpa using Fintype.card_le_of_injective σ hinj
  have hAlgOfSizeEqBy_9 : ∀ v ∈ Set.range (Sum.elim ratFunc_6 intermediateFieldSubsetAdjoin_3), AlgOfSize g ContainsSpecialLinearPtsCondition (v : K₁) := by
    rintro _ ⟨(k | l), rfl⟩
    · exact hcs k
    · exact hxs l
  let famZMod_35 : algebraMapTrace → K₁ := fun v => ((v : M) : K₁)
  have hAlgebraicIndependentEqMap_2 : AlgebraicIndependent ℚ famZMod_35 := hAlgebraMapEqHb.1.map' (f := M.val) Subtype.val_injective
  have hA1 := hle1 g
  have hA2 := hle1 (G g)
  have hB1 := h4 g
  have hB2 := h4 (G g)
  have hByIdentity_734 : ∀ v : M, AlgOfSize (G g) ContainsSpecialLinearPtsCondition (v : K₁) → AlgOfSize (G (G g)) ((↑) : algebraMapTrace → M) v := by
    intro v hvImpl
    refine algOfSize_14 (algebraMap M K₁) (algebraMap M K₁).injective ?_
    refine integralNormalizationInProof SubmonoidSubmoduleCondition (G g) (Option algebraMapTrace) (fun o => o.elim (v : K₁) famZMod_35)
      ⟨show card (Fin X.m ⊕ Fin X.s) ≤ G g by omega, by rw [Fintype.card_option]; omega, ?_⟩ fun hi => ?_
    · rintro (_ | w)
      · exact hvImpl
      · exact SizeCalculus.AppSubMatrixDistribSMulData.algOfSize hA1 (hAlgOfSizeEqBy_9 _ (htY w.2))
    · have h' : AlgebraicIndependent ℚ (fun o : Option algebraMapTrace => o.elim v (↑)) :=
        AlgebraicIndependent.of_comp M.val (by convert hi using 1; funext o; cases o <;> rfl)
      have := hAlgebraMapEqHb.isAlgebraic
      exact (hAlgebraMapEqHb.1.option_iff_transcendental v).mp h' (Algebra.IsAlgebraic.isAlgebraic v)
  obtain ⟨IdealBindTheory, hSmulMemIdentity, hDistBound_10⟩ := dual M intermediateFieldAdjoin_58 n' YT logInProof_158
  let Y : FieldCharZeroCharZeroContractionData :=
    { K := M, κ := intermediateFieldAdjoin_58, contractionInProof := IntermediateField.fg_adjoin_of_finite (Set.finite_range ratFunc_6)
      fg := ⟨Finset.univ.image intermediateFieldSubsetAdjoin_3, by rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]; exact hIntermediateFieldEqTop_22⟩
      s := n', T := YT, basis := logInProof_158, D := IdealBindTheory, vertical := hSmulMemIdentity, dual := hDistBound_10 }
  have hSized : SizedImpl (G (G g)) Y ((↑) : algebraMapTrace → M) ratFunc_6 intermediateFieldSubsetAdjoin_3 :=
    { indep := hAlgebraMapEqHb.1
      base := rfl
      top := hIntermediateFieldEqTop_25
      card_le := by show card algebraMapTrace + card X.γ + card μ + n' ≤ G (G g); omega
      size := ⟨fun k => hByIdentity_734 _ (SizeCalculus.AppSubMatrixDistribSMulData.algOfSize hA1 (hcs k)),
        fun l => hByIdentity_734 _ (SizeCalculus.AppSubMatrixDistribSMulData.algOfSize hA1 (hxs l)),
        fun k => hByIdentity_734 _ (SizeCalculus.AppSubMatrixDistribSMulData.algOfSize hA1 (hxs (t k)))⟩ }
  have algebraMapInProof_164 : ∀ p : K₀, ι p ∈ M := by
    have hle : IntermediateField.adjoin ℚ (Set.range x) ≤ M.comap ι.toRatAlgHom := by
      rw [IntermediateField.adjoin_le_iff]
      rintro _ ⟨l, rfl⟩
      exact IntermediateField.subset_adjoin ℚ _ (Or.inr ⟨l, rfl⟩)
    intro p
    have hp : p ∈ IntermediateField.adjoin ℚ (Set.range x) := by
      rw [show IntermediateField.adjoin ℚ (Set.range x) = ⊤ from hgen]
      exact IntermediateField.mem_top
    exact hle hp
  obtain ⟨ι', hι'⟩ := exists_liftImpl (algebraMap M K₁) ι fun p => ⟨⟨ι p, algebraMapInProof_164 p⟩, rfl⟩
  have hfg : (⊤ : IntermediateField ℚ K₀).FG :=
    ⟨Finset.univ.image x, by rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]; exact hgen⟩
  have hT : Y.T = ι' ∘ (x ∘ t) := funext fun k => Subtype.ext (hι' (x (t k))).symm
  have hHmonoIdentity_2 : ∀ a i, AlgOfSize (G (G g)) ((↑) : algebraMapTrace → M) (ι' (u a i)) := fun a i =>
    hByIdentity_734 _ (by rw [show ((ι' (u a i) : M) : K₁) = ι (u a i) from hι' _]
                          exact SizeCalculus.AppSubMatrixDistribSMulData.algOfSize hA1 (hus a i))
  have hLeAntisymmIdentity : ∀ a, matrixDet_2 aevalEqPolynomial (u a) ≠ 0 ∧ AlgOfSize (G (G g)) ((↑) : algebraMapTrace → M) (ι' (matrixDet_2 aevalEqPolynomial (u a))) := fun a =>
    ⟨(hjs a).1, hByIdentity_734 _ (by rw [show ((ι' (matrixDet_2 aevalEqPolynomial (u a)) : M) : K₁) = ι (matrixDet_2 aevalEqPolynomial (u a)) from hι' _]
                                      exact SizeCalculus.AppSubMatrixDistribSMulData.algOfSize hA1 (hjs a).2)⟩
  obtain ⟨ψ, S, 𝒢, h𝒢, hAbsoluteValue_5, hHinfty_2, hC⟩ := hcon (G (G g)) Y algebraMapTrace X.γ μ ((↑) : algebraMapTrace → M) ratFunc_6 intermediateFieldSubsetAdjoin_3 hSized K₀ hfg ι' n aevalEqPolynomial
    (x ∘ t) hT B u (by omega) hHmonoIdentity_2 hLeAntisymmIdentity
  have hA3 := hle1 (G (G g))
  have frameInProof_4 := hle1 (G (G (G g)))
  have hMap_10 := hle1 (G (G (G (G g))))
  have hAlgOfSizeEqBy_32 : ∀ f ∈ 𝒢, AlgOfSize (G (G (G (G g)))) ContainsSpecialLinearPtsCondition (f : K₁) := by
    intro f hf
    have h1 : AlgOfSize (G (G (G g))) famZMod_35 (f : K₁) := algOfSizeGtAlgebraMap (algebraMap M K₁) (h𝒢.2 f hf)
    exact algOfSize_65 hG integralNormalizationInProof hAlgebraicIndependentIdentity_22 hAlgebraicIndependentEqMap_2 (g := G (G g)) (by omega)
      (fun v => SizeCalculus.AppSubMatrixDistribSMulData.algOfSize (by omega) (hAlgOfSizeEqBy_9 _ (htY v.2))) h1
  have hAlgebraMapIdentity_238 : intermediateFieldAdjoin_58.map M.val = 𝒯.κ.map (algebraMap X.K K₁).toRatAlgHom := by
    rw [hoverImpl.1, hXs.base]
    simp only [intermediateFieldAdjoin_58, IntermediateField.adjoin_map, ← Set.range_comp]
    rfl
  have hAlgebraMapIdentity_223 : ∀ c ∈ intermediateFieldAdjoin_58, ∃ c₀ ∈ 𝒯.κ, algebraMap X.K K₁ c₀ = (c : K₁) := by
    intro c hc
    have h : (c : K₁) ∈ intermediateFieldAdjoin_58.map M.val := (IntermediateField.mem_map _).mpr ⟨c, hc, rfl⟩
    rw [hAlgebraMapIdentity_238] at h
    exact (IntermediateField.mem_map _).mp h
  have hAlgebraMapIdentity_35 : ∀ a, ∀ c ∈ intermediateFieldAdjoin_58, 𝒯.D a (algebraMap M K₁ c) = 0 := fun a c hc => by
    obtain ⟨c₀, hc₀, h⟩ := hAlgebraMapIdentity_223 c hc
    rw [show algebraMap M K₁ c = (c : K₁) from rfl, ← h]
    exact 𝒯.vertical a c₀ hc₀
  have hchain : ∀ a (v : M), 𝒯.D a (algebraMap M K₁ v) =
      ∑ l, 𝒯.D a (algebraMap M K₁ (YT l)) * algebraMap M K₁ (IdealBindTheory l v) :=
    fun a v => aevalIdentity_94 ext (algebraMap M K₁) intermediateFieldAdjoin_58 YT logInProof_158 IdealBindTheory hSmulMemIdentity hDistBound_10 (𝒯.D a) (hAlgebraMapIdentity_35 a) v
  have hrows : LinearIndependent K₁ (fun k a => 𝒯.D a (ι (x (t k)))) := by
    have hind := algebraicIndependentAlgebraMap (algebraMap M K₁) intermediateFieldAdjoin_58 (𝒯.κ.map (algebraMap X.K K₁).toRatAlgHom)
      (fun c hc => by
        obtain ⟨c₀, hc₀, h⟩ := hAlgebraMapIdentity_223 c hc
        exact (IntermediateField.mem_map _).mpr ⟨c₀, hc₀, h⟩)
      (fun c hc => by
        rw [← hAlgebraMapIdentity_238] at hc
        exact (IntermediateField.mem_map _).mp hc) logInProof_158.1
    have hfunImpl : (⇑(algebraMap M K₁) ∘ YT) = fun k => ι (x (t k)) := funext fun k => rfl
    rw [hfunImpl] at hind
    exact linearIndependentGt_3 ext 𝒯 _ hind
  let B' := {p : B × (Fin n' → Fin n) // matrixDet_2 IdealBindTheory (ι' ∘ u p.1 ∘ p.2) ≠ 0}
  let u'' : B' → Fin n' → K₁ := fun p k => ι (u p.1.1 (p.1.2 k))
  let matrixInProof_19 : B' → Matrix (Fin n') (Fin n') K₁ := fun p => Matrix.of fun l k =>
    algebraMap M K₁ (IdealBindTheory l (ι' (u p.1.1 (p.1.2 k))) / ι' (u p.1.1 (p.1.2 k)))
  have hdetImpl : ∀ p : B', (matrixInProof_19 p).det = algebraMap M K₁ (matrixDet_2 IdealBindTheory (ι' ∘ u p.1.1 ∘ p.1.2)) := fun p => by
    rw [matrixDet_2, RingHom.map_det]
    rfl
  have hUEqMatrix_2 : ∀ (p : B') k a, 𝒯.D a (u'' p k) / u'' p k = ∑ l, 𝒯.D a (ι (x (t l))) * matrixInProof_19 p l k := by
    intro p k a
    have hu : u'' p k = algebraMap M K₁ (ι' (u p.1.1 (p.1.2 k))) := (hι' _).symm
    rw [hu, hchain a, Finset.sum_div]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp only [matrixInProof_19, Matrix.of_apply, map_div₀, mul_div_assoc]
    rfl
  have hDy : ∀ a, SubmonoidSubmoduleCondition.FamImpl (G g) (fun i => 𝒯.D a (SubmonoidSubmoduleCondition.y i)) := by
    intro a
    refine ⟨show card (Fin X.m ⊕ Fin X.s) ≤ G g by omega, show card (Fin X.m ⊕ Fin X.s) ≤ G g by omega, ?_⟩
    rintro (j | b)
    · have hc : X.c (X.j j) ∈ 𝒯.κ := by
        rw [hoverImpl.1, hXs.base]
        exact IntermediateField.subset_adjoin ℚ _ ⟨_, rfl⟩
      have h0 : 𝒯.D a (SubmonoidSubmoduleCondition.y (Sum.inl j)) = 0 := 𝒯.vertical a _ hc
      beta_reduce
      rw [h0]
      exact SizeCalculus.MatrixMvPolynomialCondition_2.algOfSize_2 _ (by omega)
    · have h1 : 𝒯.D a (SubmonoidSubmoduleCondition.y (Sum.inr b)) = if a = b then 1 else 0 := by
        have h := 𝒯.dual a b
        rw [hoverImpl.2] at h
        exact h
      beta_reduce
      rw [h1]
      split_ifs
      · exact SizeCalculus.AppSubMatrixDistribSMulData.algOfSize (by omega) (algOfSize_5 _)
      · exact SizeCalculus.MatrixMvPolynomialCondition_2.algOfSize_2 _ (by omega)
  have hderiv : ∀ a v, AlgOfSize (G g) ContainsSpecialLinearPtsCondition v → AlgOfSize (G (G g)) ContainsSpecialLinearPtsCondition (𝒯.D a v) := fun a v hvImpl =>
    ofSymmApply SubmonoidSubmoduleCondition (G g) (𝒯.D a) v (hDy a) hvImpl
  have hSizedLogIdentity : ∀ (p : B') k l, AlgOfSize (G (G (G (G (G (G g)))))) ContainsSpecialLinearPtsCondition (matrixInProof_19 p l k) := by
    intro p k
    have hu0 : AlgOfSize g ContainsSpecialLinearPtsCondition (u'' p k) := hus _ _
    have hb : ∀ a, AlgOfSize (G (G (G g))) ContainsSpecialLinearPtsCondition (𝒯.D a (u'' p k) / u'' p k) := fun a => by
      rw [div_eq_mul_inv]
      have h1 := hderiv a _ (SizeCalculus.AppSubMatrixDistribSMulData.algOfSize hA1 hu0)
      have h2 := (phiInProof_4 SubmonoidSubmoduleCondition g _ _ hu0 hu0).2.2.2.1
      exact (phiInProof_4 SubmonoidSubmoduleCondition (G (G g)) _ _ h1 (SizeCalculus.AppSubMatrixDistribSMulData.algOfSize hA2 h2)).2.1
    have hN : ∀ a l, AlgOfSize (G (G (G g))) ContainsSpecialLinearPtsCondition (𝒯.D a (ι (x (t l)))) := fun a l =>
      SizeCalculus.AppSubMatrixDistribSMulData.algOfSize hA3 (hderiv a _ (SizeCalculus.AppSubMatrixDistribSMulData.algOfSize hA1 (hxs _)))
    obtain ⟨c, hUInProof_4, hUInProof_3⟩ := algOfSizeIdentity_3 hG phiInProof_4 hR SubmonoidSubmoduleCondition (G (G (G g)))
      (fun a l => 𝒯.D a (ι (x (t l)))) (fun a => 𝒯.D a (u'' p k) / u'' p k) (by simp; omega) hN hb
      ⟨fun l => matrixInProof_19 p l k, fun a => (hUEqMatrix_2 p k a).symm⟩
    have heq : ∀ l, matrixInProof_19 p l k = c l := by
      intro l
      have h0 := Fintype.linearIndependent_iff.mp hrows (fun l => matrixInProof_19 p l k - c l) (by
        funext a
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, sub_mul,
          Finset.sum_sub_distrib]
        rw [sub_eq_zero]
        calc ∑ l, matrixInProof_19 p l k * 𝒯.D a (ι (x (t l))) = ∑ l, 𝒯.D a (ι (x (t l))) * matrixInProof_19 p l k :=
              Finset.sum_congr rfl fun _ _ => mul_comm _ _
          _ = ∑ l, 𝒯.D a (ι (x (t l))) * c l := (hUEqMatrix_2 p k a).symm.trans (hUInProof_3 a).symm
          _ = ∑ l, c l * 𝒯.D a (ι (x (t l))) := Finset.sum_congr rfl fun _ _ => mul_comm _ _) l
      exact sub_eq_zero.mp h0
    intro l
    rw [heq l]
    exact hUInProof_4 l
  refine ⟨n', B', inferInstance, t, u'', matrixInProof_19, hCardEqBy_105, hrows,
    fun p => ⟨?_, fun k => ⟨?_, hus _ _, fun l => ?_, fun a => hUEqMatrix_2 p k a⟩⟩, ?_⟩
  · rw [hdetImpl]
    exact (map_ne_zero _).mpr p.2
  · exact (map_ne_zero ι).mpr (valueNeZero_36 (hjs p.1.1).1 _)
  · exact SizeCalculus.AppSubMatrixDistribSMulData.algOfSize (hLe 6 le_rfl (by norm_num)) (hSizedLogIdentity p k l)
  intro F _ _ z hz a b
  have hzAImpl : ∀ v, AlgOfSize (G' g) ContainsSpecialLinearPtsCondition v → v ∈ z.A := fun v hvImpl => hz v hvImpl
  have hnz : ∀ (k : ℕ) v, v ≠ 0 → AlgOfSize k ContainsSpecialLinearPtsCondition v → G k ≤ G' g → v ∈ z.A ∧ z.val v ≠ 0 := by
    intro k v hv0Impl hvImpl hk
    have hinv := (phiInProof_4 SubmonoidSubmoduleCondition k v v hvImpl hvImpl).2.2.2.1
    have hmem := hzAImpl v (SizeCalculus.AppSubMatrixDistribSMulData.algOfSize ((hle1 k).trans hk) hvImpl)
    exact ⟨hmem, (HeightBounds.PairCardCondition.eqOrNeInvZeroEq z hmem (hzAImpl _ (SizeCalculus.AppSubMatrixDistribSMulData.algOfSize hk hinv)) hv0Impl).1⟩
  have hAddEqLeSelfPow : G g ≤ G' g := hLe 1 le_rfl (by norm_num)
  let wittVectorLow := pointInProof_3 (algebraMap M K₁) z
  have hAlgebraMapIdentity_113 : ∀ v, wittVectorLow.val v = z.val (algebraMap M K₁ v) := pointIdentity _ z
  have hMemUnionLeftIdentity : ∀ f ∈ 𝒢, f ∈ wittVectorLow.A := fun f hf =>
    hzAImpl _ (SizeCalculus.AppSubMatrixDistribSMulData.algOfSize (hLe 4 le_rfl (by norm_num)) (hAlgOfSizeEqBy_32 f hf))
  obtain ⟨hψ, hmainImpl⟩ := hC F wittVectorLow hMemUnionLeftIdentity
  have hj : ∀ β, z.val (ι (matrixDet_2 aevalEqPolynomial (u β))) ≠ 0 := fun β =>
    (hnz g _ ((map_ne_zero ι).mpr (hjs β).1) (hjs β).2 hAddEqLeSelfPow).2
  have hu0 : ∀ β i, z.val (ι (u β i)) ≠ 0 := fun β i =>
    (hnz g _ ((map_ne_zero ι).mpr (valueNeZero_36 (hjs β).1 i)) (hus β i) hAddEqLeSelfPow).2
  obtain ⟨a', b', hab⟩ := compare F B B' (Fin n) (Fin n') S (fun β => z.val (ι (matrixDet_2 aevalEqPolynomial (u β))))
    (fun β i => z.val (ι (u β i))) (fun β => z.val (matrixInProof_19 β).det) (fun β k => z.val (u'' β k))
    (fun c : S => z.val (algebraMap M K₁ c)) (wittVectorLow.val ψ) (G (G (G g))) hψ hj hu0 (by
      intro w m hm hy β
      have hS : ∀ c ∈ S, w (wittVectorLow.val c) ≤ m := fun c hc => by
        rw [hAlgebraMapIdentity_113]
        exact hy ⟨c, hc⟩
      obtain ⟨e, he0, he1, he2Impl⟩ := hmainImpl w m hm hS β
      have hNeInProof : matrixDet_2 IdealBindTheory (ι' ∘ u β ∘ e) ≠ 0 := fun h0 => he0 (by
        rw [h0]
        exact DualConditionLiftCondition_2.valueEqZero_2 wittVectorLow)
      have hjacImpl : wittVectorLow.val (ι' (matrixDet_2 aevalEqPolynomial (u β))) = z.val (ι (matrixDet_2 aevalEqPolynomial (u β))) := by rw [hAlgebraMapIdentity_113, hι']
      have hdet' : wittVectorLow.val (matrixDet_2 IdealBindTheory (ι' ∘ u β ∘ e)) = z.val (matrixInProof_19 ⟨(β, e), hNeInProof⟩).det := by
        rw [hAlgebraMapIdentity_113, hdetImpl]
      refine ⟨⟨(β, e), hNeInProof⟩, fun i' => ⟨e i', rfl⟩, ?_, fun hw => ?_⟩
      · rw [hjacImpl, hdet'] at he1
        exact he1
      · have h2 := he2Impl hw
        rw [hjacImpl, hdet'] at h2
        exact h2) a b
  refine ⟨a', b', hab.trans ?_⟩
  set sc := ∑ k, ht (z.val (algebraMap X.K K₁ (X.c k))) with hscImpl
  have hScNeZero : 0 ≤ sc := Finset.sum_nonneg fun k _ => by
    unfold ht
    exact div_nonneg (Height.zero_le_logHeight₁ _) (Nat.cast_nonneg _)
  have hcmem : ∀ k, algebraMap X.K K₁ (X.c k) ∈ z.A := fun k =>
    hzAImpl _ (SizeCalculus.AppSubMatrixDistribSMulData.algOfSize (hA1.trans hAddEqLeSelfPow) (hcs k))
  have hFinrankIdentity : ∀ c ∈ S, ht (z.val (algebraMap M K₁ c)) ≤ (G (G (G (G (G (G g))))) : ℝ) * (1 + sc) := by
    intro c hc
    have hHsizeIdentity_3 := hAlgOfSizeEqBy_32 c (hHinfty_2 hc)
    have hGenEqBy_3 : (c : K₁) ∈ gen (fun k => algebraMap X.K K₁ (X.c k)) := by
      have h : (c : K₁) ∈ intermediateFieldAdjoin_58.map M.val := (IntermediateField.mem_map _).mpr ⟨c, hAbsoluteValue_5 c hc, rfl⟩
      rwa [IntermediateField.adjoin_map, ← Set.range_comp] at h
    obtain ⟨p, q, hp, hq, hq0Impl, hpq⟩ := quotInProof_4 SubmonoidSubmoduleCondition (G (G (G (G g)))) X.γ (fun k => algebraMap X.K K₁ (X.c k))
      (c : K₁) ⟨show card (Fin X.m ⊕ Fin X.s) ≤ G (G (G (G g))) by omega, by omega,
        fun k => SizeCalculus.AppSubMatrixDistribSMulData.algOfSize (by omega) (hcs k)⟩ hHsizeIdentity_3 hGenEqBy_3
    have hAlgOfSizeIdentity_59 : AlgOfSize (G (G (G (G (G (G g)))))) ContainsSpecialLinearPtsCondition (aeval (fun k => algebraMap X.K K₁ (X.c k)) q) :=
      (hR SubmonoidSubmoduleCondition (G (G (G (G (G g))))) X.γ).1 _ _ (fun k => SizeCalculus.AppSubMatrixDistribSMulData.algOfSize (by omega) (hcs k))
        ⟨q, 1, hq, HeightBounds.PairCardCondition.boundedDegreeMvPolynomial_2 _, by simp, by simp⟩
    obtain ⟨hqA, hqv⟩ := hnz _ _ hq0Impl hAlgOfSizeIdentity_59 (hLe 7 le_rfl (by norm_num))
    have hCNotMemAdjoin : (c : K₁) ∈ z.A := hzAImpl _ (SizeCalculus.AppSubMatrixDistribSMulData.algOfSize (hLe 4 le_rfl (by norm_num)) hHsizeIdentity_3)
    obtain ⟨-, hUnionMembership⟩ := HeightBounds.PairCardCondition.mvPolynomialIdentity_3 z _ hcmem q
    obtain ⟨-, hAevalIdentity_79⟩ := HeightBounds.PairCardCondition.mvPolynomialIdentity_3 z _ hcmem p
    have hQuotOfSizeGtAlgebraMap : QuotOfSize (G (G (G (G (G g))))) (fun k => z.val (algebraMap X.K K₁ (X.c k)))
        (z.val (c : K₁)) := by
      refine ⟨p, q, hp, hq, by rw [← hUnionMembership]; exact hqv, ?_⟩
      rw [← hUnionMembership, ← hAevalIdentity_79, ← HeightBounds.PairCardCondition.algebraMapInProof_2 z hqA hCNotMemAdjoin, hpq]
    exact hquot _ F X.γ _ _ hQuotOfSizeGtAlgebraMap
  have hcardS : (S.card : ℝ) ≤ G (G (G g)) := by exact_mod_cast (Finset.card_le_card hHinfty_2).trans h𝒢.1
  have hH0 : (0 : ℝ) ≤ (G (G (G (G (G (G g))))) : ℝ) * (1 + sc) := by positivity
  have hsum : ∑ c : S, ht (z.val (algebraMap M K₁ c)) ≤
      S.card * ((G (G (G (G (G (G g))))) : ℝ) * (1 + sc)) := by
    rw [Finset.sum_coe_sort S (fun c => ht (z.val (algebraMap M K₁ c))), ← nsmul_eq_mul]
    exact Finset.sum_le_card_nsmul S _ _ hFinrankIdentity
  have hnatImpl : G (G (G g)) + G (G (G g)) * G (G (G (G (G (G g))))) ≤ G' g := by
    have h6Impl : G (G (G (G (G (G g))))) ≤ G^[6] g := le_rfl
    have h3 : G (G (G g)) ≤ G^[6] g := hG.up (show G (G (G g)) ≤ G^[3] g from le_rfl) (by norm_num)
    have hm := hG.mulLeMax h3 h6Impl
    exact hLe 8 (hG.add_memInProof (hG.up h3 (by norm_num)) hm) (by norm_num)
  have hkeyImpl : (G (G (G g)) : ℝ) + ∑ c : S, ht (z.val (algebraMap M K₁ c)) ≤ G' g * (1 + sc) := by
    calc (G (G (G g)) : ℝ) + ∑ c : S, ht (z.val (algebraMap M K₁ c))
        ≤ G (G (G g)) * (1 + sc) + G (G (G g)) * ((G (G (G (G (G (G g))))) : ℝ) * (1 + sc)) :=
          add_le_add (le_mul_of_one_le_right (Nat.cast_nonneg _) (by linarith))
            (hsum.trans (mul_le_mul_of_nonneg_right hcardS hH0))
      _ = ((G (G (G g)) + G (G (G g)) * G (G (G (G (G (G g))))) : ℕ) : ℝ) * (1 + sc) := by
          push_cast
          ring
      _ ≤ G' g * (1 + sc) := mul_le_mul_of_nonneg_right (by exact_mod_cast hnatImpl) (by linarith)
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hkeyImpl (Nat.cast_nonneg _))

end Arithmetic.V.EffectiveLogDerivatives.mvPolynomialMatrix
