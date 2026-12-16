import P.AbcPolynomialMethod.SubspaceTheoremHeights.ProjectiveVarietiesGeneralTypeCase
section

noncomputable section
namespace ExplicitBounds.SubspaceTheorem
open _root_.NumberField NumberField.mixedEmbedding Matrix Finset MeasureTheory
open scoped Classical Kronecker

section EtaleCoordinates_2

variable (K : Type) [Field K] [NumberField K] (n : ℕ)

def mvPolynomialIdeal : (Fin n → K) →+ (index K × Fin n → ℝ) where
  toFun z p := (mixedEmbedding.stdBasis K).repr (mixedEmbedding K (z p.2)) p.1
  map_zero' := by funext p; simp
  map_add' z z' := by funext p; simp

theorem mixedEmbeddingIdentity (z : Fin n → K) (p : index K × Fin n) :
    mvPolynomialIdeal K n z p = (mixedEmbedding.stdBasis K).repr (mixedEmbedding K (z p.2)) p.1 := rfl

private def freeChooseBasisIndex_2 : Module.Free.ChooseBasisIndex ℤ (𝓞 K) ≃ index K :=
  Fintype.equivOfCardEq (by
    rw [← Module.finrank_eq_card_chooseBasisIndex, RingOfIntegers.rank,
      ← NumberField.mixedEmbedding.finrank (K :=
          K), Module.finrank_eq_card_basis (mixedEmbedding.stdBasis K)])

private def matrixIndex : Matrix (index K) (index K) ℝ :=
  (mixedEmbedding.stdBasis K).toMatrix ((latticeBasis K).reindex (freeChooseBasisIndex_2 K))

private theorem matrixIndexDet :
    |(matrixIndex K).det| = (2⁻¹ : ℝ) ^ InfinitePlace.nrComplexPlaces K * Real.sqrt |(discr K : ℝ)| := by
  have h := ZSpan.measure_fundamentalDomain ((latticeBasis K).reindex (freeChooseBasisIndex_2 K))
    volume (mixedEmbedding.stdBasis K)
  rw [ZSpan.fundamentalDomain_reindex, volume_fundamentalDomain_latticeBasis,
    volume_fundamentalDomain_stdBasis, mul_one] at h
  have h2 := congrArg ENNReal.toReal h
  rw [ENNReal.toReal_ofReal (abs_nonneg _)] at h2
  rw [matrixIndex, ← Module.Basis.det_apply, ← h2, ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.toReal_inv, ENNReal.toReal_ofNat, ENNReal.coe_toReal, Real.coe_sqrt, coe_nnnorm,
    Int.norm_eq_abs]

private theorem matrixIndexNeZero : (matrixIndex K).det ≠ 0 := by
  intro h
  have h1 := matrixIndexDet K
  rw [h, abs_zero] at h1
  have hD : (0 : ℝ) < |(discr K : ℝ)| :=
    abs_pos.2 (by exact_mod_cast NumberField.discr_ne_zero (K := K))
  have h2 : 0 < (2⁻¹ : ℝ) ^ InfinitePlace.nrComplexPlaces K * Real.sqrt |(discr K : ℝ)| :=
    mul_pos (pow_pos (by norm_num) _) (Real.sqrt_pos.2 hD)
  linarith

private def indexInProof_2 (p : index K × Fin n) : index K × Fin n → ℝ :=
  mvPolynomialIdeal K n (Pi.single p.2 (integralBasis K ((freeChooseBasisIndex_2 K).symm p.1)))

private theorem matrixEqMatrixIndex :
    Matrix.of (indexInProof_2 K n) = (matrixIndex K)ᵀ ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ) := by
  ext ⟨τ, k⟩ ⟨τ', k'⟩
  simp only [Matrix.of_apply, indexInProof_2, mixedEmbeddingIdentity, Matrix.kroneckerMap_apply,
    Matrix.transpose_apply, Matrix.one_apply, matrixIndex, Module.Basis.toMatrix_apply,
    Module.Basis.reindex_apply,
    latticeBasis_apply, Pi.single_apply]
  by_cases h : k' = k
  · subst h
    simp
  · simp [h, Ne.symm h]

private theorem matrixEqMatrixIndex_2 : (Matrix.of (indexInProof_2 K n)).det = (matrixIndex K).det ^ n := by
  rw [matrixEqMatrixIndex, det_kronecker, det_transpose, det_one, one_pow, mul_one, Fintype.card_fin]

private def basisIndex : Module.Basis (index K × Fin n) ℝ (index K × Fin n → ℝ) :=
  (Pi.basisFun ℝ _).map (Matrix.toLinearEquiv' (Matrix.of (indexInProof_2 K n))ᵀ
    (Matrix.invertibleOfIsUnitDet _ (by
      rw [det_transpose, matrixEqMatrixIndex_2]
      exact (pow_ne_zero _ (matrixIndexNeZero K)).isUnit)))

private theorem basisIndexEqIndex (p : index K × Fin n) : basisIndex K n p = indexInProof_2 K n p := by
  rw [basisIndex, Module.Basis.map_apply, Pi.basisFun_apply]
  change Matrix.toLin' (Matrix.of (indexInProof_2 K n))ᵀ (Pi.single p 1) = _
  rw [Matrix.toLin'_apply, Matrix.mulVec_single_one]
  simp

private theorem zLatticeEqMatrixIndex :
    ZLattice.covolume (Submodule.span ℤ (Set.range (basisIndex K n))) = |(matrixIndex K).det| ^ n := by
  rw [ZLattice.covolume_eq_measure_fundamentalDomain _ volume
    (ZSpan.isAddFundamentalDomain (basisIndex K n) volume), ZSpan.volume_real_fundamentalDomain]
  have h : Matrix.of ⇑(basisIndex K n) = Matrix.of (indexInProof_2 K n) := by
    ext p q
    rw [Matrix.of_apply, Matrix.of_apply, basisIndexEqIndex]
  rw [h, matrixEqMatrixIndex_2, abs_pow]

private def indexInProof_3 : (Fin n → 𝓞 K) →ₗ[ℤ] (index K × Fin n → ℝ) :=
  ((mvPolynomialIdeal K n).comp ((algebraMap (𝓞 K) K).toAddMonoidHom.compLeft (Fin n))).toIntLinearMap

private theorem indexEqAlgebraMap (y : Fin n → 𝓞 K) :
    indexInProof_3 K n y = mvPolynomialIdeal K n fun k => algebraMap (𝓞 K) K (y k) := rfl

private theorem injectiveIndex_2 : Function.Injective (indexInProof_3 K n) := by
  refine (injective_iff_map_eq_zero (indexInProof_3 K n)).2 fun y hy => ?_
  funext k
  have hMatrixGt_2 : mixedEmbedding K (algebraMap (𝓞 K) K (y k)) = 0 := by
    apply (mixedEmbedding.stdBasis K).repr.injective
    ext τ
    have := congrFun hy (τ, k)
    simpa [indexEqAlgebraMap, mixedEmbeddingIdentity] using this
  have h0 : algebraMap (𝓞 K) K (y k) = 0 := by
    rwa [map_eq_zero_iff _ (mixedEmbedding K).injective] at hMatrixGt_2
  exact (FaithfulSMul.algebraMap_eq_zero_iff (𝓞 K) K).1 h0

omit [NumberField K] in
private theorem singleIdentity_50 (k : Fin n) (x : 𝓞 K) :
    (fun j => algebraMap (𝓞 K) K ((Pi.single k x : Fin n → 𝓞 K) j)) =
      Pi.single k (algebraMap (𝓞 K) K x) := by
  funext j
  by_cases h : j = k
  · subst h; simp
  · simp [h]

private theorem linearMapEqSubmodule :
    LinearMap.range (indexInProof_3 K n) = Submodule.span ℤ (Set.range (basisIndex K n)) := by
  apply le_antisymm
  · rintro _ ⟨y, rfl⟩
    let subInProof_39 := Pi.basis fun _ : Fin n => RingOfIntegers.basis K
    rw [← subInProof_39.sum_repr y, map_sum]
    refine Submodule.sum_mem _ fun q _ => ?_
    rw [map_smul]
    refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨(freeChooseBasisIndex_2 K q.2, q.1), ?_⟩)
    rw [basisIndexEqIndex, indexInProof_2, indexEqAlgebraMap, Pi.basis_apply, singleIdentity_50,
      Equiv.symm_apply_apply, integralBasis_apply]
  · rw [Submodule.span_le]
    rintro _ ⟨p, rfl⟩
    refine ⟨Pi.single p.2 (RingOfIntegers.basis K ((freeChooseBasisIndex_2 K).symm p.1)), ?_⟩
    rw [basisIndexEqIndex, indexInProof_2, indexEqAlgebraMap, singleIdentity_50, integralBasis_apply]

end EtaleCoordinates_2

section stdBasisInProof

variable {K : Type} [Field K] [NumberField K] {n : ℕ}

private def matrixInProof_600 (M : Matrix (Fin n) (Fin n) K) (hM : ∀ i j, IsIntegral ℤ (M i j)) :
    Matrix (Fin n) (Fin n) (𝓞 K) :=
  Matrix.of fun i j => ⟨M i j, hM i j⟩

omit [NumberField K] in
private theorem matrixEqM_3 (M : Matrix (Fin n) (Fin n) K) (hM : ∀ i j, IsIntegral ℤ (M i j)) :
    (matrixInProof_600 M hM).map (algebraMap (𝓞 K) K) = M := by
  ext i j
  rfl

private def maximalIdealAsIdeal_2 (A : EvenAevalIdentityValuationData K n) (a : FinitePlace K → Fin n → ℕ)
    (hA : ∀ v ∈ A.T, ∀ i j, IsIntegral ℤ (A.fin v i j)) :
    (Fin n → 𝓞 K) →+ ((p : A.T × Fin n) → 𝓞 K ⧸ p.1.1.maximalIdeal.asIdeal ^ a p.1.1 p.2) where
  toFun z p := Ideal.Quotient.mk _ ((matrixInProof_600 (A.fin p.1.1) (hA p.1.1 p.1.2) *ᵥ z) p.2)
  map_zero' := by funext p; simp
  map_add' z z' := by funext p; simp [Matrix.mulVec_add]

private theorem maxBound_21 (v : FinitePlace K) (y : 𝓞 K) (a : ℕ)
    (hy : y ∈ v.maximalIdeal.asIdeal ^ a) :
    v (algebraMap (𝓞 K) K y) ≤ idealAbsNorm_2 v ^ (-(a : ℤ)) := by
  have he : (1 : NNReal) < (Ideal.absNorm v.maximalIdeal.asIdeal : NNReal) :=
    NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal v.maximalIdeal
  rw [← FinitePlace.norm_embedding_eq, FinitePlace.norm_embedding_int]
  have h1 : v.maximalIdeal.intValuation y ≤ WithZero.exp (-(a : ℤ)) :=
    (v.maximalIdeal.intValuation_le_pow_iff_mem y a).2 hy
  have h2 := (WithZeroMulInt.toNNReal_strictMono he).monotone h1
  rw [WithZeroMulInt.toNNReal_neg_apply _ WithZero.exp_ne_zero, WithZero.toAdd_unzero_eq_log,
    WithZero.log_exp] at h2
  unfold idealAbsNorm_2
  exact_mod_cast h2

private theorem algebraMapMembership_22 (A : EvenAevalIdentityValuationData K n) (a : FinitePlace K → Fin n → ℕ)
    (hA : ∀ v ∈ A.T, ∀ i j, IsIntegral ℤ (A.fin v i j)) (z : Fin n → 𝓞 K)
    (hz : z ∈ (maximalIdealAsIdeal_2 A a hA).ker) : (fun k => algebraMap (𝓞 K) K (z k)) ∈ weierstrassPIdentity A a := by
  refine ⟨fun j => RingOfIntegers.isIntegral_coe (z j), fun v hvImpl i => ?_⟩
  have h := congrFun ((maximalIdealAsIdeal_2 A a hA).mem_ker.1 hz) ⟨⟨v, hvImpl⟩, i⟩
  simp only [maximalIdealAsIdeal_2, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Pi.zero_apply] at h
  have hmem : (matrixInProof_600 (A.fin v) (hA v hvImpl) *ᵥ z) i ∈ v.maximalIdeal.asIdeal ^ a v i :=
    Ideal.Quotient.eq_zero_iff_mem.1 h
  have algebraMapInProof_147 : (A.fin v *ᵥ fun k => algebraMap (𝓞 K) K (z k)) i =
      algebraMap (𝓞 K) K ((matrixInProof_600 (A.fin v) (hA v hvImpl) *ᵥ z) i) := by
    rw [RingHom.map_mulVec, matrixEqM_3]
    rfl
  rw [algebraMapInProof_147]
  exact maxBound_21 v _ _ hmem

private theorem cardEqIdeal_2 (v : FinitePlace K) (e : ℕ) :
    Nat.card (𝓞 K ⧸ v.maximalIdeal.asIdeal ^ e) = Ideal.absNorm v.maximalIdeal.asIdeal ^ e := by
  rw [← Submodule.cardQuot_apply, ← Ideal.absNorm_apply, map_pow]

private theorem maximalIdealAsIdeal_3 (v : FinitePlace K) (e : ℕ) :
    Finite (𝓞 K ⧸ v.maximalIdeal.asIdeal ^ e) :=
  Nat.finite_of_card_ne_zero (by
    rw [cardEqIdeal_2]
    exact pow_ne_zero _ (mt Ideal.absNorm_eq_zero_iff.mp v.maximalIdeal.ne_bot))

private theorem kerLeIdeal (A : EvenAevalIdentityValuationData K n) (a : FinitePlace K → Fin n → ℕ)
    (hA : ∀ v ∈ A.T, ∀ i j, IsIntegral ℤ (A.fin v i j)) :
    (maximalIdealAsIdeal_2 A a hA).ker.index ≤ ∏ v ∈ A.T, ∏ i, Ideal.absNorm v.maximalIdeal.asIdeal ^ a v i := by
  have hfin : ∀ p : A.T × Fin n, Finite (𝓞 K ⧸ p.1.1.maximalIdeal.asIdeal ^ a p.1.1 p.2) :=
    fun p => maximalIdealAsIdeal_3 _ _
  rw [AddSubgroup.index_ker]
  calc Nat.card (maximalIdealAsIdeal_2 A a hA).range ≤
        Nat.card ((p : A.T × Fin n) → 𝓞 K ⧸ p.1.1.maximalIdeal.asIdeal ^ a p.1.1 p.2) :=
        Nat.card_le_card_of_injective _ Subtype.val_injective
    _ = ∏ p : A.T × Fin n, Ideal.absNorm p.1.1.maximalIdeal.asIdeal ^ a p.1.1 p.2 := by
        rw [Nat.card_pi]
        exact prod_congr rfl fun p _ => cardEqIdeal_2 _ _
    _ = ∏ v ∈ A.T, ∏ i, Ideal.absNorm v.maximalIdeal.asIdeal ^ a v i := by
        rw [Fintype.prod_prod_type]
        exact prod_coe_sort A.T fun v => ∏ i, Ideal.absNorm v.maximalIdeal.asIdeal ^ a v i

private theorem kerNeZero (A : EvenAevalIdentityValuationData K n) (a : FinitePlace K → Fin n → ℕ)
    (hA : ∀ v ∈ A.T, ∀ i j, IsIntegral ℤ (A.fin v i j)) :
    (maximalIdealAsIdeal_2 A a hA).ker.index ≠ 0 := by
  have hfin : ∀ p : A.T × Fin n, Finite (𝓞 K ⧸ p.1.1.maximalIdeal.asIdeal ^ a p.1.1 p.2) :=
    fun p => maximalIdealAsIdeal_3 _ _
  rw [AddSubgroup.index_ker]
  have : Finite (maximalIdealAsIdeal_2 A a hA).range := Finite.of_injective _ Subtype.val_injective
  exact Nat.card_pos.ne'

theorem discreteTopologyLeSqrt (A : EvenAevalIdentityValuationData K n) (a : FinitePlace K → Fin n → ℕ)
    (hA : ∀ v ∈ A.T, ∀ i j, IsIntegral ℤ (A.fin v i j)) :
    ∃ L : Submodule ℤ (index K × Fin n → ℝ), ∃ _ : DiscreteTopology L, ∃ _ : IsZLattice ℝ L,
      (∀ y ∈ L, ∃ z ∈ weierstrassPIdentity A a, y = mvPolynomialIdeal K n z) ∧
      ZLattice.covolume L ≤
        (∏ v ∈ A.T, ∏ i, idealAbsNorm_2 v ^ a v i) * Real.sqrt |(discr K : ℝ)| ^ n := by
  set L₂ := Submodule.span ℤ (Set.range (basisIndex K n)) with hL₂
  set Λ₀ := (maximalIdealAsIdeal_2 A a hA).ker with hRestrictScalarsEqBy
  set L₁ := Λ₀.toIntSubmodule.map (indexInProof_3 K n) with hL₁
  have hle : L₁ ≤ L₂ := by
    rw [hL₁, hL₂, ← linearMapEqSubmodule]
    exact LinearMap.map_le_range
  haveI hd : DiscreteTopology L₁ := DiscreteTopology.of_continuous_injective
    (f := Submodule.inclusion hle) (continuous_subtype_val.subtype_mk _)
    (Submodule.inclusion_injective hle)
  have hidx := kerNeZero A a hA
  haveI hz : IsZLattice ℝ L₁ := ⟨by
    refine eq_top_iff.2 ?_
    rw [← (IsZLattice.span_top : Submodule.span ℝ (L₂ : Set (index K × Fin n → ℝ)) = ⊤)]
    refine Submodule.span_le.2 fun x hx => ?_
    have hx' : x ∈ LinearMap.range (indexInProof_3 K n) := by rw [linearMapEqSubmodule]; exact hx
    obtain ⟨y, rfl⟩ := hx'
    have hmem : (Λ₀.index : ℝ) • indexInProof_3 K n y ∈
        Submodule.span ℝ (L₁ : Set (index K × Fin n → ℝ)) := by
      apply Submodule.subset_span
      refine Submodule.mem_map.2 ⟨Λ₀.index • y, Λ₀.nsmul_index_mem y, ?_⟩
      rw [map_nsmul, Nat.cast_smul_eq_nsmul]
    have h2 := Submodule.smul_mem _ ((Λ₀.index : ℝ)⁻¹) hmem
    rwa [smul_smul, inv_mul_cancel₀ (by exact_mod_cast hidx), one_smul] at h2⟩
  refine ⟨L₁, hd, hz, ?_, ?_⟩
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := Submodule.mem_map.1 hy
    exact ⟨_, algebraMapMembership_22 A a hA x hx, indexEqAlgebraMap K n x⟩
  · have hrel : L₁.toAddSubgroup.relIndex L₂.toAddSubgroup = Λ₀.index := by
      have h2 : L₂.toAddSubgroup = (⊤ : AddSubgroup (Fin n → 𝓞 K)).map
          (indexInProof_3 K n).toAddMonoidHom := by
        rw [hL₂, ← linearMapEqSubmodule]
        ext x
        simp [LinearMap.mem_range]
      rw [h2]
      show (Λ₀.map (indexInProof_3 K n).toAddMonoidHom).relIndex _ = _
      rw [AddSubgroup.relIndex_map_map_of_injective _ _ (injectiveIndex_2 K n),
        AddSubgroup.relIndex_top_right]
    have hcov := ZLattice.covolume_div_covolume_eq_relIndex L₁ L₂ hle
    rw [hrel, div_eq_iff (ZLattice.covolume_pos L₂ volume).ne'] at hcov
    rw [hcov, hL₂, zLatticeEqMatrixIndex, matrixIndexDet]
    have hIndexEqBy_2 : (Λ₀.index : ℝ) ≤ ∏ v ∈ A.T, ∏ i, idealAbsNorm_2 v ^ a v i := by
      have := kerLeIdeal A a hA
      unfold idealAbsNorm_2
      exact_mod_cast this
    have hD : ((2⁻¹ : ℝ) ^ InfinitePlace.nrComplexPlaces K * Real.sqrt |(discr K : ℝ)|) ^ n ≤
        Real.sqrt |(discr K : ℝ)| ^ n := by
      refine pow_le_pow_left₀ (by positivity) ?_ _
      exact mul_le_of_le_one_left (Real.sqrt_nonneg _) (pow_le_one₀ (by norm_num) (by norm_num))
    exact mul_le_mul hIndexEqBy_2 hD (by positivity)
      (prod_nonneg fun v _ => prod_nonneg fun i _ => pow_nonneg (Nat.cast_nonneg _) _)

end stdBasisInProof

end ExplicitBounds.SubspaceTheorem
