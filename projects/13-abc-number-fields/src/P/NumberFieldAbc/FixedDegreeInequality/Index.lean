import P.NumberFieldAbc.FixedDegreeInequality.ArithmeticFixedDegreeCondition

noncomputable section
namespace Arithmetic.FixedDegree
open NumberField NumberField.mixedEmbedding Matrix MeasureTheory
open Arithmetic.Roth.Subspace (mvPolynomialIdeal mixedEmbeddingIdentity)
open scoped Classical Kronecker

namespace NumberFieldAddSubgroupCondition

variable (F : Type) [Field F] [NumberField F] (n : ℕ)

def freeChooseBasisIndex_2 : Module.Free.ChooseBasisIndex ℤ (𝓞 F) ≃ index F :=
  Fintype.equivOfCardEq (by
    rw [← Module.finrank_eq_card_chooseBasisIndex, RingOfIntegers.rank,
      ← NumberField.mixedEmbedding.finrank (K := F),
      Module.finrank_eq_card_basis (mixedEmbedding.stdBasis F)])

def matrixIndex : Matrix (index F) (index F) ℝ :=
  (mixedEmbedding.stdBasis F).toMatrix ((latticeBasis F).reindex (freeChooseBasisIndex_2 F))

theorem matrixIndexDet :
    |(matrixIndex F).det| = (2⁻¹ : ℝ) ^ InfinitePlace.nrComplexPlaces F * Real.sqrt |(discr F : ℝ)| := by
  have h := ZSpan.measure_fundamentalDomain ((latticeBasis F).reindex (freeChooseBasisIndex_2 F))
    volume (mixedEmbedding.stdBasis F)
  rw [ZSpan.fundamentalDomain_reindex, volume_fundamentalDomain_latticeBasis,
    volume_fundamentalDomain_stdBasis, mul_one] at h
  have h2 := congrArg ENNReal.toReal h
  rw [ENNReal.toReal_ofReal (abs_nonneg _)] at h2
  rw [matrixIndex, ← Module.Basis.det_apply, ← h2, ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.toReal_inv, ENNReal.toReal_ofNat, ENNReal.coe_toReal, Real.coe_sqrt, coe_nnnorm,
    Int.norm_eq_abs]

theorem matrixIndexNeZero : (matrixIndex F).det ≠ 0 := by
  intro h
  have h1 := matrixIndexDet F
  rw [h, abs_zero] at h1
  have hD : (0 : ℝ) < |(discr F : ℝ)| :=
    abs_pos.2 (by exact_mod_cast NumberField.discr_ne_zero (K := F))
  have h2 : 0 < (2⁻¹ : ℝ) ^ InfinitePlace.nrComplexPlaces F * Real.sqrt |(discr F : ℝ)| :=
    mul_pos (pow_pos (by norm_num) _) (Real.sqrt_pos.2 hD)
  linarith

def indexInProof_2 (p : index F × Fin n) : index F × Fin n → ℝ :=
  mvPolynomialIdeal F n (Pi.single p.2 (integralBasis F ((freeChooseBasisIndex_2 F).symm p.1)))

theorem matrixEqMatrixIndex :
    Matrix.of (indexInProof_2 F n) = (matrixIndex F)ᵀ ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ) := by
  ext ⟨τ, k⟩ ⟨τ', k'⟩
  simp only [Matrix.of_apply, indexInProof_2, mixedEmbeddingIdentity, Matrix.kroneckerMap_apply,
    Matrix.transpose_apply, Matrix.one_apply, matrixIndex, Module.Basis.toMatrix_apply,
    Module.Basis.reindex_apply, latticeBasis_apply, Pi.single_apply]
  by_cases h : k' = k
  · subst h
    simp
  · simp [h, Ne.symm h]

theorem matrixEqMatrixIndex_2 : (Matrix.of (indexInProof_2 F n)).det = (matrixIndex F).det ^ n := by
  rw [matrixEqMatrixIndex, det_kronecker, det_transpose, det_one, one_pow, mul_one, Fintype.card_fin]

def basisIndex : Module.Basis (index F × Fin n) ℝ (index F × Fin n → ℝ) :=
  (Pi.basisFun ℝ _).map (Matrix.toLinearEquiv' (Matrix.of (indexInProof_2 F n))ᵀ
    (Matrix.invertibleOfIsUnitDet _ (by
      rw [det_transpose, matrixEqMatrixIndex_2]
      exact (pow_ne_zero _ (matrixIndexNeZero F)).isUnit)))

theorem basisIndexEqIndex (p : index F × Fin n) : basisIndex F n p = indexInProof_2 F n p := by
  rw [basisIndex, Module.Basis.map_apply, Pi.basisFun_apply]
  change Matrix.toLin' (Matrix.of (indexInProof_2 F n))ᵀ (Pi.single p 1) = _
  rw [Matrix.toLin'_apply, Matrix.mulVec_single_one]
  simp

theorem zLatticeEqMatrixIndex :
    ZLattice.covolume (Submodule.span ℤ (Set.range (basisIndex F n))) = |(matrixIndex F).det| ^ n := by
  rw [ZLattice.covolume_eq_measure_fundamentalDomain _ volume
    (ZSpan.isAddFundamentalDomain (basisIndex F n) volume), ZSpan.volume_real_fundamentalDomain]
  have h : Matrix.of ⇑(basisIndex F n) = Matrix.of (indexInProof_2 F n) := by
    ext p q
    rw [Matrix.of_apply, Matrix.of_apply, basisIndexEqIndex]
  rw [h, matrixEqMatrixIndex_2, abs_pow]

def indexInProof_3 : (Fin n → 𝓞 F) →ₗ[ℤ] (index F × Fin n → ℝ) :=
  ((mvPolynomialIdeal F n).comp ((algebraMap (𝓞 F) F).toAddMonoidHom.compLeft (Fin n))).toIntLinearMap

theorem indexEqAlgebraMap (y : Fin n → 𝓞 F) :
    indexInProof_3 F n y = mvPolynomialIdeal F n fun k => algebraMap (𝓞 F) F (y k) := rfl

omit [NumberField F] in
theorem singleIdentity_50 (k : Fin n) (x : 𝓞 F) :
    (fun j => algebraMap (𝓞 F) F ((Pi.single k x : Fin n → 𝓞 F) j)) =
      Pi.single k (algebraMap (𝓞 F) F x) := by
  funext j
  by_cases h : j = k
  · subst h; simp
  · simp [h]

theorem linearMapEqSubmodule :
    LinearMap.range (indexInProof_3 F n) = Submodule.span ℤ (Set.range (basisIndex F n)) := by
  apply le_antisymm
  · rintro _ ⟨y, rfl⟩
    let subInProof_39 := Pi.basis fun _ : Fin n => RingOfIntegers.basis F
    rw [← subInProof_39.sum_repr y, map_sum]
    refine Submodule.sum_mem _ fun q _ => ?_
    rw [map_smul]
    refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨(freeChooseBasisIndex_2 F q.2, q.1), ?_⟩)
    rw [basisIndexEqIndex, indexInProof_2, indexEqAlgebraMap, Pi.basis_apply, singleIdentity_50,
      Equiv.symm_apply_apply, integralBasis_apply]
  · rw [Submodule.span_le]
    rintro _ ⟨p, rfl⟩
    refine ⟨Pi.single p.2 (RingOfIntegers.basis F ((freeChooseBasisIndex_2 F).symm p.1)), ?_⟩
    rw [basisIndexEqIndex, indexInProof_2, indexEqAlgebraMap, singleIdentity_50, integralBasis_apply]

theorem injectiveInProof_86 : Function.Injective (mvPolynomialIdeal F n) := by
  refine (injective_iff_map_eq_zero (mvPolynomialIdeal F n)).2 fun z hz => ?_
  funext k
  have hMatrixGt_2 : mixedEmbedding F (z k) = 0 := by
    apply (mixedEmbedding.stdBasis F).repr.injective
    ext τ
    have := congrFun hz (τ, k)
    simpa [mixedEmbeddingIdentity] using this
  simpa using (map_eq_zero_iff _ (mixedEmbedding F).injective).1 hMatrixGt_2

theorem submoduleEqAddSubgroup :
    (Submodule.span ℤ (Set.range (basisIndex F n))).toAddSubgroup =
      (addSubgroupInProof_13 F n).map (mvPolynomialIdeal F n) := by
  rw [← linearMapEqSubmodule]
  ext y
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨fun k => algebraMap (𝓞 F) F (x k), fun k => (x k).isIntegral_coe, rfl⟩
  · rintro ⟨z, hz, rfl⟩
    exact ⟨fun k => ⟨z k, hz k⟩, rfl⟩

end NumberFieldAddSubgroupCondition

open NumberFieldAddSubgroupCondition in
theorem submoduleSpanInProof_12 : NumberFieldAddSubgroupCondition := by
  intro F _ _ n Λ N hN hle hden
  set L₀ := Submodule.span ℤ (Set.range (basisIndex F n)) with hnGe
  set L := (Λ.map (mvPolynomialIdeal F n)).toIntSubmodule with hL
  have hByIdentity_330 : L₀ ≤ L := by
    intro y hy
    have hy' : y ∈ L₀.toAddSubgroup := hy
    rw [hnGe, submoduleEqAddSubgroup] at hy'
    exact AddSubgroup.map_mono hle hy'
  have hmul : ∀ y ∈ L, (N : ℤ) • y ∈ L₀ := by
    rintro _ ⟨z, hz, rfl⟩
    have h : (N : ℤ) • mvPolynomialIdeal F n z ∈ L₀.toAddSubgroup := by
      rw [hnGe, submoduleEqAddSubgroup, ← map_zsmul]
      refine ⟨(N : ℤ) • z, fun k => ?_, rfl⟩
      simpa [Pi.smul_apply, zsmul_eq_mul] using hden z hz k
    exact h
  have : DiscreteTopology L := by
    refine DiscreteTopology.of_continuous_injective
      (f := fun y : L => (⟨(N : ℤ) • (y : index F × Fin n → ℝ), hmul y y.2⟩ : L₀))
      ((continuous_const_smul _).comp continuous_subtype_val |>.subtype_mk _) ?_
    intro y y' h
    have h' : (N : ℤ) • (y : index F × Fin n → ℝ) = (N : ℤ) • (y' : index F × Fin n → ℝ) :=
      congrArg Subtype.val h
    exact Subtype.ext (smul_right_injective _ (by exact_mod_cast hN.ne') h')
  have : IsZLattice ℝ L := ⟨by
    refine eq_top_iff.2 ?_
    rw [← (IsZLattice.span_top : Submodule.span ℝ (L₀ : Set (index F × Fin n → ℝ)) = ⊤)]
    exact Submodule.span_mono hByIdentity_330⟩
  refine ⟨L, inferInstance, inferInstance, ?_, ?_⟩
  · rintro _ ⟨z, hz, rfl⟩
    exact ⟨z, hz, rfl⟩
  · have hrel : L₀.toAddSubgroup.relIndex L.toAddSubgroup =
        ((addSubgroupInProof_13 F n).addSubgroupOf Λ).index := by
      rw [submoduleEqAddSubgroup]
      exact AddSubgroup.relIndex_map_map_of_injective _ _ (injectiveInProof_86 F n)
    have hcov := ZLattice.covolume_div_covolume_eq_relIndex L₀ L hByIdentity_330
    rw [hrel, div_eq_iff (ZLattice.covolume_pos L volume).ne'] at hcov
    rw [mul_comm, ← hcov, zLatticeEqMatrixIndex, matrixIndexDet]
    refine pow_le_pow_left₀ (by positivity) ?_ _
    exact mul_le_of_le_one_left (Real.sqrt_nonneg _) (pow_le_one₀ (by norm_num) (by norm_num))

end Arithmetic.FixedDegree

end

noncomputable section
namespace Arithmetic.FixedDegree
open NumberField Matrix

namespace NumberFieldMatrixCondition_7

variable {F : Type} [Field F] [NumberField F]

theorem oneBound_12 (w : FinitePlace F) {u : F} (hu : IsIntegral ℤ u) : w u ≤ 1 := by
  rw [← FinitePlace.norm_embedding_eq]
  exact FinitePlace.norm_le_one F (FinitePlace.maximalIdeal w) (⟨u, hu⟩ : 𝓞 F)

theorem isIntegralInProof_20 {u : F} (hu : ∀ w : FinitePlace F, w u ≤ 1) :
    IsIntegral ℤ u := by
  obtain ⟨a, rfl⟩ := IsDedekindDomain.HeightOneSpectrum.mem_integers_of_valuation_le_one F u
    fun v => by
      have h := hu (FinitePlace.mk v)
      rw [FinitePlace.mk_apply, FinitePlace.norm_embedding', NNReal.coe_le_one] at h
      exact (WithZeroMulInt.toNNReal_le_one_iff
        (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal v)).1 h
  exact RingOfIntegers.isIntegral_coe a

theorem submoduleLeOne (w : FinitePlace F) (n : ℕ) : w (n : F) ≤ 1 := by
  simpa using oneBound_12 w (isIntegral_algebraMap (R := ℤ) (A := F) (x := (n : ℤ)))

theorem sumLeOne {κ : Type} (w : FinitePlace F) (t : Finset κ) (f : κ → F)
    (hf : ∀ j ∈ t, w (f j) ≤ 1) : w (∑ j ∈ t, f j) ≤ 1 := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert j t hj ih =>
    rw [Finset.sum_insert hj]
    refine (FinitePlace.add_le w _ _).trans (max_le (hf j (Finset.mem_insert_self j t)) ?_)
    exact ih fun i hi => hf i (Finset.mem_insert_of_mem hi)

theorem isIntegralPos_2 (t : Finset F) :
    ∃ N : ℕ, 0 < N ∧ ∀ x ∈ t, IsIntegral ℤ ((N : F) * x) := by
  obtain ⟨y, hy, h⟩ := exists_integral_multiples ℤ ℚ t
  refine ⟨y.natAbs, Int.natAbs_pos.2 hy, fun x hx => ?_⟩
  have hyx : IsIntegral ℤ ((y : F) * x) := by simpa [zsmul_eq_mul] using h x hx
  rcases Int.natAbs_eq y with e | e
  · rw [e] at hyx
    simpa using hyx
  · rw [e] at hyx
    simpa using hyx.neg

omit [NumberField F] in
theorem aIdentity_18 {ι : Type} [Fintype ι] [DecidableEq ι] {s : ℕ} (V : Matrix ι (Fin s) F)
    (hV : Function.Injective V.mulVec) : ∃ U : Matrix (Fin s) ι F, ∀ a, U *ᵥ (V *ᵥ a) = a := by
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective (Matrix.toLin' V)
    (LinearMap.ker_eq_bot.2 fun x y h => hV (by simpa [Matrix.toLin'_apply] using h))
  refine ⟨LinearMap.toMatrix' g, fun a => ?_⟩
  rw [← Matrix.toLin'_apply, Matrix.toLin'_toMatrix']
  simpa [Matrix.toLin'_apply] using LinearMap.congr_fun hg a

theorem mulLeOne_11 {ι : Type} [Fintype ι] [DecidableEq ι] {s : ℕ}
    {V : Matrix ι (Fin s) F} {Φ : FinitePlace F → Matrix ι ι F} {S : Finset (FinitePlace F)}
    (hst : InjectiveMulVecCondition V Φ S) {N : ℕ} (hN : ∀ w ∈ S, ∀ i j, IsIntegral ℤ ((N : F) * (Φ w)⁻¹ i j))
    {a : Fin s → F} (ha : a ∈ addSubgroupInProof_7 V Φ) (w : FinitePlace F) (l : ι) :
    w ((N : F) * (V *ᵥ a) l) ≤ 1 := by
  have ha' : ∀ (w : FinitePlace F) l, w (((Φ w * V) *ᵥ a) l) ≤ 1 := ha
  obtain ⟨hdetImpl, -, hS⟩ := hst.2 w
  by_cases hw : w ∈ S
  · have e : V *ᵥ a = (Φ w)⁻¹ *ᵥ ((Φ w * V) *ᵥ a) := by
      rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc,
        Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hdetImpl), Matrix.one_mul]
    have hb : ∀ j, w (((Φ w * V) *ᵥ a) j) ≤ 1 := ha' w
    rw [e]
    generalize (Φ w * V) *ᵥ a = b at hb ⊢
    simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
    refine sumLeOne w _ _ fun j _ => ?_
    rw [← mul_assoc, map_mul]
    simpa using mul_le_mul (oneBound_12 w (hN w hw l j)) (hb j) (apply_nonneg w _)
      zero_le_one
  · have h1 := ha' w l
    rw [hS hw, Matrix.one_mul] at h1
    rw [map_mul]
    simpa using mul_le_mul (submoduleLeOne w N) h1 (apply_nonneg w _) zero_le_one

end NumberFieldMatrixCondition_7

open NumberFieldMatrixCondition_7 in
theorem aIdentityInlInr : NumberFieldMatrixCondition_7 := by
  intro F ι _ _ _ _ s V Φ S hst
  classical
  obtain ⟨U, hU⟩ := aIdentity_18 V hst.1
  obtain ⟨N, inlInr, hN⟩ := isIntegralPos_2
    (Finset.univ.image (fun p : Fin s × ι => U p.1 p.2) ∪
      S.biUnion fun w => Finset.univ.image fun p : ι × ι => (Φ w)⁻¹ p.1 p.2)
  refine ⟨N * N, Nat.mul_pos inlInr inlInr, fun a ha k => ?_⟩
  have hVa : ∀ l, IsIntegral ℤ ((N : F) * (V *ᵥ a) l) := fun l =>
    isIntegralInProof_20 fun w => mulLeOne_11 hst
      (fun w hw i j => hN _ (Finset.mem_union_right _ (Finset.mem_biUnion.2
        ⟨w, hw, Finset.mem_image.2 ⟨(i, j), Finset.mem_univ _, rfl⟩⟩))) ha w l
  have hUkImpl : ∀ l, IsIntegral ℤ ((N : F) * U k l) := fun l =>
    hN _ (Finset.mem_union_left _ (Finset.mem_image.2 ⟨(k, l), Finset.mem_univ _, rfl⟩))
  have e : ((N * N : ℕ) : F) * a k = ∑ l, ((N : F) * U k l) * ((N : F) * (V *ᵥ a) l) := by
    conv_lhs => rw [← hU a]
    generalize V *ᵥ a = b
    simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, Nat.cast_mul]
    exact Finset.sum_congr rfl fun l _ => by ring
  rw [e]
  exact IsIntegral.sum _ fun l _ => (hUkImpl l).mul (hVa l)

end Arithmetic.FixedDegree

end

namespace Arithmetic.FixedDegree
open NumberField Module

private lemma logNonneg (F : Type) [Field F] [NumberField F] :
    0 ≤ Real.log |(NumberField.discr F : ℝ)| := by
  apply Real.log_nonneg
  have h : (1 : ℤ) ≤ |NumberField.discr F| := Int.one_le_abs (NumberField.discr_ne_zero F)
  rw [← Int.cast_abs]
  exact_mod_cast h

private lemma logLePow_4 {n : ℕ} (hn : 0 < n) :
    Real.log (2 * n * n * 2 ^ n) ≤ 2 * n + 1 := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h2 : Real.log 2 < 1 := by have := Real.log_two_lt_d9; norm_num at this ⊢; linarith
  have h2' : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hLogLeAdd_2 : Real.log n ≤ n / 2 - 1 + Real.log 2 := by
    have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < n / 2 by positivity)
    rw [Real.log_div hn'.ne' (by norm_num)] at h
    linarith
  have hexpImpl : Real.log (2 * n * n * 2 ^ n) =
      Real.log 2 + Real.log n + Real.log n + n * Real.log 2 := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) hn'.ne',
      Real.log_mul (by norm_num) hn'.ne', Real.log_pow]
  rw [hexpImpl]
  nlinarith

theorem finrankLogDiscr : NumberFieldLogCondition_18 := by
  intro F _ _ n m hn hnm
  set d : ℝ := ((finrank ℚ F : ℕ) : ℝ) with hSubEqD
  set logDiscr : ℝ := Real.log |(NumberField.discr F : ℝ)| with hOneLeLogDiscr
  have hd : (1 : ℝ) ≤ d := by
    have : 0 < finrank ℚ F := finrank_pos
    rw [hSubEqD]; exact_mod_cast this
  have hLogEqBy : 0 ≤ Real.log d := Real.log_nonneg hd
  have hD : 0 ≤ logDiscr := logNonneg F
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hnm' : (n : ℝ) ≤ m := by exact_mod_cast hnm
  have prodMulDistribHprod := logLePow_4 hn
  have hK : (n : ℝ) * Real.log (2 * n * n * 2 ^ n) ≤ 2 * ((m : ℝ) + 1) ^ 2 := by
    have : (n : ℝ) * Real.log (2 * n * n * 2 ^ n) ≤ n * (2 * n + 1) :=
      mul_le_mul_of_nonneg_left prodMulDistribHprod (by linarith)
    nlinarith
  have hA : (n : ℝ) / 2 * logDiscr ≤ 2 * ((m : ℝ) + 1) ^ 2 * logDiscr :=
    mul_le_mul_of_nonneg_right (by nlinarith) hD
  have hB : d * ((n : ℝ) * Real.log (2 * n * n * 2 ^ n)) ≤ d * (2 * ((m : ℝ) + 1) ^ 2) :=
    mul_le_mul_of_nonneg_left hK (by linarith)
  have hC : 0 ≤ 2 * ((m : ℝ) + 1) ^ 2 * (d * Real.log d) := by positivity
  have hrhs : d * (2 * ((m : ℝ) + 1) ^ 2 * Arithmetic.AllDegreesForm.cfInProof_2 F) =
      d * (2 * ((m : ℝ) + 1) ^ 2) + 2 * ((m : ℝ) + 1) ^ 2 * (d * Real.log d) +
        2 * ((m : ℝ) + 1) ^ 2 * logDiscr := by
    simp only [Arithmetic.AllDegreesForm.cfInProof_2, Arithmetic.AllDegreesForm.cfInProof]
    rw [← hSubEqD, ← hOneLeLogDiscr]
    field_simp
  rw [hrhs]
  linarith

end Arithmetic.FixedDegree

noncomputable section
namespace Arithmetic.FixedDegree
open NumberField Module Matrix
open scoped Classical

namespace ArithmeticFixedDegreeCondition_35

variable {F ι : Type} [Field F] [NumberField F] [Fintype ι] {n : ℕ}

theorem mulLeOne_9 {M : Matrix ι (Fin n) F} {Φ : FinitePlace F → Matrix ι ι F}
    (hunit : ∀ k, Pi.single k 1 ∈ addSubgroupInProof_7 M Φ) (w : FinitePlace F) (i : ι)
    (l : Fin n) : w ((Φ w * M) i l) ≤ 1 := by
  have h := hunit l w i
  simpa [mulVec_single_one] using h

variable [DecidableEq ι]

omit [NumberField F] in
theorem addSubgroupNeZero {G G' : AddSubgroup (Fin n → F)} (hle : G' ≤ G)
    (hNeInProof : ((addSubgroupInProof_13 F n).addSubgroupOf G).index ≠ 0) :
    ((addSubgroupInProof_13 F n).addSubgroupOf G').index ≠ 0 :=
  fun h => hNeInProof (AddSubgroup.relIndex_eq_zero_of_le_right hle h)

theorem defsIdentity (addSubgroupOfInProof_3 : NumberFieldMatrixCondition_16) (hfin : NumberFieldMatrixCondition_18)
    (hsingle : NumberFieldMatrixCondition_17) (addSubgroupOfInProof_4 : NumberFieldMatrixCondition_20) {M : Matrix ι (Fin n) F}
    {Φ : FinitePlace F → Matrix ι ι F} {S : Finset (FinitePlace F)} (hst : InjectiveMulVecCondition M Φ S)
    (hunit : ∀ k, Pi.single k 1 ∈ addSubgroupInProof_7 M Φ) (G : AddSubgroup (Fin n → F))
    (hG : (G : Set (Fin n → F)) = addSubgroupInProof_7 M Φ) (o : FinitePlace F → ℝ) :
    ∀ T : Finset (FinitePlace F),
      (∀ w ∈ T, ∀ τ : Fin n → ι, w ((Φ w * M).submatrix τ id).det ≤ Real.exp (o w)) →
      ∀ G' : AddSubgroup (Fin n → F), (G' : Set (Fin n → F)) = defsInProof M Φ T →
        Real.exp (-∑ w ∈ T, o w) ≤ ((addSubgroupInProof_13 F n).addSubgroupOf G').index := by
  intro T
  induction T using Finset.induction_on with
  | empty =>
    intro _ G' hG'
    obtain ⟨_, hle', hNeInProof⟩ := hfin F ι n M Φ S ∅ G G' hst hunit hG hG'
    have h1 : (1 : ℝ) ≤ ((addSubgroupInProof_13 F n).addSubgroupOf G').index := by
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr (addSubgroupNeZero hle' hNeInProof)
    simpa using h1
  | insert w T hw ih =>
    intro ho G₃ hOneBound_47
    obtain ⟨G₁, hG₁⟩ := (addSubgroupOfInProof_3 F ι n M Φ T).2
    obtain ⟨G₂, hG₂⟩ := (addSubgroupOfInProof_3 F ι n M Φ {w}).2
    have h₁ := ih (fun v hvImpl => ho v (Finset.mem_insert_of_mem hvImpl)) G₁ hG₁
    have h₂ := hsingle F ι n M Φ G₂ w (o w) hG₂ hst.1 (hst.2 w).1 (mulLeOne_9 hunit w)
      (ho w (Finset.mem_insert_self w T))
    obtain ⟨_, hle', hNeInProof⟩ := hfin F ι n M Φ S (insert w T) G G₃ hst hunit hG hOneBound_47
    have h₃ := addSubgroupOfInProof_4 F ι n M Φ T w G₁ G₂ G₃ hw (fun v _ => mulLeOne_9 hunit v) hG₁ hG₂
      hOneBound_47 (addSubgroupNeZero hle' hNeInProof)
    have h₃' : (((addSubgroupInProof_13 F n).addSubgroupOf G₁).index : ℝ) *
        ((addSubgroupInProof_13 F n).addSubgroupOf G₂).index ≤ ((addSubgroupInProof_13 F n).addSubgroupOf G₃).index := by
      exact_mod_cast h₃
    rw [Finset.sum_insert hw, neg_add, Real.exp_add, mul_comm]
    exact (mul_le_mul h₁ h₂ (Real.exp_pos _).le (Nat.cast_nonneg _)).trans h₃'

end ArithmeticFixedDegreeCondition_35

open ArithmeticFixedDegreeCondition_35 in
theorem hsingleHunit : ArithmeticFixedDegreeCondition_35 := by
  intro hden addSubgroupOfInProof_3 hfin hsingle addSubgroupOfInProof_4 hcov F ι _ _ _ _ n M Φ S hst hunit T o ho
  obtain ⟨⟨G, hG⟩, G', hG'⟩ := addSubgroupOfInProof_3 F ι n M Φ T
  obtain ⟨N, hN, hENNRealEqBy_2⟩ := hden F ι n M Φ S hst
  obtain ⟨hint, hle', hNeInProof⟩ := hfin F ι n M Φ S T G G' hst hunit hG hG'
  obtain ⟨L, hdisc, submoduleSpanInProof_52, hmem, hvol⟩ := hcov F n G N hN (hint.trans hle')
    (fun a ha k => hENNRealEqBy_2 a (hG ▸ ha) k)
  refine ⟨L, hdisc, submoduleSpanInProof_52, fun y hy => ?_, ?_⟩
  · obtain ⟨z, hz, rfl⟩ := hmem y hy
    exact ⟨z, hG ▸ hz, rfl⟩
  · have hloc := defsIdentity addSubgroupOfInProof_3 hfin hsingle addSubgroupOfInProof_4 hst hunit G hG o T ho G' hG'
    have hmono : (((addSubgroupInProof_13 F n).addSubgroupOf G').index : ℝ) ≤
        ((addSubgroupInProof_13 F n).addSubgroupOf G).index := by
      exact_mod_cast AddSubgroup.relIndex_le_of_le_right hle' hNeInProof
    have hpos := ZLattice.covolume_pos L
    have hs := Real.exp_pos (∑ w ∈ T, o w)
    have key : ZLattice.covolume L * Real.exp (-∑ w ∈ T, o w) ≤
        Real.sqrt |(NumberField.discr F : ℝ)| ^ n :=
      (mul_le_mul_of_nonneg_left (hloc.trans hmono) hpos.le).trans hvol
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ hs] at key
    exact key

end Arithmetic.FixedDegree

end
