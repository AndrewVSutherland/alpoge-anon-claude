import P.NumberFieldAbc.FixedDegreeInequality.ArithmeticFixedDegreeCondition

noncomputable section
namespace Arithmetic.FixedDegree
open NumberField Matrix

namespace NumberFieldMatrixCondition_16

variable {F : Type} [Field F] [NumberField F]

theorem zero_le_one' (w : FinitePlace F) : w (0 : F) ≤ 1 := by
  rw [map_zero]; exact zero_le_one

theorem addLeOne_3 {w : FinitePlace F} {x y : F} (hx : w x ≤ 1) (hy : w y ≤ 1) :
    w (x + y) ≤ 1 :=
  (FinitePlace.add_le w x y).trans (max_le hx hy)

theorem oneBound_218 {w : FinitePlace F} {x : F} (hx : w x ≤ 1) : w (-x) ≤ 1 := by
  rwa [map_neg_eq_map]

end NumberFieldMatrixCondition_16

open NumberFieldMatrixCondition_16 in
theorem carrierAddMem : NumberFieldMatrixCondition_16 := by
  intro F ι _ _ _ _ n M Φ T
  refine ⟨⟨{ carrier := addSubgroupInProof_7 M Φ, add_mem' := ?_, zero_mem' := ?_, neg_mem' := ?_ },
      rfl⟩,
    ⟨{ carrier := defsInProof M Φ T, add_mem' := ?_, zero_mem' := ?_, neg_mem' := ?_ }, rfl⟩⟩
  · intro a b ha hb w l
    rw [mulVec_add, Pi.add_apply]
    exact addLeOne_3 (ha w l) (hb w l)
  · intro w l
    rw [mulVec_zero, Pi.zero_apply]
    exact zero_le_one' w
  · intro a ha w l
    rw [mulVec_neg, Pi.neg_apply]
    exact oneBound_218 (ha w l)
  · rintro a b ⟨haTImpl, hao⟩ ⟨hbT, hbo⟩
    refine ⟨fun w hw l => ?_, fun w hw k => ?_⟩
    · rw [mulVec_add, Pi.add_apply]
      exact addLeOne_3 (haTImpl w hw l) (hbT w hw l)
    · rw [Pi.add_apply]
      exact addLeOne_3 (hao w hw k) (hbo w hw k)
  · refine ⟨fun w _ l => ?_, fun w _ k => ?_⟩
    · rw [mulVec_zero, Pi.zero_apply]
      exact zero_le_one' w
    · exact zero_le_one' w
  · rintro a ⟨haTImpl, hao⟩
    refine ⟨fun w hw l => ?_, fun w hw k => ?_⟩
    · rw [mulVec_neg, Pi.neg_apply]
      exact oneBound_218 (haTImpl w hw l)
    · rw [Pi.neg_apply]
      exact oneBound_218 (hao w hw k)

end Arithmetic.FixedDegree

end

noncomputable section
namespace Arithmetic.FixedDegree
open NumberField Module Matrix
open scoped Classical

namespace NumberFieldMatrixCondition_25

variable {F ι : Type} [Field F] {s : ℕ}

def isLe (j : Fin (s + 1)) (a : Fin j → F) : Fin s → F :=
  fun i => if h : i.val < j.val then a ⟨i.val, h⟩ else 0

theorem castLEIdentity_3 (j : Fin (s + 1)) (a : Fin j → F) (k : Fin j) :
    isLe j a (Fin.castLE j.is_le k) = a k := by
  simp [isLe]

theorem injectiveInProof_104 (j : Fin (s + 1)) :
    Function.Injective (isLe (F := F) j) := by
  intro a b h
  funext k
  rw [← castLEIdentity_3 j a k, ← castLEIdentity_3 j b k, h]

theorem singleCastLE (j : Fin (s + 1)) (k : Fin j) :
    isLe (F := F) j (Pi.single k 1) = Pi.single (Fin.castLE j.is_le k) 1 := by
  funext i
  by_cases h : i.val < j.val
  · simp [isLe, h, Pi.single_apply, Fin.ext_iff]
  · have hNeInProof : i ≠ Fin.castLE j.is_le k := fun e => h (e ▸ k.is_lt)
    simp [isLe, h, hNeInProof]

theorem submatrixIdentity_21 (M : Matrix ι (Fin s) F) (j : Fin (s + 1)) (a : Fin j → F) :
    M.submatrix id (Fin.castLE j.is_le) *ᵥ a = M *ᵥ isLe j a := by
  funext l
  simp only [mulVec, dotProduct, submatrix_apply, id]
  refine Fintype.sum_of_injective (Fin.castLE j.is_le) (Fin.castLE_injective _) _ _ ?_ ?_
  · intro i hi
    have h : ¬ i.val < j.val := fun h => hi ⟨⟨i.val, h⟩, rfl⟩
    simp [isLe, h]
  · intro k
    rw [castLEIdentity_3]

theorem matrixIdentity_688 [NumberField F] [Fintype ι] [DecidableEq ι] (V : Matrix ι (Fin s) F)
    (C : Matrix (Fin s) (Fin s) F)
    (j : Fin (s + 1)) (a : Fin j → F) :
    matrixInProof_306 V C j *ᵥ a = V *ᵥ (C *ᵥ isLe j a) := by
  rw [matrixInProof_306, submatrixIdentity_21, mulVec_mulVec]

theorem matrixEqMul_50 [NumberField F] [Fintype ι] [DecidableEq ι]
    (V : Matrix ι (Fin s) F) (C : Matrix (Fin s) (Fin s) F)
    (P : Matrix ι ι F) (j : Fin (s + 1)) (a : Fin j → F) :
    (P * matrixInProof_306 V C j) *ᵥ a = (P * V) *ᵥ (C *ᵥ isLe j a) := by
  rw [← mulVec_mulVec, matrixIdentity_688, mulVec_mulVec]

section primeAlgebraicNumbers
variable [NumberField F] [Fintype ι] [DecidableEq ι]

theorem matrixIff_30 (V : Matrix ι (Fin s) F) (Φ : FinitePlace F → Matrix ι ι F)
    (C : Matrix (Fin s) (Fin s) F) (j : Fin (s + 1)) (a : Fin j → F) :
    a ∈ addSubgroupInProof_7 (matrixInProof_306 V C j) Φ ↔
      C *ᵥ isLe j a ∈ addSubgroupInProof_7 V Φ := by
  simp only [addSubgroupInProof_7, Set.mem_ofPred_eq, matrixEqMul_50]

theorem matrixIdentity_704 (V : Matrix ι (Fin s) F) (C : Matrix (Fin s) (Fin s) F)
    (j : Fin (s + 1)) (a : Fin j → F) :
    infinitePlaceInProof_2 (matrixInProof_306 V C j) a = infinitePlaceInProof_2 V (C *ᵥ isLe j a) := by
  simp only [infinitePlaceInProof_2, matrixIdentity_688]

end primeAlgebraicNumbers

def toFunMapAdd_10 (C : Matrix (Fin s) (Fin s) F) (j : Fin (s + 1)) :
    (Fin j → F) →ₗ[F] (Fin s → F) where
  toFun a := C *ᵥ isLe j a
  map_add' a b := by
    rw [← mulVec_add]
    congr 1
    funext i
    simp only [isLe, Pi.add_apply]
    split_ifs <;> simp
  map_smul' c a := by
    rw [RingHom.id_apply, ← mulVec_smul]
    congr 1
    funext i
    simp only [isLe, Pi.smul_apply]
    split_ifs <;> simp

theorem isLeIdentity (C : Matrix (Fin s) (Fin s) F) (j : Fin (s + 1)) :
    ⇑(toFunMapAdd_10 C j) = fun a => C *ᵥ isLe j a :=
  rfl

theorem singleEqCastLE (C : Matrix (Fin s) (Fin s) F) (j : Fin (s + 1)) (k : Fin j) :
    C *ᵥ isLe j (Pi.single k 1) = fun i => C i (Fin.castLE j.is_le k) := by
  rw [singleCastLE, mulVec_single_one]
  rfl

theorem castLEIsLe (C : Matrix (Fin s) (Fin s) F) (j : Fin (s + 1)) (k : Fin j) :
    (fun k' i => C i k') '' {k' | k' < Fin.castLE j.is_le k} ⊆
      (fun a => C *ᵥ isLe j a) ''
        ((fun k' => (Pi.single k' 1 : Fin j → F)) '' {k' | k' < k}) := by
  rintro _ ⟨k', hk', rfl⟩
  have hlt : k'.val < k.val := hk'
  refine ⟨Pi.single ⟨k'.val, hlt.trans k.is_lt⟩ 1, ⟨⟨k'.val, hlt.trans k.is_lt⟩, hlt, rfl⟩, ?_⟩
  change C *ᵥ isLe j _ = _
  rw [singleEqCastLE]
  rfl

end NumberFieldMatrixCondition_25

open NumberFieldMatrixCondition_25 in
theorem injectiveMulVecInjectiveOfDetNe : NumberFieldMatrixCondition_25 := by
  intro F ι _ _ _ _ s V Φ S hV C hC j
  have hinj : Function.Injective fun a => C *ᵥ isLe j a :=
    (mulVec_injective_of_det_ne_zero hC.1).comp (injectiveInProof_104 j)
  refine ⟨⟨fun a b h => ?_, hV.2⟩, fun k => ⟨?_, fun a ha hspanImpl => ?_⟩, fun k => ?_⟩
  · rw [matrixIdentity_688, matrixIdentity_688] at h
    exact hinj (hV.1 h)
  · rw [matrixIff_30, singleEqCastLE]
    exact (hC.2 _).1
  · rw [matrixIff_30] at ha
    rw [matrixIdentity_704, matrixIdentity_704, singleEqCastLE]
    refine (hC.2 _).2 _ ha fun hmem => hspanImpl ?_
    have h' := Submodule.span_mono (R := F) (castLEIsLe C j k) hmem
    rw [← isLeIdentity (C := C), Submodule.span_image] at h'
    obtain ⟨b, hb, hba⟩ := h'
    rwa [← hinj hba]
  · rw [matrixIdentity_704, singleEqCastLE]

end Arithmetic.FixedDegree

end

noncomputable section
namespace Arithmetic.FixedDegree
open Matrix

namespace AbsoluteValueMatrixCondition_5

variable {L ι : Type} {n : ℕ}

theorem submatrixIdentity_33 (M : Matrix ι (Fin n) L) (τ : Fin n → ι) (r : Fin n) (l : ι) :
    (M.submatrix τ id).updateRow r (M l) = M.submatrix (Function.update τ r l) id := by
  ext i k
  by_cases h : i = r
  · subst h; simp
  · simp [updateRow_apply, h]

theorem cramerEqSubmatrix [Field L] (M : Matrix ι (Fin n) L) (τ : Fin n → ι) (l : ι)
    (r : Fin n) :
    cramer (M.submatrix τ id)ᵀ (M l) r = (M.submatrix (Function.update τ r l) id).det := by
  rw [cramer_apply, updateCol_transpose, det_transpose, submatrixIdentity_33]

theorem submatrixIdentity_23 [Field L] (M : Matrix ι (Fin n) L) (τ : Fin n → ι)
    (h : (M.submatrix τ id).det ≠ 0)
    (l : ι) (k : Fin n) :
    M l k = ∑ r, (M.submatrix (Function.update τ r l) id).det / (M.submatrix τ id).det *
      M (τ r) k := by
  have key := congrFun (mulVec_cramer (M.submatrix τ id)ᵀ (M l)) k
  rw [det_transpose] at key
  simp only [mulVec, dotProduct, transpose_apply, submatrix_apply, id, Pi.smul_apply,
    smul_eq_mul, cramerEqSubmatrix] at key
  simp_rw [div_mul_eq_mul_div, ← Finset.sum_div]
  rw [eq_div_iff h]
  rw [mul_comm, ← key]
  exact Finset.sum_congr rfl fun r _ => mul_comm _ _

end AbsoluteValueMatrixCondition_5

theorem existsMaxSubmatrix : AbsoluteValueMatrixCondition_5 := by
  intro L ι _ _ _ w n M ⟨τ₀, isSymmInProof_32⟩
  have : Nonempty (Fin n → ι) := ⟨τ₀⟩
  obtain ⟨τ, hτ⟩ := Finite.exists_max fun τ : Fin n → ι => w (M.submatrix τ id).det
  have hdetImpl : (M.submatrix τ id).det ≠ 0 := by
    intro h
    have h₀ := hτ τ₀
    rw [h, map_zero] at h₀
    exact isSymmInProof_32 (w.eq_zero.mp (le_antisymm h₀ (w.nonneg _)))
  refine ⟨τ, hdetImpl, hτ, fun l => ⟨fun r => (M.submatrix (Function.update τ r l) id).det /
    (M.submatrix τ id).det, fun r => ?_, AbsoluteValueMatrixCondition_5.submatrixIdentity_23 M τ hdetImpl l⟩⟩
  rw [map_div₀]
  exact (div_le_one (w.pos hdetImpl)).mpr (hτ _)

end Arithmetic.FixedDegree

end

noncomputable section
namespace Arithmetic.FixedDegree
open NumberField NumberField.mixedEmbedding NumberField.InfinitePlace Matrix
open Arithmetic.Roth.Subspace (mvPolynomialIdeal mixedEmbeddingIdentity)
open scoped Classical

namespace NumberFieldInfinitePlaceCondition_19

variable (F : Type) [Field F] [NumberField F] (n : ℕ)

abbrev InfinitePlaceIsRealCarrier : Type :=
  ({w : InfinitePlace F // IsReal w} → Fin n → ℝ) ×
  ({w : InfinitePlace F // IsComplex w} → Fin n → ℂ)

def indexInProof_5 (x : InfinitePlaceIsRealCarrier F n) : index F × Fin n → ℝ
  | (Sum.inl w, k) => x.1 w k
  | (Sum.inr (w, i), k) => if i = 0 then (x.2 w k).re else (x.2 w k).im

def indexInProof_8 : (index F × Fin n → ℝ) ≃ₗ[ℝ] InfinitePlaceIsRealCarrier F n where
  toFun y := (fun w k => y (Sum.inl w, k), fun w k =>
      ⟨y (Sum.inr (w, 0), k), y (Sum.inr (w, 1), k)⟩)
  map_add' y y' := by
    refine Prod.ext ?_ ?_ <;> funext w k
    · rfl
    · apply Complex.ext <;> simp
  map_smul' c y := by
    refine Prod.ext ?_ ?_ <;> funext w k
    · rfl
    · apply Complex.ext <;> simp
  invFun := indexInProof_5 F n
  left_inv y := by
    funext p
    rcases p with ⟨w | ⟨w, i⟩, k⟩
    · rfl
    · fin_cases i <;> simp [indexInProof_5]
  right_inv x := by
    refine Prod.ext ?_ ?_ <;> funext w k
    · rfl
    · apply Complex.ext <;> simp [indexInProof_5]

variable {F n}

def linearMapProdMap (G : InfinitePlace F → Matrix (Fin n) (Fin n) F) :
    InfinitePlaceIsRealCarrier F n →ₗ[ℝ] InfinitePlaceIsRealCarrier F n :=
  LinearMap.prodMap
    (LinearMap.pi fun w =>
      (Matrix.toLin' ((G w.1).map (embedding_of_isReal w.2))).comp (LinearMap.proj w))
    (LinearMap.pi fun w =>
      ((Matrix.toLin' ((G w.1).map w.1.embedding)).restrictScalars ℝ).comp (LinearMap.proj w))

theorem linearMapEqInfinitePlace (G : InfinitePlace F → Matrix (Fin n) (Fin n) F) :
    LinearMap.det (linearMapProdMap G) =
      (∏ w : {w : InfinitePlace F // IsReal w}, embedding_of_isReal w.2 (G w.1).det) *
        ∏ w : {w : InfinitePlace F // IsComplex w}, Complex.normSq (w.1.embedding (G w.1).det) := by
  rw [linearMapProdMap, LinearMap.det_prodMap, LinearMap.det_pi, LinearMap.det_pi]
  congr 1
  · refine Finset.prod_congr rfl fun w _ => ?_
    rw [LinearMap.det_toLin', RingHom.map_det, RingHom.mapMatrix_apply]
  · refine Finset.prod_congr rfl fun w _ => ?_
    rw [LinearMap.det_restrictScalars, LinearMap.det_toLin', Algebra.norm_complex_apply,
      RingHom.map_det, RingHom.mapMatrix_apply]

def matrixIndex_3 (G : InfinitePlace F → Matrix (Fin n) (Fin n) F) :
    Matrix (index F × Fin n) (index F × Fin n) ℝ :=
  LinearMap.toMatrix' ((indexInProof_8 F n).symm.toLinearMap ∘ₗ linearMapProdMap G ∘ₗ
    (indexInProof_8 F n).toLinearMap)

theorem matrixIndexDet_2 (G : InfinitePlace F → Matrix (Fin n) (Fin n) F) :
    |(matrixIndex_3 G).det| = ∏ w : InfinitePlace F, w (G w).det ^ w.mult := by
  have h := LinearMap.det_conj (linearMapProdMap G) (indexInProof_8 F n).symm
  rw [LinearEquiv.symm_symm] at h
  rw [matrixIndex_3, LinearMap.det_toMatrix', h, linearMapEqInfinitePlace, prod_eq_prod_mul_prod, abs_mul,
    Finset.abs_prod, Finset.abs_prod]
  congr 1
  · refine Finset.prod_congr rfl fun w _ => ?_
    rw [mult_isReal, pow_one, ← norm_embedding_of_isReal w.2, Real.norm_eq_abs]
  · refine Finset.prod_congr rfl fun w _ => ?_
    rw [mult_isComplex, abs_of_nonneg (Complex.normSq_nonneg _), Complex.normSq_eq_norm_sq,
      norm_embedding_eq]

theorem indexEqEmbeddingOfIsReal (z : Fin n → F) :
    indexInProof_8 F n (mvPolynomialIdeal F n z) =
      (fun w k => embedding_of_isReal w.2 (z k), fun w k => w.1.embedding (z k)) := by
  refine Prod.ext ?_ ?_ <;> funext w k
  · simp [indexInProof_8, mixedEmbeddingIdentity, stdBasis_apply_isReal, mixedEmbedding_apply_isReal]
  · apply Complex.ext <;>
      simp [indexInProof_8, mixedEmbeddingIdentity, mixedEmbedding_apply_isComplex]

theorem matrixIndexEqIndex (G : InfinitePlace F → Matrix (Fin n) (Fin n) F)
    (z : Fin n → F) :
    matrixIndex_3 G *ᵥ mvPolynomialIdeal F n z = indexInProof_5 F n
      (fun w r => embedding_of_isReal w.2 ((G w.1 *ᵥ z) r),
        fun w r => w.1.embedding ((G w.1 *ᵥ z) r)) := by
  rw [matrixIndex_3, LinearMap.toMatrix'_mulVec]
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, indexEqEmbeddingOfIsReal]
  change indexInProof_5 F n _ = _
  congr 1
  refine Prod.ext ?_ ?_ <;> funext w r
  · simp [linearMapProdMap, Matrix.toLin'_apply, RingHom.map_mulVec]
    rfl
  · simp [linearMapProdMap, Matrix.toLin'_apply, RingHom.map_mulVec]
    rfl

end NumberFieldInfinitePlaceCondition_19

open NumberFieldInfinitePlaceCondition_19 in
theorem matrixIndexEmbedding : NumberFieldInfinitePlaceCondition_19 := by
  intro F _ _ n G
  refine ⟨matrixIndex_3 G, (matrixIndexDet_2 G).le, fun z w r ρ hρ => ?_⟩
  set s := w.embedding ((G w *ᵥ z) r) with hs
  rw [← norm_embedding_eq w, ← hs]
  by_cases hw : w.IsReal
  · have h := hρ (Sum.inl ⟨w, hw⟩, r).1 rfl
    rw [matrixIndexEqIndex] at h
    simp only [indexInProof_5] at h
    have hn : ‖s‖ = |embedding_of_isReal hw ((G w *ᵥ z) r)| := by
      rw [hs, ← embedding_of_isReal_apply hw, Complex.norm_real, Real.norm_eq_abs]
    have h0 := abs_nonneg (embedding_of_isReal hw ((G w *ᵥ z) r))
    linarith
  · have hcx := not_isReal_iff_isComplex.1 hw
    have h0 := hρ (Sum.inr (⟨w, hcx⟩, 0)) rfl
    have h1 := hρ (Sum.inr (⟨w, hcx⟩, 1)) rfl
    rw [matrixIndexEqIndex] at h0 h1
    simp only [indexInProof_5, ite_true, one_ne_zero, ite_false] at h0 h1
    have hn := Complex.norm_le_abs_re_add_abs_im s
    linarith

end Arithmetic.FixedDegree

end
