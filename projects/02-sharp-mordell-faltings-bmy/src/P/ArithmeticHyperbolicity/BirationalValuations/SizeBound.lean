import P.ArithmeticHyperbolicity.BirationalValuations.UnivMembership
import P.ArithmeticHyperbolicity.BirationalValuations.ExistsCommutingDualDerivations
import P.ArithmeticHyperbolicity.BirationalValuations.AlgebraMapDistinct
import P.ArithmeticHyperbolicity.BirationalValuations.KaehlerDifferentialMemSubmodule
import P.ArithmeticHyperbolicity.BirationalValuations.ExistsSubmoduleSpanInduction
import P.ArithmeticHyperbolicity.BirationalValuations.ExistsIsStrictPullbackOfPullbackCover

namespace Arithmetic.BombieriLang.ZeroLtIffInvLeOneTheory

open Matrix

noncomputable def sizeBound {k K L : Type} [Field k] [Field K] [Field L] [Algebra k K] [Algebra k L] [Algebra K L]
    [IsScalarTower k K L] (φ : L →ₗ[K] K) (δ : Derivation k L L) : Derivation k K K :=
  Derivation.mk' ((φ.restrictScalars k) ∘ₗ (δ : L →ₗ[k] L) ∘ₗ (IsScalarTower.toAlgHom k K L).toLinearMap)
    fun x y => by
      simp only [LinearMap.coe_comp, Function.comp_apply, AlgHom.toLinearMap_apply,
        IsScalarTower.coe_toAlgHom', map_mul, Derivation.leibniz, LinearMap.coe_restrictScalars,
        Derivation.coeFn_coe, smul_eq_mul]
      rw [← Algebra.smul_def, ← Algebra.smul_def, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]

theorem sizeBoundEqAlgebraMap {k K L : Type} [Field k] [Field K] [Field L] [Algebra k K] [Algebra k L] [Algebra K L]
    [IsScalarTower k K L] (φ : L →ₗ[K] K) (δ : Derivation k L L) (x : K) :
    sizeBound φ δ x = φ (δ (algebraMap K L x)) := rfl

theorem iocIdentity_5 {k F : Type} [Field k] [Field F] [Algebra k F] {p : ℕ} (σ : Fin p → F)
    (D₀ : Fin p → Derivation k F F) (hFactorialIdentity : ∀ a b, D₀ a (σ b) = if a = b then 1 else 0) {y : F}
    (hy : KaehlerDifferential.D k F y ∈ Submodule.span F (Set.range fun a => KaehlerDifferential.D k F (σ a))) :
    KaehlerDifferential.D k F y = ∑ a, D₀ a y • KaehlerDifferential.D k F (σ a) := by
  obtain ⟨w, hw⟩ := (Submodule.mem_span_range_iff_exists_fun F).mp hy
  have hwa : ∀ b, D₀ b y = w b := by
    intro b
    have := congrArg (D₀ b).liftKaehlerDifferential hw
    simp only [map_sum, map_smul, Derivation.liftKaehlerDifferential_comp_D, hFactorialIdentity, smul_eq_mul, mul_ite,
      mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true] at this
    exact this.symm
  rw [← hw]
  exact Finset.sum_congr rfl fun a _ => by rw [hwa]

private theorem compDerIdentity {k L : Type} [Field k] [Field L] [Algebra k L]
    (f : Ω[L⁄k] →ₗ[L] L) (δ : Derivation k L Ω[L⁄k]) (x : L) : f.compDer δ x = f (δ x) := rfl

theorem valuationStrictBound_12 (hR : CharZeroIsAlgClosedCondition_16) {k K L : Type} [Field k] [CharZero k] [Field K] [Algebra k K]
    [Field L] [IsAlgClosed L] [Algebra K L] [Algebra k L] [IsScalarTower k K L]
    (O : ValuationSubring K) (E : IntermediateField k K) {p : ℕ} (τ : Fin p → E) (T : Finset K)
    (hk : ∀ a : k, algebraMap k K a ∈ O) (hτ : IsTranscendenceBasis k τ) :
    ∃ (u : Fin p → K) (D : Fin p → Derivation k K K), (∀ i, u i ∈ E) ∧
      (∀ a i, D a (τ i) = if a = i then 1 else 0) ∧ matrixDependent D u ≠ 0 ∧ ∀ z : Fin p → K, (∀ i, z i ∈ T) →
        O.valuation (matrixDependent D z) ≤ O.valuation (matrixDependent D u) ∧ ((∃ i, O.valuation (u i) ≠ 1) →
          (∀ i, O.valuation (z i) = 1) → O.valuation (matrixDependent D z) < O.valuation (matrixDependent D u)) := by
  classical
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap k L).injective
  set ι := algebraMap K L with hι
  obtain ⟨valuationSubringInProof_118, hOL⟩ := algebraMapDistinct (L := L) O
  have hKStrictBound : ∀ a : k, algebraMap k L a ∈ valuationSubringInProof_118 := fun a => by
    rw [IsScalarTower.algebraMap_apply k K L]; exact (hOL _).mpr (hk a)
  have hQ : ∀ q : ℚ, (q : L) ∈ valuationSubringInProof_118 := fun q => by simpa using hKStrictBound (q : k)
  have hCoeffMembership : ∀ q : ℚ, (q : K) ∈ O := fun q => by simpa using hk (q : k)
  have key : ∀ {F : Type} [Field F] (A : ValuationSubring F) (y : F), y ≠ 0 → (A.valuation y < 1 ↔ y⁻¹ ∉ A) := by
    intro F _ A y hy
    rw [← A.valuation_le_one_iff, map_inv₀, inv_le_one₀ (zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr hy)),
      not_le]
  have hMapNeZeroDistinct_6 : ∀ x : K, x ≠ 0 → ι x ≠ 0 := fun x hx => (map_ne_zero ι).mpr hx
  have hvlt : ∀ x : K, valuationSubringInProof_118.valuation (ι x) < 1 ↔ O.valuation x < 1 := by
    intro x
    by_cases hx : x = 0
    · simp [hx]
    · rw [key valuationSubringInProof_118 _ (hMapNeZeroDistinct_6 x hx), key O _ hx, ← map_inv₀, hOL]
  have hv1 : ∀ x : K, valuationSubringInProof_118.valuation (ι x) = 1 ↔ O.valuation x = 1 := by
    intro x
    rw [eq_iff_le_not_lt, eq_iff_le_not_lt, valuationSubringInProof_118.valuation_le_one_iff, O.valuation_le_one_iff, hOL, hvlt]
  have logHeightLeNum : ∀ q : ℚ, q ≠ 0 → valuationSubringInProof_118.valuation (q : L) = 1 := by
    intro q hq
    refine le_antisymm ((valuationSubringInProof_118.valuation_le_one_iff _).mpr (hQ q)) (not_lt.mp fun h => ?_)
    rw [key valuationSubringInProof_118 _ (by exact_mod_cast hq)] at h
    exact h (by simpa using hQ q⁻¹)
  obtain ⟨l, hl, u0, hValuationCondition_3, hValuationCondition_5, hAlgebraMapNeZero⟩ : ∃ l : L → ℚ, ValuationCondition_16 valuationSubringInProof_118 l ∧ ∃ u0 : K, u0 ∈ E ∧ u0 ≠ 0 ∧
      ((∃ y ∈ E, y ≠ 0 ∧ O.valuation y ≠ 1) → l (ι u0) ≠ 0) := by
    by_cases h : ∃ y ∈ E, y ≠ 0 ∧ O.valuation y ≠ 1
    · obtain ⟨y, isAlgebraicInProof_148, hy0, hy1⟩ := h
      obtain ⟨l, hl, hLogBound_51⟩ := valuationDistinct_5 valuationSubringInProof_118 (hMapNeZeroDistinct_6 y hy0) (by rwa [Ne, hv1])
      exact ⟨l, hl, y, isAlgebraicInProof_148, hy0, fun _ => hLogBound_51⟩
    · exact ⟨fun _ => 0, ⟨fun _ _ _ _ => by simp, fun _ _ => rfl⟩, 1, E.one_mem, one_ne_zero,
        fun h' => absurd h' h⟩
  set mvPolynomialInProof_1027 : Fin p → L := fun a => ι (τ a : K) with hIntermediateFieldIdentity_4
  have hAlgebraicIndependentIdentity_21 : AlgebraicIndependent k mvPolynomialInProof_1027 :=
    hτ.1.map' (f := (IsScalarTower.toAlgHom k K L).comp E.val) ((algebraMap K L).injective.comp Subtype.val_injective)
  obtain ⟨idealInProof_7, hDL⟩ := exists_commuting_dual_derivations mvPolynomialInProof_1027 hAlgebraicIndependentIdentity_21
  set IdealIsAdicCompleteCondition : IntermediateField k L := E.map (IsScalarTower.toAlgHom k K L) with liminfInProof
  have hEqIffLeNotLt_3 : ∀ y, y ∈ IdealIsAdicCompleteCondition ↔ ∃ x ∈ E, ι x = y := fun y => by simp [liminfInProof, hι]
  set g : L → Fin p → L := fun y a => idealInProof_7 a y / y with hg
  have hexpImpl : ∀ y ∈ IdealIsAdicCompleteCondition, coeffIdentity_2 k y = ∑ a, g y a • KaehlerDifferential.D k L (mvPolynomialInProof_1027 a) := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := (hEqIffLeNotLt_3 y).mp hy
    rw [coeffIdentity_2, iocIdentity_5 mvPolynomialInProof_1027 idealInProof_7 hDL (kaehlerDifferentialMemSubmodule E τ hτ hx), Finset.smul_sum]
    exact Finset.sum_congr rfl fun a _ => by simp only [smul_smul, hg, hι, div_eq_inv_mul]
  obtain ⟨r, hr1, hr2Impl⟩ := hR k L valuationSubringInProof_118 l IdealIsAdicCompleteCondition (T.image ι) hKStrictBound hl
  have hr0 : ∀ c, r (0, c) = (0, c) := fun c => by simpa using hr1 1 IdealIsAdicCompleteCondition.one_mem c
  set ExpCondition_3 := T.filter (· ≠ 0) with submoduleMatrix_216
  obtain ⟨ContainsSpecialLinearPtsCondition, hY0Impl, hEqIffLeNotLt_5⟩ := existsSubmoduleSpanInduction valuationSubringInProof_118 l IdealIsAdicCompleteCondition
    (ExpCondition_3.image fun z => r (coeffIdentity_2 k (ι z), (l (ι z) : L))) (by
      simp only [Finset.mem_image, submoduleMatrix_216, Finset.mem_filter]
      rintro _ ⟨z, ⟨hzT, hz0Impl⟩, rfl⟩
      exact hr2Impl _ (Finset.mem_image_of_mem _ hzT) (hMapNeZeroDistinct_6 z hz0Impl))
  set Y : Finset L := ContainsSpecialLinearPtsCondition ∪ Finset.univ.image mvPolynomialInProof_1027 ∪ {ι u0} with hY
  have hYE : ∀ y ∈ Y, y ∈ IdealIsAdicCompleteCondition ∧ y ≠ 0 := by
    intro y hy
    simp only [hY, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton] at hy
    rcases hy with (hy | ⟨a, rfl⟩) | rfl
    · exact hY0Impl hy
    · exact ⟨(hEqIffLeNotLt_3 _).mpr ⟨_, (τ a).2, rfl⟩, hAlgebraicIndependentIdentity_21.ne_zero a⟩
    · exact ⟨(hEqIffLeNotLt_3 _).mpr ⟨_, hValuationCondition_3, rfl⟩, hMapNeZeroDistinct_6 _ hValuationCondition_5⟩
  have hMatrixDistinct_4 : (Matrix.of fun a i => g (mvPolynomialInProof_1027 i) a).det ≠ 0 := by
    have : (Matrix.of fun a i => g (mvPolynomialInProof_1027 i) a) = Matrix.diagonal fun i => (mvPolynomialInProof_1027 i)⁻¹ := by
      ext a i
      simp only [hg, of_apply, hDL, diagonal_apply]
      split_ifs with h
      · subst h; simp [div_eq_inv_mul]
      · simp
    rw [this, det_diagonal]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => inv_ne_zero (hAlgebraicIndependentIdentity_21.ne_zero i)
  obtain ⟨affineInProof, hSumIdentity_94, hDetEqMatrix, hcrImpl⟩ := sumIdentity_355 valuationSubringInProof_118 Y g
    ⟨mvPolynomialInProof_1027, fun i => by simp [hY], hMatrixDistinct_4⟩
  choose! e he hgeImpl using hcrImpl
  set G : Matrix (Fin p) (Fin p) L := Matrix.of fun a i => g (affineInProof i) a with hG
  have liftInProof_38 : G⁻¹ * G = 1 := Matrix.nonsing_inv_mul G (isUnit_iff_ne_zero.mpr hDetEqMatrix)
  set κ : Fin p → (Ω[L⁄k] →ₗ[L] L) := fun i => ∑ a, G⁻¹ i a • (idealInProof_7 a).liftKaehlerDifferential with hκ
  have lamInProof_90 : ∀ i y, κ i (coeffIdentity_2 k y) = ∑ a, G⁻¹ i a * g y a := by
    intro i y
    simp only [hκ, LinearMap.sum_apply, LinearMap.smul_apply, coeffIdentity_2, map_smul,
      Derivation.liftKaehlerDifferential_comp_D, smul_eq_mul, hg, div_eq_inv_mul]
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => by ring
  have hCoeffIdentityIdentity_3 : ∀ i j, κ i (coeffIdentity_2 k (affineInProof j)) = if i = j then 1 else 0 := by
    intro i j
    rw [lamInProof_90]
    have := congrFun (congrFun liftInProof_38 i) j
    simpa [Matrix.mul_apply, hG, Matrix.one_apply] using this
  have hCoeffIdentityIdentity_7 : ∀ y ∈ Y, ∀ i, κ i (coeffIdentity_2 k y) = e y i := by
    intro y hy i
    rw [lamInProof_90, hgeImpl y hy]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    have h1 : ∀ j, ∑ a, G⁻¹ i a * (e y j * g (affineInProof j) a) = e y j * (G⁻¹ * G) i j := by
      intro j
      rw [Matrix.mul_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ => by simp only [hG, of_apply]; ring
    simp only [h1, liftInProof_38, Matrix.one_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
      ite_true]
  have hrel : ∀ y ∈ Y, coeffIdentity_2 k y = ∑ i, e y i • coeffIdentity_2 k (affineInProof i) := by
    intro y hy
    have hu : ∀ i, coeffIdentity_2 k (affineInProof i) = ∑ a, g (affineInProof i) a • KaehlerDifferential.D k L (mvPolynomialInProof_1027 a) :=
      fun i => hexpImpl _ (hYE _ (hSumIdentity_94 i)).1
    rw [hexpImpl y (hYE y hy).1]
    simp_rw [hu, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_smul]
    congr 1
    have := congrFun (hgeImpl y hy) a
    simpa [Finset.sum_apply, mul_comm] using this
  have hV : ∀ y ∈ Y, valuationSubringInProof_118.valuation (∑ i, e y i * (l (affineInProof i) : L) - l y) < 1 := by
    intro y hy
    have := valuationLtOne_55 hR valuationSubringInProof_118 l hKStrictBound hl (ι := Option (Fin p)) (fun o => o.elim y affineInProof)
      (fun o => by cases o <;> simp [(hYE _ hy).2, (hYE _ (hSumIdentity_94 _)).2])
      (fun o => o.elim (-1) (e y)) (fun o => by cases o <;> simp [he y hy, valuationSubringInProof_118.neg_mem _ valuationSubringInProof_118.one_mem])
      (by simp [Fintype.sum_option, hrel y hy])
    simpa [Fintype.sum_option, sub_eq_neg_add] using this
  have hEqIffLeNotLt_2 : ι u0 ∈ Y := by simp [hY]
  set s : L := (((l (ι u0))⁻¹ : ℚ) : L) with hs
  set ℓ : Fin p → (Ω[L⁄k] →ₗ[L] L) := fun i =>
    κ i ∘ₗ (LinearMap.fst L _ L ∘ₗ r ∘ₗ LinearMap.inl L _ L) -
      (s * κ i (coeffIdentity_2 k (ι u0))) • (LinearMap.snd L _ L ∘ₗ r ∘ₗ LinearMap.inl L _ L) with hℓ
  have hMem_41 : ∀ y ∈ IdealIsAdicCompleteCondition, ∀ i, ℓ i (KaehlerDifferential.D k L y) = κ i (KaehlerDifferential.D k L y) := by
    intro y hy i
    simp [hℓ, hr1 y hy 0]
  have hLogEqLogLeSubOneOfPos_3 : ∀ i j, ℓ i (KaehlerDifferential.D k L (affineInProof j)) = if i = j then affineInProof j else 0 := by
    intro i j
    rw [hMem_41 _ (hYE _ (hSumIdentity_94 j)).1]
    have hD : KaehlerDifferential.D k L (affineInProof j) = affineInProof j • coeffIdentity_2 k (affineInProof j) := by
      rw [coeffIdentity_2, smul_smul, mul_inv_cancel₀ (hYE _ (hSumIdentity_94 j)).2, one_smul]
    rw [hD, map_smul, hCoeffIdentityIdentity_3, smul_eq_mul, mul_ite, mul_one, mul_zero]
  have hN : ∀ w ∈ submoduleInProof_205 k valuationSubringInProof_118 l (↑ContainsSpecialLinearPtsCondition : Set L), (∀ i, κ i w.1 ∈ valuationSubringInProof_118) ∧ w.2 ∈ valuationSubringInProof_118 ∧
      valuationSubringInProof_118.valuation (∑ i, κ i w.1 * (l (affineInProof i) : L) - w.2) < 1 := by
    intro w hw
    induction hw using Submodule.span_induction with
    | mem w hw =>
      rcases hw with ⟨y, ⟨hYEqSingle, hy0⟩, rfl⟩ | ⟨c, hc, rfl⟩
      · have hMemUnionLeftIdentity_4 : y ∈ Y := Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_coe.mp hYEqSingle))
        refine ⟨fun i => ?_, hQ _, ?_⟩
        · rw [hCoeffIdentityIdentity_7 y hMemUnionLeftIdentity_4 i]; exact he y hMemUnionLeftIdentity_4 i
        · simp only [hCoeffIdentityIdentity_7 y hMemUnionLeftIdentity_4]; exact hV y hMemUnionLeftIdentity_4
      · refine ⟨fun i => by simp, (valuationSubringInProof_118.valuation_le_one_iff _).mp (le_of_lt hc), by simpa using hc⟩
    | zero => simp
    | add w₁ w₂ _ _ h₁ h₂ =>
      refine ⟨fun i => by simpa using add_mem (h₁.1 i) (h₂.1 i), add_mem h₁.2.1 h₂.2.1, ?_⟩
      have : ∑ i, κ i (w₁ + w₂).1 * (l (affineInProof i) : L) - (w₁ + w₂).2 =
          (∑ i, κ i w₁.1 * l (affineInProof i) - w₁.2) + (∑ i, κ i w₂.1 * l (affineInProof i) - w₂.2) := by
        simp only [Prod.fst_add, Prod.snd_add, map_add, add_mul, Finset.sum_add_distrib]; ring
      rw [this]
      exact lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt h₁.2.2 h₂.2.2)
    | smul a w _ h =>
      have h1 : (a • w).1 = (a : L) • w.1 := by rw [Prod.smul_fst, ← algebraMap_smul L a w.1]; rfl
      have h2 : (a • w).2 = (a : L) * w.2 := by rw [Prod.smul_snd]; rfl
      refine ⟨fun i => ?_, ?_, ?_⟩
      · rw [h1, map_smul, smul_eq_mul]; exact mul_mem a.2 (h.1 i)
      · rw [h2]; exact mul_mem a.2 h.2.1
      · have : ∑ i, κ i (a • w).1 * (l (affineInProof i) : L) - (a • w).2 =
            (a : L) * (∑ i, κ i w.1 * l (affineInProof i) - w.2) := by
          simp only [h1, h2, map_smul, smul_eq_mul, mul_sub, Finset.mul_sum, mul_assoc]
        rw [this, map_mul]
        exact lt_of_le_of_lt (mul_le_of_le_one_left' ((valuationSubringInProof_118.valuation_le_one_iff _).mpr a.2)) h.2.2
  have hCoeffIdentityIdentity_2 : ∀ z i, ℓ i (coeffIdentity_2 k (ι z)) = κ i (r (coeffIdentity_2 k (ι z), (l (ι z) : L))).1 -
      s * κ i (coeffIdentity_2 k (ι u0)) * ((r (coeffIdentity_2 k (ι z), (l (ι z) : L))).2 - l (ι z)) := by
    intro z i
    have hDistLeE : r (coeffIdentity_2 k (ι z), 0) = r (coeffIdentity_2 k (ι z), (l (ι z) : L)) - (0, (l (ι z) : L)) := by
      rw [← hr0, ← map_sub]; simp
    simp [hℓ, hDistLeE]
  have integerInProof_16 : ∀ z ∈ ExpCondition_3, (∀ i, κ i (r (coeffIdentity_2 k (ι z), (l (ι z) : L))).1 ∈ valuationSubringInProof_118) ∧
      (r (coeffIdentity_2 k (ι z), (l (ι z) : L))).2 ∈ valuationSubringInProof_118 ∧
      valuationSubringInProof_118.valuation (∑ i, κ i (r (coeffIdentity_2 k (ι z), (l (ι z) : L))).1 * (l (affineInProof i) : L) -
        (r (coeffIdentity_2 k (ι z), (l (ι z) : L))).2) < 1 :=
    fun z hz => hN _ (hEqIffLeNotLt_5 _ (Finset.mem_image_of_mem _ hz))
  have hCoeffIdentityEqBy : ∀ z ∈ ExpCondition_3, ∀ i, ℓ i (coeffIdentity_2 k (ι z)) ∈ valuationSubringInProof_118 := by
    intro z hz i
    obtain ⟨h1, h2, -⟩ := integerInProof_16 z hz
    rw [hCoeffIdentityIdentity_2]
    refine sub_mem (h1 i) (mul_mem (mul_mem (hQ _) ?_) (sub_mem h2 (hQ _)))
    rw [hCoeffIdentityIdentity_7 _ hEqIffLeNotLt_2]; exact he _ hEqIffLeNotLt_2 i
  have hExpCondition : l (ι u0) ≠ 0 → ∀ z ∈ ExpCondition_3,
      valuationSubringInProof_118.valuation (∑ i, ℓ i (coeffIdentity_2 k (ι z)) * (l (affineInProof i) : L) - l (ι z)) < 1 := by
    intro integerInProof_23 z hz
    obtain ⟨h1, h2, h3⟩ := integerInProof_16 z hz
    set x := r (coeffIdentity_2 k (ι z), (l (ι z) : L)) with hx
    have hslImpl : s * (l (ι u0) : L) = 1 := by
      rw [hs, Rat.cast_inv]; exact inv_mul_cancel₀ (by exact_mod_cast integerInProof_23)
    have hidImpl : ∑ i, ℓ i (coeffIdentity_2 k (ι z)) * (l (affineInProof i) : L) - l (ι z) =
        (∑ i, κ i x.1 * l (affineInProof i) - x.2) - s * (x.2 - l (ι z)) * (∑ i, e (ι u0) i * l (affineInProof i) - l (ι u0)) := by
      simp only [hCoeffIdentityIdentity_2, hCoeffIdentityIdentity_7 _ hEqIffLeNotLt_2, sub_mul, Finset.sum_sub_distrib]
      rw [show ∑ i, s * e (ι u0) i * (x.2 - l (ι z)) * (l (affineInProof i) : L) =
          s * (x.2 - l (ι z)) * ∑ i, e (ι u0) i * l (affineInProof i) by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring]
      linear_combination ((l (ι z) : L) - x.2) * hslImpl
    rw [hidImpl]
    refine lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt h3 ?_)
    rw [map_mul]
    refine lt_of_le_of_lt (mul_le_of_le_one_left' ?_) (hV _ hEqIffLeNotLt_2)
    exact (valuationSubringInProof_118.valuation_le_one_iff _).mpr (mul_mem (hQ _) (sub_mem h2 (hQ _)))
  set S : Finset L := ExpCondition_3.biUnion fun z => insert (∑ i, ℓ i (coeffIdentity_2 k (ι z)) * (l (affineInProof i) : L))
    (Finset.univ.image fun i => ℓ i (coeffIdentity_2 k (ι z))) with hS
  obtain ⟨φ, hφ1, hAbcAndLogarithmicRadicalBound⟩ := exists_isStrictPullback_of_pullback_cover O valuationSubringInProof_118 hOL S
  have hTensorProductLift : ∀ x : K, φ (ι x) = x := fun x => by
    rw [hι, Algebra.algebraMap_eq_smul_one, map_smul, hφ1, smul_eq_mul, mul_one]
  set Dt : Fin p → Derivation k K K := fun i => sizeBound φ ((ℓ i).compDer (KaehlerDifferential.D k L)) with hDt
  set D₀ : Fin p → Derivation k K K := fun a => sizeBound φ (idealInProof_7 a) with hFactorialIdentity
  have hu : ∀ j, ∃ x ∈ E, ι x = affineInProof j := fun j => (hEqIffLeNotLt_3 _).mp (hYE _ (hSumIdentity_94 j)).1
  choose u algebraMapRatFunc_6 eqIffLeNotLt using hu
  have hu0 : ∀ j, u j ≠ 0 := fun j h => (hYE _ (hSumIdentity_94 j)).2 (by rw [← eqIffLeNotLt, h, map_zero])
  have hEqIffLeNotLt : ∀ i j, Dt i (u j) = if i = j then u j else 0 := by
    intro i j
    simp only [hDt, sizeBoundEqAlgebraMap, compDerIdentity, ← hι, eqIffLeNotLt, hLogEqLogLeSubOneOfPos_3]
    split_ifs
    · rw [← eqIffLeNotLt, hTensorProductLift]
    · simp
  have hEqIffLeNotLt_4 : ∀ a b, D₀ a (τ b : K) = if a = b then 1 else 0 := by
    intro a b
    simp only [hFactorialIdentity, sizeBoundEqAlgebraMap, ← hι]
    have := hDL a b
    simp only [hIntermediateFieldIdentity_4] at this
    rw [this]
    split_ifs
    · exact hφ1
    · simp
  have hE : ∀ (Δ : Derivation k K K) j, Δ (u j) = ∑ a, Δ (τ a : K) * D₀ a (u j) := by
    intro Δ j
    have hspImpl := kaehlerDifferentialMemSubmodule (L := K) E τ hτ (algebraMapRatFunc_6 j)
    simp only [Algebra.algebraMap_self, RingHom.id_apply] at hspImpl
    have h2 := congrArg Δ.liftKaehlerDifferential (iocIdentity_5 (fun a => (τ a : K)) D₀ hEqIffLeNotLt_4 hspImpl)
    simpa [map_sum, Derivation.liftKaehlerDifferential_comp_D, mul_comm] using h2
  obtain ⟨D, hKaehlerDifferentialIdentity, hValuationEqOne, hDz⟩ := derivationNeMatrixDependent (fun a => (τ a : K)) D₀ u hu0 hE Dt hEqIffLeNotLt
  have hCoeffIdentityIdentity_4 : ∀ z ∈ ExpCondition_3, ∀ i, Dt i z / z = φ (ℓ i (coeffIdentity_2 k (ι z))) := by
    intro z hz i
    have hz0Impl : z ≠ 0 := (Finset.mem_filter.mp hz).2
    simp only [hDt, sizeBoundEqAlgebraMap, compDerIdentity, ← hι]
    have hD : KaehlerDifferential.D k L (ι z) = ι z • coeffIdentity_2 k (ι z) := by
      rw [coeffIdentity_2, smul_smul, mul_inv_cancel₀ (hMapNeZeroDistinct_6 z hz0Impl), one_smul]
    rw [hD, map_smul, smul_eq_mul, hι, ← Algebra.smul_def, map_smul, smul_eq_mul, mul_div_cancel_left₀ _ hz0Impl]
  refine ⟨u, D, algebraMapRatFunc_6, hKaehlerDifferentialIdentity, hValuationEqOne, fun z hz => ?_⟩
  set A : Matrix (Fin p) (Fin p) K := Matrix.of fun a i => Dt a (z i) / z i with hA
  have mvPolynomialCastRingHom_6 : matrixDependent Dt z = A.det := rfl
  have hAO : ∀ a i, A a i ∈ O := by
    intro a i
    by_cases h0 : z i = 0
    · simp [hA, h0]
    · have hzT : z i ∈ ExpCondition_3 := Finset.mem_filter.mpr ⟨hz i, h0⟩
      simp only [hA, of_apply, hCoeffIdentityIdentity_4 _ hzT]
      refine (hAbcAndLogarithmicRadicalBound _ ?_).1 (hCoeffIdentityEqBy _ hzT a)
      simp only [hS, Finset.mem_biUnion, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and]
      exact ⟨z i, hzT, Or.inr ⟨a, rfl⟩⟩
  have hpos : 0 < O.valuation (matrixDependent D u) := zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr hValuationEqOne)
  rw [hDz z, map_mul]
  refine ⟨mul_le_of_le_one_right' ((O.valuation_le_one_iff _).mpr (mvPolynomialCastRingHom_6 ▸ univMembership O A hAO)), fun hui hzu => ?_⟩
  obtain ⟨i0, hi0Impl⟩ := hui
  have integerInProof_23 : l (ι u0) ≠ 0 := hAlgebraMapNeZero ⟨u i0, algebraMapRatFunc_6 i0, hu0 i0, hi0Impl⟩
  have hq : (fun i => l (affineInProof i)) ≠ 0 := by
    intro h0
    have := hV _ hEqIffLeNotLt_2
    simp only [show ∀ i, l (affineInProof i) = 0 from fun i => congrFun h0 i, Rat.cast_zero, mul_zero,
      Finset.sum_const_zero, zero_sub, Valuation.map_neg] at this
    rw [logHeightLeNum _ integerInProof_23] at this
    exact lt_irrefl _ this
  refine mul_lt_of_lt_one_right hpos ?_
  rw [mvPolynomialCastRingHom_6]
  refine valuationLtOne_90 O hCoeffMembership A hAO (fun i => l (affineInProof i)) hq fun j => ?_
  have hz0Impl : z j ≠ 0 := fun h => by
    have := hzu j
    rw [h, map_zero] at this
    exact zero_ne_one this
  have hzT : z j ∈ ExpCondition_3 := Finset.mem_filter.mpr ⟨hz j, hz0Impl⟩
  have hsum : ∑ i, (l (affineInProof i) : K) * A i j = φ (∑ i, ℓ i (coeffIdentity_2 k (ι (z j))) * (l (affineInProof i) : L)) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [hA, of_apply, hCoeffIdentityIdentity_4 _ hzT]
    rw [mul_comm _ ((l (affineInProof i) : ℚ) : L), show ((l (affineInProof i) : ℚ) : L) = ι ((l (affineInProof i) : ℚ) : K) by simp [hι], hι,
      ← Algebra.smul_def, map_smul, smul_eq_mul]
  rw [hsum]
  refine (hAbcAndLogarithmicRadicalBound _ ?_).2 ?_
  · simp only [hS, Finset.mem_biUnion, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨z j, hzT, Or.inl rfl⟩
  · have := hExpCondition integerInProof_23 (z j) hzT
    have hNormStrictBound : l (ι (z j)) = 0 := hl.2 _ ((hv1 _).mpr (hzu j))
    simpa [hNormStrictBound] using this

end Arithmetic.BombieriLang.ZeroLtIffInvLeOneTheory
