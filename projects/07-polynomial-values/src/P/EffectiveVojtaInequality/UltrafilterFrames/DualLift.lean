module
public import P.EffectiveVojtaInequality.UltrafilterFrames.StrictLimit

@[expose] public section

noncomputable section
namespace Arithmetic.V.SpaceAnalyticAtCondition.FamIsAlgebraicCondition
open DerivationCharZeroTheory Matrix Filter

theorem detSubmatrix {n m R : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    [CommRing R] (X : Matrix n m R) (C : Matrix m n R) :
    (X * C).det = ∑ B : n → m, (∏ a, X a (B a)) * (C.submatrix B id).det := by
  simp only [det_apply', mul_apply, submatrix_apply, id, Finset.prod_univ_sum, Fintype.piFinset_univ,
    Finset.mul_sum, Finset.prod_mul_distrib]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ _ => ?_
  refine Fintype.sum_equiv (Equiv.arrowCongr σ (Equiv.refl m)) _ _ fun p => ?_
  have h := (Equiv.prod_comp σ (fun a => X a (p (σ.symm a)))).symm
  simp only [Equiv.symm_apply_apply] at h
  simp only [Equiv.arrowCongr_apply, Equiv.coe_refl, Function.comp_apply, id_eq, Equiv.symm_apply_apply, h]
  ring

theorem sizeIdentity {K : Type} [Field K] (σ : FieldPointAbsoluteValueStrictData K) {f g : K} (hf : f ∈ σ.z.A) (hg : g ∈ σ.z.A) :
    σ.size (f * g) = σ.size f * σ.size g := by
  simp only [FieldPointAbsoluteValueStrictData.size, PointImpl.val, dif_pos hf, dif_pos hg, dif_pos (σ.z.A.mul_mem hf hg)]
  rw [← map_mul σ.w, ← map_mul σ.z.φ]
  rfl

theorem sizeNonneg {K : Type} [Field K] (σ : FieldPointAbsoluteValueStrictData K) (g : K) : 0 ≤ σ.size g :=
  σ.w.nonneg _

theorem sizeEqOne_2 {K : Type} [Field K] (σ : FieldPointAbsoluteValueStrictData K) {g : K} (hg : g ∈ σ.z.A) (hg' : g⁻¹ ∈ σ.z.A)
    (h0 : g ≠ 0) : σ.size g * σ.size g⁻¹ = 1 := by
  rw [← sizeIdentity σ hg hg', mul_inv_cancel₀ h0]
  simp only [FieldPointAbsoluteValueStrictData.size, PointImpl.val, dif_pos σ.z.A.one_mem]
  rw [show (⟨1, σ.z.A.one_mem⟩ : σ.z.A) = 1 from rfl, map_one, map_one]

theorem oneLeSize_4 {K : Type} [Field K] (σ : FieldPointAbsoluteValueStrictData K) {g : K} (hg : g ∈ σ.z.A) (hg' : g⁻¹ ∈ σ.z.A)
    (h0 : g ≠ 0) {n₀ n : ℕ} (hle : σ.size g⁻¹ ≤ σ.μ ^ n₀) (hn : n₀ ≤ n) : 1 ≤ σ.μ ^ n * σ.size g := by
  have hs := sizeNonneg σ g
  calc (1 : ℝ) = σ.size g * σ.size g⁻¹ := (sizeEqOne_2 σ hg hg' h0).symm
    _ ≤ σ.size g * σ.μ ^ n₀ := mul_le_mul_of_nonneg_left hle hs
    _ ≤ σ.size g * σ.μ ^ n := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ σ.one_le hn) hs
    _ = σ.μ ^ n * σ.size g := mul_comm _ _

section Valuation
variable {M Γ : Type*} [Field M] [LinearOrderedCommGroupWithZero Γ]

theorem oneBound_385 (v : Valuation M Γ) {x : M} (h : 1 ≤ v x) : v x⁻¹ ≤ 1 := by
  have hx : x ≠ 0 := by
    rintro rfl
    rw [map_zero] at h
    exact not_le.2 zero_lt_one h
  have hm : v x * v x⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ hx, map_one]
  by_contra hc
  have : (1 : Γ) < v x * v x⁻¹ :=
    calc (1 : Γ) < v x⁻¹ := not_le.1 hc
      _ = 1 * v x⁻¹ := (one_mul _).symm
      _ ≤ v x * v x⁻¹ := by gcongr
  exact this.ne' hm

theorem valuationLtOne_50 (v : Valuation M Γ) {x : M} (h : 1 < v x) : v x⁻¹ < 1 := by
  have hx : x ≠ 0 := by
    rintro rfl
    rw [map_zero] at h
    exact not_lt.2 zero_le' h
  have hm : v x * v x⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ hx, map_one]
  by_contra hc
  have : (1 : Γ) < v x * v x⁻¹ :=
    calc (1 : Γ) < v x := h
      _ = v x * 1 := (mul_one _).symm
      _ ≤ v x * v x⁻¹ := by gcongr; exact not_lt.1 hc
  exact this.ne' hm

theorem oneBound_217 (v : Valuation M Γ) {ι : Type*} (s : Finset ι) (p c : ι → M)
    (hp : ∀ i, v (p i) ≤ 1) (h : ∑ i ∈ s, p i * c i = 1) : ∃ i, 1 ≤ v (c i) := by
  by_contra hc
  have hlt : v (∑ i ∈ s, p i * c i) < 1 := v.map_sum_lt one_ne_zero fun i _ => by
    rw [map_mul]
    exact (mul_le_of_le_one_left' (hp i)).trans_lt (not_le.1 fun h' => hc ⟨i, h'⟩)
  rw [h, map_one] at hlt
  exact lt_irrefl _ hlt

theorem oneStrictBound_26 (v : Valuation M Γ) {ι : Type*} (s : Finset ι) (p c : ι → M)
    (hp : ∀ i, v (p i) < 1) (h : ∑ i ∈ s, p i * c i = 1) : ∃ i, 1 < v (c i) := by
  by_contra hc
  have hlt : v (∑ i ∈ s, p i * c i) < 1 := v.map_sum_lt one_ne_zero fun i _ => by
    rw [map_mul]
    exact (mul_le_of_le_one_right' (not_lt.1 fun h' => hc ⟨i, h'⟩)).trans_lt (hp i)
  rw [h, map_one] at hlt
  exact lt_irrefl _ hlt

end Valuation

end Arithmetic.V.SpaceAnalyticAtCondition.FamIsAlgebraicCondition

namespace Arithmetic.V.SpaceAnalyticAtCondition
open DerivationCharZeroTheory Matrix Filter Arithmetic.V.SpaceAnalyticAtCondition.FamIsAlgebraicCondition

theorem dualLiftInProof_4 : ArithmeticCondition_449 := by
  intro dual ext lift limit powMemO top K _ _ κ s t ξ E T hξ hE hT
  classical
  by_contra hNeInProof
  have hce : ∀ q : Finset (Fin t → K) × Finset K × Finset K × ℕ, ∃ σ : FieldPointAbsoluteValueStrictData K,
      σ.SignIdentityWittVectorCondition q.2.2.1 (q.2.1.filter (· ∈ (⊥ : IntermediateField ℚ K))) ∧ ∀ τ ∈ q.1,
      (∀ a, τ a ∈ intermediateFieldInProof_19 κ T) → ∀ B : Fin t → Fin s,
      ¬ (1 ≤ σ.μ ^ q.2.2.2 * σ.size (matrixDet_2 (E ∘ B) τ) ∧ (σ.μ = 1 → (∀ j, σ.size (ξ j) = 1) →
        1 < σ.size (matrixDet_2 (E ∘ B) τ) ∨ ∀ a, σ.size (τ a) = 1)) := by
    intro q
    by_contra h
    refine hNeInProof ⟨q.1.filter (fun τ => ∀ a, τ a ∈ intermediateFieldInProof_19 κ T), q.2.1.filter (· ∈ (⊥ : IntermediateField ℚ K)),
      q.2.2.1, q.2.2.2, fun τ hτ => (Finset.mem_filter.1 hτ).2, fun c hc => (Finset.mem_filter.1 hc).2,
      fun σ hσ => ?_⟩
    by_contra h'
    exact h ⟨σ, hσ, fun τ hτ hMulBound_29 B hB => h' ⟨τ, Finset.mem_filter.2 ⟨hτ, hMulBound_29⟩, B, hB⟩⟩
  choose σ elimSym_2 hUnivGtGood using hce
  let U : Ultrafilter (Finset (Fin t → K) × Finset K × Finset K × ℕ) := Ultrafilter.of atTop
  have logHeightLeFinrank : ∀ (finiteSet_3 : Finset (Fin t → K)) (S₀ G₀ : Finset K) (n₀ : ℕ),
      ∀ᶠ q in U.toFilter, finiteSet_3 ⊆ q.1 ∧ S₀ ⊆ q.2.1 ∧ G₀ ⊆ q.2.2.1 ∧ n₀ ≤ q.2.2.2 := by
    intro finiteSet_3 S₀ G₀ n₀
    refine (show ∀ᶠ q in U.toFilter, (finiteSet_3, S₀, G₀, n₀) ≤ q from
      Ultrafilter.of_le atTop (eventually_ge_atTop (finiteSet_3, S₀, G₀, n₀))).mono fun q hq => ?_
    rw [Prod.le_def, Prod.le_def, Prod.le_def] at hq
    exact ⟨hq.1, hq.2.1, hq.2.2.1, hq.2.2.2⟩
  have hA : ∀ g : K, ∀ᶠ q in U.toFilter, g ∈ (σ q).z.A := fun g =>
    (logHeightLeFinrank ∅ ∅ {g} 0).mono fun q hq => (elimSym_2 q).1 g (hq.2.2.1 (Finset.mem_singleton_self g))
  obtain ⟨O, hO⟩ := limit K _ U σ hA
  let M := AlgebraicClosure K
  have hQ : ∀ r : ℚ, (r : M) ∈ O := by
    intro r
    rw [← map_ratCast (algebraMap K M) r, (hO (r : K)).1]
    refine ⟨1, (logHeightLeFinrank ∅ {(r : K)} ∅ 0).mono fun q hq => ?_⟩
    rw [pow_one]
    exact (elimSym_2 q).2 _ (Finset.mem_filter.2 ⟨hq.2.1 (Finset.mem_singleton_self _),
      IntermediateField.mem_bot.2 ⟨r, eq_ratCast _ r⟩⟩)
  obtain ⟨bs, hsub, hbs⟩ := exists_isTranscendenceBasis_superset (hT.to_subtype_range)
  obtain ⟨D₀, hFactorialIdentity⟩ := dual K κ bs ((↑) : bs → K) hbs
  let algebraicClosureInProof_4 : Fin t → Derivation ℚ K K := fun a => D₀ ⟨T a, hsub ⟨a, rfl⟩⟩
  have hAlgebraicClosureIdentity_4 : ∀ a, ∀ y ∈ κ, algebraicClosureInProof_4 a y = 0 := fun a => hFactorialIdentity.1 _
  have hAlgebraicClosureIdentity_7 : ∀ a b, algebraicClosureInProof_4 a (T b) = if a = b then 1 else 0 := by
    intro a b
    refine (hFactorialIdentity.2 ⟨T a, hsub ⟨a, rfl⟩⟩ ⟨T b, hsub ⟨b, rfl⟩⟩).trans ?_
    by_cases h : a = b
    · subst h; simp
    · rw [if_neg h, if_neg]
      intro h'
      exact h (hT.injective (congrArg Subtype.val h'))
  choose TrdegOverCondition liftAlgebraicClosure using fun a => lift K (algebraicClosureInProof_4 a)
  have hMaxBound_2 : ∀ a (g : K), TrdegOverCondition a (algebraMap K M g) = algebraMap K M (algebraicClosureInProof_4 a g) := liftAlgebraicClosure
  have hT0Impl : ∀ b, T b ≠ 0 := hT.ne_zero
  let K₀ : IntermediateField ℚ M := (intermediateFieldInProof_19 κ T).map (IsScalarTower.toAlgHom ℚ K M)
  have hK₀ : ∀ y ∈ intermediateFieldInProof_19 κ T, algebraMap K M y ∈ K₀ := fun y hy => (IntermediateField.mem_map _).2 ⟨y, hy, rfl⟩
  have hIntermediateFieldIdentity_31 : ∀ b, T b ∈ intermediateFieldInProof_19 κ T := fun b =>
    (le_sup_right : IntermediateField.adjoin ℚ (Set.range T) ≤ intermediateFieldInProof_19 κ T)
      (IntermediateField.subset_adjoin ℚ _ ⟨b, rfl⟩)
  have hIntermediateFieldEqLeSupLeft : ∀ y ∈ κ, y ∈ intermediateFieldInProof_19 κ T := fun y hy => (le_sup_left : κ ≤ intermediateFieldInProof_19 κ T) hy
  obtain ⟨finiteSet_2, hInlConditionDistinct, hTopUniv⟩ := top M O hQ K₀ (Finset.univ.image fun j => algebraMap K M (ξ j))
    fun g _ => IntermediateField.mem_top
  have hJ₀ : matrixDet_2 TrdegOverCondition (fun a => algebraMap K M (T a)) ≠ 0 := by
    have hmat : matrixDet_2 TrdegOverCondition (fun a => algebraMap K M (T a)) = ∏ i, (algebraMap K M (T i))⁻¹ := by
      rw [← Matrix.det_diagonal]
      simp only [matrixDet_2]
      congr 1
      ext a i
      simp only [Matrix.of_apply, hMaxBound_2, hAlgebraicClosureIdentity_7, Matrix.diagonal_apply]
      split_ifs with h <;> simp [h]
    rw [hmat]
    exact Finset.prod_ne_zero_iff.2 fun i _ => inv_ne_zero ((map_ne_zero _).2 (hT0Impl i))
  obtain ⟨τ, D', hMemPiFinsetIdentity, hMvPolynomialNeZero_2, hD', hlowerEq⟩ := powMemO M O t TrdegOverCondition (finiteSet_2 ∪ Finset.univ.image fun a => algebraMap K M (T a)) _
    (fun a => Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ a))) hJ₀
  have hByIdentity_290 : ∀ a, τ a ∈ K₀ := by
    intro a
    rcases Finset.mem_union.1 (hMemPiFinsetIdentity a) with h | h
    · exact hInlConditionDistinct _ h
    · obtain ⟨b, -, hb⟩ := Finset.mem_image.1 h
      rw [← hb]
      exact hK₀ _ (hIntermediateFieldIdentity_31 b)
  have hpre : ∀ a, ∃ y ∈ intermediateFieldInProof_19 κ T, algebraMap K M y = τ a := fun a => by
    obtain ⟨y, hy, h⟩ := (IntermediateField.mem_map _).1 (hByIdentity_290 a)
    exact ⟨y, hy, h⟩
  choose finiteIndexInProof_31 toFilterInProof hFixingSubgroupMembership using hpre
  have inlInProof_57 : ∀ i, τ i ≠ 0 := by
    intro i h
    apply hMvPolynomialNeZero_2
    simp only [matrixDet_2]
    exact Matrix.det_eq_zero_of_column_eq_zero i fun a => by simp [h]
  have hMapZeroDistinct_21 : ∀ a, finiteIndexInProof_31 a ≠ 0 := fun a h => inlInProof_57 a (by rw [← hFixingSubgroupMembership, h, map_zero])
  have hLevel_2 : ∀ a i, D' a (τ i) = if a = i then τ i else 0 := by
    intro a i
    have h := hD' a (τ i)
    by_cases hai : a = i
    · subst hai
      rw [Function.update_eq_self, div_self hMvPolynomialNeZero_2] at h
      rw [if_pos rfl]
      exact (div_eq_one_iff_eq (inlInProof_57 a)).1 h
    · have hz : matrixDet_2 TrdegOverCondition (Function.update τ a (τ i)) = 0 := by
        simp only [matrixDet_2]
        exact Matrix.det_zero_of_column_eq hai fun k => by simp [Function.update_apply]
      rw [hz, zero_div, div_eq_zero_iff] at h
      rw [if_neg hai]
      exact h.resolve_right (inlInProof_57 i)
  have hAlgebraMapIdentity_288 : ∀ a, ∀ y ∈ κ, D' a (algebraMap K M y) = 0 := by
    intro a y hy
    by_cases hy0 : y = 0
    · rw [hy0, map_zero, map_zero]
    have h := hD' a (algebraMap K M y)
    have hz : matrixDet_2 TrdegOverCondition (Function.update τ a (algebraMap K M y)) = 0 := by
      simp only [matrixDet_2]
      exact Matrix.det_eq_zero_of_column_eq_zero a fun k => by simp [hMaxBound_2, hAlgebraicClosureIdentity_4 k y hy]
    rw [hz, zero_div, div_eq_zero_iff] at h
    exact h.resolve_right ((map_ne_zero _).2 hy0)
  choose D'' dInProof_4 dInProof_3 using fun a =>
    hTopUniv (O.valuation (τ a) ≠ 1) (D' a) fun g hg => hlowerEq a g (Finset.mem_union_left _ hg)
  let x : Fin t → Fin s → M := fun a j => D'' a (algebraMap K M (ξ j)) / algebraMap K M (ξ j)
  have hxB : ∀ a j, ValuationStrictCondition O (O.valuation (τ a) ≠ 1) (D'' a) (algebraMap K M (ξ j)) :=
    fun a j => dInProof_3 a _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))
  have hValueNeZero_17 : ∀ j, ξ j ≠ 0 := hξ.1.ne_zero
  have hHbasis_5 : ∀ j k, E j (ξ k) = if j = k then ξ k else 0 := by
    intro j k
    have h := hE.2 j k
    split_ifs at h ⊢ with hjk
    · exact (div_eq_one_iff_eq (hValueNeZero_17 k)).1 h
    · exact (div_eq_zero_iff.1 h).resolve_right (hValueNeZero_17 k)
  have hDerivationEqSum : ∀ (f : Fin s → Derivation ℚ K M) (y : K), (∑ j, f j) y = ∑ j, f j y := fun f y => by
    rw [← Derivation.coeFnAddMonoidHom_apply, map_sum, Finset.sum_apply]
    rfl
  have hexpImpl : ∀ a (y : K), D'' a (algebraMap K M y) = ∑ j, x a j * algebraMap K M (E j y) := by
    intro a
    have happ : ∀ y, (Derivation.compAlgebraMap K (D'' a) -
        ∑ j, x a j • (Algebra.linearMap K M).compDer (E j)) y =
        D'' a (algebraMap K M y) - ∑ j, x a j * algebraMap K M (E j y) := fun y => by
      rw [Derivation.sub_apply, hDerivationEqSum]
      rfl
    have h0 := ext K κ M (Fin s) ξ hξ
      (Derivation.compAlgebraMap K (D'' a) - ∑ j, x a j • (Algebra.linearMap K M).compDer (E j)) ?_ ?_
    · intro y
      have := happ y
      rw [h0, Derivation.zero_apply] at this
      exact (sub_eq_zero.1 this.symm)
    · intro y hy
      rw [happ, dInProof_4 a _ (hK₀ _ (hIntermediateFieldEqLeSupLeft y hy)), hAlgebraMapIdentity_288 a y hy]
      simp [hE.1 _ y hy]
    · intro k
      rw [happ]
      simp only [hHbasis_5, apply_ite, map_zero, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true, x]
      rw [div_mul_cancel₀ _ ((map_ne_zero _).2 (hValueNeZero_17 k)), sub_self]
  let C : Matrix (Fin s) (Fin t) M := Matrix.of fun j i => algebraMap K M (E j (finiteIndexInProof_31 i) / finiteIndexInProof_31 i)
  have hXC : Matrix.of x * C = 1 := by
    ext a i
    rw [Matrix.mul_apply, Matrix.one_apply]
    have h1 := hexpImpl a (finiteIndexInProof_31 i)
    rw [hFixingSubgroupMembership, dInProof_4 a _ (hByIdentity_290 i), hLevel_2] at h1
    simp only [Matrix.of_apply, C, map_div₀, hFixingSubgroupMembership]
    simp_rw [← mul_div_assoc]
    rw [← Finset.sum_div, ← h1]
    split_ifs with h
    · subst h; exact div_self (inlInProof_57 _)
    · exact zero_div _
  have hMatrixGt : ∀ B : Fin t → Fin s, (C.submatrix B id).det = algebraMap K M (matrixDet_2 (E ∘ B) finiteIndexInProof_31) := by
    intro B
    simp only [matrixDet_2]
    rw [RingHom.map_det]
    congr 1
  have hsum : ∑ B : Fin t → Fin s, (∏ a, x a (B a)) * algebraMap K M (matrixDet_2 (E ∘ B) finiteIndexInProof_31) = 1 := by
    calc _ = ∑ B : Fin t → Fin s, (∏ a, Matrix.of x a (B a)) * (C.submatrix B id).det := by
          simp only [hMatrixGt, Matrix.of_apply]
      _ = 1 := by rw [← detSubmatrix, hXC, Matrix.det_one]
  have hx1 : ∀ a j, O.valuation (x a j) ≤ 1 := fun a j => (hxB a j).1
  obtain ⟨B₁, hB₁⟩ := oneBound_217 O.valuation Finset.univ _ _
    (fun B => by rw [map_prod]; exact Finset.prod_le_one' fun a _ => hx1 a (B a)) hsum
  have hc₁ : matrixDet_2 (E ∘ B₁) finiteIndexInProof_31 ≠ 0 := by
    intro h
    rw [h, map_zero, map_zero] at hB₁
    exact not_le.2 zero_lt_one hB₁
  have hAlgebraMapEqBy_37 : algebraMap K M (matrixDet_2 (E ∘ B₁) finiteIndexInProof_31)⁻¹ ∈ O := by
    rw [map_inv₀]
    exact (O.valuation_le_one_iff _).1 (by rw [map_inv₀]; exact oneBound_385 _ hB₁)
  obtain ⟨n₀, hn₀⟩ := ((hO _).1).1 hAlgebraMapEqBy_37
  have hbig : ∀ᶠ q in U.toFilter, (σ q).μ = 1 ∧ (∀ j, (σ q).size (ξ j) = 1) ∧
      ∃ a, (σ q).size (finiteIndexInProof_31 a) ≠ 1 := by
    filter_upwards [logHeightLeFinrank {finiteIndexInProof_31} ∅ ∅ n₀, hA (matrixDet_2 (E ∘ B₁) finiteIndexInProof_31), hA (matrixDet_2 (E ∘ B₁) finiteIndexInProof_31)⁻¹, hn₀]
      with q hq h1 h2 h3
    have h := hUnivGtGood q finiteIndexInProof_31 (hq.1 (Finset.mem_singleton_self _)) toFilterInProof B₁
    have hle := oneLeSize_4 (σ q) h1 h2 hc₁ h3 hq.2.2.2
    by_contra hn
    exact h ⟨hle, fun hμ hValueEqZero_25 => Or.inr fun a => by
      by_contra ha
      exact hn ⟨hμ, hValueEqZero_25, a, ha⟩⟩
  have hμ1 : ∀ᶠ q in U.toFilter, (σ q).μ = 1 := hbig.mono fun q h => h.1
  have hValuationIdentity_72 : ∀ j, O.valuation (algebraMap K M (ξ j)) = 1 := by
    intro j
    have hle : O.valuation (algebraMap K M (ξ j)) ≤ 1 := (O.valuation_le_one_iff _).2
      ((hO _).1.2 ⟨0, hbig.mono fun q h => (h.2.1 j).le.trans (pow_zero _).ge⟩)
    refine le_antisymm hle (not_lt.1 fun hlt => ?_)
    obtain ⟨q, h1, h2⟩ := (((hO _).2.1 hlt 0).and hbig).exists
    rw [pow_zero, one_mul, h2.2.1 j] at h1
    exact lt_irrefl _ h1
  obtain ⟨a₀, ha₀⟩ : ∃ a, ∀ᶠ q in U.toFilter, (σ q).size (finiteIndexInProof_31 a) ≠ 1 := by
    by_contra hno
    have hallImpl : ∀ᶠ q in U.toFilter, ∀ a, (σ q).size (finiteIndexInProof_31 a) = 1 := by
      rw [Filter.eventually_all]
      intro a
      exact (Ultrafilter.eventually_not.2 fun h => hno ⟨a, h⟩).mono fun q hq => not_not.1 hq
    obtain ⟨q, h1, h2⟩ := (hbig.and hallImpl).exists
    obtain ⟨a, ha⟩ := h1.2.2
    exact ha (h2 a)
  have hValuationDistinct_47 : O.valuation (τ a₀) ≠ 1 := by
    intro h1
    rw [← hFixingSubgroupMembership] at h1
    have hm : algebraMap K M (finiteIndexInProof_31 a₀) ∈ O := (O.valuation_le_one_iff _).1 h1.le
    have hm' : algebraMap K M (finiteIndexInProof_31 a₀)⁻¹ ∈ O := by
      rw [map_inv₀]
      exact (O.valuation_le_one_iff _).1 (by rw [map_inv₀, h1, inv_one])
    obtain ⟨n₁, hn₁⟩ := (hO _).1.1 hm
    obtain ⟨n₂, hn₂⟩ := (hO _).1.1 hm'
    obtain ⟨q, hμ, h2, h3, h4, h5, h6Impl⟩ :=
      (hμ1.and (hn₁.and (hn₂.and ((hA (finiteIndexInProof_31 a₀)).and ((hA (finiteIndexInProof_31 a₀)⁻¹).and ha₀))))).exists
    rw [hμ, one_pow] at h2 h3
    have hp := sizeEqOne_2 (σ q) h4 h5 (hMapZeroDistinct_21 a₀)
    have hs := sizeNonneg (σ q) (finiteIndexInProof_31 a₀)
    have hs' := sizeNonneg (σ q) (finiteIndexInProof_31 a₀)⁻¹
    exact h6Impl (le_antisymm h2 (by nlinarith))
  have mulLeAdd : ∀ j, O.valuation (x a₀ j) < 1 := fun j => (hxB a₀ j).2 hValuationDistinct_47 (hValuationIdentity_72 j)
  obtain ⟨B₂, hB₂⟩ := oneStrictBound_26 O.valuation Finset.univ _ _
    (fun B => by
      rw [map_prod, ← Finset.mul_prod_erase _ _ (Finset.mem_univ a₀)]
      exact (mul_le_of_le_one_right' (Finset.prod_le_one' fun a _ => hx1 a (B a))).trans_lt (mulLeAdd _)) hsum
  have hc₂ : matrixDet_2 (E ∘ B₂) finiteIndexInProof_31 ≠ 0 := by
    intro h
    rw [h, map_zero, map_zero] at hB₂
    exact not_lt.2 zero_le' hB₂
  have hValuationEqBy_26 : O.valuation (algebraMap K M (matrixDet_2 (E ∘ B₂) finiteIndexInProof_31)⁻¹) < 1 := by
    rw [map_inv₀]
    exact valuationLtOne_50 _ hB₂
  obtain ⟨q, h1, h2, h3, h4, h5⟩ := (((hO _).2.1 hValuationEqBy_26 0).and (hμ1.and ((hA (matrixDet_2 (E ∘ B₂) finiteIndexInProof_31)).and
    ((hA (matrixDet_2 (E ∘ B₂) finiteIndexInProof_31)⁻¹).and (logHeightLeFinrank {finiteIndexInProof_31} ∅ ∅ 0))))).exists
  rw [pow_zero, one_mul] at h1
  have hp := sizeEqOne_2 (σ q) h3 h4 hc₂
  have hs := sizeNonneg (σ q) (matrixDet_2 (E ∘ B₂) finiteIndexInProof_31)
  have hs' := sizeNonneg (σ q) (matrixDet_2 (E ∘ B₂) finiteIndexInProof_31)⁻¹
  have hgt : 1 < (σ q).size (matrixDet_2 (E ∘ B₂) finiteIndexInProof_31) := by nlinarith
  exact hUnivGtGood q finiteIndexInProof_31 (h5.1 (Finset.mem_singleton_self _)) toFilterInProof B₂
    ⟨by rw [h2, one_pow, one_mul]; exact hgt.le, fun _ _ => Or.inl hgt⟩

end Arithmetic.V.SpaceAnalyticAtCondition
