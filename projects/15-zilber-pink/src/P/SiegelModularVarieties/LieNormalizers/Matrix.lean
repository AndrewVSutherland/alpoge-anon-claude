import P.SiegelModularVarieties.LieNormalizers.LieNormalizer

set_option autoImplicit false

open Matrix SiegelModularVarieties

namespace OptimalSubvarieties

attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

variable {g r : ℕ}

theorem inlIdentity_87 (i : Fin g) : e3Impl g r (Sum.inl (Sum.inl i)) = Sum.inl (Fin.castAdd r i) := rfl
theorem inlEqInr_7 (i : Fin g) : e3Impl g r (Sum.inl (Sum.inr i)) = Sum.inr (Fin.castAdd r i) := rfl
theorem inrEqInl_6 (j : Fin r) : e3Impl g r (Sum.inr (Sum.inl j)) = Sum.inl (Fin.natAdd g j) := rfl
theorem inrIdentity_67 (j : Fin r) : e3Impl g r (Sum.inr (Sum.inr j)) = Sum.inr (Fin.natAdd g j) := rfl

theorem fromBlocksIdentity_26 {R : Type} [Field R] (a : matrixSymplecticGroup g R) (v : subringInProof_9 g r R) (v' : Matrix (Fin r) (idealMvPowerSeries_2 g) R)
    (S c d : subalgebraInProof_3 r R) (x y : idealMvPowerSeries_2 g ⊕ (Fin r ⊕ Fin r)) :
    detEqFromCols a v v' S c d (e3Impl g r x) (e3Impl g r y) = fromBlocks a (fromCols 0 v) (fromRows v' 0) (fromBlocks c S 0 d) x y := by
  simp [detEqFromCols, Matrix.reindex_apply]

theorem aEqB_82 {R : Type} {A B : matrixSymplecticGroup (g + r) R} (h : ∀ x y, A (e3Impl g r x) (e3Impl g r y) = B (e3Impl g r x) (e3Impl g r y)) :
    A = B := by
  ext i j
  obtain ⟨x, rfl⟩ := (e3Impl g r).surjective i
  obtain ⟨y, rfl⟩ := (e3Impl g r).surjective j
  exact h x y

theorem addIdentity_1279 {R : Type} [Field R] (c c' t : R) (a a' : matrixSymplecticGroup g R) (v v' : subringInProof_9 g r R) (S S' : subalgebraInProof_3 r R) :
    analyticAtIdentity c a v S + t • analyticAtIdentity c' a' v' S' = analyticAtIdentity (c + t * c') (a + t • a') (v + t • v') (S + t • S') := by
  refine aEqB_82 fun x y => ?_
  simp only [Matrix.add_apply, Matrix.smul_apply, analyticAtIdentity, fromBlocksIdentity_26, smul_eq_mul]
  rcases x with x | x | x <;> rcases y with y | y | y
  all_goals
    try simp [Matrix.one_apply, Matrix.add_mul, Matrix.smul_mul]
  all_goals
    try (split_ifs <;> ring)
  all_goals
    try ring

theorem coeffMembershipEqA_3 {R : Type} [Field R] (c : R) (a : matrixSymplecticGroup g R) (v : subringInProof_9 g r R) (S : subalgebraInProof_3 r R) :
    coeffMembership (analyticAtIdentity c a v S) = a := by
  ext i j
  have hi : Sum.map (Fin.castAdd r) (Fin.castAdd r) i = e3Impl g r (Sum.inl i) := by rcases i with i | i <;> rfl
  have hj : Sum.map (Fin.castAdd r) (Fin.castAdd r) j = e3Impl g r (Sum.inl j) := by rcases j with j | j <;> rfl
  simp only [coeffMembership, Matrix.submatrix_apply, hi, hj, analyticAtIdentity, fromBlocksIdentity_26, fromBlocks_apply₁₁]

theorem isSymmInProof_26 {R : Type} [Field R] (p q : subringInProof_9 g r R) : (bkImpl p q).IsSymm := by
  rw [Matrix.IsSymm, bkImpl, transpose_sub, transpose_mul, transpose_mul, transpose_mul, transpose_mul,
    transpose_transpose, transpose_transpose, J_transpose]
  first | (simp only [Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc]; abel) | noncomm_ring

theorem iffFromBlocksFromCols {R : Type} [Field R] (c c' : R) (a a' : matrixSymplecticGroup g R) (v v' : subringInProof_9 g r R) (S S' : subalgebraInProof_3 r R) :
    analyticAtIdentity c a v S = analyticAtIdentity c' a' v' S' ↔ (r = 0 ∨ c = c') ∧ a = a' ∧ v = v' ∧ S = S' := by
  constructor
  · intro h
    have hE : ∀ x y, fromBlocks a (fromCols 0 v) (fromRows (-(vᵀ * J (Fin g) R)) 0) (fromBlocks (-c • 1) S 0 (c • 1)) x y =
        fromBlocks a' (fromCols 0 v') (fromRows (-(v'ᵀ * J (Fin g) R)) 0) (fromBlocks (-c' • 1) S' 0 (c' • 1)) x y :=
      fun x y => by
        have := congrFun (congrFun h (e3Impl g r x)) (e3Impl g r y)
        simpa only [analyticAtIdentity, fromBlocksIdentity_26] using this
    refine ⟨?_, ?_, ?_, ?_⟩
    · by_cases hr : r = 0
      · exact Or.inl hr
      · right
        have j : Fin r := ⟨0, Nat.pos_of_ne_zero hr⟩
        have := hE (Sum.inr (Sum.inr j)) (Sum.inr (Sum.inr j))
        simpa using this
    · ext i j; have := hE (Sum.inl i) (Sum.inl j); simpa using this
    · ext i j; have := hE (Sum.inl i) (Sum.inr (Sum.inr j)); simpa using this
    · ext i j; have := hE (Sum.inr (Sum.inl i)) (Sum.inr (Sum.inr j)); simpa using this
  · rintro ⟨hc, rfl, rfl, rfl⟩
    rcases hc with hr | rfl
    · subst hr
      refine aEqB_82 fun x y => ?_
      simp only [analyticAtIdentity, fromBlocksIdentity_26]
      rcases x with x | x | x <;> rcases y with y | y | y <;> first | rfl | exact x.elim0 | exact y.elim0
    · rfl

theorem mulEqSum_24 {R : Type} [Field R] (A B : matrixSymplecticGroup (g + r) R) (x y : idealMvPowerSeries_2 g ⊕ (Fin r ⊕ Fin r)) :
    (A * B) (e3Impl g r x) (e3Impl g r y) = ∑ z : idealMvPowerSeries_2 g ⊕ (Fin r ⊕ Fin r), A (e3Impl g r x) (e3Impl g r z) * B (e3Impl g r z) (e3Impl g r y) := by
  rw [Matrix.mul_apply]
  exact (Fintype.sum_equiv (e3Impl g r) _ _ fun z => rfl).symm

theorem reindexIdentity_5 {R : Type} [Field R] (X Y : Matrix (idealMvPowerSeries_2 g ⊕ (Fin r ⊕ Fin r)) (idealMvPowerSeries_2 g ⊕ (Fin r ⊕ Fin r)) R) :
    reindex (e3Impl g r) (e3Impl g r) X * reindex (e3Impl g r) (e3Impl g r) Y = reindex (e3Impl g r) (e3Impl g r) (X * Y) := by
  simp only [reindex_apply, submatrix_mul_equiv]

theorem reindexIdentity_7 {R : Type} [Field R] (X Y : Matrix (idealMvPowerSeries_2 g ⊕ (Fin r ⊕ Fin r)) (idealMvPowerSeries_2 g ⊕ (Fin r ⊕ Fin r)) R) :
    reindex (e3Impl g r) (e3Impl g r) X - reindex (e3Impl g r) (e3Impl g r) Y = reindex (e3Impl g r) (e3Impl g r) (X - Y) := by
  ext i j; simp [reindex_apply]

theorem fromColsEqZero_3 {R : Type} [Field R] (v : subringInProof_9 g r R) (w : Matrix (Fin r) (idealMvPowerSeries_2 g) R) :
    fromCols (0 : subringInProof_9 g r R) v * fromRows w (0 : Matrix (Fin r) (idealMvPowerSeries_2 g) R) = 0 := by
  ext i j; simp [Matrix.mul_apply, Fintype.sum_sum_type]

theorem fromColsIdentity_10 {R : Type} [Field R] (a : matrixSymplecticGroup g R) (v : subringInProof_9 g r R) :
    a * fromCols (0 : subringInProof_9 g r R) v = fromCols 0 (a * v) := by
  ext i (j | j) <;> simp [Matrix.mul_apply]

theorem fromColsIdentity_8 {R : Type} [Field R] (v : subringInProof_9 g r R) (P Q D : subalgebraInProof_3 r R) :
    fromCols (0 : subringInProof_9 g r R) v * fromBlocks P Q 0 D = fromCols 0 (v * D) := by
  ext i (j | j) <;> simp [Matrix.mul_apply, Fintype.sum_sum_type]

theorem fromRowsIdentity_14 {R : Type} [Field R] (w : Matrix (Fin r) (idealMvPowerSeries_2 g) R) (a : matrixSymplecticGroup g R) :
    fromRows w (0 : Matrix (Fin r) (idealMvPowerSeries_2 g) R) * a = fromRows (w * a) 0 := by
  ext (i | i) j <;> simp [Matrix.mul_apply]

theorem fromBlocksEqFromRows_3 {R : Type} [Field R] (P Q D : subalgebraInProof_3 r R) (w : Matrix (Fin r) (idealMvPowerSeries_2 g) R) :
    fromBlocks P Q 0 D * fromRows w (0 : Matrix (Fin r) (idealMvPowerSeries_2 g) R) = fromRows (P * w) 0 := by
  ext (i | i) j <;> simp [Matrix.mul_apply, Fintype.sum_sum_type]

theorem fromRowsEqFromBlocks {R : Type} [Field R] (w : Matrix (Fin r) (idealMvPowerSeries_2 g) R) (v : subringInProof_9 g r R) :
    fromRows w (0 : Matrix (Fin r) (idealMvPowerSeries_2 g) R) * fromCols (0 : subringInProof_9 g r R) v = fromBlocks 0 (w * v) 0 0 := by
  ext (i | i) (j | j) <;> simp [Matrix.mul_apply]

theorem mulEqAdd_82 {R : Type} [Field R] (c c' : R) (a a' : matrixSymplecticGroup g R) (v v' : subringInProof_9 g r R) (S S' : subalgebraInProof_3 r R)
    (ha : SubringIsHomogeneousOneData a) (ha' : SubringIsHomogeneousOneData a') :
    analyticAtIdentity c a v S * analyticAtIdentity c' a' v' S' - analyticAtIdentity c' a' v' S' * analyticAtIdentity c a v S =
      analyticAtIdentity 0 (a * a' - a' * a) (a * v' - a' * v + c' • v - c • v') (bkImpl v v' + (2 * c') • S - (2 * c) • S') := by
  have hInrEqEval : aᵀ * J (Fin g) R = -(J (Fin g) R * a) := eq_neg_of_add_eq_zero_left ha
  have hMulEqEqNegOfAddEqZeroLeft : a'ᵀ * J (Fin g) R = -(J (Fin g) R * a') := eq_neg_of_add_eq_zero_left ha'
  have hlength : -(vᵀ * J (Fin g) R) * a' + (-c) • -(v'ᵀ * J (Fin g) R) -
      (-(v'ᵀ * J (Fin g) R) * a + (-c') • -(vᵀ * J (Fin g) R)) =
      -((a * v' - a' * v + c' • v - c • v')ᵀ * J (Fin g) R) := by
    simp only [transpose_sub, transpose_add, transpose_smul, transpose_mul, Matrix.sub_mul, Matrix.add_mul,
      Matrix.smul_mul, Matrix.mul_assoc, hInrEqEval, hMulEqEqNegOfAddEqZeroLeft, Matrix.neg_mul, Matrix.mul_neg, smul_neg, neg_smul]
    first | module | abel | noncomm_ring
  show reindex (e3Impl g r) (e3Impl g r) _ * reindex (e3Impl g r) (e3Impl g r) _ - reindex (e3Impl g r) (e3Impl g r) _ * reindex (e3Impl g r) (e3Impl g r) _ =
    reindex (e3Impl g r) (e3Impl g r) _
  rw [reindexIdentity_5, reindexIdentity_5, reindexIdentity_7]
  congr 1
  simp only [fromBlocks_multiply]
  rw [sub_eq_add_neg, fromBlocks_neg, fromBlocks_add]
  simp only [fromColsEqZero_3, fromColsIdentity_10, fromColsIdentity_8, fromRowsIdentity_14, fromBlocksEqFromRows_3, fromRowsEqFromBlocks, fromBlocks_multiply]
  congr 1
  · ext i j; simp; abel
  · ext i (j | j) <;> simp [Matrix.mul_smul] <;> ring
  · ext (i | i) j
    · have h1 := congrFun (congrFun hlength i) j
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.neg_apply, smul_eq_mul] at h1
      simp [Matrix.smul_mul] at h1 ⊢
      linear_combination h1
    · simp
  · ext (i | i) (j | j) <;> simp [bkImpl, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc] <;> ring

theorem subringEqZero_6 {R : Type} [Field R] : analyticAtIdentity (0 : R) (0 : matrixSymplecticGroup g R) (0 : subringInProof_9 g r R) 0 = 0 := by
  refine aEqB_82 fun x y => ?_
  simp only [analyticAtIdentity, fromBlocksIdentity_26]
  rcases x with x | x | x <;> rcases y with y | y | y <;> simp

theorem fromBlocksApply_4 {R : Type} [Field R] : SubringIsHomogeneousOneData (0 : matrixSymplecticGroup g R) := by simp [SubringIsHomogeneousOneData]

theorem mulIdentity_927 {R : Type} [Field R] (t c : R) (a : matrixSymplecticGroup g R) (v : subringInProof_9 g r R) (S : subalgebraInProof_3 r R) :
    t • analyticAtIdentity c a v S = analyticAtIdentity (t * c) (t • a) (t • v) (t • S) := by
  have := addIdentity_1279 0 c t 0 a 0 v 0 S
  rw [subringEqZero_6, zero_add] at this
  rw [this]; simp

theorem fromBlocksEqSubring (S : subalgebraInProof_3 r ℚ) :
    fromBlocks 0 (reindex finSumFinEquiv finSumFinEquiv (fromBlocks 0 0 0 S)) 0 0 = analyticAtIdentity (0 : ℚ) 0 (0 : subringInProof_9 g r ℚ) S := by
  refine aEqB_82 fun x y => ?_
  simp only [analyticAtIdentity, fromBlocksIdentity_26]
  rcases x with (x | x) | (x | x) <;> rcases y with (y | y) | (y | y) <;>
    simp [inlIdentity_87, inlEqInr_7, inrEqInl_6, inrIdentity_67, reindex_apply]

theorem iffLieSubalgebraCarrier (𝔲 : Sub r) (A : matrixSymplecticGroup (g + r) ℚ) : A ∈ detNeAlgebraMap g 𝔲 ↔ ∃ S ∈ 𝔲, A = analyticAtIdentity 0 0 0 S := by
  let K : LieSubalgebra ℚ (matrixSymplecticGroup (g + r) ℚ) :=
    { carrier := {A | ∃ S ∈ 𝔲, A = analyticAtIdentity (0 : ℚ) 0 (0 : subringInProof_9 g r ℚ) S}
      add_mem' := by
        rintro _ _ ⟨S, hS, rfl⟩ ⟨S', hS', rfl⟩
        refine ⟨S + S', add_mem hS hS', ?_⟩
        have := addIdentity_1279 (0 : ℚ) 0 1 (0 : matrixSymplecticGroup g ℚ) 0 (0 : subringInProof_9 g r ℚ) 0 S S'
        simpa using this
      zero_mem' := ⟨0, zero_mem _, subringEqZero_6.symm⟩
      smul_mem' := by
        rintro t _ ⟨S, hS, rfl⟩
        refine ⟨t • S, Submodule.smul_mem _ t hS, ?_⟩
        rw [mulIdentity_927]; simp
      lie_mem' := by
        rintro _ _ ⟨S, hS, rfl⟩ ⟨S', hS', rfl⟩
        refine ⟨0, zero_mem _, ?_⟩
        rw [Ring.lie_def, mulEqAdd_82 _ _ _ _ _ _ _ _ fromBlocksApply_4 fromBlocksApply_4]
        simp [bkImpl] }
  have hK : detNeAlgebraMap g 𝔲 = K := by
    apply le_antisymm
    · refine LieSubalgebra.lieSpan_le.2 ?_
      rintro _ ⟨S, hS, rfl⟩
      exact ⟨S, hS, fromBlocksEqSubring S⟩
    · rintro _ ⟨S, hS, rfl⟩
      rw [← fromBlocksEqSubring]
      exact LieSubalgebra.subset_lieSpan ⟨S, hS, rfl⟩
  rw [hK]; rfl

theorem cEqValuationBound (ε : Bool) (𝔥 : Lie g) (B : Submodule ℚ (subringInProof_9 g r ℚ)) (L : Sub r) (hT : ConstVarSaturationData 𝔥 B L) :
    (∀ A, A ∈ mk ε 𝔥 B L ↔ ∃ c, (ε = false → c = 0) ∧ ∃ a ∈ 𝔥, ∃ v ∈ B, ∃ S ∈ L, A = analyticAtIdentity c a v S) ∧
      valuationBound_7 (mk ε 𝔥 B L) = 𝔥 ∧ valuationEqOne_3 (mk ε 𝔥 B L) = B ∧ subInProof_7 (mk ε 𝔥 B L) = L := by
  obtain ⟨hspImpl, -, hav, hbkImpl⟩ := hT
  let K : LieSubalgebra ℚ (matrixSymplecticGroup (g + r) ℚ) :=
    { carrier := {A | ∃ c, (ε = false → c = 0) ∧ ∃ a ∈ 𝔥, ∃ v ∈ B, ∃ S ∈ L, A = analyticAtIdentity c a v S}
      add_mem' := by
        rintro _ _ ⟨c, hc, a, ha, v, hvImpl, S, hS, rfl⟩ ⟨c', hc', a', ha', v', hv', S', hS', rfl⟩
        refine ⟨c + c', fun h => by rw [hc h, hc' h, add_zero], a + a', add_mem ha ha', v + v', add_mem hvImpl hv',
          S + S', add_mem hS hS', ?_⟩
        have := addIdentity_1279 c c' 1 a a' v v' S S'
        simpa using this
      zero_mem' := ⟨0, fun _ => rfl, 0, zero_mem _, 0, zero_mem _, 0, zero_mem _, subringEqZero_6.symm⟩
      smul_mem' := by
        rintro t _ ⟨c, hc, a, ha, v, hvImpl, S, hS, rfl⟩
        refine ⟨t * c, fun h => by rw [hc h, mul_zero], t • a, 𝔥.smul_mem t ha, t • v, Submodule.smul_mem _ t hvImpl,
          t • S, Submodule.smul_mem _ t hS, ?_⟩
        exact mulIdentity_927 t c a v S
      lie_mem' := by
        rintro _ _ ⟨c, hc, a, ha, v, hvImpl, S, hS, rfl⟩ ⟨c', hc', a', ha', v', hv', S', hS', rfl⟩
        refine ⟨0, fun _ => rfl, a * a' - a' * a, ?_, a * v' - a' * v + c' • v - c • v', ?_,
          bkImpl v v' + (2 * c') • S - (2 * c) • S', ?_, ?_⟩
        · have := 𝔥.lie_mem ha ha'
          rwa [Ring.lie_def] at this
        · exact sub_mem (add_mem (sub_mem (hav a ha v' hv') (hav a' ha' v hvImpl)) (Submodule.smul_mem _ _ hvImpl))
            (Submodule.smul_mem _ _ hv')
        · exact sub_mem (add_mem (hbkImpl v hvImpl v' hv') (Submodule.smul_mem _ _ hS)) (Submodule.smul_mem _ _ hS')
        · rw [Ring.lie_def]
          exact mulEqAdd_82 c c' a a' v v' S S' (hspImpl a ha) (hspImpl a' ha') }
  have hK : mk ε 𝔥 B L = K := by
    apply le_antisymm
    · exact LieSubalgebra.lieSpan_le.2 fun A hA => hA
    · intro A hA
      exact LieSubalgebra.subset_lieSpan hA
  have hmem : ∀ A, A ∈ mk ε 𝔥 B L ↔ ∃ c, (ε = false → c = 0) ∧ ∃ a ∈ 𝔥, ∃ v ∈ B, ∃ S ∈ L, A = analyticAtIdentity c a v S := by
    intro A; rw [hK]; rfl
  refine ⟨hmem, ?_, ?_, ?_⟩
  · have hsetImpl : {a | analyticAtIdentity (0 : ℚ) a (0 : subringInProof_9 g r ℚ) 0 ∈ mk ε 𝔥 B L} = (𝔥 : Set (matrixSymplecticGroup g ℚ)) := by
      ext a
      simp only [Set.mem_setOf_eq, hmem, SetLike.mem_coe]
      constructor
      · rintro ⟨c, -, a', ha', v, -, S, -, h⟩
        rw [(iffFromBlocksFromCols _ _ _ _ _ _ _ _).1 h |>.2.1]; exact ha'
      · intro ha; exact ⟨0, fun _ => rfl, a, ha, 0, zero_mem _, 0, zero_mem _, rfl⟩
    show LieSubalgebra.lieSpan ℚ _ {a | analyticAtIdentity (0 : ℚ) a (0 : subringInProof_9 g r ℚ) 0 ∈ mk ε 𝔥 B L} = 𝔥
    rw [hsetImpl, LieSubalgebra.lieSpan_eq]
  · have hsetImpl : {v | analyticAtIdentity (0 : ℚ) (0 : matrixSymplecticGroup g ℚ) v 0 ∈ mk ε 𝔥 B L} = (B : Set (subringInProof_9 g r ℚ)) := by
      ext v
      simp only [Set.mem_setOf_eq, hmem, SetLike.mem_coe]
      constructor
      · rintro ⟨c, -, a', -, v', hv', S, -, h⟩
        rw [(iffFromBlocksFromCols _ _ _ _ _ _ _ _).1 h |>.2.2.1]; exact hv'
      · intro hvImpl; exact ⟨0, fun _ => rfl, 0, zero_mem _, v, hvImpl, 0, zero_mem _, rfl⟩
    show Submodule.span ℚ {v | analyticAtIdentity (0 : ℚ) (0 : matrixSymplecticGroup g ℚ) v 0 ∈ mk ε 𝔥 B L} = B
    rw [hsetImpl, Submodule.span_eq]
  · have hsetImpl : {S | analyticAtIdentity (0 : ℚ) (0 : matrixSymplecticGroup g ℚ) (0 : subringInProof_9 g r ℚ) S ∈ mk ε 𝔥 B L} = (L : Set (subalgebraInProof_3 r ℚ)) := by
      ext S
      simp only [Set.mem_setOf_eq, hmem, SetLike.mem_coe]
      constructor
      · rintro ⟨c, -, a', -, v', -, S', hS', h⟩
        rw [(iffFromBlocksFromCols _ _ _ _ _ _ _ _).1 h |>.2.2.2]; exact hS'
      · intro hS; exact ⟨0, fun _ => rfl, 0, zero_mem _, 0, zero_mem _, S, hS, rfl⟩
    show Submodule.span ℚ {S | analyticAtIdentity (0 : ℚ) (0 : matrixSymplecticGroup g ℚ) (0 : subringInProof_9 g r ℚ) S ∈ mk ε 𝔥 B L} = L
    rw [hsetImpl, Submodule.span_eq]

def matrixInProof_888 (g r : ℕ) (R : Type) [Field R] : Matrix (idealMvPowerSeries_2 g ⊕ (Fin r ⊕ Fin r)) (idealMvPowerSeries_2 g ⊕ (Fin r ⊕ Fin r)) R :=
  fromBlocks (J (Fin g) R) 0 0 (fromBlocks (0 : subalgebraInProof_3 r R) (-1) 1 0)

theorem addEqMatrix_7 {R : Type} [Field R] (x y : idealMvPowerSeries_2 g ⊕ (Fin r ⊕ Fin r)) :
    J (Fin (g + r)) R (e3Impl g r x) (e3Impl g r y) = matrixInProof_888 g r R x y := by
  have hNeInProof : ∀ (i : Fin g) (j : Fin r), Fin.castAdd r i ≠ Fin.natAdd g j := fun i j h => by
    have := congrArg Fin.val h; simp at this; omega
  have hne' : ∀ (i : Fin g) (j : Fin r), Fin.natAdd g j ≠ Fin.castAdd r i := fun i j h => hNeInProof i j h.symm
  rcases x with (x | x) | (x | x) <;> rcases y with (y | y) | (y | y) <;>
    simp [matrixInProof_888, J, inlIdentity_87, inlEqInr_7, inrEqInl_6, inrIdentity_67, Matrix.one_apply, hNeInProof, hne']

theorem addEqReindex {R : Type} [Field R] : J (Fin (g + r)) R = reindex (e3Impl g r) (e3Impl g r) (matrixInProof_888 g r R) :=
  aEqB_82 fun x y => by rw [addEqMatrix_7]; simp [reindex_apply]

theorem reindexIffMatrix {R : Type} [Field R] (X : Matrix (idealMvPowerSeries_2 g ⊕ (Fin r ⊕ Fin r)) (idealMvPowerSeries_2 g ⊕ (Fin r ⊕ Fin r)) R) :
    SubringIsHomogeneousOneData (reindex (e3Impl g r) (e3Impl g r) X) ↔ Xᵀ * matrixInProof_888 g r R + matrixInProof_888 g r R * X = 0 := by
  unfold SubringIsHomogeneousOneData
  rw [addEqReindex, transpose_reindex, reindexIdentity_5, reindexIdentity_5]
  constructor
  · intro h
    have h2 : reindex (e3Impl g r) (e3Impl g r) (Xᵀ * matrixInProof_888 g r R + matrixInProof_888 g r R * X) = reindex (e3Impl g r) (e3Impl g r) 0 := by
      have e0 : (reindex (e3Impl g r) (e3Impl g r)) (0 : Matrix (idealMvPowerSeries_2 g ⊕ (Fin r ⊕ Fin r)) (idealMvPowerSeries_2 g ⊕ (Fin r ⊕ Fin r)) R) = 0 := by
        ext i j; simp [reindex_apply]
      rw [e0, ← h]; ext i j; simp [reindex_apply]
    exact (reindex (e3Impl g r) (e3Impl g r)).injective h2
  · intro h
    have h2 : reindex (e3Impl g r) (e3Impl g r) (Xᵀ * matrixInProof_888 g r R) + reindex (e3Impl g r) (e3Impl g r) (matrixInProof_888 g r R * X) =
        reindex (e3Impl g r) (e3Impl g r) (Xᵀ * matrixInProof_888 g r R + matrixInProof_888 g r R * X) := by ext i j; simp [reindex_apply]
    rw [h2, h]; ext i j; simp [reindex_apply]

theorem jTransposeReindex {R : Type} [Field R] (c : R) (a : matrixSymplecticGroup g R) (v : subringInProof_9 g r R) (S : subalgebraInProof_3 r R)
    (ha : SubringIsHomogeneousOneData a) (hS : S.IsSymm) : SubringIsHomogeneousOneData (analyticAtIdentity c a v S) := by
  have hJImpl : ∀ m i, J (Fin g) R m i = -J (Fin g) R i m := fun m i => by
    have := congrFun (congrFun (J_transpose (Fin g) R) i) m
    simpa using this
  show SubringIsHomogeneousOneData (reindex (e3Impl g r) (e3Impl g r) _)
  rw [reindexIffMatrix, matrixInProof_888, fromBlocks_transpose, fromBlocks_multiply, fromBlocks_multiply, fromBlocks_add]
  rw [show (0 : Matrix (idealMvPowerSeries_2 g ⊕ (Fin r ⊕ Fin r)) (idealMvPowerSeries_2 g ⊕ (Fin r ⊕ Fin r)) R) = fromBlocks 0 0 0 0 from
    fromBlocks_zero.symm]
  congr 1
  · simpa [SubringIsHomogeneousOneData] using ha
  · ext i (j | j)
    · simp [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply]
    · simp [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply]
      have hJ' : ∀ m, J (Fin g) R m i = -J (Fin g) R i m := fun m => hJImpl m i
      simp only [hJ', mul_neg, Finset.sum_neg_distrib]
      simp only [mul_comm (J (Fin g) R i _)]
      ring
  · ext (i | i) j <;> simp [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply] <;> ring
  · have hS' : ∀ i j, S j i = S i j := fun i j => by
      have := congrFun (congrFun hS i) j; simpa using this
    ext (i | i) (j | j) <;> simp [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply, hS', eq_comm] <;> ring

theorem lowEqInr_2 {R : Type} [Field R] (M : matrixSymplecticGroup (g + r) R) (j : Fin r) (x : idealMvPowerSeries_2 g ⊕ (Fin r ⊕ Fin r)) :
    (M *ᵥ low R g j) (e3Impl g r x) = M (e3Impl g r x) (e3Impl g r (Sum.inr (Sum.inl j))) := by
  simp [Matrix.mulVec, dotProduct, low, Pi.single_apply, inrEqInl_6]

theorem lowIdentity_23 {R : Type} [Field R] (c : R) (a : matrixSymplecticGroup g R) (v : subringInProof_9 g r R) (S : subalgebraInProof_3 r R) (j : Fin r) :
    analyticAtIdentity c a v S *ᵥ low R g j = -c • low R g j := by
  funext i
  obtain ⟨x, rfl⟩ := (e3Impl g r).surjective i
  rw [lowEqInr_2, Pi.smul_apply, smul_eq_mul]
  have hl : low R g j (e3Impl g r x) = if x = Sum.inr (Sum.inl j) then 1 else 0 := by
    rw [show low R g j = Pi.single (e3Impl g r (Sum.inr (Sum.inl j))) 1 from rfl, Pi.single_apply]
    simp only [(e3Impl g r).injective.eq_iff]
  rw [hl]
  simp only [analyticAtIdentity, fromBlocksIdentity_26]
  rcases x with x | x | x <;> simp [Matrix.one_apply, eq_comm] <;> (try (split_ifs <;> simp))

theorem isSymmIdentity_3 {R : Type} [Field R] (A : matrixSymplecticGroup (g + r) R) (c : R) (hA : SubringIsHomogeneousOneData A)
    (hlowImpl : ∀ j, A *ᵥ low R g j = -c • low R g j) : ∃ a v S, SubringIsHomogeneousOneData a ∧ S.IsSymm ∧ A = analyticAtIdentity c a v S := by
  have hJImpl : ∀ m i, J (Fin g) R m i = -J (Fin g) R i m := fun m i => by
    have := congrFun (congrFun (J_transpose (Fin g) R) i) m
    simpa using this
  set X : Matrix (idealMvPowerSeries_2 g ⊕ (Fin r ⊕ Fin r)) (idealMvPowerSeries_2 g ⊕ (Fin r ⊕ Fin r)) R := A.submatrix (e3Impl g r) (e3Impl g r) with hX
  have modInProof : A = reindex (e3Impl g r) (e3Impl g r) X := by ext i j; simp [hX, reindex_apply]
  have hspImpl : Xᵀ * matrixInProof_888 g r R + matrixInProof_888 g r R * X = 0 := (reindexIffMatrix X).1 (modInProof ▸ hA)
  have hcol : ∀ x j, X x (Sum.inr (Sum.inl j)) = if x = Sum.inr (Sum.inl j) then -c else 0 := fun x j => by
    have h1 := congrFun (hlowImpl j) (e3Impl g r x)
    rw [lowEqInr_2, Pi.smul_apply, smul_eq_mul] at h1
    have hl : low R g j (e3Impl g r x) = if x = Sum.inr (Sum.inl j) then 1 else 0 := by
      rw [show low R g j = Pi.single (e3Impl g r (Sum.inr (Sum.inl j))) 1 from rfl, Pi.single_apply]
      simp only [(e3Impl g r).injective.eq_iff]
    rw [hl] at h1
    simp only [hX, Matrix.submatrix_apply]
    rw [h1]; split_ifs <;> simp
  rw [← Matrix.fromBlocks_toBlocks X, matrixInProof_888, fromBlocks_transpose, fromBlocks_multiply, fromBlocks_multiply,
    fromBlocks_add] at hspImpl
  simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add] at hspImpl
  rw [show (0 : Matrix (idealMvPowerSeries_2 g ⊕ (Fin r ⊕ Fin r)) (idealMvPowerSeries_2 g ⊕ (Fin r ⊕ Fin r)) R) = fromBlocks 0 0 0 0 from
    fromBlocks_zero.symm, Matrix.fromBlocks_inj] at hspImpl
  obtain ⟨e1, e2, -, e4⟩ := hspImpl
  refine ⟨X.toBlocks₁₁, Matrix.of fun i j => X (Sum.inl i) (Sum.inr (Sum.inr j)),
    Matrix.of fun i j => X (Sum.inr (Sum.inl i)) (Sum.inr (Sum.inr j)), e1, ?_, ?_⟩
  · ext i j
    have h := congrFun (congrFun e4 (Sum.inr i)) (Sum.inr j)
    simp [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply, Matrix.toBlocks₂₂] at h
    show X (Sum.inr (Sum.inl j)) (Sum.inr (Sum.inr i)) = X (Sum.inr (Sum.inl i)) (Sum.inr (Sum.inr j))
    linear_combination -h
  · rw [modInProof]
    show reindex (e3Impl g r) (e3Impl g r) X = reindex (e3Impl g r) (e3Impl g r) _
    congr 1
    ext (x | x | x) (y | y | y)
    · rfl
    · rw [hcol]; simp [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.fromCols_apply_inl, Matrix.fromCols_apply_inr, Matrix.fromRows_apply_inl, Matrix.fromRows_apply_inr]
    · rfl
    · have h := congrFun (congrFun e2 y) (Sum.inr x)
      simp [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply, Matrix.toBlocks₂₁, Matrix.toBlocks₁₂] at h
      simp [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.fromCols_apply_inl, Matrix.fromCols_apply_inr, Matrix.fromRows_apply_inl, Matrix.fromRows_apply_inr]
      have hJ' : ∀ m, J (Fin g) R y m = -J (Fin g) R m y := fun m => hJImpl y m
      simp only [hJ', mul_neg, neg_mul, Finset.sum_neg_distrib] at h
      simp only [mul_comm (J (Fin g) R _ y)] at h ⊢
      linear_combination -h
    · rw [hcol]
      rcases eq_or_ne x y with rfl | hxy
      · simp [Matrix.one_apply, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.fromCols_apply_inl, Matrix.fromCols_apply_inr, Matrix.fromRows_apply_inl, Matrix.fromRows_apply_inr]
      · simp [Matrix.one_apply, hxy, Ne.symm hxy, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.fromCols_apply_inl, Matrix.fromCols_apply_inr, Matrix.fromRows_apply_inl, Matrix.fromRows_apply_inr]
    · rfl
    · have h := congrFun (congrFun e2 y) (Sum.inl x)
      simp [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply, Matrix.toBlocks₂₁, Matrix.toBlocks₁₂, hcol] at h
      simp [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.fromCols_apply_inl, Matrix.fromCols_apply_inr, Matrix.fromRows_apply_inl, Matrix.fromRows_apply_inr]
      linear_combination h
    · rw [hcol]; simp [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.fromCols_apply_inl, Matrix.fromCols_apply_inr, Matrix.fromRows_apply_inl, Matrix.fromRows_apply_inr]
    · have h := congrFun (congrFun e4 (Sum.inl x)) (Sum.inr y)
      simp [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply, Matrix.toBlocks₂₂, hcol] at h
      simp [Matrix.one_apply, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.fromCols_apply_inl, Matrix.fromCols_apply_inr, Matrix.fromRows_apply_inl, Matrix.fromRows_apply_inr]
      split_ifs at h ⊢ <;> linear_combination -h

theorem addIdentityIsSymm : SubringSubalgebraCondition := by
  intro g r
  refine ⟨fun R _ c c' t a a' v v' S S' => ⟨addIdentity_1279 c c' t a a' v v' S S', iffFromBlocksFromCols c c' a a' v v' S S',
    coeffMembershipEqA_3 c a v S, isSymmInProof_26 v v', fun ha ha' => mulEqAdd_82 c c' a a' v v' S S' ha ha'⟩,
    fun R _ A c => ⟨fun h => isSymmIdentity_3 A c h.1 h.2, ?_⟩, fun 𝔲 A => iffLieSubalgebraCarrier 𝔲 A, fun ε 𝔥 B L hT => cEqValuationBound ε 𝔥 B L hT⟩
  rintro ⟨a, v, S, ha, hS, rfl⟩
  exact ⟨jTransposeReindex c a v S ha hS, lowIdentity_23 c a v S⟩

end OptimalSubvarieties
