import P.TranscendenceValuations.SmoothHypersurfaceCharts.Local3

noncomputable section
open Matrix
namespace ProjectiveVarieties.K
namespace CharZeroSubmoduleCondition
variable {E L ι σ τ ρ : Type} [Field E] [Field L] [Fintype ι] [DecidableEq ι] [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ]
  [Fintype ρ] [DecidableEq ρ] {v : AbsoluteValue L ℝ}

theorem univMembership {O : Subring L} {M : Matrix ι ι L} (h : ∀ i j, M i j ∈ O) : M.det ∈ O := by
  rw [det_apply']
  exact sum_mem fun _ _ => mul_mem (intCast_mem _ _) (prod_mem fun _ _ => h _ _)
omit [Fintype ι] [DecidableEq ι] [DecidableEq σ] [Fintype τ] [DecidableEq τ] in
theorem mulMemO {O : Subring L} {M : Matrix ι σ L} {M' : Matrix σ τ L} (h : ∀ i j, M i j ∈ O) (h' : ∀ i j, M' i j ∈ O) (i j) : (M * M') i j ∈ O :=
  sum_mem fun _ _ => mul_mem (h _ _) (h' _ _)
theorem fMembership_18 {F : Subfield L} {M : Matrix ι ι L} (h : ∀ i j, M i j ∈ F) (i j) : M⁻¹ i j ∈ F := by
  rw [inv_def, Ring.inverse_eq_inv, Matrix.smul_apply, adjugate_apply]
  refine mul_mem (inv_mem (univMembership (O := F.toSubring) h)) (univMembership (O := F.toSubring) fun a b => ?_)
  rw [updateRow_apply, Pi.single_apply]
  split_ifs
  exacts [one_mem _, zero_mem _, h a b]

def int (sumLeMul : IsNonarchimedean v) : Subring L where
  carrier := {x | v x ≤ 1}
  mul_mem' a b := (v.map_mul _ _).trans_le (mul_le_one₀ a (v.nonneg _) b)
  one_mem' := v.map_one.le
  add_mem' a b := (sumLeMul _ _).trans (max_le a b)
  zero_mem' := v.map_zero.trans_le zero_le_one
  neg_mem' a := (v.map_neg _).trans_le a

theorem valuationEqOne_15 {x y : L} (a : v x ≤ 1) (b : v y ≤ 1) (h : v (x * y) = 1) : v x = 1 ∧ v y = 1 := by
  rw [v.map_mul] at h
  constructor <;> nlinarith [v.nonneg x, v.nonneg y]

theorem fromBlocksInProof_13 {k : Matrix ι ι L} {k' : Matrix σ σ L} (h : SubgroupZModFinrankIdentityCondition v k) (h' : SubgroupZModFinrankIdentityCondition v k') : SubgroupZModFinrankIdentityCondition v (fromBlocks k 0 0 k') :=
  ⟨by rintro (i | i) (j | j) <;> simp [h.1, h'.1], by rw [det_fromBlocks_zero₂₁, v.map_mul, h.2, h'.2, one_mul]⟩
theorem matrixInProof_723 : SubgroupZModFinrankIdentityCondition v (1 : Matrix ι ι L) := ⟨fun i j => by rw [one_apply]; split_ifs <;> simp, by simp⟩
theorem detTranspose {k : Matrix ι ι L} (h : SubgroupZModFinrankIdentityCondition v k) : SubgroupZModFinrankIdentityCondition v kᵀ := ⟨fun i j => h.1 j i, by rw [det_transpose, h.2]⟩

omit [DecidableEq ι] [DecidableEq τ] in
theorem submatrixIdentity_3 (X : Matrix ι σ L) (e : τ → ι) (h : ∀ i ∉ Set.range e, X i = 0) : idealEqLog v X = idealEqLog v (X.submatrix e id) := by
  have n : ∀ {ι : Type} (X : Matrix ι σ L), 0 ≤ idealEqLog v X := fun X => Real.iSup_nonneg fun _ => v.nonneg _
  refine le_antisymm (Real.iSup_le (fun I => ?_) (n _)) (Real.iSup_le (fun I => le_ciSup_of_le (Finite.bddAbove_range _) (e ∘ I) le_rfl) (n _))
  by_cases c : ∀ s, I s ∈ Set.range e
  · choose J hJImpl using c
    obtain rfl : e ∘ J = I := funext hJImpl
    exact le_ciSup_of_le (Finite.bddAbove_range _) J le_rfl
  · obtain ⟨s, c⟩ := not_forall.1 c
    rw [det_eq_zero_of_row_eq_zero s (congrFun (h _ c)), v.map_zero]
    exact n _

theorem isAdicCompleteIdeal_3 {S : Matrix ι σ E} (h : LinearIndependent E Sᵀ) : ∃ (q : ℕ) (S' : Matrix ι (Fin q) E) (h' : Matrix (σ ⊕ Fin q) ι E),
    fromCols S S' * h' = 1 ∧ h' * fromCols S S' = 1 ∧ Nonempty (σ ⊕ Fin q ≃ ι) := by
  obtain ⟨N, c⟩ := (Submodule.span E (Set.range Sᵀ)).exists_isCompl
  let B := ((Module.Basis.span h).prod (Module.finBasis E N)).map (Submodule.prodEquivOfIsCompl _ _ c)
  have e : fromCols S (of fun i j => B (.inr j) i) = (Pi.basisFun E ι).toMatrix B := by
    ext i (j | j) <;> simp [Module.Basis.toMatrix_apply, B]
    exact (congrFun (congrArg Subtype.val (Module.Basis.span_apply h j)) i).symm
  exact ⟨_, _, B.toMatrix (Pi.basisFun E ι), e ▸ Module.Basis.toMatrix_mul_toMatrix_flip _ _, e ▸ Module.Basis.toMatrix_mul_toMatrix_flip _ _,
    ⟨B.indexEquiv (Pi.basisFun E ι)⟩⟩

omit [DecidableEq ι] in
theorem linearIndependentAdjoin {S : Matrix ι σ E} {S' : Matrix σ ι E} (h : S' * S = 1) : LinearIndependent E Sᵀ :=
  mulVec_injective_iff.1 (Function.LeftInverse.injective (g := S'.mulVec) fun x => by rw [mulVec_mulVec, h, one_mulVec])
theorem left {S : Matrix ι σ E} (h : LinearIndependent E Sᵀ) : ∃ S' : Matrix σ ι E, S' * S = 1 := by
  obtain ⟨q, S', h', -, e, -⟩ := isAdicCompleteIdeal_3 h
  exact ⟨h'.toRows₁, Matrix.ext fun i j => (congrFun (congrFun e (.inl i)) (.inl j)).trans (by simp [one_apply])⟩

variable (lo : LocalImpl) (sumLeMul : IsNonarchimedean v)
include lo sumLeMul
theorem mulIdentity_16 {k : Matrix ι ι L} (h : SubgroupZModFinrankIdentityCondition v k) (S : Matrix ι σ L) : idealEqLog v (k * S) = idealEqLog v S := (((lo L ι σ Unit v sumLeMul).1 k S 1).1 h).1
theorem matrixRange {k : Matrix ι ι L} (h : SubgroupZModFinrankIdentityCondition v k) : SubgroupZModFinrankIdentityCondition v k⁻¹ := (((lo L ι ι Unit v sumLeMul).1 k 1 1).1 h).2.1
theorem mulEqZero (S : Matrix ι σ L) (f : σ → ι) (h : ∀ i ∉ Set.range f, S i = 0) : idealEqLog v S = v (S.submatrix f id).det :=
  ((lo L ι σ Unit v sumLeMul).1 1 S 1).2.2.2 f h
theorem detIdentity (S : Matrix ι ι L) : idealEqLog v S = v S.det := mulEqZero lo sumLeMul S id fun i n => (n ⟨i, rfl⟩).elim

theorem matrixEqSubmodule (F : Subfield L) (η : σ ⊕ τ ≃ ι) {g : Matrix ι (σ ⊕ τ) L} (h : ∀ i j, g i j ∈ F) : ∃ (k : Matrix (σ ⊕ τ) (σ ⊕ τ) L) (a : _) (b : _) (c : _),
    g.submatrix η id = k * fromBlocks a b 0 c ∧ SubgroupZModFinrankIdentityCondition v k ∧ ∀ i j, k i j ∈ F := by
  obtain ⟨k, b, e, u, -, -, m⟩ := (lo L _ ι Unit v sumLeMul).2 F (fun _ => ()) (Sum.elim 1 0) (g.submatrix η id) (fun _ _ n => (n rfl).elim) fun _ _ => h _ _
  refine ⟨k, b.toBlocks₁₁, b.toBlocks₁₂, b.toBlocks₂₂, ?_, u, fun i j => (m i j).1⟩
  rw [e, ← show b.toBlocks₂₁ = 0 from Matrix.ext fun i j => (m (.inr i) (.inl j)).2.2 one_pos, fromBlocks_toBlocks]

theorem mulEqFromBlocks_3 (a : Matrix ρ ρ L) (b : Matrix ρ σ L) (X : Matrix ι σ L) (η : σ ⊕ τ ≃ ι) : idealEqLog v a * idealEqLog v X = idealEqLog v (fromBlocks a b 0 X) := by
  obtain ⟨k, x, y, z, e, u, -⟩ := matrixEqSubmodule lo sumLeMul ⊤ η (g := fromCols X 0) fun _ _ => trivial
  have e : X.submatrix η id = k * fromRows x (0 : Matrix τ σ L) := Matrix.ext fun i j => (congrFun (congrFun e i) (.inl j)).trans (by simp [mul_apply])
  have : (fromBlocks a b 0 X).submatrix (Sum.map id η) id = fromBlocks (1 : Matrix ρ ρ L) 0 0 k * fromBlocks a b 0 (fromRows x (0 : Matrix τ σ L)) := by
    simp only [fromBlocks_multiply, Matrix.one_mul, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add, ← e]
    ext (i | i) (j | j) <;> rfl
  rw [submatrixIdentity_3 X η fun i n => (n (η.surjective i)).elim, submatrixIdentity_3 _ (Sum.map id η) fun i n => (n (Function.surjective_id.sumMap η.surjective i)).elim,
    this, e, mulIdentity_16 lo sumLeMul u, mulIdentity_16 lo sumLeMul (fromBlocksInProof_13 matrixInProof_723 u), detIdentity lo sumLeMul, mulEqZero lo sumLeMul _ .inl (by rintro (i | i) n; exacts [(n ⟨i, rfl⟩).elim, rfl]),
    mulEqZero lo sumLeMul _ (Sum.map id .inl) (by
      rintro (i | i | i) n
      exacts [(n ⟨.inl i, rfl⟩).elim, (n ⟨.inr i, rfl⟩).elim, funext (by rintro (j | j) <;> rfl)]), ← v.map_mul, ← det_fromBlocks_zero₂₁ a b]
  congr 2
  ext (i | i) (j | j) <;> rfl

theorem evalIdentity_3 {M M' : Matrix ι (σ ⊕ τ) L} (η : σ ⊕ τ ≃ ι) (h : M'ᵀ * M = 1) : idealEqLog v M.toCols₁ * idealEqLog v M' = idealEqLog v M'.toCols₂ := by
  obtain ⟨k, x, y, z, e, u, -⟩ := matrixEqSubmodule lo sumLeMul ⊤ η (g := M) fun _ _ => trivial
  have s : ∀ {ρ : Type} [Fintype ρ] [DecidableEq ρ] (X : Matrix ι ρ L), idealEqLog v X = idealEqLog v (X.submatrix η id) := fun X =>
    submatrixIdentity_3 X η fun i n => (n (η.surjective i)).elim
  have e1 : M.toCols₁.submatrix η id = k * fromRows x (0 : Matrix τ σ L) := Matrix.ext fun i j => (congrFun (congrFun e i) (.inl j)).trans (by simp [mul_apply])
  obtain ⟨b, hb⟩ : ∃ b, b = kᵀ * M'.submatrix η id := ⟨_, rfl⟩
  have p : bᵀ * fromBlocks x y 0 z = 1 := by
    rw [hb, transpose_mul, transpose_transpose, Matrix.mul_assoc, ← e, transpose_submatrix, submatrix_mul_equiv, h, submatrix_id_id]
  rw [← fromBlocks_toBlocks b, fromBlocks_transpose, fromBlocks_multiply, ← fromBlocks_one, fromBlocks_inj] at p
  simp only [Matrix.mul_zero, add_zero] at p
  have q : b.toBlocks₁₂ = 0 := transpose_eq_zero.1 (by
    rw [← Matrix.mul_one b.toBlocks₁₂ᵀ, ← mul_eq_one_comm.1 p.1, ← Matrix.mul_assoc, p.2.2.1, Matrix.zero_mul])
  have d := congrArg det p.1
  rw [s, s M', s M'.toCols₂, e1, mulIdentity_16 lo sumLeMul u, ← mulIdentity_16 lo sumLeMul (detTranspose u) (M'.submatrix η id), ← mulIdentity_16 lo sumLeMul (detTranspose u) (M'.toCols₂.submatrix η id), ← hb,
    show kᵀ * M'.toCols₂.submatrix η id = b.toCols₂ from hb ▸ rfl, detIdentity lo sumLeMul b, mulEqZero lo sumLeMul _ .inl (by rintro (i | i) n; exacts [(n ⟨i, rfl⟩).elim, rfl]),
    mulEqZero lo sumLeMul _ .inr (by rintro (i | i) n; exacts [congrFun q i, (n ⟨i, rfl⟩).elim]), ← v.map_mul]
  rw [det_mul, det_transpose, det_one, mul_comm] at d
  exact congrArg v ((congrArg (x.det * det ·) (fromBlocks_toBlocks b).symm).trans (by
    simp only [q, det_fromBlocks_zero₁₂, ← mul_assoc, d, one_mul]; rfl))

omit sumLeMul
variable [CharZero E] [IsAlgClosed L] {A : AbsoluteValueIsNonarchimedeanNatData E L}
theorem addEqG (dl : SubmoduleBddAboveCondition) {ι' σ' : Type} [Fintype ι'] [DecidableEq ι'] [Fintype σ'] [DecidableEq σ'] {g : A.P → Matrix ι ι L} {g' : A.P → Matrix ι' ι' L}
    {g'' : A.P → Matrix ρ ρ L} (b : DetCondition_3 A g) (b' : DetCondition_3 A g') {S : Matrix ι σ E} {S' : Matrix ι' σ' E} {S'' : Matrix ρ τ E}
    (l : LinearIndependent E Sᵀ) (l' : LinearIndependent E S'ᵀ) (h : ∀ p, idealEqLog (A.v p) (g p * S.map (A.e p)) * idealEqLog (A.v p) (g' p * S'.map (A.e p)) =
      idealEqLog (A.v p) (g'' p * S''.map (A.e p))) : asIdealEqP A g S + asIdealEqP A g' S' = asIdealEqP A g'' S'' := by
  have pos : ∀ {ι σ : Type} [Fintype ι] [DecidableEq ι] [Fintype σ] [DecidableEq σ] {g : A.P → Matrix ι ι L} {S : Matrix ι σ E}, DetCondition_3 A g →
      LinearIndependent E Sᵀ → ∀ p, idealEqLog (A.v p) (g p * S.map (A.e p)) ≠ 0 := fun {ι σ _ _ _ _ g S} b l p => by
    obtain ⟨T, e⟩ := left l
    refine (((lo L ι σ Unit _ (A.sumLeMul p)).1 1 _ 1).2.2.1 (linearIndependentAdjoin (S' := T.map (A.e p) * (g p)⁻¹) ?_)).ne'
    rw [Matrix.mul_assoc, nonsing_inv_mul_cancel_left _ _ (b.1 p).isUnit, ← Matrix.map_mul, e, Matrix.map_one _ (map_zero _) (map_one _)]
  obtain ⟨_, -, -, f⟩ := dl E L ι A g b
  obtain ⟨_, -, -, f'⟩ := dl E L ι' A g' b'
  rw [asIdealEqP, asIdealEqP, asIdealEqP, ← neg_add, ← finsum_add_distrib (f _ S l).2 (f' _ S' l').2]
  exact congrArg _ (finsum_congr fun p => by rw [← h, Real.log_mul (pos b l p) (pos b' l' p)])

omit lo [CharZero E] [IsAlgClosed L] [DecidableEq ι] in
theorem finrankStrictBound (g : A.P → Matrix ι ι L) (S : Matrix ι (Fin 0) E) : asIdealEqP A g S = 0 := by simp [asIdealEqP, idealEqLog]
omit lo [CharZero E] [IsAlgClosed L] [DecidableEq ι] [DecidableEq ρ] in
theorem supportEqUpdate {g : A.P → Matrix ι ι L} {g' : A.P → Matrix ρ ρ L} {S : Matrix ι σ E} {S' : Matrix ρ σ E}
    (h : ∀ p, idealEqLog (A.v p) (g p * S.map (A.e p)) = idealEqLog (A.v p) (g' p * S'.map (A.e p))) : asIdealEqP A g S = asIdealEqP A g' S' := by simp only [asIdealEqP, h]
end CharZeroSubmoduleCondition
open CharZeroSubmoduleCondition

set_option maxHeartbeats 800000 in
theorem localInProof_3 : LocalImpl → SubmoduleBddAboveCondition → FiniteDimensionalSubmoduleCondition → ArithmeticCondition := by
  intro lo dl ex E L ι _ _ _ _ _ _ A g factorialBoundIdentity F hF
  obtain ⟨δ, valuationLePow, smImpl, hδ⟩ := dl E L ι A g factorialBoundIdentity
  obtain ⟨N, ε, ε0, hN⟩ := ex E _ δ valuationLePow smImpl
  obtain ⟨s, H, l, rfl⟩ : ∃ (s : ℕ) (H : Matrix ι (Fin s) E), LinearIndependent E Hᵀ ∧ LinearMap.range H.mulVecLin = N :=
    ⟨_, (of (N.subtype ∘ Module.finBasis E N))ᵀ, (Module.finBasis E N).linearIndependent.map' _ N.ker_subtype, (range_mulVecLin _).trans (by
      show Submodule.span E (Set.range (N.subtype ∘ Module.finBasis E N)) = N
      rw [Set.range_comp, ← Submodule.map_span, Module.Basis.span_eq, Submodule.map_subtype_top])⟩
  replace hδ : ∀ {σ : Type} [Fintype σ] [DecidableEq σ] {S : Matrix ι σ E}, LinearIndependent E Sᵀ → asIdealEqP A g S = δ (LinearMap.range S.mulVecLin) :=
    fun l => (hδ _ _ l).1.trans (congrArg δ (range_mulVecLin _).symm)
  obtain ⟨r, H', h', e1, e2, ⟨η⟩⟩ := isAdicCompleteIdeal_3 l
  choose k a b c e u m using fun p => matrixEqSubmodule lo (A.sumLeMul p) (F p) η (g := g p * (fromCols H H').map (A.e p))
    (mulMemO (O := (F p).toSubring) (hF p).2 fun i j => (hF p).1 _)
  have isUnitDet_3 := fun p => Ne.isUnit fun z : (k p).det = 0 => by simpa [z] using (u p).2
  have dt : ∀ p, (k p).det * ((a p).det * (c p).det) * ((h'.map (A.e p)).submatrix id η).det = (g p).det := fun p => by
    rw [← det_fromBlocks_zero₂₁ _ (b p), ← det_mul, ← e, ← det_mul, ← submatrix_mul _ _ _ _ _ Function.bijective_id, Matrix.mul_assoc, ← Matrix.map_mul, e1,
      Matrix.map_one _ (map_zero _) (map_one _), Matrix.mul_one, det_submatrix_equiv_self]
  have totalDegreeIffEval := fun p => mul_ne_zero_iff.1 (right_ne_zero_of_mul (left_ne_zero_of_mul ((dt p).trans_ne (factorialBoundIdentity.1 p))))
  have singleMembership : {p | ¬ (SubgroupZModFinrankIdentityCondition (A.v p) (a p) ∧ SubgroupZModFinrankIdentityCondition (A.v p) (c p))}.Finite := (factorialBoundIdentity.2.union (Set.finite_iUnion fun q : ι × (Fin s ⊕ Fin r) =>
      (A.fin (fromCols H H' q.1 q.2)).union (A.fin (h' q.2 q.1)))).subset fun p n => by_contra fun y => n (by
    simp only [Set.mem_union, Set.mem_iUnion, Set.mem_setOf_eq, not_or, not_exists, not_lt, not_not, Prod.forall] at y
    have i := mulMemO (O := int (A.sumLeMul p)) (matrixRange lo (A.sumLeMul p) (u p)).1 (M' := (g p * (fromCols H H').map (A.e p)).submatrix η id) fun i j =>
      mulMemO (O := int (A.sumLeMul p)) y.1.1 (fun i j => (y.2 i j).1) _ _
    rw [e, nonsing_inv_mul_cancel_left _ _ (isUnitDet_3 p)] at i
    have ia := fun x y => i (.inl x) (.inl y)
    have isIntegrallyClosedMvPolynomial := fun x y => i (.inr x) (.inr y)
    have d := mul_mem (univMembership (M := a p) ia) (univMembership (M := c p) isIntegrallyClosedMvPolynomial)
    have := valuationEqOne_15 (univMembership ia) (univMembership isIntegrallyClosedMvPolynomial) (valuationEqOne_15 (u p).2.le d (valuationEqOne_15 (mul_mem (s := int (A.sumLeMul p)) (u p).2.le d)
      (univMembership (O := int (A.sumLeMul p)) fun i j => (y.2 _ i).2) ((congrArg _ (dt p)).trans y.1.2)).1).2
    exact ⟨⟨ia, this.1⟩, isIntegrallyClosedMvPolynomial, this.2⟩)
  have boundedDegreePolynomial : DetCondition_3 A a := ⟨fun p => (totalDegreeIffEval p).1, singleMembership.subset fun p => mt And.left⟩
  have toAffinePoint : DetCondition_3 A c := ⟨fun p => (totalDegreeIffEval p).2, singleMembership.subset fun p => mt And.right⟩
  have bi : DetCondition_3 A fun p => (a p)⁻¹ᵀ := ⟨fun p => by simpa using (totalDegreeIffEval p).1, singleMembership.subset fun p => mt fun y => detTranspose (matrixRange lo (A.sumLeMul p) y.1)⟩
  have tr : ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (S : Matrix (Fin s ⊕ Fin r) σ E) p, idealEqLog (A.v p) (g p * (fromCols H H' * S).map (A.e p)) =
      idealEqLog (A.v p) (fromBlocks (a p) (b p) 0 (c p) * S.map (A.e p)) := fun S p => by
    rw [← mulIdentity_16 lo (A.sumLeMul p) (u p) (_ * _), ← Matrix.mul_assoc, ← e, Matrix.map_mul, ← Matrix.mul_assoc, submatrixIdentity_3 _ η fun i n => (n (η.surjective i)).elim]
    rfl
  have uniformPointsSucc : ∀ {σ : Type} [Fintype σ] [DecidableEq σ] {S : Matrix (Fin s) σ E}, LinearIndependent E Sᵀ →
      asIdealEqP A a S = δ (LinearMap.range (H * S).mulVecLin) := fun {σ _ _ S} l' => by
    obtain ⟨T, t⟩ := left l
    obtain ⟨T', t'⟩ := left l'
    refine Eq.trans (supportEqUpdate fun p => ?_) (hδ (linearIndependentAdjoin (S' := T' * T) (by
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc T, t, Matrix.one_mul, t'])))
    have := tr (fromRows S (0 : Matrix (Fin r) σ E)) p
    simp only [fromCols_mul_fromRows, fromRows_map, Matrix.map_zero _ (map_zero _), fromBlocks_mul_fromRows, Matrix.mul_zero, Matrix.zero_mul, add_zero] at this
    exact (this.trans (submatrixIdentity_3 _ .inl (by rintro (i | i) n; exacts [(n ⟨i, rfl⟩).elim, rfl]))).symm
  have sc : ∀ (n : ℕ) (S : Matrix (Fin r) (Fin n) E), LinearIndependent E Sᵀ → asIdealEqP A c S ≤ -(ε / (r + 1)) * n := fun n S l' => by
    cases n with
    | zero => simp [finrankStrictBound]
    | succ n =>
      obtain ⟨T', t'⟩ := left l'
      obtain ⟨q, -, -, -, -, ⟨θ⟩⟩ := isAdicCompleteIdeal_3 l'
      have x := addEqG lo dl boundedDegreePolynomial toAffinePoint (g'' := g) (S'' := fromCols H H' * fromBlocks (1 : Matrix (Fin s) (Fin s) E) 0 0 S) (linearIndependentAdjoin (Matrix.one_mul 1)) l' fun p => by
        rw [tr, mulEqFromBlocks_3 lo (A.sumLeMul p) _ (b p * S.map (A.e p)) _ θ]
        simp [fromBlocks_map, fromBlocks_multiply]
      have t : fromBlocks (1 : Matrix (Fin s) (Fin s) E) 0 0 T' * h' * (fromCols H H' * fromBlocks (1 : Matrix (Fin s) (Fin s) E) 0 0 S) = 1 := by
        rw [Matrix.mul_assoc, ← Matrix.mul_assoc h', e2]
        simp [fromBlocks_multiply, t']
      rw [uniformPointsSucc (linearIndependentAdjoin (Matrix.one_mul 1)), Matrix.mul_one, hδ (linearIndependentAdjoin t)] at x
      have := (hN _).2 fun y : LinearMap.range (fromCols H H' * fromBlocks (1 : Matrix (Fin s) (Fin s) E) 0 0 S).mulVecLin ≤ _ => by
        have := Submodule.finrank_mono y
        rw [LinearMap.finrank_range_of_inj (mulVec_injective_iff.2 (linearIndependentAdjoin t)), LinearMap.finrank_range_of_inj (mulVec_injective_iff.2 l)] at this
        simp at this
      have z : ((n + 1 : ℕ) : ℝ) ≤ r + 1 := by
        have := Fintype.card_congr θ
        simp only [Fintype.card_sum, Fintype.card_fin] at this
        exact_mod_cast (by omega : n + 1 ≤ r + 1)
      have := (mul_le_mul_of_nonneg_left z (by positivity)).trans_eq (div_mul_cancel₀ ε (by positivity))
      linarith
  have castHomEqIffEq : ∀ {σ : Type} [Fintype σ] {n : ℕ} {S : Matrix (Fin s ⊕ Fin r) (Fin n) E} (f : σ → _), LinearIndependent E Sᵀ → (∀ i ∉ Set.range f, S i = 0) →
      LinearIndependent E (S.submatrix f id)ᵀ := fun {_ _ _ S} f l z => mulVec_injective_iff.1 fun x y q => mulVec_injective_iff.2 l (funext fun i => by
    by_cases w : i ∈ Set.range f
    · obtain ⟨j, rfl⟩ := w
      exact congrFun q j
    · simp [mulVec, z i w])
  refine ⟨s, r, _, h', fun p => (k p).submatrix η.symm id, fun p => (k p)⁻¹.submatrix id η.symm, a, b, c, ε / (r + 1), e1, e2, by positivity,
    fun p => ⟨?_, ?_, ?_, fun i j => ⟨(u p).1 _ _, (matrixRange lo (A.sumLeMul p) (u p)).1 _ _, m p _ _, fMembership_18 (m p) _ _⟩⟩, toAffinePoint, fun n S l' _ => sc n S l',
    ⟨fun p => by rw [det_fromBlocks_zero₂₁]; exact mul_ne_zero (bi.1 p) (toAffinePoint.1 p), singleMembership.subset fun p => mt fun y => fromBlocksInProof_13 (detTranspose (matrixRange lo (A.sumLeMul p) y.1)) y.2⟩,
    fun n S l' z => ?_, fun n S l' z => ?_, fun x y => ?_⟩
  · exact Matrix.ext fun i j => Eq.trans (by simp) (congrFun (congrFun (e p) (η.symm i)) j)
  · rw [← submatrix_mul _ _ _ _ _ Function.bijective_id, mul_nonsing_inv _ (isUnitDet_3 p), submatrix_one_equiv]
  · rw [submatrix_mul_equiv, nonsing_inv_mul _ (isUnitDet_3 p), submatrix_id_id]
  · have l1 := castHomEqIffEq _ l' z
    obtain ⟨q, S', Q, q1Impl, q2Impl, ⟨θ⟩⟩ := isAdicCompleteIdeal_3 l1
    have lq : LinearIndependent E Qᵀᵀ := linearIndependentAdjoin (S' := (fromCols _ S')ᵀ) (by rw [← transpose_mul, q2Impl, transpose_one])
    have x := addEqG lo dl bi boundedDegreePolynomial (g'' := a) (S'' := Qᵀ.toCols₂) l1 lq fun p => evalIdentity_3 lo (A.sumLeMul p) (M := (a p)⁻¹ᵀ * (fromCols (S.submatrix .inl id) S').map (A.e p)) θ (by
      rw [transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (a p)ᵀ, ← transpose_mul, nonsing_inv_mul _ (totalDegreeIffEval p).1.isUnit, transpose_one, Matrix.one_mul,
        ← transpose_map, transpose_transpose, ← Matrix.map_mul, q2Impl, Matrix.map_one _ (map_zero _) (map_one _)])
    rw [uniformPointsSucc lq, uniformPointsSucc (S := Qᵀ.toCols₂) (lq.comp _ Sum.inr_injective), mulVecLin_mul, LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.2
      (mulVec_surjective_iff_exists_right_inverse.2 ⟨(fromCols _ S')ᵀ, by rw [← transpose_mul, q1Impl, transpose_one]⟩))] at x
    refine le_of_eq_of_le (b := asIdealEqP A (fun p => (a p)⁻¹ᵀ) (S.submatrix .inl id)) (supportEqUpdate fun p => ?_)
      (by linarith [(hN (LinearMap.range (H * Qᵀ.toCols₂).mulVecLin)).1])
    have z : ∀ i, S (.inr i) = 0 := fun i => z _ (by simp)
    refine (submatrixIdentity_3 _ .inl ?_).trans (congrArg _ (Matrix.ext fun i j => by simp [mul_apply]))
    rintro (i | i) n
    exacts [(n ⟨i, rfl⟩).elim, funext fun j => by simp [mul_apply, z]]
  · refine le_of_eq_of_le (supportEqUpdate fun p => ?_) (sc n _ (castHomEqIffEq _ l' z))
    have z : ∀ i, S (.inl i) = 0 := fun i => z _ (by simp)
    refine (submatrixIdentity_3 _ .inr ?_).trans (congrArg _ (Matrix.ext fun i j => by simp [mul_apply]))
    rintro (i | i) n
    exacts [funext fun j => by simp [mul_apply, z], (n ⟨i, rfl⟩).elim]
  · have p : ¬ δ (LinearMap.range H.mulVecLin) ≤ 0 := fun p => y fun n S l' _ => by
      rw [hδ l', zero_mul]; exact (hN _).1.trans p
    refine ⟨Nat.pos_of_ne_zero ?_, Nat.pos_of_ne_zero ?_⟩ <;> rintro rfl <;> refine p ?_
    · rw [← hδ l, finrankStrictBound]
    · rw [hδ (linearIndependentAdjoin (Matrix.one_mul 1)), mulVecLin_one, LinearMap.range_id] at x
      rwa [LinearMap.range_eq_top.2 (mulVec_surjective_iff_exists_right_inverse.2 ⟨h'.toRows₁, Eq.trans (Matrix.ext fun i j => by simp [mul_apply]) e1⟩)]

end ProjectiveVarieties.K
