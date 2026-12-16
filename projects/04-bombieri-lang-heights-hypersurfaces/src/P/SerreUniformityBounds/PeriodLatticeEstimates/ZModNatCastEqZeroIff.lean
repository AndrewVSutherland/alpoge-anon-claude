module
public import P.SerreUniformityBounds.PeriodLatticeEstimates.CardConditionCondition

@[expose] public section

noncomputable section

namespace Corollaries.EllipticTranscendence

open Corollaries Module Matrix
open scoped Classical

namespace CorollariesCondition_209

variable {F : Type} [Field F] {W : WeierstrassCurve F} {p : ℕ} [Fact p.Prime]
  {e : (Fin 2 → ZMod p) →+ AlgebraMapCarrier W}

private theorem mulIdentity_240 (σ τ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) (P : AlgebraMapCarrier W) :
    pointsAlgebraicClosure W (σ * τ) P = pointsAlgebraicClosure W σ (pointsAlgebraicClosure W τ P) := by
  cases P <;> rfl

private theorem tIdentity_9 (P : AlgebraMapCarrier W) : pointsAlgebraicClosure W 1 P = P := by
  cases P <;> rfl

private theorem rangeMembership_13 (he : InjectiveRangeCondition W p e)
    (σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) (v : Fin 2 → ZMod p) :
    pointsAlgebraicClosure W σ (e v) ∈ e.range := by
  refine he.2 _ ?_
  have hvImpl : p • v = 0 := by
    ext i
    simp
  rw [← map_nsmul, ← map_nsmul, hvImpl, map_zero, map_zero]

private def zMod_202 (he : InjectiveRangeCondition W p e) (σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F)
    (v : Fin 2 → ZMod p) : Fin 2 → ZMod p :=
  Classical.choose (AddMonoidHom.mem_range.mp (rangeMembership_13 he σ v))

private theorem zModIdentity_265 (he : InjectiveRangeCondition W p e) (σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F)
    (v : Fin 2 → ZMod p) : e (zMod_202 he σ v) = pointsAlgebraicClosure W σ (e v) :=
  Classical.choose_spec (AddMonoidHom.mem_range.mp (rangeMembership_13 he σ v))

private def zMod_179 (he : InjectiveRangeCondition W p e) (σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) :
    (Fin 2 → ZMod p) →+ (Fin 2 → ZMod p) where
  toFun := zMod_202 he σ
  map_zero' := he.1 (by rw [zModIdentity_265, map_zero, map_zero])
  map_add' v w := he.1 (by rw [map_add, zModIdentity_265, zModIdentity_265, zModIdentity_265, map_add, map_add])

private def matrixZMod_34 (he : InjectiveRangeCondition W p e) (σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) :
    Matrix (Fin 2) (Fin 2) (ZMod p) :=
  LinearMap.toMatrix' ((zMod_179 he σ).toZModLinearMap p)

private theorem matrixZModIdentity_63 (he : InjectiveRangeCondition W p e) (σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F)
    (v : Fin 2 → ZMod p) : e (matrixZMod_34 he σ *ᵥ v) = pointsAlgebraicClosure W σ (e v) := by
  rw [matrixZMod_34, LinearMap.toMatrix'_mulVec]
  exact zModIdentity_265 he σ v

private theorem aEqB_134 {A B : Matrix (Fin 2) (Fin 2) (ZMod p)} (h : ∀ v, A *ᵥ v = B *ᵥ v) :
    A = B :=
  Matrix.toLin'.injective (LinearMap.ext fun v => by simpa using h v)

private def algebraicClosureMatrix_2 (he : InjectiveRangeCondition W p e) :
    (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) →* Matrix (Fin 2) (Fin 2) (ZMod p) where
  toFun := matrixZMod_34 he
  map_one' := aEqB_134 fun v => he.1 (by rw [matrixZModIdentity_63, tIdentity_9, one_mulVec])
  map_mul' σ τ := aEqB_134 fun v => he.1 (by
    rw [matrixZModIdentity_63, ← mulVec_mulVec, matrixZModIdentity_63, matrixZModIdentity_63, mulIdentity_240])

private def algebraicClosureZMod_2 (he : InjectiveRangeCondition W p e) :
    (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) →* GL (Fin 2) (ZMod p) :=
  (algebraicClosureMatrix_2 he).toHomUnits

private theorem matrixIdentity_886 (he : InjectiveRangeCondition W p e) (σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F)
    (v : Fin 2 → ZMod p) : pointsAlgebraicClosure W σ (e v) = e ((algebraicClosureZMod_2 he σ : Matrix (Fin 2) (Fin 2) (ZMod p)) *ᵥ v) :=
  (matrixZModIdentity_63 he σ v).symm


private def baseChangeToAffine_2 : AlgebraMapCarrier W → Set (AlgebraicClosure F)
  | .zero => ∅
  | .some x y _ => {x, y}

private theorem corollariesInProof_171 (P : AlgebraMapCarrier W) : (baseChangeToAffine_2 P).Finite := by
  cases P <;> simp [baseChangeToAffine_2]

private theorem pIdentity_80 (σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) (P : AlgebraMapCarrier W)
    (h : ∀ z ∈ baseChangeToAffine_2 P, σ z = z) : pointsAlgebraicClosure W σ P = P := by
  cases P with
  | zero => rfl
  | some x y hxy =>
    simp only [baseChangeToAffine_2, Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp, forall_eq] at h
    simp [pointsAlgebraicClosure, WeierstrassCurve.Affine.Point.map_some, h.1, h.2]

private def intermediateFieldAlgebraicClosure_6 (e : (Fin 2 → ZMod p) →+ AlgebraMapCarrier W) : IntermediateField F (AlgebraicClosure F) :=
  IntermediateField.adjoin F (⋃ v, baseChangeToAffine_2 (e v))

private theorem finiteDimensionalInProof_42 : FiniteDimensional F (intermediateFieldAlgebraicClosure_6 e) := by
  have : Finite (⋃ v, baseChangeToAffine_2 (e v)) := (Set.finite_iUnion fun v => corollariesInProof_171 _).to_subtype
  exact IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x

private theorem fixingSubgroupLeKer (he : InjectiveRangeCondition W p e) :
    (intermediateFieldAlgebraicClosure_6 e).fixingSubgroup ≤ (algebraicClosureZMod_2 he).ker := by
  intro σ hσ
  rw [MonoidHom.mem_ker]
  ext1
  refine aEqB_134 fun v => he.1 ?_
  rw [← matrixIdentity_886 he, Units.val_one, one_mulVec]
  refine pIdentity_80 σ _ fun z hz => (IntermediateField.mem_fixingSubgroup_iff _ _).1 hσ z ?_
  exact IntermediateField.subset_adjoin _ _ (Set.mem_iUnion.2 ⟨v, hz⟩)

private theorem isOpenEquivAlgebraicClosure (he : InjectiveRangeCondition W p e) (H : Subgroup (GL (Fin 2) (ZMod p))) :
    IsOpen (H.comap (algebraicClosureZMod_2 he) : Set (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F)) := by
  have := finiteDimensionalInProof_42 (e := e)
  refine Subgroup.isOpen_mono ?_ (IntermediateField.fixingSubgroup_isOpen (intermediateFieldAlgebraicClosure_6 e))
  refine (fixingSubgroupLeKer he).trans fun σ hσ => ?_
  rw [Subgroup.mem_comap, (MonoidHom.mem_ker).1 hσ]
  exact H.one_mem

private theorem rangeIdentity_41 [NumberField F]
    (S : Subgroup (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F))
    (hS : IsOpen (S : Set (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F))) (h0 : S.index ≠ 0) :
    ∃ K : IntermediateField F (AlgebraicClosure F), FiniteDimensional F K ∧ finrank F K ≤ S.index ∧
      K.fixingSubgroup ≤ S := by
  set K := IntermediateField.fixedField S
  have hK : K.fixingSubgroup = S :=
    InfiniteGalois.fixingSubgroup_fixedField ⟨S, Subgroup.isClosed_of_isOpen S hS⟩
  have hfd : FiniteDimensional F K := (InfiniteGalois.isOpen_iff_finite K).1 (by rw [hK]; exact hS)
  refine ⟨K, hfd, ?_, hK.le⟩
  have : S.FiniteIndex := ⟨h0⟩
  rw [← AlgHom.card F K (AlgebraicClosure F), Fintype.card_eq_nat_card]
  refine Nat.card_le_card_of_surjective (Quotient.lift (s := QuotientGroup.leftRel S)
    (fun σ => (σ : AlgebraicClosure F →ₐ[F] AlgebraicClosure F).comp K.val) ?_) ?_
  · intro σ τ hστ
    have hmem : σ⁻¹ * τ ∈ K.fixingSubgroup := hK ▸ QuotientGroup.leftRel_apply.mp hστ
    ext x
    have hx := (IntermediateField.mem_fixingSubgroup_iff _ _).1 hmem x x.2
    calc σ x = σ ((σ⁻¹ * τ) x) := by rw [hx]
      _ = τ x := by simp [AlgEquiv.mul_apply]
  · intro φ
    refine ⟨QuotientGroup.mk (AlgEquiv.ofBijective (φ.liftNormal (AlgebraicClosure F))
      (AlgHom.normal_bijective F _ _ _)), ?_⟩
    ext x
    exact φ.liftNormal_commutes (AlgebraicClosure F) x

private theorem finiteDimensionalIdentity_2 [NumberField F] (he : InjectiveRangeCondition W p e)
    (A : Set (Matrix (Fin 2) (Fin 2) (ZMod p))) (hA : MatrixZModCondition_5 A) (H : Subgroup (GL (Fin 2) (ZMod p)))
    (hH : ∀ σ, algebraicClosureZMod_2 he σ ∈ H → (algebraicClosureZMod_2 he σ : Matrix (Fin 2) (Fin 2) (ZMod p))ᵀ ∈ A)
    (h0 : H.relIndex (algebraicClosureZMod_2 he).range ≠ 0) (relIndexInProof_2 : H.relIndex (algebraicClosureZMod_2 he).range ≤ 60) :
    ∃ (K : IntermediateField F (AlgebraicClosure F)) (A : Set (Matrix (Fin 2) (Fin 2) (ZMod p))),
      FiniteDimensional F K ∧ finrank F K ≤ 60 ∧ MatrixZModCondition_5 A ∧
      ∀ σ ∈ K.fixingSubgroup, ∃ g ∈ A, IsUnit g ∧ ∀ a, pointsAlgebraicClosure W σ (e a) = e (a ᵥ* g) := by
  rw [← Subgroup.index_comap] at h0 relIndexInProof_2
  obtain ⟨K, hfd, hdegImpl, hK⟩ := rangeIdentity_41 _ (isOpenEquivAlgebraicClosure he H) h0
  refine ⟨K, A, hfd, hdegImpl.trans relIndexInProof_2, hA, fun σ hσ => ⟨_, hH σ (hK hσ), ?_, fun a => ?_⟩⟩
  · rw [Matrix.isUnit_iff_isUnit_det, det_transpose, ← Matrix.isUnit_iff_isUnit_det]
    exact Units.isUnit _
  · rw [vecMul_transpose]
    exact matrixIdentity_886 he σ a

private theorem mEqAdd_4 {J M : Matrix (Fin 2) (Fin 2) (ZMod p)} (hJImpl : TraceZModCondition J)
    (h : M * J = J * M) : ∃ s t : ZMod p, M = s • 1 + t • J := by
  obtain ⟨htrImpl, hsq⟩ := hJImpl
  rw [trace_fin_two] at htrImpl
  have hb : J 0 1 ≠ 0 := by
    intro hb
    apply hsq (J 0 0)
    rw [det_fin_two, hb]
    linear_combination J 0 0 * htrImpl
  have h00Impl := congrFun (congrFun h 0) 0
  have h01Impl := congrFun (congrFun h 0) 1
  simp only [Matrix.mul_apply, Fin.sum_univ_two] at h00Impl h01Impl
  set t := M 0 1 / J 0 1
  have ht : t * J 0 1 = M 0 1 := div_mul_cancel₀ _ hb
  refine ⟨M 0 0 - t * J 0 0, t, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j
  · simp
  · simp [ht]
  · simp
    apply mul_right_cancel₀ hb
    linear_combination (-1 : ZMod p) * h00Impl - J 1 0 * ht
  · simp
    apply mul_right_cancel₀ hb
    linear_combination (-1 : ZMod p) * h01Impl + (J 0 0 - J 1 1) * ht

private theorem wIdentity_59 {N : Matrix (Fin 2) (Fin 2) (ZMod p)} (hN : N ≠ 0)
    {v w : Fin 2 → ZMod p} (hv0Impl : v ≠ 0) (hvImpl : N *ᵥ v = 0) (hw : N *ᵥ w = 0) : ∃ c : ZMod p, w = c • v := by
  obtain ⟨i, hi⟩ : ∃ i, N i 0 ≠ 0 ∨ N i 1 ≠ 0 := by
    by_contra! h
    exact hN (Matrix.ext fun i j => by fin_cases j <;> simp [(h i).1, (h i).2])
  have zMod_7 := congrFun hvImpl i
  have castHomEqIffEq := congrFun hw i
  simp only [mulVec, dotProduct, Fin.sum_univ_two, Pi.zero_apply] at zMod_7 castHomEqIffEq
  have hD : v 0 * w 1 - v 1 * w 0 = 0 := by
    rcases hi with hi | hi
    · apply mul_left_cancel₀ hi
      linear_combination w 1 * zMod_7 - v 1 * castHomEqIffEq
    · apply mul_left_cancel₀ hi
      linear_combination v 0 * castHomEqIffEq - w 0 * zMod_7
  by_cases h0 : v 0 = 0
  · have h1 : v 1 ≠ 0 := fun h1 => hv0Impl (by ext k; fin_cases k <;> simp [h0, h1])
    have hw0 : v 1 * w 0 = 0 := by linear_combination -hD + w 1 * h0
    refine ⟨w 1 / v 1, ?_⟩
    ext k
    fin_cases k
    · simp [h0, (mul_eq_zero.1 hw0).resolve_left h1]
    · simp [div_mul_cancel₀ _ h1]
  · refine ⟨w 0 / v 0, ?_⟩
    ext k
    fin_cases k
    · simp [div_mul_cancel₀ _ h0]
    · simp only [Fin.mk_one, Fin.isValue, Pi.smul_apply, smul_eq_mul]
      rw [div_mul_eq_mul_div, eq_div_iff h0]
      linear_combination hD

private theorem zModNeMatrix (hp2 : (2 : ZMod p) ≠ 0) {J : Matrix (Fin 2) (Fin 2) (ZMod p)}
    (htrImpl : J.trace = 0) (hdetImpl : J.det ≠ 0) {a : ZMod p} (ha : a ^ 2 + J.det = 0) :
    ∃ v : Fin 2 → ZMod p, v ≠ 0 ∧ ∀ M : Matrix (Fin 2) (Fin 2) (ZMod p), M * J = J * M →
      ∃ c : ZMod p, M *ᵥ v = c • v := by
  rw [trace_fin_two] at htrImpl
  set N := J - a • (1 : Matrix (Fin 2) (Fin 2) (ZMod p))
  have hN : N ≠ 0 := by
    intro h
    have h0 := congrFun (congrFun h 0) 0
    have h1 := congrFun (congrFun h 1) 1
    simp [N] at h0 h1
    have h2 : 2 * a = 0 := by linear_combination htrImpl - h0 - h1
    have ha0 : a = 0 := (mul_eq_zero.1 h2).resolve_left hp2
    exact hdetImpl (by linear_combination ha - a * ha0)
  have hDLeN : N.det = 0 := by
    rw [det_fin_two] at ha ⊢
    simp [N]
    linear_combination ha - a * htrImpl
  obtain ⟨v, hv0Impl, hvImpl⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hDLeN
  refine ⟨v, hv0Impl, fun M hM => ?_⟩
  obtain ⟨c, hc⟩ := wIdentity_59 hN hv0Impl hvImpl (w := M *ᵥ v) (by
    have hNM : N * M = M * N := by
      simp only [N, sub_mul, mul_sub, Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one, hM]
    rw [mulVec_mulVec, hNM, ← mulVec_mulVec, hvImpl, mulVec_zero])
  exact ⟨c, hc⟩

private theorem zModNatCastEqZeroIff (hp2 : (2 : ZMod p) ≠ 0) {J g : Matrix (Fin 2) (Fin 2) (ZMod p)}
    (hJImpl : J.det ≠ 0) (hg : g.det ≠ 0) (h1 : g * J = J * g) (h2 : g * J = -(J * g)) : False := by
  have h : (2 : ZMod p) • (J * g) = 0 := by
    rw [two_smul]
    exact eq_neg_iff_add_eq_zero.mp (h1 ▸ h2)
  have hz := congrArg det ((smul_eq_zero.mp h).resolve_left hp2)
  rw [det_mul, Matrix.det_zero] at hz
  exact mul_ne_zero hJImpl hg hz

end CorollariesCondition_209

open CorollariesCondition_209 in
theorem zModNatCastEqZeroIff_2 : CorollariesCondition_209 := by
  intro dvdTrans_2 unitSpec_3 F _ _ W p _ e hPBound he hbig
  have hp2 : (2 : ZMod p) ≠ 0 := by
    intro h
    have h' := (ZMod.natCast_eq_zero_iff 2 p).1 (by exact_mod_cast h)
    have := Nat.le_of_dvd (by norm_num) h'
    omega
  have hMatrixIdentity_31 : ∀ σ, (algebraicClosureZMod_2 he σ : Matrix (Fin 2) (Fin 2) (ZMod p)).det ≠ 0 := fun σ =>
    ((Matrix.isUnit_iff_isUnit_det _).1 (Units.isUnit _)).ne_zero
  by_cases resInProof_17 : p ∣ Nat.card (algebraicClosureZMod_2 he).range
  · rcases dvdTrans_2 p _ resInProof_17 with ⟨v, hv0Impl, hvImpl⟩ | hSLImpl
    · refine finiteDimensionalIdentity_2 he (matrixZMod_6 v) (Or.inl ⟨v, hv0Impl, rfl⟩) ⊤ (fun σ _ => ?_) (by simp) (by simp)
      obtain ⟨c, hc⟩ := hvImpl _ ⟨σ, rfl⟩
      exact ⟨c, by rw [vecMul_transpose, hc]⟩
    · exfalso
      refine hbig ⟨e, he, fun g => ?_⟩
      obtain ⟨σ, hσ⟩ := hSLImpl g
      exact ⟨σ, fun v => by rw [matrixIdentity_886 he, hσ]; rfl⟩
  · rcases unitSpec_3 p _ hPBound resInProof_17 with ⟨J, htrImpl, hdetImpl, hJImpl⟩ | ⟨hidx, -⟩
    · set matrixInProof_971 := Matrix.GeneralLinearGroup.mkOfDetNeZero J hdetImpl
      set H := Subgroup.centralizer {matrixInProof_971}
      have hcomm : ∀ σ, (algebraicClosureZMod_2 he σ : Matrix (Fin 2) (Fin 2) (ZMod p)) * J = J * algebraicClosureZMod_2 he σ ∨
          (algebraicClosureZMod_2 he σ : Matrix (Fin 2) (Fin 2) (ZMod p)) * J = -(J * algebraicClosureZMod_2 he σ) :=
        fun σ => hJImpl _ ⟨σ, rfl⟩
      have formallyUnramifiedInProof_5 : (matrixInProof_971 : Matrix (Fin 2) (Fin 2) (ZMod p)) = J := rfl
      have hmem : ∀ σ, algebraicClosureZMod_2 he σ ∈ H ↔
          (algebraicClosureZMod_2 he σ : Matrix (Fin 2) (Fin 2) (ZMod p)) * J = J * algebraicClosureZMod_2 he σ := by
        intro σ
        rw [Subgroup.mem_centralizer_singleton_iff, Units.ext_iff, Units.val_mul, Units.val_mul, formallyUnramifiedInProof_5]
      have hidx : (H.comap (algebraicClosureZMod_2 he)).index ≤ 2 ∧ (H.comap (algebraicClosureZMod_2 he)).index ≠ 0 := by
        by_cases hallImpl : ∀ σ, σ ∈ H.comap (algebraicClosureZMod_2 he)
        · rw [(Subgroup.eq_top_iff' _).2 hallImpl, Subgroup.index_top]
          omega
        · push Not at hallImpl
          obtain ⟨σ₀, hValuationGt⟩ := hallImpl
          rw [Subgroup.mem_comap, hmem] at hValuationGt
          have hY := (hcomm σ₀).resolve_left hValuationGt
          have h2 : (H.comap (algebraicClosureZMod_2 he)).index = 2 := by
            refine Subgroup.index_eq_two_iff.2 ⟨σ₀, fun b => ?_⟩
            simp only [Subgroup.mem_comap, hmem]
            rw [map_mul, Units.val_mul]
            set X := (algebraicClosureZMod_2 he b : Matrix (Fin 2) (Fin 2) (ZMod p))
            set Y := (algebraicClosureZMod_2 he σ₀ : Matrix (Fin 2) (Fin 2) (ZMod p))
            have hXY : (X * Y).det ≠ 0 := by rw [det_mul]; exact mul_ne_zero (hMatrixIdentity_31 b) (hMatrixIdentity_31 σ₀)
            rcases hcomm b with hX | hX
            · have hP : X * Y * J = -(J * (X * Y)) := by
                rw [mul_assoc, hY, mul_neg, ← mul_assoc, hX, mul_assoc]
              exact Or.inr ⟨hX, fun h => zModNatCastEqZeroIff hp2 hdetImpl hXY h hP⟩
            · have hP : X * Y * J = J * (X * Y) := by
                rw [mul_assoc, hY, mul_neg, ← mul_assoc, hX, neg_mul, neg_neg, mul_assoc]
              exact Or.inl ⟨hP, fun h => zModNatCastEqZeroIff hp2 hdetImpl (hMatrixIdentity_31 b) h hX⟩
          omega
      rw [Subgroup.index_comap] at hidx
      by_cases hs : ∃ a : ZMod p, a ^ 2 + J.det = 0
      · obtain ⟨a, ha⟩ := hs
        obtain ⟨v, hv0Impl, hvImpl⟩ := zModNeMatrix hp2 htrImpl hdetImpl ha
        refine finiteDimensionalIdentity_2 he (matrixZMod_6 v) (Or.inl ⟨v, hv0Impl, rfl⟩) H (fun σ hσ => ?_) hidx.2
          (by omega)
        obtain ⟨c, hc⟩ := hvImpl _ ((hmem σ).1 hσ)
        exact ⟨c, by rw [vecMul_transpose, hc]⟩
      · push Not at hs
        have hJn : TraceZModCondition J := ⟨htrImpl, hs⟩
        have hJt : TraceZModCondition Jᵀ := ⟨by rwa [trace_transpose], by simpa [det_transpose] using hs⟩
        refine finiteDimensionalIdentity_2 he (matrixZMod_20 Jᵀ) (Or.inr ⟨Jᵀ, hJt, rfl⟩) H (fun σ hσ => ?_) hidx.2
          (by omega)
        obtain ⟨s, t, hst⟩ := mEqAdd_4 hJn ((hmem σ).1 hσ)
        exact ⟨s, t, by rw [hst, transpose_add, transpose_smul, transpose_one, transpose_smul]⟩
    · have hv0Impl : (![1, 0] : Fin 2 → ZMod p) ≠ 0 := fun h => by simpa using congrFun h 0
      simp only [Finset.mem_insert, Finset.mem_singleton] at hidx
      refine finiteDimensionalIdentity_2 he (matrixZMod_6 ![1, 0]) (Or.inl ⟨_,               hv0Impl, rfl⟩) (Subgroup.center _)
        (fun σ hσ => ?_) (by omega) (by omega)
      obtain ⟨c, hc⟩ := Matrix.GeneralLinearGroup.mem_center_iff_val_mem_range_scalar.1 hσ
      refine ⟨c, ?_⟩
      rw [vecMul_transpose, ← hc]
      ext i
      fin_cases i <;> simp

end Corollaries.EllipticTranscendence
