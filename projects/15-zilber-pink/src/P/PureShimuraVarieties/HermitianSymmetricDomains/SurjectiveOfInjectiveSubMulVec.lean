import P.PureShimuraVarieties.HermitianSymmetricDomains.LieEqW

set_option autoImplicit false
noncomputable section
namespace PureShimura.L
open Matrix Complex Finset Topology
open NormedSpace (exp)
variable {n : ℕ} {D : Dt} {y b : MatrixMvPolynomialCondition D.n ℝ} {w : MatrixMvPolynomialCondition D.n ℂ}

theorem mulEqOne_114 (h : y ∈ pts D.L) (e : D.ofRealIdentity_2 y *ᵥ w = -I • w) : MvPolynomialIsHomogeneousCondition D.L (D.e2 w) ∧ D.e2 w * toFunInvFun_2 (-ad D.L ℂ w) = 1 := by
  have k := mulIdentity_152 (L := D.L) (comapIdentity y) w
  rw [show homogeneousComponentEqBind D.L (comapIdentity y) *ᵥ w = w by rw [homogeneousComponentEqBind, smul_mulVec, show ad D.L ℂ (comapIdentity y) *ᵥ w = _ from e, smul_smul]; simp] at k
  have c := comapIdentity_5 h
  unfold MvPolynomialValuationCondition at c
  have := (finitePlaceLeInfinitePlace (H := -homogeneousComponentEqBind D.L (comapIdentity y)) (W := ad D.L ℂ w) (by linear_combination (norm := noncomm_ring) -c)
    (by linear_combination (norm := noncomm_ring) k)).2.2
  exact ⟨powThreeMulVecMulVec this, mulEqOne_20 this⟩
theorem subIff_25 (h : y ∈ pts D.L) (m : b ∈ fromBlocksIdentity D.L y) {U : Submodule ℝ (MatrixMvPolynomialCondition D.n ℝ)} (s : Lie.Sub D.L U)
    (t : ∀ x ∈ U, ad D.L ℝ y *ᵥ x ∈ U) : primrecGtUnpair_2 D.L y b - y ∈ U ↔ b ∈ U := by
  refine ⟨fun d => ?_, fun d => ?_⟩
  · let V := Submodule.span ℂ (comapIdentity '' (U : Set (MatrixMvPolynomialCondition D.n ℝ)))
    have k : ∀ z, (∀ x ∈ U, ad D.L ℝ z *ᵥ x ∈ U) → ∀ v ∈ V, D.pm z *ᵥ v ∈ V := fun z a v q => by
      have : ∀ v ∈ V, D.ofRealIdentity_2 z *ᵥ v ∈ V := (Submodule.span_le (p := V.comap (D.ofRealIdentity_2 z).mulVecLin)).2
        (Set.image_subset_iff.2 fun x c => Submodule.subset_span ⟨_, a x c, (comapIdentityIdentity_4 z x).symm⟩)
      rw [Dt.pm, smul_mulVec, sub_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec]
      exact V.smul_mem _ (sub_mem (V.smul_mem _ (this v q)) (this _ (this v q)))
    have k1Impl := k y t
    have k2Impl := k (primrecGtUnpair_2 D.L y b) fun x c => by
      rw [← sub_add_cancel (primrecGtUnpair_2 D.L y b) y, addIdentity_2, add_mulVec]; exact add_mem (s _ d x c) (t x c)
    have u := (detNeZero_11 h m).isUnit
    obtain ⟨v, q⟩ := LinearMap.surjective_of_injective (f := (D.pm (primrecGtUnpair_2 D.L y b) * D.pm y +
      (1 - D.pm (primrecGtUnpair_2 D.L y b)) * (1 - D.pm y)).mulVecLin.restrict (p := V) (q := V) fun v q => by
        rw [mulVecLin_apply, add_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, sub_mulVec, sub_mulVec, one_mulVec, one_mulVec]
        exact add_mem (k2Impl _ (k1Impl v q)) (sub_mem (sub_mem q (k1Impl v q)) (k2Impl _ (sub_mem q (k1Impl v q)))))
      (fun _ _ e => Subtype.ext (mulVec_injective_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2 u) (congrArg Subtype.val e)))
      ⟨_, k2Impl _ (Submodule.subset_span ⟨_, neg_mem d, rfl⟩)⟩
    replace q : _ *ᵥ v.1 = D.pm (primrecGtUnpair_2 D.L y b) *ᵥ comapIdentity (-(primrecGtUnpair_2 D.L y b - y)) := congrArg Subtype.val q
    rw [neg_sub, continuousComapIdentity, map_sub, mulVec_sub, ← continuousComapIdentity, ← continuousComapIdentity, (addIdentity_175 (D := D) (y := primrecGtUnpair_2 D.L y b)
      ((valueEqZero_5 _).trans (zero_smul ℂ _).symm)).1, mul_zero, mul_zero, sub_zero, mul_zero, zero_smul, sub_zero] at q
    rw [← lieEqB y b, ← lieIdentity h m, Dt.co, ← q, mulVec_mulVec, nonsing_inv_mul _ u, one_mulVec]
    refine Submodule.span_induction (p := fun v _ => ∀ c : ℂ, (fun i => ((c • v) i).re) ∈ U) ?_ (fun c => ?_) (fun v v' _ _ a a' c => ?_)
      (fun c' v _ a c => ?_) v.2 I
    · rintro _ ⟨x, a, rfl⟩ c
      exact Set.mem_of_eq_of_mem (funext fun i => by simp [comapIdentity]) (U.smul_mem c.re a)
    · exact Set.mem_of_eq_of_mem (funext fun i => by simp) U.zero_mem
    · rw [smul_add]; exact add_mem (a c) (a' c)
    · rw [smul_smul]; exact a _
  · obtain ⟨v, q⟩ := LinearMap.surjective_of_injective (f := (1 - ad D.L ℝ b).mulVecLin.restrict (p := U) (q := U) fun v q => by
        rw [mulVecLin_apply, sub_mulVec, one_mulVec]; exact sub_mem q (s b d v q))
      (fun _ _ e => Subtype.ext (mulVec_injective_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2 (isUnitDet_10 m)) (congrArg Subtype.val e)))
      ⟨_, U.smul_mem (-2) (t b d)⟩
    replace q : (1 - ad D.L ℝ b) *ᵥ v.1 = (-2 : ℝ) • ad D.L ℝ y *ᵥ b := congrArg Subtype.val q
    rw [← (evalIff_5 (y' := v.1 + y) m).2 (by rw [mulVec_add, q, sub_mulVec, add_mulVec, mulVecDotProductEq b]; module), add_sub_cancel_right]
    exact v.2

theorem lieInProof_3 : Lie.PtsBijOnCondition := fun n L J h => by
  let D : Dt := ⟨n, L, J, h⟩
  have x : J ∈ D.X := mem_connectedComponentIn h
  rw [lieIdentity_4 (D := D) h]
  refine ⟨⟨fun b m => (isClosedIdentity h).1.ge ⟨b, m, rfl⟩, fun b m b' m' e => ?_, (isClosedIdentity h).1.le⟩, convexInProof,
    (isCompactLeMul h).isBounded.subset fun b m => ⟨m.1, m.2.posSemidef.dotProduct_mulVec_nonneg⟩, (isClosedIdentity h).2, ?_, fun y m => ?_,
    fun b m => ?_⟩
  · rw [← lieEqB (D := D) J b, ← lieIdentity h m, show primrecGtUnpair_2 D.L J b = primrecGtUnpair_2 D.L J b' from e, lieIdentity h m', lieEqB]
  · have := finrankEqMinpolyIdentity (D := D) (U := ⊤) ⟨x, fun _ _ _ _ => trivial, fun _ _ => yMemSubmodule⟩
    rw [Dt.minpolyIdentity, show submoduleInProof_2 ⊤ = ⊤ from eq_top_iff.2 fun _ _ => yMemSubmodule, top_inf_eq] at this
    exact (lieInProof_6 D J x).2.1 ▸ this
  · obtain ⟨b, q, rfl⟩ := (isClosedIdentity h).1.le m
    obtain ⟨Y, p, e, -⟩ := expIdentity_27 h q
    exact ⟨Y, (lieIff_2 (D := D)).2 p, ⟨IsUnit.of_mul_eq_one _ (expEqOne_4 _), rangeEqExp Y⟩, e⟩
  obtain ⟨a, i⟩ := mulEqOne_114 (D := D) h (lieIdentity_2 m.1)
  obtain ⟨t1, t2⟩ := subringLie_3 x m
  refine ⟨⟨IsUnit.of_mul_eq_one _ i, a⟩, fun B f => ⟨t1, ?_, (rank_mul_eq_right_of_isUnit_det _ (of B)
    (isUnit_det_of_right_inverse i)).trans f.2.2⟩, fun U => subIff_25 (D := D) h m⟩
  ext k j
  have u : mvPolynomialInProof_6 L (comapIdentity J) fun k => B k j := (comapIdentityIdentity_2 D J ▸ (iffMvPolynomialComapIdentity (D := D) h).2 (funext fun k => by
    rw [Dt.ofRealIdentity_2, comapIdentityEqOfRealHom]; exact congrFun₂ f.2.1 k j) :)
  have := (iffMvPolynomialComapIdentity (yMemPts t1)).1 ((congrArg (· *ᵥ _) (comapIdentityIdentity_2 D _)).trans
    ((mvPolynomialInProof_6.statement_eq_proof_type (comapIdentity_5 (yMemPts t1)) (a.cbImpl i (comapIdentity_5 h)) (comapIdentityIdentity_2 D _ ▸ t2 :) _).2 (a.up i u)))
  rw [Dt.ofRealIdentity_2, comapIdentityEqOfRealHom] at this
  exact congrFun this k


end PureShimura.L
