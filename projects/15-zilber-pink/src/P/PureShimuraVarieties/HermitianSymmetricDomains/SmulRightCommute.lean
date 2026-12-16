import P.SiegelThetaBounds.ThetaMapImages.ValuationValuationSubring
import P.PureShimuraVarieties.GeneralPosition.RootSetCharpoly
import P.PureShimuraVarieties.HermitianSymmetricDomains.ConnectedComponentInSubsetReplace

set_option autoImplicit false
noncomputable section
namespace PureShimura.H.MaxStepsIsLeTheory
open Matrix Complex PureShimura.L PureShimura.AdelicGaloisAction.ExistsEvalEqIffExistsEqMulSelfTheory
variable {D : Dt} {y : MatrixMvPolynomialCondition D.n ℝ}

theorem algebraMapIdentity_2 {n : ℕ} {L : LieLattice n} {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) (x : MatrixMvPolynomialCondition n R) :
    φ.mapMatrix (ad L R x) = ad L S (φ ∘ x) := Matrix.ext fun i j => by
  simp only [RingHom.mapMatrix_apply, ad, Matrix.sum_apply, Matrix.smul_apply, map_apply, smul_eq_mul, map_sum, map_mul,
    map_intCast, Function.comp_apply]
theorem idealIsGeneral (h : y ∈ D.X) {g : FlipCondition D.n ℚ} (hm : MvPolynomialIsHomogeneousCondition D.L (g.map (Rat.cast : ℚ → ℂ)))
    (u : IsUnit (g.map (Rat.cast : ℚ → ℂ))) (fx : matrixInProof_4 g *ᵥ y = y) : D.subsemiringDep D g := by
  replace u : IsUnit g := (isUnit_iff_isUnit_det _).2 (Ne.isUnit fun z => ((isUnit_iff_isUnit_det _).1 u).ne_zero
    (((Rat.castHom ℂ).map_det _).symm.trans (by rw [z, map_zero])))
  obtain ⟨g', hg⟩ := u.exists_right_inv
  exact ⟨(rank_of_isUnit _ u).trans (Fintype.card_fin _), rfl, mapMatrixInProof (Rat.castHom ℂ) hm, fun x m =>
    (connectedComponentIn_eq h).ge ((isPreconnected_connectedComponentIn.image (matrixInProof_4 g *ᵥ ·)
      (continuous_const.matrix_mulVec continuous_id).continuousOn).subset_connectedComponentIn (F := pts D.L) ⟨y, h, fx⟩
      (Set.image_subset_iff.2 fun z b => MvPolynomialIsHomogeneousCondition.pts (g := matrixInProof_4 g) (mapMatrixInProof ofRealHom ((congrArg (MvPolynomialIsHomogeneousCondition D.L) (Matrix.ext fun i j =>
        ofReal_ratCast (g i j))).mpr hm)) (g' := matrixInProof_4 g') (by rw [← mulIdentity_4, hg, matrixEqOne])
        (connectedComponentIn_subset _ _ b)) ⟨x, m, rfl⟩)⟩
def subMemSubmodule (a s : ℂ) : ℂ := a * ((s * s - s) / 2) + a⁻¹ * ((s + s * s) / 2) + (1 - s * s)
theorem addMulVecSubMulVecEq (a : ℂ) {s : ℂ} {v : MatrixMvPolynomialCondition D.n ℂ} (e : homogeneousComponentEqBind D.L (comapIdentity y) *ᵥ v = s • v) : evalGtIdentity D y a *ᵥ v = subMemSubmodule a s • v := by
  simp only [evalGtIdentity, comapIdentityIdentity_2, comapIdentityIdentity_5, noncommRing, noncommRing_2, add_mulVec, sub_mulVec, smul_mulVec, one_mulVec, ← mulVec_mulVec, e,
    mulVec_smul, subMemSubmodule]
  module
theorem commuteInProof_21 (a : ℂ) {M : FlipCondition D.n ℂ} (c : Commute M (D.ofRealIdentity_2 y)) : Commute M (evalGtIdentity D y a) := by
  have c1 : Commute _ (D.pm y) := ((c.smul_right I).sub_right (c.pow_right 2)).smul_right _
  have c2 : Commute _ (D.natDegreeNeEval_2 y) := (((c.smul_right I).add_right (c.pow_right 2)).smul_right _).neg_right
  exact ((c2.smul_right a).add_right (c1.smul_right _)).add_right (((Commute.one_right M).sub_right c2).sub_right c1)
theorem aEqB_11 {n : ℕ} {H M M' : FlipCondition n ℂ} (h : H * H * H = H)
    (e : ∀ s : ℂ, s = 0 ∨ s = 1 ∨ s = -1 → ∀ v, H *ᵥ v = s • v → M *ᵥ v = M' *ᵥ v) : M = M' := ext_iff_mulVec.2 fun v => by
  have h' : H *ᵥ H *ᵥ H *ᵥ v = H *ᵥ v := by rw [mulVec_mulVec, mulVec_mulVec, h]
  have e0 := e 0 (.inl rfl) (v - H *ᵥ H *ᵥ v) (by rw [mulVec_sub, h', sub_self, zero_smul])
  have e1 := e 1 (.inr (.inl rfl)) (H *ᵥ H *ᵥ v + H *ᵥ v) (by rw [mulVec_add, h', one_smul, add_comm])
  have e2 := e (-1) (.inr (.inr rfl)) (H *ᵥ H *ᵥ v - H *ᵥ v) (by rw [mulVec_sub, h', neg_one_smul, neg_sub])
  simp only [mulVec_add, mulVec_sub] at e0 e1 e2
  linear_combination (norm := module) e0 + (2⁻¹ : ℂ) • e1 + (2⁻¹ : ℂ) • e2
theorem powIdentityCharZero (h : y ∈ D.X) {a : ℂ} (a0 : a ≠ 0) : MvPolynomialIsHomogeneousCondition D.L (evalGtIdentity D y a) ∧ evalGtIdentity D y a * evalGtIdentity D y a⁻¹ = 1 := by
  have c : MvPolynomialValuationCondition D.L (comapIdentity y) := comapIdentity_5 (connectedComponentIn_subset _ _ h)
  refine ⟨fun z => aEqB_11 c fun s m x e => ?_, aEqB_11 c fun s m x e => ?_⟩
  · rw [← mulVec_mulVec, ← mulVec_mulVec, mulVecDotProductEq z, mulVecDotProductEq (_ *ᵥ z), mulVec_neg, mulVec_mulVec, mulVec_mulVec z]
    refine congrArg (fun M => -(M *ᵥ z)) (aEqB_11 c fun t m' w e' => ?_)
    have k : homogeneousComponentEqBind D.L (comapIdentity y) *ᵥ ad D.L ℂ x *ᵥ w = (s + t) • ad D.L ℂ x *ᵥ w := by
      rw [mulVec_mulVec, ← eq_sub_iff_add_eq.1 (mulIdentity_152 (comapIdentity y) x), add_mulVec, ← mulVec_mulVec, e, e', matrixMapSmulEq, smul_mulVec,
        mulVec_smul, add_smul]
    rw [← mulVec_mulVec, ← mulVec_mulVec, addMulVecSubMulVecEq a e, addMulVecSubMulVecEq a e', addMulVecSubMulVecEq a k, matrixMapSmulEq, smul_mulVec, mulVec_smul, smul_smul]
    obtain z0 | z0 := eq_or_ne (ad D.L ℂ x *ᵥ w) 0
    · rw [z0, smul_zero, smul_zero]
    have := congrArg (· *ᵥ ad D.L ℂ x *ᵥ w) c
    simp only [← mulVec_mulVec, k, mulVec_smul, smul_smul] at this
    replace this := smul_left_injective ℂ z0 this
    congr 1
    rcases m with rfl | rfl | rfl <;> rcases m' with rfl | rfl | rfl <;>
      first | (norm_num [subMemSubmodule, a0]; done) | (norm_num at this)
  · rw [← mulVec_mulVec, addMulVecSubMulVecEq _ e, mulVec_smul, addMulVecSubMulVecEq _ e, smul_smul, one_mulVec]
    rcases m with rfl | rfl | rfl <;> norm_num [subMemSubmodule, a0]
theorem comapIdentityEqZero (c : D.FiniteDimensionalStarCondition y) (σ : ℂ ≃+* ℂ) : D.ofRealIdentity_2 y *ᵥ (σ ∘ comapIdentity y) = 0 := by
  have M := (subDep_2 c.1).2.2
  refine (Submodule.span_le (p := LinearMap.ker (D.ofRealIdentity_2 y).mulVecLin)).2 ?_ (toCMemIntegralBound.2 fun φ => toRMemSubmodule.1 M
    (φ ∘ₗ (σ.toRingHom.comp ofRealHom).toRatAlgHom.toLinearMap) : σ ∘ comapIdentity y ∈ integralBound (D.subDep y))
  rintro _ ⟨t, k, rfl⟩
  show D.ofRealIdentity_2 y *ᵥ comapIdentity (isAdicCompleteIdeal t) = 0
  rw [Dt.ofRealIdentity_2, comapIdentityEqOfRealHom, ← comapIdentityEqOfReal, submoduleEqZero_5 c.2 y M _ (submoduleMembership k)]
  exact funext fun _ => rfl
theorem isIntegralComapIdentity (c : D.FiniteDimensionalStarCondition y) (i : Fin D.n) : IsIntegral ℚ (comapIdentity y i) := by
  have M := subDep_2 c.1
  have p : y ∈ pts D.L := connectedComponentIn_subset _ _ c.1
  obtain ⟨b, b1Impl, b2Impl⟩ := subEqZero_6 (D.subDep y) (fun w a k => funext fun j => Rat.cast_eq_zero.1
    (congrFun (wEqZero_2 (submoduleSpanInduction M) _ (submoduleMembership a) (valueEqZero_60 k)) j)) ((isKillingDistinct D.L ℚ)⁻¹ *ᵥ Pi.single i 1)
  have e := valueEqZero_60 b2Impl y M.2.2
  rw [traceIdentityTraceMulCommEq, show isAdicCompleteIdeal (_ - b) = isAdicCompleteIdeal _ - isAdicCompleteIdeal b from funext fun _ => Rat.cast_sub _ _, mulVec_sub, dotProduct_sub,
    sub_eq_zero, traceIdentity y (isAdicCompleteIdeal b), show isKillingDistinct D.L ℝ = matrixInProof_4 (isKillingDistinct D.L ℚ) from Matrix.ext fun i j => by simp [isKillingDistinct, matrixInProof_4], matrixIdentity_8,
    mulVec_mulVec, mul_nonsing_inv _ (detNeZero p).isUnit, one_mulVec, show isAdicCompleteIdeal (Pi.single i 1) = Pi.single i 1 from
      funext fun j => by simp [isAdicCompleteIdeal, Pi.single_apply, apply_ite (Rat.cast : ℚ → ℝ)], dotProduct_single_one] at e
  have cbImpl := mulIdentity_3 (L := D.L) y (isAdicCompleteIdeal b)
  rw [submoduleEqZero_5 c.2 y M.2.2 _ (submoduleMembership b1Impl), valueEqZero, matrixIdentity_12] at cbImpl
  rw [matrixIdentity_12] at e
  generalize ad D.L ℚ b = A at e cbImpl
  have r : (ad D.L ℝ y * matrixInProof_4 A) * (ad D.L ℝ y * matrixInProof_4 A) * (ad D.L ℝ y * matrixInProof_4 A) = matrixInProof_4 (-(A * A)) * (ad D.L ℝ y * matrixInProof_4 A) := by
    have k : Commute (ad D.L ℝ y) (matrixInProof_4 A) := sub_eq_zero.1 cbImpl.symm
    rw [← pow_three', k.mul_pow, p.1, show matrixInProof_4 (-(A * A)) = -(matrixInProof_4 A * matrixInProof_4 A) from
      (map_neg (Rat.castHom ℝ).mapMatrix _).trans (congrArg _ (mulIdentity_4 _ _)), neg_mul, neg_mul, ← mul_assoc,
      ← (k.mul_right k).eq]
    noncomm_ring
  generalize ad D.L ℝ y * matrixInProof_4 A = T at e r
  rw [show comapIdentity y i = (T.map ofRealHom).trace from (congrArg ofReal e).trans (AddMonoidHom.map_trace ofRealHom T),
    trace_eq_sum_roots_charpoly]
  refine IsIntegral.multiset_sum fun μ m => ?_
  obtain ⟨v, v0, hvImpl⟩ := exists_mulVec_eq_zero_iff.2 ((eval_charpoly _ μ).symm.trans (Polynomial.isRoot_of_mem_roots m))
  replace hvImpl : T.map ofRealHom *ᵥ v = μ • v := by
    rw [sub_mulVec, sub_eq_zero, scalar_apply, diagonal_const_mulVec] at hvImpl
    exact hvImpl.symm
  obtain rfl | valueNeZero_2 := eq_or_ne μ 0
  · exact isIntegral_zero
  have k := congrArg (fun M : FlipCondition D.n ℝ => M.map ofRealHom *ᵥ v) r
  simp only [Matrix.map_mul, ← mulVec_mulVec, hvImpl, mulVec_smul] at k
  replace k : (-(A * A)).map (Rat.cast : ℚ → ℂ) *ᵥ v = (μ ^ 2) • v := by
    rw [pow_two, mul_smul, smul_right_injective _ valueNeZero_2 k]
    exact congrArg (· *ᵥ v) (Matrix.ext fun i j => (ofReal_ratCast _).symm)
  refine IsIntegral.of_pow two_pos ⟨_, (-(A * A)).charpoly_monic, (smul_eq_zero.1 ((ev k _).symm.trans ?_)).resolve_right v0⟩
  rw [aeval_self_charpoly, Matrix.map_zero _ Rat.cast_zero, zero_mulVec]

theorem tor (auImpl : SiegelModularVarieties.F.SubfieldCountableCondition) : TorsionPointsIsOfFinAddOrder := by
  intro D y c
  classical
  obtain ⟨K, _, _, matrixInProof_172, grpOverEqSpan⟩ : ∃ K : snocLast, FiniteDimensional ℚ K ∧ IsGalois ℚ K ∧ I ∈ K ∧ ∀ i, comapIdentity y i ∈ K := by
    have it : ∀ o : Option (Fin D.n), IsIntegral ℚ (o.elim I (comapIdentity y)) := fun o => by
      cases o
      · exact IsIntegral.of_pow two_pos ((congrArg _ I_sq).mpr isIntegral_one.neg)
      · exact isIntegralComapIdentity c _
    obtain ⟨f, hf⟩ : ∃ f : Polynomial ℚ, ∀ o : Option (Fin D.n), o.elim I (comapIdentity y) ∈ f.rootSet ℂ :=
      ⟨∏ o : Option (Fin D.n), minpoly ℚ (o.elim I (comapIdentity y)), fun o => (Polynomial.mem_rootSet_of_ne
        (Finset.prod_ne_zero_iff.2 fun o _ => minpoly.ne_zero (it o))).2 (by
          rw [map_prod]; exact Finset.prod_eq_zero (Finset.mem_univ o) (minpoly.aeval _ _))⟩
    have := IntermediateField.adjoin_rootSet_isSplittingField (L := ℂ) (p := f) (IsAlgClosed.splits _)
    have := Polynomial.IsSplittingField.finiteDimensional (IntermediateField.adjoin ℚ (f.rootSet ℂ)) f
    have := Normal.of_isSplittingField (E := IntermediateField.adjoin ℚ (f.rootSet ℂ)) f
    exact ⟨IntermediateField.adjoin ℚ (f.rootSet ℂ), inferInstance, {}, IntermediateField.subset_adjoin _ _ (hf none),
      fun i => IntermediateField.subset_adjoin _ _ (hf (some i))⟩
  let ι : FlipCondition D.n K →+* FlipCondition D.n ℂ := (algebraMap K ℂ).mapMatrix
  have inj : Function.Injective ι := map_injective (algebraMap K ℂ).injective
  have smImpl : ∀ a ∈ K, ∀ M ∈ ι.range, a • M ∈ ι.range := fun a h _ ⟨M, e⟩ => e ▸ ⟨(⟨a, h⟩ : K) • M, rfl⟩
  have tendstoGtAtTop : D.ofRealIdentity_2 y ∈ ι.range := ⟨ad D.L K fun i => ⟨_, grpOverEqSpan i⟩, algebraMapIdentity_2 _ _⟩
  have k2Impl : (2 : ℂ)⁻¹ ∈ K := inv_mem (ofNat_mem K 2)
  have r1 : D.natDegreeNeEval_2 y ∈ ι.range := neg_mem (smImpl _ k2Impl _ (add_mem (smImpl _ matrixInProof_172 _ tendstoGtAtTop) (pow_mem tendstoGtAtTop 2)))
  have r2 : D.pm y ∈ ι.range := smImpl _ k2Impl _ (sub_mem (smImpl _ matrixInProof_172 _ tendstoGtAtTop) (pow_mem tendstoGtAtTop 2))
  have en : ∀ M ∈ ι.range, ∀ i j, M i j ∈ K := fun _ ⟨M, e⟩ i j => e ▸ (M i j).2
  choose s hs using fun τ : K ≃ₐ[ℚ] K => (auImpl K.toSubfield (Finsupp.Countable.of_moduleFinite (R := ℚ) (M := K))).1
    ((algebraMap K ℂ).comp (τ : K →+* K))
  replace hs : ∀ (τ : K ≃ₐ[ℚ] K) (a : K), s τ a = τ a := hs
  have cm : ∀ (σ : ℂ ≃+* ℂ) a b, Commute ((evalGtIdentity D y a).map σ) (evalGtIdentity D y b) := fun σ a b => by
    have k : Commute (σ.symm.mapMatrix (D.ofRealIdentity_2 y)) (D.ofRealIdentity_2 y) := by
      have := mulIdentity_3 (L := D.L) (comapIdentity y) (σ.symm ∘ comapIdentity y)
      rw [show ad D.L ℂ (comapIdentity y) *ᵥ _ = 0 from comapIdentityEqZero c _, valueEqZero] at this
      exact (congrArg (Commute · _) (algebraMapIdentity_2 σ.symm.toRingHom (comapIdentity y))).mpr (sub_eq_zero.1 this.symm).symm
    exact commuteInProof_21 b ((congrArg (Commute _) (σ.mapMatrix.apply_symm_apply _)).mp ((commuteInProof_21 a k).map σ.mapMatrix).symm)
  obtain ⟨l, l1, l2Impl⟩ : ∃ l : List (K ≃ₐ[ℚ] K), l.Nodup ∧ ∀ τ, τ ∈ l :=
    ⟨Finset.univ.toList, Finset.nodup_toList _, fun τ => Finset.mem_toList.2 (Finset.mem_univ τ)⟩
  refine ⟨K, l.map s, inferInstance, inferInstance, fun i j => ⟨en _ r1 i j, en _ r2 i j⟩, fun τ => ?_, cm,
    fun a isNonarchimedeanFactorial a0 => ?_⟩
  · obtain ⟨i, p, rfl⟩ := List.getElem_of_mem (l2Impl τ)
    refine ⟨⟨i, by simpa using p⟩, fun a => by simp [hs], fun j k => Fin.ext ((l1.getElem_inj_iff (hi := by
      simpa using j.2) (hj := p)).1 (AlgEquiv.ext fun a => Subtype.ext (by simpa [hs] using k a)))⟩
  obtain ⟨m, hm⟩ : evalGtIdentity D y a ∈ ι.range := add_mem (add_mem (smImpl _ isNonarchimedeanFactorial _ r1) (smImpl _ (inv_mem isNonarchimedeanFactorial) _ r2))
    (sub_mem (sub_mem (one_mem _) r1) r2)
  have e : ∀ τ : K ≃ₐ[ℚ] K, (evalGtIdentity D y a).map (s τ) = ι (m.map τ) := fun τ => hm ▸ Matrix.ext fun i j => hs τ _
  have mp : ∀ ρ τ : K ≃ₐ[ℚ] K, (ρ : K →+* K).mapMatrix (m.map τ) = m.map (ρ * τ) := fun _ _ => rfl
  have c2 : ∀ ρ τ : K ≃ₐ[ℚ] K, Commute (m.map ρ) (m.map τ) := fun ρ τ => by
    have := Commute.map (Commute.of_map inj (x := m.map (τ⁻¹ * ρ)) (y := m) (by
      rw [← e, hm]; exact cm _ a a)) (τ : K →+* K).mapMatrix
    rwa [mp, mul_inv_cancel_left] at this
  choose g hg using fun i j => (IsGalois.mem_range_algebraMap_iff_fixed (F := ℚ)
    ((l.map fun τ : K ≃ₐ[ℚ] K => m.map τ).prod i j)).2 fun ρ => congrFun (congrFun ((map_list_prod
      (ρ : K →+* K).mapMatrix _).trans (List.Perm.prod_eq' (by
        rw [List.map_map, show _ ∘ _ = (fun τ : K ≃ₐ[ℚ] K => m.map τ) ∘ (ρ * ·) from funext (mp ρ), ← List.map_map]
        exact ((List.perm_ext_iff_of_nodup l1 (l1.map (mul_right_injective ρ))).2 fun τ => iff_of_true (l2Impl τ)
          (List.mem_map.2 ⟨ρ⁻¹ * τ, l2Impl _, mul_inv_cancel_left _ _⟩)).map _)
        (List.pairwise_map.2 (List.pairwise_of_forall c2))).symm) i) j
  have eg : (of g).map (Rat.cast : ℚ → ℂ) = ((l.map s).map fun σ : ℂ ≃+* ℂ => (evalGtIdentity D y a).map σ).prod := by
    rw [List.map_map, show (fun σ : ℂ ≃+* ℂ => (evalGtIdentity D y a).map σ) ∘ s = ι ∘ fun τ : K ≃ₐ[ℚ] K => m.map τ from funext e,
      ← List.map_map, ← map_list_prod]
    exact Matrix.ext fun i j => (map_ratCast (algebraMap K ℂ) _).symm.trans (congrArg (algebraMap K ℂ) (hg i j))
  obtain ⟨g1, g2, continuousLinearMapInProof⟩ : MvPolynomialIsHomogeneousCondition D.L ((of g).map (Rat.cast : ℚ → ℂ)) ∧ IsUnit ((of g).map (Rat.cast : ℚ → ℂ)) ∧
      (of g).map (Rat.cast : ℚ → ℂ) *ᵥ comapIdentity y = comapIdentity y := by
    rw [eg]
    refine List.prod_induction (fun M => MvPolynomialIsHomogeneousCondition D.L M ∧ IsUnit M ∧ M *ᵥ comapIdentity y = comapIdentity y) (fun M M' p q => ⟨p.1.mul q.1,
      p.2.1.mul q.2.1, by rw [← mulVec_mulVec, q.2.2, p.2.2]⟩) ⟨fun x => by rw [one_mul, mul_one, one_mulVec], isUnit_one,
        one_mulVec _⟩ fun M k => ?_
    obtain ⟨σ, -, rfl⟩ := List.mem_map.1 k
    obtain ⟨h1, h2⟩ := powIdentityCharZero c.1 a0
    have z : evalGtIdentity D y a *ᵥ (σ.symm ∘ comapIdentity y) = σ.symm ∘ comapIdentity y := by
      rw [addMulVecSubMulVecEq a (s := 0) (by rw [homogeneousComponentEqBind, smul_mulVec, show ad D.L ℂ (comapIdentity y) *ᵥ _ = 0 from comapIdentityEqZero c _, smul_zero, zero_smul])]
      simp [subMemSubmodule]
    refine ⟨mapMatrixInProof σ.symm.toRingHom ((congrArg _ (σ.mapMatrix.symm_apply_apply _)).mpr h1),
      (IsUnit.of_mul_eq_one _ h2).map σ.mapMatrix, funext fun i => ?_⟩
    have := σ.toRingHom.map_mulVec (evalGtIdentity D y a) (σ.symm ∘ comapIdentity y) i
    rw [z, show σ.toRingHom ∘ σ.symm ∘ comapIdentity y = comapIdentity y from funext fun j => σ.apply_symm_apply _] at this
    exact this.symm.trans (σ.apply_symm_apply _)
  have fx : matrixInProof_4 (of g) *ᵥ y = y := funext fun i => ofReal_injective (congrFun ((comapIdentityEqOfReal _ y).trans ((congrArg (· *ᵥ comapIdentity y)
    (Matrix.ext fun i j => ofReal_ratCast _)).trans continuousLinearMapInProof)) i)
  exact ⟨of g, idealIsGeneral c.1 g1 g2 fx, fx, eg⟩

end PureShimura.H.MaxStepsIsLeTheory
