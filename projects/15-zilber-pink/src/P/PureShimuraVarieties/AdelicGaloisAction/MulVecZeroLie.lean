import P.PadicFrobeniusMethod.FrobeniusEigenvalues.TopLie
import P.PureShimuraVarieties.RootsAndWeights.RangeMatrixCondition
import P.PureShimuraVarieties.RootsAndWeights.ExistsMatrixBlockDiagonal
import P.PureShimuraVarieties.AdelicGaloisAction.MulDistinct

set_option autoImplicit false
noncomputable section
namespace PureShimura.LT.M
open Matrix Complex PureShimura.Lie PureShimura.L PureShimura.Top PureShimura.Top.U PureShimura.LT.M.InlCondition
open scoped ComplexOrder
variable {n r : ℕ} {L : LieLattice n} {J : MatrixMvPolynomialCondition n ℝ} {E : dualNumber} {A : Matrix (Fin r) (Fin r) ℤ} {ι : Type} [Fintype ι] [DecidableEq ι]

attribute [local instance 100] LieRing.ofAssociativeRing in
theorem xEqAlgebraMap_2 (P : IntermediateFieldMatrixSubmoduleData L J E A ⊤) (hJImpl : J ∈ pts L) (cm : FiniteDimensionalStarCondition E) (differentiableOnIdentity : Ab A (Set.range P.μ)) :
    ∃ s : Finset (Fin r → ℤ), s.Nonempty ∧ ∃ R : InlCondition L J E s,
      (∀ x, R.ρ x = 0 ↔ ∀ i, colIdentity L ℂ x (P.e i) = 0 ∧ colIdentity L ℂ x (P.f i) = 0) ∧
        ∀ M, (∀ x, M * R.ρ x = R.ρ x * M) → ∃ w : ℂ, M = w • 1 := by
  have : LieAlgebra.IsKilling ℂ (G L) := letIInProof_2 L ℂ hJImpl
  obtain ⟨ϖ, ⟨finsuppStrictBound, w⟩, mapDomainEqDegree⟩ := differentiableOnIdentity
  have d := detNeZero_3 P.aevalIff_3.1
  have t := P.aevalIff_3.1.two
  obtain ⟨s, a, ratFuncEqTop, valuationLePow⟩ := rangeLePow_2 d w
  have r' := matrixGt_14 t P.aevalIff_3.1.neg ratFuncEqTop valuationLePow
  have top := PullBindCondition.top P hJImpl cm
  obtain ⟨sf, pderivGt⟩ : _ ∧ ValuationSubmonoidCondition (L := G L) A P.e P.f := PullBindCondition.pderivGt P cm (RingEquiv.refl ℂ)
  have ne := fun i => (P.mem i).1
  obtain ⟨ρ, lie, val, z⟩ := pderivGt.mulEqZero_4 d t ne r' matrixIdentity_163 top
  have o := (a 0).2 .z
  have ne' : ∀ i, matrixInProof_97 s i ≠ 0 := fun i => (P.aevalIff_3.1.con {i | matrixInProof_97 s i ≠ 0} ((Function.ne_iff.1 finsuppStrictBound).imp fun i b q => b (by
      simpa [q] using (congrFun₂ (matrixEqDiagonal t ratFuncEqTop valuationLePow i) ⟨0, o⟩ ⟨0, o⟩).symm)) fun i b j c q => b (by
      have := r'.he i j
      rw [q, zero_lie, zero_lie, ← Int.cast_smul_eq_zsmul ℂ] at this
      exact (smul_eq_zero.1 this.symm).resolve_left (Int.cast_ne_zero.2 c))).ge trivial
  have matrixSumApply : ∀ i p q, matrixInProof_97 s i p q ∈ E := fun i p q => by rw [matrixInProof_97, of_apply]; split_ifs; exacts [one_mem _, zero_mem _]
  have subringInProof_42 : ∀ M, (∀ x, M * ρ x = ρ x * M) → ∃ w : ℂ, M = w • 1 := fun M u => by
    obtain ⟨e, k⟩ := mEqDiagonal d t ratFuncEqTop valuationLePow (M := M) fun i => ⟨by rw [← (val i).1]; exact u _, by rw [← (val i).2]; exact u _⟩
    have y : ∀ m (b : SingleLieSubalgebraCases A ϖ m), M.diag ⟨m, (a m).2 b⟩ = M.diag ⟨0, o⟩ := fun m b => by
      induction b with
      | z => rfl
      | s m i b ih => exact (k ⟨m, (a m).2 b⟩ i).trans ih
    exact ⟨M.diag ⟨0, o⟩, e.trans ((congrArg diagonal (funext fun m : s => y m ((a m).1 m.2))).trans (smul_one_eq_diagonal _).symm)⟩
  refine ⟨s, ⟨0, o⟩, ⟨ρ, _, lie, dDvdT (L := G L) top lie val z, singleSubmodule ρ lie (fun i => ⟨(P.mem i).2.1, fun p q =>
    Set.mem_of_eq_of_mem (congrFun₂ (val i).1 p q) (matrixSumApply i p q), fun p q => 
    Set.mem_of_eq_of_mem (congrFun₂ (val i).2 p q) (matrixSumApply i q p)⟩) z top, fun p => ⟨prod_mem fun i _ => zpow_mem
    (inv_mem (neg_mem (PullBindCondition.subalgebraMatrixOfReal P cm i))) _, ?_⟩, equivPerm_3 (starRingEndInProof_3 L) subgroupInProof_5 xIdentity_43 (fun i => (P.mem i).2.2) top lie val z sf,
    fun x b => xEqZero_2 hJImpl (ext_of_mulVec_single fun l => (PullBindCondition.gen P (LinearMap.ker (ad L ℂ x).mulVecLin) (fun x u y v => ?_)
      (fun σ i => ?_) _).trans (zero_mulVec _).symm), fun σ => ?_⟩, fun x => ⟨cardEqLinearMap (L := G L) top lie val pderivGt r' d t ne ne', z x⟩, subringInProof_42⟩
  · simp only [star_prod, star_zpow₀, star_inv₀, star_neg, show ∀ i, star (P.c i) = P.c i from fun i => (sf i).2.1]
  · rw [LinearMap.mem_ker, mulVecLin_apply] at u v ⊢
    rw [colIdentity, arithmeticEqMvPolynomial, u, v, valueEqZero, zero_mulVec, mulVec_zero, add_zero]
  · have : σ ∘ (ad L ℂ (σ.symm ∘ x) *ᵥ P.e i) = σ ∘ (0 : MatrixMvPolynomialCondition n ℂ) := congrArg (fun w : MatrixMvPolynomialCondition n ℂ => σ ∘ w)
      (cardEqLinearMap (L := G L) top lie val pderivGt r' d t ne ne' (b σ.symm) i).1
    rwa [mulVecDotProductEq_6, xIdentity_37, submoduleInProof_50] at this
  obtain ⟨q, hq⟩ := wittVector_3 (L := G L) (x := σ.symm ∘ comapIdentity J) lie val z pderivGt d (matrixEqDiagonal t ratFuncEqTop valuationLePow) (γ := σ.symm I) (μ := P.μ σ) fun i =>
    ⟨(xIdentitySubgroupEq (P.torsionPoints σ i)).trans (congrArg (· • P.e i) (by rw [map_mul, map_intCast])),
      (xIdentitySubgroupEq (PullBindCondition.relIndexIdentity P cm σ i)).trans (congrArg (· • P.f i) (by rw [map_neg, map_mul, map_intCast]))⟩
  obtain ⟨j, hj⟩ := addIdentity_233 (ν := fun m : s => m.1 ⬝ᵥ P.μ σ) fun m m' =>
    (sub_dotProduct _ _ _).symm.trans_le (mapDomainEqDegree _ ⟨σ, rfl⟩ _ _ ((a _).1 m.2) ((a _).1 m'.2))
  refine ⟨2 * q - 2 * j - 1, (-1) ^ j, fun m => 2 * j + 1 - 2 * (m.1 ⬝ᵥ P.μ σ : ℤ), zpow_ne_zero _ (by norm_num), fun m => ?_, ?_⟩
  · have u : 0 < ∏ i, ((-(σ (P.c i)).re)⁻¹ * (-1) ^ P.μ σ i) ^ m.1 i := Finset.prod_pos fun i _ => zpow_pos (PullBindCondition.mvPolynomialPolynomial_3 P hJImpl cm σ i) _
    have v : σ (∏ i, (-P.c i)⁻¹ ^ m.1 i) = (∏ i, (-(σ (P.c i)).re)⁻¹ ^ m.1 i : ℝ) := by
      push_cast
      simp only [map_prod, map_zpow₀, map_inv₀, map_neg, conj_eq_iff_re.1 ((PullBindCondition.pderivGt P cm σ).1 _).2.1]
    simp only [mul_zpow, Finset.prod_mul_distrib, ← _root_.zpow_mul, prodEqSum_3, mul_comm (P.μ σ _)] at u
    rw [v, ofReal_re]
    rcases hj m with g | g <;> rw [show ∑ i, _ = _ from g] at u <;> simp only [g]
    · exact ⟨.inl (by ring), u.trans_eq (by ring)⟩
    · exact ⟨.inr (by push_cast; ring), u.trans_eq (by rw [zpow_add_one₀ (by norm_num)]; push_cast; ring)⟩
  · refine (congrArg (fun M : Matrix s s ℂ => (2 : ℂ) • M.map σ) hq).trans ?_
    refine (congrArg _ (diagonal_map (map_zero σ))).trans ((diagonal_smul _ _).symm.trans (congrArg diagonal (funext fun m => ?_)))
    simp only [Pi.smul_apply, smul_eq_mul, map_mul, map_sub, map_ratCast, map_intCast, RingEquiv.apply_symm_apply]
    push_cast; ring
theorem InlCondition.blockDiagonalIdentity_8 (R : InlCondition L J E ι) {κ τ : Type} [Fintype κ] [DecidableEq κ] [Fintype τ] [DecidableEq τ] [Nonempty κ]
    (o : τ ≃ ι × κ) : ∃ R' : InlCondition L J E τ, ∀ x, R'.ρ x = (blockDiagonal fun _ => R.ρ x).submatrix o o ∧ (R'.ρ x = 0 ↔ R.ρ x = 0) := by
  obtain ⟨Φ, d, a, b, c⟩ := existsMatrixBlockDiagonal (E := E) o
  refine ⟨⟨Φ.toLinearMap ∘ₗ R.ρ, fun j => R.h (o j).1, fun x y => (congrArg Φ (R.lie x y)).trans (by
    rw [map_sub, map_mul, map_mul]; rfl), fun x => (c _).1 (R.tr x), fun k => (c _).2.2.2 (R.existsNeZeroInjective k), fun p => R.hm _, fun x => ?_,
    fun x z => R.inj x fun σ => a _ (z σ), fun σ => ?_⟩, fun x => ⟨d _, a _, fun u => (congrArg Φ u).trans (map_zero Φ)⟩⟩
  · have := congrArg Φ (R.equivPerm_3 x)
    rwa [map_add, map_mul, map_mul, map_zero, b, (c _).2.1] at this
  · obtain ⟨a, η, ε, u, v, w⟩ := R.torsionPoints σ
    have := congrArg Φ w
    rw [map_smul, b, (c _).2.2.1] at this
    exact ⟨a, η, fun j => ε (o j).1, u, fun j => v _, this⟩

theorem bIdentity_46 (R : InlCondition L J E (Fin (r + 1))) {e : Fin r → MatrixMvPolynomialCondition n ℂ} (h : ∀ i, R.ρ (e i) = single i.castSucc i.succ 1 ∧ e i ∈ R.subringInProof_3)
    {B} (t : trace B = 0) : ∃ x ∈ R.subringInProof_3, R.ρ x = B := mMemW (R.subringInProof_3.map R.ρ) (by
  rintro _ ⟨x, -, rfl⟩ _ ⟨y, v, rfl⟩
  exact ⟨_, subringMembership_47 v x, R.lie x y⟩) (fun i => ⟨⟨_, (h i).2, (h i).1⟩, _, R.subringInProof_3.smul_mem (-R.h i.succ / R.h i.castSucc)
    (starMemSubring (h i).2), Matrix.ext fun p q => mul_left_cancel₀ (R.canonicalHeights_2 p) (by
      rw [map_smul, Matrix.smul_apply, smul_eq_mul, mul_left_comm, R.starIdentity_4, (h i).1, single_apply, single_apply,
        if_congr and_comm rfl rfl]
      split_ifs with d
      · rw [← d.1, ← d.2, star_one, neg_one_mul, mul_neg, div_mul_cancel₀ _ (R.canonicalHeights_2 _), neg_neg, mul_one]
      · simp)⟩) t
theorem mulVecZeroLie : FlipClosedCondition.LieRangeCondition_3 := fun D E _ _ P cm z differentiableOnIdentity => by
  obtain ⟨s, a, R₀, kroneckerMapEqTrace, subringInProof_42⟩ := xEqAlgebraMap_2 P D.mem cm differentiableOnIdentity
  have := a.card_pos
  have := a.to_subtype
  obtain ⟨R, c⟩ := R₀.blockDiagonalIdentity_8 (Fintype.equivFinOfCardEq (α := s × Fin 3) (n := s.card * 3 - 1 + 1) (by simp; omega)).symm
  obtain ⟨D', α, b1Impl, -, b2Impl, P', b3Impl, R', -, k, -, e⟩ := R.injectiveIdentity cm (by omega) z
  have q : ∀ b, ad D'.L ℂ b * FlipClosedCondition.idealEqFinrank α = 0 ↔ ∀ x, ad D'.L ℂ b *ᵥ mvPolynomialInProof_5 ℂ α *ᵥ x = 0 := fun b => ext_iff_mulVec.trans
    (forall_congr' fun x => by rw [zero_mulVec, ← mulVec_mulVec]; rfl)
  have q' : ∀ (σ : ℂ ≃+* ℂ) b, ad D'.L ℂ b * FlipClosedCondition.idealEqFinrank α = 0 → ad D'.L ℂ (σ ∘ b) * FlipClosedCondition.idealEqFinrank α = 0 := fun σ b u => (q _).2 fun x => by
    rw [← xIdentity_37 σ x, ← mvPolynomialPolynomial_3, ← mulVecDotProductEq_6, (q b).1 u, submoduleInProof_50]
  refine ⟨D', α, b1Impl, b2Impl, ⟨⟨1, fun _ => _, fun _ => _, fun _ => ⊤, fun _ => P', cm, ⟨iSup_const, fun i j d =>
    (d (Subsingleton.elim i j)).elim⟩, fun _ => ⟨b3Impl.1, cartanMatrixPosDef.1, by omega, b3Impl.2⟩⟩⟩, posOfNeZeroMem P' D'.mem, fun σ =>
    ⟨LinearMap.ker (R'.natDegreeNeEval_2 σ), fun x y u => (R'.mulIdentity_227 σ x y).trans (by rw [LinearMap.mem_ker.1 u, mul_zero, zero_mul, sub_zero]),
    fun x => ?_⟩, fun x u v => R'.inj x fun σ => dEqSingle _ (fun x => (c x).1) subringInProof_42 (fun y => sub_eq_zero.1 ?_) (fun B t w => ?_) (R'.tr _)⟩
  · have y : ∀ w, colIdentity D.L ℂ (σ.symm ∘ x) w = 0 ↔ colIdentity D.L ℂ x (σ ∘ w) = 0 := fun w => ⟨fun u => by
      rw [colIdentity, ← xIdentity_37 σ x, ← mulVecDotProductEq_6, show _ *ᵥ w = 0 from u, submoduleInProof_50], fun u => by rw [colIdentity, ← xIdentity_34 σ w, ← mulVecDotProductEq_6, show _ *ᵥ σ ∘ w = 0 from u, submoduleInProof_50]⟩
    rw [LinearMap.mem_ker, mulIdentity_99, show σ.symm ∘ (FlipClosedCondition.idealEqFinrank α *ᵥ x) = _ from mvPolynomialPolynomial_3 σ.symm x, k]
    exact (σ.mapMatrix.map_eq_zero_iff.trans ((c _).2.trans (kroneckerMapEqTrace _))).trans (forall_congr' fun i => and_congr (y _) (y _))
  · rw [← k, ← R'.lie, (q _).1 (q' σ x u), map_zero]
  · obtain ⟨b, m, rfl⟩ := bIdentity_46 R' e t
    rw [← sub_eq_zero, ← R'.lie, ← xIdentity_37 σ b, ← mulVecDotProductEq_6, show _ *ᵥ σ.symm ∘ b = 0 from v _ (q' _ b ((q b).2 fun y => ?_)), submoduleInProof_50, map_zero]
    rw [mulVecDotProductEq, neg_eq_zero]
    exact xEqY_46 cm (subringMembership_47 m _) (zero_mem _) (by rw [R'.lie, k, w, sub_self, map_zero])
end PureShimura.LT.M
