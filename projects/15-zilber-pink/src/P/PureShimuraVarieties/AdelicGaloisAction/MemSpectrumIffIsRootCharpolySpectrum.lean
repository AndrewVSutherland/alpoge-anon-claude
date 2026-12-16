import P.PureShimuraVarieties.AdelicGaloisAction.Subgroup
import P.PureShimuraVarieties.AdelicGaloisAction.ExistsIso
import P.PureShimuraVarieties.AdelicGaloisAction.MvPolynomialIdentity
import P.PureShimuraVarieties.AdelicGaloisAction.PderivGtMatrix

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace PureShimura.LT.A.K
open Matrix PureShimura.L PureShimura.Lie Complex Module
open PureShimura.SpecialClosureComplexity (adjoinFiniteDimensional wt rangeIdentity_2 inlEqMvPolynomial IsComplToBilinCondition isMaximalIffAlgebraMap PlaceSubmoduleCondition PrimeIntermediateFieldCondition)
variable {n : ℕ} {L : LieLattice n} {J : MatrixMvPolynomialCondition n ℝ}

section
variable {K K' : Type} [Field K] [Field K'] (τ : K ≃+* K') {U V : adjoinFiniteDimensional n K} {a h x y : MatrixMvPolynomialCondition n K}
def toRingHomInProof : MatrixMvPolynomialCondition n K →ₛₗ[τ.toRingHom] MatrixMvPolynomialCondition n K' :=
  ⟨⟨fun x => τ ∘ x, fun _ _ => funext fun _ => map_add τ _ _⟩, fun _ _ => funext fun _ => map_mul τ _ _⟩
theorem xIdentity_209 (x : MatrixMvPolynomialCondition n K) : toRingHomInProof τ.symm (toRingHomInProof τ x) = x := funext fun _ => τ.symm_apply_apply _
theorem xIdentity_210 (x : MatrixMvPolynomialCondition n K') : toRingHomInProof τ (toRingHomInProof τ.symm x) = x := funext fun _ => τ.apply_symm_apply _
theorem surjectiveInProof_43 : Function.Surjective (toRingHomInProof (n := n) τ) := fun x => ⟨_, xIdentity_210 τ x⟩
theorem iffXIdentityMapZero : toRingHomInProof τ x = 0 ↔ x = 0 := ⟨fun e => by rw [← xIdentity_209 τ x, e, map_zero], fun e => by rw [e, map_zero]⟩
theorem mulVecDotProductEq_29 (M : FlipCondition n K) (x : MatrixMvPolynomialCondition n K) : toRingHomInProof τ (M *ᵥ x) = M.map τ *ᵥ toRingHomInProof τ x := funext fun i =>
  show τ ((M *ᵥ x) i) = (M.map τ *ᵥ τ ∘ x) i by simp [mulVec, dotProduct]
theorem matrixSumApplyEq_4 (x : MatrixMvPolynomialCondition n K) : ad L K' (toRingHomInProof τ x) = (ad L K x).map τ := Matrix.ext fun i j =>
  show ad L K' (τ ∘ x) i j = _ by simp [ad, Matrix.sum_apply]
theorem mulVecDotProductEq_21 (x y : MatrixMvPolynomialCondition n K) : ad L K' (toRingHomInProof τ x) *ᵥ toRingHomInProof τ y = toRingHomInProof τ (ad L K x *ᵥ y) := by rw [mulVecDotProductEq_29, matrixSumApplyEq_4]
theorem mulVecDotProductEq_23 (x y : MatrixMvPolynomialCondition n K) : subalgebraInProof_15 L (toRingHomInProof τ x) (toRingHomInProof τ y) = τ (subalgebraInProof_15 L x y) :=
  show (τ ∘ x) ⬝ᵥ isKillingDistinct L K' *ᵥ (τ ∘ y) = τ (x ⬝ᵥ isKillingDistinct L K *ᵥ y) by simp [isKillingDistinct, mulVec, dotProduct]
theorem rangeIdentityMembership_2 (m : x ∈ rangeIdentity_2 L h) : toRingHomInProof τ x ∈ rangeIdentity_2 L (toRingHomInProof τ h) := Submodule.mem_comap.1 (vMemW _ (fun i _ v e => Submodule.mem_comap.2
  (rangeIdentityIffSubgroup.2 (vMemSubgroup_2 (i := i) trivial (by rw [mulVecDotProductEq_21, e, Int.cast_smul_eq_zsmul, Int.cast_smul_eq_zsmul, map_zsmul])))) (rangeIdentityIffSubgroup.1 m))
theorem rangeIdentityIff : toRingHomInProof τ x ∈ rangeIdentity_2 L (toRingHomInProof τ h) ↔ x ∈ rangeIdentity_2 L h := ⟨fun m => by simpa only [xIdentity_209] using rangeIdentityMembership_2 τ.symm m, rangeIdentityMembership_2 τ⟩
theorem AtTopCondition.map (e : AtTopCondition L x y) : AtTopCondition L (toRingHomInProof τ x) (toRingHomInProof τ y) := fun m ρ k => by
  obtain ⟨φ, f⟩ : ∃ φ : MatrixMvPolynomialCondition n K →ₗ[K] FlipCondition m K, ∀ v, φ v = τ.symm.toRingHom.mapMatrix (ρ (toRingHomInProof τ v)) :=
    ⟨⟨⟨fun v => τ.symm.toRingHom.mapMatrix (ρ (toRingHomInProof τ v)), fun u v => by simp only [map_add]⟩, fun c v => Matrix.ext fun i j =>
      show τ.symm (ρ (toRingHomInProof τ (c • v)) i j) = c * τ.symm (ρ (toRingHomInProof τ v) i j) by
        rw [map_smulₛₗ, map_smul]; exact (map_mul τ.symm _ _).trans (congrArg (· * _) (τ.symm_apply_apply c))⟩, fun _ => rfl⟩
  have := e m φ fun u v => by rw [f, f, f, colIdentity, ← mulVecDotProductEq_21, ← colIdentity, k, map_sub, map_mul, map_mul]
  rw [f, f, RingHom.mapMatrix_apply, RingHom.mapMatrix_apply, charpoly_map, charpoly_map] at this
  exact Polynomial.map_injective _ τ.symm.injective this
variable (L U V a) in
structure polynomialInProof_3 (ε : FlipCondition n K) : Prop where
  pr : ∀ x, ε *ᵥ x ∈ U ∧ (x ∈ U → ε *ᵥ x = x) ∧ ∀ y, ε *ᵥ ad L K x *ᵥ y = ad L K x *ᵥ ε *ᵥ y
  min : ∀ W : adjoinFiniteDimensional n K, (∀ x y, y ∈ W → ad L K x *ᵥ y ∈ W) → ∀ w, w ∈ W → w ∈ U → w = 0 ∨ ∀ x, x ∈ U → x ∈ W
  le : (∀ x, x ∈ V → x ∈ U) ∧ (¬ ∀ x, x ∈ U → x ∈ V) ∧ a ∈ U ∧ ∀ x y, x ∈ V → y ∈ V → ad L K x *ᵥ y ∈ V
  nd : ∀ x, x ∈ V → (∀ y, y ∈ V → subalgebraInProof_15 L x y = 0) → x = 0
  differentiableOnIdentity : ∀ x, (ad L K a *ᵥ ad L K a *ᵥ x = 0 → ad L K a *ᵥ x = 0) ∧
    ∀ y, x ∈ U → ad L K a *ᵥ x = 0 → ad L K a *ᵥ y = 0 → ad L K x *ᵥ y = 0
  valuationBound : ∀ x, x ∈ V → (∀ y, y ∈ V → ad L K a *ᵥ y = 0 → ad L K x *ᵥ y = 0) → ad L K a *ᵥ x = 0
  sp : ∀ W : adjoinFiniteDimensional n K, (∀ s, s ∈ V → ad L K a *ᵥ s = 0 → (∀ v, v ∈ rangeIdentity_2 L s) → s ∈ W) → ∀ x, x ∈ V → ad L K a *ᵥ x = 0 → x ∈ W
theorem polynomialInProof_3.map {ε : FlipCondition n K} (p : polynomialInProof_3 L U V a ε) : polynomialInProof_3 L (U.comap (toRingHomInProof τ.symm)) (V.comap (toRingHomInProof τ.symm)) (toRingHomInProof τ a) (ε.map τ) := by
  refine ⟨?_, fun W => ?_, ?_, ?_, ?_, ?_, fun W => ?_⟩ <;>
    simp only [(surjectiveInProof_43 τ).forall, Submodule.mem_comap, mulVecDotProductEq_21, ← mulVecDotProductEq_29 τ ε, xIdentity_209, iffXIdentityMapZero, mulVecDotProductEq_23, rangeIdentityIff, map_eq_zero]
  exacts [fun x => ⟨(p.pr x).1, fun m => congrArg _ ((p.pr x).2.1 m), fun y => congrArg _ ((p.pr x).2.2 y)⟩,
    p.min (W.comap (toRingHomInProof τ)), p.le, p.nd, p.differentiableOnIdentity, p.valuationBound, p.sp (W.comap (toRingHomInProof τ))]
theorem polynomialInProof_3.colIdentity {ε : FlipCondition n K} (p : polynomialInProof_3 L U V a ε) (x y : MatrixMvPolynomialCondition n K) : ad L K (ε *ᵥ x) *ᵥ y = ε *ᵥ ad L K x *ᵥ y := by
  rw [mulVecDotProductEq, ← (p.pr y).2.2, mulVecDotProductEq x, mulVec_neg]
theorem polynomialInProof_3.mvPolynomialIsHomogeneous_2 {ε : FlipCondition n K} (p : polynomialInProof_3 L U V a ε) (x y : MatrixMvPolynomialCondition n K) : ε *ᵥ ad L K x *ᵥ y = ad L K (ε *ᵥ x) *ᵥ ε *ᵥ y := by
  rw [p.colIdentity, (p.pr x).2.2, (p.pr x).2.2, (p.pr _).2.1 (p.pr y).1]
theorem polynomialInProof_3.idImpl {ε : FlipCondition n K} (p : polynomialInProof_3 L U V a ε) : idealMvPolynomial_6 L U := fun x y m => by rw [← (p.pr y).2.1 m, ← (p.pr x).2.2]; exact (p.pr _).1
variable (L U V a) in
def PostCarrier : Prop := ∃ x, x ∈ V ∧ ad L K a *ᵥ x = 0 ∧ (¬ ∀ v, v ∈ U → v ∈ rangeIdentity_2 L x) ∧ ∃ W : adjoinFiniteDimensional n K, (∀ v, v ∈ W → v ∈ U ∧ v ∈ rangeIdentity_2 L x) ∧
  (∀ u v, u ∈ V → v ∈ W → ad L K u *ᵥ v ∈ W) ∧ ∃ z, z ∈ W ∧ ¬ z = 0 ∧ IsNilpotent (ad L K z)
theorem PostCarrier.map (o : PostCarrier L (U.comap (toRingHomInProof τ.symm)) (V.comap (toRingHomInProof τ.symm)) (toRingHomInProof τ a)) : PostCarrier L U V a := by
  simp only [PostCarrier, (surjectiveInProof_43 τ).forall, (surjectiveInProof_43 τ).exists, Submodule.mem_comap, mulVecDotProductEq_21, xIdentity_209, iffXIdentityMapZero, rangeIdentityIff] at o
  obtain ⟨x, x1, x2Impl, powBoundInProof_2, W, w1Impl, w2Impl, z, z1Impl, z2Impl, powMemAddSubmonoid⟩ := o
  exact ⟨x, x1, x2Impl, powBoundInProof_2, W.comap (toRingHomInProof τ), w1Impl, w2Impl, z, z1Impl, z2Impl, (IsNilpotent.map_iff τ.mapMatrix.injective).1 (by rwa [matrixSumApplyEq_4] at powMemAddSubmonoid)⟩
variable [CharZero K] [IsAlgClosed K] (hJImpl : J ∈ pts L)
include hJImpl
theorem isNilpotentIdentity_4 (s : ∀ v ∈ V, ad L K x *ᵥ v ∈ V) (m : x ∈ V) (m' : y ∈ V) (d : ad L K x *ᵥ y ≠ 0) :
    ∃ z, z ∈ V ∧ ¬ z = 0 ∧ IsNilpotent (ad L K z) := by
  have rtImpl : ∀ (w v : MatrixMvPolynomialCondition n K) (μ : K), μ ≠ 0 → ad L K w *ᵥ v = μ • v → IsNilpotent (ad L K v) := fun w v μ m e =>
    isNilpotentInProof_11 (h := μ⁻¹ • w) (vMemSubgroup_2 (i := 1) one_pos (by rw [matrixMapSmulEq, smul_mulVec, e, inv_smul_smul₀ m, Int.cast_one, one_smul]))
  obtain ⟨_, ⟨u, u1, rfl⟩, u0, μ, e⟩ := vDistinct (A := ad L K x) (W := V.map (ad L K x).mulVecLin)
    (by rintro _ ⟨u, g, rfl⟩; exact ⟨_, s u g, rfl⟩) ⟨y, m', rfl⟩ d
  rw [mulVecLin_apply] at u0 e
  by_cases k : IsNilpotent (ad L K x)
  · exact ⟨x, m, fun z => d (by rw [z, valueEqZero, zero_mulVec]), k⟩
  refine ⟨_, s u u1, u0, (eq_or_ne μ 0).elim (fun z => isNilpotentInProof_3 hJImpl (N := K ∙ x) (fun v f => ?_) fun w f => ?_) fun z => rtImpl x _ μ z e⟩
  · obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 f
    rw [mulVec_smul, valueEqZero_82 (e.trans (by rw [z, zero_smul])), smul_zero]; exact zero_mem _
  · obtain ⟨t, g⟩ := Submodule.mem_span_singleton.1 (f x (Submodule.mem_span_singleton_self x))
    obtain rfl : t = 0 := by_contra fun z => k (rtImpl w x t z g.symm)
    rw [← neg_eq_zero, ← vecMulTransposeDotProductMulVecEq, valueEqZero_82 (g.symm.trans (zero_smul K x)), zero_dotProduct]
theorem polynomialIff_9 {ε : FlipCondition n K} (e1 : ε * ε = ε) (e2 : ∀ a, ε * ad L K a = ad L K a * ε) (e3Impl : IsComplToBilinCondition L (LinearMap.range ε.mulVecLin))
    (measureInProof_2 : a ∈ LinearMap.range ε.mulVecLin) (H : PlaceSubmoduleCondition L (LinearMap.range ε.mulVecLin) U a h V) :
    ∃ c, polynomialInProof_3 L (LinearMap.range ε.mulVecLin) V c ε ∧ ∀ x, x ∈ isMaximalIffAlgebraMap L (LinearMap.range ε.mulVecLin) a ↔ x ∈ V ∧ ad L K c *ᵥ x = 0 := by
  classical
  have pr : ∀ x, ε *ᵥ x ∈ LinearMap.range ε.mulVecLin ∧ (x ∈ LinearMap.range ε.mulVecLin → ε *ᵥ x = x) ∧
      ∀ y, ε *ᵥ ad L K x *ᵥ y = ad L K x *ᵥ ε *ᵥ y := fun x => ⟨⟨x, rfl⟩, fun ⟨y, e⟩ => by
    rw [← e, mulVecLin_apply, mulVec_mulVec, e1], fun y => by rw [mulVec_mulVec, e2, mulVec_mulVec]⟩
  generalize LinearMap.range ε.mulVecLin = I at *
  obtain ⟨⟨-, -, v1, v2, s⟩, -, nd, sp, tor, it⟩ := H
  have i := topIff_5.1 e3Impl.prop.2
  obtain ⟨_, ⟨b, b1Impl, rfl⟩, valuationBound⟩ := Set.exists_max_image ((fun b => (spectrum K (ad L K b)).ncard) '' (I ⊓ LinearMap.ker (evalFinrankIdentity L a) : adjoinFiniteDimensional n K))
    id ((Set.finite_le_nat (Fintype.card (Fin n))).subset (by
      rintro _ ⟨b, -, rfl⟩
      refine (Set.ncard_le_ncard (t := (ad L K b).charpoly.roots.toFinset) fun μ f => Multiset.mem_toFinset.2 ((Polynomial.mem_roots
        (charpoly_monic _).ne_zero).2 (mem_spectrum_iff_isRoot_charpoly.1 f))).trans ?_
      rw [Set.ncard_coe_finset, ← charpoly_natDegree_eq_dim (ad L K b)]
      exact (Multiset.toFinset_card_le _).trans (Polynomial.card_roots' _))) ⟨_, 0, zero_mem _, rfl⟩
  obtain ⟨c, c1, c2, c3Impl⟩ := adjoinMembership_9 hJImpl b
  have caImpl : ad L K c *ᵥ a = 0 := valueEqZero_130 hJImpl c1 (valueEqZero_82 b1Impl.2)
  have spanBoundSubmodule := iccMembership_2 hJImpl i b1Impl.1 c1
  obtain ⟨M, m1, prodEqMul⟩ := (matrixInProof_204 sp).oneLtLog
  have k : ∀ x ∈ I, ad L K a *ᵥ x = 0 → ad L K c *ᵥ x = 0 → x ∈ inrInl L I c := fun x f g g' => by
    obtain ⟨t, t1, -, t2⟩ := isNilpotentEqZero hJImpl i c2 (minimalInProof_3 := I ⊓ LinearMap.ker (evalFinrankIdentity L a)) inf_le_left ⟨spanBoundSubmodule, valueEqZero_82 caImpl⟩ (fun y f =>
      (valuationBound _ ⟨y, f, rfl⟩).trans_eq (congrArg Set.ncard (Set.ext fun μ => by
        simp only [mem_spectrum_iff_isRoot_charpoly, (submoduleMemSpanSingleton hJImpl (valueEqZero_130 hJImpl c1 (valueEqZero_5 b)) c3Impl).ad]))) (fun y f => ⟨i c y f.1,
      show ad L K a *ᵥ ad L K c *ᵥ y = 0 by
        rw [arithmeticEqMvPolynomial, valueEqZero_82 caImpl, show ad L K a *ᵥ y = 0 from f.2, valueEqZero, zero_mulVec, mulVec_zero, add_zero]⟩) x
      (Submodule.mem_sup_left ⟨f, g⟩) g'
    rwa [sub_eq_zero.1 (wEqZero_6 hJImpl i _ (sub_mem f t1.1) fun y o => ?_)]
    rw [mulIdentityNegZeroEq, ← sub_add_cancel y (M *ᵥ ad L K a *ᵥ y), map_add, LinearMap.add_apply, t2 _ (Submodule.mem_sup_left
      ⟨sub_mem o (adjoinLeSubmodule m1 (i a) _ (i a y o)), (prodEqMul y).1⟩), (prodEqMul y).2, mulIdentity_83, mulVec_sub, g, valueEqZero_82 (valueEqZero_130 hJImpl t1.2 caImpl)]
    simp
  have ac : ∀ x, ad L K c *ᵥ x = 0 → ad L K a *ᵥ x = 0 := fun x => valueEqZero_130 hJImpl (k a measureInProof_2 (valueEqZero_5 a) caImpl).2
  have q : ∀ x, x ∈ isMaximalIffAlgebraMap L I a ↔ x ∈ V ∧ ad L K c *ᵥ x = 0 := fun x => ⟨fun f => ⟨((tor x).1 f).1, valueEqZero_82 (valueEqZero_130 hJImpl f.2 (valueEqZero_82 caImpl))⟩,
    fun f => (tor x).2 ⟨f.1, ac x f.2⟩⟩
  obtain ⟨N, -, n2Impl⟩ := c2.fderivIdentity 0
  simp only [zero_smul, sub_zero] at n2Impl
  exact ⟨c, ⟨pr, fun W f w g g' => (em _).imp_right fun z x o => (e3Impl.le_of_le (y := W ⊓ I) ⟨fun e => z (e.le ⟨g, g'⟩),
    topIff_5.2 fun x y e => ⟨f x y e.1, i x y e.2⟩⟩ inf_le_right o).1, ⟨fun x f => (v1 f).1, fun f => v2 (le_antisymm
      (v1.trans inf_le_left) f), spanBoundSubmodule, fun x y f g => s x f y g⟩, nd, fun x => ⟨fun f => by rw [← n2Impl, f, mulVec_zero],
    fun y f g => valueEqZero_130 hJImpl (k x f (ac x g) g).2⟩, fun x f g => ((q x).1 ((tor x).2 ⟨f, valueEqZero_82 (g a
      ((tor a).1 ⟨measureInProof_2, Algebra.self_mem_adjoin_singleton K _⟩).1 caImpl)⟩)).2, fun W f x g g' => Submodule.span_le.2
    (fun t o => f t ((q t).1 o.1).1 ((q t).1 o.1).2 (Submodule.eq_top_iff'.1 o.2)) (it ((q x).2 ⟨g, g'⟩))⟩, q⟩
end

section
open LieAlgebra
variable (hJImpl : J ∈ pts L) {U V : adjoinFiniteDimensional n ℂ} {a : MatrixMvPolynomialCondition n ℂ} {ε : FlipCondition n ℂ} (p : polynomialInProof_3 L U V a ε)
include hJImpl p
theorem killingFormIdentity_2 {w : MatrixMvPolynomialCondition n ℂ} (ne : ε *ᵥ w ≠ 0) : ∃ (G : Type) (_ : LieRing G) (_ : LieAlgebra ℂ G) (_ : FiniteDimensional ℂ G)
    (_ : IsSimple ℂ G) (_ : IsKilling ℂ G) (j : G →ₗ[ℂ] MatrixMvPolynomialCondition n ℂ) (π : MatrixMvPolynomialCondition n ℂ →ₗ[ℂ] G), (∀ x, π (j x) = x) ∧ (∀ v, j (π v) = ε *ᵥ v) ∧
      (∀ x y, j ⁅x, y⁆ = PureShimura.ad L ℂ (j x) *ᵥ j y) ∧ ∀ x y, killingForm ℂ G x y = subalgebraInProof_15 L (j x) (j y) := by
  letI := LT.mulMemToSubmodule L ℂ
  letI := LT.la L ℂ
  have := letIInProof_2 L ℂ hJImpl
  let G : LieIdeal ℂ (MatrixMvPolynomialCondition n ℂ) := ⟨U, fun {x y} => p.idImpl x y⟩
  let π : MatrixMvPolynomialCondition n ℂ →ₗ[ℂ] G := ε.mulVecLin.codRestrict U fun x => (p.pr x).1
  have isUnitInProof_122 : ∀ x : G, π x = x := fun x => Subtype.ext ((p.pr _).2.1 x.2)
  have hVNotMem : ∀ x y, π (PureShimura.ad L ℂ x *ᵥ y) = ⁅π x, π y⁆ := fun x y => Subtype.ext (p.mvPolynomialIsHomogeneous_2 x y)
  have cenImpl : ∀ x : G, (∀ y : G, ⁅x, y⁆ = 0) → x.1 = 0 := fun x f => wEqZero_4 hJImpl p.idImpl x.2 fun y g => congrArg Subtype.val (f ⟨y, g⟩)
  have : IsSimple ℂ G := ⟨fun N => or_iff_not_imp_left.2 fun z => by
    obtain ⟨w, w1Impl, finsuppStrictBound⟩ : ∃ w ∈ N, w ≠ 0 := by simpa [LieSubmodule.eq_bot_iff] using z
    refine eq_top_iff.2 fun x _ => isUnitInProof_122 x ▸ (p.min (N.toSubmodule.comap π) (fun x y f => show π _ ∈ N by
      rw [hVNotMem]; exact N.lie_mem f) w (show π _ ∈ N by rwa [isUnitInProof_122]) w.2).resolve_left (fun f => finsuppStrictBound (Subtype.ext f)) x x.2,
    fun f => ne (cenImpl (π _) (f.trivial _))⟩
  exact ⟨G, inferInstance, inferInstance, inferInstance, this, Top.U.isKillingInProof G, U.subtype, π, isUnitInProof_122, fun _ => rfl, fun _ _ => rfl,
    fun x y => (LinearMap.congr_fun₂ (G.killingForm_eq ℂ _) x y).trans (letIInProof_13 L ℂ _ _)⟩
theorem lIdentity (σ : valuationSubringArithmeticAction) {c : ℂ} (e : c ∈ spectrum ℂ (PureShimura.ad L ℂ (ε *ᵥ S σ (-I • comapIdentity J)))) : c ^ 3 = c := by
  obtain ⟨v, v0, g⟩ := specIffRange.1 e
  have t : ∀ v, B L (-I • comapIdentity J) (B L (-I • comapIdentity J) (B L (-I • comapIdentity J) v)) = B L (-I • comapIdentity J) v := fun v => by
    simp only [map_smul, LinearMap.smul_apply, smul_smul]
    rw [fderivIdentityEvalEq, fderivIdentityEvalEq, fderivIdentityEvalEq, mulVec_mulVec, mulVec_mulVec, ← pow_three' (PureShimura.ad L ℂ _), comapIdentityIdentity hJImpl, neg_mulVec, neg_mul_neg, I_mul_I]; module
  have t := congrArg (fun w => ε *ᵥ S σ w) (t (S σ.symm v))
  simp only [mulVecDotProductEq_2, xIdentity_8] at t
  rw [fderivIdentityEvalEq, fderivIdentityEvalEq, fderivIdentityEvalEq, p.mvPolynomialIsHomogeneous_2, p.mvPolynomialIsHomogeneous_2, ← p.colIdentity, g, mulVec_smul, g, mulVec_smul, mulVec_smul, g, smul_smul, smul_smul] at t
  exact (pow_three' c).trans (smul_left_injective ℂ v0 t)
theorem aevalIffInj (mulMemToSubmodule : RangeBoundLieSubalgebraCondition) (minpolyIdentity : CharZeroCardCondition) {E r} {A : Matrix (Fin r) (Fin r) ℤ} (P : IntermediateFieldMatrixSubmoduleData L J E A ⊤) (cm : FiniteDimensionalStarCondition E)
    (sumLeMul : ¬ Ab A (Set.range P.μ)) {σ₀ : valuationSubringArithmeticAction} (u : P.μ σ₀ ≠ 0) (ne : ∀ i, ε *ᵥ P.e i ≠ 0)
    (e : ∀ σ, ∃ x, x ∈ V ∧ PureShimura.ad L ℂ a *ᵥ x = 0 ∧ AtTopCondition L (ε *ᵥ S σ (-I • comapIdentity J)) x) : PostCarrier L U V a := by
  obtain ⟨G, _, _, _, _, _, j, π, j1Impl, j2Impl, hValuationSubringGtPowerSeries, hPowerSeriesGt⟩ := killingFormIdentity_2 hJImpl p (ne ⟨0, P.aevalIff_3.2⟩)
  have inj : Function.Injective j := Function.LeftInverse.injective j1Impl
  have j0Impl : ∀ x, j x = 0 ↔ x = 0 := fun x => map_eq_zero_iff j inj
  have overInProof_8 : ∀ x, j x ∈ U := fun x => by rw [← j1Impl x, j2Impl]; exact (p.pr _).1
  have injectiveIdentity : ∀ v ∈ U, ∃ x, j x = v := fun v f => ⟨π v, (j2Impl v).trans ((p.pr v).2.1 f)⟩
  have hVNotMem : ∀ x y, π (PureShimura.ad L ℂ x *ᵥ y) = ⁅π x, π y⁆ := fun x y => inj (by rw [hValuationSubringGtPowerSeries, j2Impl, j2Impl, j2Impl, p.mvPolynomialIsHomogeneous_2])
  obtain ⟨H, hH⟩ : ∃ H : LieSubalgebra ℂ G, ∀ x, x ∈ H ↔ PureShimura.ad L ℂ a *ᵥ j x = 0 := ⟨⟨LinearMap.ker (evalFinrankIdentity L a ∘ₗ j), fun {x y} f g =>
    show PureShimura.ad L ℂ a *ᵥ j ⁅x, y⁆ = 0 by rw [hValuationSubringGtPowerSeries, (p.differentiableOnIdentity (j x)).2 (j y) (overInProof_8 x) f g, mulVec_zero]⟩, fun _ => Iff.rfl⟩
  obtain ⟨W, hW⟩ : ∃ W : LieSubalgebra ℂ G, ∀ x, x ∈ W ↔ j x ∈ V := ⟨⟨V.comap j, fun {x y} f g =>
    show j ⁅x, y⁆ ∈ V by rw [hValuationSubringGtPowerSeries]; exact p.le.2.2.2 _ _ f g⟩, fun _ => Iff.rfl⟩
  have hi : ∀ x, x ∈ W ⊓ H ↔ j x ∈ V ∧ PureShimura.ad L ℂ a *ᵥ j x = 0 := fun x => by rw [LieSubalgebra.mem_inf, hW, hH]
  obtain ⟨k, ⟨b⟩⟩ := existsBasis_3 (H := H) (fun x f y g => (j0Impl _).1 ((hValuationSubringGtPowerSeries x y).trans ((p.differentiableOnIdentity _).2 _ (overInProof_8 x) ((hH x).1 f) ((hH y).1 g))))
    fun y f => by
      obtain ⟨c, rfl⟩ := injectiveIdentity a p.le.2.2.1
      exact (hH y).2 ((p.differentiableOnIdentity _).1 (by rw [← hValuationSubringGtPowerSeries, ← hValuationSubringGtPowerSeries, f c ((hH c).2 (valueEqZero_5 _)), map_zero]))
  have singleMembership : ∀ x v, v ∈ aevalEqU x ↔ j v ∈ rangeIdentity_2 L (j x) := fun x v => ⟨fun f => Submodule.mem_comap.1 (iSup_le (a := (rangeIdentity_2 L (j x)).comap j)
    (fun i w g => Submodule.mem_comap.2 (rangeIdentityIffSubgroup.2 (vMemSubgroup_2 (i := i) trivial (by
      rw [← hValuationSubringGtPowerSeries, ← map_smul]; exact congrArg j (End.mem_eigenspace_iff.1 g))))) f), fun f => by
    rw [← j1Impl v]
    exact Submodule.mem_comap.1 (vMemW _ (fun i _ w g => Submodule.mem_comap.2 (Submodule.mem_iSup_of_mem i
      (End.mem_eigenspace_iff.2 (by rw [ad_apply, ← j1Impl x, ← hVNotMem, g, map_smul])))) (rangeIdentityIffSubgroup.1 f))⟩
  have e' : ∀ σ, ∃ x ∈ W ⊓ H, AtTopCondition L (ε *ᵥ S σ (-I • comapIdentity J)) (j x) := fun σ => by
    obtain ⟨x, x1, x2Impl, powBoundInProof_2⟩ := e σ
    obtain ⟨x, rfl⟩ := injectiveIdentity x (p.le.1 x x1)
    exact ⟨x, (hi x).2 ⟨x1, x2Impl⟩, powBoundInProof_2⟩
  choose x x1 powBoundInProof_2 using e'
  have sp : ∀ σ c, c ∈ spectrum ℂ (PureShimura.ad L ℂ (j (x σ))) ↔ c ∈ spectrum ℂ (PureShimura.ad L ℂ (ε *ᵥ S σ (-I • comapIdentity J))) := fun σ c => by
    simp only [mem_spectrum_iff_isRoot_charpoly, (powBoundInProof_2 σ).ad]
  choose μ m1 prodEqMul maxLeMaxRightMap using fun σ => existsIdealMvPolynomial b ⟨x σ, (x1 σ).2⟩ fun c y y0Impl f =>
    lIdentity hJImpl p σ ((sp σ c).1 (specIffRange.2 ⟨j y, mt (j0Impl y).1 y0Impl, by rw [← hValuationSubringGtPowerSeries, f, map_smul]⟩))
  have nd : ∀ σ, μ σ ∈ rangeBound b W := fun σ => ⟨m1 σ, _, x1 σ, prodEqMul σ⟩
  have red : KillingFormToSubmoduleCondition H W := by
    refine ⟨fun y f g => (j0Impl y).1 (p.nd _ ((hW y).1 f) fun z o => ?_), fun y f g => (hH y).2 (p.valuationBound _ ((hW y).1 f) fun z o o' => ?_),
      fun y f => ?_⟩
    · obtain ⟨z, rfl⟩ := injectiveIdentity z (p.le.1 z o)
      exact (hPowerSeriesGt y z).symm.trans (g z ((hW z).2 o))
    · obtain ⟨z, rfl⟩ := injectiveIdentity z (p.le.1 z o)
      rw [← hValuationSubringGtPowerSeries, g z ((hi z).2 ⟨o, o'⟩), map_zero]
    · rw [← j1Impl y]
      refine Submodule.mem_comap.1 (p.sp _ (fun z o o' g => ?_) _ ((hi y).1 f).1 ((hi y).1 f).2)
      obtain ⟨z, rfl⟩ := injectiveIdentity z (p.le.1 z o)
      rw [Submodule.mem_comap, j1Impl]
      exact Submodule.subset_span ⟨(hi z).2 ⟨o, o'⟩, Submodule.eq_top_iff'.2 fun v => (singleMembership z v).2 (g _)⟩
  obtain ⟨y, y1Impl, hRLeY, s, s1, s2, s3Impl, s4Impl⟩ := mulMemToSubmodule G H k b W red (fun z => p.le.2.1 fun y f => by
      obtain ⟨y, rfl⟩ := injectiveIdentity y f
      exact (hW y).1 (z.ge (LieSubalgebra.mem_top y))) ⟨_, nd σ₀.symm, fun z => u (funext fun i => by
      obtain ⟨v, v0, g⟩ := specIffRange.1 ((sp σ₀.symm (P.μ σ₀ i)).2 (specIffRange.2 ⟨_, ne i, by
        rw [← p.mvPolynomialIsHomogeneous_2, ← fderivIdentityEvalEq, (castGtDistinct P cm σ₀ i).1, mulVec_smul]⟩))
      rw [← j1Impl (x _), j2Impl, p.colIdentity, ← j2Impl, hVNotMem, j1Impl, maxLeMaxRightMap _ z, map_zero] at g
      exact Int.cast_eq_zero.1 ((smul_eq_zero.1 g.symm).resolve_right v0))⟩ fun ⟨ϖ, w, t⟩ => by
      obtain ⟨l, ρ, r1, r2, addBound⟩ := existsSubgroup_2 b minpolyIdentity w
      have zMod_4 : ∀ u v, (ρ ∘ₗ π) (PureShimura.ad L ℂ u *ᵥ v) = (ρ ∘ₗ π) u * (ρ ∘ₗ π) v - (ρ ∘ₗ π) v * (ρ ∘ₗ π) u := fun u v =>
        (congrArg ρ (hVNotMem u v)).trans (r1 _ _)
      refine sumLeMul (coreIffValuation P cm (ρ ∘ₗ π) (fun u v => (zMod_4 u v).symm) (fun i z => ne i ((j2Impl _).symm.trans ((j0Impl _).2 (r2 _ z)))) u fun σ => ?_)
      have f := addBound _ (x1 σ).2 _ (prodEqMul σ) (t _ (nd σ))
      have g := powBoundInProof_2 σ l _ zMod_4
      rw [← j2Impl, LinearMap.comp_apply, LinearMap.comp_apply, j1Impl, j1Impl] at g
      simpa only [subgroupInProof, mem_spectrum_iff_isRoot_charpoly, ← g, LinearMap.comp_apply] using f
  obtain ⟨z, w, d⟩ : ∃ z w : s, ⁅z, w⁆ ≠ 0 := by
    by_contra! c
    exact s1 ((LieSubalgebra.eq_bot_iff s).2 fun z f => congrArg Subtype.val ((IsKilling.ker_killingForm_eq_bot ℂ s).le
      (x := ⟨z, f⟩) (LinearMap.ext fun w => by
        rw [killingForm_apply_apply, show LieAlgebra.ad ℂ s _ = 0 from LinearMap.ext (c _)]; simp)))
  refine ⟨j y, ((hi y).1 y1Impl).1, ((hi y).1 y1Impl).2, fun f => hRLeY (Submodule.eq_top_iff'.2 fun v => (singleMembership y v).2 (f _ (overInProof_8 v))),
    s.toSubmodule.map j, ?_, ?_, isNilpotentIdentity_4 hJImpl ?_ ⟨_, z.2, rfl⟩ ⟨_, w.2, rfl⟩ fun f => d (Subtype.ext ((j0Impl _).1 ((hValuationSubringGtPowerSeries _ _).trans f)))⟩
  · rintro _ ⟨v, f, rfl⟩
    exact ⟨overInProof_8 v, (singleMembership y v).1 (s4Impl f)⟩
  · rintro u _ f ⟨v, g, rfl⟩
    obtain ⟨u, rfl⟩ := injectiveIdentity u (p.le.1 u f)
    exact ⟨_, (s.mem_normalizer_iff _).1 (s3Impl ((hW u).2 f)) v g, hValuationSubringGtPowerSeries u v⟩
  · rintro _ ⟨v, g, rfl⟩
    exact ⟨_, s.lie_mem z.2 g, hValuationSubringGtPowerSeries _ v⟩
end

variable {D : Dt}
open scoped Matrix.Norms.Operator in
theorem colIdentityMulVecMulVec {Z : MatrixMvPolynomialCondition D.n ℂ} (e : ad D.L ℂ Z ^ 3 = 0) (v : MatrixMvPolynomialCondition D.n ℂ) : AtTopCondition D.L (D.e2 Z *ᵥ v) v := fun m ρ k => by
  have z : colIdentity D.L ℂ Z (colIdentity D.L ℂ Z (colIdentity D.L ℂ Z v)) = 0 := by
    rw [colIdentity, colIdentity, colIdentity, mulVec_mulVec, mulVec_mulVec, ← pow_three', e, zero_mulVec]
  have := expIdentity_11 (ρ Z) (φ := fun t : ℂ => ρ v + t • ρ (colIdentity D.L ℂ Z v) + ((2 : ℂ)⁻¹ * t ^ 2) • ρ (colIdentity D.L ℂ Z (colIdentity D.L ℂ Z v))) fun t =>
    ((((hasDerivAt_id' t).smul_const _).const_add _).fun_add (((hasDerivAt_pow 2 t).const_mul (2 : ℂ)⁻¹).smul_const _)).congr_deriv (by
      have a := k Z (colIdentity D.L ℂ Z (colIdentity D.L ℂ Z v))
      rw [z, map_zero] at a
      simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc]
      linear_combination (norm := module) k Z v + t • k Z (colIdentity D.L ℂ Z v) + ((2 : ℂ)⁻¹ * t ^ 2) • a)
  simp only [one_smul, one_pow, mul_one, zero_smul, zero_pow two_ne_zero, mul_zero, add_zero] at this
  rw [← this, charpoly_mul_comm, ← mul_assoc, mul_eq_one_comm.1 (expEqOne_5 ℂ (ρ Z)), one_mul, Dt.e2, add_mulVec, add_mulVec, one_mulVec, smul_mulVec, sq,
    ← mulVec_mulVec, map_add, map_add, map_smul]; rfl
theorem comapIdentity_56 {x y : MatrixMvPolynomialCondition D.n ℝ} (a : x ∈ D.X) (b : y ∈ D.X) : AtTopCondition D.L (-I • comapIdentity y) (-I • comapIdentity x) := by
  obtain ⟨v, c, rfl⟩ := (isClosedIdentity (yMemPts b)).1.le ((connectedComponentInEqPtsEq b).ge a)
  refine (submoduleInProof_312 (y := -I • (comapIdentity y + I • xiImpl D.L y v)) (h := I • comapIdentity y) (vMemSubgroup le_rfl (by
    rw [matrixMapSmulEq, smul_mulVec, mulVec_smul, valueEqZero_5, smul_zero, smul_zero])) ?_).symm.trans (submoduleInProof_312 (vMemSubgroup le_rfl (valueEqZero_5 _)) ?_)
  · rw [← smul_sub, add_sub_cancel_left]
    refine Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (vMemSubgroup_2 (i := 1) one_pos ?_))
    rw [matrixMapSmulEq, smul_mulVec, show ad D.L ℂ (comapIdentity y) *ᵥ _ = _ from lieIdentity_2 c.1, smul_smul]; simp
  · rw [← smul_sub, ← neg_sub]
    refine Submodule.smul_mem _ _ (neg_mem (vMemSubgroup_2 (i := 1) one_pos ?_))
    rw [matrixMapSmulEq, smul_mulVec, show ad D.L ℂ (comapIdentity _) *ᵥ _ = _ from comapIdentityIdentity_16 (yMemPts b) c, smul_smul]; simp

theorem measureMem (l1 : SiegelModularVarieties.coefficientNormImpl) (on : SymplecticEmbeddingZilberPink.ForAllDataFrameCondition_2) (fullEqSingle : PtsCondition) (evalEqFderiv : SubringCharZeroCondition) (minpolyIdentity : CharZeroCardCondition) (mulMemToSubmodule : RangeBoundLieSubalgebraCondition) : PrimeIntermediateFieldCondition := by
  intro D l _ ε U a measureInProof_2 h V y hy smImpl notBallCountable ⟨e1, e2, e3Impl⟩ H ht
  obtain ⟨J, j1Impl, E, r, A, cm, P, -⟩ := fullEqSingle D.n D.L D.y₀ D.mem ⟨Nat.pos_of_ne_zero fun z => smImpl.1
    (funext fun i => (Fin.cast z i).elim0), smImpl.2⟩
  have hJImpl := yMemPts j1Impl
  obtain ⟨J0Impl, sumLeMul⟩ := not_or.1 fun f => notBallCountable (((evalEqFderiv _ _ J hJImpl E r A P cm).1 f).imp fun g => Exists.imp fun m ⟨c⟩ =>
    Top.U.connectedComponentInNonemptyIffMem l1 on c ((connectedComponentInEqPtsEq j1Impl).ge (mem_connectedComponentIn D.mem)))
  obtain ⟨σ₀, u⟩ := Top.U.valueNeZero_34 P hJImpl J0Impl
  obtain ⟨c, p, q⟩ := polynomialIff_9 hJImpl e1 e2 e3Impl measureInProof_2 H
  obtain ⟨τ, i, ne⟩ : ∃ (τ : SpecialClosureComplexity.intermediateFieldInProof_12 l ≃+* ℂ) (i : Fin r), ε.map τ *ᵥ P.e i ≠ 0 := by
    obtain ⟨τ⟩ := PureShimura.E.ContinuousMapMemZmultiplesOfPrimeTheory.exists_iso (p := l)
    by_contra! z
    have p' := p.map τ.symm
    refine p'.le.2.1 fun x f => ?_
    rw [← (p'.pr x).2.1 f, show ε.map τ.symm *ᵥ x = 0 from gen P (W := LinearMap.ker (ε.map τ.symm).mulVecLin)
      (fun v _ w (g : ε.map τ.symm *ᵥ w = 0) => ((p'.pr v).2.2 w).trans (by rw [g, mulVec_zero])) (fun σ i =>
        (iffXIdentityMapZero σ.symm).1 ((mulVecDotProductEq_5 σ.symm _ _).trans (by rw [xIdentity_12]; exact z (τ.symm.trans σ.symm) i))) (Top.U.integralBoundEqTop x)]
    exact zero_mem _
  have p' := p.map τ
  obtain ⟨x, x1, x2Impl, powBoundInProof_2, W, w1Impl, w2Impl, z, submoduleExpSym⟩ := (aevalIffInj hJImpl p' mulMemToSubmodule minpolyIdentity P cm sumLeMul u (Set.eq_univ_iff_forall.1 (P.aevalIff_3.1.con
    {i | ε.map τ *ᵥ P.e i ≠ 0} ⟨i, ne⟩ fun i f j g z => smul_ne_zero (Int.cast_ne_zero (α := ℂ).2 g) f (by
      rw [← mulVec_smul, ← (triImpl P).he, fderivIdentityEvalEq, fderivIdentityEvalEq, ← p'.colIdentity, ← p'.colIdentity, z, valueEqZero, zero_mulVec, valueEqZero, zero_mulVec]))) fun σ => by
    obtain ⟨s, Z, z1Impl, z2Impl⟩ := ht (σ.trans τ.symm)
    obtain ⟨x, x1, x2Impl⟩ := measureTor _ D.L _ _ ⟨J, hJImpl⟩ e3Impl U a measureInProof_2 h V H _ z2Impl
    have k : ∀ t : List (FlipCondition D.n ℂ), (∀ M ∈ t, ∀ v, AtTopCondition D.L (M *ᵥ v) v) → AtTopCondition D.L (t.prod *ᵥ (-I • comapIdentity y)) (-I • comapIdentity J) := fun t => by
      induction t with
      | nil => exact fun _ => by rw [List.prod_nil, one_mulVec]; exact comapIdentity_56 j1Impl hy
      | cons M t ih =>
        intro f
        rw [List.prod_cons, ← mulVec_mulVec]
        exact (f M List.mem_cons_self _).trans (ih fun N g => f N (List.mem_cons_of_mem _ g))
    have f := AtTopCondition.map τ x2Impl
    rw [mulVecDotProductEq_29, show ∀ v : MatrixMvPolynomialCondition D.n ℂ, toRingHomInProof τ (σ.trans τ.symm ∘ v) = toRingHomInProof σ v from fun v => xIdentity_210 τ _] at f
    exact ⟨toRingHomInProof τ x, Submodule.mem_comap.2 (by rw [xIdentity_209]; exact ((q x).1 x1).1), by rw [mulVecDotProductEq_21, ((q x).1 x1).2, map_zero],
      AtTopCondition.trans (fun m ρ g => (((k _ (List.forall_mem_ofFn_iff.2 fun i => colIdentityMulVecMulVec (z1Impl i))).map σ) m (ρ ∘ₗ (ε.map τ).mulVecLin)
        fun v w => (congrArg ρ (p'.mvPolynomialIsHomogeneous_2 v w)).trans (g _ _)).symm) f⟩).map τ
  exact ⟨x, (q x).2 ⟨x1, x2Impl⟩, powBoundInProof_2, W, w1Impl, fun v f => normalizerIffMul.2 fun w => w2Impl v w f, z, submoduleExpSym⟩

end PureShimura.LT.A.K
