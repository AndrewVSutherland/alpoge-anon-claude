import P.PadicFrobeniusMethod.WeightSupportedMatrices.SubalgebraDerivationCondition
import P.PadicFrobeniusMethod.ChevalleyCartanDecomposition.CorootWeight
import P.PadicFrobeniusMethod.ChevalleyCartanDecomposition.Subring2
import P.PureShimuraVarieties.AdelicGaloisAction.DiagonalConstMulVecMemRootSetOfNe
import P.PureShimuraVarieties.AdelicGaloisAction.StarMemSInf
import P.PadicFrobeniusMethod.FrobeniusEigenvalues.SingleMemSubmodule
import P.PadicFrobeniusMethod.ChevalleyCartanDecomposition.CardSupport

set_option autoImplicit false
noncomputable section
namespace PureShimura.PadicFrobenius.M
open Matrix PureShimura.L PureShimura.Lie PureShimura.LT PureShimura.LT.A Complex
variable {D : Dt} {𝔱 : CoeffConstantZeroCondition D.n} {x : MatrixMvPolynomialCondition D.n ℂ}

theorem c3Impl (y : MatrixMvPolynomialCondition D.n ℂ) : B D.L (comapIdentity D.y₀) (B D.L (comapIdentity D.y₀) (B D.L (comapIdentity D.y₀) y)) = -B D.L (comapIdentity D.y₀) y := by
  simpa only [pow_three, ← mulVec_mulVec, neg_mulVec, fderivIdentityEvalEq] using congrArg (· *ᵥ y) (comapIdentityIdentity D.mem)
theorem intermediateFieldEqTop_4 (s : Top.CastAddCondition D) {W : Submodule ℂ (MatrixMvPolynomialCondition D.n ℂ)} (w : Lie.Sub D.L W) (g : ∀ σ, ∀ x ∈ W, S σ x ∈ W)
    (p : ∀ y, B D.L (comapIdentity D.y₀) y ∈ W) (x : MatrixMvPolynomialCondition D.n ℂ) : x ∈ W := by
  obtain ⟨E, q, -⟩ := s
  obtain ⟨N, s, p', le⟩ : ∃ N : Submodule ℂ (MatrixMvPolynomialCondition D.n ℂ), Lie.Sub D.L N ∧ (∀ y, B D.L (comapIdentity D.y₀) y ∈ N) ∧
      ∀ W, Lie.Sub D.L W → (∀ y, B D.L (comapIdentity D.y₀) y ∈ W) → N ≤ W :=
    ⟨sInf {W | Lie.Sub D.L W ∧ ∀ y, B D.L (comapIdentity D.y₀) y ∈ W}, fun x a y b => Submodule.mem_sInf.2 fun W h =>
      h.1 x (Submodule.mem_sInf.1 a W h) y (Submodule.mem_sInf.1 b W h), fun y => Submodule.mem_sInf.2 fun W h => h.2 y,
      fun W a b => sInf_le ⟨a, b⟩⟩
  have i : ∀ y ∈ N, ∀ x, B D.L y x ∈ N := fun y m x => by
    have k : B D.L (x + B D.L (comapIdentity D.y₀) (B D.L (comapIdentity D.y₀) x)) y ∈ N := (le _ (aevalEqPolynomial s s _) (fun y => ⟨p' y,
      show B D.L _ (B D.L (comapIdentity D.y₀) y) ∈ N by
        rw [evalInProof, evalEqCoeff_2 _ (comapIdentity D.y₀), map_add (B D.L (comapIdentity D.y₀)) x, c3Impl, add_neg_cancel, neg_zero, map_zero, LinearMap.zero_apply, zero_add]
        exact p' _⟩) m).2
    rw [map_add, LinearMap.add_apply] at k
    rw [evalEqCoeff_2]
    exact neg_mem ((add_mem_cancel_right (s _ (p' _) y m)).1 k)
  have u : ⨆ j, q.U j ≤ (W.restrictScalars ℚ).comap (linearMapCompLeft D.n) := iSup_le fun j t m => by
    obtain ⟨-, subIsSymm, -, σ, a⟩ := q.mulEqPow_2 j
    obtain ⟨l, a⟩ := Function.ne_iff.1 a
    have all := (q.P j).aevalIff_3.1.con {i | S σ ((q.P j).e i) ∈ N} ⟨l, (N.smul_mem_iff (mul_ne_zero I_ne_zero
      (Int.cast_ne_zero.2 a))).1 ((congrArg (· ∈ N) ((q.P j).torsionPoints σ l)).mp (p' _))⟩ fun l a k z => by
        have e : B D.L (B D.L ((q.P j).e l) ((q.P j).f l)) ((q.P j).e k) = _ := ((q.P j).rel k l).1
        have := i _ (i _ a (S σ ((q.P j).f l))) (S σ ((q.P j).e k))
        rw [← mulVecDotProductEq_2, ← mulVecDotProductEq_2, e, map_zsmul, ← Int.cast_smul_eq_zsmul ℂ] at this
        exact (N.smul_mem_iff (Int.cast_ne_zero.2 fun e => z ((congrFun₂ subIsSymm l k).symm.trans e))).1 this
    refine (q.P j).gen.2 ⟨w, fun τ l => ?_⟩ (Submodule.subset_span ⟨t, m, rfl⟩)
    have := g τ _ (g σ.symm _ (le W w p (all.ge trivial : l ∈ _)))
    rwa [xIdentity_12] at this
  refine Submodule.span_le.2 ?_ ((submoduleIff_3 (U := ⊤) (y := x)).2 fun _ => trivial)
  rintro _ ⟨t, -, rfl⟩
  exact u (q.sum.1.ge (trivial : t ∈ ⊤))
theorem lieSub_13 (x : MatrixMvPolynomialCondition D.n ℂ) : Lie.Sub D.L (LinearMap.ker (B D.L x)) := fun y a z b => show B D.L x (B D.L y z) = 0 by
  rw [evalInProof, a, b, map_zero, map_zero, LinearMap.zero_apply, add_zero]
theorem notBallCountable (s : Top.CastAddCondition D) : E.SubfieldExplicitInequalities D := fun a h => by
  have r : ad D.L ℝ (isAdicCompleteIdeal a) * ad D.L ℝ D.y₀ = 0 := mvPolynomialIdentity_4 fun u v => by
    have := AutomorphicForms.G.hasDerivAtGtNormedSpace (ad D.L ℝ v) (u ᵥ* ad D.L ℝ (isAdicCompleteIdeal a)) D.y₀ 0
    have := this.unique ((hasDerivAt_const _ (0 : ℝ)).congr_of_eventuallyEq (.of_forall fun s => by
      change _ ⬝ᵥ _ = (0 : ℝ)
      rw [← dotProduct_mulVec, mulVecDotProductEq, ← matrixMapSmulEq, h _ (expMembership (s • v) (mem_connectedComponentIn D.mem)), neg_zero,
        dotProduct_zero]))
    rw [zero_smul, NormedSpace.exp_zero, one_mulVec, ← dotProduct_mulVec] at this
    rw [← mulVec_mulVec, mulVecDotProductEq D.y₀, mulVec_neg, dotProduct_neg, this, neg_zero, zero_mulVec, dotProduct_zero]
  have := xEqZero_2 D.mem (ext_iff_mulVec.2 fun x => (intermediateFieldEqTop_4 s (lieSub_13 (linearMapCompLeft _ a)) (fun σ x m => ?_) (fun y => ?_) x).trans
    (zero_mulVec x).symm)
  · exact funext fun i => (algebraMap ℚ ℂ).injective ((congrFun this i).trans (map_zero _).symm)
  · change B D.L _ _ = 0
    rw [← show S σ (linearMapCompLeft _ a) = _ from mapRatCastApplySymmApplyEq σ a, ← mulVecDotProductEq_2, m, map_zero]
  · change ad D.L ℂ _ *ᵥ ad D.L ℂ _ *ᵥ y = 0
    rw [comapIdentityIdentity_6, comapIdentityEqOfRealHom, comapIdentityEqOfRealHom, mulVec_mulVec, ← show _ = (ad D.L ℝ (isAdicCompleteIdeal a)).map ofReal * (ad D.L ℝ D.y₀).map ofReal from
      Matrix.map_mul (f := ofRealHom), r, Matrix.map_zero _ (map_zero _), zero_mulVec]

theorem algebraMapIdentity_35 {n : ℕ} (φ : ℂ →ₗ[ℚ] ℚ) (A : FlipCondition n ℚ) (y : MatrixMvPolynomialCondition n ℂ) : φ ∘ (A.map (algebraMap ℚ ℂ) *ᵥ y) = A *ᵥ (φ ∘ y) :=
  funext fun i => by
    simp only [mulVec, dotProduct, Function.comp_apply, map_sum, map_apply, ← Algebra.smul_def, map_smul, smul_eq_mul]
theorem qParamIff {t : MatrixMvPolynomialCondition D.n ℚ} (m : t ∈ 𝔱) : linearMapCompLeft _ t ∈ integralBound 𝔱 := Submodule.subset_span ⟨t, m, (comapIdentityIdentity_6 t).symm⟩
theorem integralBoundLeLinearMap {W : Submodule ℂ (MatrixMvPolynomialCondition D.n ℂ)} (h : ∀ t ∈ 𝔱, linearMapCompLeft _ t ∈ W) : integralBound 𝔱 ≤ W :=
  Submodule.span_le.2 fun _ ⟨t, m, e⟩ => ((comapIdentityIdentity_6 t).trans e : linearMapCompLeft _ t = _) ▸ h t m
theorem comapIdentityMemIntegralBound {y : MatrixMvPolynomialCondition D.n ℝ} (m : y ∈ submoduleInProof_2 𝔱) : comapIdentity y ∈ integralBound 𝔱 :=
  toCMemIntegralBound.2 fun φ => toRMemSubmodule.1 m (φ.comp (ofRealAm.toLinearMap.restrictScalars ℚ))
theorem submoduleEqIntegralBound : Submodule.span ℂ (comapIdentity '' (submoduleInProof_2 𝔱 : Set (MatrixMvPolynomialCondition D.n ℝ))) = integralBound 𝔱 :=
  le_antisymm (Submodule.span_le.2 fun _ ⟨_, m, e⟩ => e ▸ comapIdentityMemIntegralBound m) (Submodule.span_mono fun _ ⟨_, m, e⟩ => ⟨_, submoduleMembership m, e⟩)
theorem integralBoundMembership_6 (σ : valuationSubringArithmeticAction) (m : x ∈ integralBound 𝔱) : S σ x ∈ integralBound 𝔱 :=
  toCMemIntegralBound.2 fun φ => toCMemIntegralBound.1 m (φ.comp σ.toRingHom.toRatAlgHom.toLinearMap)
section
variable (b : matrixInProof_3.ContainsSpecialLinearImpl D D.y₀ 𝔱)
include b
theorem integralBoundEqZero_2 : ∀ x ∈ integralBound 𝔱, ∀ y ∈ integralBound 𝔱, B D.L x y = 0 := fun _ a y m => integralBoundLeLinearMap (W := LinearMap.ker ((B D.L).flip y))
  (fun t k => integralBoundLeLinearMap (W := LinearMap.ker (B D.L (linearMapCompLeft _ t))) (fun u l => (algebraMapMapMulVecEq t u).symm.trans (by
    rw [(b.2.1 t).1 k u l, map_zero])) m) a
theorem xMemIntegralBound_2 (h : ∀ t ∈ 𝔱, B D.L (linearMapCompLeft _ t) (B D.L (linearMapCompLeft _ t) x) = 0) : x ∈ integralBound 𝔱 := toCMemIntegralBound.2 fun φ => (b.2.1 _).2 fun t m => by
  have := (equivPerm_3 (x := x) (l := 0) D.mem (t := isAdicCompleteIdeal t) (injectiveComapIdentity ((comapIdentityIdentity_3 _ _).trans
    ((integralBoundEqZero_2 b _ (comapIdentityMemIntegralBound b.1.2.2) _ (comapIdentityMemIntegralBound (submoduleMembership m))).trans (funext fun _ => ofReal_zero.symm))))).2 (comapIdentityIdentity_6 t ▸ h t m :)
  rw [← comapIdentityIdentity_6, algebraMapIdentity_14] at this
  rw [mulVecDotProductEq, ← algebraMapIdentity_35, this]
  exact funext fun _ => neg_eq_zero.2 (map_zero φ)
theorem valueEqZero_1303 (s : Top.CastAddCondition D) (w : ∀ h ∈ integralBound 𝔱, ∃ c : ℂ, B D.L h x = c • x) (n : x ∉ integralBound 𝔱) (z : MatrixMvPolynomialCondition D.n ℂ) :
    B D.L x (B D.L x (B D.L x z)) = 0 := by
  by_cases h : ∀ y σ, B D.L (S σ x) (B D.L (comapIdentity D.y₀) y) = 0
  · have m : ∀ {y}, y ∈ ⨅ σ, LinearMap.ker (B D.L (S σ x)) ↔ ∀ σ, B D.L (S σ x) y = 0 := Submodule.mem_iInf _
    exact m.1 (intermediateFieldEqTop_4 s (fun y u z v => m.2 fun σ => lieSub_13 _ y (m.1 u σ) z (m.1 v σ)) (fun σ y u => m.2 fun τ => by
      rw [← xIdentity_8 σ (S τ x), ← mulVecDotProductEq_2, symmApplyApplyApplySymmApplyEq, m.1 u, map_zero]) (fun y => m.2 (h y)) _) (.refl ℂ)
  obtain ⟨y, σ, d⟩ : ∃ y σ, B D.L (S σ x) (B D.L (comapIdentity D.y₀) y) ≠ 0 := by simpa only [not_forall] using h
  refine by_contra fun k => valueNeZero_22 (σ := σ) k ?_
  rw [mulVecDotProductEq_2, mulVecDotProductEq_2, mulVecDotProductEq_2]
  let := mulMemToSubmodule D.L ℂ; let := la D.L ℂ
  have := letIInProof_2 D.L ℂ D.mem
  let H : LieSubalgebra ℂ (MatrixMvPolynomialCondition D.n ℂ) := ⟨integralBound 𝔱, fun {x y} u v => (congrArg (· ∈ integralBound 𝔱) (integralBoundEqZero_2 b x u y v)).mpr (zero_mem _)⟩
  have := isCartanSubalgebraInProof (H := H) (integralBoundEqZero_2 b) fun y k => xMemIntegralBound_2 b fun t m => k _ (qParamIff m)
  refine expIdentity (H := H) (fun h m => ?_) (fun m => n (xIdentity_12 σ x ▸ integralBoundMembership_6 σ.symm m)) (comapIdentityMemIntegralBound b.1.2.2) c3Impl d _
  obtain ⟨c, e⟩ := w _ (integralBoundMembership_6 σ.symm m)
  exact ⟨σ c, show B D.L h _ = _ by rw [← mapMulMulVecEq, ← e, mulVecDotProductEq_2, xIdentity_8]⟩
theorem linearIndependentMemSubmodule : ∃ (v : Fin D.n → MatrixMvPolynomialCondition D.n ℂ) (c : Fin D.n → FlipCondition D.n ℤ) (T : Set (Fin D.n)), IsUnit (of v)ᵀ ∧
    (∀ i j, IsAlgebraic ℚ (v i j)) ∧ (∀ i j, B D.L (v i) (v j) = ∑ k, (c i k j : ℂ) • v k) ∧
    (∀ i ∈ T, v i ∈ integralBound 𝔱 ∧ (c i).IsDiag) ∧ ∀ j, j ∈ T ↔ ∀ i ∈ T, c i j j = 0 := by
  obtain ⟨K, k1Impl, k2Impl⟩ : ∃ K : IntermediateField ℚ ℂ, IsAlgClosed K ∧ ∀ a ∈ K, IsAlgebraic ℚ a :=
    ⟨_, (algebraicClosure.isAlgClosure ℚ ℂ).isAlgClosed, fun _ => mem_algebraicClosure_iff.1⟩
  let ι : MatrixMvPolynomialCondition D.n K →ₗ[K] MatrixMvPolynomialCondition D.n ℂ := (Algebra.linearMap K ℂ).compLeft _
  have i1Impl : ∀ x y, ι (ad D.L K x *ᵥ y) = B D.L (ι x) (ι y) := fun x y =>
    ((congrArg (· *ᵥ ι y) (algebraMapIdentity_123 (L := D.L) (R := ℂ) x)).trans (funext fun i => ((algebraMap K ℂ).map_mulVec _ y i).symm)).symm
  have i2Impl : ∀ x, ι x = 0 → x = 0 := fun x e => funext fun i => Subtype.ext (congrFun e i)
  have i3Impl : ∀ t : MatrixMvPolynomialCondition D.n ℚ, ι (fun i => (t i : K)) = linearMapCompLeft _ t := fun t => funext fun i => map_ratCast (algebraMap K ℂ) (t i)
  let := mulMemToSubmodule D.L K; let := la D.L K
  have := letIInProof_2 D.L K D.mem
  let H : LieSubalgebra K (MatrixMvPolynomialCondition D.n K) := ⟨((integralBound 𝔱).restrictScalars K).comap ι, fun {x y} u v =>
    show ι (ad D.L K x *ᵥ y) ∈ integralBound 𝔱 by rw [i1Impl, integralBoundEqZero_2 b _ u _ v]; exact zero_mem _⟩
  obtain ⟨v, c, T, e, t1, t2⟩ := matrixIff_33 (H := H) (fun x u y v => i2Impl _ ((i1Impl x y).trans (integralBoundEqZero_2 b _ u _ v)))
    (fun y k => xMemIntegralBound_2 b fun t m => by
      rw [← i3Impl, ← i1Impl, ← i1Impl, show ad D.L K _ *ᵥ ad D.L K _ *ᵥ y = 0 from k _ (show ι _ ∈ integralBound 𝔱 from i3Impl t ▸ qParamIff m), map_zero])
    (Module.finrank_fin_fun K)
  refine ⟨fun i => ι (v i), c, T, (algebraMap K ℂ).mapMatrix.isUnit_map (a := (of v)ᵀ) (mulVec_surjective_iff_isUnit.1 fun y =>
    ⟨v.repr y, by rw [mulVec_transpose, vecMul_eq_sum]; exact v.sum_repr y⟩), fun i j => k2Impl _ (v i j).2, fun i j => ?_, t1, t2⟩
  rw [← i1Impl, show ad D.L K (v i) *ᵥ v j = _ from e i j]
  simp only [map_sum, Int.cast_smul_eq_zsmul, map_zsmul]
end

section
variable {n : ℕ} {L L₀ : LieLattice n} {P : FlipCondition n ℂ} (u : IsUnit P)
theorem injectiveCastRingHom : Function.Injective (Int.castRingHom ℂ).mapMatrix (α := FlipCondition n ℤ) := Matrix.map_injective Int.cast_injective
theorem singleEqCastRingHom (R : Type) [CommRing R] (i : Fin n) : ad L R (Pi.single i 1) = (Int.castRingHom R).mapMatrix (L.c i) :=
  (Fintype.linearCombination_apply_single R _ i 1).trans (one_smul _ _)
include u
theorem mulIdentity_614 {c : Fin n → FlipCondition n ℤ} (h : ∀ i, P * (Int.castRingHom ℂ).mapMatrix (c i) = ad L ℂ (Pᵀ i) * P) :
    ∃ L₀ : LieLattice n, L₀.c = c ∧ ∀ x, P * ad L₀ ℂ x = ad L ℂ (P *ᵥ x) * P := by
  have l : ∀ x : MatrixMvPolynomialCondition n ℂ, P * ∑ i, x i • (Int.castRingHom ℂ).mapMatrix (c i) = ad L ℂ (P *ᵥ x) * P := fun x => by
    rw [show P *ᵥ x = ∑ i, x i • Pᵀ i by rw [← vecMul_transpose, vecMul_eq_sum], sumIdentity_2, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by rw [mul_smul_comm, h, matrixMapSmulEq, smul_mul_assoc]
  have k : ∀ i j, P *ᵥ (fun k => (c i k j : ℂ)) = ad L ℂ (Pᵀ i) *ᵥ Pᵀ j := fun i j => funext fun k => congrFun₂ (h i) k j
  refine ⟨⟨c, fun i j k' => Int.cast_injective (α := ℂ) ?_, fun i j => injectiveCastRingHom (u.mul_left_cancel ?_)⟩, rfl, l⟩
  · have := mulVec_injective_iff_isUnit.2 u ((k i j).trans ((mulVecDotProductEq _ _).trans
      ((congrArg (-·) (k j i).symm).trans (mulVec_neg _ _).symm)))
    exact (congrFun this k').trans (Int.cast_neg _).symm
  · have := l fun k => c i k j
    simp only [Int.cast_smul_eq_zsmul] at this
    simp only [map_sum, map_zsmul, this, k, mulIdentity_3, map_sub, map_mul, mul_sub, sub_mul, ← mul_assoc, h]
    simp only [mul_assoc, h]
theorem mulIdentity_708 (h : ∀ x, P * ad L₀ ℂ x = ad L ℂ (P *ᵥ x) * P) : isKillingDistinct L₀ ℂ = Pᵀ * isKillingDistinct L ℂ * P := mvPolynomialIdentity_4 fun x y => by
  obtain ⟨Q, e⟩ := u.exists_right_inv
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec x Pᵀ, vecMul_transpose, traceIdentity, traceIdentity, ← mul_one (ad L ℂ _ * _), ← e,
    ← mul_assoc, mul_assoc _ _ P, ← h, ← mul_assoc, ← h, trace_mul_comm _ Q, ← mul_assoc, ← mul_assoc, mul_eq_one_comm.1 e, one_mul]
end

theorem derivationEqTop : AlgebraicNumbersIsAlgebraicCondition := fun D 𝔱 s b => ⟨notBallCountable s, by
  obtain ⟨v, c, T, u, al, e, t1, t2⟩ := linearIndependentMemSubmodule b
  have p : ∀ x, (of v)ᵀ *ᵥ x = ∑ j, x j • v j := fun x => by rw [mulVec_transpose, vecMul_eq_sum]; rfl
  obtain ⟨L₀, rfl, l⟩ := mulIdentity_614 (L := D.L) u (c := c) fun i => Matrix.ext fun k j => congrFun ((p _).trans (e i j).symm) k
  have p1 : ∀ i, (of v)ᵀ *ᵥ Pi.single i 1 = v i := fun i => mulVec_single_one _ i
  replace al : ∀ i j, IsAlgebraic ℚ ((of v)ᵀ i j) := fun i j => al j i
  generalize (of v)ᵀ = P at u p l p1 al
  have colIdentity : ∀ x y, P *ᵥ ad L₀ ℂ x *ᵥ y = B D.L (P *ᵥ x) (P *ᵥ y) := fun x y => by rw [fderivIdentityEvalEq, mulVec_mulVec, mulVec_mulVec, l]
  have inj : ∀ x, P *ᵥ x = 0 → x = 0 := fun x z => mulVec_injective_iff_isUnit.2 u (z.trans (mulVec_zero P).symm)
  have ev : ∀ i ∈ T, ∀ j, B D.L (v i) (v j) = (L₀.c i j j : ℂ) • v j := fun i m j => (e i j).trans
    (Finset.sum_eq_single j (fun k _ d => by rw [(t1 i m).2 d, Int.cast_zero, zero_smul]) fun d => (d (Finset.mem_univ j)).elim)
  have sup : ∀ x, P *ᵥ x ∈ integralBound 𝔱 → ∀ j ∉ T, x j = 0 := fun x m j n => by_contra fun d => n ((t2 j).2 fun i k => by
    have := congrFun (inj (fun j => x j * L₀.c i j j) (by
      rw [← integralBoundEqZero_2 b _ (t1 i k).1 _ m, p, p, map_sum]
      exact Finset.sum_congr rfl fun j _ => by rw [map_smul, ev i k, mul_smul])) j
    exact Int.cast_eq_zero.1 ((mul_eq_zero.1 this).resolve_left d))
  obtain ⟨r, H, rfl, st⟩ := ChevalleyGroups.hdiagHaveI _ L₀ ⟨T, fun i m => (t1 i m).2, t2⟩ (fun z => by
    have d := ((isUnit_iff_isUnit_det P).1 u).ne_zero
    have := (algebraMap ℚ ℂ).map_det (isKillingDistinct L₀ ℚ)
    rw [z, map_zero, show (algebraMap ℚ ℂ).mapMatrix (isKillingDistinct L₀ ℚ) = isKillingDistinct L₀ ℂ from Matrix.ext fun _ _ => map_intCast (algebraMap ℚ ℂ) _,
      mulIdentity_708 u l, det_mul, det_mul, det_transpose] at this
    exact mul_ne_zero (mul_ne_zero d (detNeZero D.mem)) d this.symm) fun j => (em (j ∈ T)).imp (fun m => (t1 j m).2) fun n =>
      injectiveCastRingHom (ext_iff_mulVec.2 fun z => by
        rw [map_pow, map_zero, zero_mulVec, ← singleEqCastRingHom, pow_three, ← mulVec_mulVec, ← mulVec_mulVec]
        refine inj _ ?_
        rw [colIdentity, colIdentity, colIdentity, p1]
        refine valueEqZero_1303 b s (fun h m => ?_) (fun m => by simpa using sup (Pi.single j 1) (p1 j ▸ m) j n) _
        obtain ⟨x, rfl⟩ := mulVec_surjective_iff_isUnit.2 u h
        refine ⟨∑ i, x i * L₀.c i j j, ?_⟩
        rw [p, map_sum, LinearMap.sum_apply, Finset.sum_smul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_smul, LinearMap.smul_apply, mul_smul]
        exact (em (i ∈ T)).elim (fun k => by rw [ev i k]) fun k => by rw [sup x m i k, zero_smul, zero_smul])
  refine ⟨r, H, P, st, u, al, l, fun x m => ?_⟩
  rw [submoduleEqIntegralBound, p]
  refine sum_mem fun j _ => (eq_or_ne (H.wt j) 0).elim (fun z => Submodule.smul_mem _ _ (t1 j ((t2 j).2 fun i _ => ?_)).1)
    fun n => by rw [m j n, zero_smul]; exact zero_mem _
  have a := H.L.alt i j j
  obtain rfl | d := eq_or_ne j i
  · omega
  obtain ⟨t, e⟩ := Submodule.mem_span_singleton.1 (H.isCartanSubalgebraInProof j i z)
  have := congrFun e j
  rw [singleEqCastRingHom, mulVec_single_one, Pi.smul_apply, Pi.single_eq_of_ne d, smul_zero] at this
  exact a.trans (neg_eq_zero.2 this.symm)⟩

end PureShimura.PadicFrobenius.M
