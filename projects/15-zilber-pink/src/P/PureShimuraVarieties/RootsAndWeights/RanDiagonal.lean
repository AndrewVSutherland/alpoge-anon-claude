import P.PureShimuraVarieties.RootsAndWeights.StarLie
import P.PureShimuraVarieties.AdelicGaloisAction.MvPolynomialIdentity
import P.PureShimuraVarieties.RootsAndWeights.Step
import P.SiegelThetaBounds.ThetaMapImages.SpanBoundSubmodule

set_option autoImplicit false
noncomputable section
namespace PureShimura.LT.A
open Matrix PureShimura.L PureShimura.Lie Complex
open PureShimura.MinusculeWeights (subringInProof_27 PrimrecConstCondition DiagonalMvPolynomialCondition ringHomEqSupport inlGtInr fderivEqAdd mvPolynomialInProof_2 subgroupEquiv_3 subringInProof_5 SubmoduleValuationSubringCondition)
open PureShimura.W (aevalIff_2 matrixInProof_6 TrdegOverCondition_2)
open PureShimura.InvariantKernel (matrixInProof_8)
variable {D : Dt} {J : MatrixMvPolynomialCondition D.n ℝ} {E : IntermediateField ℚ ℂ} {ι : Type} [Fintype ι] [DecidableEq ι] {h : ι → ℂ} {ν : valuationSubringArithmeticAction → ι → ℤ}
  {𝔪 : Submodule ℂ (PrimrecConstCondition ι)} {ρ : MatrixMvPolynomialCondition D.n ℂ →ₗ[ℂ] PrimrecConstCondition ι} {σ τ : valuationSubringArithmeticAction} {x y : MatrixMvPolynomialCondition D.n ℂ} {X Y : PrimrecConstCondition ι}

section
variable {n m : ℕ} (t : Matrix (Fin m) (Fin n) ℚ)
theorem matrixIdentity_333 (v : MatrixMvPolynomialCondition n ℚ) : idealEqFinrank (t *ᵥ v) = matrixInProof_8 t *ᵥ idealEqFinrank v := funext fun i => by simp [idealEqFinrank, matrixInProof_8, mulVec, dotProduct]
theorem comapIdentityEqMatrix (v : MatrixMvPolynomialCondition n ℝ) : comapIdentity (aevalIff_2 t v) = matrixInProof_8 t *ᵥ comapIdentity v := funext fun i => by simp [comapIdentity, aevalIff_2, matrixInProof_8, mulVec, dotProduct]
theorem matrixIdentity_297 (σ : valuationSubringArithmeticAction) (v : MatrixMvPolynomialCondition n ℂ) : S σ (matrixInProof_8 t *ᵥ v) = matrixInProof_8 t *ᵥ S σ v :=
  (mulVecDotProductEq_5 σ v _).trans (congrArg (· *ᵥ _) (Matrix.ext fun _ _ => map_ratCast σ _))
theorem subalgebraInProof_76 (v : MatrixMvPolynomialCondition n ℚ) : subalgebraInProof E (idealEqFinrank v) := fun _ => SubfieldClass.ratCast_mem E _
theorem linearMapCongrFunEq_4 {V : Type} [AddCommGroup V] [Module ℂ V] {f g : MatrixMvPolynomialCondition n ℂ →ₗ[ℂ] V} (a : ∀ v, f (idealEqFinrank v) = g (idealEqFinrank v)) (v : MatrixMvPolynomialCondition n ℂ) :
    f v = g v := LinearMap.congr_fun ((Pi.basisFun ℂ _).ext fun j => by rw [Pi.basisFun_apply, ← singleIdentity_4, a]) v
theorem matrixIdentity_858 {ω : FlipCondition D.n ℚ} (a : ω ∈ TrdegOverCondition_2 D) (x y : MatrixMvPolynomialCondition D.n ℂ) : matrixInProof_8 ω *ᵥ B D.L x y = B D.L x (matrixInProof_8 ω *ᵥ y) :=
  linearMapCongrFunEq_4 (f := (matrixInProof_8 ω).mulVecLin ∘ₗ (B D.L).flip y) (g := (B D.L).flip (matrixInProof_8 ω *ᵥ y)) (fun u =>
    linearMapCongrFunEq_4 (f := (matrixInProof_8 ω).mulVecLin ∘ₗ B D.L (idealEqFinrank u)) (g := B D.L (idealEqFinrank u) ∘ₗ (matrixInProof_8 ω).mulVecLin) (fun v => by
      simp only [LinearMap.comp_apply, mulVecLin_apply, ← matrixIdentity_333, ← mulVecDotProductEq_4, mulVec_mulVec, a u]) y) x
theorem starStarMulEq (a2 : SiegelModularVarieties.F.SubfieldCountableCondition_2) (cm : FiniteDimensionalStarCondition E) {c : ℂ} (a : ∀ σ : valuationSubringArithmeticAction, (∀ y ∈ E, σ y = y) → σ c = c) : c ∈ E :=
  have := cm.1
  SiegelModularVarieties.InrInlCondition.isLocalRingIdentity a2 (K := E.toSubfield) (Module.finBasis ℚ E).equivFun.injective.countable a
end
theorem xEqZero_4 (s : subringInProof_5 𝔪) (a : X ∈ 𝔪) (c : subgroupEquiv_3 𝔪 X) : X = 0 := by
  refine Submodule.span_singleton_eq_bot.1 ((s.min (ℂ ∙ X) ((Submodule.span_singleton_le_iff_mem _ _).2 a) fun Y b Z d => ?_).resolve_right
    fun e => s.ne.elim fun Y b => b.2 fun Z d => ?_)
  · obtain ⟨k, rfl⟩ := Submodule.mem_span_singleton.1 d
    rw [mul_smul_comm, smul_mul_assoc, c Y b, sub_self]; exact zero_mem _
  · obtain ⟨k, rfl⟩ := Submodule.mem_span_singleton.1 (e.ge b.1)
    rw [mul_smul_comm, smul_mul_assoc, c Z d]
variable (E ρ) in
def KInProof : Submodule ℂ (MatrixMvPolynomialCondition D.n ℂ) := ⨅ (σ : valuationSubringArithmeticAction) (_ : ¬ valuationSubringInProof E σ (.refl ℂ)), (LinearMap.ker ρ).comap (S σ)
theorem valuationSubringIff_4 : x ∈ KInProof E ρ ↔ ∀ σ, valuationSubringInProof E σ (.refl ℂ) ∨ ρ (S σ x) = 0 := by
  simp only [KInProof, Submodule.mem_iInf, Submodule.mem_comap, LinearMap.mem_ker, or_iff_not_imp_left]
theorem impLeftValuationSubringMem (p : valuationSubringInProof E τ (.refl ℂ)) (a : x ∈ KInProof E ρ) : S τ x ∈ KInProof E ρ := valuationSubringIff_4.2 fun σ =>
  (valuationSubringIff_4.1 a (τ.trans σ)).imp_left fun q u v w => (congrArg σ (p u v w)).symm.trans (q u v w)
theorem valuationSubringRefl : valuationSubringInProof E cjImpl (.refl ℂ) := fun _ _ => id

variable (R : subringInProof_27 D J E h ν 𝔪 ρ)
include R
theorem mulIdentity_353 (x y : MatrixMvPolynomialCondition D.n ℂ) : ρ (B D.L x y) = ρ x * ρ y - ρ y * ρ x := R.lie x y
theorem powIdentity_87 (a : ∀ σ, ρ (S σ x) = ρ (S σ y)) : x = y :=
  sub_eq_zero.1 (R.inj _ fun σ => show ρ (S σ (x - y)) = 0 by rw [map_sub, map_sub, a, sub_self])
theorem diagonalEqZero_2 (x : MatrixMvPolynomialCondition D.n ℂ) : (ρ x)ᴴ * diagonal h + diagonal h * ρ (S cjImpl x) = 0 := R.equivPerm_3 x
theorem xEqY_65 (a : diagonal h * X = diagonal h * Y) : X = Y := Matrix.ext fun p q =>
  mul_left_cancel₀ (R.mem.2.2.2 p).2.2 (by rw [← diagonal_mul, a, diagonal_mul])
theorem yIdentity_26 (a : (ρ x)ᴴ * diagonal h + diagonal h * Y = 0) : ρ (S cjImpl x) = Y :=
  xEqY_65 R (add_left_cancel ((diagonalEqZero_2 R x).trans a.symm))
theorem comapIdentityEqMul (σ : valuationSubringArithmeticAction) (x : MatrixMvPolynomialCondition D.n ℂ) : ρ (S σ.symm (B D.L (comapIdentity J) x)) =
    σ.symm I • (ρ (S σ.symm x) * ringHomEqSupport (ν σ) - ringHomEqSupport (ν σ) * ρ (S σ.symm x)) := by rw [mulVecDotProductEq_2]; exact R.torsionPoints σ _
omit R in
theorem singleIdentity_105 (x : MatrixMvPolynomialCondition D.n ℂ) (p q : ι) : ρ x p q = ∑ k, x k * ρ (Pi.single k 1) p q := by
  conv_lhs => rw [pi_eq_sum_univ' x]
  simp only [map_sum, map_smul, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
theorem singleIdentitySumMem (a : subalgebraInProof E x) : DiagonalMvPolynomialCondition E (ρ x) := fun p q => by
  rw [singleIdentity_105]; exact sum_mem fun k _ => mul_mem (a k) (R.existsNeZeroInjective k p q)
theorem matrixMapApplyEq_5 (a : ∀ y ∈ E, σ y = y) (x : MatrixMvPolynomialCondition D.n ℂ) : ρ (S σ x) = (ρ x).map σ := Matrix.ext fun p q => by
  rw [map_apply, singleIdentity_105, singleIdentity_105 x, map_sum]
  exact Finset.sum_congr rfl fun k _ => by rw [map_mul, a _ (R.existsNeZeroInjective k p q)]; rfl
theorem valueEqZero_351 (p : valuationSubringInProof E σ (.refl ℂ)) (a : ρ x = 0) : ρ (S σ x) = 0 := by
  rcases p.symm.starIdentity R.mem.2.1 with k | k
  · rw [matrixMapApplyEq_5 R k, a, Matrix.map_zero _ (map_zero σ)]
  · rw [← xIdentity_31 (S σ x)]
    refine yIdentity_26 R ?_
    rw [symmApplyApplyApplySymmApplyEq, matrixMapApplyEq_5 R (σ := σ.trans cjImpl) fun y b => (congrArg star (k y b)).trans (star_star y), a, Matrix.map_zero _ (map_zero _)]
    simp
theorem xEqY_33 (a : x ∈ KInProof E ρ) (b : y ∈ KInProof E ρ) (e : ρ x = ρ y) : x = y := sub_eq_zero.1 (R.inj _ fun σ =>
  (valuationSubringIff_4.1 (sub_mem a b) σ).elim (fun p => valueEqZero_351 R p (by rw [map_sub, e, sub_self])) id)
theorem impRightMulIdentityMem (x : MatrixMvPolynomialCondition D.n ℂ) (a : y ∈ KInProof E ρ) : B D.L x y ∈ KInProof E ρ := valuationSubringIff_4.2 fun σ => (valuationSubringIff_4.1 a σ).imp_right fun z => by
  rw [mulVecDotProductEq_2, mulIdentity_353 R, z]; simp
theorem xIdentity_68 (a : X ∈ 𝔪) : ∃ x ∈ KInProof E ρ, ρ x = X := (R.lift X a).imp fun _ b => ⟨valuationSubringIff_4.2 b.2, b.1⟩
theorem valueNeZero_51 : ∃ v, ρ (idealEqFinrank v) ≠ 0 := not_forall.1 fun z => R.mem.2.2.1.ne.elim fun X a => a.2 fun Y _ => by
  obtain ⟨x, -, rfl⟩ := xIdentity_68 R a.1
  rw [linearMapCongrFunEq_4 (g := 0) z]; simp
theorem sumIdentity_181 : ∃ T : Finset valuationSubringArithmeticAction, ∀ τ, ∃ σ ∈ T, valuationSubringInProof E (σ.trans τ) (.refl ℂ) ∧ ∀ u : valuationSubringArithmeticAction → MatrixMvPolynomialCondition D.n ℂ, (∀ σ, u σ ∈ KInProof E ρ) →
    ρ (S τ (∑ σ ∈ T, S σ (u σ))) = ρ (S (σ.trans τ) (u σ)) := by
  obtain ⟨θ, hEMembership_2, -, hStarIdentity, valuationSubringInProof_117, T, T1, T2Impl⟩ := mvPolynomialIffValuation R.mem.2.1
  refine ⟨T, fun τ => (T1 τ.symm).imp fun σ a => ⟨a.1, valuationSubringInProof_117 _ _ (τ.eq_symm_apply.1 a.2), fun u b => ?_⟩⟩
  simp only [map_sum, symmApplyApplyApplySymmApplyEq]
  exact Finset.sum_eq_single_of_mem σ a.1 fun σ' c d => (valuationSubringIff_4.1 (b σ') (σ'.trans τ)).resolve_left fun p =>
    d (T2Impl σ' c σ a.1 ((τ.eq_symm_apply.2 (p θ hEMembership_2 hStarIdentity)).trans a.2.symm))
theorem starEqMatrix {ω : FlipCondition D.n ℚ} (a : ω ∈ TrdegOverCondition_2 D) : ∃ f ∈ E, star f = f ∧ ∀ x, ρ (matrixInProof_8 ω *ᵥ x) = f • ρ x := by
  obtain ⟨v, hvImpl⟩ := valueNeZero_51 R
  obtain ⟨f, y, y1Impl, y2⟩ : ∃ (f : ℂ) (y : _), ρ y ≠ 0 ∧ ρ (matrixInProof_8 ω *ᵥ y - f • y) = 0 := by
    by_contra! c
    refine hvImpl (((Module.End.iSup_maxGenEigenspace_eq_top (matrixInProof_8 ω).mulVecLin).ge.trans (iSup_le (a := LinearMap.ker ρ) fun f y b => ?_))
      (Submodule.mem_top (x := idealEqFinrank v)))
    replace b := (Module.End.mem_maxGenEigenspace _ _ _).1 b
    obtain ⟨k, b⟩ := b
    induction k generalizing y with
    | zero => rw [show y = 0 from b]; exact zero_mem _
    | succ k ih => exact by_contra fun z => c f y z (ih (matrixInProof_8 ω *ᵥ y - f • y) (by rw [pow_succ] at b; exact b))
  let g := ρ ∘ₗ ((matrixInProof_8 ω).mulVecLin - f • .id)
  have hg : ∀ x, g x = ρ (matrixInProof_8 ω *ᵥ x - f • x) := fun _ => rfl
  have gBImpl : ∀ x y, g (B D.L x y) = ρ x * g y - g y * ρ x := fun x y => by rw [hg, hg, matrixIdentity_858 a, ← map_smul, ← map_sub, mulIdentity_353 R]
  have e := (R.mem.2.2.1.min ((LinearMap.ker g).map ρ) (by rintro _ ⟨x, -, rfl⟩; exact R.ran x) fun X b => by
    obtain ⟨x, -, rfl⟩ := xIdentity_68 R b
    rintro _ ⟨y, c, rfl⟩
    exact ⟨_, (gBImpl x y).trans (by rw [show g y = 0 from c]; simp), mulIdentity_353 R x y⟩).resolve_left fun z => y1Impl (z.le ⟨y, y2, rfl⟩)
  have k : ∀ x, ρ (matrixInProof_8 ω *ᵥ x) = f • ρ x := fun x => by
    rw [← sub_eq_zero, ← map_smul, ← map_sub, ← hg]
    refine xEqZero_4 R.mem.2.2.1 (R.ran _) fun Y b => ?_
    obtain ⟨y, c, rfl⟩ := e.ge b
    rw [eq_comm, ← sub_eq_zero, ← gBImpl, evalEqCoeff_2, map_neg, gBImpl, show g y = 0 from c]; simp
  obtain ⟨p, q, d⟩ : ∃ p q, ρ (idealEqFinrank v) p q ≠ 0 := by_contra fun z => hvImpl (Matrix.ext fun p q => by_contra fun d => z ⟨p, q, d⟩)
  refine ⟨f, ?_, smul_left_injective ℂ hvImpl ?_, k⟩
  · rw [(eq_div_iff d).2 (congrFun (congrFun (k (idealEqFinrank v)) p) q).symm, ← matrixIdentity_333]
    exact div_mem (singleIdentitySumMem R (subalgebraInProof_76 _) p q) (singleIdentitySumMem R (subalgebraInProof_76 _) p q)
  · have := valueEqZero_351 R valuationSubringRefl (x := matrixInProof_8 ω *ᵥ idealEqFinrank v - f • idealEqFinrank v) (by rw [map_sub, map_smul, k, sub_self])
    rw [map_sub, matrixIdentity_297, mapMulMulVecEq, mapRatCastMatrixEq, map_sub, map_smul, k, sub_eq_zero] at this
    exact this.symm
variable (a2 : SiegelModularVarieties.F.SubfieldCountableCondition_2)
include a2
theorem subalgebraInProof_95 (a : x ∈ KInProof E ρ) (b : DiagonalMvPolynomialCondition E (ρ x)) : subalgebraInProof E x := fun k => starStarMulEq a2 R.mem.2.1 fun σ c => congrFun
  (xEqY_33 R (impLeftValuationSubringMem (fun u v _ => c u v) a) a ((matrixMapApplyEq_5 R c x).trans (Matrix.ext fun p q => c _ (b p q)))) k
theorem xIdentity_215 (a : X ∈ 𝔪) (b : DiagonalMvPolynomialCondition E X) (c : Xᴴ * diagonal h + diagonal h * X = 0) : ∃ v, ρ (idealEqFinrank v) = X := by
  obtain ⟨x, x1, rfl⟩ := xIdentity_68 R a
  obtain ⟨T, hT⟩ := sumIdentity_181 R
  have k : ∀ τ, ρ (S τ (∑ σ ∈ T, S σ x)) = ρ x := fun τ => by
    obtain ⟨σ, -, p, e⟩ := hT τ
    rw [e _ fun _ => x1]
    rcases p.symm.starIdentity R.mem.2.1 with k | k
    exacts [congrArg ρ ((subalgebraInProof_95 R a2 x1 b).congr k), (congrArg ρ ((subalgebraInProof_95 R a2 x1 b).conj k)).trans (yIdentity_26 R c)]
  choose q hq using fun i => aIdentity_6 a2 (c := (∑ σ ∈ T, S σ x) i) fun τ => congrFun
    (powIdentity_87 R (x := S τ _) fun σ => (k (τ.trans σ)).trans (k σ).symm) i
  exact ⟨q, (congrArg ρ (funext hq)).trans (k (.refl ℂ))⟩
theorem matrixIdentity_778 (Φ : PrimrecConstCondition ι →ₗ[ℂ] PrimrecConstCondition ι) (a : ∀ v, Φ (ρ (idealEqFinrank v)) ∈ 𝔪 ∧ DiagonalMvPolynomialCondition E (Φ (ρ (idealEqFinrank v))) ∧
    (Φ (ρ (idealEqFinrank v)))ᴴ * diagonal h + diagonal h * Φ (ρ (idealEqFinrank v)) = 0) : ∃ t : FlipCondition D.n ℚ, ∀ x, ρ (matrixInProof_8 t *ᵥ x) = Φ (ρ x) := by
  choose w hw using fun j => xIdentity_215 R a2 (a (Pi.single j 1)).1 (a _).2.1 (a _).2.2
  refine ⟨of fun i j => w j i, LinearMap.congr_fun (f := ρ ∘ₗ (matrixInProof_8 _).mulVecLin) (g := Φ ∘ₗ ρ) ((Pi.basisFun ℂ _).ext fun j => ?_)⟩
  rw [Pi.basisFun_apply, LinearMap.comp_apply, LinearMap.comp_apply, mulVecLin_apply, mulVec_single_one, ← singleIdentity_4, ← hw]; rfl
theorem matEqMul {f : ℂ} (a : f ∈ E) (b : star f = f) : ∃ ω ∈ TrdegOverCondition_2 D, ∀ x, ρ (matrixInProof_8 ω *ᵥ x) = f • ρ x := by
  obtain ⟨ω, e⟩ := matrixIdentity_778 R a2 (f • .id) fun v => by
    rw [LinearMap.smul_apply, LinearMap.id_apply]
    refine ⟨𝔪.smul_mem _ (R.ran _), fun p q => mul_mem a (singleIdentitySumMem R (subalgebraInProof_76 v) p q), ?_⟩
    have := diagonalEqZero_2 R (idealEqFinrank v)
    rw [mapRatCastMatrixEq] at this
    rw [conjTranspose_smul, b, smul_mul_assoc, mul_smul_comm, ← smul_add, this, smul_zero]
  simp only [LinearMap.smul_apply, LinearMap.id_apply] at e
  exact ⟨ω, fun z => ext_iff_mulVec.2 fun v => injectiveInProof_12 (powIdentity_87 R fun σ => by
    simp only [← mulVec_mulVec, mulVecDotProductEq_4, matrixIdentity_333 ω, matrixIdentity_297, mulVecDotProductEq_2, e, mulIdentity_353 R, smul_sub, mul_smul_comm, smul_mul_assoc]), e⟩
omit R
theorem cenImpl : SubmoduleValuationSubringCondition := fun _ _ _ _ _ _ _ _ _ _ R => ⟨fun _ a b => ⟨let ⟨x, c, d⟩ := xIdentity_68 R a; ⟨x, d, subalgebraInProof_95 R a2 c (by rwa [d]),
  valuationSubringIff_4.1 c⟩, xIdentity_215 R a2 a b⟩, fun _ => starEqMatrix R, fun _ => matEqMul R a2⟩

end PureShimura.LT.A
