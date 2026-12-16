import P.PureShimuraVarieties.RootsAndWeights.RanDiagonal
import P.PureShimuraVarieties.RootsAndWeights.ValueEqZero
import P.PureShimuraVarieties.RootsAndWeights.ProductSubmodules

set_option autoImplicit false
noncomputable section
namespace PureShimura.LT.A
open Matrix PureShimura.L PureShimura.Lie Complex
open PureShimura.MinusculeWeights (subringInProof_27 PrimrecConstCondition DiagonalMvPolynomialCondition ringHomEqSupport inlGtInr fderivEqAdd mvPolynomialInProof_2 subgroupEquiv_3 subringInProof_5 SingleSubmoduleCondition subringInProof artinLSeriesFilter AdImpl SubringContainsSpecialLinear)
open PureShimura.W (aevalIff_2 matrixInProof_6 TrdegOverCondition_2)
open PureShimura.InvariantKernel (matrixInProof_8)
variable {D : Dt} {J : MatrixMvPolynomialCondition D.n ℝ} {E : IntermediateField ℚ ℂ} {ι : Type} [Fintype ι] [DecidableEq ι] {h : ι → ℂ} {ν : valuationSubringArithmeticAction → ι → ℤ}
  {𝔪 submoduleInProof_681 : Submodule ℂ (PrimrecConstCondition ι)} {ρ : MatrixMvPolynomialCondition D.n ℂ →ₗ[ℂ] PrimrecConstCondition ι} {σ τ : valuationSubringArithmeticAction} {x y : MatrixMvPolynomialCondition D.n ℂ} {X Y K K' : PrimrecConstCondition ι} {U : Finset ι}
  {t : FlipCondition D.n ℚ}

theorem ofRealIdentity_8 (x : MatrixMvPolynomialCondition D.n ℂ) : MinusculeWeights.cjImpl ρ K K' x = K' * ρ x * K := (mul_assoc _ _ _).symm
omit [DecidableEq ι] in
theorem sumMemMulMem (a : DiagonalMvPolynomialCondition E X) (b : DiagonalMvPolynomialCondition E Y) : DiagonalMvPolynomialCondition E (X * Y) := fun p q => by
  rw [mul_apply]; exact sum_mem fun k _ => mul_mem (a p k) (b k q)
theorem mvPolynomialEqDiagonal (U : Finset ι) : fderivEqAdd U = 1 - (inlGtInr U + inlGtInr U) := by
  rw [fderivEqAdd, inlGtInr, ← diagonal_one, diagonal_add, diagonal_sub]
  exact congrArg diagonal (funext fun p => by split_ifs <;> norm_num)
theorem mulIff_17 : fderivEqAdd U * X = X * fderivEqAdd U ↔ inlGtInr U * X = X * inlGtInr U := by
  rw [mvPolynomialEqDiagonal]
  exact ⟨fun a => smul_right_injective _ (two_ne_zero (α := ℂ)) (by
    simp only [two_smul]; linear_combination (norm := noncomm_ring) -a), fun a => by linear_combination (norm := noncomm_ring) -a - a⟩
theorem existsComapIdentityOfReal {n : ℕ} (w : MatrixMvPolynomialCondition n ℂ) : ∃ a b : MatrixMvPolynomialCondition n ℝ, w = comapIdentity a + I • comapIdentity b ∧
    ∀ M : FlipCondition n ℝ, M.map ofReal *ᵥ w = w → M *ᵥ a = a ∧ M *ᵥ b = b :=
  ⟨fun i => (w i).re, fun i => (w i).im, funext fun i => by simp [comapIdentity, mul_comm I], fun M e =>
    ⟨funext fun i => by simpa [mulVec, dotProduct] using congrArg re (congrFun e i),
      funext fun i => by simpa [mulVec, dotProduct] using congrArg im (congrFun e i)⟩⟩

variable (R : subringInProof_27 D J E h ν 𝔪 ρ)
include R
theorem subringInProof_467 (o : SingleSubmoduleCondition E h ν 𝔪 K K') : subringInProof_27 D J E h ν 𝔪 (MinusculeWeights.cjImpl ρ K K') := by
  obtain ⟨i, k1Impl, k2Impl, u⟩ := o.inv
  have i' := mul_eq_one_comm.1 i
  have j : K'ᴴ * Kᴴ = 1 := by rw [← conjTranspose_mul, i, conjTranspose_one]
  refine ⟨R.mem, fun x y => ?_, fun k => ?_, fun x => ?_, fun x a => R.inj x fun σ => ?_, fun x => ?_, fun X a => ?_, fun σ x => ?_⟩
  · rw [ofRealIdentity_8, ofRealIdentity_8, ofRealIdentity_8, R.lie]
    linear_combination (norm := noncomm_ring) K' * ρ y * i * ρ x * K - K' * ρ x * i * ρ y * K
  · rw [ofRealIdentity_8]; exact sumMemMulMem (sumMemMulMem k2Impl (R.existsNeZeroInjective k)) k1Impl
  · rw [ofRealIdentity_8, ofRealIdentity_8, conjTranspose_mul, conjTranspose_mul]
    have := R.equivPerm_3 x
    generalize diagonal h = H at *
    linear_combination (norm := noncomm_ring) Kᴴ * this * K - Kᴴ * (ρ x)ᴴ * K'ᴴ * u + Kᴴ * (ρ x)ᴴ * j * H * K -
      u * K' * ρ (star x) * K + Kᴴ * H * i * ρ (star x) * K
  · have := a σ
    rw [ofRealIdentity_8] at this
    linear_combination (norm := noncomm_ring) K * this * K' - i * ρ (σ ∘ x) * K * K' - ρ (σ ∘ x) * i
  · rw [ofRealIdentity_8]; exact (o.inlEqMvPolynomial _ (R.ran x)).2
  · obtain ⟨x, b, c⟩ := R.lift _ (o.inlEqMvPolynomial X a).1
    exact ⟨x, by rw [ofRealIdentity_8, b]; linear_combination (norm := noncomm_ring) i' * X * K' * K + X * i',
      fun σ => (c σ).imp_right fun z => by rw [ofRealIdentity_8, z, mul_zero, zero_mul]⟩
  · rw [ofRealIdentity_8, ofRealIdentity_8, R.torsionPoints, mul_smul_comm, smul_mul_assoc]
    have c := o.mvPolynomialNeAeval σ
    generalize ringHomEqSupport (ν σ) = G at *
    congr 1
    linear_combination (norm := noncomm_ring) -(K' * ρ x * c) + K' * c * K' * ρ x * K - i' * G * K' * ρ x * K + K' * G * i * ρ x * K
theorem comapIdentityIff_5 : MinusculeWeights.PpImpl (ν σ) (ρ (S σ.symm x)) ↔ ρ (S σ.symm (-B D.L (comapIdentity J) (B D.L (comapIdentity J) x))) = ρ (S σ.symm x) := by
  rw [map_neg, map_neg, comapIdentityEqMul R, comapIdentityEqMul R, ← Matrix.ext_iff]
  have c : σ.symm I * σ.symm I = -1 := by rw [← map_mul, I_mul_I, map_neg, map_one]
  generalize ρ (S σ.symm x) = X, σ.symm I = z at *
  refine forall₂_congr fun p q => ?_
  simp only [ringHomEqSupport, Matrix.neg_apply, Matrix.smul_apply, Matrix.sub_apply, mul_diagonal, diagonal_mul, smul_eq_mul]
  refine ⟨fun a => (eq_or_ne (X p q) 0).elim (fun e => by simp [e]) fun e => ?_, fun a e => Int.cast_injective (α := ℂ)
    (mul_left_cancel₀ e ?_)⟩
  · have : ((ν σ q : ℂ) - ν σ p) ^ 2 = 1 := by exact_mod_cast a e
    linear_combination X p q * this - ((ν σ q : ℂ) - ν σ p) ^ 2 * X p q * c
  · push_cast; linear_combination a + ((ν σ q : ℂ) - ν σ p) ^ 2 * X p q * c
theorem comapIdentity_22 {v : MatrixMvPolynomialCondition D.n ℝ} (a : PureShimura.L.PpImpl D.L J v) (σ : valuationSubringArithmeticAction) : MinusculeWeights.PpImpl (ν σ) (ρ (S σ.symm (comapIdentity v))) :=
  (comapIdentityIff_5 R).2 (by rw [← comapIdentityIdentity_3, ← comapIdentityIdentity_3, iffMatrixAddMulVec.1 a, comapIdentityIdentity_11, neg_neg])
variable (a2 : SiegelModularVarieties.F.SubfieldCountableCondition_2)
include a2
open Classical in
theorem comapIdentityEqValuationSubring (σ : valuationSubringArithmeticAction) : ∃ P ∈ Submodule.span ℝ (matrixInProof_6 '' TrdegOverCondition_2 D), ∀ τ v,
    ρ (S τ (comapIdentity (P *ᵥ v))) = if valuationSubringInProof E (σ.trans τ) (.refl ℂ) then ρ (S τ (comapIdentity v)) else 0 := by
  have cm := R.mem.2.1
  obtain ⟨θ, hEMembership_2, -, hStarIdentity, valuationSubringInProof_117, T, T1, -⟩ := mvPolynomialIffValuation cm
  obtain ⟨ω, inlEqZero, inrEqOne⟩ := matEqMul R a2 hEMembership_2 hStarIdentity
  have ind : ∀ s : Finset valuationSubringArithmeticAction, ∃ P ∈ Submodule.span ℝ (matrixInProof_6 '' TrdegOverCondition_2 D), ∀ τ v,
      ρ (S τ (comapIdentity (P *ᵥ v))) = (∏ z ∈ s, (θ - τ (z θ)) / (τ (σ θ) - τ (z θ))) • ρ (S τ (comapIdentity v)) := fun s => by
    induction s using Finset.induction_on with
    | empty => exact ⟨1, Submodule.subset_span ⟨1, fun z => Commute.one_left _, matrixEqOne⟩, by simp⟩
    | insert z s d ih =>
      obtain ⟨P, p1, p2⟩ := ih
      refine ⟨((σ θ).re - (z θ).re)⁻¹ • (matrixInProof_6 ω * P + -(z θ).re • P), Submodule.smul_mem _ _ (add_mem ((Submodule.span_le
        (p := .comap (LinearMap.mulLeft ℝ (matrixInProof_6 ω)) (Submodule.span ℝ (matrixInProof_6 '' TrdegOverCondition_2 D)))).2 ?_ p1) (Submodule.smul_mem _ _ p1)), fun τ v => ?_⟩
      · rintro _ ⟨a, b, rfl⟩
        exact Submodule.subset_span ⟨ω * a, fun z => Commute.mul_left (inlEqZero z) (b z), mulIdentity_4 ω a⟩
      · rw [smul_mulVec, add_mulVec, smul_mulVec, ← mulVec_mulVec, comapIdentityIdentity_23, comapIdentityIdentity_14, comapIdentityIdentity_23, show comapIdentity (matrixInProof_6 ω *ᵥ _) = _ from comapIdentityEqMatrix ω _]
        push_cast
        rw [starRingEndIdentity_3 cm σ hEMembership_2 hStarIdentity, starRingEndIdentity_3 cm z hEMembership_2 hStarIdentity, mapMulMulVecEq, map_add, mapMulMulVecEq, matrixIdentity_297, map_smul, map_add, map_smul, inrEqOne, p2,
          Finset.prod_insert d, map_inv₀, map_sub, map_neg, div_eq_mul_inv (θ - τ (z θ))]
        module
  obtain ⟨P, p1, p2⟩ := ind (T.filter fun z => z θ ≠ σ θ)
  refine ⟨P, p1, fun τ v => (p2 τ v).trans ?_⟩
  split_ifs with a
  · have e : τ (σ θ) = θ := a θ hEMembership_2 hStarIdentity
    rw [Finset.prod_eq_one fun z b => by
      rw [e]; exact div_self (sub_ne_zero.2 (e.symm.trans_ne (τ.injective.ne (Finset.mem_filter.1 b).2.symm))), one_smul]
  · obtain ⟨z, b, c⟩ := T1 τ.symm
    rw [Finset.prod_eq_zero (Finset.mem_filter.2 ⟨b, fun e => a (valuationSubringInProof_117 _ _ (τ.eq_symm_apply.1 (e.symm.trans c)))⟩) (by simp [c]), zero_smul]
variable (l : subringInProof E h ν 𝔪 submoduleInProof_681 U)
include l
theorem wEqBot_2 (e : ∀ x, ρ (matrixInProof_8 t *ᵥ x) = fderivEqAdd U * ρ x * fderivEqAdd U) : ∃ P ∈ Submodule.span ℝ (matrixInProof_6 '' TrdegOverCondition_2 D), P ≠ 0 ∧ P * P = P ∧
    ∀ W : Submodule ℝ (MatrixMvPolynomialCondition D.n ℝ), (∀ x ∈ W, P *ᵥ x = x ∧ x ⬝ᵥ isKillingDistinct D.L ℝ *ᵥ x = 0 ∧
      ∀ v ∈ D.pp J, aevalIff_2 t v = v → ad D.L ℝ v *ᵥ x ∈ W) → W = ⊥ := by
  have hJImpl := yMemPts R.mem.1
  obtain ⟨σ, hσ⟩ := l.nd
  obtain ⟨P, p1, p2⟩ := comapIdentityEqValuationSubring R a2 σ
  refine ⟨P, p1, fun z => (valueNeZero_51 R).elim fun v a => a ?_, ext_iff_mulVec.2 fun v => injectiveComapIdentity (powIdentity_87 R fun τ => ?_), fun W w => ?_⟩
  · have := p2 σ.symm (isAdicCompleteIdeal v)
    rw [if_pos (show valuationSubringInProof E (σ.trans σ.symm) (.refl ℂ) from fun u _ _ => σ.symm_apply_apply u), z, zero_mulVec, show comapIdentity (isAdicCompleteIdeal v) = idealEqFinrank v from rfl, mapRatCastMatrixEq,
      show comapIdentity 0 = (0 : MatrixMvPolynomialCondition D.n ℂ) from rfl, map_zero, map_zero] at this
    exact this.symm
  · rw [← mulVec_mulVec, p2, p2]
    split_ifs <;> rfl
  obtain ⟨V, v1, v2⟩ : ∃ V : Submodule ℂ (MatrixMvPolynomialCondition D.n ℂ), (∀ x ∈ W, comapIdentity x ∈ V) ∧
      ∀ N : Submodule ℂ (MatrixMvPolynomialCondition D.n ℂ), (∀ x ∈ W, comapIdentity x ∈ N) → ∀ x ∈ V, x ∈ N := ⟨.span ℂ (comapIdentity '' W), fun x a =>
    Submodule.subset_span ⟨x, a, rfl⟩, fun N a _ b => Submodule.span_le.2 (Set.image_subset_iff.2 a) b⟩
  have natDegreeEqQ : ∀ x ∈ V, S σ.symm x ∈ KInProof E ρ := fun x a => Submodule.mem_comap.1 (v2 _ (fun x a => Submodule.mem_comap.2
    (valuationSubringIff_4.2 fun τ => (em _).imp_right fun p => by
      rw [symmApplyApplyApplySymmApplyEq, ← (w x a).1, p2, if_neg fun q => p fun u b c => (congrArg τ (σ.symm_apply_apply u)).symm.trans (q u b c)])) x a)
  have st := hσ ((V.comap (S σ)).map ρ) (by rintro _ ⟨x, -, rfl⟩; exact R.ran x) fun X a b => by
    obtain ⟨u, u1, rfl⟩ := xIdentity_68 R (l.smImpl.2.1 a)
    obtain ⟨u, rfl⟩ : ∃ u', u = S σ.symm u' := ⟨_, (xIdentity_12 σ u).symm⟩
    have inj : ∀ y, S σ.symm y ∈ KInProof E ρ → ρ (S σ.symm y) = ρ (S σ.symm u) → y = u := fun y c d => by
      rw [← xIdentity_8 σ y, xEqY_33 R c u1 d, xIdentity_8]
    obtain ⟨c, d, f, g⟩ := existsComapIdentityOfReal u
    have g1 := g (-(ad D.L ℝ J * ad D.L ℝ J)) (by
      rw [Matrix.map_neg _ ofReal_neg, show (ad D.L ℝ J * ad D.L ℝ J).map ofReal = _ from Matrix.map_mul (f := ofRealHom), neg_mulVec, ← mulVec_mulVec]
      erw [← comapIdentityEqOfRealHom]
      exact inj _ (by rw [map_neg, ← fderivIdentityEvalEq, ← fderivIdentityEvalEq, mulVecDotProductEq_2, mulVecDotProductEq_2]; exact neg_mem (impRightMulIdentityMem R _ (impRightMulIdentityMem R _ u1))) ((comapIdentityIff_5 R).1 b))
    have g2 := g (matrixInProof_6 t) (inj (matrixInProof_8 t *ᵥ u) (valuationSubringIff_4.2 fun τ => (valuationSubringIff_4.1 u1 τ).imp_right fun z => by
      rw [matrixIdentity_297, matrixIdentity_297, e, z, mul_zero, zero_mul]) (by rw [matrixIdentity_297, e, mulIff_17.2 (l.smImpl.2.2 _ a), mul_assoc, l.toPArithmeticAction.inv.1, mul_one]))
    simp only [neg_mulVec, ← mulVec_mulVec, neg_eq_iff_eq_neg, ← iffMatrixAddMulVec, ← iffMulVecLinApplyMulVecNeg hJImpl] at g1
    have k : ∀ v ∈ D.pp J, aevalIff_2 t v = v → ∀ x ∈ V, B D.L (comapIdentity v) x ∈ V := fun v i j x m => Submodule.mem_comap.1 (v2 _
      (fun x m => Submodule.mem_comap.2 (by rw [← comapIdentityIdentity_3]; exact v1 _ ((w x m).2.2 v i j))) x m)
    rintro _ ⟨z, m, rfl⟩
    refine ⟨_, Submodule.mem_comap.2 ?_, mulIdentity_353 R _ z⟩
    rw [mulVecDotProductEq_2, xIdentity_8, f, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply]
    exact add_mem (k c g1.1 g2.1 _ m) (V.smul_mem _ (k d g1.2 g2.2 _ m))
  refine eq_bot_iff.2 fun x a => injectiveComapIdentity (mulEqZero hJImpl (fun y b => Submodule.mem_comap.1 (v2 _ (fun x a => Submodule.mem_comap.2 (by
    rw [comapIdentityIdentity_9]; exact v1 x a)) y b)) (fun y b => ?_) _ (v1 x a) fun y b => (toBilin'_apply' _ _ _).symm.trans
      (LinearMap.mem_ker.1 (v2 _ (fun y b => LinearMap.mem_ker.2 ?_) y b)))
  · obtain ⟨z, c, d⟩ := Submodule.smul_mem _ (σ.symm I) (neg_mem (st _ ⟨S σ.symm y, Submodule.mem_comap.2 (by rwa [xIdentity_8]), rfl⟩))
    have f := natDegreeEqQ _ c
    rw [xIdentity_12] at f
    rw [neg_sub, ← comapIdentityEqMul R] at d
    rw [← xIdentity_8 σ (B D.L _ y), ← xEqY_33 R f (by rw [mulVecDotProductEq_2]; exact impRightMulIdentityMem R _ (natDegreeEqQ y b)) d]
    exact c
  · have c := (w _ (add_mem a b)).2.1
    rw [mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add, (w x a).2.1, (w y b).2.1, traceIdentityTraceMulCommEq y] at c
    rw [toBilin'_apply', ← comapIdentityIdentity_13, show x ⬝ᵥ _ = 0 by linarith, ofReal_zero]
theorem mulEqOne_35 : ∃ t, (∀ x, ρ (matrixInProof_8 t *ᵥ x) = fderivEqAdd U * ρ x * fderivEqAdd U) ∧ D.subsemiringDep D t ∧ t * t = 1 ∧ (∀ ω ∈ TrdegOverCondition_2 D, ω * t = t * ω) ∧
    aevalIff_2 t J = J := by
  have R' := subringInProof_467 R l.toPArithmeticAction
  obtain ⟨t, e⟩ := matrixIdentity_778 R a2 (LinearMap.mulLeft ℂ (fderivEqAdd U) ∘ₗ LinearMap.mulRight ℂ (fderivEqAdd U)) fun v =>
    ⟨R'.ran (idealEqFinrank v), singleIdentitySumMem R' (subalgebraInProof_76 v), by have := diagonalEqZero_2 R' (idealEqFinrank v); rwa [mapRatCastMatrixEq] at this⟩
  replace e : ∀ x, ρ (matrixInProof_8 t *ᵥ x) = MinusculeWeights.cjImpl ρ (fderivEqAdd U) (fderivEqAdd U) x := e
  have e' := fun x => (e x).trans (ofRealIdentity_8 x)
  have hb : ∀ x y, matrixInProof_8 t *ᵥ B D.L x y = B D.L (matrixInProof_8 t *ᵥ x) (matrixInProof_8 t *ᵥ y) := fun x y => powIdentity_87 R fun σ => by
    simp only [matrixIdentity_297, mulVecDotProductEq_2, e, mulIdentity_353 R, mulIdentity_353 R']
  have tt : ∀ x, matrixInProof_8 t *ᵥ matrixInProof_8 t *ᵥ x = x := fun x => powIdentity_87 R fun σ => by
    rw [matrixIdentity_297, matrixIdentity_297, e', e']
    linear_combination (norm := noncomm_ring) l.toPArithmeticAction.inv.1 * ρ (S σ x) * fderivEqAdd U * fderivEqAdd U + ρ (S σ x) * l.toPArithmeticAction.inv.1
  have hj : ∀ x, matrixInProof_8 t *ᵥ B D.L (comapIdentity J) x = B D.L (comapIdentity J) (matrixInProof_8 t *ᵥ x) := fun x => powIdentity_87 R fun σ => by
    rw [← σ.symm_symm, matrixIdentity_297, e, comapIdentityEqMul R', comapIdentityEqMul R, matrixIdentity_297, e]
  have t1 : t * t = 1 := ext_iff_mulVec.2 fun v => injectiveInProof_12 (by rw [← mulVec_mulVec, matrixIdentity_333, matrixIdentity_333, tt, one_mulVec])
  have tj : aevalIff_2 t J = J := injectiveComapIdentity (sub_eq_zero.1 (xEqZero_20 (yMemPts R.mem.1) fun y => by
    rw [← tt y, map_sub, LinearMap.sub_apply, comapIdentityEqMatrix, ← hb, hj, sub_self]))
  have hq : Top.U.SubalgebraMatrixCondition_2 D.L D.L t := fun x => ext_iff_mulVec.2 fun v => injectiveInProof_12 (by simp only [← mulVec_mulVec, mulVecDotProductEq_4, matrixIdentity_333 t, hb])
  refine ⟨t, e', ⟨(rank_of_isUnit t (IsUnit.of_mul_eq_one _ t1)).trans (Fintype.card_fin _), rfl, hq, fun y a => ?_⟩, t1,
    fun ω a => ?_, tj⟩
  · have := Top.U.hyConnectedComponentInMem (L := D.L) (L' := D.L) (α := matrixInProof_4 t) (fun y => MvPolynomialIsHomogeneousCondition.pts (hq.ofRealIdentity_3 ℝ) ((mulIdentity_4 t t).symm.trans
      ((congrArg matrixInProof_4 t1).trans matrixEqOne))) ((connectedComponentInEqPtsEq R.mem.1).ge a)
    rwa [show matrixInProof_4 t *ᵥ J = J from tj, connectedComponentInEqPtsEq R.mem.1] at this
  · obtain ⟨f, -, -, b⟩ := starEqMatrix R a
    exact ext_iff_mulVec.2 fun v => injectiveInProof_12 (powIdentity_87 R fun σ => by
      simp only [← mulVec_mulVec, matrixIdentity_333, matrixIdentity_297, e', b, mul_smul_comm, smul_mul_assoc])
omit R l
theorem aevalEqRange : SubringContainsSpecialLinear := fun D J E ι _ _ h ν 𝔪 ρ R => ⟨fun _ _ => subringInProof_467 R, fun submoduleInProof_681 U K K' l o tr s1 s2 s3Impl => by
  have R' := subringInProof_467 R o
  obtain ⟨t, a1, a2'⟩ := mulEqOne_35 R a2 (l 0)
  obtain ⟨t', b1Impl, b2Impl⟩ := mulEqOne_35 R' a2 (l 1)
  have a : AdImpl ρ (fderivEqAdd (U 0)) t := fun x => by rw [a1, mul_assoc, (l 0).toPArithmeticAction.inv.1, mul_one]
  have b : AdImpl (MinusculeWeights.cjImpl ρ K K') (fderivEqAdd (U 1)) t' := fun x => by rw [b1Impl, mul_assoc, (l 1).toPArithmeticAction.inv.1, mul_one]
  refine ⟨![t, t'], ⟨⟨s1, s2, s3Impl, R.mem.1⟩, Fin.forall_fin_two.2 ⟨a2', b2Impl⟩, fun v c d => injectiveComapIdentity (R.inj _ fun σ => ?_),
    Fin.forall_fin_two.2 ⟨wEqBot_2 R a2 (l 0) a1, wEqBot_2 R' a2 (l 1) b1Impl⟩⟩, a, b⟩
  refine tr σ.symm (ρ (S σ (comapIdentity v))) (R.ran _) (comapIdentity_22 R ((iffMulVecLinApplyMulVecNeg (yMemPts R.mem.1)).1 c) σ.symm) ?_ ?_
  · rw [← a, ← matrixIdentity_297, ← comapIdentityEqMatrix, show aevalIff_2 t v = -v from d 0, comapIdentityIdentity_11, map_neg, map_neg, neg_mul]
  · rw [← ofRealIdentity_8, ← b, ← matrixIdentity_297, ← comapIdentityEqMatrix, show aevalIff_2 t' v = -v from d 1, comapIdentityIdentity_11, map_neg, map_neg, neg_mul]⟩

end PureShimura.LT.A
