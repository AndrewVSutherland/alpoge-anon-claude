import P.MixedShimuraVarieties.ThetaFormComparison.ZeroMulVecToC

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace MixedShimura.RankTransposeToCTheory
open Matrix Complex PureShimura PureShimura.L MixedShimura.S SubmoduleFinAttributeCandData
open SiegelModularVarieties (idealMvPowerSeries_2 matrixSymplecticGroup Pt SubringIsHomogeneousOneData matrixInProof_36 matrixInProof_37)
open OptimalSubvarieties (analyticAtIdentity bkImpl subringInProof_9 subalgebraInProof_3 SubringSubalgebraCondition CharZeroSymplecticGroupCondition MorGtIsSymmCondition DetMatrixCondition e3Impl matrixInProof_12)
variable {n g r k : ℕ} {D : Datum n} {μ₀ μ x y s s' : MatrixMvPolynomialCondition n ℂ} {B : SubmoduleFinAttributeCandData g} {𝔲 : OptimalSubvarieties.Sub r} (e : RankMatrixCondition D μ₀ r B 𝔲)

section
variable {q d : ℕ} (ε : Fin r → Fin q)
def scalarColumnImage : (Fin q → MatrixMvPolynomialCondition n ℂ) →ₗ[ℂ] idealMvPowerSeries_2 g → ℂ where
  toFun x i := ∑ j, matrixZModIdentity e (x (ε j)) (e3Impl g r (.inl i)) (e3Impl g r (.inr (.inr j)))
  map_add' x y := by ext; simp [Finset.sum_add_distrib]
  map_smul' t x := by ext; simp [Finset.mul_sum]
theorem scalarColumnImageEqSum {x : Fin q → MatrixMvPolynomialCondition n ℂ} {v : Fin q → subringInProof_9 g r ℂ} {S : Fin q → subalgebraInProof_3 r ℂ}
    (h : ∀ t, matrixZModIdentity e (x t) = analyticAtIdentity 0 0 (v t) (S t)) {κ : Type} (A : Matrix κ (idealMvPowerSeries_2 g) ℂ) (i : κ) :
    (A *ᵥ scalarColumnImage e ε x) i = ∑ j, (A * v (ε j)) i j := by
  simp only [scalarColumnImage, LinearMap.coe_mk, AddHom.coe_mk, h, inlIdentity_18, mulVec, dotProduct, mul_apply, Finset.mul_sum]
  exact Finset.sum_comm
theorem subgroupEquivEqFromRows (h : Function.Injective ε) : ∃ subgroupEquiv_3 : MatrixMvPolynomialCondition g ℂ →ₗ[ℂ] Fin q → MatrixMvPolynomialCondition n ℂ, ∀ b, (∀ t, subgroupEquiv_3 b t ∈ G D ℂ 1) ∧
    scalarColumnImage e ε (subgroupEquiv_3 b) = fromRows (1 : Pt g) (0 : Pt g) *ᵥ b := by
  choose v hvImpl ev using fun i : Fin g => e.col.surjOn (Set.mem_univ (Pi.single (.inl i) 1))
  refine ⟨Fintype.linearCombination ℂ fun i => Function.extend ε (fun j => ofRealIdentity_3 ℂ (v i j)) 0, fun b => ⟨fun t => ?_, ?_⟩⟩
  · rw [Fintype.linearCombination_apply, Finset.sum_apply]
    refine sum_mem fun i _ => Submodule.smul_mem _ _ ?_
    by_cases c : ∃ j, ε j = t
    · obtain ⟨j, rfl⟩ := c
      rw [h.extend_apply]; exact generalLinearGroupMembership (Rat.castHom ℂ) (hvImpl i j)
    · rw [Function.extend_apply' _ _ _ c]; exact zero_mem _
  have : ∀ i, scalarColumnImage e ε (Function.extend ε (fun j => ofRealIdentity_3 ℂ (v i j)) 0) = Pi.single (.inl i) 1 := fun i => funext fun k => by
    have := congrArg (Rat.cast : ℚ → ℂ) (congrFun (ev i) k)
    simp only [scalarColumnImage, LinearMap.coe_mk, AddHom.coe_mk, h.extend_apply, mvPolynomialIdentity_299, mvPolynomialInProof_5, map_apply]
    rw [← Rat.cast_sum, this, Pi.single_apply, Pi.single_apply]; split_ifs <;> simp
  rw [Fintype.linearCombination_apply, map_sum]
  ext (k | k) <;> simp [this, Pi.single_apply]
theorem lamEqS (M : SubringSubalgebraCondition) : ∃ lam : Pt (g + r) →ₗ[ℂ] G D ℂ 2, ∀ T (s : G D ℂ 2), lam (Y e T s) = s := by
  let constantCoeffEqAdd : Pt (g + r) →ₗ[ℂ] subalgebraInProof_3 r ℂ :=
    { toFun X := X.submatrix (Fin.natAdd g) (Fin.natAdd g), map_add' _ _ := rfl, map_smul' _ _ := rfl }
  have : ∀ s : G D ℂ 2, ∃ S, matrixZModIdentity e s = analyticAtIdentity 0 0 0 S ∧ ∀ T, constantCoeffEqAdd (Y e T s) = S := fun s => (univIdentity_2 e M s.2).imp fun S h =>
    ⟨h, fun T => Matrix.ext fun i j => by rw [← matrixIdentity_537 S T, prodSingleGt, h]; rfl⟩
  obtain ⟨l, h⟩ := (constantCoeffEqAdd ∘ₗ Y e 0 ∘ₗ (G D ℂ 2).subtype).exists_leftInverse_of_injective (LinearMap.ker_eq_bot'.2 fun s z => by
    obtain ⟨S, a, b⟩ := this s
    exact Subtype.ext (expEqX e (by rw [a, ← b 0, show constantCoeffEqAdd (Y e 0 s) = 0 from z, subringEqZero_3]) (mvPolynomialEqZero_17 e s.2)))
  refine ⟨l ∘ₗ constantCoeffEqAdd, fun T s => ?_⟩
  obtain ⟨S, -, b⟩ := this s
  rw [LinearMap.comp_apply, b, ← b 0]; exact LinearMap.congr_fun h s
abbrev rangeCast (D : Datum n) (g q d : ℕ) := (Fin q → MatrixMvPolynomialCondition d ℂ) × MatrixMvPolynomialCondition g ℂ × (Fin q → G D ℂ 2)
def nonUnitalSubalgebra (lam : Pt (g + r) →ₗ[ℂ] G D ℂ 2) (K : Matrix (Fin d) (Fin n) ℂ) (T : Pt (g + r)) : (Fin q → MatrixMvPolynomialCondition n ℂ) →ₗ[ℂ] rangeCast D g q d where
  toFun x := (renameEqCoeff q K x, fun i => ∑ j, Y e T (x (ε j)) (Fin.castAdd r i) (Fin.natAdd g j), fun t => lam (Y e T (x t)))
  map_add' x y := by ext <;> simp [Finset.sum_add_distrib]
  map_smul' t x := by ext <;> simp [Finset.mul_sum]
def RangeStepCondition_4 (C₁ : Matrix (Fin n) (Fin d) ℂ) (subgroupEquiv_3 : MatrixMvPolynomialCondition g ℂ →ₗ[ℂ] Fin q → MatrixMvPolynomialCondition n ℂ) : rangeCast D g q d →ₗ[ℂ] Fin q → MatrixMvPolynomialCondition n ℂ where
  toFun p t := C₁ *ᵥ p.1 t + (subgroupEquiv_3 p.2.1 t + p.2.2 t)
  map_add' x y := by ext; simp [mulVec_add]; ring
  map_smul' t x := by ext; simp [mulVec_smul]; ring
variable (M : SubringSubalgebraCondition) {lam : Pt (g + r) →ₗ[ℂ] G D ℂ 2} (hl : ∀ T (s : G D ℂ 2), lam (Y e T s) = s)
include M hl
theorem linearMapEqMvPolynomial {subgroupEquiv_3 : MatrixMvPolynomialCondition g ℂ →ₗ[ℂ] Fin q → MatrixMvPolynomialCondition n ℂ} (hm : ∀ b, (∀ t, subgroupEquiv_3 b t ∈ G D ℂ 1) ∧
      scalarColumnImage e ε (subgroupEquiv_3 b) = fromRows (1 : Pt g) (0 : Pt g) *ᵥ b) (K : Matrix (Fin d) (Fin B.D.n) ℂ) (C₁ : Matrix (Fin n) (Fin d) ℂ)
    (T : Pt (g + r)) {Γ : FlipCondition n ℂ} {δ : FlipCondition B.D.n ℂ} {γ : matrixSymplecticGroup g ℂ} {b₀ : subringInProof_9 g r ℂ} (ha : mvPolynomialInProof_5 ℂ e.α * Γ = δ * mvPolynomialInProof_5 ℂ e.α)
    (hr : ∀ x v S, matrixZModIdentity e x = analyticAtIdentity 0 0 v S → matrixZModIdentity e (Γ *ᵥ x) = analyticAtIdentity 0 0 (γ * v) (S + bkImpl b₀ (γ * v))) :
    LinearMap.det (nonUnitalSubalgebra e ε lam (K * mvPolynomialInProof_5 ℂ e.α) T ∘ₗ renameEqCoeff q Γ ∘ₗ RangeStepCondition_4 C₁ subgroupEquiv_3) =
      (K * δ * (mvPolynomialInProof_5 ℂ e.α * C₁)).det ^ q * (matrixInProof_36 (OptimalSubvarieties.rankLeMinpoly T) * γ * fromRows (1 : Pt g) (0 : Pt g)).det := by
  rw [linearMapIdentity_8 _ (renameEqCoeff q (K * δ * (mvPolynomialInProof_5 ℂ e.α * C₁))), linearMapEqDet, linearMapIdentity_8 _ (toLin' (matrixInProof_36 (OptimalSubvarieties.rankLeMinpoly T) * γ * fromRows (1 : Pt g) (0 : Pt g))),
    LinearMap.det_toLin', (LinearMap.ext fun c => funext fun t => ?_ : LinearMap.snd ℂ (MatrixMvPolynomialCondition g ℂ) _ ∘ₗ _ = LinearMap.id),
    LinearMap.det_id, mul_one]
  · change lam (Y e T (Γ *ᵥ (C₁ *ᵥ 0 + (subgroupEquiv_3 0 t + c t)))) = c t
    obtain ⟨S, h⟩ := univIdentity_2 e M (c t).2
    rw [mulVec_zero, map_zero, Pi.zero_apply, zero_add, zero_add, prodSingleGt, hr _ _ _ h, ← hl T (c t), prodSingleGt, h]
    simp [bkImpl]
  · refine fun b c => funext fun i => ?_
    change ∑ j, Y e T (Γ *ᵥ (C₁ *ᵥ 0 + (subgroupEquiv_3 b (ε j) + c (ε j)))) _ _ = (_ *ᵥ b) i
    choose v S hvImpl using fun t => cartanMatrixIdentity e M ((hm b).1 t)
    choose S' hS using fun t => univIdentity_2 e M (c t).2
    rw [← mulVec_mulVec, ← (hm b).2, scalarColumnImageEqSum e ε hvImpl]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mulVec_zero, zero_add, prodSingleGt, hr _ (v (ε j)) (S (ε j) + S' (ε j)) (by rw [map_add, hvImpl, hS, addIdentity_262 _ _ _ _ M]; simp), matrixIdentity_440,
      Matrix.mul_assoc]
  · refine fun x y => funext fun t => ?_
    change (K * mvPolynomialInProof_5 ℂ e.α) *ᵥ Γ *ᵥ (C₁ *ᵥ x t + (subgroupEquiv_3 y.1 t + y.2 t)) = _ *ᵥ x t
    rw [mulVec_mulVec, Matrix.mul_assoc, ha]
    simp only [← mulVec_mulVec, mulVec_add, mvPolynomialEqZero_17 e ((hm _).1 _), mvPolynomialEqZero_17 e (y.2 t).2, mulVec_zero, add_zero]
theorem lamIff_2 (NumberFieldValuationCondition : DetMatrixCondition) (l1 : SiegelModularVarieties.coefficientNormImpl) (hc : Lie.PtsBijOnCondition) (auImpl : SubfieldCountableCondition) (h₀ : μ₀ ∈ pts D) (hs : ∀ t, (∃ j, ε j = t) ∨ IsEmpty (Fin r))
    {F : FrameMatrix D μ₀} (f : IsFrame D μ₀ μ F) {repEqZero : PureShimura.FrameMatrix B.D.L B.D.y₀} (f' : PureShimura.IsFrame B.D.L B.D.y₀ (e.σ μ).2 repEqZero) (x : Fin q → MatrixMvPolynomialCondition n ℂ) :
    nonUnitalSubalgebra e ε lam ((of repEqZero)ᵀ * isKillingDistinct B.D.L ℂ * mvPolynomialInProof_5 ℂ e.α) (e.σ μ).1 x = 0 ↔ renameEqCoeff q (of F)ᵀ x = 0 := by
  have h := f.1
  have z0 : ∀ z : Fin q → MatrixMvPolynomialCondition n ℂ, nonUnitalSubalgebra e ε lam ((of repEqZero)ᵀ * isKillingDistinct B.D.L ℂ * mvPolynomialInProof_5 ℂ e.α) (e.σ μ).1 (fun t => (ad D.L ℂ μ + 1) *ᵥ z t) = 0 :=
    fun z => by
      simp only [nonUnitalSubalgebra, LinearMap.coe_mk, AddHom.coe_mk, addEqZero_8 e NumberFieldValuationCondition h, map_zero]
      exact Prod.mk_eq_zero.2 ⟨funext fun t => by rw [matrixLinearMapEq, mulVec_mulVec, mvPolynomialEqZero_29 e h f', zero_mulVec]; rfl,
        Prod.mk_eq_zero.2 ⟨funext fun i => by simp, rfl⟩⟩
  refine ⟨fun N => funext fun t => (addIff_15 (x := x t) auImpl h₀ f).2 ?_, fun N => ?_⟩
  swap
  · choose z a using fun t => (addIff_15 (x := x t) auImpl h₀ f).1 (congrFun N t)
    exact (congrArg _ (funext a).symm).trans (z0 z)
  choose x' z a b using fun t => split e NumberFieldValuationCondition h (x t)
  rw [show x = x' + fun t => (ad D.L ℂ μ + 1) *ᵥ z t from funext b, map_add, z0, add_zero] at N
  suffices x' t = 0 from ⟨z t, by rw [b t, this, zero_add]⟩
  have p : ∀ t, x' t = colIdentityMemValuationSubring D ℂ *ᵥ x' t + BinaryPolynomialImpl D ℂ *ᵥ x' t := fun t => by
    conv_lhs => rw [← mulEqSubring (D := D) (x' t), valuationBound_7 e (a t) (mvPolynomialEqZero_35 e h f' hc (a t) (congrFun (congrArg Prod.fst N) t)), zero_add]
  choose v S hvImpl using fun t => cartanMatrixIdentity e M (matrixEqOne_4 (x' t))
  choose S' hS using fun t => univIdentity_2 e M (prodEqMul (x' t))
  have hx : ∀ t, matrixZModIdentity e (x' t) = analyticAtIdentity 0 0 (v t) (S t + S' t) := fun t => by rw [p t, map_add, hvImpl, hS, addIdentity_262 _ _ _ _ M]; simp
  have comapIffValuation : ∀ t, matrixInProof_12 (SiegelModularVarieties.ofRealIdentity (OptimalSubvarieties.rankLeMinpoly (e.σ μ).1)) * v t = -I • v t := fun t => Matrix.ext fun i j => by
    have := mulIdentity_238 e h (x' t)
    rw [(NumberFieldValuationCondition g r _ (mvPolynomialEqComapIdentity e h).1).2.2.1, a, map_neg, hx, ((M g r).1 ℂ _ _ 0 _ _ _ _ _ _).2.2.2.2 (matrixInProof_471 e l1 h) spanIdentity_13] at this
    replace this := congrFun (congrFun this (e3Impl g r (.inl i))) (e3Impl g r (.inr (.inr j)))
    rw [inlIdentity_18, Matrix.smul_apply, Matrix.neg_apply, inlIdentity_18] at this
    simp at this ⊢
    linear_combination this
  have c0 : scalarColumnImage e ε (fun t => colIdentityMemValuationSubring D ℂ *ᵥ x' t) = 0 := by
    refine connectedComponentInMembership (X := matrixInProof_12 (SiegelModularVarieties.ofRealIdentity (OptimalSubvarieties.rankLeMinpoly (e.σ μ).1))) (T := OptimalSubvarieties.rankLeMinpoly (e.σ μ).1) ((((l1 g).1 _ (mvPolynomialEqComapIdentity e h).1.2).2.2.2.2 _).2 rfl)
      (funext fun i => ?_) (funext fun i => ?_)
    · rw [scalarColumnImageEqSum e ε hvImpl, ← one_mulVec (scalarColumnImage _ _ _), Pi.smul_apply, scalarColumnImageEqSum e ε hvImpl]
      simp [comapIffValuation, Finset.mul_sum]
    · rw [scalarColumnImageEqSum e ε hvImpl]
      exact Eq.trans (Finset.sum_congr rfl fun j _ => by rw [prodSingleGt, hx, matrixIdentity_440]) (congrFun (congrArg (·.2.1) N) i)
  have p1 : colIdentityMemValuationSubring D ℂ *ᵥ x' t = 0 := by
    obtain ⟨j, rfl⟩ | c := hs t
    · have o := e.col.injOn
      refine xEqZero_5 fun φ => congrFun (@o (fun j => φ ∘ (colIdentityMemValuationSubring D ℂ *ᵥ x' (ε j)))
        (fun j => by beta_reduce; rw [← mvPolynomialIdentity_71, castHomIdentity_2]; exact matrixEqOne_4 _) 0 (fun _ => zero_mem (G D ℚ 1)) (funext fun i => ?_)) j
      have := congrArg φ (congrFun c0 i)
      simp only [← convRhsPiEqSumUnivEq_2, map_apply, ← map_sum]
      simpa [scalarColumnImage] using this
    · exact expEqX e (by rw [hvImpl, show v t = 0 from Matrix.ext fun _ j => isEmptyElim j,
        show S t = 0 from  Matrix.ext fun _ j => isEmptyElim j, subringEqZero_3]) (mvPolynomialEqZero_17 e (matrixEqOne_4 _))
  exact congrArg Subtype.val ((hl _ ⟨x' t, by rw [p t, p1, zero_add]; exact prodEqMul _⟩).symm.trans (congrFun (congrArg (·.2.2) N) t))
end
theorem isAlgebraicIff {a b : Type} (A : Matrix a b ℤ) : mvPolynomialInProof_5 ℂ (A.map Int.cast) = A.map Int.cast := Matrix.ext fun _ _ => Rat.cast_intCast _
theorem subIsSymmEq (τ : Pt g) (v : subringInProof_9 g r ℝ) (s : Pt r) : OptimalSubvarieties.rankLeMinpoly (OptimalSubvarieties.mvPolynomialEqAeval τ v s) = τ := by ext; simp [OptimalSubvarieties.rankLeMinpoly, OptimalSubvarieties.mvPolynomialEqAeval]
theorem comapIdentityEqIdealIdentity {m : ℕ} (δ : memPts m) (y : MatrixMvPolynomialCondition m ℝ) : comapIdentity (arithmeticAction δ y) = idealIdentity ℂ δ *ᵥ comapIdentity y :=
  (comapIdentityEqOfReal _ _).trans (congrArg (· *ᵥ comapIdentity y) (Matrix.ext fun _ _ => ofReal_intCast _))
theorem matrixEqExp (M2 : CharZeroSymplecticGroupCondition) (M3Impl : MorGtIsSymmCondition) (NumberFieldValuationCondition : DetMatrixCondition) (l2Impl : SiegelModularVarieties.TendstoFilterCondition) {γ : memPts n} {β : SiegelModularVarieties.submoduleAddSubmonoid (g + r)} {δ : memPts B.D.n} (matrixInProof : OptimalSubvarieties.baseVarInProof β)
    (hδ : PureShimura.ArithmeticActionCondition_2 B.D.L B.D.y₀ δ) (ha : e.α * idealIdentity ℚ γ = idealIdentity ℚ δ * e.α)
    (hr : ∀ x, e.ρ (idealIdentity ℚ γ *ᵥ x) * SiegelModularVarieties.derivationInProof β.1 = SiegelModularVarieties.derivationInProof β.1 * e.ρ x) (h : μ ∈ hermitianDomain D μ₀) :
    e.σ (idealIdentity ℂ γ *ᵥ μ) = valuationStrictBound β δ (e.σ μ) ∧ mvPolynomialInProof_5 ℂ e.α * idealIdentity ℂ γ = idealIdentity ℂ δ * mvPolynomialInProof_5 ℂ e.α ∧ ∃ (γ₀ : matrixSymplecticGroup g ℂ) (b₀ : subringInProof_9 g r ℂ),
      (∀ x v S, matrixZModIdentity e x = analyticAtIdentity 0 0 v S → matrixZModIdentity e (idealIdentity ℂ γ *ᵥ x) = analyticAtIdentity 0 0 (γ₀ * v) (S + bkImpl b₀ (γ₀ * v))) ∧
      (matrixInProof_36 (OptimalSubvarieties.rankLeMinpoly (SiegelModularVarieties.arithmeticActionImpl β.1 (e.σ μ).1)) * γ₀ * fromRows (1 : Pt g) (0 : Pt g)).det * (SiegelModularVarieties.den β.1 (e.σ μ).1).det = 1 := by
  replace ha : mvPolynomialInProof_5 ℂ e.α * idealIdentity ℂ γ = idealIdentity ℂ δ * mvPolynomialInProof_5 ℂ e.α := by rw [idealIdentity, idealIdentity, ← isAlgebraicIff, ← isAlgebraicIff δ.1, ← mvPolynomialIdentity_15, ← mvPolynomialIdentity_15]; exact congrArg _ ha
  replace hr : ∀ x, matrixZModIdentity e (idealIdentity ℂ γ *ᵥ x) * β.1.map Int.cast = β.1.map Int.cast * matrixZModIdentity e x := fun x => mEqN fun φ => by
    rw [idealIdentity, ← isAlgebraicIff, ← isAlgebraicIff β.1, algebraMapEqMul_3, algebraMapEqMul_2, convRhsPiEqSumUnivEq_2, convRhsPiEqSumUnivEq_2, castHomIdentity_2]; exact hr _
  obtain ⟨valuationBound, my, -, dualNumberModel⟩ := mvPolynomialEqComapIdentity e h
  obtain ⟨natDegreeEqEval, γ₀, -, -, pu, -⟩ := (M2 g r).2.2.1 β matrixInProof
  have u := SymplecticGroup.symplectic_det (symplecticGroupMembership_14 β)
  obtain ⟨m1, prodEqMul, -⟩ := (NumberFieldValuationCondition g r _ valuationBound).2.2.2 _ natDegreeEqEval
  rw [← (l2Impl _).1] at m1 prodEqMul
  refine ⟨((e.pt _ (valuationStrictBound β δ (e.σ μ))).2 ⟨⟨m1, hδ.2.subset ⟨_, my, rfl⟩⟩, ?_, prodEqMul.trans ?_⟩).2.symm, ha, ?_⟩
  · change comapIdentity (arithmeticAction δ _) = I • mvPolynomialInProof_5 ℂ e.α *ᵥ _
    rw [comapIdentityEqIdealIdentity, ((e.pt μ _).1 ⟨h, rfl⟩).2.1, mulVec_smul, mulVec_mulVec, mulVec_mulVec, ha]; rfl
  · rw [show OptimalSubvarieties.toC (SiegelModularVarieties.derivationInProof β.1) = _ from isAlgebraicIff β.1, dualNumberModel, mul_smul_comm, ← hr, smul_mul_assoc, mul_nonsing_inv_cancel_right _ _ u]; rfl
  obtain ⟨γ', s', b, c, -, eg⟩ := (((M2 g r).1 ℂ).1 _).1 ⟨symplecticGroupMembership_14 β, fun j => funext fun i => by
    have := congrFun (matrixInProof j) i
    simp [OptimalSubvarieties.low, Pi.single_apply] at this ⊢
    rw [this]; split_ifs <;> simp⟩
  obtain ⟨p1, -, p2⟩ := ((M2 g r).1 ℂ).2.2 γ' s' b c
  obtain ⟨hAaInProof, sq, mulSumProdUnivTwo, isAdicCompleteIdeal, subIsSymm, eq⟩ := (((M2 g r).1 ℚ).1 _).1 natDegreeEqEval
  obtain rfl : SiegelModularVarieties.derivationInProof γ₀.1 = hAaInProof := by rw [← (((M2 g r).1 ℚ).2.2 hAaInProof sq mulSumProdUnivTwo isAdicCompleteIdeal).1, ← eq, pu]; rfl
  obtain rfl : γ₀.1.map Int.cast = γ' := by rw [← p1, ← eg, pu]; rfl
  have ta : OptimalSubvarieties.rankLeMinpoly (SiegelModularVarieties.arithmeticActionImpl β.1 (e.σ μ).1) = SiegelModularVarieties.arithmeticActionImpl γ₀.1 (OptimalSubvarieties.rankLeMinpoly (e.σ μ).1) := by
    conv_lhs => rw [(l2Impl _).1, eq, ← ((M3Impl g r).1 _ valuationBound).1,
      ((M3Impl g r).2.1 (OptimalSubvarieties.rankLeMinpoly _) valuationBound.2 _ _ ((M3Impl g r).1 _ valuationBound).2.1).2.2.2.2 _ sq mulSumProdUnivTwo isAdicCompleteIdeal subIsSymm, subIsSymmEq, ← (l2Impl _).1]
  refine ⟨γ₀.1.map Int.cast, b, fun x v S k => ((isUnit_iff_isUnit_det _).2 u).mul_right_cancel ?_, ?_⟩
  · rw [hr, k, eg, p2 0 0 v S spanIdentity_13]; simp [bkImpl]
  · rw [(M3Impl g r).2.2.1 β matrixInProof, ← pu, ta]
    exact fromRowsEqOne γ₀ (((l2Impl g).2.1 γ₀).2 _ valuationBound.2).1 valuationBound.2.1 (ta ▸ m1.2.1)
def polynomialMvPolynomial_3 {a b : Type} (s : MvPolynomial (a × b) ℂ) (F : Matrix a b ℂ) : ℂ := s.eval fun p => F p.1 p.2
theorem idealIdentityIdentity_6 (M1Impl : SubringSubalgebraCondition) (M2 : CharZeroSymplecticGroupCondition) (M3Impl : MorGtIsSymmCondition) (NumberFieldValuationCondition : DetMatrixCondition) (l1 : SiegelModularVarieties.coefficientNormImpl) (l2Impl : SiegelModularVarieties.TendstoFilterCondition) (hc : Lie.PtsBijOnCondition) (existsIdealSpan : mvPolynomialInProof_2.SubringAddSubgroupCondition) (auImpl : SubfieldCountableCondition)
    (h₀ : μ₀ ∈ pts D) : ∃ (q : ℕ) (s : MvPolynomial (Fin n × Fin (complexDimension D μ₀)) ℂ), 0 < q ∧
      (∀ (F : Matrix (Fin n) _ ℂ) (u : FlipCondition (complexDimension D μ₀) ℂ), polynomialMvPolynomial_3 s (F * u) = u.det ^ q * polynomialMvPolynomial_3 s F) ∧ ∀ μ F, IsFrame D μ₀ μ F → polynomialMvPolynomial_3 s (of F) ≠ 0 ∧
        ∀ (γ : memPts n) (β : SiegelModularVarieties.submoduleAddSubmonoid (g + r)) (δ : memPts B.D.n), OptimalSubvarieties.baseVarInProof β → PureShimura.ArithmeticActionCondition_2 B.D.L B.D.y₀ δ → e.α * idealIdentity ℚ γ = idealIdentity ℚ δ * e.α →
          (∀ x, e.ρ (idealIdentity ℚ γ *ᵥ x) * SiegelModularVarieties.derivationInProof β.1 = SiegelModularVarieties.derivationInProof β.1 * e.ρ x) → ∀ μ' ∈ hermitianDomain D μ₀, μ = idealIdentity ℂ γ *ᵥ μ' →
            e.σ μ = valuationStrictBound β δ (e.σ μ') ∧ polynomialMvPolynomial_3 s ((idealIdentity ℂ γ)ᵀ * of F) * (SiegelModularVarieties.den β.1 (e.σ μ').1).det *
              B.D.castGt (idealIdentity ℂ δ) (e.σ μ').2 ^ q = polynomialMvPolynomial_3 s (of F) := by
  obtain ⟨q, ε, q0, hε, hs⟩ : ∃ (q : ℕ) (ε : Fin r → Fin q), 0 < q ∧ Function.Injective ε ∧ ∀ t, (∃ j, ε j = t) ∨ IsEmpty (Fin r) := by
    cases r with
    | zero => exact ⟨1, isEmptyElim, one_pos, fun j => isEmptyElim j, fun _ => .inr inferInstance⟩
    | succ r => exact ⟨_, id, r.succ_pos, fun _ _ => id, fun t => .inl ⟨t, rfl⟩⟩
  obtain ⟨B₀, _, d, _, -, -, ⟨C, hC⟩, fr⟩ := existsIdealSpan B.D
  replace hC : ∀ F : Matrix _ _ ℂ, d F = (C * F).det := hC
  obtain ⟨β, hβ⟩ := mvPolynomialEqOne_7 e
  obtain ⟨subgroupEquiv_3, hm⟩ := subgroupEquivEqFromRows e ε hε
  obtain ⟨lam, hl⟩ := lamEqS e M1Impl
  have top : ∀ (F : Matrix (Fin B.D.n) (Fin (PureShimura.complexDimension B.D.L B.D.y₀)) ℂ) (δ δ' : FlipCondition B.D.n ℂ), δᵀ * isKillingDistinct B.D.L ℂ * δ = isKillingDistinct B.D.L ℂ → δ * δ' = 1 →
      (Fᵀ * isKillingDistinct B.D.L ℂ * δ * (mvPolynomialInProof_5 ℂ e.α * (β * ((isKillingDistinct B.D.L ℂ)⁻¹ * Cᵀ)))).det = (C * (δ' * F)).det := fun F δ δ' a b => by
    have : isKillingDistinct B.D.L ℂ * δ = δ'ᵀ * isKillingDistinct B.D.L ℂ := by
      conv_rhs => rw [← a, ← mul_assoc, ← mul_assoc, ← transpose_mul, b, transpose_one, one_mul]
    rw [← Matrix.mul_assoc (mvPolynomialInProof_5 ℂ e.α), hβ, Matrix.one_mul, Matrix.mul_assoc Fᵀ, this, ← Matrix.mul_assoc Fᵀ, Matrix.mul_assoc,
      mul_nonsing_inv_cancel_left _ _ (detNeZero B.D.mem).isUnit, ← transpose_mul, ← transpose_mul, det_transpose]
  have d1 : ∀ y ∈ B.D.X, (C * mvPolynomialInProof_2.starIdentity_3 B.D B₀ y).det = 1 := fun y m => by
    obtain ⟨-, u, a, b, c⟩ := (fr y m).2.2.2.2.2 _ (fr y m).1
    replace b : mvPolynomialInProof_2.starIdentity_3 B.D B₀ y = mvPolynomialInProof_2.starIdentity_3 B.D B₀ y * u := b
    rw [hC] at c
    have := c
    rw [congrArg (C * ·) b, ← Matrix.mul_assoc, det_mul] at this
    exact mul_right_cancel₀ a (this.trans (one_mul _).symm)
  have d0 : ∀ μ ∈ hermitianDomain D μ₀, LinearMap.det (nonUnitalSubalgebra e ε lam ((mvPolynomialInProof_2.starIdentity_3 B.D B₀ (e.σ μ).2)ᵀ * isKillingDistinct B.D.L ℂ * mvPolynomialInProof_5 ℂ e.α) (e.σ μ).1 ∘ₗ
      RangeStepCondition_4 (β * ((isKillingDistinct B.D.L ℂ)⁻¹ * Cᵀ)) subgroupEquiv_3) = 1 := fun μ h => by
    rw [← LinearMap.id_comp (RangeStepCondition_4 _ _), show LinearMap.id = renameEqCoeff q (1 : FlipCondition n ℂ) from
      LinearMap.ext fun _ => funext fun _ => (one_mulVec _).symm, linearMapEqMvPolynomial e ε M1Impl hl hm _ _ _ (δ := 1) (γ := 1) (b₀ := 0) (by simp)
      (fun x v S k => by simp [k, bkImpl]), top _ 1 1 (by simp) (one_mul _), Matrix.one_mul, d1 _ (mvPolynomialEqComapIdentity e h).2.1, matrixInProof_36]
    simp [fromCols_mul_fromRows]
  have A := fun μ F (f : IsFrame D μ₀ μ F) => linearMapIdentity_13 (renameEqCoeff q (of F)ᵀ) _ _ (fun p =>
    (matrixZModEqOne (((rank_transpose _).trans f.2.2).trans (Fintype.card_fin _).symm)).elim fun R a =>
      ⟨renameEqCoeff q R p, funext fun t => by rw [matrixLinearMapEq, matrixLinearMapEq, mulVec_mulVec, a, one_mulVec]⟩)
    (lamIff_2 e ε M1Impl hl NumberFieldValuationCondition l1 hc auImpl h₀ hs f (fr _ (mvPolynomialEqComapIdentity e f.1).2.1).1) ((d0 μ f.1).trans_ne one_ne_zero)
  by_cases ex : Nonempty ((Fin q → MatrixMvPolynomialCondition (complexDimension D μ₀) ℂ) ≃ₗ[ℂ] rangeCast D g q (PureShimura.complexDimension B.D.L B.D.y₀))
  swap
  · exact ⟨q, 0, q0, fun _ _ => by simp [polynomialMvPolynomial_3], fun μ F f => (ex (A μ F f).1).elim⟩
  obtain ⟨κ⟩ := ex
  obtain ⟨s, ev⟩ := mNePolynomial (κ := Fin n × Fin (complexDimension D μ₀))
    { toFun c := renameEqCoeff q (of fun i j => c (i, j))ᵀ ∘ₗ RangeStepCondition_4 (β * ((isKillingDistinct B.D.L ℂ)⁻¹ * Cᵀ)) subgroupEquiv_3 ∘ₗ κ.toLinearMap
      map_add' a b := LinearMap.ext fun _ => funext fun _ => add_mulVec (of fun i j => a (i, j))ᵀ (of fun i j => b (i, j))ᵀ _
      map_smul' t a := LinearMap.ext fun _ => funext fun _ => smul_mulVec t (of fun i j => a (i, j))ᵀ _ }
  replace ev : ∀ F, polynomialMvPolynomial_3 s F = LinearMap.det (renameEqCoeff q Fᵀ ∘ₗ RangeStepCondition_4 (β * ((isKillingDistinct B.D.L ℂ)⁻¹ * Cᵀ)) subgroupEquiv_3 ∘ₗ κ.toLinearMap) := fun _ => ev _
  refine ⟨q, s, q0, fun F u => by
    rw [ev, ev, transpose_mul, mulEqLinearMap, LinearMap.comp_assoc, LinearMap.det_comp, linearMapEqDet, det_transpose], fun μ F f => ?_⟩
  obtain ⟨c, k⟩ := (A μ F f).2 κ
  have h1 : 1 = c * polynomialMvPolynomial_3 s (of F) := ((d0 μ f.1).symm.trans (k LinearMap.id)).trans (by rw [ev]; rfl)
  refine ⟨fun z => by simp [z] at h1, ?_⟩
  rintro γ β' δ matrixInProof hδ ha hr μ' h' rfl
  obtain ⟨finsuppAntidiagIffDegree, ha, γ₀, b₀, hr, h4⟩ := matrixEqExp e M2 M3Impl NumberFieldValuationCondition l2Impl matrixInProof hδ ha hr h'
  have h2 := (linearMapEqMvPolynomial e ε M1Impl hl hm _ _ _ ha hr).symm.trans (k (renameEqCoeff q (idealIdentity ℂ γ)))
  rw [← LinearMap.comp_assoc, ← mulEqLinearMap, ← transpose_transpose (idealIdentity ℂ γ), ← transpose_mul, ← ev, transpose_transpose,
    top _ _ _ (idealIdentityIdentity_4 hδ) (idealIdentityIdentity δ).1, finsuppAntidiagIffDegree] at h2
  have my := (mvPolynomialEqComapIdentity e h').2.1
  have hMeasurableIdentity : arithmeticAction δ (e.σ μ').2 ∈ B.D.X := hδ.2.subset ⟨_, my, rfl⟩
  obtain ⟨-, u, -, b, du⟩ := (fr _ hMeasurableIdentity).2.2.2.2.2 (idealIdentity ℂ δ * mvPolynomialInProof_2.starIdentity_3 B.D B₀ (e.σ μ').2 :) ⟨hMeasurableIdentity, by
    change (ad B.D.L ℝ (arithmeticAction δ (e.σ μ').2)).map ofReal * (idealIdentity ℂ δ * mvPolynomialInProof_2.starIdentity_3 B.D B₀ (e.σ μ').2) = I • (idealIdentity ℂ δ * mvPolynomialInProof_2.starIdentity_3 B.D B₀ (e.σ μ').2)
    rw [← comapIdentityEqOfRealHom, comapIdentityEqIdealIdentity, ← Matrix.mul_assoc, ← idealIdentityIdentity_3 hδ, Matrix.mul_assoc, comapIdentityEqOfRealHom, ← Matrix.mul_smul]
    exact congrArg _ (fr _ my).1.2.1,
    (rank_mul_eq_right_of_isUnit_det _ _ (isUnit_det_of_right_inverse (idealIdentityIdentity δ).1)).trans (fr _ my).1.2.2⟩
  replace b : idealIdentity ℂ δ * mvPolynomialInProof_2.starIdentity_3 B.D B₀ (e.σ μ').2 = mvPolynomialInProof_2.starIdentity_3 B.D B₀ (arithmeticAction δ (e.σ μ').2) * u := b
  have h3 : (C * (idealIdentity ℂ δ⁻¹ * mvPolynomialInProof_2.starIdentity_3 B.D B₀ (arithmeticAction δ (e.σ μ').2))).det * B.D.castGt (idealIdentity ℂ δ) (e.σ μ').2 = 1 := by
    rw [← (fr _ my).2.2.2.2.1, du, ← det_mul, Matrix.mul_assoc, Matrix.mul_assoc, ← b, ← Matrix.mul_assoc (idealIdentity ℂ δ⁻¹), (idealIdentityIdentity δ).2,
      Matrix.one_mul, d1 _ my]
  have fin : ∀ s s' c X j m t : ℂ, 1 = c * s → X ^ q * m = c * s' → X * j = 1 → m * t = 1 → s' * t * j ^ q = s :=
    fun s s' c X j m t h1 h2 h3 h4 => by
      have : X ^ q * j ^ q = 1 := by rw [← mul_pow, h3, one_pow]
      linear_combination s' * t * j ^ q * h1 - s * t * j ^ q * h2 + s * m * t * this + s * h4
  exact ⟨finsuppAntidiagIffDegree, fin _ _ _ _ _ _ _ h1 h2 h3 h4⟩
end MixedShimura.RankTransposeToCTheory
