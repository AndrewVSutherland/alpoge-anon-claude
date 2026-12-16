import P.MixedShimuraVarieties.MixedShimuraData.BijOnConnectedComponentIn
import P.PureShimuraVarieties.ShimuraDatumOperations.Coord
import P.PureShimuraVarieties.GeneralPosition.GeneralPosition

set_option autoImplicit false
noncomputable section
namespace MixedShimura.mvPolynomialInProof_2
open Matrix Complex PureShimura PureShimura.L Set
open SubdomainZilberPink.DiffContDiffOnDifferentiableOnData (closedIffMvPolynomial UniformlyEncardCondition)
open SiegelModularVarieties.F (inrBound)

variable {n : ℕ} {D : Datum n} {μ₀ μ s : MatrixMvPolynomialCondition n ℂ} {Γ Λ : Subgroup (memPts n)} {γ : memPts n} {W : Set (MatrixMvPolynomialCondition n ℂ)} {U : CoeffConstantZeroCondition n}
section
variable {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) {L : LieLattice n} {g : FlipCondition n R}
theorem algebraMapIdentity_2 (x : MatrixMvPolynomialCondition n R) : (ad L R x).map φ = ad L S (φ ∘ x) := by ext; simp [ad, Matrix.sum_apply]
theorem ringHomMapMulVecEq (g : FlipCondition n R) (x : MatrixMvPolynomialCondition n R) : φ ∘ (g *ᵥ x) = g.map φ *ᵥ (φ ∘ x) := funext fun i => RingHom.map_mulVec φ g x i
theorem matrixSumApply_2 (i : Function.Injective φ) (h : MvPolynomialIsHomogeneousCondition L (g.map φ)) : MvPolynomialIsHomogeneousCondition L g := fun x => Matrix.map_injective i (by
  simp only [Matrix.map_mul, algebraMapIdentity_2, ringHomMapMulVecEq]; exact h _)
theorem basisFunMatrix (h : MvPolynomialIsHomogeneousCondition L g) : MvPolynomialIsHomogeneousCondition L (g.map φ) := LinearMap.congr_fun (f := LinearMap.mulLeft S (g.map φ) ∘ₗ matrixInProof_14 L S)
    (g := LinearMap.mulRight S (g.map φ) ∘ₗ matrixInProof_14 L S ∘ₗ toLin' (g.map φ)) ((Pi.basisFun S _).ext fun i => by
  have := congrArg (·.map φ) (h (Pi.single i 1))
  simp only [Matrix.map_mul, algebraMapIdentity_2, ringHomMapMulVecEq] at this
  rwa [show φ ∘ Pi.single i 1 = Pi.basisFun S _ i by ext j; simp [Pi.single_apply]] at this)
end
variable (D μ₀ γ) in
abbrev valuationSubringArithmeticAction : Prop := ArithmeticActionCondition_2 D μ₀ (idealIdentity ℝ γ)
def ac (γ : memPts n) (μ : MatrixMvPolynomialCondition n ℂ) : MatrixMvPolynomialCondition n ℂ := idealIdentity ℂ γ *ᵥ μ
theorem idealIdentityIdentity_8 (γ : memPts n) : (idealIdentity ℝ γ).map ofReal = idealIdentity ℂ γ := Matrix.ext fun _ _ => ofReal_intCast _
theorem mulIdentity_233 (γ δ : memPts n) (μ) : ac (γ * δ) μ = ac γ (ac δ μ) := by rw [ac, idealIdentityIdentity_2, ← mulVec_mulVec]; rfl
theorem continuousIdentity_3 (μ : MatrixMvPolynomialCondition n ℂ) : ac 1 μ = μ := by rw [ac, idealIdentityEqOne, one_mulVec]
theorem mulIdentityInvMulCancelEq (γ : memPts n) (μ) : ac γ⁻¹ (ac γ μ) = μ := by rw [← mulIdentity_233, inv_mul_cancel, continuousIdentity_3]
theorem comapIdentityIdentity_18 (x y : MatrixMvPolynomialCondition n ℚ) : ad D.L ℂ (ofRealIdentity_3 ℂ x) *ᵥ ofRealIdentity_3 ℂ y = ofRealIdentity_3 ℂ (ad D.L ℚ x *ᵥ y) :=
  ((ringHomMapMulVecEq (Rat.castHom ℂ) _ y).trans (congrArg (· *ᵥ _) (algebraMapIdentity_2 _ x))).symm
theorem ofRealEqIdealIdentity (x : MatrixMvPolynomialCondition n ℚ) : idealIdentity ℂ γ *ᵥ ofRealIdentity_3 ℂ x = ofRealIdentity_3 ℂ (idealIdentity ℚ γ *ᵥ x) :=
  ((ringHomMapMulVecEq (Rat.castHom ℂ) _ x).trans (congrArg (· *ᵥ _) (Matrix.ext fun _ _ => Rat.cast_intCast _))).symm
theorem sMembership_4 (u : s ∈ OptimalSubvarieties.submoduleInProof_88 ℂ (D.u : Set (MatrixMvPolynomialCondition n ℚ))) : s ∈ grImpl D.L D.w ℂ 2 :=
  ((Submodule.span_le (p := LinearMap.eqLocus (toLin' (ad D.L ℂ (ofRealIdentity_3 ℂ D.w))) (((2 : ℕ) : ℂ) • LinearMap.id))).2 (by
    rintro _ ⟨x, m, rfl⟩
    exact (comapIdentityIdentity_18 D.w x).trans ((congrArg (ofRealIdentity_3 ℂ) (D.low m)).trans (funext fun i => by simp [ofRealIdentity_3]))) u :)
namespace valuationSubringArithmeticAction
variable (h : valuationSubringArithmeticAction D μ₀ γ)
include h
theorem mvPolynomialIsHomogeneous_2 (R : Type) [CommRing R] : MvPolynomialIsHomogeneousCondition D.L (idealIdentity R γ) := basisFunMatrix (Int.castRingHom R) (matrixSumApply_2 (Int.castRingHom ℝ) Int.cast_injective h.2.1)
theorem evalDistinct : ac γ '' hermitianDomain D μ₀ = hermitianDomain D μ₀ := by have := h.2.2.2; rwa [idealIdentityIdentity_8] at this
theorem zModIff (u : μ ∈ hermitianDomain D μ₀) : ac γ μ ∈ hermitianDomain D μ₀ := h.evalDistinct.le ⟨μ, u, rfl⟩
theorem mem' (u : μ ∈ hermitianDomain D μ₀) : ac γ⁻¹ μ ∈ hermitianDomain D μ₀ := by obtain ⟨x, v, rfl⟩ := h.evalDistinct.ge u; rwa [mulIdentityInvMulCancelEq]
theorem aevalEqU (u : s ∈ grImpl D.L D.w ℂ 2) : idealIdentity ℂ γ *ᵥ s = s := by
  have p : ∀ (φ : ℂ →ₗ[ℝ] ℝ) (A : FlipCondition n ℝ), φ ∘ (A.map ofReal *ᵥ s) = A *ᵥ (φ ∘ s) := fun φ A => funext fun i => by
    simp only [Function.comp, mulVec, dotProduct, map_sum, Matrix.map_apply, ← real_smul, map_smul, smul_eq_mul]
  have q : ∀ φ : ℂ →ₗ[ℝ] ℝ, φ ∘ (idealIdentity ℂ γ *ᵥ s) = φ ∘ s := fun φ => by
    rw [← idealIdentityIdentity_8, p]
    refine h.2.2.1 _ ((p φ _).symm.trans ?_)
    rw [← comapIdentityEqOfRealHom, show comapIdentity (ofRealIdentity_3 ℝ D.w) = ofRealIdentity_3 ℂ D.w from funext fun _ => ofReal_ratCast _, show _ *ᵥ s = _ from u]
    exact funext fun i => by simp [two_mul]
  exact funext fun i => Complex.ext (congrFun (q reLm) i) (congrFun (q imLm) i)
theorem isUnitIffEval (u : s ∈ grImpl D.L D.w ℂ 2) : idealIdentity ℂ γ * (1 + ad D.L ℂ s) = (1 + ad D.L ℂ s) * idealIdentity ℂ γ := by
  rw [mul_add, add_mul, h.mvPolynomialIsHomogeneous_2 ℂ s, h.aevalEqU u, mul_one, one_mul]
theorem finrankIdentity {B} (f : IsFrame D μ₀ μ B) : IsFrame D μ₀ (ac γ⁻¹ μ) ((idealIdentity ℂ γ)ᵀ * of B :) := ⟨h.mem' f.1, by
  change _ * ((idealIdentity ℂ γ)ᵀ * of B) = -((idealIdentity ℂ γ)ᵀ * of B)
  rw [← Matrix.mul_assoc, ← transpose_mul, h.mvPolynomialIsHomogeneous_2 ℂ, show idealIdentity ℂ γ *ᵥ _ = μ from mulIdentityInvMulCancelEq γ⁻¹ μ, transpose_mul, Matrix.mul_assoc, f.2.1,
    Matrix.mul_neg], (rank_mul_eq_right_of_isUnit_det _ _ (det_transpose (idealIdentity ℂ γ) ▸ isUnit_det_of_right_inverse (idealIdentityIdentity γ).1)).trans f.2.2⟩
theorem formsImpl (m : ∀ a, ArithmeticActionCondition_2 D μ₀ a → ArithmeticActionCondition_2 D μ₀ (a * idealIdentity ℝ γ)) (nm : ∀ s ∈ Λ, γ⁻¹ * s * γ ∈ Λ) {F} (u : F ∈ forms D μ₀ Λ) :
    F ∘ ac γ⁻¹ ∈ MixedShimura.forms D μ₀ Λ := by
  obtain ⟨k, σ, f, a, b⟩ := u
  have e : ∀ (g : FlipCondition n ℂ) (B : FrameMatrix D μ₀), (idealIdentity ℂ γ)ᵀ * of (gᵀ * of B :) = (g * idealIdentity ℂ γ)ᵀ * of B := fun g B => by
    rw [transpose_mul, Matrix.mul_assoc]; rfl
  refine ⟨k, σ, fun χ B => f χ ((idealIdentity ℂ γ)ᵀ * of B :), fun χ c => ⟨?_, (a χ c).2⟩, fun μ B v => b _ _ (h.finrankIdentity v)⟩
  have a := (a χ c).1
  refine ⟨a.holo.comp (fun B _ => AnalyticAt.analyticWithinAt (AnalyticAt.pi fun i => AnalyticAt.pi fun j => by
    simp only [mul_apply, of_apply]
    exact Finset.analyticAt_fun_sum _ fun l _ => analyticAt_const.mul (((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ => ℂ) j).comp
      (ContinuousLinearMap.proj (φ := fun _ => Fin (complexDimension D μ₀) → ℂ) l)).analyticAt B :)))
    fun B ⟨μ, v⟩ => ⟨_, h.finrankIdentity v⟩, fun μ B v g d => ?_, fun t c μ B v => ?_, fun s u μ B v => ?_, fun μ B v => ?_⟩
  · exact (congrArg (f χ · * _) (Matrix.mul_assoc _ (of B) g).symm).trans (a.wt _ _ (h.finrankIdentity v) g d)
  · refine (congrArg (f χ) ((e _ B).trans ?_)).trans (a.inv _ (nm t c) _ _ (h.finrankIdentity v))
    rw [← idealIdentityIdentity_2, show t * γ = γ * (γ⁻¹ * t * γ) by group, idealIdentityIdentity_2, transpose_mul, Matrix.mul_assoc]; rfl
  · refine (congrArg (f χ) ((e _ B).trans ?_)).trans (a.index s u _ _ (h.finrankIdentity v))
    rw [← h.isUnitIffEval u, transpose_mul, Matrix.mul_assoc]; rfl
  · exact (a.bdd μ B v).imp fun C c b t => by
      have := c _ (m b t)
      rwa [show (b * idealIdentity ℝ γ).map ofReal = b.map ofReal * (idealIdentity ℝ γ).map ofReal from Matrix.map_mul (f := ofRealHom), idealIdentityIdentity_8, ← e] at this
end valuationSubringArithmeticAction
theorem fromBlocksIdentity_3 {ι : Type} {k χ} (t : Finset ι) {f : ι → FrameMatrix D μ₀ → ℂ} (h : ∀ i ∈ t, IsForm D μ₀ Γ k χ (f i)) :
    IsForm D μ₀ Γ k χ fun B => ∑ i ∈ t, f i B :=
  ⟨Finset.analyticOn_fun_sum _ fun i m => (h i m).holo, fun μ B v g d => (Finset.sum_mul _ _ _).trans
    (Finset.sum_congr rfl fun i m => (h i m).wt μ B v g d), fun γ c μ B v => Finset.sum_congr rfl fun i m => (h i m).inv γ c μ B v,
    fun s u μ B v => (Finset.sum_congr rfl fun i m => (h i m).index s u μ B v).trans (Finset.mul_sum _ _ _).symm, fun μ B v => by
      choose! C c using fun i m => (h i m).bdd μ B v
      exact ⟨_, fun a b => norm_sum_le_of_le t fun i m => c i m a b⟩⟩
theorem mulMemForms {F F'} (u : F ∈ forms D μ₀ Γ) (u' : F' ∈ forms D μ₀ Γ) : F * F' ∈ forms D μ₀ Γ := by
  classical
  obtain ⟨k, σ, f, a, b⟩ := u
  obtain ⟨k', σ', f', a', b'⟩ := u'
  refine ⟨k + k', (σ ×ˢ σ').image fun p => p.1 + p.2, fun χ B => ∑ p ∈ σ ×ˢ σ' with p.1 + p.2 = χ, f p.1 B * f' p.2 B,
    fun χ c => ⟨fromBlocksIdentity_3 _ fun p m => ?_, fun χ' c' x v => ?_⟩, fun μ B v => ?_⟩
  · obtain ⟨t, rfl⟩ := Finset.mem_filter.1 m
    have g := (a _ (Finset.mem_product.1 t).1).1
    have g' := (a' _ (Finset.mem_product.1 t).2).1
    refine ⟨g.holo.mul g'.holo, fun μ B v q d => by rw [← g.wt μ B v q d, ← g'.wt μ B v q d]; ring,
      fun γ c μ B v => congrArg₂ _ (g.inv γ c μ B v) (g'.inv γ c μ B v), fun s u μ B v => ?_, fun μ B v => ?_⟩
    · rw [g.index s u μ B v, g'.index s u μ B v, show ofRealIdentity_3 ℂ (p.1 + p.2) = ofRealIdentity_3 ℂ p.1 + ofRealIdentity_3 ℂ p.2 from funext fun _ => Rat.cast_add _ _]
      simp only [add_dotProduct, OptimalSubvarieties.eeImpl, mul_add, exp_add]; ring
    · obtain ⟨C, c⟩ := g.bdd μ B v
      obtain ⟨C', c'⟩ := g'.bdd μ B v
      exact ⟨_, fun q t => norm_mul_le_of_le (c q t) (c' q t)⟩
  · obtain ⟨p, m, rfl⟩ := Finset.mem_image.1 c
    obtain ⟨q, m', rfl⟩ := Finset.mem_image.1 c'
    rw [Finset.mem_product] at m m'
    rw [add_dotProduct, add_dotProduct, (a _ m.1).2 _ m'.1 x v, (a' _ m.2).2 _ m'.2 x v]
  · rw [Finset.sum_fiberwise_of_maps_to fun p m => Finset.mem_image_of_mem _ m, Finset.sum_product' _ _ fun x y => f x B * f' y B,
      ← Finset.sum_mul_sum, Pi.mul_apply, mul_eq_zero, mul_eq_zero, b μ B v, b' μ B v]

variable (D W) in
def SubmoduleMemPtsCondition : Prop := ∀ s ∈ OptimalSubvarieties.submoduleInProof_88 ℂ (D.u : Set (MatrixMvPolynomialCondition n ℚ)), ∀ x ∈ W, (1 + ad D.L ℂ s) *ᵥ x ∈ W
theorem comapAlgebraMap_2 (c : γ ∈ Γ) (μ) : Eqv D Γ μ (ac γ μ) := ⟨γ, c, 0, zero_mem _, by rw [valueEqZero, add_zero, mul_one]; rfl⟩
theorem eqvInProof_20 (μ) : Eqv D Γ μ μ := by have := comapAlgebraMap_2 (D := D) Γ.one_mem μ; rwa [continuousIdentity_3] at this
theorem wSubsetInrBound : W ⊆ inrBound ac Γ W := fun x m => ⟨1, one_mem _, x, m, (continuousIdentity_3 x).symm⟩
theorem eqvEqInrBound (h : SubmoduleMemPtsCondition D W) : OptimalSubvarieties.isGaloisLeFinrank (Eqv D Γ) W = inrBound ac Γ W := Set.ext fun _ =>
  ⟨fun ⟨x, m, γ, c, s, u, e⟩ => ⟨γ, c, _, h s u x m, e.trans (mulVec_mulVec _ _ _).symm⟩, fun ⟨_, c, x, m, e⟩ => ⟨x, m, e ▸ comapAlgebraMap_2 c x⟩⟩
theorem oneMemMatrix (h : OptimalSubvarieties.isGaloisLeFinrank (Eqv D Γ) W = W) : SubmoduleMemPtsCondition D W := fun s u x m =>
  h.le ⟨x, m, 1, one_mem _, s, u, by rw [show Matrix.map _ _ = _ from idealIdentityEqOne, one_mul]⟩
theorem topIdentity_2 : inrBound (fun γ : Γ => ac γ.1) ⊤ W = inrBound ac Γ W := Set.ext fun _ =>
  ⟨fun ⟨γ, _, e⟩ => ⟨γ, γ.2, e⟩, fun ⟨γ, c, e⟩ => ⟨⟨γ, c⟩, trivial, e⟩⟩
theorem subsetAntisymmWInclusionEq (l : Λ ≤ Γ) : inrBound ac Γ (inrBound ac Λ W) = inrBound ac Γ W := Subset.antisymm (by
  rintro _ ⟨γ, c, _, ⟨δ, d, x, m, rfl⟩, rfl⟩
  exact ⟨γ * δ, mul_mem c (l d), x, m, (mulIdentity_233 _ _ _).symm⟩) fun _ ⟨γ, c, x, m, e⟩ => ⟨γ, c, x, wSubsetInrBound m, e⟩
variable (D U) in
def EmbeddingDimAddSubgroupToOverData : Prop := (∀ x ∈ U, ∀ y ∈ U, ad D.L ℚ x *ᵥ y ∈ U) ∧ D.u ≤ U
theorem subIdentity_15 (h : valuationSubringArithmeticAction D μ₀ γ) (u : EmbeddingDimAddSubgroupToOverData D U) : ∃ U', EmbeddingDimAddSubgroupToOverData D U' ∧ ac γ '' existsSurjectiveMapRingHom D μ₀ U = existsSurjectiveMapRingHom D μ₀ U' := by
  have e : OptimalSubvarieties.submoduleInProof_88 ℂ (U.map (idealIdentity ℚ γ).mulVecLin : Set (MatrixMvPolynomialCondition n ℚ)) = (OptimalSubvarieties.submoduleInProof_88 ℂ (U : Set (MatrixMvPolynomialCondition n ℚ))).map (idealIdentity ℂ γ).mulVecLin := by
    rw [OptimalSubvarieties.submoduleInProof_88, OptimalSubvarieties.submoduleInProof_88, Submodule.map_span, Submodule.map_coe, image_image, image_image]
    exact congrArg (fun f => Submodule.span ℂ (f '' _)) (funext fun x => (ofRealEqIdealIdentity x).symm)
  refine ⟨U.map (idealIdentity ℚ γ).mulVecLin, ⟨?_, fun x m => ⟨x, u.2 m, funext fun i => Rat.cast_injective (α := ℂ) (congrFun
    ((ofRealEqIdealIdentity x).symm.trans (h.aevalEqU (sMembership_4 (Submodule.subset_span ⟨x, m, rfl⟩)))) i)⟩⟩, Subset.antisymm ?_ fun μ m => ?_⟩
  · rintro _ ⟨x, a, rfl⟩ _ ⟨y, b, rfl⟩
    exact ⟨_, u.1 x a y b, (h.mvPolynomialIsHomogeneous_2 ℚ).colIdentity x y⟩
  · rintro _ ⟨x, m, rfl⟩
    exact ⟨h.zModIff m.1, e.ge ⟨x, m.2, rfl⟩⟩
  · obtain ⟨x, a, rfl⟩ := e.le m.2
    exact ⟨x, ⟨mulIdentityInvMulCancelEq γ x ▸ h.mem' m.1, a⟩, rfl⟩
theorem logLeFinrank : Countable (CoeffConstantZeroCondition n) := Function.Surjective.countable
  (f := fun s : Finset (MatrixMvPolynomialCondition n ℚ) => Submodule.span ℚ (s : Set (MatrixMvPolynomialCondition n ℚ))) fun U => IsNoetherian.noetherian U
variable (aut : SubfieldCountableCondition) (psImpl : ClosedFormsCondition) (p : μ₀ ∈ pts D)
include aut p
theorem autSMembership (u : EmbeddingDimAddSubgroupToOverData D U) : SubmoduleMemPtsCondition D (existsSurjectiveMapRingHom D μ₀ U) := fun s c x m => ⟨((aut _ D μ₀ p).2.1 x m.1).1 s (sMembership_4 c), by
  rw [add_mulVec, one_mulVec]
  refine add_mem m.2 ((Submodule.span_le (p := Submodule.comap (toLin' (ad D.L ℂ s)) (OptimalSubvarieties.submoduleInProof_88 ℂ (U : Set (MatrixMvPolynomialCondition n ℚ))))).2 ?_ m.2 :)
  rintro _ ⟨y, b, rfl⟩
  refine ((Submodule.span_le (p := Submodule.comap ((mulVecBilin ℂ ℂ).flip (ofRealIdentity_3 ℂ y) ∘ₗ matrixInProof_14 D.L ℂ)
    (OptimalSubvarieties.submoduleInProof_88 ℂ (U : Set (MatrixMvPolynomialCondition n ℚ))))).2 ?_ c :)
  rintro _ ⟨z, d, rfl⟩
  exact Submodule.subset_span ⟨_, u.1 z (u.2 d) y b, (comapIdentityIdentity_18 z y).symm⟩⟩
theorem inrBoundIff_2 {S} : Special D μ₀ Γ S ↔ ∃ U, EmbeddingDimAddSubgroupToOverData D U ∧ (existsSurjectiveMapRingHom D μ₀ U).Nonempty ∧ S = inrBound ac Γ (existsSurjectiveMapRingHom D μ₀ U) :=
  exists_congr fun _ => and_assoc.symm.trans (and_congr_right fun u => by rw [eqvEqInrBound (autSMembership aut p u)])
include psImpl
theorem valuationIdentity_6 (a : DimCondition D μ₀ Γ) (b : DimCondition D μ₀ Λ) (l : Λ ≤ Γ) (nm : ∀ γ, valuationSubringArithmeticAction D μ₀ γ → ∀ s ∈ Λ, γ * s * γ⁻¹ ∈ Λ) :
    UniformlyEncardCondition (fun γ : Γ => ac γ.1) (Λ.subgroupOf Γ) (hermitianDomain D μ₀) (forms D μ₀ Λ) (forms D μ₀ Γ) := by
  classical
  have cl := (psImpl _ D μ₀ p Λ b).1
  refine ⟨fun x u => ⟨continuousIdentity_3 x, fun γ _ => ⟨valuationSubringArithmeticAction.zModIff (a.1 _ γ.2) u, fun δ _ => mulIdentity_233 _ _ x⟩⟩, ?_, closedIffMvPolynomial.2 ⟨empty_subset _, fun x u _ =>
    ((psImpl _ D μ₀ p Λ b).2 x u ∅ (empty_subset _) finite_empty fun ⟨_, m, _⟩ => m)⟩, fun Y Z y z =>
      closedIffMvPolynomial.2 ⟨union_subset (closedIffMvPolynomial.1 y).1 (closedIffMvPolynomial.1 z).1, fun x u n =>
        let ⟨_, b1Impl, b2Impl, b3Impl⟩ := (closedIffMvPolynomial.1 y).2 x u fun v => n (.inl v)
        let ⟨_, c1, c2, c3Impl⟩ := (closedIffMvPolynomial.1 z).2 x u fun v => n (.inr v)
        ⟨_, mulMemForms b1Impl c1, mul_ne_zero b2Impl c2, fun σ v => mul_eq_zero.2 (v.imp (b3Impl σ) (c3Impl σ))⟩⟩, fun W h γ => ?_,
    fun W h s c x m => ((cl W).1 h).2.le ⟨x, m, comapAlgebraMap_2 c x⟩, fun W => ?_⟩
  · obtain ⟨T, f, t⟩ := b.2
    have := f.to_subtype
    have : Finite (Γ ⧸ Λ.subgroupOf Γ) := .of_surjective (fun t : T => if h : ∃ g : Γ, t.1⁻¹ * g ∈ Λ then h.choose else (1 : Γ)) fun q => by
      obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
      obtain ⟨r, m, e⟩ := t g (a.1 _ g.2)
      have h : ∃ g : Γ, r⁻¹ * g ∈ Λ := ⟨g, e⟩
      exact ⟨⟨r, m⟩, (dif_pos h).trans (QuotientGroup.eq.2 (Subgroup.mem_subgroupOf.2 (by
        simpa [mul_assoc] using mul_mem (inv_mem h.choose_spec) e)))⟩
    exact Subgroup.finiteIndex_of_finite_quotient
  · have g : valuationSubringArithmeticAction D μ₀ γ := a.1 _ γ.2
    obtain ⟨h1, h2⟩ := closedIffMvPolynomial.1 h
    refine closedIffMvPolynomial.2 ⟨forall_mem_image.2 fun x u => g.zModIff (h1 u), fun x u n => ?_⟩
    obtain ⟨f, b1Impl, b2Impl, b3Impl⟩ := h2 _ (g.mem' u) fun v => n ⟨_, v, mulIdentityInvMulCancelEq γ.1⁻¹ x⟩
    exact ⟨_, g.formsImpl (fun c d => ((aut _ D μ₀ p).1 _ _ d g).1) (nm _ (a.1 _ γ⁻¹.2)) b1Impl, b2Impl, forall_mem_image.2 fun y v =>
      (congrArg f (mulIdentityInvMulCancelEq _ y)).trans (b3Impl y v)⟩
  · rw [(psImpl _ D μ₀ p Γ a).1, cl, topIdentity_2, and_assoc]
    refine and_congr_right fun _ => ⟨fun e => ?_, fun e => (eqvEqInrBound (oneMemMatrix e.1)).trans e.2⟩
    have u := oneMemMatrix e
    rw [eqvEqInrBound u] at e ⊢
    exact ⟨Subset.antisymm (wSubsetInrBound.trans ((subsetAntisymmWInclusionEq l).trans e).le) wSubsetInrBound, e⟩
theorem fin (n1 : SiegelModularVarieties.F.submoduleMatrix) (n2Impl : SiegelModularVarieties.F.submoduleMatrix_16) (aLePow : SiegelModularVarieties.F.SubgroupClosedCondition) (sp : ClosedConditionFormsCondition) {Γ₀ N} (a₀ : DimCondition D μ₀ Γ₀) (a : DimCondition D μ₀ Γ)
    (n0 : SiegelModularVarieties.F.EmptyClosedUnionDimData (hermitianDomain D μ₀) (forms D μ₀ Γ₀)) (g0Impl : SubdomainZilberPink.DiffContDiffOnDifferentiableOnData.GeneralPositionImpl (hermitianDomain D μ₀) (forms D μ₀ Γ₀))
    (o : SiegelModularVarieties.F.ClosedConditionCondition_2 (hermitianDomain D μ₀) (forms D μ₀ Γ₀) (Special D μ₀ Γ₀))
    (d : IsGreatest (SiegelModularVarieties.F.chains (hermitianDomain D μ₀) (forms D μ₀ Γ₀) (hermitianDomain D μ₀)) N) :
    OptimalSubvarieties.ZilberPinkHolds (hermitianDomain D μ₀) (forms D μ₀ Γ) (Special D μ₀ Γ) (Eqv D Γ) N := by
  obtain ⟨Λ, l, b, nm⟩ := (aut _ D μ₀ p).2.2 Γ Γ₀ a a₀
  have c := valuationIdentity_6 aut psImpl p a₀ b (l.trans inf_le_right) nm
  have c' := valuationIdentity_6 aut psImpl p a b (l.trans inf_le_left) nm
  have no := c.noeth n0.wf n0.bdd
  have mv : ∀ {G}, DimCondition D μ₀ G → ∀ S, Special D μ₀ Λ S → ∀ γ ∈ (⊤ : Subgroup G), Special D μ₀ Λ (ac γ.1 '' S) := fun g S h γ _ => by
    obtain ⟨U, u, t, rfl⟩ := (inrBoundIff_2 aut p).1 h
    obtain ⟨U', u', e⟩ := subIdentity_15 (g.1 _ γ.2) u
    refine (inrBoundIff_2 aut p).2 ⟨U', u', e ▸ t.image _, e ▸ Subset.antisymm ?_ ?_⟩
    · rintro _ ⟨_, ⟨δ, v, x, m, rfl⟩, rfl⟩
      exact ⟨_, nm _ (g.1 _ γ.2) δ v, _, ⟨x, m, rfl⟩, by rw [mulIdentity_233, mulIdentityInvMulCancelEq, mulIdentity_233]⟩
    · rintro _ ⟨δ, v, _, ⟨x, m, rfl⟩, rfl⟩
      exact ⟨_, ⟨_, nm _ (g.1 _ γ⁻¹.2) δ v, x, m, rfl⟩, by simp only [← mulIdentity_233]; simp [mul_assoc]⟩
  have up : ∀ {G}, Λ ≤ G → ∀ S', Special D μ₀ G S' ↔ ∃ S, Special D μ₀ Λ S ∧ S' = inrBound (fun γ : G => ac γ.1) ⊤ S := fun l S' => by
    simp only [inrBoundIff_2 aut p, topIdentity_2]
    exact ⟨fun ⟨U, u, t, e⟩ => ⟨_, ⟨U, u, t, rfl⟩, e.trans (subsetAntisymmWInclusionEq l).symm⟩, fun ⟨_, ⟨U, u, t, e⟩, e'⟩ => ⟨U, u, t, by
      rw [e', e, subsetAntisymmWInclusionEq l]⟩⟩
  have := logLeFinrank (n := n)
  have s3Impl := SubdomainZilberPink.DiffContDiffOnDifferentiableOnData.natDegreeEqZeroLocus (c.gen n1 no g0Impl) ((countable_range fun U => OptimalSubvarieties.isGaloisLeFinrank (Eqv D Λ) (existsSurjectiveMapRingHom D μ₀ U)).mono
      fun _ h => h.imp fun _ e => e.2.2.2.symm) (fun S => sp _ D μ₀ p Λ S b) fun x u => by
    let 𝒰 := {U | EmbeddingDimAddSubgroupToOverData D U ∧ x ∈ OptimalSubvarieties.submoduleInProof_88 ℂ (U : Set (MatrixMvPolynomialCondition n ℚ))}
    have m : x ∈ existsSurjectiveMapRingHom D μ₀ (sInf 𝒰) := ⟨u, submoduleIff_3.2 fun φ => Submodule.mem_sInf.2 fun U h => submoduleIff_3.1 h.2 φ⟩
    refine ⟨_, ⟨(inrBoundIff_2 aut p).2 ⟨sInf 𝒰, ⟨fun y v z w => Submodule.mem_sInf.2 fun U h => h.1.1 y (sInf_le h v) z (sInf_le h w),
      le_sInf fun U h => h.1.2⟩, ⟨x, m⟩, rfl⟩, wSubsetInrBound m⟩, fun S ⟨h, v⟩ => ?_⟩
    obtain ⟨U, a, -, rfl⟩ := (inrBoundIff_2 aut p).1 h
    obtain ⟨γ, v, y, t, e⟩ := v
    rintro _ ⟨δ, v', z, t', rfl⟩
    obtain ⟨U', a', e'⟩ := subIdentity_15 (b.1 _ v) a
    obtain ⟨z, w, rfl⟩ := e'.ge ⟨t'.1, Submodule.span_mono (image_mono (show sInf 𝒰 ≤ U' from sInf_le ⟨a', (e'.le ⟨y, t, e.symm⟩).2⟩)) t'.2⟩
    exact ⟨δ * γ, mul_mem v' v, z, w, (mulIdentity_233 _ _ z).symm⟩
  obtain ⟨q1Impl, -, q3Impl, q4Impl, q5⟩ := aLePow _ _ (fun γ : Γ => ac γ.1) ⊤ _ _ _ _ (Special D μ₀ Γ) no c'.act c'.arrGt c'.cl (mv a)
    (up (l.trans inf_le_left)) s3Impl
  have op := q5 (c.opt n1 no (mv a₀) (up (l.trans inf_le_right)) s3Impl o)
  have hl := fun W h => (((psImpl _ D μ₀ p Γ a).1 W).1 h).2
  have k : ∀ {x Y}, SiegelModularVarieties.F.ClosedImpl (hermitianDomain D μ₀) (forms D μ₀ Γ) Y → x ∈ Y → OptimalSubvarieties.isGaloisLeFinrank (Eqv D Γ) {x} ⊆ Y := fun c h q ⟨t, y, e⟩ =>
    (hl _ c).le ⟨t, y ▸ h, e⟩
  rw [SubdomainZilberPink.DiffContDiffOnDifferentiableOnData.monotoneIdentity c.cl n1 no c.act c.arrGt (SubdomainZilberPink.DiffContDiffOnDifferentiableOnData.inrBoundSubsetX c.act subset_rfl), ← q3Impl] at d
  refine ⟨⟨fun x u => ⟨closedIffMvPolynomial.2 ⟨k ⟨∅, empty_subset _, by simp⟩ u, fun y v z => ?_⟩, ⟨_, x, rfl, comapAlgebraMap_2 (one_mem _) x⟩, fun Y Z y z h =>
    (h ⟨x, rfl, eqvInProof_20 x⟩).imp (k y) (k z)⟩, hl, q4Impl.1, d, q4Impl.2⟩, op, n2Impl _ _ _ _ q1Impl q4Impl op⟩
  obtain ⟨F, f1, f2, f3Impl⟩ := (psImpl _ D μ₀ p Γ a).2 y v {x} (singleton_subset_iff.2 u) (finite_singleton x) z
  exact ⟨F, f1, f2, fun t m => (k ⟨{F}, singleton_subset_iff.2 f1, rfl⟩ ⟨u, fun _ e => e ▸ f3Impl x rfl⟩ m).2 F rfl⟩

end MixedShimura.mvPolynomialInProof_2
