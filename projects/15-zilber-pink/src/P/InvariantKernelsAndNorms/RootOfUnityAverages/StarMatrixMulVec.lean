import P.InvariantKernelsAndNorms.FixedLocusForms.SpanDifferentiableOn
import P.InvariantKernelsAndNorms.RootOfUnityAverages.AdditiveToMul
import P.PureShimuraVarieties.GeneralPosition.DecSmulEqZeroOfRight
import P.PureShimuraVarieties.HermitianSymmetricDomains.ExpMembership
import P.PureShimuraVarieties.HermitianSymmetricDomains.InjMatrix
import P.InvariantKernelsAndNorms.RootOfUnityAverages.MatrixMulContinuousConst
import P.PureShimuraVarieties.GaloisActionOnPoints.AdjoinRootCharpoly

set_option autoImplicit false
noncomputable section
namespace PureShimura.ArithmeticBoundConditionCondition
open Matrix Complex PureShimura.L
open NormedSpace (exp)
open W (subgroupInProof_4 matrixInProof_6)
open InvariantKernel (IsHomogeneousAevalCondition derivLogDeriv instValuationSubringMax)
open AutomorphicForms (StarCastGtCondition)
open scoped ComplexOrder

section
variable {n : ℕ} {L : LieLattice n} {y : MatrixMvPolynomialCondition n ℝ} {g : FlipCondition n ℝ}
theorem detIdentity_3 {R : Type} [CommRing R] {g g' : FlipCondition n R} (h : MvPolynomialIsHomogeneousCondition L g) (e : g * g' = 1) (u v : MatrixMvPolynomialCondition n R) :
    (g *ᵥ u) ⬝ᵥ isKillingDistinct L R *ᵥ g *ᵥ v = u ⬝ᵥ isKillingDistinct L R *ᵥ v := by
  rw [← vecMul_transpose, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, h.isKillingDistinct e]
abbrev ofRealIdentity : FlipCondition n ℝ →+* FlipCondition n ℂ := ofRealHom.mapMatrix
theorem injectiveInProof_51 : Function.Injective (ofRealIdentity (n := n)) := Matrix.map_injective ofReal_injective
theorem matrixConjOfRealEq (A : FlipCondition n ℝ) : (ofRealIdentity A)ᴴ = ofRealIdentity Aᵀ := Matrix.ext fun _ _ => conj_ofReal _
theorem starRingEndIdentity_14 (A : FlipCondition n ℝ) : (ofRealIdentity A).map (starRingEnd ℂ) = ofRealIdentity A := Matrix.ext fun _ _ => conj_ofReal _
theorem starEqStarRingEnd_2 (A : FlipCondition n ℂ) (v : MatrixMvPolynomialCondition n ℂ) : star (A *ᵥ v) = A.map (starRingEnd ℂ) *ᵥ star v := by
  ext i; simp [mulVec, dotProduct]
theorem starIdentity_18 (x : MatrixMvPolynomialCondition n ℂ) : (ad L ℂ x).map (starRingEnd ℂ) = ad L ℂ (star x) := by
  ext p q; simp [ad, Matrix.sum_apply]
theorem isNonarchimedeanIff {x : MatrixMvPolynomialCondition n ℂ} (h : star x = x) : ∃ a, x = comapIdentity a := ⟨fun i => (x i).re, funext fun i => (conj_eq_iff_re.1 (congrFun h i)).symm⟩
theorem expIdentity_102 (a : MatrixMvPolynomialCondition n ℝ) : ofRealIdentity (exp (ad L ℝ a)) = exp (ad L ℂ (comapIdentity a)) := by
  rw [comapIdentityEqOfRealHom]; exact expIdentity_95 ofRealHom continuous_ofReal _
theorem ofRealHomInProof (h : MvPolynomialIsHomogeneousCondition L g) : MvPolynomialIsHomogeneousCondition L (ofRealIdentity g) := fun x => by
  have e : ∀ a, ofRealIdentity g * ad L ℂ (comapIdentity a) = ad L ℂ (ofRealIdentity g *ᵥ comapIdentity a) * ofRealIdentity g := fun a => by
    rw [show ofRealIdentity g *ᵥ comapIdentity a = _ from (comapIdentityEqOfReal g a).symm, comapIdentityEqOfRealHom, comapIdentityEqOfRealHom]
    exact (map_mul ofRealIdentity _ _).symm.trans ((congrArg ofRealIdentity (h a)).trans (map_mul ofRealIdentity _ _))
  have : x = comapIdentity (fun i => (x i).re) + I • comapIdentity fun i => (x i).im := funext fun i => by simp [comapIdentity, mul_comm I]
  rw [this, mulVec_add, mulVec_smul, addIdentity_2, addIdentity_2, matrixMapSmulEq, matrixMapSmulEq, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, e, e]
theorem starIdentity_48 (h : MvPolynomialIsHomogeneousCondition L g) (a b : MatrixMvPolynomialCondition n ℂ) : ofRealIdentity g *ᵥ star (ad L ℂ a *ᵥ b) = ad L ℂ (ofRealIdentity g *ᵥ star a) *ᵥ ofRealIdentity g *ᵥ star b := by
  rw [starEqStarRingEnd_2, starIdentity_18, (ofRealHomInProof h).colIdentity]
theorem starEqV (e : g * g = 1) (v : MatrixMvPolynomialCondition n ℂ) : ofRealIdentity g *ᵥ star (ofRealIdentity g *ᵥ star v) = v := by
  rw [starEqStarRingEnd_2, starRingEndIdentity_14, star_star, mulVec_mulVec, ← map_mul, e, map_one, one_mulVec]
theorem expIdentity_195 (h : MvPolynomialIsHomogeneousCondition L g) {w : MatrixMvPolynomialCondition n ℂ} (e : ofRealIdentity g *ᵥ star w = w) :
    ofRealIdentity g * (exp (ad L ℂ w)).map (starRingEnd ℂ) = exp (ad L ℂ w) * ofRealIdentity g := by
  rw [expIdentity_95 _ continuous_conj, starIdentity_18]
  exact expIdentity_57 (by rw [ofRealHomInProof h, e])
variable (h : y ∈ pts L)
include h
theorem matrixPosDef_2 : (ofRealIdentity (matrixInProof_17 L y)).PosDef := by
  obtain ⟨P, P', -, e, q, -⟩ := mulEqDiagonal_3 (matrixPosDef h) (T := 1) (by simp)
  rw [q, map_mul, ← matrixConjOfRealEq]
  exact PosDef.conjTranspose_mul_self _ (mulVec_injective_iff_isUnit.2 ((IsUnit.of_mul_eq_one_right P e).map ofRealIdentity))
theorem aevalEqPolynomial {c : FlipCondition n ℂ} (a : MvPolynomialIsHomogeneousCondition L c) (d : matrixInProof_16 c) {ψ : ℂ → ℂ} (p : ∀ a ∈ subringInProof_10 c, ∀ b ∈ subringInProof_10 c, ψ (a * b) = ψ a + ψ b) (m : MvPolynomialIsHomogeneousCondition L g)
    (e : g * g = 1) (t : ∀ a ∈ subringInProof_10 c, ∃ b, ψ b = star (ψ a) ∧ ∀ v, c *ᵥ v = a • v → c *ᵥ ofRealIdentity g *ᵥ star v = b • ofRealIdentity g *ᵥ star v) :
    ∃ Z, ofRealIdentity g *ᵥ star Z = Z ∧ ∀ a v, c *ᵥ v = a • v → exp (ad L ℂ Z) *ᵥ v = Complex.exp (ψ a) • v := by
  obtain ⟨δ, q⟩ := traceEqZero c ψ
  obtain ⟨Z, rfl⟩ := existsIsUnitTraceLinearMap h (δ := δ) (d _ _ (fun u v => by rw [mulVec_add, addIdentity_2])
    (fun u v => by rw [addIdentity_2]; noncomm_ring) fun s hs x ex => d.ext fun b hb v ev => by
      rw [sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, q _ _ ex, q _ _ ev, q (s * b) _ (by
        rw [a.colIdentity, ex, ev, matrixMapSmulEq, smul_mulVec, mulVec_smul, mul_smul]), p s hs b hb, matrixMapSmulEq, smul_mulVec, mulVec_smul]
      module)
  refine ⟨Z, injectiveLieAlgebra h (mulVec_injective (funext fun v => ?_)), fun s v ev => normedSpaceEqExp (q s v ev)⟩
  rw [← starEqV e v, ← starIdentity_48 m]
  refine d (fun v => ofRealIdentity g *ᵥ star (ad L ℂ Z *ᵥ v)) (fun v => ad L ℂ Z *ᵥ ofRealIdentity g *ᵥ star v) (fun u v => by
    rw [mulVec_add, star_add, mulVec_add]) (fun u v => by rw [star_add, mulVec_add, mulVec_add]) (fun s hs v ev => ?_) _
  obtain ⟨b, b1Impl, b2Impl⟩ := t s hs
  rw [q _ _ ev, q _ _ (b2Impl v ev), b1Impl, star_smul, mulVec_smul]
theorem expIdentity_184 {Z₀ : MatrixMvPolynomialCondition n ℂ} (t : ofRealIdentity (matrixInProof_21 L y) *ᵥ star Z₀ = Z₀) (f : exp (ad L ℂ Z₀) *ᵥ comapIdentity y = comapIdentity y) :
    ∃ x, exp (ad L ℂ Z₀) = ofRealIdentity (exp (ad L ℝ x)) := by
  have m := matrixInProof_71 h.1
  have H : ∀ Z, ofRealIdentity (matrixInProof_21 L y) *ᵥ star Z = Z → star Z ⬝ᵥ ofRealIdentity (matrixInProof_17 L y) *ᵥ Z = -(Z ⬝ᵥ isKillingDistinct L ℂ *ᵥ Z) := fun Z e => by
    rw [matrixInProof_17, ← matrixIdentity_114 h, map_neg, map_mul, neg_mulVec, dotProduct_neg, ← mulVec_mulVec, dotProduct_mulVec,
      show ofRealIdentity (matrixInProof_21 L y)ᵀ = (ofRealIdentity (matrixInProof_21 L y))ᵀ from rfl, vecMul_transpose, e, ofRealIdentity_10]
    rfl
  obtain ⟨Z, ⟨z1Impl, z2Impl, powMemAddSubmonoid⟩, aevalEqZero⟩ := (isCompactInProof_4 (matrixPosDef_2 h) (-(Z₀ ⬝ᵥ isKillingDistinct L ℂ *ᵥ Z₀)).re (S := {Z | ofRealIdentity (matrixInProof_21 L y) *ᵥ star Z = Z ∧
      exp (ad L ℂ Z) = exp (ad L ℂ Z₀) ∧ Z ⬝ᵥ isKillingDistinct L ℂ *ᵥ Z = Z₀ ⬝ᵥ isKillingDistinct L ℂ *ᵥ Z₀})
    ((isClosed_eq (continuous_const.matrix_mulVec continuous_star) continuous_id).inter ((isClosed_eq
      (expIdentity_26.comp (matrixInProof_14 L ℂ).continuous_of_finiteDimensional) continuous_const).inter (isClosed_eq
      (continuous_id.dotProduct (continuous_const.matrix_mulVec continuous_id)) continuous_const)))
    fun Z z => by rw [H Z z.1, z.2.2]).exists_isMinOn ⟨Z₀, t, rfl, rfl⟩ (f := fun Z => (comapIdentity y ⬝ᵥ isKillingDistinct L ℂ *ᵥ Z).re)
    (continuous_re.comp (continuous_const.dotProduct (continuous_const.matrix_mulVec continuous_id))).continuousOn
  obtain ⟨w, hw⟩ : ∃ w, w = ad L ℂ Z *ᵥ comapIdentity y := ⟨_, rfl⟩
  have w1Impl : ofRealIdentity (matrixInProof_21 L y) *ᵥ star w = w := by
    rw [hw, starIdentity_48 m, z1Impl, show star (comapIdentity y) = comapIdentity y from funext fun _ => conj_ofReal _,
      show ofRealIdentity _ *ᵥ comapIdentity y = _ from (comapIdentityEqOfReal _ y).symm, matrixEqY]
  have w2Impl : exp (ad L ℂ Z) *ᵥ w = w := by
    rw [hw, (rangeEqExp Z).colIdentity, normedSpaceEqExp (a := 0) (by rw [valueEqZero_5, zero_smul]), z2Impl, f, Complex.exp_zero, one_smul]
  have := existsMonicNatDegree (ad L ℂ w) 0 1 ⟨⟨fun M => (comapIdentity y ⬝ᵥ isKillingDistinct L ℂ *ᵥ M *ᵥ Z).re, fun A B => by
    rw [add_mulVec, mulVec_add, dotProduct_add, add_re]⟩, fun r A => by
      simp only [smul_mulVec, mulVec_smul, dotProduct_smul, smul_re, RingHom.id_apply]⟩ fun s => by
    rw [smul_zero, NormedSpace.exp_zero, mul_one, mul_one, ← coe_smul, ← matrixMapSmulEq]
    have i := expEqOne_2 (ad L ℂ ((s : ℂ) • w))
    have a := rangeEqExp (L := L) ((s : ℂ) • w)
    refine (congrArg (fun v => (comapIdentity y ⬝ᵥ isKillingDistinct L ℂ *ᵥ v).re) (one_mulVec Z)).trans_le (aevalEqZero ⟨?_, ?_, (detIdentity_3 a i _ _).trans powMemAddSubmonoid⟩)
    · rw [starEqStarRingEnd_2, mulVec_mulVec, expIdentity_195 m (by rw [star_smul, mulVec_smul, w1Impl]; simp), ← mulVec_mulVec, z1Impl]
    · rw [← mul_one (exp (ad L ℂ (_ *ᵥ Z))), ← i, ← mul_assoc, ← expIdentity_57 (a Z), ← expIdentity_57 (g := exp (ad L ℂ Z))
        (A := ad L ℂ ((s : ℂ) • w)) (by rw [rangeEqExp Z, mulVec_smul, w2Impl]), mul_assoc, i, mul_one, z2Impl]
  have finsuppStrictBound : w = 0 := by_contra fun o => by
    have p := (pos_iff.1 ((matrixPosDef_2 h).dotProduct_mulVec_pos o)).1
    change (comapIdentity y ⬝ᵥ isKillingDistinct L ℂ *ᵥ _ *ᵥ Z).re = 0 at this
    rw [mul_one, mul_zero, add_zero, mulVecDotProductEq, mulVec_neg, dotProduct_neg, ← vecMulTransposeDotProductMulVecEq, ← hw] at this
    rw [H w w1Impl, neg_re, this] at p
    simp at p
  have finCasesExacts : ofRealIdentity (matrixInProof_21 L y) *ᵥ Z = Z := by
    have : ofRealIdentity (ad L ℝ y) *ᵥ Z = 0 := by rw [show ofRealIdentity _ = _ from (comapIdentityEqOfRealHom y).symm, mulVecDotProductEq, ← hw, finsuppStrictBound, neg_zero]
    simp only [matrixInProof_21, two_smul, sq, map_add, map_mul, map_one, add_mulVec, one_mulVec, ← mulVec_mulVec, this, mulVec_zero, add_zero]
  obtain ⟨x, rfl⟩ := isNonarchimedeanIff (x := Z) (by have := starEqV (matrixEqOne_6 h.1) (star Z); rwa [star_star, finCasesExacts, z1Impl, eq_comm] at this)
  exact ⟨x, z2Impl.symm.trans (expIdentity_102 x).symm⟩
end

variable {D : Dt} (gp : IsHomogeneousAevalCondition) {x x' : MatrixMvPolynomialCondition D.n ℝ} {g : FlipCondition D.n ℝ}
theorem mvPolynomialEqAeval (h : x ∈ D.X) : x ∈ pts D.L := connectedComponentIn_subset _ _ h
theorem matrixIdentity_37 (x v : MatrixMvPolynomialCondition D.n ℝ) : instValuationSubringMax D x v = -(v ⬝ᵥ isKillingDistinct D.L ℝ *ᵥ matrixInProof_21 D.L x *ᵥ v) := by
  rw [mulVec_mulVec, ← dotProduct_neg, ← neg_mulVec]; rfl
theorem vEqZero_12 (h : x ∈ D.X) {v : MatrixMvPolynomialCondition D.n ℝ} (l : instValuationSubringMax D x v ≤ 0) : v = 0 :=
  by_contra fun o => ((matrixPosDef (mvPolynomialEqAeval h)).dotProduct_mulVec_pos o).not_ge l
theorem detMulMulVecMulVec {g' : FlipCondition D.n ℝ} (a : StarCastGtCondition D g) (b : StarCastGtCondition D g') : StarCastGtCondition D (g * g') :=
  ⟨⟨det_mul g g' ▸ a.1.1.mul b.1.1, MvPolynomialIsHomogeneousCondition.mul a.1.2 b.1.2⟩, fun y m => mulVec_mulVec y g g' ▸ a.2 _ (b.2 _ m)⟩
theorem matrixEqExp_5 (h : x ∈ D.X) {v : MatrixMvPolynomialCondition D.n ℝ} (p : v ∈ D.pp x) : matrixInProof_21 D.L x *ᵥ exp (ad D.L ℝ v) *ᵥ x = exp (-ad D.L ℝ v) *ᵥ x := by
  obtain ⟨w, rfl⟩ := p
  rw [mulVecLin_apply, mulVec_mulVec, expIdentity_57 (((mulVecMulVecNegMulVec (mvPolynomialEqAeval h) w).normLeSingle (mvPolynomialEqAeval h)).trans (neg_mul _ _).symm), ← mulVec_mulVec, matrixEqY]
include gp
theorem matrixInProof_920 (h : x ∈ D.X) : StarCastGtCondition D (matrixInProof_21 D.L x) := ⟨⟨isUnit_det_of_right_inverse (matrixEqOne_6 (mvPolynomialEqAeval h).1), matrixInProof_71 (mvPolynomialEqAeval h).1⟩, fun z m => by
  obtain ⟨v, p, rfl, -⟩ := ((gp D).2.2.2.2 x h).2.2.1 z m
  rw [matrixEqExp_5 h p, ← matrixMapNegEq]; exact expMembership _ h⟩
theorem aevalEqU (h : x ∈ D.X) (h' : x' ∈ D.X) (e : matrixInProof_21 D.L x *ᵥ x' = x') : x' = x := by
  obtain ⟨_, ⟨w, rfl⟩, q, u⟩ := ((gp D).2.2.2.2 x h).2.2.1 x' h'
  rw [q, mulMemOfReal ((u _ (matrixInProof_920 gp h) e matrixEqY).symm.trans (mulVecMulVecNegMulVec (mvPolynomialEqAeval h) w)), valueEqZero, NormedSpace.exp_zero, one_mulVec]
theorem mid (h : x ∈ D.X) (h' : x' ∈ D.X) : ∃ v, x' = exp (ad D.L ℝ v) *ᵥ exp (ad D.L ℝ v) *ᵥ x ∧
    instValuationSubringMax D x (exp (ad D.L ℝ v) *ᵥ x) = -(x ⬝ᵥ isKillingDistinct D.L ℝ *ᵥ x') := by
  obtain ⟨v, p, q, -⟩ := ((gp D).2.2.2.2 x h).2.2.1 x' h'
  have e : x' = exp (ad D.L ℝ ((2⁻¹ : ℝ) • v)) *ᵥ exp (ad D.L ℝ ((2⁻¹ : ℝ) • v)) *ᵥ x := by
    rw [mulVec_mulVec, ← Matrix.exp_add_of_commute _ _ (Commute.refl _), ← addIdentity_2, ← add_smul, q]; norm_num
  refine ⟨_, e, ?_⟩
  rw [matrixIdentity_37, matrixEqExp_5 h (Submodule.smul_mem _ _ p), ← detIdentity_3 (rangeEqExp ((2⁻¹ : ℝ) • v)) (expEqOne_2 _), ← e, mulVec_mulVec x, expEqOne_2,
    one_mulVec, traceIdentityTraceMulCommEq]
theorem totalDegreeEqAeval_2 (h : x ∈ D.X) (h' : x' ∈ D.X) (l : (x - x') ⬝ᵥ isKillingDistinct D.L ℝ *ᵥ (x - x') ≤ 0) : x = x' := by
  obtain ⟨v, e, q⟩ := mid gp h h'
  have k := detIdentity_3 (rangeEqExp (L := D.L) v) (expEqOne_2 _)
  have k1Impl := k x x
  have hm : exp (ad D.L ℝ v) *ᵥ x ∈ D.X := expMembership v h
  generalize hm' : exp (ad D.L ℝ v) *ᵥ x = m at *
  have k2Impl := k m m
  have k3 := detIdentity_3 (matrixInProof_71 (mvPolynomialEqAeval h).1) (matrixEqOne_6 (mvPolynomialEqAeval h).1) m m
  rw [← e] at k2Impl
  rw [matrixIdentity_37] at q
  have := aevalEqU gp h hm (sub_eq_zero.1 (vEqZero_12 h (by
    simp only [matrixIdentity_37, mulVec_sub, sub_dotProduct, dotProduct_sub, sumIffAeval (mvPolynomialEqAeval h)] at l ⊢
    linarith [traceIdentityTraceMulCommEq (L := D.L) x x', traceIdentityTraceMulCommEq (L := D.L) m (matrixInProof_21 D.L x *ᵥ m)])))
  rw [e, this, hm', this]

theorem idealEqLog {P : Set (FlipCondition D.n ℝ)} (cl : IsClosed P) (cjImpl : ∀ c ∈ P, ∀ u u', u * u' = 1 → u * c * u' ∈ P) (a : StarCastGtCondition D g) (algebraicIndependentElim : StarCastGtCondition D g⁻¹)
    (m : g ∈ P) : ∃ c ∈ P, ∃ c', StarCastGtCondition D c ∧ c * c' = 1 ∧ (c ∈ subgroupInProof_4 D → g ∈ subgroupInProof_4 D) ∧
      c * (matrixInProof_21 D.L D.y₀ * c' * matrixInProof_21 D.L D.y₀) = matrixInProof_21 D.L D.y₀ * c' * matrixInProof_21 D.L D.y₀ * c := by
  have h : D.y₀ ∈ D.X := mem_connectedComponentIn D.mem
  obtain ⟨g1, g2, continuousLinearMapInProof, -, subgroupInProof_2⟩ := gp D
  obtain ⟨subgroupInProof_2, -, decayLog, -⟩ := subgroupInProof_2 _ h
  obtain ⟨v, -, q, -⟩ := decayLog _ (a.2 _ h)
  obtain ⟨k, hk⟩ : ∃ k, k = exp (-ad D.L ℝ v) * g := ⟨_, rfl⟩
  have mvPolynomialInProof : exp (ad D.L ℝ v) * k = g := by rw [hk, ← mul_assoc, expEqOne_2, one_mul]
  have k1Impl : StarCastGtCondition D k := hk ▸ detMulMulVecMulVec (matrixMapNegEq (L := D.L) v ▸ expMembership_2 D _) a
  have k2Impl : k *ᵥ D.y₀ = D.y₀ := by rw [hk, ← mulVec_mulVec, q, mulVec_mulVec, mul_eq_one_comm.1 (expEqOne_2 _), one_mulVec]
  let l : FlipCondition D.n ℝ →ₗ[ℝ] ℝ := ⟨⟨fun M => -(D.y₀ ⬝ᵥ isKillingDistinct D.L ℝ *ᵥ M *ᵥ D.y₀), fun A B => by
    rw [add_mulVec, mulVec_add, dotProduct_add, neg_add]⟩, fun r A => by
      simp only [smul_mulVec, mulVec_smul, dotProduct_smul, smul_neg, RingHom.id_apply]⟩
  have isAdicCompleteIdeal : Continuous (derivLogDeriv D D.y₀) := (continuous_sub_right _).dotProduct (continuous_const.matrix_mulVec (continuous_sub_right _))
  obtain ⟨R, hR⟩ := (existsValuationSubringAlgebraMap (matrixPosDef D.mem) (l g) (S := {u | instValuationSubringMax D D.y₀ u ≤ l g}) (isClosed_le (continuous_id.dotProduct
    (continuous_const.matrix_mulVec continuous_id)) continuous_const) fun _ => id).bddAbove_image isAdicCompleteIdeal.continuousOn
  obtain ⟨R', hR'⟩ := (subgroupInProof_2 R).bddAbove_image (f := fun u => derivLogDeriv D D.y₀ (u *ᵥ u *ᵥ D.y₀))
    (isAdicCompleteIdeal.comp (continuous_id.matrix_mulVec (continuous_id.matrix_mulVec continuous_const))).continuousOn
  have hContinuousEqContinuousOfFinite : Continuous fun s => l (s * k) := l.continuous_of_finiteDimensional.comp (continuous_mul_const k)
  obtain ⟨s, ⟨s1, s2, s3Impl⟩, aevalEqZero⟩ := ((subgroupInProof_2 R').of_isClosed_subset (t := {s | s ∈ subgroupInProof_4 D ∧ s * k ∈ P ∧ l (s * k) ≤ l g})
    (g1.inter ((cl.preimage (continuous_mul_const k)).inter (isClosed_le hContinuousEqContinuousOfFinite continuous_const))) fun s ⟨s1, _, s3Impl⟩ => ⟨s1, by
      obtain ⟨u, e, q⟩ := mid gp h ((continuousLinearMapInProof s s1).1.2 _ h)
      change -(_ ⬝ᵥ _ *ᵥ _ *ᵥ _) ≤ _ at s3Impl
      rw [← mulVec_mulVec D.y₀ s, k2Impl, ← q] at s3Impl
      rw [e]; exact hR' ⟨_, ⟨g2 u, hR ⟨_, s3Impl, rfl⟩⟩, rfl⟩⟩).exists_isMinOn ⟨_, g2 v, mvPolynomialInProof.symm ▸ m, mvPolynomialInProof.symm ▸ le_rfl⟩ hContinuousEqContinuousOfFinite.continuousOn
  obtain ⟨r1, r2, -⟩ := continuousLinearMapInProof s s1
  have c1 := detMulMulVecMulVec r1 k1Impl
  have c2 := detMulMulVecMulVec (detMulMulVecMulVec algebraicIndependentElim (expMembership_2 D v)) (continuousLinearMapInProof _ r2).1
  have c3Impl : s * k * (g⁻¹ * exp (ad D.L ℝ v) * s⁻¹) = 1 := mul_eq_one_comm.1 (by
    rw [mul_assoc, nonsing_inv_mul_cancel_left _ _ r1.1.1, mul_assoc, mvPolynomialInProof, nonsing_inv_mul _ a.1.1])
  refine ⟨_, s2, _, c1, c3Impl, fun o => ?_, ?_⟩
  · rw [← mvPolynomialInProof, ← nonsing_inv_mul_cancel_left s k r1.1.1]
    exact (continuousLinearMapInProof _ (g2 v)).2.2 _ ((continuousLinearMapInProof _ r2).2.2 _ o)
  have cr : ∀ w, l (ad D.L ℝ w * (s * k) + s * k * -ad D.L ℝ w) = 0 := fun w => existsMonicNatDegree _ _ _ l fun t => by
    rw [smul_neg, ← matrixMapSmulEq]
    have p := cjImpl _ s2 _ _ (expEqOne_2 (ad D.L ℝ (t • w)))
    rw [← matrixMapNegEq, mul_assoc, mul_assoc, expIdentity_57 (k1Impl.1.2 _), ← mul_assoc, ← mul_assoc] at p ⊢
    exact (le_total _ (l g)).elim (fun o => aevalEqZero ⟨(continuousLinearMapInProof _ ((continuousLinearMapInProof _ (g2 _)).2.2 _ s1)).2.2 _ (g2 _), p, o⟩) s3Impl.trans
  clear * - cr c1 c2 c3Impl gp h
  generalize s * k = c, g⁻¹ * exp (ad D.L ℝ v) * s⁻¹ = c' at *
  have t1 := matrixInProof_920 gp h
  have t2 := matrixEqOne_6 D.mem.1
  have ofNatCond := mul_eq_one_comm.1 c3Impl
  have z : ad D.L ℝ D.y₀ *ᵥ (c *ᵥ D.y₀ + c' *ᵥ D.y₀) = 0 := eq_zero_of_mulVec_eq_zero (detNeZero D.mem) (dotProduct_eq_zero _ fun w => by
    have e : -(D.y₀ ⬝ᵥ isKillingDistinct D.L ℝ *ᵥ (ad D.L ℝ w * c + c * -ad D.L ℝ w) *ᵥ D.y₀) = 0 := cr w
    have e1 := detIdentity_3 c1.1.2 c3Impl (c' *ᵥ D.y₀) (ad D.L ℝ w *ᵥ D.y₀)
    have e2 := vecMulTransposeDotProductMulVecEq (L := D.L) D.y₀ w (c *ᵥ D.y₀ + c' *ᵥ D.y₀)
    rw [mulVec_mulVec D.y₀ c c', c3Impl, one_mulVec, traceIdentityTraceMulCommEq (c' *ᵥ _)] at e1
    rw [mulVecDotProductEq, neg_dotProduct, mulVec_add (isKillingDistinct _ _), dotProduct_add, vecMulTransposeDotProductMulVecEq w D.y₀ (c *ᵥ _)] at e2
    rw [mul_neg, add_mulVec, neg_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, mulVec_add, mulVec_neg, dotProduct_add,
      dotProduct_neg] at e
    rw [dotProduct_comm]; linarith)
  have z1Impl : matrixInProof_21 D.L D.y₀ *ᵥ (c *ᵥ D.y₀ + c' *ᵥ D.y₀) = c *ᵥ D.y₀ + c' *ᵥ D.y₀ := by
    rw [matrixInProof_21, add_mulVec, smul_mulVec, sq, ← mulVec_mulVec, z, mulVec_zero, smul_zero, add_zero, one_mulVec]
  have z2Impl := totalDegreeEqAeval_2 gp (c1.2 _ h) (t1.2 _ (c2.2 _ h)) (by
    have e : 0 ≤ instValuationSubringMax D D.y₀ (c *ᵥ D.y₀ - matrixInProof_21 D.L D.y₀ *ᵥ c' *ᵥ D.y₀) := (matrixPosDef D.mem).posSemidef.dotProduct_mulVec_nonneg _
    rw [mulVec_add] at z1Impl
    rwa [matrixIdentity_37, mulVec_sub (matrixInProof_21 _ _), sumIffAeval D.mem, sub_eq_sub_iff_add_eq_add.2 z1Impl, neg_nonneg] at e)
  have powMemAddSubmonoid := congrArg (matrixInProof_21 D.L) z2Impl
  rw [MvPolynomialIsHomogeneousCondition.matrixInProof_21 c1.1.2 c3Impl, MvPolynomialIsHomogeneousCondition.matrixInProof_21 t1.1.2 t2, MvPolynomialIsHomogeneousCondition.matrixInProof_21 c2.1.2 ofNatCond] at powMemAddSubmonoid
  linear_combination (norm := noncomm_ring) powMemAddSubmonoid * matrixInProof_21 D.L D.y₀ + matrixInProof_21 D.L D.y₀ * c' * matrixInProof_21 D.L D.y₀ * c * t2

theorem detNePow (T : Subgroup ℂˣ) (hT : ∀ u ∈ T, ∀ d, 0 < d → u ^ d = 1 → u = 1) {P : Set (FlipCondition D.n ℝ)} (cl : IsClosed P)
    (cjImpl : ∀ c ∈ P, ∀ u u', u * u' = 1 → u * c * u' ∈ P) (ev : ∀ c ∈ P, ∀ a ∈ subringInProof_10 (ofRealIdentity c), ∃ u ∈ T, ↑u = a) (a : StarCastGtCondition D g)
    (algebraicIndependentElim : StarCastGtCondition D g⁻¹) (m : g ∈ P) : g ∈ subgroupInProof_4 D := by
  obtain ⟨c, m, c', r, i, o, k⟩ := idealEqLog gp cl cjImpl a algebraicIndependentElim m
  have t1 := matrixInProof_71 D.mem.1
  have t2 := matrixEqOne_6 D.mem.1
  obtain ⟨n1, d⟩ := subEqSubmoduleSystem (matrixPosDef_2 D.mem) (c := ofRealIdentity c) (c' := ofRealIdentity (matrixInProof_21 D.L D.y₀ * c' * matrixInProof_21 D.L D.y₀)) (by
    rw [matrixConjOfRealEq, ← map_mul, ← map_mul, matrixInProof_17]
    congr 1
    linear_combination (norm := noncomm_ring) isKillingDistinct D.L ℝ * t2 * c' * matrixInProof_21 D.L D.y₀ + cᵀ * isKillingDistinct D.L ℝ * i * matrixInProof_21 D.L D.y₀ -
      MvPolynomialIsHomogeneousCondition.isKillingDistinct r.1.2 i * c' * matrixInProof_21 D.L D.y₀) (by rw [← map_mul, k, map_mul _ _ c])
  obtain ⟨φ, hφ⟩ := logBound_33 T hT (finSuccEquivEqAeval (ofRealIdentity c)) (ev c m)
  have z : ∀ a ∈ subringInProof_10 (ofRealIdentity c), a ≠ 0 := fun a ha => (hφ a ha).1 ▸ exp_ne_zero _
  have logLeNatAbs : ∀ a ∈ subringInProof_10 (ofRealIdentity c), ∀ b ∈ subringInProof_10 (ofRealIdentity c), (Real.log ‖a * b‖ : ℂ) = Real.log ‖a‖ + Real.log ‖b‖ := fun a ha b hb => by
    rw [norm_mul, Real.log_mul (norm_ne_zero_iff.2 (z a ha)) (norm_ne_zero_iff.2 (z b hb)), ofReal_add]
  have st : ∀ (a : ℂ) v, ofRealIdentity c *ᵥ v = a • v → ofRealIdentity c *ᵥ star v = star a • star v := fun a v e => by
    rw [← star_smul, ← e, starEqStarRingEnd_2, starRingEndIdentity_14]
  obtain ⟨A, a1, a2⟩ := aevalEqPolynomial D.mem (ofRealHomInProof r.1.2) d (ψ := fun a => Real.log ‖a‖) logLeNatAbs (g := 1) (fun x => by simp) (mul_one _) fun a _ =>
    ⟨star a, by rw [norm_star]; exact (conj_ofReal _).symm, fun v e => by rw [map_one, one_mulVec, st a v e]⟩
  obtain ⟨Z, z1Impl, z2Impl⟩ := aevalEqPolynomial D.mem (ofRealHomInProof r.1.2) d (ψ := fun a => φ a - Real.log ‖a‖) (fun a ha b hb => by
    rw [(hφ a ha).2.2 b hb, logLeNatAbs a ha b hb]; ring) t1 t2 fun a ha => ⟨a⁻¹, by
      have : Real.log ‖a‖ = (φ a).re := by rw [← Real.log_exp (φ a).re, ← norm_exp, (hφ a ha).1]
      rw [(hφ a ha).2.1, norm_inv, Real.log_inv, this]
      apply Complex.ext <;> simp, fun v e => by
      have := congrArg (ofRealIdentity (c * matrixInProof_21 D.L D.y₀) *ᵥ ·) (n1 _ _ (st a v e))
      simp only [mulVec_mulVec, ← map_mul, star_star, mulVec_smul] at this ⊢
      rw [show c * matrixInProof_21 D.L D.y₀ * (matrixInProof_21 D.L D.y₀ * c' * matrixInProof_21 D.L D.y₀) = matrixInProof_21 D.L D.y₀ by
        linear_combination (norm := noncomm_ring) c * t2 * c' * matrixInProof_21 D.L D.y₀ + i * matrixInProof_21 D.L D.y₀] at this
      rw [this, inv_smul_smul₀ (z a ha)]⟩
  rw [map_one, one_mulVec] at a1
  obtain ⟨A, rfl⟩ := isNonarchimedeanIff a1
  have e : ofRealIdentity c = ofRealIdentity (exp (ad D.L ℝ A)) * exp (ad D.L ℂ Z) := d.ext fun a ha v ev => by
    rw [← mulVec_mulVec, z2Impl a v ev, mulVec_smul, expIdentity_102, a2 a v ev, smul_smul, ← Complex.exp_add, sub_add_cancel, (hφ a ha).1, ev]
  have e' : exp (ad D.L ℂ Z) = ofRealIdentity (exp (-ad D.L ℝ A) * c) := by
    rw [map_mul, e, ← mul_assoc, ← map_mul, mul_eq_one_comm.1 (expEqOne_2 (ad D.L ℝ A)), map_one, one_mul]
  have h : D.y₀ ∈ D.X := mem_connectedComponentIn D.mem
  have cm := expIdentity_195 t1 z1Impl
  rw [e', starRingEndIdentity_14, ← map_mul, ← map_mul] at cm
  obtain ⟨x, hx⟩ := expIdentity_184 D.mem z1Impl (e' ▸ (comapIdentityEqOfReal _ _).symm.trans (congrArg comapIdentity (aevalEqU gp h
    ((detMulMulVecMulVec (matrixMapNegEq (L := D.L) A ▸ expMembership_2 D _) r).2 _ h) (by rw [mulVec_mulVec, injectiveInProof_51 cm, ← mulVec_mulVec, matrixEqY]))))
  rw [hx, ← map_mul] at e
  exact o (injectiveInProof_51 e ▸ ((gp D).2.2.1 _ ((gp D).2.1 A)).2.2 _ ((gp D).2.1 x))

theorem matrixMembership_14 {α : FlipCondition D.n ℚ} {q : ℕ} (i : D.subsemiringDep D α) (c : q.Coprime 3) (h : IsIntegral ℤ (((q : ℚ) / 3) • (α - 1))) :
    matrixInProof_6 α ∈ subgroupInProof_4 D := by
  obtain ⟨p, p1, p2⟩ := h
  have wittVector : ∀ b : ℂ, IsIntegral ℤ b → 1 + 3 * b ≠ 0 := fun b hb => by
    simpa using (GaloisActionOnPoints.IsEpiEqMk'IffMulEqTheory.isUnitInProof_48 1 (by norm_num) b hb).ne_zero
  have i3Impl : IsIntegral ℤ (3 : ℂ) := by simpa using isIntegral_algebraMap (R := ℤ) (A := ℂ) (x := 3)
  let T : Subgroup ℂˣ := {
    carrier := {u | ∃ a b : ℂ, IsIntegral ℤ a ∧ IsIntegral ℤ b ∧ u * (1 + 3 * b) = 1 + 3 * a}
    one_mem' := ⟨0, 0, isIntegral_zero, isIntegral_zero, one_mul _⟩
    mul_mem' := fun {u v} ⟨a, b, ha, hb, e⟩ ⟨a', b', ha', hb', e'⟩ => ⟨_, _, (ha.add ha').add (i3Impl.mul (ha.mul ha')),
      (hb.add hb').add (i3Impl.mul (hb.mul hb')), by
        rw [Units.val_mul]; linear_combination (v * (1 + 3 * b')) * e + (1 + 3 * a) * e'⟩
    inv_mem' := fun ⟨a, b, ha, hb, e⟩ => ⟨b, a, hb, ha, by rw [← e, Units.inv_mul_cancel_left]⟩ }
  obtain ⟨m, hm⟩ : ∃ m : ℕ, q ^ 2 = 1 + 3 * m := ⟨q ^ 2 / 3, by
    have := (Nat.coprime_comm.trans Nat.prime_three.coprime_iff_not_dvd).1 c
    have : q % 3 = 1 ∨ q % 3 = 2 := by omega
    have : q ^ 2 % 3 = 1 := by rcases this with h | h <;> simp [Nat.pow_mod, h]
    omega⟩
  have hm' : (q : ℂ) ^ 2 = 1 + 3 * m := by exact_mod_cast hm
  have r : StarCastGtCondition D (matrixInProof_6 α) := ⟨⟨by
    have : α.det ≠ 0 := ((isUnit_iff_isUnit_det α).1 (linearIndependent_rows_iff_isUnit.1 (by
      rw [linearIndependent_iff_card_eq_finrank_span, Fintype.card_fin]
      exact i.1.symm.trans (rank_eq_finrank_span_row α)))).ne_zero
    exact IsUnit.mk0 _ fun z => this (Rat.cast_eq_zero.1 (((Rat.castHom ℝ).map_det α).trans z)), matrixIdentity_14 i.2.2⟩, i.2.2.2⟩
  refine detNePow gp T (fun u ⟨a, b, ha, hb, e⟩ d d0 o => ?_) (P := {c | Polynomial.aeval (((q : ℝ) / 3) • (c - 1)) p = 0})
    (isClosed_eq (p.continuous_aeval.comp ((continuous_sub_right 1).const_smul ((q : ℝ) / 3))) continuous_const)
    (fun c (hc : _ = _) u u' e => ?_) (fun c (hc : _ = _) a ⟨v, z, e⟩ => ?_) r (AutomorphicForms.P.fderivIdentityMulNonsingInv r) ?_
  · obtain rfl := GaloisActionOnPoints.IsEpiEqMk'IffMulEqTheory.optionEquivLeftEqZero_2 d d0 a b ha hb (by rw [← e, mul_pow, ← Units.val_pow_eq_pow_val, o, Units.val_one, one_mul])
    exact Units.ext (mul_right_cancel₀ (wittVector a ha) (e.trans (one_mul _).symm))
  · have e' := mul_eq_one_comm.1 e
    let f : FlipCondition D.n ℝ →+* FlipCondition D.n ℝ := ⟨⟨⟨fun A => u * A * u', by rw [mul_one, e]⟩, fun A B => by
      linear_combination (norm := noncomm_ring) -u * A * e' * B * u'⟩, by simp, fun A B => by noncomm_ring⟩
    have := Polynomial.aeval_algHom_apply f.toIntAlgHom (((q : ℝ) / 3) • (c - 1)) p
    rw [hc, map_zero] at this
    refine Eq.trans (congrArg (Polynomial.aeval · p) ?_) this
    change _ = u * _ * u'
    rw [mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul, mul_one, e]
  · have := Polynomial.aeval_algHom_apply (ofRealIdentity (n := D.n)).toIntAlgHom (((q : ℝ) / 3) • (c - 1)) p
    rw [hc, map_zero] at this
    have e2 := polynomialIdentity_3 (c := ofRealIdentity (((q : ℝ) / 3) • (c - 1))) (a := q / 3 * (a - 1)) (v := v) (by
      rw [show ofRealIdentity (((q : ℝ) / 3) • (c - 1)) = ((q : ℂ) / 3) • ofRealIdentity (c - 1) from Matrix.ext fun _ _ => by simp, map_sub, map_one,
        smul_mulVec, sub_mulVec, one_mulVec, e, mul_smul, sub_smul, one_smul]) p
    have b : IsIntegral ℤ ((q : ℂ) / 3 * (a - 1)) := ⟨p, p1, (smul_eq_zero.1 (e2.symm.trans
      ((congrArg (· *ᵥ v) this).trans (zero_mulVec v)))).resolve_right z⟩
    have b' := (isIntegral_natCast (R := ℤ) (B := ℂ) m).add ((isIntegral_natCast q).mul b)
    have e3Impl : a * (1 + 3 * m) = 1 + 3 * (m + q * (q / 3 * (a - 1))) := by linear_combination (1 - a) * hm'
    exact ⟨Units.mk0 a (left_ne_zero_of_mul (e3Impl ▸ wittVector _ b')), ⟨_, _, b', isIntegral_natCast m, e3Impl⟩, rfl⟩
  · have := Polynomial.aeval_algHom_apply (Rat.castHom ℝ).mapMatrix.toIntAlgHom (((q : ℚ) / 3) • (α - 1)) p
    rw [(Polynomial.aeval_def _ p).trans p2, map_zero] at this
    refine Eq.trans (congrArg (Polynomial.aeval · p) (Matrix.ext fun i j => ?_)) this
    by_cases h : i = j <;> simp [matrixInProof_6, h]

theorem matrixIdentity_63 : InvariantKernel.ElimInrGroundCondition := fun _ _ _ i c h _ _ w => w _ (matrixMembership_14 gp i c h)
theorem withLpEqStar : FixedLocusForms.SubsemiringDepCoprimeCondition ∧ InvariantKernel.SubsemiringDepCoprimeCondition := ⟨fun _ _ _ _ => matrixMembership_14 gp, fun D α q _ _ i c h => matrixMembership_14 gp i c (by
  choose k hk using h
  have := (Algebra.IsIntegral.isIntegral (R := ℤ) (of fun i j => ((α - 1) i j / 3).num * k i j : FlipCondition D.n ℤ)).map
    (Int.castRingHom ℚ).mapMatrix.toIntAlgHom
  convert this using 1
  ext i j
  have e := Rat.mul_den_eq_num ((α - 1) i j / 3)
  have e' : (q : ℚ) = _ * _ := (congrArg Nat.cast (hk i j)).trans (Nat.cast_mul _ _)
  change _ * _ = ((_ * _ : ℤ) : ℚ)
  push_cast
  rw [← e]
  linear_combination (α - 1) i j / 3 * e')⟩
end PureShimura.ArithmeticBoundConditionCondition
