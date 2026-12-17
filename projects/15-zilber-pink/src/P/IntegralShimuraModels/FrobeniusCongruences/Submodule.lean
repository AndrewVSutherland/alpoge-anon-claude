import P.IntegralShimuraModels.FrobeniusCongruences.ReprConsVal
import P.PureShimuraVarieties.LieLattices.SubmoduleMatrixBinaryPolynomial
import P.IntegralShimuraModels.AutomorphicGradedModel.MatrixEqCard
import P.PureShimuraVarieties.LieLattices.ScalarColumnImage
import P.PureShimuraVarieties.ShimuraDatumOperations.Coord

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace PureShimura.IntegralExpansions.isAlgebraicInProof_150
open Matrix Set PureShimura.L PureShimura.GradedRingModels PureShimura.GradedRingModels.subgroupInProof
variable {D : Dt} {T : subgroupInProof} (o : SubgroupMatRangeMatData T D) {y : MatrixMvPolynomialCondition D.n ℝ} {f : T.R} {j : ℕ}

theorem adjoinIff (y : MatrixMvPolynomialCondition D.n ℝ) : matrixInProof_3.algebraicIndependentEqZero (1 : FlipCondition D.n ℚ) y = y := (congrArg (· *ᵥ y) matrixEqOne).trans (one_mulVec y)
theorem differentiableAtInProof_3 (h : T.matrixInProof_16 j f) : D.OpensDifferentiableAtToMulData fun y => T.ev (o.sec y) f := by
  obtain ⟨A, a, b⟩ := T.idealMembership_2 f
  obtain ⟨M, m, c⟩ := (o.op A).1 a
  exact ((o.isHomogeneousIdentity M j _ m).2 ⟨1, 1, fun _ => f, fun _ => ⟨h, fun g γ u e => b g (c g γ u e)⟩, fun y _ => by simp⟩).1.1
theorem ringHomEqSupport (h : T.matrixInProof_16 j f) (s : ℂˣ) (x) : T.ev (s • x) f = s.1 ^ j * T.ev x f := h s x
theorem stepMembershipMem (x) : o.pr x ∈ D.X := o.im.1.le ⟨x, rfl⟩
theorem surjectiveSymmApplyApplyEq (s : ℂˣ) (x) : o.pr (s • x) = o.pr x := ((o.im.2 _ _).2 ⟨s, rfl⟩).symm
theorem xEqSec (x) : ∃ s : ℂˣ, x = s • o.sec (o.pr x) := (o.im.2 _ _).1 (o.sc _ (stepMembershipMem o x)).1
theorem valueNeZero_33 (m : T.AlgebraicNumbersMatrixIntermediate) {x} {s : ℂ} {w : m.κ → ℂ} (h : ∀ i, T.ev x (m.z i) = s * w i) : s ≠ 0 := fun z =>
  (m.imm x).choose_spec.1 (by rw [map_mul, h, z, zero_mul, zero_mul])

section
variable {R : Type} [Field R] {x : MatrixMvPolynomialCondition D.n R}
variable (D) in
def submoduleMatrix_23 (x : MatrixMvPolynomialCondition D.n R) : FlipCondition D.n R := (1 - ad D.L R x)⁻¹ * (1 + ad D.L R x)
variable (D) in
def submoduleInProof (R : Type) [Field R] : Set (MatrixMvPolynomialCondition D.n R) := {x | (1 - ad D.L R x).det * (1 + ad D.L R x).det ≠ 0}
theorem submoduleMembership_180 (h : x ∈ submoduleInProof D R) : -x ∈ submoduleInProof D R := by
  rwa [submoduleInProof, mem_setOf, matrixMapNegEq, sub_neg_eq_add, ← sub_eq_add_neg, mul_comm]
theorem commuteInProof_36 (h : x ∈ submoduleInProof D R) {w : FlipCondition D.n R} (c : Commute (ad D.L R x) w) : Commute (1 - ad D.L R x)⁻¹ w := by
  have u := (left_ne_zero_of_mul h).isUnit
  have := congrArg (fun M => (1 - ad D.L R x)⁻¹ * M * (1 - ad D.L R x)⁻¹) ((Commute.one_left w).sub_left c).eq
  simp only [← mul_assoc, nonsing_inv_mul _ u, one_mul] at this
  rw [mul_assoc, mul_nonsing_inv _ u, mul_one] at this
  exact this.symm
theorem submoduleMatrixEqOne (h : x ∈ submoduleInProof D R) : submoduleMatrix_23 D x * submoduleMatrix_23 D (-x) = 1 := by
  rw [submoduleMatrix_23, submoduleMatrix_23, matrixMapNegEq, sub_neg_eq_add, ← sub_eq_add_neg, mul_assoc, mul_nonsing_inv_cancel_left _ _ (right_ne_zero_of_mul h).isUnit,
    nonsing_inv_mul _ (left_ne_zero_of_mul h).isUnit]
theorem submoduleMatrix_78 {𝔱} (ρ : SubmoduleMatrixCondition D 𝔱) (φ : R →+* ℂ) (h : x ∈ submoduleInProof D R) : L.MvPolynomialIsHomogeneousCondition D.L (submoduleMatrix_23 D x) := fun u => ext_iff_mulVec.2 fun v => by
  have n := (left_ne_zero_of_mul h).isUnit
  have e : ∀ w, submoduleMatrix_23 D x *ᵥ (1 - ad D.L R x) *ᵥ w = (1 + ad D.L R x) *ᵥ w := fun w => by
    rw [submoduleMatrix_23, (commuteInProof_36 h ((Commute.one_right _).add_right (.refl _))).eq, mulVec_mulVec, nonsing_inv_mul_cancel_right _ _ n]
  have s : ∀ w, ∃ w', (1 - ad D.L R x) *ᵥ w' = w := fun w => ⟨_⁻¹ *ᵥ w, by rw [mulVec_mulVec, mul_nonsing_inv _ n, one_mulVec]⟩
  obtain ⟨⟨u, rfl⟩, v, rfl⟩ := And.intro (s u) (s v)
  have z : ad D.L R x *ᵥ ad D.L R (ad D.L R x *ᵥ u) *ᵥ ad D.L R x *ᵥ v = 0 := funext fun i => (map_eq_zero φ).1 (by
    have := valuationSubringArithmeticAction.starRingEndEqNorm (e := ρ.e) ρ.wt (φ ∘ x) (φ ∘ u) (φ ∘ v)
    simp only [SubmoduleCondition_4.colIdentityEqAlgebraMap] at this
    exact congrFun this i)
  have t : (1 + ad D.L R x) *ᵥ ad D.L R ((1 - ad D.L R x) *ᵥ u) *ᵥ (1 - ad D.L R x) *ᵥ v =
      (1 - ad D.L R x) *ᵥ ad D.L R ((1 + ad D.L R x) *ᵥ u) *ᵥ (1 + ad D.L R x) *ᵥ v := by
    simp only [add_mulVec, sub_mulVec, one_mulVec, addIdentity_2, subIdentity, mulVec_add, mulVec_sub, z, arithmeticEqMvPolynomial (L := D.L) x u v]
    abel
  rw [← mulVec_mulVec, ← mulVec_mulVec, e, e, submoduleMatrix_23, ← mulVec_mulVec, t, mulVec_mulVec, nonsing_inv_mul _ n, one_mulVec]
end
theorem submoduleEqSubmoduleMatrix {x : MatrixMvPolynomialCondition D.n ℚ} (h : isAdicCompleteIdeal x ∈ submoduleInProof D ℝ) : x ∈ submoduleInProof D ℚ ∧ matrixInProof_4 (submoduleMatrix_23 D x) = submoduleMatrix_23 D (isAdicCompleteIdeal x) := by
  have a : 1 - ad D.L ℝ (isAdicCompleteIdeal x) = (Rat.castHom ℝ).mapMatrix (1 - ad D.L ℚ x) := by rw [map_sub, map_one, matrixIdentity_12]; rfl
  have b : 1 + ad D.L ℝ (isAdicCompleteIdeal x) = (Rat.castHom ℝ).mapMatrix (1 + ad D.L ℚ x) := by rw [map_add, map_one, matrixIdentity_12]; rfl
  have c : x ∈ submoduleInProof D ℚ := fun z => h (by rw [a, b, ← RingHom.map_det, ← RingHom.map_det, ← map_mul, z, map_zero])
  refine ⟨c, ?_⟩
  rw [submoduleMatrix_23, submoduleMatrix_23, a, b, inv_eq_left_inv ((map_mul (Rat.castHom ℝ).mapMatrix (1 - ad D.L ℚ x)⁻¹ _).symm.trans (by
    rw [nonsing_inv_mul _ (left_ne_zero_of_mul c).isUnit, map_one])), ← map_mul]
  rfl
theorem continuousInProof_11 : Continuous (ad D.L ℝ) := (SubmoduleCondition_4.matrixInProof_14 D.L ℝ).continuous_of_finiteDimensional
theorem continuousOnGtSubmoduleMatrix (y : MatrixMvPolynomialCondition D.n ℝ) : ContinuousOn (fun x => submoduleMatrix_23 D x *ᵥ y) (submoduleInProof D ℝ) := by
  simp only [submoduleMatrix_23, inv_def, Ring.inverse_eq_inv', Matrix.smul_mul, smul_mulVec]
  exact ((continuous_const.sub continuousInProof_11).matrix_det.continuousOn.inv₀ fun x h => left_ne_zero_of_mul h).smul
    (((continuous_const.sub continuousInProof_11).matrix_adjugate.matrix_mul (continuous_const.add continuousInProof_11)).matrix_mulVec
      continuous_const).continuousOn
theorem connectedComponentInMembership : (0 : MatrixMvPolynomialCondition D.n ℝ) ∈ connectedComponentIn (submoduleInProof D ℝ) 0 := mem_connectedComponentIn (by simp [submoduleInProof, valueEqZero])
theorem submoduleMatrixMembership_8 {𝔱} (ρ : SubmoduleMatrixCondition D 𝔱) (h : y ∈ D.X) {x} (a : x ∈ connectedComponentIn (submoduleInProof D ℝ) 0) : submoduleMatrix_23 D x *ᵥ y ∈ D.X :=
  have s := connectedComponentIn_subset (submoduleInProof D ℝ) 0
  (connectedComponentIn_eq h).ge ((isPreconnected_connectedComponentIn.image _ ((continuousOnGtSubmoduleMatrix y).mono s)).subset_connectedComponentIn
    (F := pts D.L) ⟨0, connectedComponentInMembership, by simp [submoduleMatrix_23, valueEqZero]⟩ (image_subset_iff.2 fun x b => MvPolynomialIsHomogeneousCondition.pts (submoduleMatrix_78 ρ Complex.ofRealHom (s b)) (submoduleMatrixEqOne (s b))
      (connectedComponentIn_subset _ _ h)) ⟨x, a, rfl⟩)
theorem connectedComponentInMembership_7 {x} (a : x ∈ connectedComponentIn (submoduleInProof D ℝ) 0) : -x ∈ connectedComponentIn (submoduleInProof D ℝ) 0 :=
  (isPreconnected_connectedComponentIn.image _ continuous_neg.continuousOn).subset_connectedComponentIn (F := submoduleInProof D ℝ)
    ⟨0, connectedComponentInMembership, neg_zero⟩ (image_subset_iff.2 fun _ b => submoduleMembership_180 (connectedComponentIn_subset _ _ b)) ⟨_, a, rfl⟩
theorem existsMatrixSubmoduleMatrix {𝔱} (ρ : SubmoduleMatrixCondition D 𝔱) {x} (a : isAdicCompleteIdeal x ∈ connectedComponentIn (submoduleInProof D ℝ) 0) : ∃ d, matrixInProof_3.DenEqvCondition D D d (submoduleMatrix_23 D x) := by
  have s := connectedComponentIn_subset (submoduleInProof D ℝ) 0
  have h : ∀ x, isAdicCompleteIdeal x ∈ connectedComponentIn (submoduleInProof D ℝ) 0 → D.Hom D (submoduleMatrix_23 D x) := fun x a =>
    ⟨submoduleMatrix_78 ρ (Rat.castHom ℂ) (submoduleEqSubmoduleMatrix (s a)).1, fun y b => (congrArg (· *ᵥ y ∈ D.X) (submoduleEqSubmoduleMatrix (s a)).2).mpr (submoduleMatrixMembership_8 ρ b a)⟩
  have i := submoduleMatrixEqOne (submoduleEqSubmoduleMatrix (s a)).1
  have k : ∀ (t : ℚ) (d : ℕ), t.den ∣ d → (d * t).den = 1 := by
    rintro t _ ⟨s, rfl⟩
    rw [Nat.cast_mul, mul_right_comm, Rat.den_mul_eq_num, ← Int.cast_natCast, ← Int.cast_mul, Rat.den_intCast]
  refine ⟨∏ q : _ × _, (submoduleMatrix_23 D x q.1 q.2).den * (submoduleMatrix_23 D (-x) q.2 q.1).den, Finset.prod_pos fun q _ =>
    mul_pos (Rat.den_pos _) (Rat.den_pos _), h x a, _, h (-x) (mem_of_eq_of_mem (funext fun _ => Rat.cast_neg _) (connectedComponentInMembership_7 a)),
      mul_eq_one_comm.1 i, i, fun i j => ?_⟩
  have := Finset.dvd_prod_of_mem (fun q : _ × _ => (submoduleMatrix_23 D x q.1 q.2).den * (submoduleMatrix_23 D (-x) q.2 q.1).den) (Finset.mem_univ (i, j))
  exact ⟨k _ _ ((dvd_mul_right _ _).trans this), k _ _ ((dvd_mul_left _ _).trans this)⟩

theorem idealIdentityIdentity_6 (a2 : SiegelModularVarieties.F.SubfieldCountableCondition_2) (hc : Lie.PtsBijOnCondition) (lieClosure : F.LieClosureCondition) (mkHu : F.CardMvPolynomialCondition) (ho : mvPolynomialInProof_2.CastGtContinuousOnCondition) : RationalPointAlgebraicNumbers_2 := fun D 𝔱 ρ C M T o m ⟨b, _⟩ M0 M3Impl is => by
  have y0Impl := b.1.1
  have mt : D.subDep D.y₀ ≤ 𝔱 := sInf_le b.1.2
  obtain ⟨a, e, v, -⟩ := is.aevalIdentity_18
  obtain ⟨s, v⟩ := v (o.sec D.y₀)
  rw [adjoinIff, (o.sc _ y0Impl).1] at v
  obtain ⟨k, mvPolynomialInProof : C.θ M D.y₀ k ≠ 0⟩ := Function.ne_iff.1 ((C.base M M0 M3Impl).1.model.ne _ y0Impl)
  have p := (surjectiveSymmApplyApplyEq o (Units.mk0 _ (mul_ne_zero (valueNeZero_33 m v) (pow_ne_zero (a + 1) mvPolynomialInProof)))⁻¹ _).trans (o.sc _ y0Impl).1
  refine ⟨_, p, fun i => ?_, fun d f differentiableOnGtEval h => by_contra fun pairIdentity => ?_⟩
  · refine (congrArg (· ∈ AlgebraicNumbersImpl) ?_).mp (prod_mem (t := Finset.univ) fun j _ => AdelicGaloisAction.ShimuraDatumOperations.existsSubfieldClosure a2 lieClosure mkHu C M0 M3Impl
      ⟨y0Impl, Submodule.span_eq_bot.2 (by rintro _ ⟨u, d, w, f, rfl⟩; exact (b.2.1 u).1 (mt d) w (mt f))⟩ (e i j) k)
    have := valueNeZero_33 m v
    rw [ringHomEqSupport (m.z1Impl i), v, Finset.prod_div_distrib]
    simp
    field_simp
  generalize (_ : ℂˣ) • o.sec D.y₀ = x at p h
  have constantCoeffEqAdd := connectedComponentIn_subset (submoduleInProof D ℝ) 0
  have z := EqOn.of_subset_closure (f := fun u => T.ev (o.sec (submoduleMatrix_23 D u *ᵥ D.y₀)) f) (g := fun _ => 0)
    (s := connectedComponentIn (submoduleInProof D ℝ) 0 ∩ range isAdicCompleteIdeal) (by
    rintro _ ⟨u, w, rfl⟩
    obtain ⟨g, q⟩ := (o.inj.2 _).2 (existsMatrixSubmoduleMatrix ρ u)
    have c : Commute (ad D.L ℚ w) (matrixInProof_3.isAlgebraicIff ρ.ω) := Commute.sum_left _ _ _ fun i _ => Commute.smul_left (by
      have := congrArg (Int.castRingHom ℚ).mapMatrix (ρ.cenImpl.2.1 (Pi.single i 1))
      rw [map_mul, map_mul, show ad D.L ℤ (Pi.single i 1) = D.L.c i by simp [ad, Pi.single_apply]; rfl] at this
      exact this.symm) _
    have := h g (q ▸ (commuteInProof_36 (submoduleEqSubmoduleMatrix (constantCoeffEqAdd u)).1 c).mul_left ((Commute.one_left _).add_left c))
    obtain ⟨r, t⟩ := xEqSec o (g • x)
    rw [t, ringHomEqSupport differentiableOnGtEval, o.eqv, p, q, show matrixInProof_3.algebraicIndependentEqZero (submoduleMatrix_23 D w) D.y₀ = _ from congrArg (· *ᵥ D.y₀) (submoduleEqSubmoduleMatrix (constantCoeffEqAdd u)).2] at this
    exact (mul_eq_zero.1 this).resolve_left (pow_ne_zero _ r.ne_zero))
    ((((ho D).2.1 _ (differentiableAtInProof_3 o differentiableOnGtEval)).1).comp ((continuousOnGtSubmoduleMatrix _).mono constantCoeffEqAdd) fun u => submoduleMatrixMembership_8 ρ y0Impl) continuousOn_const inter_subset_left
    (Dense.open_subset_closure_inter (s := range isAdicCompleteIdeal) (DenseRange.piMap fun _ => Rat.denseRange_cast) (IsOpen.connectedComponentIn (F := submoduleInProof D ℝ)
      (isOpen_ne_fun ((continuous_const.sub continuousInProof_11).matrix_det.mul (continuous_const.add continuousInProof_11).matrix_det) continuous_const)))
  refine (T.ind {f} (LinearIndepOn.singleton pairIdentity)).ne_zero (mem_singleton f) (funext fun x => ?_)
  obtain ⟨h1, h2, -⟩ := hc _ _ _ D.mem
  obtain ⟨r, t⟩ := xEqSec o x
  obtain ⟨u, u1, primrecGtUnpair⟩ := h1.surjOn (stepMembershipMem o x)
  show T.ev x f = 0
  rw [t, ringHomEqSupport differentiableOnGtEval, ← primrecGtUnpair]
  refine mul_eq_zero_of_right _ (z (h2.isPreconnected.subset_connectedComponentIn ⟨zero_mem _, ?_⟩ (fun w q => ?_) u1))
  · rw [valueEqZero, sq, mul_zero, sub_zero, mul_one]; exact D.mem.2
  · have := q.2.det_pos.ne'
    rw [show 1 - ad D.L ℝ w ^ 2 = (1 - ad D.L ℝ w) * (1 + ad D.L ℝ w) by noncomm_ring, det_mul, det_mul] at this
    exact right_ne_zero_of_mul this
end PureShimura.IntegralExpansions.isAlgebraicInProof_150
