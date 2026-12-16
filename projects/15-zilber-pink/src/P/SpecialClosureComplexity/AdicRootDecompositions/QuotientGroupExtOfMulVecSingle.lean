import P.SpecialClosureComplexity.AdicCongruenceSubgroups.FactorizationGeneralLinearGroup
import P.PureShimuraVarieties.GaloisActionOnPoints.BijDenNeZero
import P.PureShimuraVarieties.GeneralPosition.ToFunLie
import P.PureShimuraVarieties.HermitianSymmetricDomains.CanonicalHeights
import P.InvariantKernelsAndNorms.InvariantDistanceBounds.TendstoUniformlyOnHasSum

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace PureShimura.AdicIndexBounds.Ab
open Matrix
open L (MvPolynomialIsHomogeneousCondition idealIdentity canonicalHeights)
open SubgroupZModCondition (MvPolynomialIsHomogeneousCondition_2 isAlgebraicIff)
open W (aevalIff_2 RankMatrixCondition IsStarProjectionCondition)
open SpecialClosureComplexity (MatrixZModCondition SubmoduleSubmoduleCondition IntermediateFieldSubmoduleMatrixData endInProof_3 matrixInProof_16 finiteDimensionalAdjoin linearMapKer heightLeFinrank_4 MatrixDepGtCondition MemPtsSubMembershipCondition_2 SubmoduleCompletionBaseCondition)
open AutomorphicForms (BasisAevalIdentityCondition)
variable {D : Dt} {Γ : Subgroup (memPts D.n)} {M N d d' : ℕ} {x y : MatrixMvPolynomialCondition D.n ℝ} {U : CoeffConstantZeroCondition D.n} {a g : subalgebraInProof_2 D.n} {γ : memPts D.n}
  {Ξ hyInProof_2 : Set (MatrixMvPolynomialCondition D.n ℝ)} {δ : subalgebraInProof_2 D.n × subalgebraInProof_2 D.n}

theorem aevalIffIdentity (g h : subalgebraInProof_2 D.n) (y : MatrixMvPolynomialCondition D.n ℝ) : aevalIff_2 (g * h).1 y = aevalIff_2 g.1 (aevalIff_2 h.1 y) :=
  (congrArg (· *ᵥ y) (L.mulIdentity_4 g.1 h.1)).trans (mulVec_mulVec _ _ _).symm
theorem aevalIffEqY_2 (y : MatrixMvPolynomialCondition D.n ℝ) : aevalIff_2 (1 : subalgebraInProof_2 D.n).1 y = y := (congrArg (· *ᵥ y) L.matrixEqOne).trans (one_mulVec y)
theorem aevalIffEqY (g : subalgebraInProof_2 D.n) (y : MatrixMvPolynomialCondition D.n ℝ) : aevalIff_2 g⁻¹.1 (aevalIff_2 g.1 y) = y := by rw [← aevalIffIdentity, inv_mul_cancel, aevalIffEqY_2]
theorem matrixEqIdealIdentity_3 (γ : memPts D.n) : matrixInProof_4 (existsIsUnitFactorial γ).1 = idealIdentity ℝ γ := Matrix.ext fun _ _ => Rat.cast_intCast _
theorem aevalIffEqArithmeticAction_3 (γ : memPts D.n) (y : MatrixMvPolynomialCondition D.n ℝ) : aevalIff_2 (existsIsUnitFactorial γ).1 y = arithmeticAction γ y := congrArg (· *ᵥ y) (matrixEqIdealIdentity_3 γ)
theorem topEqAlg (h : D.Hom D g.1) : D.subsemiringDep D g.1 := ⟨(rank_of_isUnit _ g.isUnit).trans (Fintype.card_fin _), rfl, h⟩
def subgroupSubalgebra (D : Dt) : Subgroup (subalgebraInProof_2 D.n) where
  carrier := {g | D.Hom D g.1}
  one_mem' := ⟨fun x => by simp, fun y m => Set.mem_of_eq_of_mem (aevalIffEqY_2 y) m⟩
  mul_mem' a b := ⟨MvPolynomialIsHomogeneousCondition.mul a.1 b.1, fun y m => Set.mem_of_eq_of_mem (aevalIffIdentity _ _ y) (a.2 _ (b.2 y m))⟩
  inv_mem' {g} a := ⟨MvPolynomialIsHomogeneousCondition.fderivIdentity a.1 g.mul_inv, fun y m => by
    obtain ⟨z, b, rfl⟩ := (L.bijectiveSubsetMatrix (topEqAlg a)).2 m
    exact Set.mem_of_eq_of_mem (aevalIffEqY g z) b⟩
theorem diagonalLePow : Q D ≤ subgroupSubalgebra D := inf_le_right.trans ((Subgroup.closure_le _).2 subset_rfl)
theorem subMembershipLePow (h : M ∣ N) : D.subMembership N ≤ D.subMembership M :=
  Subgroup.closure_mono fun _ a => ⟨a.1, fun i j => (Int.natCast_dvd_natCast.2 h).trans (a.2 i j)⟩
theorem arithmeticActionMembership (h : γ ∈ D.subMembership M) (m : y ∈ D.X) : arithmeticAction γ y ∈ D.X := (((canonicalHeights D M).1 γ).1 h).1.2.le ⟨y, m, rfl⟩

def subgroupRingAut (δ : subalgebraInProof_2 D.n × subalgebraInProof_2 D.n) (y : MatrixMvPolynomialCondition D.n ℝ) : Prop := aevalIff_2 δ.1.1 y = y ∧ aevalIff_2 δ.2.1 y = y
def matrixIdentity_10 (δ : subalgebraInProof_2 D.n × subalgebraInProof_2 D.n) : Fin 2 → FlipCondition D.n ℚ := ![δ.1.1, δ.2.1]
theorem subgroupRingAut.cjImpl (h : subgroupRingAut δ y) (g : subalgebraInProof_2 D.n) : subgroupRingAut (g * δ.1 * g⁻¹, g * δ.2 * g⁻¹) (aevalIff_2 g.1 y) :=
  ⟨by rw [aevalIffIdentity, aevalIffIdentity, aevalIffEqY, h.1], by rw [aevalIffIdentity, aevalIffIdentity, aevalIffEqY, h.2]⟩
theorem mulActionIff {v : MatrixMvPolynomialCondition D.n ℚ} : v ∈ linearMapKer (matrixIdentity_10 δ) ↔ ∀ j, matrixIdentity_10 δ j *ᵥ v = v := by
  simp only [linearMapKer, Submodule.mem_iInf, LinearMap.mem_ker, mulVecLin_apply, sub_mulVec, one_mulVec, sub_eq_zero]
theorem aevalIffEqY_3 {α : FlipCondition D.n ℚ} (h : ∀ v ∈ U, α *ᵥ v = v) (m : y ∈ submoduleInProof_2 U) : aevalIff_2 α y = y :=
  (L.submoduleIff (W := LinearMap.eqLocus (matrixInProof_4 α).mulVecLin .id)).2 (fun v a => (L.matrixIdentity_8 _ v).trans (congrArg isAdicCompleteIdeal (h v a))) m
theorem submoduleIff_37 : y ∈ submoduleInProof_2 (linearMapKer (matrixIdentity_10 δ)) ↔ subgroupRingAut δ y :=
  ⟨fun h => ⟨aevalIffEqY_3 (fun _ a => mulActionIff.1 a 0) h, aevalIffEqY_3 (fun _ a => mulActionIff.1 a 1) h⟩, fun h => L.toRMemSubmodule.2 fun φ => mulActionIff.2
    (Fin.forall_fin_two.2 ⟨(L.matrixIdentity_24 φ _ y).symm.trans (congrArg (φ ∘ ·) h.1), (L.matrixIdentity_24 φ _ y).symm.trans (congrArg (φ ∘ ·) h.2)⟩)⟩
theorem submoduleSubmoduleIff_3 (h : subgroupRingAut δ x) : y ∈ D.submoduleSubmodule (linearMapKer (matrixIdentity_10 δ)) x ↔ y ∈ D.X ∧ subgroupRingAut δ y :=
  and_congr_right fun _ => (Submodule.sub_mem_iff_left _ (submoduleIff_37.2 h)).trans submoduleIff_37
theorem submoduleInfEqRight (h : x ∈ D.X) : D.SubSubmoduleCondition ⊤ x := ⟨h, fun _ _ _ _ => trivial, fun _ _ => L.yMemSubmodule⟩
theorem submoduleIdentity_195 : submoduleInProof_2 ⊤ ⊓ D.pp x = D.pp x := inf_eq_right.2 fun _ _ => L.yMemSubmodule
theorem formsLtDim (s : IsStarProjectionCondition D) (h : a ∈ subgroupSubalgebra D) (a1 : a ≠ 1) (n : D.SubSubmoduleCondition U x) (f : ∀ v ∈ U, a.1 *ᵥ v = v) : D.minpolyIdentity U x < complexDimension D.L D.y₀ := by
  by_contra c
  have t := submoduleInfEqRight n.1
  have t0 := submoduleInfEqRight (AutomorphicForms.P.mvPolynomialEqSum (D := D))
  have de : D.minpolyIdentity ⊤ D.y₀ = complexDimension D.L D.y₀ := by rw [Dt.minpolyIdentity, submoduleIdentity_195]; rfl
  have b := L.minpolyIdentityBound_2 t0 n.1
  have e : submoduleInProof_2 U ⊓ D.pp x = D.pp x := Submodule.eq_of_le_of_finrank_le inf_le_right (by
    have := L.finrankEqMinpolyIdentity t
    rw [submoduleIdentity_195] at this
    rw [this, L.finrankEqMinpolyIdentity n]; omega)
  obtain ⟨J, hJImpl⟩ : ∃ J, J = ad D.L ℝ x := ⟨_, rfl⟩
  have IdealCondition : J ^ 3 = -J := hJImpl ▸ (AutomorphicForms.P.mvPolynomialEqAeval n.1).1
  have minSqrt : matrixInProof_4 a.1 * J = J := ext_of_mulVec_single fun i => by
    rw [← mulVec_mulVec]
    exact aevalIffEqY_3 f (inf_eq_right.1 e ⟨_, by rw [hJImpl]; rfl⟩)
  have dec : ∀ z, ∃ k p, z = k + J *ᵥ p ∧ ad D.L ℝ k * J = J * ad D.L ℝ k := fun z => ⟨z + J *ᵥ J *ᵥ z, -(J *ᵥ z),
    by rw [mulVec_neg, add_neg_cancel_right], (sub_eq_zero.1 (by
      rw [hJImpl, ← L.mulIdentity_3, ← hJImpl, mulVec_add, mulVec_mulVec, mulVec_mulVec, ← pow_three', IdealCondition, neg_mulVec, add_neg_cancel, L.valueEqZero])).symm⟩
  obtain ⟨C, hC⟩ : ∃ C : Submodule ℝ (MatrixMvPolynomialCondition D.n ℝ), ∀ c, c ∈ C ↔ ad D.L ℝ c * J = 0 :=
    ⟨LinearMap.ker (LinearMap.mulRight ℝ J ∘ₗ L.matrixInProof_14 D.L ℝ), fun _ => Iff.rfl⟩
  obtain ⟨I, hI⟩ : ∃ I : CoeffConstantZeroCondition D.n, ∀ c, c ∈ I ↔ isAdicCompleteIdeal c ∈ C :=
    ⟨(C.restrictScalars ℚ).comap ((Algebra.linearMap ℚ ℝ).compLeft _), fun _ => Iff.rfl⟩
  rcases s.2 I (fun z c m => by
    obtain ⟨k, p, e1, e2⟩ := dec (isAdicCompleteIdeal z)
    rw [hI, hC] at m ⊢
    rw [← L.matrixIdentityMapNegEq_2, e1, L.addIdentity_2, add_mulVec, L.mulVecDotProductEq (J *ᵥ p), mulVec_mulVec, m, zero_mulVec, neg_zero, add_zero, L.mulIdentity_3, sub_mul,
      mul_assoc, mul_assoc, e2, ← mul_assoc (ad D.L ℝ (isAdicCompleteIdeal c)), m, mul_zero, zero_mul, sub_zero]) with rfl | rfl
  · refine a1 (Units.ext (ext_of_mulVec_single fun i => (sub_eq_zero.1 ((hI _).2 ((hC _).2 ?_))).trans (one_mulVec _).symm))
    obtain ⟨k, p, e1, e2⟩ := dec (isAdicCompleteIdeal (Pi.single i 1))
    rw [show ∀ u v : MatrixMvPolynomialCondition D.n ℚ, isAdicCompleteIdeal (u - v) = isAdicCompleteIdeal u - isAdicCompleteIdeal v from fun _ _ => funext fun _ => Rat.cast_sub _ _, ← L.matrixIdentity_8, e1, mulVec_add,
      mulVec_mulVec, minSqrt, add_sub_add_right_eq_sub, L.subIdentity, sub_mul, e2, sub_eq_zero, ← minSqrt, ← mul_assoc, ← L.matrixIdentity_14 h, mul_assoc, e2,
      mul_assoc]
  · have j2Impl := (hC x).1 (L.submoduleIff.2 (fun c m => (hI c).1 m) L.yMemSubmodule)
    rw [← hJImpl] at j2Impl
    rw [pow_three, j2Impl, mul_zero, zero_eq_neg, hJImpl] at IdealCondition
    have b' := L.minpolyIdentityBound_2 t t0.1
    have z := L.finrankEqMinpolyIdentity t0
    rw [Dt.minpolyIdentity.eq_1 D ⊤ x, submoduleIdentity_195, Dt.pp, IdealCondition, mulVecLin_zero, LinearMap.range_zero, finrank_bot] at b'
    rw [submoduleIdentity_195, Nat.le_zero.1 b', mul_zero, Submodule.finrank_eq_zero, Dt.pp, LinearMap.range_eq_bot] at z
    exact s.1 (L.xEqZero_2 D.mem (ext_of_mulVec_single fun i => by rw [zero_mulVec]; exact LinearMap.congr_fun z _))

theorem leRflElim : SubmoduleSubmoduleCondition D Γ ∅ 0 := ⟨0, Fin.elim0, Fin.elim0, Fin.elim0, le_rfl, fun i => i.elim0, fun _ m => m.elim⟩
theorem submoduleSubmodule_6 (h : SubmoduleSubmoduleCondition D Γ Ξ d) (s : hyInProof_2 ⊆ Ξ) (l : d ≤ d') : SubmoduleSubmoduleCondition D Γ hyInProof_2 d' :=
  let ⟨m, U, x, e, a, b, c⟩ := h; ⟨m, U, x, e, a.trans l, b, fun y n => c y (s n)⟩
theorem submoduleSubmodule_7 (h : IntermediateFieldSubmoduleMatrixData D Γ U x d) : SubmoduleSubmoduleCondition D Γ (fixedFieldMemIcc Γ (D.submoduleSubmodule U x)) d :=
  ⟨1, fun _ => U, fun _ => x, fun _ => d, by simp, fun _ => h, fun _ m => ⟨0, m⟩⟩
theorem appendAddCases (h : SubmoduleSubmoduleCondition D Γ Ξ d) (h' : SubmoduleSubmoduleCondition D Γ hyInProof_2 d') : SubmoduleSubmoduleCondition D Γ (Ξ ∪ hyInProof_2) (d + d') := by
  obtain ⟨m, U, x, e, a, b, c⟩ := h
  obtain ⟨m', U', x', e', a', b', c'⟩ := h'
  refine ⟨m + m', Fin.append U U', Fin.append x x', Fin.append e e', ?_, Fin.addCases (fun i => ?_) fun i => ?_, fun y n => n.elim
    (fun n => (c y n).elim fun i k => ⟨i.castAdd m', ?_⟩) fun n => (c' y n).elim fun i k => ⟨i.natAdd m, ?_⟩⟩ <;>
    simp only [Fin.sum_univ_add, Fin.append_left, Fin.append_right]
  all_goals first | exact k | exact add_le_add a a' | apply b | apply b'
theorem cardMembership_21 {ι : Type} (s : Finset ι) {F : ι → Set (MatrixMvPolynomialCondition D.n ℝ)} (h : ∀ i ∈ s, SubmoduleSubmoduleCondition D Γ (F i) d) :
    SubmoduleSubmoduleCondition D Γ {y | ∃ i ∈ s, y ∈ F i} (s.card * d) := by
  induction s using Finset.cons_induction with
  | empty => exact submoduleSubmodule_6 leRflElim (by simp) (Nat.zero_le _)
  | cons i s n k =>
    refine submoduleSubmodule_6 (appendAddCases (k fun j m => h j (Finset.mem_cons_of_mem m)) (h i (Finset.mem_cons_self _ _))) (fun y ⟨j, m, b⟩ => ?_)
      (by rw [Finset.card_cons, add_one_mul])
    exact (Finset.mem_cons.1 m).elim (fun e => .inr (e ▸ b)) fun m => .inl ⟨j, m, b⟩

variable (D) in
def mvPolynomialInProof_2 (W : Set (MatrixMvPolynomialCondition D.n ℝ)) : Subgroup (memPts D.n) where
  carrier := {γ | γ ∈ D.subMembership 3 ∧ arithmeticAction γ '' W = W}
  one_mem' := ⟨one_mem _, L.arithmeticActionEqEval W⟩
  mul_mem' a b := ⟨mul_mem a.1 b.1, by rw [L.arithmeticActionIdentity, b.2, a.2]⟩
  inv_mem' {γ} a := ⟨inv_mem a.1, (congrArg _ a.2.symm).trans (by rw [← L.arithmeticActionIdentity, inv_mul_cancel, L.arithmeticActionEqEval])⟩

variable (cn : BasisAevalIdentityCondition)
include cn
theorem ratLog (h : g ∈ subgroupSubalgebra D) {S : FlipCondition D.n ℤ} (e : g.1 = isAlgebraicIff (1 + 3 • S)) : g ∈ (D.subMembership 3).map existsIsUnitFactorial := by
  have k := congrArg det (MvPolynomialIsHomogeneousCondition.isKillingDistinct h.1 g.mul_inv)
  rw [det_mul, det_mul, det_transpose, mul_right_comm, mul_eq_right₀ (L.detNeZero D.mem), e, isAlgebraicIff, ← Int.cast_det, ← Int.cast_mul] at k
  have k' := Int.cast_injective (α := ℚ) (k.trans Int.cast_one.symm)
  obtain ⟨γ, e'⟩ := (isUnit_iff_isUnit_det _).2 ⟨⟨_, _, k', k'⟩, rfl⟩
  obtain rfl : existsIsUnitFactorial γ = g := Units.ext (by rw [e, ← e']; rfl)
  exact ⟨γ, Subgroup.subset_closure ⟨GaloisActionOnPoints.K.invMemNonunitsIff cn (matrixEqIdealIdentity_3 γ ▸ GaloisActionOnPoints.K.comapIdentity_6 (topEqAlg h)),
    fun i j => ⟨S i j, by rw [e', add_sub_cancel_left]; exact nsmul_eq_mul _ _⟩⟩, rfl⟩
theorem mvPolynomialLeFinrank (m : x ∈ D.X) (inlInr_2 : 0 < N) : ∃ t : Finset (subalgebraInProof_2 D.n), t.card ≤ (3 * N ^ 2) ^ (D.n * D.n) ∧
    ∀ a ∈ subgroupSubalgebra D, MvPolynomialIsHomogeneousCondition_2 N a.1 → aevalIff_2 a.1 x = x → a ∈ t := by
  haveI : NeZero (3 * N ^ 2) := ⟨by positivity⟩
  choose! A B hA hB using fun (a : subalgebraInProof_2 D.n) (h : MvPolynomialIsHomogeneousCondition_2 N a.1) => h.2.2
  have inj : Set.InjOn (fun a i j => (A a i j : ZMod (3 * N ^ 2))) {a ∈ subgroupSubalgebra D | MvPolynomialIsHomogeneousCondition_2 N a.1 ∧ aevalIff_2 a.1 x = x} := fun a u b v e => by
    choose S hS using fun i j => (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 (congrFun₂ e i j)
    have submoduleMatrix : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.2 inlInr_2.ne'
    have e1 : b.1 = a.1 + (3 * N : ℚ) • isAlgebraicIff (of S) := smul_right_injective _ submoduleMatrix (Matrix.ext fun i j => by
      have := congrArg (Int.cast : ℤ → ℚ) (hS i j)
      simp only [smul_add, ← hA a u.2.1, ← hA b v.2.1]
      simp only [isAlgebraicIff, Matrix.add_apply, Matrix.smul_apply, map_apply, of_apply, smul_eq_mul]
      push_cast at this
      linear_combination this)
    obtain ⟨γ, l, e2⟩ := ratLog cn (mul_mem (inv_mem u.1) v.1) (S := B a * of S) (by
      change _ = (Int.castRingHom ℚ).mapMatrix _
      rw [map_add, map_one, map_nsmul, map_mul, Units.val_mul, e1, mul_add, Units.inv_mul]
      change _ = 1 + 3 • (isAlgebraicIff _ * isAlgebraicIff _)
      rw [hB a u.2.1, coe_units_inv, mul_smul_comm, smul_mul_assoc, mul_smul, ← Nat.cast_smul_eq_nsmul ℚ, Nat.cast_ofNat])
    have := congrArg Subtype.val (AutomorphicForms.P.vEqAlgebraicIndependent canonicalHeights dvd_rfl m ⟨γ, l⟩ (by
      rw [← aevalIffEqArithmeticAction_3, e2, aevalIffIdentity, v.2.2]
      exact (congrArg _ u.2.2.symm).trans (aevalIffEqY a x)))
    exact inv_mul_eq_one.1 (e2.symm.trans ((congrArg existsIsUnitFactorial this).trans (map_one _)))
  have fin := Set.Finite.of_injOn (Set.mapsTo_univ _ _) inj Set.finite_univ
  refine ⟨fin.toFinset, (Finset.card_le_card_of_injOn _ (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _))
    (fin.coe_toFinset.symm ▸ inj)).trans_eq ?_, fun a u v w => fin.mem_toFinset.2 ⟨u, v, w⟩⟩
  simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, ZMod.card, ← pow_mul]

variable (up : MemPtsSubMembershipCondition_2) (isHomogeneousIdentity : SubmoduleCompletionBaseCondition) {w r Δ : ℕ} {z : MatrixMvPolynomialCondition D.n ℝ → Fin r → ℂ} (E : RankMatrixCondition D 3 w z Δ) (lv : MatrixZModCondition D Γ M)
include up isHomogeneousIdentity E lv
section
variable (n : D.SubSubmoduleCondition U x) (pr : D.minpolyIdentity U x < complexDimension D.L D.y₀) (dg : endInProof_3 D (D.subMembership 3) U x d)
include n pr dg
theorem aevalIffSubmoduleSubmodule (h : g ∈ subgroupSubalgebra D) (s : Finset (memPts D.n)) (c : ∀ γ ∈ mvPolynomialInProof_2 D (D.submoduleSubmodule U x), ∃ a ∈ s, a ∈ D.subMembership 3 ∧ g * existsIsUnitFactorial (γ * a⁻¹) * g⁻¹ ∈ Γ.map existsIsUnitFactorial) :
    SubmoduleSubmoduleCondition D Γ (fixedFieldMemIcc Γ (aevalIff_2 g.1 '' D.submoduleSubmodule U x)) (s.card * ((Δ + D.n) ^ (2 * D.n) * d)) := by
  obtain ⟨Γ', h'⟩ : ∃ Γ' : Subgroup (memPts D.n), ∀ γ, γ ∈ Γ' ↔ γ ∈ D.subMembership 3 ∧ g * existsIsUnitFactorial γ * g⁻¹ ∈ Γ.map existsIsUnitFactorial :=
    ⟨D.subMembership 3 ⊓ ((Γ.map existsIsUnitFactorial).comap (MulAut.conj g).toMonoidHom).comap existsIsUnitFactorial, fun _ => Iff.rfl⟩
  obtain ⟨q, q0, hq⟩ := GaloisActionOnPoints.K.conj cn canonicalHeights (topEqAlg h)
  have l' : MatrixZModCondition D Γ' (M * q) := ⟨Nat.mul_pos lv.1 q0, lv.2.1.mul_right q, fun β b => (h' β).2 ⟨subMembershipLePow (lv.2.1.mul_right q) b, by
    obtain ⟨β', b', e⟩ := hq M β b
    rw [← matrixEqIdealIdentity_3, ← matrixEqIdealIdentity_3, ← L.mulIdentity_4, ← L.mulIdentity_4] at e
    exact ⟨β', lv.2.2.1 b', eq_mul_inv_of_mul_eq (Units.ext (Matrix.map_injective Rat.cast_injective e))⟩⟩, fun β b => ((h' β).1 b).1⟩
  have u := up D w r z Δ Γ' _ U x d s E l' n dg fun γ a b =>
    (c γ ⟨a, b⟩).imp fun t k => ⟨k.1, (h' _).2 ⟨mul_mem a (inv_mem k.2.1), k.2.2⟩⟩
  obtain ⟨n', e1, e2, -⟩ := L.injMatrix D D _ U x (topEqAlg h) n
  rw [show aevalIff_2 g.1 '' D.submoduleSubmodule U x = _ from e1, mul_left_comm, ← mul_assoc]
  refine submoduleSubmodule_7 ⟨n', e2 ▸ pr, show matrixInProof_16 (finiteDimensionalAdjoin D Γ) (D.submoduleSubmodule _ _) (D.minpolyIdentity _ _) _ from ?_⟩
  rw [e2, ← e1]
  intro k f hf
  obtain ⟨t, t0, e⟩ := u k _ fun i => (isHomogeneousIdentity D).2.2 _ Γ Γ' k _ (topEqAlg h) (lv.2.2.2.trans (subMembershipLePow (one_dvd 3)))
    (l'.2.2.2.trans (subMembershipLePow (one_dvd 3))) (fun γ b => ((h' γ).1 b).2.imp fun γ' k => ⟨k.1, congrArg Units.val (mul_eq_of_eq_mul_inv k.2)⟩) (hf i)
  refine ⟨t, t0, Set.forall_mem_image.2 fun y m => ?_⟩
  have := e y m
  simp only [← mul_div_assoc, ← Finset.sum_div] at this
  refine (div_eq_zero_iff.1 this).resolve_right (pow_ne_zero _ ?_)
  rw [show InvariantKernel.matrixInProof_8 g.1 = (matrixInProof_4 g.1).map Complex.ofReal from Matrix.ext fun _ _ => (Complex.ofReal_ratCast _).symm]
  exact (GaloisActionOnPoints.K.castGtDistinct cn (GaloisActionOnPoints.K.comapIdentity_6 (topEqAlg h)) m.1).1
theorem cardMembership (Ω : Finset (subalgebraInProof_2 D.n ⧸ Γ.map existsIsUnitFactorial)) : ∀ 𝒜 : Set (subalgebraInProof_2 D.n), (∀ g ∈ 𝒜, g ∈ subgroupSubalgebra D ∧ ∀ γ ∈ mvPolynomialInProof_2 D (D.submoduleSubmodule U x), ↑(existsIsUnitFactorial γ * g) ∈ Ω) →
    SubmoduleSubmoduleCondition D Γ {y | ∃ g ∈ 𝒜, y ∈ aevalIff_2 g⁻¹.1 '' D.submoduleSubmodule U x} (Ω.card * ((Δ + D.n) ^ (2 * D.n) * d)) := by
  classical
  refine Ω.strongInductionOn fun Ω ih 𝒜 h => ?_
  rcases 𝒜.eq_empty_or_nonempty with rfl | ⟨g, m⟩
  · exact submoduleSubmodule_6 leRflElim (by simp) (Nat.zero_le _)
  obtain ⟨P, hP⟩ : ∃ P : subalgebraInProof_2 D.n ⧸ Γ.map existsIsUnitFactorial → Prop, ∀ o, P o ↔ ∃ γ ∈ mvPolynomialInProof_2 D (D.submoduleSubmodule U x), ↑(existsIsUnitFactorial γ * g) = o := ⟨_, fun _ => Iff.rfl⟩
  choose! c c1 c2 using fun o => (hP o).1
  have a := aevalIffSubmoduleSubmodule cn up isHomogeneousIdentity E lv n pr dg (inv_mem (h g m).1) ((Ω.filter P).image fun o => (c o)⁻¹) fun γ b => by
    have p := (hP _).2 ⟨_, inv_mem b, rfl⟩
    refine ⟨_, Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨(h g m).2 _ (inv_mem b), p⟩), inv_mem (c1 _ p).1, ?_⟩
    simpa only [map_mul, map_inv, inv_inv, _root_.mul_inv_rev, mul_assoc] using QuotientGroup.eq.1 (c2 _ p).symm
  have b := ih (Ω.filter (¬ P ·)) (Finset.filter_ssubset.2 ⟨_, (h g m).2 1 (one_mem _), not_not.2 ((hP _).2 ⟨1, one_mem _, rfl⟩)⟩)
    {a ∈ 𝒜 | ¬ P a} fun a u => ⟨(h a u.1).1, fun γ v => Finset.mem_filter.2 ⟨(h a u.1).2 γ v, fun p => u.2 ((hP _).2
      ⟨_, mul_mem (inv_mem v) (c1 _ p), QuotientGroup.eq.2 (by
        simpa only [map_mul, map_inv, inv_inv, _root_.mul_inv_rev, mul_assoc] using QuotientGroup.eq.1 (c2 _ p))⟩)⟩⟩
  refine submoduleSubmodule_6 (appendAddCases a b) (fun y ⟨a, u, v⟩ => (em (P a)).imp (fun p => ?_) fun p => ⟨a, ⟨u, p⟩, v⟩) ?_
  · obtain ⟨β, b1Impl, b2Impl⟩ := QuotientGroup.eq.1 (c2 _ p).symm
    rw [← (c1 _ p).2] at v
    obtain ⟨_, ⟨y, v, rfl⟩, rfl⟩ := v
    exact ⟨β, b1Impl, _, ⟨y, v, rfl⟩, by rw [← aevalIffEqArithmeticAction_3, ← aevalIffEqArithmeticAction_3, ← aevalIffIdentity, ← aevalIffIdentity, b2Impl, mul_assoc, mul_inv_cancel_right]⟩
  · rw [← add_mul, ← Finset.card_filter_add_card_filter_not (s := Ω) P]
    exact Nat.mul_le_mul_right _ (Nat.add_le_add_right Finset.card_image_le _)
end
omit E lv

theorem quotientGroup (fx : MatrixDepGtCondition) : SubalgebraSubMembershipCondition := by
  intro n
  obtain ⟨c, hc⟩ := fx n 2
  refine ⟨4 * c + (4 * (n * n) + 4 * (n * n) + (4 * (n * n) + 4 * (n * n) + ((1 + n) * (2 * n) + 4 * c))),
    fun D k r z Δ N M I Γ 𝒢 nn E lv h => ?_⟩
  classical
  choose h s s1 s2 using h
  have h1 := fun δ g m => (h δ g m).2.2.1 δ.1 (by simp)
  have h2 := fun δ g m => (h δ g m).2.2.1 δ.2 (by simp)
  rcases N.eq_zero_or_pos with rfl | inlInr_2
  · exact submoduleSubmodule_6 leRflElim (fun y ⟨δ, g, m, _⟩ => (h1 δ g m).2.1.false) (Nat.zero_le _)
  obtain ⟨Y, hY⟩ : ∃ Y, Y = Δ + N + 2 := ⟨_, rfl⟩
  have p1 : ∀ t a e e', t ≤ Y ^ a → e ≤ e' → t ^ e ≤ Y ^ (a * e') := fun t a e e' u v =>
    (Nat.pow_le_pow_left u e).trans ((pow_mul _ _ _).ge.trans (Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left _ v)))
  have p2 : Δ + 3 * N ^ 2 + 2 ≤ Y ^ 4 := by
    have : 2 ^ 2 * Y ^ 2 ≤ Y ^ 2 * Y ^ 2 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) 2)
    have := Nat.pow_le_pow_left (show N ≤ Y by omega) 2
    have := Nat.le_self_pow two_ne_zero Y
    rw [show Y ^ 4 = Y ^ 2 * Y ^ 2 by ring]; omega
  have p3Impl : Δ + D.n ≤ Y ^ (1 + n) := by
    have := Nat.mul_le_mul_left Y (Nat.lt_pow_self (n := n) (show 1 < Y by omega))
    have := Nat.le_mul_of_pos_left n (show 0 < Y by omega)
    rw [pow_add, pow_one, Nat.mul_succ] at *; omega
  have fd : ∀ m (x : Fin m → _) (δ : Fin m → _), (∀ i, x i ∈ D.X ∧ subgroupRingAut (δ i) (x i) ∧ (𝒢 (δ i)).Nonempty) →
      (Function.Injective fun i => fixedFieldMemIcc (D.subMembership (3 * N ^ 2)) (D.submoduleSubmodule (linearMapKer (matrixIdentity_10 (δ i))) (x i))) → ∃ d : Fin m → ℕ, ∑ i, d i ≤ Y ^ (4 * c) ∧
        ∀ i, D.IntegralIdentityLogCondition (linearMapKer (matrixIdentity_10 (δ i))) (x i) ∧ endInProof_3 D (D.subMembership 3) (linearMapKer (matrixIdentity_10 (δ i))) (x i) (d i) := fun m x δ a b =>
    (hc D k r z Δ N _ m x (fun i => matrixIdentity_10 (δ i)) nn E (by positivity) dvd_rfl (fun i => let ⟨u, v, g, t⟩ := a i; ⟨u, Fin.forall_fin_two.2
      ⟨⟨diagonalLePow (h1 _ g t).1, (h1 _ g t).2, v.1⟩, diagonalLePow (h2 _ g t).1, (h2 _ g t).2, v.2⟩⟩) b).imp fun d e =>
      ⟨e.1.trans (p1 _ _ _ _ p2 le_rfl), fun i => ⟨(e.2 i).1, fun k f u => (e.2 i).2 k f fun j =>
        ⟨(u j).1, fun γ v => (u j).2 γ (subMembershipLePow (dvd_mul_right _ _) v)⟩⟩⟩
  have pt : ∀ x ∈ D.X, SubmoduleSubmoduleCondition D Γ {y | ∃ δ, subgroupRingAut δ x ∧ ∃ g ∈ 𝒢 δ, y ∈ aevalIff_2 g⁻¹.1 '' D.submoduleSubmodule (linearMapKer (matrixIdentity_10 δ)) x}
      (Y ^ (4 * (n * n)) * Y ^ (4 * (n * n)) * (Y ^ (4 * (n * n)) * Y ^ (4 * (n * n)) * I * (Y ^ ((1 + n) * (2 * n)) * Y ^ (4 * c)))) := by
    intro x m
    obtain ⟨t, t1, t2⟩ := mvPolynomialLeFinrank cn m inlInr_2
    replace t1 := t1.trans (p1 _ 4 _ _ (by omega) (Nat.mul_le_mul nn nn))
    replace t1 := (Finset.card_product t t).trans_le (Nat.mul_le_mul t1 t1)
    replace t2 : ∀ δ, subgroupRingAut δ x → ∀ g ∈ 𝒢 δ, δ ∈ t ×ˢ t := fun δ f g u => Finset.mem_product.2
      ⟨t2 _ (diagonalLePow (h1 _ g u).1) (h1 _ g u).2 f.1, t2 _ (diagonalLePow (h2 _ g u).1) (h2 _ g u).2 f.2⟩
    refine submoduleSubmodule_6 (cardMembership_21 ((t ×ˢ t).filter fun δ => subgroupRingAut δ x ∧ (𝒢 δ).Nonempty)
      (F := fun δ => {y | ∃ g ∈ 𝒢 δ, y ∈ aevalIff_2 g⁻¹.1 '' D.submoduleSubmodule (linearMapKer (matrixIdentity_10 δ)) x}) fun δ u => ?_)
      (fun y ⟨δ, f, g, u, v⟩ => ⟨δ, Finset.mem_filter.2 ⟨t2 δ f g u, f, g, u⟩, g, u, v⟩)
      (Nat.mul_le_mul_right _ ((Finset.card_filter_le _ _).trans t1))
    obtain ⟨f, g₀, u₀⟩ := (Finset.mem_filter.1 u).2
    obtain ⟨d, d1, d2⟩ := fd 1 (fun _ => x) (fun _ => δ) (fun _ => ⟨m, f, g₀, u₀⟩) (Function.injective_of_subsingleton _)
    have finrankEqProd := L.submoduleSpanInduction (d2 0).1
    refine submoduleSubmodule_6 (cardMembership cn up isHomogeneousIdentity E lv finrankEqProd (formsLtDim E.pos.1 (diagonalLePow (h1 _ _ u₀).1) (h _ _ u₀).2.1 finrankEqProd fun _ a => mulActionIff.1 a 0) (d2 0).2
      ((t ×ˢ t).biUnion fun δ => (s δ).image (↑)) _ fun g u => ⟨diagonalLePow (h δ g u).1, fun γ v => ?_⟩) subset_rfl
      (Nat.mul_le_mul ((Finset.card_biUnion_le_card_mul _ _ I fun δ _ => Finset.card_image_le.trans (s1 δ)).trans
        (Nat.mul_le_mul_right _ t1)) (Nat.mul_le_mul (p1 _ _ _ _ p3Impl (by omega)) (by simpa using d1)))
    have u' := (h δ g u).2.2.2 _ ⟨γ, v.1, rfl⟩
    obtain ⟨a, a1, a2⟩ := s2 _ _ u'
    obtain ⟨y, y1Impl, y2⟩ := v.2.ge ((submoduleSubmoduleIff_3 f).2 ⟨m, f⟩)
    have := ((submoduleSubmoduleIff_3 f).1 y1Impl).2.cjImpl (existsIsUnitFactorial γ)
    rw [aevalIffEqArithmeticAction_3, y2] at this
    exact Finset.mem_biUnion.2 ⟨_, t2 _ this _ u', Finset.mem_image.2 ⟨a, a1, QuotientGroup.eq.2 a2⟩⟩
  obtain ⟨𝒮, hS⟩ : ∃ 𝒮 : Set (Set (MatrixMvPolynomialCondition D.n ℝ)), ∀ S, S ∈ 𝒮 ↔ ∃ x δ, (x ∈ D.X ∧ subgroupRingAut δ x ∧ (𝒢 δ).Nonempty) ∧
      fixedFieldMemIcc (D.subMembership (3 * N ^ 2)) (D.submoduleSubmodule (linearMapKer (matrixIdentity_10 δ)) x) = S := ⟨_, fun _ => Iff.rfl⟩
  choose! ξ η x1 x2Impl using fun S => (hS S).1
  have cd : ∀ T : Finset (Set (MatrixMvPolynomialCondition D.n ℝ)), ↑T ⊆ 𝒮 → T.card ≤ Y ^ (4 * c) := fun T u => by
    have v := fun i => u (T.equivFin.symm i).2
    obtain ⟨d, d1, d2⟩ := fd _ _ _ (fun i => x1 _ (v i)) fun i j e =>
      T.equivFin.symm.injective (Subtype.ext ((x2Impl _ (v i)).symm.trans (e.trans (x2Impl _ (v j)))))
    refine le_trans (by simp) ((Finset.card_nsmul_le_sum _ d 1 fun i _ => Nat.pos_of_ne_zero fun z => ?_).trans d1)
    have := (d2 i).2 0
    rw [z, zero_mul] at this
    obtain ⟨a, a0, e⟩ := this (fun _ _ => 1) fun _ => ((isHomogeneousIdentity D).1 _).coeffEqSupport 1
    exact a0 (funext (Fin.forall_fin_one.2 (by simpa using e _ ((submoduleSubmoduleIff_3 (x1 _ (v i)).2.1).2 ⟨(x1 _ (v i)).1, (x1 _ (v i)).2.1⟩))))
  have fin : 𝒮.Finite := by_contra fun i => let ⟨T, a, b⟩ := Set.Infinite.exists_subset_card_eq i (Y ^ (4 * c) + 1)
    (cd T a).not_gt (b ▸ Nat.lt_succ_self _)
  refine submoduleSubmodule_6 (cardMembership_21 fin.toFinset fun S u => pt _ (x1 S (fin.mem_toFinset.1 u)).1) ?_
    ((Nat.mul_le_mul_right _ (cd _ fin.coe_toFinset.le)).trans_eq (by rw [← hY]; simp only [pow_add]; ac_rfl))
  rintro _ ⟨δ, g, u, x, m, f1, f2, rfl⟩
  have f : subgroupRingAut δ x := ⟨f1, f2⟩
  have v := (hS _).2 ⟨x, δ, ⟨m, f, g, u⟩, rfl⟩
  obtain ⟨γ, a, y, b, e⟩ := (x2Impl _ v).le ⟨1, one_mem _, _, (submoduleSubmoduleIff_3 (x1 _ v).2.1).2 ⟨(x1 _ v).1, (x1 _ v).2.1⟩, (AutomorphicForms.P.arithmeticActionEqEval _).symm⟩
  have := ((submoduleSubmoduleIff_3 f).1 b).2.cjImpl (existsIsUnitFactorial γ)
  rw [aevalIffEqArithmeticAction_3, ← e] at this
  exact ⟨_, fin.mem_toFinset.2 v, _, this, _, (h δ g u).2.2.2 _ ⟨γ, subMembershipLePow (dvd_mul_right _ _) a, rfl⟩, _,
    (submoduleSubmoduleIff_3 this).2 ⟨aevalIffEqArithmeticAction_3 γ x ▸ arithmeticActionMembership a m, f.cjImpl _⟩, by rw [_root_.mul_inv_rev, aevalIffIdentity, aevalIffEqY]⟩
end PureShimura.AdicIndexBounds.Ab
