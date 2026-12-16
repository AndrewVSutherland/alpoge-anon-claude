import P.SpecialClosureComplexity.AdicGaloisRepresentations.SubgroupZModSubalgebraCondition
import P.PureShimuraVarieties.SymplecticEmbeddings.ExistsFiniteDimensionalArithmetic
import P.PureShimuraVarieties.SymplecticEmbeddings.MapDomainEqDegree
import P.PureShimuraVarieties.GeneralPosition.ElimZeroCondition
import P.MixedShimuraVarieties.LieAlgebraLifts.VecMulVecToR
import P.PureShimuraVarieties.AdelicGaloisAction.CoePadicInt

set_option autoImplicit false
noncomputable section
namespace PureShimura.BinaryPolynomialImpl.Ab
open Matrix PureShimura.L PureShimura.SymplecticEmbeddings
open SiegelModularVarieties (matrixSymplecticGroup toR derivationInProof ofRealIdentity)
open E (snocLast)
open PadicPlaces (valuationSubringArithmeticAction)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {n g : ℕ} {D : Dt} {y : MatrixMvPolynomialCondition D.n ℝ} {U : CoeffConstantZeroCondition D.n} {ρ : MatrixMvPolynomialCondition D.n ℚ →ₗ[ℚ] matrixSymplecticGroup g ℚ} {τ : SiegelModularVarieties.Pt g} {i : matrixSymplecticGroup g ℚ}

lemma matrixIdentity_1010 {K : Type} [Field K] [CharZero K] (φ : K →ₗ[ℚ] ℚ) (x : MatrixMvPolynomialCondition D.n K) : (matrixInProof_30 ρ K x).map φ = ρ (φ ∘ x) := by
  conv_rhs => rw [pi_eq_sum_univ' (φ ∘ x), map_sum]
  ext a b
  simp only [matrixInProof_30, Fintype.linearCombination_apply, Matrix.sum_apply, map_apply, Matrix.smul_apply, smul_eq_mul, map_sum, map_smul,
    mul_comm (x _), ← Rat.smul_def, Function.comp_apply, mul_comm (φ _)]
lemma injOnMatrix (h : Set.InjOn ρ U) : Set.InjOn (matrixInProof_30 ρ ℂ) (integralBound U) := fun x a z b e => sub_eq_zero.1 (funext fun j =>
  (Module.forall_dual_apply_eq_zero_iff ℚ _).1 fun φ => congrFun (h (toCMemIntegralBound.1 (sub_mem a b) φ) U.zero_mem (by
    rw [← matrixIdentity_1010, map_sub, e, sub_self, map_zero, Matrix.map_zero _ (map_zero φ)])) j)
lemma wMembership_37 {W : SiegelModularVarieties.Lie g} {Y : matrixSymplecticGroup g ℝ} (h : Y ∈ SiegelModularVarieties.submoduleInProof_2 W) (φ : ℝ →ₗ[ℚ] ℚ) : Y.map φ ∈ W := by
  induction h using Submodule.span_induction generalizing φ with
  | mem Y h =>
    obtain ⟨A, a, rfl⟩ := h
    exact Set.mem_of_eq_of_mem (Matrix.ext fun i j => ((mul_comm _ _).trans ((φ.map_smul (A i j) 1).symm.trans
      (congrArg φ (Rat.smul_one_eq_cast ℝ _)))).symm) (W.smul_mem (φ 1) a)
  | zero => exact (Matrix.map_zero _ (map_zero φ)).symm ▸ W.zero_mem
  | add Y Z _ _ a b => exact (Matrix.map_add _ (map_add φ) Y Z).symm ▸ W.add_mem (a φ) (b φ)
  | smul c Y _ a => exact a (φ ∘ₗ LinearMap.mulLeft ℚ c)
lemma mulIdentity_1170 {Y : matrixSymplecticGroup g ℝ} {w : matrixSymplecticGroup g ℚ} (h : Commute (toR w) Y) (φ : ℝ →ₗ[ℚ] ℚ) : w * Y.map φ = Y.map φ * w := Matrix.ext fun a b => by
  have := congrArg φ (congrFun (congrFun h.eq a) b)
  simp only [mul_apply, toR, map_apply, mul_comm (Y _ _), ← Rat.smul_def, map_sum, map_smul, smul_eq_mul] at this
  simpa only [mul_apply, map_apply, mul_comm (φ _)] using this
lemma toRIdentity_2 (a b : matrixSymplecticGroup g ℚ) : toR (a * b) = toR a * toR b := Matrix.map_mul (f := Rat.castHom ℝ)
lemma commuteToR {w : matrixSymplecticGroup g ℚ} (h : ∀ u ∈ U, ρ u * w = w * ρ u) {x} (m : x ∈ submoduleInProof_2 U) : Commute (toR w) (matrixInProof_30 ρ ℝ x) :=
  (submoduleIff (W := LinearMap.eqLocus (LinearMap.mulLeft ℝ (toR w) ∘ₗ matrixInProof_30 ρ ℝ) (LinearMap.mulRight ℝ (toR w) ∘ₗ matrixInProof_30 ρ ℝ))).2 (fun u a => by
    change toR w * matrixInProof_30 ρ ℝ _ = matrixInProof_30 ρ ℝ _ * toR w
    rw [matrixEqCast_3, ← toR, ← toRIdentity_2, ← toRIdentity_2, h u a]) m
def integrableGtNorm (r : Real D U ρ y τ) : SiegelModularVarieties.Lie g := { U.map ρ with
  lie_mem' := by
    rintro _ _ ⟨a, p, rfl⟩ ⟨b, q, rfl⟩
    exact ⟨_, r.1.1.2.1 a p b q, (r.2.2.2.1 a p).2 b q⟩ }
lemma matrixMemSubmodule_8 (r : Real D U ρ y τ) {x} (m : x ∈ submoduleInProof_2 U) : matrixInProof_30 ρ ℝ x ∈ SiegelModularVarieties.submoduleInProof_2 (integrableGtNorm r) :=
  (submoduleIff (W := (SiegelModularVarieties.submoduleInProof_2 (integrableGtNorm r)).comap (matrixInProof_30 ρ ℝ))).2 (fun u a => Submodule.subset_span ⟨_, ⟨u, a, rfl⟩, (matrixEqCast_3 ρ u).symm⟩) m
lemma addIdentity_244 (r : Real D U ρ y τ) {x} (m : x ∈ submoduleInProof_2 U) : ofRealIdentity τ * matrixInProof_30 ρ ℝ x - matrixInProof_30 ρ ℝ x * ofRealIdentity τ = (2 : ℝ) • matrixInProof_30 ρ ℝ (ad D.L ℝ y *ᵥ x) := by
  obtain ⟨s, s1, s2⟩ := r.2.2.2.2
  obtain rfl : s = matrixInProof_30 ρ ℝ := LinearMap.ext fun x => (submoduleIff (W := LinearMap.eqLocus s (matrixInProof_30 ρ ℝ))).2
    (fun u _ => (s1 u).trans (matrixEqCast_3 ρ u).symm) yMemSubmodule
  exact s2 x m
lemma valuationPrimes_2 (l1 : SiegelModularVarieties.coefficientNormImpl) (r : Real D U ρ y τ) : SiegelModularVarieties.valuationPrimes (integrableGtNorm r) τ := by
  have finrankEqProd := wMembership r.1.1.2.2
  refine ⟨⟨r.2.1, ?_, ?_⟩, fun W h => ?_⟩
  · rintro _ ⟨a, p, rfl⟩
    exact (r.2.2.2.1 a p).1
  · rintro _ ⟨a, p, rfl⟩
    rw [toR, ← matrixEqCast_3, addIdentity_244 r (submoduleMembership p)]
    exact Submodule.smul_mem _ _ (matrixMemSubmodule_8 r (finrankEqProd _ (submoduleMembership p)))
  rintro _ ⟨a, p, rfl⟩
  refine (r.1.2 (U ⊓ W.toSubmodule.comap ρ) (fun a p b q => ⟨r.1.1.2.1 a p.1 b q.1, show ρ _ ∈ W from
    ((r.2.2.2.1 a p.1).2 b q.1).symm ▸ W.lie_mem p.2 q.2⟩) (fun x m => toRMemSubmodule.2 fun φ => ⟨toRMemSubmodule.1 m.1 φ, show ρ _ ∈ W from
      matrixIdentity_1010 φ x ▸ wMembership_37 (h ⟨matrixMemSubmodule_8 r m.1, ?_⟩) φ⟩) p).2
  have e1 := addIdentity_244 r m.1
  have e2 := congrArg ((2 : ℝ) • ·) (addIdentity_244 r (finrankEqProd _ m.1))
  have j := ((l1 g).1 τ r.2.1).1
  simp only [smul_sub, ← mul_smul_comm, ← smul_mul_assoc _ _ (ofRealIdentity τ), ← e1, mulVecLinApplyMulVecMulVecEq r.1.1.1 m.2, map_neg] at e2
  change ofRealIdentity τ * matrixInProof_30 ρ ℝ x + matrixInProof_30 ρ ℝ x * ofRealIdentity τ = 0
  generalize ofRealIdentity τ = J, matrixInProof_30 ρ ℝ x = X at j e2
  have e3Impl : J * X * J = X := smul_right_injective _ (two_ne_zero (α := ℝ)) (by
    rw [mul_sub, sub_mul, ← mul_assoc, ← mul_assoc, mul_assoc X, j, neg_mul, one_mul, mul_neg, mul_one] at e2
    linear_combination (norm := module) -e2)
  rw [← congrArg (· * J) e3Impl, mul_assoc, j, mul_neg, mul_one, add_neg_cancel]
lemma singleLeSumMemUniv (addBound_3 : F.LieSubmoduleCondition) (h : subfieldInProof_2 y U ρ τ i) (d : D.aevalEqPolynomial U = U) (m : U ≤ D.subDep y) : integrableGtNorm h.re ≤ SiegelModularVarieties.subDep τ := le_sInf fun W w => by
  have r := h.re
  obtain ⟨-, -, ⟨a, a1, a2⟩, notBallCountable, -⟩ := addBound_3 D U y r.1.1
  let T := Subalgebra.centralizer ℚ (insert i (ρ '' U))
  let Z := T.toSubmodule ⊓ (Subalgebra.centralizer ℚ (T : Set (matrixSymplecticGroup g ℚ))).toSubmodule
  have cm : ∀ w, (∀ u ∈ U, ρ u * w = w * ρ u) → i * w = w * i → Commute (toR w) ((2⁻¹ : ℝ) • ofRealIdentity τ - matrixInProof_30 ρ ℝ a) := fun w p q =>
    ((Algebra.commute_of_mem_adjoin_of_forall_mem_commute (h.ofRealIdentity a a1 a2) (by
      rintro _ (rfl | rfl)
      exacts [commuteToR p a1, (toRIdentity_2 _ _).symm.trans ((congrArg toR q.symm).trans (toRIdentity_2 _ _))])).smul_right _).sub_right (commuteToR p a1)
  have colIdentity : ∀ u ∈ U ⊓ (W.toSubmodule ⊔ Z).comap ρ, ∀ v ∈ U ⊓ (W.toSubmodule ⊔ Z).comap ρ, ρ (ad D.L ℚ u *ᵥ v) ∈ W := fun u p v q => by
    obtain ⟨s, s1, z, z1Impl, e⟩ := Submodule.mem_sup.1 p.2
    obtain ⟨t, t1, z', z2Impl, e'⟩ := Submodule.mem_sup.1 q.2
    have := W.lie_mem s1 t1
    rw [eq_sub_of_add_eq e, eq_sub_of_add_eq e', sub_lie, lie_sub, lie_sub, show ⁅z, z'⁆ = 0 from sub_eq_zero.2 (z2Impl.2 z z1Impl.1),
      show ⁅ρ u, z'⁆ = 0 from sub_eq_zero.2 (z2Impl.1 _ (.inr ⟨u, p.1, rfl⟩)), show ⁅z, ρ v⁆ = 0 from
        sub_eq_zero.2 (z1Impl.1 _ (.inr ⟨v, q.1, rfl⟩)).symm, sub_zero, sub_zero, sub_zero] at this
    exact ((r.2.2.2.1 u p.1).2 v q.1).symm ▸ this
  have am : a ∈ submoduleInProof_2 (U ⊓ (W.toSubmodule ⊔ Z).comap ρ) := toRMemSubmodule.2 fun φ => ⟨toRMemSubmodule.1 a1 φ, by
    change ρ _ ∈ W.toSubmodule ⊔ Z
    rw [← matrixIdentity_1010, ← sub_sub_cancel ((2⁻¹ : ℝ) • ofRealIdentity τ) (matrixInProof_30 ρ ℝ a), Matrix.map_sub _ (map_sub φ)]
    refine sub_mem (Submodule.mem_sup_left (wMembership_37 (Submodule.smul_mem _ _ w) φ)) (Submodule.mem_sup_right ⟨?_, fun w p =>
      mulIdentity_1170 (cm w (fun u q => p _ (.inr ⟨u, q, rfl⟩)) (p i (.inl rfl))) φ⟩)
    rintro _ (rfl | ⟨u, q, rfl⟩)
    · exact mulIdentity_1170 (cm _ (fun u q => (h.im.2.2 u q).symm) rfl) φ
    refine mulIdentity_1170 (sub_eq_zero.1 ?_) φ
    have e1 := addIdentity_244 r (submoduleMembership q)
    have e2 : matrixInProof_30 ρ ℝ (ad D.L ℝ a *ᵥ isAdicCompleteIdeal u) = matrixInProof_30 ρ ℝ a * toR (ρ u) - toR (ρ u) * matrixInProof_30 ρ ℝ a :=
      (submoduleIff (W := LinearMap.eqLocus (matrixInProof_30 ρ ℝ ∘ₗ (mulVecBilin ℝ ℝ).flip (isAdicCompleteIdeal u) ∘ₗ matrixInProof_14 D.L ℝ) ((LinearMap.mulRight ℝ (toR (ρ u)) -
        LinearMap.mulLeft ℝ (toR (ρ u))) ∘ₗ matrixInProof_30 ρ ℝ))).2 (fun v p => by
          change matrixInProof_30 ρ ℝ (ad D.L ℝ _ *ᵥ _) = matrixInProof_30 ρ ℝ _ * _ - _ * matrixInProof_30 ρ ℝ _
          rw [matrixIdentityMapNegEq_2, matrixEqCast_3, matrixEqCast_3, (r.2.2.2.1 v p).2 u q, ← toR, ← toR, ← toRIdentity_2, ← toRIdentity_2]
          exact Matrix.map_sub _ Rat.cast_sub _ _) a1
    rw [← sub_add_cancel y a, addIdentity_2, add_mulVec, mulVecDotProductEq, submoduleIff_4.1 a2 _ (submoduleMembership q), neg_zero, zero_add, e2, matrixEqCast_3, ← toR] at e1
    rw [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc]
    linear_combination (norm := module) -(2⁻¹ : ℝ) • e1⟩
  have le := m.trans (sInf_le (a := U ⊓ (W.toSubmodule ⊔ Z).comap ρ ⊔ D.cenImpl U) ⟨fun x p x' q => by
    obtain ⟨u, u1, c, c1, rfl⟩ := Submodule.mem_sup.1 p
    obtain ⟨v, v1, c', c2, rfl⟩ := Submodule.mem_sup.1 q
    rw [addIdentity_2, add_mulVec, mulVec_add, mulVec_add, cenIff.1 c2 u u1.1, mulVecDotProductEq c v, cenIff.1 c1 v v1.1, neg_zero, add_zero, zero_add]
    exact Submodule.add_mem_sup ⟨r.1.1.2.1 u u1.1 v v1.1, Submodule.mem_sup_left (colIdentity u u1 v v1)⟩ (notBallCountable.2.1 c c1 c' c2), by
      rw [submoduleIdentity_9, ← add_sub_cancel a y]; exact Submodule.add_mem_sup am a2⟩)
  rintro _ ⟨x, p, rfl⟩
  refine (d.ge.trans (Submodule.span_le (p := W.toSubmodule.comap ρ).2 ?_)) p
  rintro _ ⟨x, p, x', q, rfl⟩
  obtain ⟨u, u1, c, c1, e⟩ := Submodule.mem_sup.1 (le p)
  obtain ⟨v, v1, c', c2, rfl⟩ := Submodule.mem_sup.1 (le q)
  rw [mulVec_add, cenIff.1 c2 x p, add_zero, ← e, addIdentity_2, add_mulVec, mulVecDotProductEq c v, cenIff.1 c1 v v1.1, neg_zero, add_zero]
  exact colIdentity u u1 v v1

lemma inrBound {κ : Type} [Fintype κ] [DecidableEq κ] (V : Submodule ℚ (κ → ℚ)) : ∃ P : Matrix κ κ ℤ,
    (∀ a, (fun k => ((P *ᵥ a) k : ℚ)) ∈ V) ∧ ∀ a : κ → ℤ, (fun k => (a k : ℚ)) ∈ V → P *ᵥ a = a := by
  let f := V.mkQ.restrictScalars ℤ ∘ₗ (Algebra.linearMap ℤ ℚ).compLeft κ
  have : IsAddTorsionFree ((κ → ℚ) ⧸ V) := .of_module_rat _
  obtain ⟨s, hs⟩ := Module.projective_lifting_property f.rangeRestrict .id f.surjective_rangeRestrict
  refine ⟨LinearMap.toMatrix' (.id - s ∘ₗ f.rangeRestrict), fun a => (Submodule.Quotient.mk_eq_zero V).1 (show f _ = 0 from ?_),
    fun a m => ?_⟩ <;> rw [LinearMap.toMatrix'_mulVec]
  · exact (map_sub f _ _).trans (sub_eq_zero.2 (congrArg Subtype.val (LinearMap.congr_fun hs (f.rangeRestrict a))).symm)
  · exact sub_eq_self.2 ((congrArg s (Subtype.ext ((Submodule.Quotient.mk_eq_zero V).2 m))).trans (map_zero s))
def isIntegrallyClosedMvPolynomial (R : Type) [CommRing R] (a : MatrixMvPolynomialCondition n ℤ) : MatrixMvPolynomialCondition n R := Int.castRingHom R ∘ a
lemma mapIntCastComapIdentityEq {R R' : Type} [CommRing R] [CommRing R'] (f : R →+* R') (a : MatrixMvPolynomialCondition n ℤ) : f ∘ isIntegrallyClosedMvPolynomial R a = isIntegrallyClosedMvPolynomial R' a :=
  funext fun _ => map_intCast f _
lemma comapIdentityIdentity_17 (a : MatrixMvPolynomialCondition n ℤ) : comapIdentity (isAdicCompleteIdeal (zeroLocusGt a)) = isIntegrallyClosedMvPolynomial ℂ a := funext fun i => by simp [comapIdentity, isAdicCompleteIdeal, zeroLocusGt, isIntegrallyClosedMvPolynomial]
lemma wMembership_6 {U : CoeffConstantZeroCondition n} {W : Submodule ℂ (MatrixMvPolynomialCondition n ℂ)} : integralBound U ≤ W ↔ ∀ a, zeroLocusGt a ∈ U → isIntegrallyClosedMvPolynomial ℂ a ∈ W :=
  ⟨fun h a m => h (Submodule.subset_span ⟨_, m, comapIdentityIdentity_17 a⟩), fun h => integralBoundLeLinearMap fun x m => by
    obtain ⟨d, a, -, d0, e, -⟩ := AdelicGaloisAction.existsElimInl x x
    have := h a (e ▸ U.smul_mem _ m)
    rwa [← comapIdentityIdentity_17, e, show comapIdentity (isAdicCompleteIdeal ((d : ℚ) • x)) = (d : ℂ) • comapIdentity (isAdicCompleteIdeal x) from funext fun i => by simp [comapIdentity, isAdicCompleteIdeal],
      W.smul_mem_iff (Nat.cast_ne_zero.2 d0.ne')] at this⟩

def matrixInProof_61 (k : snocLast) : Subgroup valuationSubringArithmeticAction := ⟨⟨⟨{σ | ∀ a ∈ k, σ a = a}, fun {σ _} p q a m => (congrArg σ (q a m)).trans (p a m)⟩,
  fun _ _ => rfl⟩, fun {σ} p a m => σ.symm_apply_eq.2 (p a m).symm⟩
def CutOutInWeightImpl {k : snocLast} (H : Subgroup (matrixInProof_61 k)) (k' : snocLast) : Prop := FiniteDimensional ℚ k' ∧ ∀ σ : matrixInProof_61 k, σ.1 ∈ matrixInProof_61 k' → σ ∈ H
open Polynomial in
lemma kLeCutOutInWeight (f1 : ThetaFunctions.hcoordEach) {k k₁ : snocLast} [FiniteDimensional ℚ k] {H : Subgroup (matrixInProof_61 k)} (h0 : H.index ≠ 0) (c : CutOutInWeightImpl H k₁) :
    ∃ k', k ≤ k' ∧ CutOutInWeightImpl H k' ∧ Module.finrank ℚ k' ≤ Module.finrank ℚ k * H.index := by
  classical
  have := c.1
  obtain ⟨a, ha⟩ := Field.exists_primitive_element ℚ k₁
  have pr : ∀ σ : valuationSubringArithmeticAction, σ a = a → σ ∈ matrixInProof_61 k₁ := fun σ e b m => by
    have : ∀ b ∈ IntermediateField.adjoin ℚ {a}, σ b.1 = b.1 := fun b m => by
      induction m using IntermediateField.adjoin_induction with
      | mem x h => exact h ▸ e
      | algebraMap x => simp
      | add x y _ _ p q => simp [p, q]
      | inv x _ p => simp [p]
      | mul x y _ _ p q => simp [p, q]
    exact this ⟨b, m⟩ (ha.ge trivial)
  obtain ⟨T, hT⟩ := (((minpoly ℚ a).rootSet_finite ℂ).subset (t := Set.range fun σ : H => σ.1.1 a) (by
    rintro _ ⟨σ, rfl⟩
    exact mem_rootSet.2 ⟨minpoly.ne_zero (.of_finite ℚ a), (aeval_algHom_apply (σ.1.1.toRingHom.toRatAlgHom.comp k₁.val) _ _).trans
      (by rw [minpoly.aeval, map_zero])⟩)).exists_finset
  obtain ⟨p, hp⟩ : ∃ p, p = ∏ t ∈ T, (X - C t) := ⟨_, rfl⟩
  have fx : ∀ σ ∈ H, ∀ j, σ.1 (p.coeff j) = p.coeff j := fun σ m j => (coeff_map σ.1.toRingHom j).symm.trans (congrArg (coeff · j) (by
    have k : ∀ σ ∈ H, ∀ t ∈ T, σ.1 t ∈ T := fun σ m t q => ((hT t).1 q).elim fun s e => (hT _).2 ⟨(⟨σ, m⟩ : H) * s, congrArg σ.1 e⟩
    rw [hp, Polynomial.map_prod]
    exact Finset.prod_bij' (fun t _ => σ.1 t) (fun t _ => σ⁻¹.1 t) (k σ m) (k _ (inv_mem m)) (fun t _ => σ.1.symm_apply_apply t)
      (fun t _ => σ.1.apply_symm_apply t) fun t _ => by simp))
  have := Subgroup.fintypeOfIndexNeZero h0
  obtain ⟨k', f, le, d, m⟩ := f1 k _ (fun j : p.support => p.coeff j) (Finset.univ.image fun (q : matrixInProof_61 k ⧸ H) j => q.out.1 (p.coeff j))
    fun σ s => Finset.mem_image.2 ⟨(⟨σ, s⟩ : matrixInProof_61 k), Finset.mem_univ _, funext fun j => by
      obtain ⟨h, e⟩ := QuotientGroup.mk_out_eq_mul H ⟨σ, s⟩
      exact e ▸ congrArg σ (fx _ h.2 j)⟩
  refine ⟨k', le, ⟨f, fun σ s => ?_⟩, d.trans (Nat.mul_le_mul_left _ (Finset.card_image_le.trans_eq Nat.card_eq_fintype_card.symm))⟩
  have e : p.map σ.1.toRingHom = p := Polynomial.ext fun j => (coeff_map _ j).trans (by
    by_cases z : j ∈ p.support
    exacts [s _ (m ⟨j, z⟩), by rw [notMem_support_iff.1 z, map_zero]])
  have r : ∀ z, p.eval z = 0 ↔ z ∈ T := fun z => by simp [hp, eval_prod, Finset.prod_eq_zero_iff, sub_eq_zero]
  obtain ⟨h, e'⟩ := (hT _).1 ((r (σ.1 a)).1 (e ▸ (eval_map_apply σ.1.toRingHom _).trans (by rw [(r a).2 ((hT a).2 ⟨1, rfl⟩), map_zero])))
  exact (H.mul_mem_cancel_left (inv_mem h.2)).1 (c.2 _ (pr _ (h.1.1.symm_apply_eq.2 e'.symm)))

section
open SiegelModularVarieties SiegelModularVarieties.MumfordTateBounds
variable (l1 : coefficientNormImpl) (l2Impl : TendstoFilterCondition) {σ : valuationSubringArithmeticAction} {v w : ℕ → matrixSymplecticGroup g ℤ}
include l1 l2Impl
lemma oneMemInjectiveEq (m : SrcTgtCoreConditionToRData σ τ τ v) (m' : SrcTgtCoreConditionToRData σ τ τ w) (c : CoreCondition 3 (v 3) 1) (c' : CoreCondition 3 (w 3) 1) {N : ℕ} (inlInr_2 : 0 < N) :
    fractionRingAlgebraMap N (w N) = fractionRingAlgebraMap N (v N) := by
  obtain ⟨β, b, ⟨d, A, B, d0, hA, hB, l⟩, e⟩ := ThetaGaloisAction.uAevalIdentity l1 l2Impl g σ τ τ τ v w 1 (one_mem _) m (by rwa [((l2Impl g).2.2.1 τ).1])
  obtain ⟨u, m₁, o⟩ := (ThetaGaloisAction.fderivIdentityTgt l1 g σ τ τ v m).1
  obtain rfl : A = (d : ℤ) • 1 := ThetaGaloisAction.injectiveInProof_6 (by rw [hA, ThetaGaloisAction.mapApplyMatrixEq, derivationInProof, Matrix.map_one _ rfl rfl, Int.cast_natCast])
  have o' : ∀ N, 0 < N → fractionRingAlgebraMap N (u N) * fractionRingAlgebraMap N (v N) = 1 := fun N p => by rw [← map_mul, coreConditionIff.1 (o N p), map_one]
  choose B' e1 e2 using fun a b => AdelicGaloisAction.CastAddHomCompLeftTheory.inrBound (f := fun N => (w N * u N) a b) (c := B a b) (fun N N' p q => coreConditionIff.2 (by
    rw [map_mul, map_mul, coreConditionIff.1 (m'.zModIdentity N N' p q), coreConditionIff.1 (m₁.zModIdentity N N' p q)]) a b) (Nat.cast_ne_zero.2 d0.ne') fun N p =>
      (coreConditionIff (A := (d : ℤ) • (w N * u N))).2 (by
        rw [← smul_mul_assoc, ← mul_one (w N), ← mul_smul_comm, map_mul, coreConditionIff.1 (l N p), map_mul, mul_assoc,
          mul_eq_one_comm.1 (o' N p), mul_one]) a b
  have e3Impl : ∀ N, 0 < N → fractionRingAlgebraMap N (w N) = fractionRingAlgebraMap N (of B') * fractionRingAlgebraMap N (v N) := fun N p => by
    rw [← (coreConditionIff (A := w N * u N) (B := of B')).1 fun a b => e2 a b N p, map_mul, mul_assoc, o' N p, mul_one]
  have e4 := e3Impl 3 three_pos
  rw [coreConditionIff.1 c, coreConditionIff.1 c', ← map_mul, mul_one] at e4
  choose T hT using coreConditionIff.2 e4.symm
  obtain rfl : β = derivationInProof (of B') := smul_right_injective _ (Nat.cast_ne_zero.2 d0.ne') (hB.symm.trans
    ((congrArg derivationInProof (Matrix.ext e1)).trans (ThetaGaloisAction.mapApplyMatrixEq d (of B'))))
  have e5 : toR (derivationInProof (of B')) = 1 + (3 : ℝ) • (of T).map (Int.cast : ℤ → ℝ) := Matrix.ext fun a b => by
    refine ((Rat.cast_intCast _).trans (congrArg (Int.cast : ℤ → ℝ) (eq_add_of_sub_eq' (hT a b)))).trans ?_
    simp [one_apply]
  have z := _root_.SubdomainZilberPink.submoduleInProof_10.castRingHomIdentity ((l1 g).1 τ m.src).2.2.1 (of T) (by
    have k := congrArg toR (SymplecticGroup.mem_iff'.1 b)
    have k' := (ThetaGaloisAction.toRIdentity l2Impl b m.src).2
    rw [toRIdentity_2, toRIdentity_2, show toR (J (Fin g) ℚ) = J (Fin g) ℝ from Matrix.ext (by
      rintro (a | a) (b | b) <;> simp [J, toR, one_apply, apply_ite (Rat.cast : ℚ → ℝ)])] at k
    rw [← e] at k'
    rw [← e5, SiegelModularVarieties.matrixInProof_17, neg_mul, mul_neg, mul_assoc, ← k', ← mul_assoc, ← mul_assoc]
    exact congrArg (fun M => -(M * ofRealIdentity τ)) k)
  rw [e3Impl N inlInr_2, show of B' = 1 from sub_eq_zero.1 (Matrix.ext fun a b => (hT a b).trans
    ((congrArg (_ * ·) (congrFun (congrFun z a) b)).trans (mul_zero _))), map_one, one_mul]
open IntermediateField in
lemma finiteDimensionalMemMatrix (base : SiegelModularVarieties.SubringBaseCondition) (a1 : FromBlocksUCondition) (dbImpl : StdIntermediateFieldCondition) (c2 : ThetaFunctions.MatrixIntermediateFieldCondition) (f1 : ThetaFunctions.hcoordEach) {k : E.snocLast} (o : Over k τ) {N : ℕ} (inlInr_2 : 0 < N) :
    ∃ k' : E.snocLast, FiniteDimensional ℚ k' ∧ ∀ σ ∈ matrixInProof_61 k', ∃ v, SrcTgtCoreConditionToRData σ τ τ v ∧ CoreCondition 3 (v 3) 1 ∧ CoreCondition N (v N) 1 := by
  obtain ⟨M₀, h0, H⟩ := dvdMulRightDvdMulLeftGt (base g 1 one_pos) (subalgebraSubmoduleMatrix l2Impl base a1 (ThetaGaloisAction.srcTgt l1 l2Impl) dbImpl c2 g)
  have hM : 0 < 3 * N * M₀ := by positivity
  obtain ⟨⟨-, 𝒯, b⟩, continuousLinearMapInProof⟩ := H _ hM (dvd_mul_left _ _)
  have d := dvd_mul_right (3 * N) M₀
  generalize 3 * N * M₀ = M at *
  obtain ⟨C, univPiFinset⟩ := arithmeticActionLeSubalgebra l2Impl dbImpl f1 b hM
  have := adjoin.finiteDimensional (((isPrimitiveRoot_2 hM).isIntegral (by positivity)).tower_top (A := ℚ))
  have := o.1
  obtain ⟨k₁, -, b, -⟩ := univPiFinset τ (ℚ⟮ex (1 / (8 * M ^ 2))⟯ ⊔ k) {τ} inferInstance (le_sup_left (b := k) (mem_adjoin_simple_self _ _))
    fun σ s => (o.2 σ fun a m => s a (le_sup_right (b := k) m)).elim fun v x => ⟨τ, v, 1, x, Finset.mem_singleton.2 (by
      rw [(l2Impl g).1]; exact (congrArg (castToBlocks · τ) (Matrix.map_one _ rfl rfl)).trans ((l2Impl g).2.2.1 τ).1)⟩
  refine ⟨k₁, b.2.1, fun σ s => (continuousLinearMapInProof τ k₁ σ b s).imp fun v x => ?_⟩
  have k := fun N d => coreConditionIff.2 ((coreConditionIff.1 (x.1.zModIdentity N M hM d)).trans (coreConditionIff.1 (coreCondition d x.2)))
  exact ⟨x.1, k _ ((dvd_mul_right _ _).trans d), k _ ((dvd_mul_left _ _).trans d)⟩
end

end PureShimura.BinaryPolynomialImpl.Ab
