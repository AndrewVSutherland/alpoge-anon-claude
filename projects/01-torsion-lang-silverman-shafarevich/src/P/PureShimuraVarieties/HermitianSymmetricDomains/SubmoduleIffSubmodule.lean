import P.PureShimuraVarieties.GeneralPosition.ToFunLie
import P.PureShimuraVarieties.HermitianSymmetricDomains.ExpMembership

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace PureShimura.L
open Matrix Module
open Filter Topology
open NormedSpace (exp)
variable {D : Dt} {U : CoeffConstantZeroCondition D.n} {x y : MatrixMvPolynomialCondition D.n ℝ}

theorem cenInProof (h : D.SubSubmoduleCondition U y) : D.SubSubmoduleCondition (D.cenImpl U) y :=
  ⟨h.1, fun z a w b => cenIff.2 fun x c => by rw [arithmeticEqMvPolynomial, cenIff.1 a x c, cenIff.1 b x c, valueEqZero, zero_mulVec,
    mulVec_zero, add_zero], fun z a => submoduleIff_4.2 fun x c => by
      rw [arithmeticEqMvPolynomial, submoduleIff_4.1 (submoduleMembership a) x c, mulVec_zero, add_zero, mulVecDotProductEq x, matrixMapNegEq, neg_mulVec,
        submoduleIff_4.1 (submoduleMembership a) _ (wMembership h.2.2 x c), neg_zero]⟩
theorem submoduleEqZero_5 (h : D.aevalEqPolynomial U = ⊥) : ∀ x ∈ submoduleInProof_2 U, ∀ z ∈ submoduleInProof_2 U, ad D.L ℝ x *ᵥ z = 0 :=
  fun x a z b => submoduleIff_4.1 (submoduleIff_2.2 (fun w c => cenIff.2 fun v e =>
    h.le (Submodule.subset_span ⟨v, e, w, c, rfl⟩)) b) x a
theorem submoduleIff_57 (h : y ∈ D.X) : D.FiniteDimensionalStarCondition y ↔ submoduleInProof_2 (D.subDep y) ⊓ D.pp y = ⊥ := by
  have M := subDep_2 h
  refine ⟨fun c => eq_bot_iff.2 fun w a => neg_eq_zero.1 (by
    rw [← mulVecLinApplyMulVecMulVecEq h a.2, submoduleEqZero_5 c.2 y M.2.2 w a.1, mulVec_zero]), fun c => ⟨h, Submodule.span_eq_bot.2 ?_⟩⟩
  rintro _ ⟨x, a, z, b, rfl⟩
  refine cenIff.1 (sInf_le (s := {U | D.Sub U ∧ y ∈ submoduleInProof_2 U}) ⟨(cenInProof (submoduleSpanInduction M)).2.1, submoduleIff_4.2 fun w e => ?_⟩ b) x a
  rw [mulVecDotProductEq, neg_eq_zero]
  exact c.le ⟨wMembership (submoduleSpanInduction M).2.2 w e, w, rfl⟩

section
open scoped Matrix.Norms.Operator
theorem expMemV {n : ℕ} {V : Submodule ℝ (MatrixMvPolynomialCondition n ℝ)} {A : FlipCondition n ℝ} (h : ∀ v ∈ V, A *ᵥ v ∈ V) : ∀ v ∈ V, exp A *ᵥ v ∈ V := by
  let S : Subalgebra ℝ (FlipCondition n ℝ) := ⟨⟨⟨⟨{A | ∀ v ∈ V, A *ᵥ v ∈ V}, fun a b v c => by
    rw [← mulVec_mulVec]; exact a _ (b v c)⟩, fun v c => (one_mulVec v).symm ▸ c⟩, fun a b v c =>
    (add_mulVec _ _ v).symm ▸ add_mem (a v c) (b v c), fun v _ => (zero_mulVec v).symm ▸ zero_mem V⟩, fun r v c => by
      rw [Algebra.algebraMap_eq_smul_one, smul_mulVec, one_mulVec]; exact V.smul_mem r c⟩
  exact NormedSpace.exp_mem (R := ℝ) (s := S) S.toSubmodule.closed_of_finiteDimensional h
theorem hasStrictFDerivAtIdentity_2 {n : ℕ} (a : MatrixMvPolynomialCondition n ℝ →ₗ[ℝ] FlipCondition n ℝ) (P : FlipCondition n ℝ) (y : MatrixMvPolynomialCondition n ℝ) : ∃ f : MatrixMvPolynomialCondition n ℝ →L[ℝ] MatrixMvPolynomialCondition n ℝ,
    (∀ v, f v = P *ᵥ v + a v *ᵥ y) ∧ HasStrictFDerivAt (fun v => exp (a v) *ᵥ (y + P *ᵥ v)) f 0 := by
  let B : FlipCondition n ℝ →L[ℝ] MatrixMvPolynomialCondition n ℝ →L[ℝ] MatrixMvPolynomialCondition n ℝ := (toLin'.trans LinearMap.toContinuousLinearMap).toLinearMap.toContinuousLinearMap
  have h1 : HasStrictFDerivAt exp (1 : FlipCondition n ℝ →L[ℝ] FlipCondition n ℝ) (a.toContinuousLinearMap 0) :=
    (map_zero a.toContinuousLinearMap).symm ▸ hasStrictFDerivAt_exp_zero
  exact ⟨_, fun v => by simp [B, add_comm]; rfl, ((B.hasStrictFDerivAt.comp 0 (h1.comp 0
    a.toContinuousLinearMap.hasStrictFDerivAt)).clm_apply ((B P).hasStrictFDerivAt.const_add y) :)⟩
end

theorem valueEqZero_401 {V : Submodule ℝ (MatrixMvPolynomialCondition D.n ℝ)} (h : y ∈ D.X) (s : Lie.Sub D.L V) (m : y ∈ V) {O} (o : O ∈ 𝓝 y) :
    ∀ᶠ t : V in 𝓝 ⟨y, m⟩, ∃ x ∈ O, x ∈ D.X ∧ x ∈ V ∧ ad D.L ℝ t *ᵥ x = 0 := by
  obtain ⟨π, hπ⟩ := V.subtype.exists_leftInverse_of_injective V.ker_subtype
  replace hπ : ∀ v (a : v ∈ V), π v = ⟨v, a⟩ := fun v a => LinearMap.congr_fun hπ ⟨v, a⟩
  obtain ⟨f, f1, f2⟩ := hasStrictFDerivAtIdentity_2 (matrixInProof_14 D.L ℝ ∘ₗ (ad D.L ℝ y).mulVecLin) (1 + ad D.L ℝ y ^ 2) y
  obtain ⟨g, -, g2⟩ := hasStrictFDerivAtIdentity_2 (matrixInProof_14 D.L ℝ ∘ₗ (ad D.L ℝ y).mulVecLin) 0 y
  simp only [LinearMap.comp_apply, mulVecLin_apply, ← matrixIdentity_13, zero_mulVec, add_zero, add_mulVec, one_mulVec, pow_two,
    ← mulVec_mulVec, mulVecDotProductEq (_ *ᵥ _) y, add_neg_cancel_right] at f1 f2 g2
  have e := (π.toContinuousLinearMap.hasStrictFDerivAt.comp (0 : V) (HasStrictFDerivAt.comp (f := V.subtypeL) (0 : V) f2
    V.subtypeL.hasStrictFDerivAt)).map_nhds_eq_of_surj (LinearMap.range_eq_top.2 fun v =>
      ⟨v, (congrArg π (f1 v)).trans (hπ v v.2)⟩)
  have e0 : exp (ad D.L ℝ (ad D.L ℝ y *ᵥ 0)) = 1 := by rw [mulVec_zero, valueEqZero, NormedSpace.exp_zero]
  simp only [map_zero, e0, mulVec_zero, add_zero, one_mulVec, LinearMap.coe_toContinuousLinearMap', hπ y m, valueEqZero,
    NormedSpace.exp_zero] at e
  rw [← e, eventually_map]
  refine ((ContinuousAt.comp (f := V.subtypeL) (x := 0) g2.continuousAt V.subtypeL.continuous.continuousAt).eventually_mem
    (by simpa [valueEqZero] using o)).mono fun v a => ?_
  have k := expMemV (s _ (s y m v v.2))
  refine ⟨_, a, expMembership _ h, k y m, ?_⟩
  rw [hπ _ (by exact k _ (add_mem m (add_mem v.2 (s y m _ (s y m v v.2)))))]
  refine ((rangeEqExp _).colIdentity _ _).symm.trans ?_
  rw [mulVecDotProductEq (_ + _), mulVec_add, mulVec_add, valueEqZero_5, mulVecLinApplyMulVecMulVecEq (x := ad D.L ℝ y *ᵥ _) h ⟨_, rfl⟩]
  simp

theorem submoduleIffSubmodule (hc : Lie.PtsBijOnCondition) (co : Lie.TailGtPolynomialCondition) : F.LieClosureCondition := by
  refine fun D => ⟨?_, fun y h => (submoduleIff_57 h).trans (by
    rw [← Submodule.finrank_eq_zero, finrankEqMinpolyIdentity (submoduleSpanInduction (subDep_2 h)), Dt.sd]; omega), fun U y h =>
      mem_closure_iff_nhds.2 fun O o => ?_⟩
  · have : Countable (CoeffConstantZeroCondition D.n) := Function.Surjective.countable
      (f := fun s : Finset (MatrixMvPolynomialCondition D.n ℚ) => Submodule.span ℚ (s : Set (MatrixMvPolynomialCondition D.n ℚ))) fun U => IsNoetherian.noetherian U
    refine Set.MapsTo.countable_of_injOn (Set.mapsTo_univ D.subDep _) (fun x a y b e => ?_) Set.countable_univ
    obtain ⟨c, c1, c2⟩ := coordImpl hc co b.1 a.1
    have M := subDep_2 b.1
    exact sub_eq_zero.1 ((c2 ⊥ (fun _ _ z k => (congrArg _ k).trans (mulVec_zero _)) fun z k =>
      (congrArg _ k).trans (mulVec_zero _)).2 (((submoduleIff_57 b.1).1 b).le ⟨(c2 _ (lieSub_2 M.2.1) (lieSub_2 M.2.1 y M.2.2)).1
        (sub_mem (e ▸ (subDep_2 a.1).2.2) M.2.2), c1⟩))
  have c : Continuous (ad D.L ℝ) := (matrixInProof_14 D.L ℝ).continuous_of_finiteDimensional
  obtain ⟨p, p1, q, q1Impl, natDegreeEqEval⟩ := eventually_prod_iff.1 (nhds_prod_eq.ge ((((c.comp continuous_fst).add (continuous_const.add
    ((c.comp continuous_snd).pow 2))).matrix_det.continuousAt (x := (y, y))).eventually_ne (det_ne_zero_of_right_inverse
      (A := ad D.L ℝ y + (1 + ad D.L ℝ y ^ 2)) (B := 1 + ad D.L ℝ y ^ 2 - ad D.L ℝ y) (by
        linear_combination (norm := noncomm_ring) ad D.L ℝ y * (connectedComponentIn_subset _ _ h.1).1))))
  have d : y ∈ closure (isAdicCompleteIdeal '' (U : Set (MatrixMvPolynomialCondition D.n ℚ))) := by
    refine Submodule.span_induction (fun _ a => subset_closure a) (subset_closure ⟨0, U.zero_mem,
      funext fun _ => Rat.cast_zero⟩) (fun _ _ _ _ a b => map_mem_closure₂ continuous_add a b ?_)
      (fun t _ _ a => map_mem_closure₂ continuous_smul (Rat.denseRange_cast t) a ?_) h.2.2
    · rintro _ ⟨u, a, rfl⟩ _ ⟨v, b, rfl⟩
      exact ⟨_, add_mem a b, addIdentity_26 u v⟩
    · rintro _ ⟨t, rfl⟩ _ ⟨v, b, rfl⟩
      exact ⟨_, U.smul_mem t b, funext fun _ => Rat.cast_mul _ _⟩
  have f := valueEqZero_401 h.1 (lieSub_2 h.2.1) h.2.2 (inter_mem o q1Impl)
  rw [nhds_subtype_eq_comap, eventually_comap] at f
  obtain ⟨_, ⟨t1, t2⟩, t, t3Impl, rfl⟩ := mem_closure_iff_nhds.1 d _ (p1.and f)
  obtain ⟨x, ⟨x0, x1⟩, x2Impl, powBoundInProof_2, powBoundInProof_8⟩ := t2 ⟨_, submoduleMembership t3Impl⟩ rfl
  refine ⟨x, x0, ⟨x2Impl, sub_mem powBoundInProof_2 h.2.2⟩, (submoduleIff_57 x2Impl).2 (eq_bot_iff.2 fun w a => eq_zero_of_mulVec_eq_zero (natDegreeEqEval t1 x1) ?_)⟩
  have z : ∀ w, w ∈ submoduleInProof_2 (Submodule.comap (ad D.L ℚ t).mulVecLin ⊥) ↔ ad D.L ℝ (isAdicCompleteIdeal t) *ᵥ w = 0 := fun w => by
    rw [submoduleIffMatrix, matrixIdentity_12, eq_bot_iff.2 (submoduleIff.2 fun v (e : v = 0) => e ▸ funext fun _ => Rat.cast_zero),
      Submodule.mem_bot]
  show (ad D.L ℝ (isAdicCompleteIdeal t) + (1 + ad D.L ℝ x ^ 2)) *ᵥ w = 0
  rw [add_mulVec, add_mulVec, one_mulVec, pow_two, ← mulVec_mulVec, mulVecLinApplyMulVecMulVecEq x2Impl a.2, add_neg_cancel, add_zero]
  refine (z w).1 (submoduleIff_2.2 (sInf_le (s := {U | D.Sub U ∧ x ∈ submoduleInProof_2 U}) ⟨fun u b v e => ?_, (z x).2 powBoundInProof_8⟩) a.1)
  replace b : ad D.L ℚ t *ᵥ u = 0 := b
  replace e : ad D.L ℚ t *ᵥ v = 0 := e
  show ad D.L ℚ t *ᵥ ad D.L ℚ u *ᵥ v = 0
  rw [arithmeticEqMvPolynomial, b, e, valueEqZero, zero_mulVec, mulVec_zero, add_zero]

end PureShimura.L
