import P.SiegelModularVarieties.AnalyticZeroLoci.EventuallyCongrMono
import P.SiegelModularVarieties.AnalyticZeroLoci.IsAlgebraicAdjoin
import P.SpecialClosureComplexity.AuxiliaryModularForms.EvalRenameAlgebraicClosure

set_option autoImplicit false
noncomputable section
namespace PureShimura.Z.TotalDegreeCondition
open Matrix MvPolynomial Filter Topology PureShimura.H
open SiegelModularVarieties.F (AlgebraicNumbersImpl totalDegreeEqAeval)
open OptimalSubvarieties (OverEvalCondition)
open OptimalSubvarieties.ThetaGaloisOrbits (sInfAlg logDiscr_2)
open Module (finrank)
variable {D : Dt} (C : D.BaseBaseIsAlgebraicYData) {𝒰 : Ultrafilter ℕ} {y : ℕ → MatrixMvPolynomialCondition D.n ℝ} {c₁ : Fin (C.r 3)}

theorem existsBaseThreePos (dq : SiegelModularVarieties.GaloisOrbitLemmas.SubfieldCountableCondition_3) (hy : ∀ m, y m ∈ D.X) (n : ∀ᶠ m in (𝒰 : Filter ℕ), C.θ 3 (y m) c₁ ≠ 0) {ξ : Fin (C.r 3) → ℂ}
    (h : OverEvalCondition AlgebraicNumbersImpl 𝒰 (fun m => totalDegreeEqAeval (C.θ 3) c₁ (y m)) ξ) : ∃ p ∈ D.X, C.θ 3 p c₁ ≠ 0 ∧ totalDegreeEqAeval (C.θ 3) c₁ p = ξ := by
  have B := (C.base 3 three_pos dvd_rfl).1.model
  have one : ξ c₁ = 1 := (filterIff_2 h c₁).2 (n.mono fun m a => div_self a)
  have ch : ∀ᶠ m in (𝒰 : Filter ℕ), ∃ T, T ∈ C.𝒯 3 ∧ ∏ i ∈ T, C.θ 3 (y m) i ≠ 0 := .of_forall fun m => B.aevalIdentity_3 _ (hy m)
  obtain ⟨T, hT⟩ := Ultrafilter.eventually_exists_iff.1 ch
  have t : ∏ i ∈ T, ξ i ≠ 0 := (prodIffFilter h T id).2 ((hT.and n).mono fun m a => Finset.prod_ne_zero_iff.2 fun i hi =>
    div_ne_zero (Finset.prod_ne_zero_iff.1 a.1.2 i hi) a.2)
  have differentiableOnGtEval := dq _ _ D.X (C.θ 3) AlgebraicNumbersImpl algebraicNumbersCountable fun σ u p v => by
    obtain ⟨e1, e2⟩ := C.ex 3 σ three_pos dvd_rfl (u _ (subringInProof.algebraicNumbersMembership C three_pos dvd_rfl))
    obtain ⟨p', w, a, b⟩ := e1 p v
    exact ⟨p', e2 _ _ _ a b⟩
  obtain ⟨p, a, s, -, e⟩ := B.image ξ (fun z => one_ne_zero (one.symm.trans (congrFun z c₁))) ⟨T, hT.exists.elim fun _ a => a.1, t⟩
    fun k P hP v => by
      refine (Submodule.span_le (p := (RingHom.ker (eval ξ)).restrictScalars ℂ)).2 ?_ (differentiableOnGtEval k P hP v)
      rintro Q ⟨q1Impl, q2Impl, q3Impl⟩
      refine (h Q q2Impl).2 (.of_forall fun m => ?_)
      show eval (totalDegreeEqAeval (C.θ 3) c₁ (y m)) Q = 0
      rw [subringInProof.intermediateFieldIdentity_7, subringInProof.mvPolynomialIdentity_11 q1Impl, q3Impl _ (hy m), mul_zero]
  have e1 : s * C.θ 3 p c₁ = 1 := (congrFun e c₁).symm.trans one
  exact ⟨p, a, right_ne_zero_of_mul_eq_one e1, by rw [subringInProof.intermediateFieldIdentity_7, e, eq_inv_of_mul_eq_one_left e1]⟩

theorem injectiveEqCard {M a : ℕ} {𝒜 : Fin (a + 1) → FlipCondition D.n ℚ} (A0Impl : 𝒜 0 = 1) (c₀ : Fin (C.r M)) (x : MatrixMvPolynomialCondition D.n ℝ) (i : Fin (C.r 3)) :
    subringMembership C M 𝒜 c₀ x (.inr (0, c₁, i)) = totalDegreeEqAeval (C.θ 3) c₁ x i := by
  show totalDegreeEqAeval (C.θ 3) c₁ (matrixInProof_4 (𝒜 0) *ᵥ x) i = _
  rw [A0Impl, L.matrixEqOne, one_mulVec]

theorem lift (lim : OptimalSubvarieties.SubringCharZeroCondition_2) (subMembership : SubringSubCondition) (n : ∀ᶠ m in (𝒰 : Filter ℕ), C.θ 3 (y m) c₁ ≠ 0) {p : MatrixMvPolynomialCondition D.n ℝ} (hp : p ∈ D.X)
    (p1 : C.θ 3 p c₁ ≠ 0) (h : OverEvalCondition AlgebraicNumbersImpl 𝒰 (fun m => totalDegreeEqAeval (C.θ 3) c₁ (y m)) (totalDegreeEqAeval (C.θ 3) c₁ p)) {M a : ℕ} {𝒜 : Fin (a + 1) → FlipCondition D.n ℚ}
    (A0Impl : 𝒜 0 = 1) (lv : MatrixZModCondition M 𝒜) {c₀ : Fin (C.r M)} (p0 : C.θ M p c₀ ≠ 0) : ∃ x : ℕ → MatrixMvPolynomialCondition D.n ℝ,
      OverEvalCondition AlgebraicNumbersImpl 𝒰 (fun m => subringMembership C M 𝒜 c₀ (x m)) (subringMembership C M 𝒜 c₀ p) ∧ ∀ᶠ m in (𝒰 : Filter ℕ), x m ∈ D.X ∧
        totalDegreeEqAeval (C.θ 3) c₁ (x m) = totalDegreeEqAeval (C.θ 3) c₁ (y m) ∧ SiegelModularVarieties.IdealIndRenameBindData (C.θ 3 (y m)) (C.θ 3 (x m)) := by
  obtain ⟨l1, l2Impl⟩ := subMembership D C M _ 𝒜 c₀ lv p hp p0
  obtain ⟨z, hz⟩ := ((lim _ AlgebraicNumbersImpl 𝒰 _ algebraicNumbersCountable).2 _ h).2 _ (subringMembership C M 𝒜 c₀ p) fun j =>
    isAlgebraicAdjoin_9 (fun t ht => (le_sup_right : _ ≤ AlgebraicNumbersImpl ⊔ _) (Subfield.subset_closure ht)) (l2Impl c₁ j p1)
  have h2 : OverEvalCondition AlgebraicNumbersImpl 𝒰 z (subringMembership C M 𝒜 c₀ p) := aevalRenameRenameGt hz .inr
  obtain ⟨q, q1Impl, -⟩ := lv.2.1
  obtain ⟨T, T1, T2Impl⟩ := (C.base M lv.1 ((dvd_mul_right 3 _).trans q1Impl)).1.model.aevalIdentity_3 p hp
  have e1 := (prodIffFilter h2 T .inl).1 (Finset.prod_ne_zero_iff.2 fun i hi => div_ne_zero (Finset.prod_ne_zero_iff.1 T2Impl i hi) p0)
  have e2 : ∀ᶠ m in (𝒰 : Filter ℕ), ∀ i, z m (.inr (0, c₁, i)) = totalDegreeEqAeval (C.θ 3) c₁ (y m) i := eventually_all.2 fun i =>
    (filterIff_4 hz (.inr (.inr (0, c₁, i))) (.inl i)).1 (injectiveEqCard C A0Impl c₀ p i)
  have e3Impl : ∀ᶠ m in (𝒰 : Filter ℕ), ∃ x, x ∈ D.X ∧ C.θ M x c₀ ≠ 0 ∧ subringMembership C M 𝒜 c₀ x = z m := by
    filter_upwards [((lim _ AlgebraicNumbersImpl 𝒰 _ algebraicNumbersCountable).2 _ h2).1, e1] with m b1Impl b2Impl
    exact l1 _ (aevalEqZero_12.2 fun Q e => (aevalIdentity_11 _ Q).symm.trans (b1Impl _ (OptimalSubvarieties.MatrixTopCondition.specIff.2 ⟨Q, rfl⟩) ((aevalIdentity_11 _ Q).trans e))) ⟨T, T1, b2Impl⟩
  obtain ⟨x, hx⟩ := e3Impl.choice
  refine ⟨x, eventuallyCongrMono h2 (hx.mono fun m b => b.2.2.symm), ?_⟩
  filter_upwards [hx, e2, n] with m b1Impl b2Impl b3Impl
  have r : ∀ i, C.θ 3 (x m) i / C.θ 3 (x m) c₁ = C.θ 3 (y m) i / C.θ 3 (y m) c₁ := fun i =>
    (injectiveEqCard C A0Impl c₀ (x m) i).symm.trans ((congrFun b1Impl.2.2 _).trans (b2Impl i))
  have n' : C.θ 3 (x m) c₁ ≠ 0 := fun z => div_ne_zero b3Impl b3Impl ((r c₁).symm.trans (by rw [z, zero_div]))
  exact ⟨b1Impl.1, funext r, C.θ 3 (x m) c₁ / C.θ 3 (y m) c₁, div_ne_zero n' b3Impl, funext fun i =>
    ((div_eq_iff n').1 (r i)).trans (by rw [Pi.smul_apply, smul_eq_mul]; ring)⟩

end PureShimura.Z.TotalDegreeCondition
