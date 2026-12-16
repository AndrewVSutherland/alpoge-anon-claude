import P.PureShimuraVarieties.SiegelSets.AbsLeAbsOfNonnegCountableOfIsOpen

set_option autoImplicit false
set_option linter.all false
set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace PureShimuraBounds.SiegelSetBounds.LinearIndependentEvalCondition
open PureShimura PureShimura.L PureShimura.N.endInProof Matrix K
open SiegelModularVarieties (matrixInProof_33)
variable {D : Dt} {R : ℕ} (s : mvPowerSeries_3 D R) {w : MatrixMvPolynomialCondition D.n ℝ} {G : FlipCondition D.n ℤ}
include s
open AutomorphicForms.G in
theorem evalLeUniv (t : TotalDegreeValuationSubringCondition D w) (g : submoduleAddSubmonoid R G (N.A.ev w 2)) : ∃ π : Fin 5 → FlipCondition D.n ℚ, (∀ i, subalgebraInProof_3 (A 60 R) (π i)) ∧
    (∀ u, isAdicCompleteIdeal u ∈ N.A.ev w 2 → π 4 *ᵥ u = u) ∧ ∑ i, π i = 1 ∧ (∀ i j, π i * π j = if i = j then π i else 0) ∧
      ∀ s : ℚ, 0 < s → D.subsemiringDep D (∑ i : Fin 5, s ^ (2 - (i.val : ℤ)) • π i) := by
  obtain ⟨x, -, t, -⟩ := t
  have := ForAllDataInProof.intermediateFieldSubalgebraGt.sAImpl s.1
  have : Dd (sAImpl s.1) D 0 := ⟨s⟩
  have : ∀ i j, mulIdentity (sAImpl s.1) (G i j).natAbs 0 := fun i j => .mulIdentityNatAbs (g.1 i j)
  have W : ∀ u, u ∈ submoduleInProof_3 D.L ((2 : ℝ)⁻¹ • w) 1 ↔ u ∈ N.A.ev w 2 := fun u => by
    rw [addLeN, N.A.jMemSubmoduleMatrix, matrixMapSmulEq, smul_mulVec, one_smul, inv_smul_eq_iff₀ two_ne_zero]; rfl
  generalize (2 : ℝ)⁻¹ • w = h at t W
  obtain ⟨u, hu⟩ : ∃ u : Fin D.n → MatrixMvPolynomialCondition D.n ℚ, u = fun j i => (G i j : ℚ) := ⟨_, rfl⟩
  have : K.CsImpl ℚ (sAImpl s.1) u 9 := ⟨hu ▸ K.integralBound (sAImpl s.1) 9⟩
  have u1 : ∀ v, matrixInProof_33 G *ᵥ v = ∑ j, v j • isAdicCompleteIdeal (u j) := fun v => funext fun i => by
    simp [hu, matrixInProof_33, isAdicCompleteIdeal, mulVec, dotProduct, mul_comm]
  have primrecGtUnpair : ∀ j, isAdicCompleteIdeal (u j) ∈ submoduleInProof_3 D.L h 1 := fun j => (W _).2 ((g.2 _).2 ⟨Pi.single j 1, by simp [u1, Pi.single_apply]⟩)
  have k : ∀ z : Fin D.n × Fin D.n → ℚ, (∀ p : Fin D.n × Fin D.n, (fun q : Fin D.n × Fin D.n => (ad D.L ℚ (u p.1) * ad D.L ℚ (u q.1)) p.2 q.2) ⬝ᵥ z +
      u p.1 p.2 = 0) ↔ ∀ j, ad D.L ℚ (u j) *ᵥ ∑ i, ad D.L ℚ (u i) *ᵥ (fun l => z (i, l)) = -u j := fun z => by
    simp only [funext_iff, Prod.forall, mulVec_sum, mulVec_mulVec]
    simp only [mulVec, dotProduct, Fintype.sum_prod_type, Finset.sum_apply, Pi.neg_apply, add_eq_zero_iff_eq_neg]
  obtain ⟨φ, e⟩ := (Algebra.linearMap ℚ ℝ).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 Rat.cast_injective)
  obtain ⟨p, hp, m, -, -, e1⟩ := t.rangeInclusion
  obtain ⟨v, rfl⟩ := (g.2 p).1 ((W p).1 hp)
  have m1 : ∀ p q : Fin D.n × Fin D.n, IsAlgebraicSubringCondition (A 28 R) ((ad D.L ℚ (u p.1) * ad D.L ℚ (u q.1)) p.2 q.2) := fun p q => coeffGt (sAImpl s.1) 28
  have prodEqMul : ∀ p : Fin D.n × Fin D.n, IsAlgebraicSubringCondition (A 28 R) (u p.1 p.2) := fun p => coeffGt (sAImpl s.1) 28
  obtain ⟨z, z1Impl, z2Impl⟩ := bindEqAdd (ValInvImpTheory.factorialBound (j := 28) s.1) (subgroupEquivEval (sAImpl s.1) _ 28) m1 prodEqMul (z := fun q => φ (2 * v q.1 * m q.2)) ((k _).2 fun j => by
      have a : φ ∘ h = ∑ i, ad D.L ℚ (u i) *ᵥ fun l => φ (2 * v i * m l) := by
        rw [e1, u1, sumIdentity_2, sum_mulVec, Finset.smul_sum]
        refine (map_sum (φ.compLeft _) _ _).trans (Finset.sum_congr rfl fun i _ => ?_)
        rw [matrixMapSmulEq, smul_mulVec, smul_smul, ← mulVec_smul, matrixIdentity_12]
        exact matrixIdentity_24 φ _ _
      rw [← a, mulVecDotProductEq, ← matrixIdentityMapNegEq, addLeN.1 (primrecGtUnpair j), one_smul]
      exact congrArg _ (funext fun i => LinearMap.congr_fun e _))
  rw [k] at z1Impl
  have : K.CsImpl ℚ (sAImpl s.1) z 29 := ⟨fun q => AckLeAckLtAckRightTheory.subringMono (z2Impl q.1) ValInvImpTheory.addIdentity_4.le⟩
  obtain ⟨X, hX⟩ : ∃ X, X = ∑ i, ad D.L ℚ (u i) *ᵥ fun l => z (i, l) := ⟨_, rfl⟩
  have : K.CsImpl ℚ (sAImpl s.1) X 39 := ⟨hX ▸ K.integralBound (sAImpl s.1) 39⟩
  obtain ⟨π, a, b, c⟩ := existsMatrixSubmodule_2 t (X := X) (by
    rw [hX, show isAdicCompleteIdeal _ = _ from map_sum ((Algebra.linearMap ℚ ℝ).compLeft _) _ _]
    exact sum_mem fun i _ => Submodule.subset_span ⟨_, primrecGtUnpair i, _, (matrixIdentityMapNegEq_2 _ _).symm⟩) fun y m => by
      obtain ⟨v, rfl⟩ := (g.2 y).1 ((W y).1 m)
      rw [u1, mulVec_sum]
      exact Finset.sum_congr rfl fun j _ => by rw [mulVec_smul, matrixIdentityMapNegEq_2, mulVecDotProductEq, hX, z1Impl, neg_neg]
  have : ∀ i, K.CsImpl ℚ (sAImpl s.1) (mulEqZero i) 9 := fun i => ⟨by unfold mulEqZero; exact K.integralBound (sAImpl s.1) 9⟩
  have d : elimCard (A 55 R) fun E : Fin 5 → FlipCondition D.n ℝ => ∑ i, E i = 1 ∧ ∀ i, ad D.L ℝ (isAdicCompleteIdeal X) * E i = (mulEqZero i : ℝ) • E i := aMembership_2 (sAImpl s.1) 55
  replace d := ((ncardBound (ValInvImpTheory.factorialBound s.1) (subgroupEquivEval (sAImpl s.1) _ 55) d ((a _).2 rfl)).2
    (Set.Subsingleton.countable fun _ p _ q => ((a _).1 p).trans ((a _).1 q).symm)).1
  exact ⟨π, fun i p q => totalDegreeEqAeval (d (i, p, q, ())), fun y m => b y ((W _).2 m), c⟩

end PureShimuraBounds.SiegelSetBounds.LinearIndependentEvalCondition
