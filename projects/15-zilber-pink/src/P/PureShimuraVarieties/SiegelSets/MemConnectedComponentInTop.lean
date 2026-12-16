import P.PureShimuraVarieties.SiegelSets.SeminormedAddGroupFrequently
import P.PureShimuraVarieties.SiegelSets.UpMax
import P.PureShimuraVarieties.SiegelSets.Matrix
import P.InvariantKernelsAndNorms.RootOfUnityAverages.ApplyNonnegMapSubLeAdd
import P.PureShimuraVarieties.RootsAndWeights.LieMulVecZero

set_option autoImplicit false
set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace PureShimuraBounds.SiegelSetBounds.OfNatLeMemConnectedComponentInTheory
open PureShimura PureShimura.L Matrix K
variable {F : ℕ → ℕ}

theorem mvPolynomialBound_55 {R : ℕ} (b : ContainsSpecialLinearImpl R) (i j : ℕ) : A i ((sAImpl b).mvPolynomialInProof_3 j) ≤ (sAImpl b).mvPolynomialInProof_3 (i + j) := (Function.iterate_add_apply _ _ _ _).ge
theorem existsForAllDataSubmodule (D : Dt) {R : ℕ} (b : ContainsSpecialLinearImpl R) (l : MatrixDerivationCondition D.L R) : ∃ z ∈ D.X, MvPolynomialMatrixCondition ℝ (A 65 R) z := by
  have := ForAllDataInProof.intermediateFieldSubalgebraGt.sAImpl b
  have : submoduleInProof_25 (sAImpl b) D.L 0 := ⟨l⟩
  obtain ⟨⟨y, k, a⟩, -⟩ := ncardBound (β := MatrixMvPolynomialCondition D.n ℝ) ((sAImpl b).factorialBoundIdentity 30) (subgroupEquivEval (sAImpl b) _ 30) (S := fun y => y ∈ pts D.L) (mvPolynomialValuationSubring (sAImpl b) 30) D.mem
  have : K.CsImpl ℝ (sAImpl b) y 35 := ⟨subringMonoMatrix a (mvPolynomialBound_55 b 5 30)⟩
  obtain ⟨Y, -, z, k', t, e⟩ := aevalIff_3 k D.mem
  have m : D.y₀ ∈ hermitianDomain D.L z := (congrArg (· ∈ hermitianDomain D.L z) e).mpr ((expMembership_2 ⟨D.n, D.L, z, k'⟩ Y).2 z (mem_connectedComponentIn k'))
  exact ⟨z, (connectedComponentIn_eq m).le (mem_connectedComponentIn k'), subringMonoMatrix ((ncardBound (β := MatrixMvPolynomialCondition D.n ℝ) ((sAImpl b).factorialBoundIdentity 60) (subgroupEquivEval (sAImpl b) _ 60)
    (S := fun z => z ∈ pts D.L ∧ N.polynomialMvPolynomial D z = N.polynomialMvPolynomial D y) (mvPolynomialValuationSubring (sAImpl b) 60) ⟨k', t⟩).2 (PureShimura.R.existsRangeAtTop k).countable).1 (mvPolynomialBound_55 b 5 60)⟩
theorem y0Impl (g : submoduleCompletion F) : ContainsSpecialLinearPtsCondition (casesZero F) := fun n L R b l J m =>
  (existsForAllDataSubmodule ⟨n, L, J, m⟩ b l).imp fun _ h => ⟨h.1, subringMonoMatrix h.2 (powBoundInProof_5 g (n := 99) (by omega) R)⟩

theorem valuationBound_23 {D : Dt} {R b : ℕ} (s : mvPowerSeries_3 D R) (l : A 86 R ≤ b) : SubDepCondition D b := by
  have := ForAllDataInProof.intermediateFieldSubalgebraGt.sAImpl s.1
  have : Dd (sAImpl s.1) D 0 := ⟨s⟩
  obtain ⟨c, -, Z⟩ := SupportMonomialDegCondition.evalGt D.n
  have o : {v | c * InvariantKernel.derivLogDeriv D D.y₀ v < 1} ∈ nhds D.y₀ :=
    (isOpen_lt (by unfold InvariantKernel.derivLogDeriv InvariantKernel.instValuationSubringMax; fun_prop) continuous_const).mem_nhds (by simp [InvariantKernel.derivLogDeriv, InvariantKernel.instValuationSubringMax])
  obtain ⟨q, a, h⟩ := ForAllDataInProof.idealMembership_2 (Fin D.n) _ (fun v => ∃ x ∈ D.X, ad D.L ℝ v *ᵥ x = 0 ∧ ∀ w, ad D.L ℝ v *ᵥ w = 0 → ad D.L ℝ x *ᵥ w = 0)
    ((sAImpl s.1).factorialBoundIdentity 60) (subgroupEquivEval (sAImpl s.1) _ 60) (mvPolynomialValuationSubring (sAImpl s.1) 60) ⟨D.y₀, mem_interior_iff_mem_nhds.2 (Filter.mem_of_superset o fun v o =>
      (Z D le_rfl _ (mem_connectedComponentIn D.mem) v (le_of_lt o)).imp fun x k => ⟨k.1, (k.2.2.1 x k.1).2 rfl, k.2.2.2⟩)⟩
  have : K.CsImpl ℚ (sAImpl s.1) q 65 := ⟨fun y => AckLeAckLtAckRightTheory.subringMono (a y.1) (mvPolynomialBound_55 s.1 5 60)⟩
  obtain ⟨x, hx⟩ := h (isAdicCompleteIdeal q) ((dist_self _).trans_le (by positivity))
  obtain ⟨⟨z, ⟨m, e, u⟩, a'⟩, -⟩ := ncardBound (β := MatrixMvPolynomialCondition D.n ℝ) ((sAImpl s.1).factorialBoundIdentity 80) (subgroupEquivEval (sAImpl s.1) _ 80) (S := fun x => x ∈ D.X ∧
    ad D.L ℝ (isAdicCompleteIdeal q) *ᵥ x = 0 ∧ ∀ w, ad D.L ℝ (isAdicCompleteIdeal q) *ᵥ w = 0 → ad D.L ℝ x *ᵥ w = 0) (mvPolynomialValuationSubring (sAImpl s.1) 80) hx
  replace a' := subringMonoMatrix a' (mvPolynomialBound_55 s.1 5 80)
  replace l := (subgroupEquivEval (sAImpl s.1) ((sAImpl s.1).mvPolynomialInProof_3 (5 + 80) + 1) 86).trans l
  refine ⟨z, ⟨m, (pi_norm_le_iff_of_nonneg b.cast_nonneg).2 fun i => (Complex.norm_real _).ge.trans
    ((ForAllDataInProof.denIsIntegral _ _ (P.algebraMapIff_2 Complex.ofRealHom (a' (i, ())))).1.trans (by exact_mod_cast l))⟩, subringMonoMatrix a' (Nat.le_of_succ_le l),
    Top.U.subDepIff_2.2 fun φ ψ => ?_⟩
  have k : ∀ (φ : ℝ →ₗ[ℚ] ℚ) x, ad D.L ℝ (isAdicCompleteIdeal x) *ᵥ z = 0 → ad D.L ℚ x *ᵥ (φ ∘ z) = 0 := fun φ x h => by
    rw [← matrixIdentity_24, ← matrixIdentity_12, h, Top.U.matrixPolynomial]
  refine k ψ _ ?_
  rw [mulVecDotProductEq, u _ ((matrixIdentityMapNegEq_2 _ _).trans ((congrArg isAdicCompleteIdeal (k φ q e)).trans (funext fun _ => Rat.cast_zero))), neg_zero]
theorem comapIffValuation_2 (g : submoduleCompletion F) : FiniteDimensionalStarCondition (casesZero F) := fun _ R _ s l => valuationBound_23 s ((powBoundInProof_5 g (n := 99) (by omega) R).trans l)

end PureShimuraBounds.SiegelSetBounds.OfNatLeMemConnectedComponentInTheory
