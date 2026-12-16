import P.MixedShimuraVarieties.CutOutByForms.SubmoduleCompletionContainsSpecial
import P.MixedShimuraVarieties.CutOutByForms.ContainsSpecialLinearLeSelfAdd
import P.MixedShimuraVarieties.CutOutByForms.SubmoduleCompletion
import P.MixedShimuraVarieties.MixedShimuraBounds.SubmoduleCompletionCondition
import P.PureShimuraVarieties.RootsAndWeights.OutParamNoIndex

set_option autoImplicit false
noncomputable section
namespace MixedShimuraBounds.Q.ZeroOfEvalZeroRootsMapTheory
open Matrix PureShimura MixedShimura
open SiegelOptimalBounds (integralBoundEqMin E)
open PureShimuraBounds.B (logHeightBound_2 matrixInProof_264 elimEqAdd_3)
open commuteInProof.ValuationMatrixCondition (valuationEqAeval castLeSubmodule)
open LeSelfAddLeOfAddLeftLeTheory (mulEqSubring)
open PureShimuraBounds.K (monoMvPolynomial subgroupEquivEval mulIdentity)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

variable {n g r R N : ℕ}
theorem aevalEqSpan {V : Type} [AddCommGroup V] [Module ℚ V] {S : Set V} {T : Set (MatrixMvPolynomialCondition n ℚ)} (φ : MatrixMvPolynomialCondition n ℚ →ₗ[ℚ] V) (b : ℕ)
    (h : ∀ y ∈ T, (b.factorial : ℚ) • φ y ∈ S) {x : MatrixMvPolynomialCondition n ℚ} (u : x ∈ Submodule.span ℚ T) : φ x ∈ Submodule.span ℚ S :=
  (Submodule.span_le (p := (Submodule.span ℚ S).comap φ)).2 (fun y v => by
    have := (Submodule.span ℚ S).smul_mem (b.factorial : ℚ)⁻¹ (Submodule.subset_span (h y v))
    rwa [inv_smul_smul₀ (Nat.cast_ne_zero.2 b.factorial_ne_zero)] at this) u
theorem FinrankIdentityCondition_2 {k : ℕ} {y z : MatrixMvPolynomialCondition n ℚ} (hAckBound : SiegelOptimalBounds.ContainsSpecialLinearImpl R) (l : n ≤ R) (h : matrixInProof_38 R y) (h' : ∀ i, PureShimuraBounds.matrixInProof_38 (E k R) (z i)) :
    PureShimuraBounds.matrixInProof_38 (E (k + 1) R) (∑ i, y i * z i) :=
  logHeightBound_2 (elimEqAdd_3 (B := R * E k R) _ fun i => matrixInProof_264 (h i) (h' i)) (SiegelOptimalBounds.polynomialIdentity_2 hAckBound (.pow (.add (.mul (.subInProof_2 (SiegelOptimalBounds.rBound k R)) (.subInProof_2 le_rfl))
    (.mul (.subInProof_2 (SiegelOptimalBounds.rBound k R)) (.subInProof_2 le_rfl))) (.subInProof_2 ((Finset.card_fin n).trans_le (SiegelOptimalBounds.cardLeMinpoly k l)))))

variable {D : Datum n} {μ₀ : MatrixMvPolynomialCondition n ℂ} {B : SubmoduleFinAttributeCandData g} {𝔲 : OptimalSubvarieties.Sub r} {e : RankMatrixCondition D μ₀ r B 𝔲} {U : CoeffConstantZeroCondition n}
theorem mvPolynomialInProof_200 (denIsIntegral : PureShimuraBounds.K.IsIntegralFactorialCondition) (s : AevalIffMatrixCondition e R) (lie : ∀ x ∈ U, ∀ y ∈ U, ad D.L ℚ x *ᵥ y ∈ U) (sp : U ≤ Submodule.span ℚ {x ∈ U | matrixInProof_38 R x})
    (l : (E 1 R).factorial * E 1 R ≤ N) : OptimalSubvarieties.TotalDegreeCondition (e.lieSubalgebraLieSpan U).1 N := ⟨1, fun _ => one_mulVec _, fun A h => by
  obtain ⟨x, u, rfl⟩ : A ∈ U.map e.ρ := (LieSubalgebra.lieSpan_le (K := ⟨U.map e.ρ, by
    rintro _ _ ⟨x, u, rfl⟩ ⟨y, v, rfl⟩; exact ⟨_, lie x u y v, (e.colIdentity x).2.2 y⟩⟩)).2 (fun _ v => v) h
  refine aevalEqSpan e.ρ (E 1 R) (fun y v => ?_) (sp u)
  obtain ⟨k, hk⟩ := valuationEqAeval (f := fun u : _ × _ => e.ρ y u.1 u.2) (b := E 1 R) fun u => by
    have := FinrankIdentityCondition_2 (k := 0) s.2.2.1.1.1 s.1.1 v.2 fun i => castLeSubmodule denIsIntegral (s.2.2.2.2.1 i u.1 u.2)
    rwa [mulEqSubring e.ρ y, Matrix.sum_apply]
  refine ⟨(e.lieSubalgebraLieSpan U).1.smul_mem _ (LieSubalgebra.subset_lieSpan ⟨_, v.1, rfl⟩), of fun u v => k (u, v),
    fun u v => (hk (u, v)).2.trans (Nat.cast_le.2 l), ?_⟩
  have o : SiegelModularVarieties.derivationInProof (1 : SiegelModularVarieties.submoduleAddSubmonoid (g + r)).1 = 1 := Matrix.map_one _ Int.cast_zero Int.cast_one
  rw [inv_one, o, one_mul, mul_one]
  exact Matrix.ext fun u v => (hk (u, v)).1⟩
theorem containsSpecialLinearLeSelfAdd (a : SubmoduleFrameSubalgebraEmbGraphData) (denIsIntegral : PureShimuraBounds.K.IsIntegralFactorialCondition) (li : PureShimuraBounds.B.CardCondition_2) (s : AevalIffMatrixCondition e R) (sp : U ≤ Submodule.span ℚ {x ∈ U | matrixInProof_38 R x}) :
    AdelicGaloisAction.SubmoduleSpanCondition (e.lieSubalgebraLieSpan U).2 (E 5 R) := by
  have hAckBound : SiegelOptimalBounds.ContainsSpecialLinearImpl R := s.2.2.1.1.1
  have matrixGeneralLinearGroup_2 : g ≤ R := le_self_add.trans s.2.1
  have cd : Fintype.card (SiegelModularVarieties.idealMvPowerSeries_2 g × SiegelModularVarieties.idealMvPowerSeries_2 g) ≤ E 1 R := by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    exact integralBoundEqMin hAckBound (.mul (.add (.subInProof_2 matrixGeneralLinearGroup_2) (.subInProof_2 matrixGeneralLinearGroup_2)) (.add (.subInProof_2 matrixGeneralLinearGroup_2) (.subInProof_2 matrixGeneralLinearGroup_2)))
  obtain ⟨G, hG, ht⟩ := li _ _ _ (of fun p i => B.ρ (Pi.single i 1) p.1 p.2) (hAckBound.E 1) cd
    ((Fintype.card_fin _).trans_le (SiegelOptimalBounds.cardLeMinpoly 1 s.2.2.1.2.1.2.1.1)) fun p j => logHeightBound_2 (castLeSubmodule denIsIntegral (s.2.2.1.2.2.2 j p.1 p.2)) (SiegelOptimalBounds.rBound 1 R)
  generalize hP : (of fun (p : SiegelModularVarieties.idealMvPowerSeries_2 g × SiegelModularVarieties.idealMvPowerSeries_2 g) i => B.ρ (Pi.single i 1) p.1 p.2) = P at hG
  have ev : ∀ x u v, B.ρ x u v = (P *ᵥ x) (u, v) := fun x u v => by
    rw [mulEqSubring, ← hP]; simp [Matrix.sum_apply, mulVec, dotProduct, mul_comm]
  choose c hc using fun i => (B.singleIdentity_6.2.1 _).1 (MixedShimura.L.coeffMembership_3 a (e.colIdentity (Pi.single i 1)).1)
  have h : ∀ i j, PureShimuraBounds.matrixInProof_38 (E 3 R) (AdelicGaloisAction.degreeOfEqMinpoly B.e (c i) (e.α *ᵥ Pi.single i 1) j) := fun i j => by
    obtain ⟨j, rfl⟩ := B.e.surjective j
    rcases j with j | j <;> simp only [AdelicGaloisAction.degreeOfEqMinpoly, Function.comp, Equiv.symm_apply_apply, Sum.elim_inl, Sum.elim_inr]
    · rw [show c i = G *ᵥ (P *ᵥ c i) from B.singleIdentity_6.1 (Matrix.ext fun u v => by rw [ev, ev, mulVec_mulVec, mulVec_mulVec, hG])]
      refine logHeightBound_2 (elimEqAdd_3 (B := E 2 R * R) _ fun p => matrixInProof_264 (SiegelOptimalBounds.addIdentity_3 1 1 R ▸ ht j p) ?_) (SiegelOptimalBounds.polynomialIdentity_2 (k := 2) hAckBound (.pow (.add
        (.mul (.subInProof_2 le_rfl) (.subInProof_2 (SiegelOptimalBounds.rBound 2 R))) (.mul (.subInProof_2 le_rfl) (.subInProof_2 (SiegelOptimalBounds.rBound 2 R)))) (.subInProof_2 (SiegelOptimalBounds.up cd))))
      rw [← ev _ p.1 p.2, hc]
      exact castLeSubmodule denIsIntegral (s.2.2.2.2.1 i _ _)
    · simpa using logHeightBound_2 (castLeSubmodule denIsIntegral (s.2.2.2.1 j i)) (SiegelOptimalBounds.rBound 3 R)
  have k1Impl : ∀ x : MatrixMvPolynomialCondition n ℚ, B.ρ (∑ i, x i • c i) = OptimalSubvarieties.coeffMembership (e.ρ x) := fun x => by
    rw [map_sum, mulEqSubring e.ρ x]
    ext p q; simp [hc, OptimalSubvarieties.coeffMembership, Matrix.sum_apply]
  have k2Impl : ∀ x : MatrixMvPolynomialCondition n ℚ, Fintype.linearCombination ℚ (fun i => AdelicGaloisAction.degreeOfEqMinpoly B.e (c i) (e.α *ᵥ Pi.single i 1)) x =
      AdelicGaloisAction.degreeOfEqMinpoly B.e (∑ i, x i • c i) (e.α *ᵥ x) := fun x => funext fun j => by
    obtain ⟨j, rfl⟩ := B.e.surjective j
    rcases j with j | j <;> simp [Fintype.linearCombination_apply, AdelicGaloisAction.degreeOfEqMinpoly, mulVec, dotProduct, mul_comm, Pi.single_apply]
  refine Submodule.span_le.2 ?_
  rintro _ ⟨x, w, y, u, rfl⟩
  rw [show y = ∑ i, x i • c i from B.singleIdentity_6.1 (u.trans (k1Impl x).symm), ← k2Impl]
  refine aevalEqSpan _ (E 4 R) (fun y v => ?_) (sp w)
  obtain ⟨k, hk⟩ := valuationEqAeval fun j => FinrankIdentityCondition_2 hAckBound s.1.1 v.2 fun i => h i j
  exact ⟨Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, v.1, _, k1Impl y, k2Impl y⟩), k, funext fun j => by
    rw [Pi.smul_apply, Fintype.linearCombination_apply, Finset.sum_apply]; exact (hk j).1.symm,
    fun j => (hk j).2.trans (Nat.cast_le.2 (SiegelOptimalBounds.polynomialIdentity_2 (k := 4) hAckBound (.mul (.primrecGtFactorial (.subInProof_2 le_rfl)) (.subInProof_2 le_rfl))))⟩

theorem starIdentityLie (a : SubmoduleFrameSubalgebraEmbGraphData) (l1 : LieMinpolyIdentityCondition) (autInProof : IsAlgClosedDenCondition) (denIsIntegral : PureShimuraBounds.K.IsIntegralFactorialCondition) (li : PureShimuraBounds.B.CardCondition_2) (smImpl : PureShimuraBounds.MatrixNatCastNatAbsTheory.ContainsSpecialLinearSubDepCondition) {F : ℕ → ℕ} (G : PureShimuraBounds.submoduleCompletion F) :
    SubmoduleSpanCondition_15 (PureShimuraBounds.casesZero F) := by
  rintro n D μ₀ p g r B 𝔲 e R U starIdentity_2 lie sp ⟨μ, m⟩
  have hAckBound : PureShimuraBounds.ContainsSpecialLinearImpl R := starIdentity_2.2.2.1.1.1
  have no := (((l1 g r B).2 _ _).1 ((autInProof n D μ₀ p g r B 𝔲 e).2.2.1 U lie μ m).1).1
  have toNNRealInProof := starIdentity_2.2.2.1.2.2.1
  obtain ⟨c, cl, hc⟩ := smImpl B.E R hAckBound ⟨toNNRealInProof.2.1.1, fun i j k => Int.ofNat_le.1 ((Int.natCast_natAbs _).trans_le (toNNRealInProof.2.1.2 i j k))⟩
  obtain ⟨N, submoduleMatrix, N2⟩ := (hc _ _ (containsSpecialLinearLeSelfAdd a denIsIntegral li starIdentity_2 sp)).1 _ no.2
  have : mulIdentity (monoMvPolynomial G hAckBound) (E 1 R) 1 := ⟨ackBoundPowBound G (m := 0) hAckBound le_rfl⟩
  have : mulIdentity (monoMvPolynomial G hAckBound) (E 5 R) 1 := ⟨ackBoundPowBound G (m := 0) hAckBound le_rfl⟩
  have : mulIdentity (monoMvPolynomial G hAckBound) c 4 := ⟨cl.trans (PureShimuraBounds.K.powBoundInProof_5 G (n := 4) (by norm_num) R)⟩
  exact ⟨mvPolynomialInProof_200 denIsIntegral starIdentity_2 lie sp (subgroupEquivEval (monoMvPolynomial G hAckBound) _ 99), N, submoduleMatrix.trans (subgroupEquivEval (monoMvPolynomial G hAckBound) _ 99), N2⟩
end MixedShimuraBounds.Q.ZeroOfEvalZeroRootsMapTheory
