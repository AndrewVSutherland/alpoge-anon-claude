import P.MixedShimuraVarieties.CutOutByForms.RangeIdentityPderivIdentity
import P.MixedShimuraVarieties.ThetaFormComparison.ProdMemF
import P.MixedShimuraVarieties.LieAlgebraLifts.Nonnegative

set_option autoImplicit false
noncomputable section
namespace MixedShimuraBounds.LeSelfAddLeOfAddLeftLeTheory
open Matrix PureShimura MixedShimura Set MvPolynomial
open OptimalSubvarieties.JacobiForms (computableGtSub ackMembershipMembership oneNeZeroOneSmul detLogIff)
open SiegelOptimalBounds (MvPolynomialEvalCondition_5 SubfieldWittVectorCondition Le integralBoundEqMin E)
open MixedSiegelBounds.A (univInProof_10 ncardCard_2 cardInProof_33 kkImpl affineHeightIdeal)
open SiegelModularVarieties (IdealIndRenameBindData)
open SiegelModularVarieties.F (isHomogeneousIdentity)
open CharZeroSubmoduleCondition (closedUniv)
open PureShimuraBounds.B (logHeightBound_2 matrixInProof_264 elimEqAdd_3)
open commuteInProof.ValuationMatrixCondition (valuationEqAeval castLeSubmodule)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

section
variable {P κ : Type} {X W Y : Set P} {θ : P → κ → ℂ} {ω δ : ℕ}
theorem univInProof_3 (s : W ⊆ X) (h : ∀ p ∈ X, p ∉ W → ∃ Q, SubfieldWittVectorCondition univ δ Q ∧ eval (θ p) Q ≠ 0 ∧ ∀ q ∈ W, eval (θ q) Q = 0) :
    MvPolynomialEvalCondition_5 X θ univ δ W := ⟨{Q | SubfieldWittVectorCondition univ δ Q ∧ ∀ q ∈ W, eval (θ q) Q = 0}, fun _ h => h.1, Set.ext fun p =>
  ⟨fun m => ⟨s m, fun _ u => u.2 p m⟩, fun m => by_contra fun n => let ⟨Q, a, b, c⟩ := h p m.1 n; b (m.2 Q ⟨a, c⟩)⟩⟩
theorem ringHomBound [Fintype κ] (fx : SiegelOptimalBounds.subgroupRingAut) {𝒯} (minpolyIdentity : SiegelModularVarieties.F.ModelInProof X θ 𝒯) (hX : SiegelModularVarieties.F.Subvariety X (isHomogeneousIdentity θ) X) (l : Fintype.card κ + 2 ≤ ω)
    (dX : MixedSiegelBounds.MvPolynomialUnivCondition θ (SiegelModularVarieties.F.dim X (isHomogeneousIdentity θ) X) ω X) (c : MvPolynomialEvalCondition_5 X θ univ δ W) (l1 : ω ^ kkImpl (Fintype.card κ) + 1 ≤ δ)
    (l2Impl : Fintype.card κ + 2 ≤ δ) (s : Y ⊆ W) (t : ∀ z ∈ W, ∃ y ∈ Y, IdealIndRenameBindData (θ y) (θ z)) :
    PureShimuraBounds.B.ZModTailDistSigData Y θ (δ ^ kkImpl (Fintype.card κ)) := fun U F Q h q => by
  classical
  obtain ⟨-, n2Impl, toNNRealSubmodule, -⟩ := fx.submoduleMatrix_13 _ _ _ (fx.coeffX_2 _ _ _ _ _ minpolyIdentity).1
  have cUImpl : MvPolynomialEvalCondition_5 X θ univ δ {z ∈ X | θ z ∈ U} := univInProof_3 (fun _ u => u.1) fun p u n => by
    obtain ⟨f, f1, f2⟩ := not_forall₂.1 fun v => n ⟨u, (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff U _).1 v⟩
    have ev : ∀ v, eval v (∑ i, C (f fun j => if i = j then 1 else 0) * MvPolynomial.X i) = f v := fun v => by
      rw [LinearMap.pi_apply_eq_sum_univ f v]; simp [mul_comm]
    exact ⟨_, ⟨⟨1, by omega, IsHomogeneous.sum _ _ _ fun i _ => isHomogeneous_C_mul_X _ _⟩, fun _ => trivial⟩, (ev _).trans_ne f2,
      fun z v => (ev _).trans ((Submodule.mem_dualAnnihilator f).1 f1 _ v.2)⟩
  have cVImpl := univInProof_10 c cUImpl
  have nonnegativeStarIdentity : Y ⊆ X := s.trans (computableGtSub (closedUniv c))
  refine ((ncard_coe_finset Q).ge.trans (ncard_le_ncard_of_injOn (fun x => {z ∈ X | IdealIndRenameBindData (θ x) (θ z)}) (fun x m => ?_)
    (fun x m x' m' e => (q x m).2.2 x' m' (e.ge ⟨nonnegativeStarIdentity (q x' m').1, oneNeZeroOneSmul _⟩).2) (n2Impl _ (closedUniv cVImpl)).1)).trans
    (ncardCard_2 fx minpolyIdentity (cardInProof_33 fx minpolyIdentity hX l dX) l1 l2Impl cVImpl).1
  have u := nonnegativeStarIdentity (q x m).1
  have o : x ∈ {z ∈ X | IdealIndRenameBindData (θ x) (θ z)} := ⟨u, oneNeZeroOneSmul _⟩
  have k : ∀ {Z}, SiegelModularVarieties.F.ClosedImpl X (isHomogeneousIdentity θ) Z → x ∈ Z → {z ∈ X | IdealIndRenameBindData (θ x) (θ z)} ⊆ Z := fun z v w i => (ackMembershipMembership z u i.1 i.2).2 v
  refine ⟨⟨⟨detLogIff minpolyIdentity.ne u, ⟨x, o⟩, fun Z Z' z z' v => (v o).imp (k z) (k z')⟩, k (closedUniv cVImpl) ⟨s (q x m).1, u, (q x m).2.1⟩⟩,
    fun Z z v => ?_⟩
  obtain ⟨_, ⟨y, y1Impl, rfl⟩, y2⟩ := (toNNRealSubmodule ((fun y => {z ∈ X | IdealIndRenameBindData (θ y) (θ z)}) '' {y ∈ (F : Set P) | y ∈ Y})
    ((F.finite_toSet.subset (sep_subset _ _)).image _) (forall_mem_image.2 fun y i => detLogIff minpolyIdentity.ne (nonnegativeStarIdentity i.2))).2 Z z.1 fun w i => by
      obtain ⟨y, y1Impl, y2⟩ := t w (z.2 i).1
      obtain ⟨y', a, b, d⟩ := h y y1Impl ((ackMembershipMembership (closedUniv cUImpl) (nonnegativeStarIdentity y1Impl) (z.2 i).2.1 y2).1 (z.2 i).2).2
      exact ⟨_, ⟨y', ⟨a, b⟩, rfl⟩, (ackMembershipMembership (detLogIff minpolyIdentity.ne (nonnegativeStarIdentity b)) (nonnegativeStarIdentity y1Impl) (z.2 i).2.1 y2).2 ⟨nonnegativeStarIdentity y1Impl, d⟩⟩
  exact fun w i => (ackMembershipMembership (detLogIff minpolyIdentity.ne u) (nonnegativeStarIdentity y1Impl.2) (y2 i).1 (y2 i).2).2 ((ackMembershipMembership (detLogIff minpolyIdentity.ne u) (nonnegativeStarIdentity y1Impl.2) u (y2 (v o)).2).1 o)
end

theorem aevalEqSpan {V ι : Type} [AddCommGroup V] [Module ℚ V] [Fintype ι] {S : Set V} {z : ι → V} {b : ℕ}
    (h : ∀ i, (b.factorial : ℚ) • z i ∈ S) (x : ι → ℚ) : ∑ i, x i • z i ∈ Submodule.span ℚ S := sum_mem fun i _ => by
  rw [← inv_smul_smul₀ (Nat.cast_ne_zero.2 b.factorial_ne_zero : (b.factorial : ℚ) ≠ 0) (z i)]
  exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.subset_span (h i)))
theorem mulEqSubring {V : Type} [AddCommGroup V] [Module ℚ V] {n : ℕ} (φ : MatrixMvPolynomialCondition n ℚ →ₗ[ℚ] V) (x : MatrixMvPolynomialCondition n ℚ) : φ x = ∑ i, x i • φ (Pi.single i 1) := by
  conv_lhs => rw [pi_eq_sum_univ' x, map_sum]
  simp only [map_smul]

variable {n g r R N : ℕ} {D : Datum n} {μ₀ : MatrixMvPolynomialCondition n ℂ} {B : SubmoduleFinAttributeCandData g} {𝔲 : OptimalSubvarieties.Sub r} {e : RankMatrixCondition D μ₀ r B 𝔲}
theorem mvPolynomialInProof_200 (denIsIntegral : PureShimuraBounds.K.IsIntegralFactorialCondition) (s : AevalIffMatrixCondition e R) (l : R.factorial * R ≤ N) : OptimalSubvarieties.TotalDegreeCondition (e.lieSubalgebraLieSpan ⊤).1 N := ⟨1, fun _ => one_mulVec _, fun A h => by
  obtain ⟨x, rfl⟩ : A ∈ LinearMap.range e.ρ := (LieSubalgebra.lieSpan_le (K := ⟨LinearMap.range e.ρ, by
    rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩; exact ⟨_, (e.colIdentity x).2.2 y⟩⟩)).2 (by rintro _ ⟨x, -, rfl⟩; exact ⟨x, rfl⟩) h
  rw [mulEqSubring]
  refine aevalEqSpan (b := R) (fun i => ?_) x
  obtain ⟨k, hk⟩ := valuationEqAeval fun u : _ × _ => castLeSubmodule denIsIntegral (s.2.2.2.2.1 i u.1 u.2)
  refine ⟨(e.lieSubalgebraLieSpan ⊤).1.smul_mem _ (LieSubalgebra.subset_lieSpan ⟨_, trivial, rfl⟩), of fun u v => k (u, v),
    fun u v => (hk (u, v)).2.trans (Nat.cast_le.2 l), ?_⟩
  have o : SiegelModularVarieties.derivationInProof (1 : SiegelModularVarieties.submoduleAddSubmonoid (g + r)).1 = 1 := Matrix.map_one _ Int.cast_zero Int.cast_one
  rw [inv_one, o, one_mul, mul_one]
  exact Matrix.ext fun u v => (hk (u, v)).1⟩
theorem containsSpecialLinearLeSelfAdd (a : SubmoduleFrameSubalgebraEmbGraphData) (denIsIntegral : PureShimuraBounds.K.IsIntegralFactorialCondition) (li : PureShimuraBounds.B.CardCondition_2) (s : AevalIffMatrixCondition e R) : AdelicGaloisAction.SubmoduleSpanCondition (e.lieSubalgebraLieSpan ⊤).2 (E 4 R) := by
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
  refine Submodule.span_le.2 ?_
  rintro _ ⟨x, -, y, u, rfl⟩
  obtain rfl : y = ∑ i, x i • c i := B.singleIdentity_6.1 (by
    rw [u, map_sum, mulEqSubring e.ρ x]
    ext p q; simp [hc, OptimalSubvarieties.coeffMembership, Matrix.sum_apply])
  rw [show AdelicGaloisAction.degreeOfEqMinpoly B.e (∑ i, x i • c i) (e.α *ᵥ x) = ∑ i, x i • AdelicGaloisAction.degreeOfEqMinpoly B.e (c i) (e.α *ᵥ Pi.single i 1) from funext fun j => by
    obtain ⟨j, rfl⟩ := B.e.surjective j
    rcases j with j | j <;> simp [AdelicGaloisAction.degreeOfEqMinpoly, mulVec, dotProduct, mul_comm, Pi.single_apply]]
  refine aevalEqSpan (b := E 3 R) (fun i => ?_) x
  obtain ⟨k, hk⟩ := valuationEqAeval (h i)
  exact ⟨Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, trivial, _, hc i, rfl⟩), k, funext fun j => (hk j).1.symm,
    fun j => (hk j).2.trans (Nat.cast_le.2 (SiegelOptimalBounds.polynomialIdentity_2 (k := 3) hAckBound (.mul (.primrecGtFactorial (.subInProof_2 le_rfl)) (.subInProof_2 le_rfl))))⟩
end MixedShimuraBounds.LeSelfAddLeOfAddLeftLeTheory
