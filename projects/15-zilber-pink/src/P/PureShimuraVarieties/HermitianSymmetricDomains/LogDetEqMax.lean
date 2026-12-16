import P.PureShimuraVarieties.DerivativeEstimates.AddBoundCanonicalHeights
import P.PureShimuraVarieties.HermitianSymmetricDomains.EvaluatedMatrixDeterminant
import P.PureShimuraVarieties.HermitianSymmetricDomains.AdjoinIffDetMatrix
import P.PureShimuraVarieties.HermitianSymmetricDomains.SubmoduleIffSubmodule
import P.PureShimuraVarieties.HermitianSymmetricDomains.ConnectedComponentInSubsetReplace
import P.PureShimuraVarieties.HermitianSymmetricDomains.InjInd

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace PureShimura.InvariantKernel.onePoint_31
open Matrix MvPolynomial Filter Topology PureShimura.AutomorphicForms.P PureShimura.L
open PureShimura.HeckeWronskians (IsAlgebraicSubringCondition)
open PureShimura.HeckeWronskians.P (algebraicNumbersIffIsAlgebraic)
open PureShimura.MonodromyFramework (MatrixIsOpenConvexIsConnectedData)
open PureShimura.MonodromyFramework.AlgImpl (canonicalHeightsMulNonneg)
open SiegelModularVarieties.F (AlgebraicNumbersImpl totalDegreeEqAeval)
open W (IsStarProjectionCondition RankMatrixCondition SubringLamCondition_2 CardCondition ZsImpl)
variable {D : Dt} {M k k' : ℕ} {f f' : MatrixMvPolynomialCondition D.n ℝ → ℂ}

theorem maxIdentity (p : 0 < M) (d : 3 ∣ M) : MatrixZModCondition D (D.subMembership M) ((D.subMembership M).relIndex (D.subMembership 3)) := by
  have : NeZero M := ⟨p.ne'⟩
  let ψ : FlipCondition D.n ℤ →+* FlipCondition D.n (ZMod M) := (Int.castRingHom (ZMod M)).mapMatrix
  have : Finite (FlipCondition D.n (ZMod M)) := inferInstanceAs (Finite (Fin D.n → Fin D.n → ZMod M))
  have le : ((Units.map ψ.toMonoidHom).comp (D.subMembership 3).subtype).ker ≤ (D.subMembership M).subgroupOf (D.subMembership 3) := fun γ h => by
    have z : ψ (γ.1.1 - 1) = 0 := by rw [map_sub, map_one, sub_eq_zero]; exact congrArg Units.val h
    exact Subgroup.subset_closure ⟨canonicalHeightsMulNonneg γ.2, fun i j => (ZMod.intCast_zmod_eq_zero_iff_dvd _ M).1 (congrFun₂ z i j)⟩
  exact ⟨Subgroup.closure_mono fun γ h => ⟨h.1, fun i j => (Int.natCast_dvd_natCast.2 d).trans (h.2 i j)⟩,
    Nat.pos_of_ne_zero (Subgroup.finiteIndex_of_le le).index_ne_zero, le_rfl⟩
theorem subringGtMul (h : D.subringInProof_4 M k f) (h' : D.subringInProof_4 M k' f') : D.subringInProof_4 M (k + k') fun y => f y * f' y :=
  ⟨(subalgebraInProof_6 D).mul_mem h.1 h'.1, fun γ m y hy => by
    beta_reduce
    rw [h.2 γ m y hy, h'.2 γ m y hy, pow_add, mul_mul_mul_comm]⟩
theorem subringGtSub (h : D.subringInProof_4 M k f) (h' : D.subringInProof_4 M k f') : D.subringInProof_4 M k fun y => f y - f' y :=
  ⟨(subalgebraInProof_6 D).sub_mem h.1 h'.1, fun γ m y hy => by
    beta_reduce
    rw [h.2 γ m y hy, h'.2 γ m y hy, mul_sub]⟩
theorem subringGtPow (h : D.subringInProof_4 M k f) (a : ℕ) : D.subringInProof_4 M (k * a) fun y => f y ^ a :=
  ⟨(subalgebraInProof_6 D).pow_mem h.1 a, fun γ m y hy => by
    beta_reduce
    rw [h.2 γ m y hy, mul_pow, pow_mul]⟩
theorem idealIffSubmodule {r : ℕ} {z : MatrixMvPolynomialCondition D.n ℝ → Fin r → ℂ} (s : Span D D.X (D.subringInProof_4 M k) z) :
    D.subringInProof_4 M k f ↔ ∃ f' ∈ Submodule.span ℂ (Set.range fun i y => z y i), Set.EqOn f f' D.X := by
  refine ⟨fun h => ?_, fun ⟨f', m, e⟩ => ?_⟩
  · obtain ⟨b, hb⟩ := s.2 f h
    exact ⟨_, (Submodule.mem_span_range_iff_exists_fun ℂ).2 ⟨b, rfl⟩, fun y hy => (hb y hy).trans (Finset.sum_apply y _ fun i => b i • fun y => z y i).symm⟩
  obtain ⟨b, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 m
  refine ⟨powGtMem (sum_mem (S := subalgebraInProof_6 D) fun i _ => (subalgebraInProof_6 D).smul_mem (s.1 i).1 (b i)) e, fun γ m y hy => ?_⟩
  rw [e hy, e (arithmeticActionMembership (canonicalHeightsMulNonneg m) hy), Finset.sum_apply, Finset.sum_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => (congrArg (b i * ·) ((s.1 i).2 γ m y hy)).trans (mul_left_comm _ _ _)
theorem lieClosure : F.LieClosureCondition := submoduleIffSubmodule lieInProof_3 lieInProof_6
theorem closureInclusion_6 : D.X ⊆ closure {x | D.FiniteDimensionalStarCondition x} := fun x hx =>
  closure_mono (fun _ => And.right) ((lieClosure D).2.2 ⊤ x ⟨hx, fun _ _ _ _ => trivial, yMemSubmodule⟩)
theorem mvPowerSeriesDvdDiagonal {κ : Type} [Fintype κ] {θ : MatrixMvPolynomialCondition D.n ℝ → κ → ℂ} {x : MatrixMvPolynomialCondition D.n ℝ} {i : κ} (n : θ x i ≠ 0) {Q : MvPolynomial κ ℂ}
    (q : Q.IsHomogeneous k) : eval (θ x) Q = θ x i ^ k * eval (totalDegreeEqAeval θ i x) Q :=
  (congrArg (eval · Q) (show θ x = θ x i • totalDegreeEqAeval θ i x from _root_.funext fun _ => (mul_div_cancel₀ _ n).symm)).trans (RelAevalAllRelData.mvPolynomialIdentity_2 q _ _)

theorem mvPolynomialIdentity_87 (valueEqZero_48 : ContainsSpecialLinearCondition_2) (c : MatrixIsOpenConvexIsConnectedData D) (b : ContainsSpecialLinearImpl D) {w r Δ g e : ℕ} {z : MatrixMvPolynomialCondition D.n ℝ → Fin r → ℂ} (E : RankMatrixCondition D M w z Δ) (instMaxInProof_2 : ∀ y ∈ D.X, z y ≠ 0)
    {A : Set _} {B : ℝ} (starIdentity_2 : SubringLamCondition_2 D M (2 * w) A) (hA : ∀ y ∈ A, D.sd y = 0 ∧ CardCondition B (z y)) {κ ι : Type} [Fintype κ] {θ : MatrixMvPolynomialCondition D.n ℝ → κ → ℂ}
    (wt : mvPolynomialInProof_2.submoduleInProof_3 D M θ k) (al : ∀ x, D.FiniteDimensionalStarCondition x → ∃ i, θ x i ≠ 0 ∧ ∀ j, IsAlgebraicSubringCondition (totalDegreeEqAeval θ i x j)) {G : ι → MatrixMvPolynomialCondition D.n ℝ → ℂ} (g1 : ∀ J, D.subringInProof_4 M g (G J))
    (g2 : ∀ y ∈ D.X, ∃ J, G J y ≠ 0) (continuousLinearMapInProof : ∀ x, D.FiniteDimensionalStarCondition x → ∀ I J, IsAlgebraicSubringCondition (G I x / G J x)) (mvPolynomialAddBound : w + g = k * e) :
    ∃ P : Fin r → MvPolynomial κ ℂ, (∀ i, (P i).IsHomogeneous e ∧ ∀ μ, IsAlgebraic ℚ ((P i).coeff μ)) ∧
      (∃ y ∈ D.X, ∃ i, eval (θ y) (P i) ≠ 0) ∧ ∀ y ∈ D.X, ∃ s : ℂ, (fun i => eval (θ y) (P i)) = s • z y := by
  choose P p1 p2 using fun i J => (wt.2 e _).1 (mvPolynomialAddBound ▸ subringGtMul (E.isHomogeneousIdentity i) (g1 J))
  obtain ⟨x₀, x0⟩ := closure_nonempty_iff.1 ⟨_, closureInclusion_6 (mvPolynomialEqSum (D := D))⟩
  obtain ⟨i₀, n1⟩ := Function.ne_iff.1 (instMaxInProof_2 x₀ x0.1)
  obtain ⟨J₀, n2Impl⟩ := g2 x₀ x0.1
  obtain ⟨c₀, toNNRealSubmodule, powBoundInProof_3⟩ := al x₀ x0
  obtain ⟨l, Λ, l1, l2Impl, expLeNorm⟩ := HeckeWronskians.P.proj κ (right_ne_zero_of_mul (((p2 i₀ J₀ x₀ x0.1).trans (mvPowerSeriesDvdDiagonal toNNRealSubmodule (p1 i₀ J₀))).symm.trans_ne
    (mul_ne_zero n1 n2Impl)))
  have q1Impl := fun i J => (expLeNorm (P i J)).1 e (p1 i J)
  have key : ∀ x, D.FiniteDimensionalStarCondition x → ∀ i I j J α β, IsAlgebraicSubringCondition α → IsAlgebraicSubringCondition β → z x i * G I x * α = z x j * G J x * β →
      eval (θ x) (map AlgebraicNumbersImpl.subtype (Λ (P i I))) * α = eval (θ x) (map AlgebraicNumbersImpl.subtype (Λ (P j J))) * β := fun x h i I j J α β a a' u => by
    obtain ⟨t, t1, t2⟩ := al x h
    rw [p2 i I x h.1, p2 j J x h.1, mvPowerSeriesDvdDiagonal t1 (p1 i I), mvPowerSeriesDvdDiagonal t1 (p1 j J), mul_assoc, mul_assoc] at u
    rw [mvPowerSeriesDvdDiagonal t1 (q1Impl i I), mvPowerSeriesDvdDiagonal t1 (q1Impl j J), mul_assoc, mul_assoc, (expLeNorm _).2 _ t2, (expLeNorm _).2 _ t2, ← l2Impl _ _ a, ← l2Impl _ _ a',
      mul_left_cancel₀ (pow_ne_zero _ t1) u]
  have addLePow : eval (θ x₀) (map AlgebraicNumbersImpl.subtype (Λ (P i₀ J₀))) ≠ 0 := by
    rw [mvPowerSeriesDvdDiagonal toNNRealSubmodule (q1Impl _ _), (expLeNorm _).2 _ powBoundInProof_3, l1, mul_one]; exact pow_ne_zero _ toNNRealSubmodule
  have q2Impl : ∀ i μ, IsAlgebraic ℚ ((map AlgebraicNumbersImpl.subtype (Λ (P i J₀))).coeff μ) := fun i μ => by
    rw [coeff_map]; exact algebraicNumbersIffIsAlgebraic.1 (Subtype.prop _)
  obtain ⟨Q, hQ⟩ : ∃ Q : Fin r → ι → MvPolynomial κ ℂ, ∀ i J, map AlgebraicNumbersImpl.subtype (Λ (P i J)) = Q i J := ⟨_, fun _ _ => rfl⟩
  simp only [hQ] at q1Impl q2Impl key addLePow
  have algebraMapIdentity_5 : ∀ i J, D.subringInProof_4 M (w + g) fun y => eval (θ y) (Q i J) := fun i J => mvPolynomialAddBound ▸ (wt.2 e _).2 ⟨_, q1Impl i J, fun _ _ => rfl⟩
  have : Nonempty ι := ⟨J₀⟩
  choose! τ hτ using g2
  have con : ∀ i I J, Set.EqOn (fun x => eval (θ x) (Q i I) * G J x) (fun x => eval (θ x) (Q i J) * G I x) D.X := fun i I J =>
    Set.EqOn.of_subset_closure (s := {x | D.FiniteDimensionalStarCondition x}) (fun x h => by
      have := key x h i I i J _ _ (continuousLinearMapInProof x h J (τ x)) (continuousLinearMapInProof x h I (τ x)) (by ring)
      rwa [mul_div_assoc', mul_div_assoc', div_left_inj' (hτ x h.1)] at this) (continuousOnGtFderiv c (subringGtMul (algebraMapIdentity_5 i I) (g1 J)).1.1)
      (continuousOnGtFderiv c (subringGtMul (algebraMapIdentity_5 i J) (g1 I)).1.1) (fun _ q => q.1) closureInclusion_6
  obtain ⟨u, hu⟩ : ∃ u : Fin r → MatrixMvPolynomialCondition D.n ℝ → ℂ, ∀ i J, ∀ y ∈ D.X, eval (θ y) (Q i J) = u i y * G J y :=
    ⟨fun i y => eval (θ y) (Q i (τ y)) / G (τ y) y, fun i J y hy => by
      rw [div_mul_eq_mul_div, eq_div_iff (hτ y hy)]; exact con i J (τ y) hy⟩
  have primeInProof : ∀ i, D.subringInProof_4 M w (u i) := fun i => arithmeticActionIff.1 (valueEqZero_48 D _ _ w g _ _ _ E.pos.1 b (maxIdentity E.pos.2.1 E.pos.2.2.1) (arithmeticActionIff.2 (algebraMapIdentity_5 i J₀))
    (arithmeticActionIff.2 (g1 J₀)) ⟨x₀, x0.1, n2Impl⟩ ((pullIff c).2 fun v hvImpl => by
      have n := hτ _ (c.bij.1 v hvImpl).1
      have a := analyticOnNhdBall_2 c (g1 (τ (c.pt v))).1.1 v hvImpl
      exact (((analyticOnNhdBall_2 c (algebraMapIdentity_5 i (τ (c.pt v))).1.1 v hvImpl).div a n).congr (((a.continuousAt.eventually_ne n).and
        (c.op.1.eventually_mem hvImpl)).mono fun v' m => (div_eq_iff m.1).2
          (hu i _ _ (c.bij.1 v' m.2).1))).differentiableAt.differentiableWithinAt) (hu i J₀))
  refine ⟨fun i => Q i J₀, fun i => ⟨q1Impl i J₀, q2Impl i⟩, ⟨x₀, x0.1, i₀, addLePow⟩, fun y hy => ?_⟩
  obtain ⟨j, n⟩ := Function.ne_iff.1 (instMaxInProof_2 y hy)
  refine ⟨u j y * G J₀ y / z y j, _root_.funext fun i => ?_⟩
  have par := starIdentity_2.2 _ (two_mul w).ge _ (subringGtSub (subringGtMul (primeInProof i) (E.isHomogeneousIdentity j)) (subringGtMul (primeInProof j) (E.isHomogeneousIdentity i))) (fun x m => by
    obtain ⟨a1, -, s, s0, a2⟩ := hA x m
    have hx := starIdentity_2.1 m
    have := key x (((lieClosure D).2.1 x hx).2 a1) i (τ x) j (τ x) _ _ ((a2 j).1.isAlgebraic.extendScalars Int.cast_injective)
      ((a2 i).1.isAlgebraic.extendScalars Int.cast_injective) (by ring)
    rw [hu _ _ x hx, hu _ _ x hx] at this
    exact mul_left_cancel₀ (mul_ne_zero (hτ x hx) s0) (by linear_combination this)) y hy
  rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff n, hu _ _ y hy]
  linear_combination G J₀ y * par

theorem logDetEqMax (a2 : SiegelModularVarieties.F.SubfieldCountableCondition_2) (mkHu : F.CardMvPolynomialCondition) (addBound_2 : MonodromyFramework.BasisDifferentiableCondition) (wo : MonodromyFramework.SubringMatrixCondition) (disjointCen : AdelicGaloisAction.SubringPderivDivisibilityCondition) (pc : AdelicGaloisAction.submoduleInProof_14) (hk : AdelicGaloisAction.YPairCondition) (valueEqZero_48 : ContainsSpecialLinearCondition_2) (S : EvenAevalIdentityValuationData) : ContainsSpecialLinearSpanCondition S :=
  fun D M w r z Δ A B b E sp starIdentity_2 hA => by
  generalize S.C D = C
  obtain ⟨-, p, d, finsuppStrictBound, -⟩ := E.pos
  obtain ⟨c, -⟩ := addBound_2 D
  have addBound_3 := connectedComponentInSubsetReplace lieInProof_3 lieInProof_6 continuousContinuous comapIdentityConnectedComponentIn
  have wz := AdelicGaloisAction.Ab.injInd lieInProof_3 lieInProof_6 addBound_3
  have bs := (C.base M p d).1
  obtain ⟨k, wt⟩ := bs.full
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero wt.1.ne'
  obtain ⟨a, a0, ha⟩ := HeckeWronskians.P.mvPolynomialEqEval_3 c a2 canonicalHeights addBound_3 lieClosure mkHu wo wz disjointCen pc hk p d wt
  obtain ⟨⟨β, hβ⟩, -⟩ := AlgebraicCoordinates.AntilipschitzIsBoundedPreimageTheory.adjoinIffDetMatrix lieInProof_3 lieInProof_6 addBound_2 D
  have al : ∀ x, D.FiniteDimensionalStarCondition x → ∃ i, C.θ M x i ≠ 0 ∧ ∀ j, IsAlgebraicSubringCondition (totalDegreeEqAeval (C.θ M) i x j) := fun x h => (Function.ne_iff.1 (bs.model.ne x h.1)).imp
    fun i n => ⟨n, HeckeWronskians.P.castPosDenPos a2 lieClosure mkHu pc hk p d h ((canonicalHeights D 1).2 1 (canonicalHeightsMulNonneg (D.subMembership 1).one_mem)) i⟩
  have isHomogeneousIdentity : ∀ i, D.subringInProof_4 M (k + 1) fun y => C.θ M y i := fun i =>
    mul_one (k + 1) ▸ (wt.2 1 _).2 ⟨X i, isHomogeneous_X ℂ i, fun y _ => (eval_X i).symm⟩
  refine ⟨finsuppStrictBound, fun f => idealIffSubmodule sp, w * (1 + k * (c.N + 1)), mvPolynomialIdentity_87 valueEqZero_48 c b E (fun y hy n => ?_) starIdentity_2 hA wt al
    (G := fun (J : Fin (c.N + 1) → _) y => AdelicGaloisAction.pderivDivisibility c (fun i x => C.θ M x (J i)) y ^ (k * w))
    (fun J => subringGtPow (wo D c M _ (fun i x => C.θ M x (J i)) fun i => isHomogeneousIdentity _) _) (fun y hy => ?_) (fun x h I J => ?_) (by ring)⟩
  · obtain ⟨J, hJImpl⟩ := E.imm β hβ y hy
    exact hJImpl (det_eq_zero_of_column_eq_zero 0 fun j => congrFun n (J j))
  · have : ∃ J : Fin (c.N + 1) → _, AdelicGaloisAction.pderivDivisibility c (fun i x => C.θ M x (J i)) y ≠ 0 := by
      first | exact (wz D M _ _ _ p d bs c y hy).2 | exact (wz D M _ _ _ bs c y hy).2 | exact (wz D M _ _ _ p bs c y hy).2
    exact this.imp fun J n => pow_ne_zero _ n
  obtain ⟨i, n, t⟩ := al x h
  obtain ⟨Q, q1Impl, q2Impl, q3Impl⟩ := ha I
  obtain ⟨Q', r1, r2, addBound⟩ := ha J
  have ev : ∀ Q : MvPolynomial _ ℂ, (∀ ν, IsAlgebraicSubringCondition (Q.coeff ν)) → eval (totalDegreeEqAeval (C.θ M) i x) Q ∈ AlgebraicNumbersImpl := fun Q h => by
    rw [eval_eq]
    exact sum_mem fun ν _ => mul_mem (algebraicNumbersIffIsAlgebraic.2 (h ν)) (prod_mem fun j _ => pow_mem (algebraicNumbersIffIsAlgebraic.2 (t j)) _)
  rw [← div_pow]
  refine (IsAlgebraic.of_pow wt.1 ?_).pow _
  rw [div_pow, q3Impl x h.1, addBound x h.1, mul_div_mul_left _ _ a0, mvPowerSeriesDvdDiagonal n q1Impl, mvPowerSeriesDvdDiagonal n r1, mul_div_mul_left _ _ (pow_ne_zero _ n)]
  exact algebraicNumbersIffIsAlgebraic.1 (div_mem (ev Q q2Impl) (ev Q' r2))

end PureShimura.InvariantKernel.onePoint_31
