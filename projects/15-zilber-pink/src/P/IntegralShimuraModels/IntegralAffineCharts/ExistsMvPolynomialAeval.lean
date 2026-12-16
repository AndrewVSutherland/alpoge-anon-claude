import P.IntegralShimuraModels.IntegralAffineCharts.TransitionMap2
import P.IntegralShimuraModels.IntegralAffineCharts.ToBilinToBilinApply
import P.PureShimuraVarieties.HermitianSymmetricDomains.OfRealAmToLinearMap
import P.PureShimuraVarieties.HermitianSymmetricDomains.ExpMembership

set_option autoImplicit false
noncomputable section
namespace PureShimura.IntegralAffineCharts
open Matrix PureShimura.matrixInProof_3 Complex
open L (mulVecDotProductEq mulIdentity_3 valueEqZero matrixMapSmulEq comapIdentityEqOfRealHom comapIdentityEqOfReal ofRealIdentity_10 traceIdentityTraceMulCommEq vecMulTransposeDotProductMulVecEq ofRealPosDef expMembership)
namespace injectiveNeSubmatrix
open scoped ComplexOrder in
theorem inlEqOne (D : Dt) : ∃ ε : FlipCondition D.n ℂ, (∀ x, (∀ y ∈ D.X, D.ofRealIdentity_2 y *ᵥ x = 0) ↔ ε *ᵥ x = x) ∧ ∀ a, ε * ad D.L ℂ a = ad D.L ℂ a * ε := by
  have m : ∀ x, x ∈ ⨅ y ∈ D.X, LinearMap.ker (D.ofRealIdentity_2 y).mulVecLin ↔ ∀ y ∈ D.X, D.ofRealIdentity_2 y *ᵥ x = 0 := fun x => by
    simp only [Submodule.mem_iInf, LinearMap.mem_ker, mulVecLin_apply]
  obtain ⟨ε, e1, e2, e3Impl⟩ := continuousLinearMapProj (traceIdentityTraceMulCommEq (L := D.L)) (⨅ y ∈ D.X, LinearMap.ker (D.ofRealIdentity_2 y).mulVecLin) fun x a b => by_contra fun z => by
    have p := ((ofRealPosDef D.mem.2).dotProduct_mulVec_pos z).ne'
    rw [show Matrix.map (-(isKillingDistinct D.L ℝ * (1 + (2 : ℝ) • ad D.L ℝ D.y₀ ^ 2)) : FlipCondition D.n ℝ) ofReal = -(isKillingDistinct D.L ℂ * (1 + (2 : ℂ) • D.ofRealIdentity_2 D.y₀ ^ 2)) by
      rw [Dt.ofRealIdentity_2, comapIdentityEqOfRealHom, ofRealIdentity_10]
      ext i j
      simp [sq, Matrix.mul_apply, Matrix.one_apply, apply_ite ofReal], neg_mulVec, ← mulVec_mulVec, add_mulVec, one_mulVec, smul_mulVec, sq,
      ← mulVec_mulVec, (m x).1 a _ (mem_connectedComponentIn D.mem), mulVec_zero, smul_zero, add_zero, dotProduct_neg,
      b _ ((m _).2 fun y t => funext fun i => ?_), neg_zero] at p
    · exact p rfl
    · simpa [Dt.ofRealIdentity_2, comapIdentityEqOfRealHom, mulVec, dotProduct] using congrArg star (congrFun ((m x).1 a y t) i)
  refine ⟨ε, fun x => ⟨fun h => e2 x ((m x).2 h), fun h => (m x).1 (h ▸ e1 x)⟩, fun a => e3Impl _ (fun x h => (m _).2 fun y t => ?_)
    (vecMulTransposeDotProductMulVecEq a)⟩
  have k := mulIdentity_3 (L := D.L) (comapIdentity y) x
  rw [show ad D.L ℂ (comapIdentity y) *ᵥ x = 0 from (m x).1 h y t, valueEqZero, eq_comm, sub_eq_zero] at k
  rw [mulVecDotProductEq a, mulVec_neg, mulVec_mulVec, Dt.ofRealIdentity_2, k, show ad D.L ℂ x * ad D.L ℂ (comapIdentity y) = 0 from ext_of_mulVec_single fun i => ?_,
    zero_mulVec, neg_zero]
  rw [zero_mulVec, ← mulVec_mulVec, mulVecDotProductEq (comapIdentity y), show (Pi.single i 1 : MatrixMvPolynomialCondition D.n ℂ) = comapIdentity (Pi.single i 1) from funext fun j => by
    simp [comapIdentity, Pi.single_apply, apply_ite ofReal], comapIdentityEqOfRealHom, ← comapIdentityEqOfReal, mulVec_neg, neg_eq_zero]
  exact valueEqZero_617 _ _ y fun s => by
    rw [← matrixMapSmulEq, mulVecDotProductEq, neg_eq_zero]
    exact (m x).1 h _ (expMembership _ t)
end injectiveNeSubmatrix
open injectiveNeSubmatrix
theorem existsMvPolynomialAeval (tendstoGtAtTop_2 : AdelicGaloisAction.ExpSymSubgroupCondition) : BinaryPolynomialTotalDegreeCondition := fun D C p hp v σ d α β y y' x x' u u' c h m m' l o => by
  have q := hp.out.pos
  let f : FlipCondition D.n v.V →+* FlipCondition D.n ℂ := v.V.subtype.mapMatrix
  have subringInProof_8 : ∀ A : FlipCondition D.n ℤ, f ((Int.castRingHom v.V).mapMatrix A) = idealEqFinrank (isAlgebraicIff A) := fun A => Matrix.ext fun i j =>
    (map_intCast v.V.subtype _).trans (Rat.cast_intCast _).symm
  have qs : ∀ (e : ℕ) (A : FlipCondition D.n ℚ), idealEqFinrank ((e : ℚ) • A) = (e : ℂ) • idealEqFinrank A := fun e A => Matrix.ext fun i j =>
    (Rat.cast_mul _ _).trans (congrArg (· * _) (Rat.cast_natCast e))
  have stepSub : ∀ (g : FlipCondition D.n v.V) (z : MatrixMvPolynomialCondition D.n ℂ), (∀ i, z i ∈ v.V) → ∀ i, (f g *ᵥ z) i ∈ v.V := fun g z a i =>
    show ∑ j, (g i j).1 * z j ∈ v.V from sum_mem fun j _ => mul_mem (g i j).2 (a j)
  have lim : ∀ {y y' u}, C.SrcTgtCoreConditionToRData σ y y' u → ∃ g g' : FlipCondition D.n v.V, matrixInProof_19 p g u ∧ f g * f g' = 1 ∧
      ∀ z : MatrixMvPolynomialCondition D.n ℂ, (∀ i, (f g *ᵥ z) i ∈ v.V) ↔ ∀ i, z i ∈ v.V := fun m => by
    obtain ⟨w, toSubmoduleInProof_3, i⟩ := C.inv _ _ _ _ m
    obtain ⟨g, a⟩ := existsMatrixMatrix_5 c q (C.wf _ _ _ _ m).2.2.2.1
    obtain ⟨g', a'⟩ := existsMatrixMatrix_5 c q (C.wf _ _ _ _ toSubmoduleInProof_3).2.2.2.1
    have e : f g' * f g = 1 := by rw [← map_mul, (a'.mul a).eq c q (matrixGtB 1) i, map_one, map_one]
    refine ⟨g, g', a, mul_eq_one_comm.1 e, fun z => ⟨fun b => ?_, stepSub g z⟩⟩
    have := stepSub g' _ b
    rwa [mulVec_mulVec, e, one_mulVec] at this
  obtain ⟨g, g', a, i, b⟩ := lim m
  obtain ⟨g₁, -, a₁, -, b₁⟩ := lim m'
  obtain ⟨e, A, B, e0, hA, hB, l⟩ := l
  have k : f g₁ * idealEqFinrank α = idealEqFinrank β * f g := overEqLift (K := ℂ) e0 (by
    rw [← mul_smul_comm, ← smul_mul_assoc, ← qs, ← qs, ← hA, ← hB, ← subringInProof_8, ← subringInProof_8, ← map_mul, ← map_mul,
      (a₁.mul (matrixGtB A)).eq c q ((matrixGtB B).mul a) l])
  obtain ⟨ε, e1, e2⟩ := inlEqOne D
  have cm : f g * ε = ε * f g := zMemP_2 ((LinearMap.mulLeft ℂ (f g)).eqLocus (LinearMap.mulRight ℂ (f g))) ε fun φ => by
    obtain ⟨t, t0, Z, hZImpl⟩ := den (ε.map φ)
    have hZImpl : isAlgebraicIff Z = (t : ℚ) • ε.map φ := Matrix.ext hZImpl
    refine overEqLift (K := ℂ) t0 (show (t : ℂ) • (f g * idealEqFinrank (ε.map φ)) = (t : ℂ) • (idealEqFinrank (ε.map φ) * f g) from ?_)
    rw [← mul_smul_comm, ← smul_mul_assoc, ← qs, ← hZImpl, ← subringInProof_8, ← map_mul, ← map_mul, (a.mul (matrixGtB Z)).eq c q ((matrixGtB Z).mul a)
      (tendstoGtAtTop_2 D C σ y y' u m Z fun s => injectiveInProof_5 ?_)]
    rw [mulIdentity_7, mulIdentity_7, hZImpl, smul_mul_assoc, mul_smul_comm, castInProof_36 φ]
    rw [show (ad D.L ℤ s).map (Int.cast : ℤ → ℂ) = ad D.L ℂ fun i => s i from Matrix.ext fun i j => by
      simp [ad, Matrix.sum_apply, -zsmul_eq_mul], e2]
  intro z hz
  obtain ⟨w, rfl⟩ : ∃ w, z = f g *ᵥ w := ⟨f g' *ᵥ z, by rw [mulVec_mulVec, i, one_mulVec]⟩
  rw [b, mulVec_mulVec, ← k, ← mulVec_mulVec, b₁]
  refine o w ((e1 w).2 ?_)
  have := congrArg (f g' *ᵥ ·) ((e1 _).1 hz)
  simpa only [mulVec_mulVec, ← cm, ← mul_assoc, mul_eq_one_comm.1 i, one_mul, one_mulVec] using this
end PureShimura.IntegralAffineCharts
