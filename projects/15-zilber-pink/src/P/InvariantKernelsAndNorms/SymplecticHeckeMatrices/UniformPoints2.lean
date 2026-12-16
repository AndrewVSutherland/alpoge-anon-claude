import P.InvariantKernelsAndNorms.SymplecticHeckeMatrices.EFromBlocks
import P.InvariantKernelsAndNorms.SymplecticHeckeMatrices.ToRToBlocks
import P.InvariantKernelsAndNorms.SymplecticHeckeMatrices.TraceRank
set_option autoImplicit false
noncomputable section
namespace PureShimura.FixedLocusForms
open Matrix CommuteTraceTheory

theorem uniformPoints_10 (subIsSymm : InvariantKernel.SubmoduleMvPolynomialCondition_2) : UniformUniformBoundsCondition := fun m => by
  choose c hc using existsMatrixDet subIsSymm m
  refine ⟨(Finset.range (m + 1)).sup c, fun ψ a X u h1 h2 h3 h4 h5 h6Impl h7 h8Impl h9Impl ⟨Q₀, q0, q1Impl⟩ => ?_⟩
  obtain ⟨g, idealIdentity, U, Z, z, k⟩ := hc (ringHomEqSupport a) _ (Finset.le_sup (Finset.mem_range_succ_iff.2 ((Polynomial.natDegree_le_of_dvd (minpoly_dvd_charpoly a)
    a.charpoly_monic.ne_zero).trans_eq ((charpoly_natDegree_eq_dim a).trans (Fintype.card_fin m))))) ψ a X u rfl h1 h2
    ((eq_neg_of_add_eq_zero_left h3).trans (mul_neg _ _).symm) h4 h5 h6Impl h7 h8Impl h9Impl ⟨Q₀, posDefIff.1 q0, q1Impl.trans (mul_neg _ _).symm⟩
  have : ∀ i, ∃ τ ∈ SiegelModularVarieties.pNeEval g, SiegelModularVarieties.ofRealIdentity τ = U i := fun i => by
    obtain ⟨x, y, a, b, e⟩ := existsSubmoduleDual (z i).1.1 (z i).1.2
    exact ⟨of fun i j => ⟨x i j, y i j⟩, ⟨Matrix.ext fun i j => Complex.ext (congrFun₂ a i j) (congrFun₂ (posDefIff.1 b).1 i j), b⟩, e.symm⟩
  choose τ t1 t2 using this
  refine ⟨g, idealIdentity, τ, Z, fun i => ⟨t1 i, (t2 i).symm ▸ (z i).2.1, (z i).2.2⟩, fun Q j e B p1 p2 p3Impl primrecGtPair primrecGt mulVecAddMulVecSmul baseInProof => ?_⟩
  obtain ⟨φ, φ', a1, a2, a3, a4Impl, ackBound_2⟩ := k Q j e B (posDefIff.1 p1) p2 ((eq_neg_of_add_eq_zero_left p3Impl).trans (mul_neg _ _).symm)
    (fun i => have ⟨a, b, c, d, f, g, h⟩ := primrecGtPair i; ⟨a, b, c, d, f, g, h⟩) primrecGt mulVecAddMulVecSmul baseInProof
  exact ⟨φ, φ', a1, a2, a3, by rw [t2, t2]; exact a4Impl, by exact_mod_cast ackBound_2⟩
end PureShimura.FixedLocusForms
