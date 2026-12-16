import P.PureShimuraVarieties.AdelicGaloisAction.MulDistinct
import P.PureShimuraVarieties.LieLattices.ExtMulVecLin
import P.SiegelSubdomainBounds.SubdomainZilberPink.ForAllData

set_option autoImplicit false
noncomputable section
namespace PureShimura.Top.U
open Matrix Module PureShimura.L PureShimura.Lie

theorem connectedComponentInNonemptyIffMem (l1 : SiegelModularVarieties.coefficientNormImpl) (on : SymplecticEmbeddingZilberPink.ForAllDataFrameCondition_2) {n g m : ℕ} {L : LieLattice n} {J y : MatrixMvPolynomialCondition n ℝ} (c : SymplecticEmbeddingZilberPink.UniformlyEncardCondition L J g m) (h : y ∈ hermitianDomain L J) :
    Nonempty (SymplecticEmbeddingZilberPink.UniformlyEncardCondition L y g m) := by
  obtain ⟨τ, a, b⟩ := on g n m L J c (connectedComponentIn_nonempty_iff.1 ⟨y, h⟩) y h
  exact ⟨{ c with τ₀ := τ, mem := a.1, ofRealIdentity := (((l1 g).1 τ a.1).2.2.2.2 _).2 b.symm }⟩
theorem pderivGtMatrix (l1 : SiegelModularVarieties.coefficientNormImpl) (on : SymplecticEmbeddingZilberPink.ForAllDataFrameCondition_2) (hc : PtsBijOnCondition) (fullEqSingle : PtsCondition) (evalEqFderiv : SubringCharZeroCondition) (matrixEqAeval : MatrixCondition_9) (factorialBound : NumberFieldFinrankCondition_2) (ext : PtsMatrixCondition_2) (mv : IsAlgClosedCharZeroCondition_3)
    (natDegreeEqQ : InvariantKernel.PtsFullCondition) : SpecialClosureComplexity.MatrixSubmoduleCondition_3 := fun D s notBallCountable => by
  obtain ⟨J, x, E', r, A, valuationBound_23, P, y⟩ := fullEqSingle _ _ _ D.mem
    ⟨Nat.pos_of_ne_zero fun e => s.1 (funext fun i => (Fin.cast e i).elim0), s.2⟩
  have x' := connectedComponentIn_subset _ _ x
  have rangeMeasure : D.X = hermitianDomain D.L J := connectedComponentIn_eq x
  obtain ⟨J0Impl, sumLeMul⟩ := not_or.1 fun h => notBallCountable (let ⟨g, m, ⟨c⟩⟩ := (evalEqFderiv _ _ _ x' _ _ _ P valuationBound_23).1 h
    ⟨g, m, connectedComponentInNonemptyIffMem l1 on c (rangeMeasure.le (mem_connectedComponentIn D.mem))⟩)
  obtain ⟨σ, z⟩ := valueNeZero_34 P x' J0Impl
  have t : Aᵀ = A ∧ 2 ≤ r := by
    rcases (matrixEqAeval r A (Set.range P.μ) P.aevalIff_3.1 (Set.forall_mem_range.2 y) ⟨_, ⟨σ, rfl⟩, z⟩).resolve_left sumLeMul with h | h | h
    · exact (isSymmSubmatrixEq h (CartanMatrix.E_isSymm 6)).imp_right fun _ => by omega
    · exact (isSymmSubmatrixEq h (CartanMatrix.E_isSymm 7)).imp_right fun _ => by omega
    · exact ⟨(isSymmSubmatrixEq h.2 (CartanMatrix.D_isSymm r)).1, by omega⟩
  obtain ⟨k, hk⟩ := existsMatrixFinrank hc ext mv r
  obtain ⟨p, E, p1, p2, cm, sp, e⟩ := factorialBound {E'} (D.n + k + 3) (by simpa using valuationBound_23)
  obtain ⟨le, e⟩ := e E' (Finset.mem_singleton_self _)
  have := valuationBound_23.1
  have pairIdentity : 0 < finrank ℚ E' := finrank_pos
  obtain ⟨D', φ, a, l, f, P', F, w⟩ := hk (D := ⟨_, _, J, x'⟩) P valuationBound_23 cm le (le_trans (Nat.mul_le_mul_right _ (by omega)) e)
  obtain ⟨σ', u⟩ := (w σ).2 _ mulVecNegAbel
  have i := injectiveCast a.1
  refine ⟨D', _, (isKillingDistinct D'.L ℤ).det.natAbs, ⟨f, E, submoduleInProof_286 P' cm ⟨F, t.1, t.2, σ', u ▸ z⟩, fun _ σ ν v => (w σ).2 ν (mulVecAddAbel (w σ).1 v),
    p, p1, p2, fun ν n1 n2Impl g g1 g2 => sp ν n1 n2Impl g g1 (g2.trans (le_add_right (le_add_right
      ((LinearMap.finrank_range_le _).trans_eq (finrank_fin_fun ℚ)))))⟩,
    natDegreeEqQ D' ⟨fun h => z (funext fun i => ?_), (posOfNeZeroMem P' D'.mem).2⟩ (mulDistinct_8 P' D'.mem cm F (by nlinarith))
      ⟨_, mem_connectedComponentIn D'.mem, E, r, A, P', cm, F, t⟩,
    ⟨1, one_pos, le_rfl, fun i j => by simp⟩, (LinearMap.finrank_range_of_inj i).trans (finrank_fin_fun ℚ), l.lie,
    fun y h => (congrArg (· ∈ D'.X) (add_zero _)).mp (l.mem y (rangeMeasure.le h)), by simp, f.2.trans (Submodule.span_mono ?_)⟩
  · have := P'.torsionPoints σ' i
    rw [show comapIdentity D'.y₀ = 0 from funext fun k => Complex.ofReal_eq_zero.2 (congrFun h k), colIdentity, valueEqZero, zero_mulVec, u] at this
    simpa using (smul_eq_zero.1 this.symm).resolve_right (PullBindCondition.evalIffFilter P' σ' i)
  · rintro _ ⟨ω, c, _, ⟨v, rfl⟩, rfl⟩
    exact ⟨ω, v, c, rfl⟩
end PureShimura.Top.U
