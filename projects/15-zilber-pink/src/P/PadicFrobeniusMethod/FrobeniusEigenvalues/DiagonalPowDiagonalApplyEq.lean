import P.PadicFrobeniusMethod.FrobeniusEigenvalues.DistTriangleMaxIsUltrametricDist

set_option autoImplicit false
noncomputable section
namespace PureShimura.PadicFrobenius
open Matrix Dt PureShimura.L
section
variable {n : ℕ} {F : Type} [Field F] [CharZero F]
theorem xMemFilter_2 (x : MatrixMvPolynomialCondition n F) : x ∈ filterInProof_6 F (⊤ : CoeffConstantZeroCondition n) := submoduleIff_3.2 fun _ => trivial
theorem finrankBound_51 (U : CoeffConstantZeroCondition n) : Module.finrank F (filterInProof_6 F U) ≤ Module.finrank ℚ U := by
  let b := Module.finBasis ℚ U
  refine (Submodule.finrank_mono (t := Submodule.span F (Set.range fun i => polynomialInProof_5 F (b i).1)) (Submodule.span_le.2 ?_)).trans
    ((finrank_range_le_card _).trans_eq (Fintype.card_fin _))
  rintro _ ⟨x, m, rfl⟩
  refine (Submodule.mem_span_range_iff_exists_fun F).2 ⟨fun i => b.repr ⟨x, m⟩ i, funext fun j => ?_⟩
  have := congrArg (fun z : U => ((z.1 j : ℚ) : F)) (b.sum_repr ⟨x, m⟩)
  simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Rat.cast_sum, Rat.cast_mul] at this ⊢
  exact this
theorem xMemFilter {U : CoeffConstantZeroCondition n} {α : FlipCondition n ℚ} (h : ∀ x, ∃ a ∈ U, ∃ z, x = a + α *ᵥ z) (x : MatrixMvPolynomialCondition n F) :
    x ∈ filterInProof_6 F U ⊔ LinearMap.range (α.map Rat.cast : FlipCondition n F).mulVecLin :=
  one_mulVec x ▸ wMembership_7 1 (fun x _ => by
    obtain ⟨a, m, z, rfl⟩ := h x
    exact Submodule.mem_sup.2 ⟨_, polynomialMemFilter m, _, ⟨polynomialInProof_5 F z, castEqPolynomial α z⟩, funext fun i => by simp [polynomialInProof_5]⟩) x (xMemFilter_2 x)
theorem filterEqZero {Lt : LieLattice n} {U : CoeffConstantZeroCondition n} (h : ∀ a ∈ U, ∀ b ∈ U, ad Lt ℚ a *ᵥ b = 0) : ∀ a ∈ filterInProof_6 F U, ∀ b ∈ filterInProof_6 F U, ad Lt F a *ᵥ b = 0 :=
  fun a m => wMembership_7 (W := ⊥) _ fun b m' => show _ = 0 by
    rw [mulVecDotProductEq, show ad Lt F (polynomialInProof_5 F b) *ᵥ a = 0 from wMembership_7 (W := ⊥) _ (fun x k => show _ = 0 by
      rw [polynomialEqCast, castEqPolynomial, h b m' x k, polynomialEqZero_3]) a m, neg_zero]
theorem AlgebraMapAlgebraicClosureCondition.cjImpl {Lt : LieLattice n} {g a a' : FlipCondition n F} (h : AlgebraMapAlgebraicClosureCondition Lt g) (m : MvPolynomialIsHomogeneousCondition Lt a) (e : a * a' = 1) : AlgebraMapAlgebraicClosureCondition Lt (a * g * a') := by
  rw [AlgebraMapAlgebraicClosureCondition, Matrix.map_mul, Matrix.map_mul]
  exact (ExistsMaximalForSubEqSelfTheory.mulMembership_15 h).2.2 _ _ (mapMatrixInProof m _) (by rw [← Matrix.map_mul, e, Matrix.map_one _ (map_zero _) (map_one _)])
theorem singleIdentity_90 {l : ℕ} {H : SubgroupZModCondition.SingleSubmoduleSpanCoprimeData n l} (σ : ChevalleyGroups.Std H) {t : FlipCondition n F} (h : t ∈ ChevalleyGroups.T H ⊤) {i} (hi : H.wt i ≠ 0) (e : t i i = 1) :
    ∃ j, t j j = 1 ∧ ad H.L F (Pi.single i 1) *ᵥ Pi.single j 1 ≠ 0 := by
  obtain ⟨j, o⟩ := ChevalleyGroups.Decompositions.topInProof σ i
  obtain ⟨m, ν, c⟩ := σ.arithmeticActionIdentity_3 hi o
  obtain ⟨a, k⟩ := ChevalleyGroups.Decompositions.mid c
  obtain ⟨u, -, rfl⟩ := ChevalleyGroups.Decompositions.coeffIff.1 h
  refine ⟨j, ?_, fun z => k (by simpa [ChevalleyGroups.derivativeEqCoeff] using congrFun z a)⟩
  have := congrArg Units.val (ChevalleyGroups.Decompositions.addEqMul_4 u (H.wt i) (H.wt j))
  simp only [ChevalleyGroups.Decompositions.logBound_4, diagonal_apply_eq] at e ⊢
  rw [o, ChevalleyGroups.Decompositions.oneIdentity_16, Units.val_mul, e, one_mul] at this
  exact this.symm
end
variable {D : Dt} {C : D.BaseBaseIsAlgebraicYData} {p : ℕ} [Fact p.Prime] {e : padicAlgCl D C p}
theorem RelativeInequalityAt.lieSub {P : Pt e} {c x h} (a : RelativeInequalityAt P c x h) (u : Lie.IsUnitCondition e.H.L h) (z z') :
    P.E *ᵥ ad D.L ℂ z *ᵥ z' = ad e.H.L ℂ (P.E *ᵥ z) *ᵥ P.E *ᵥ z' := by
  obtain ⟨-, -, Q, ⟨d, -, α, k, -, -, e3Impl⟩, -, E₀, on, e4⟩ := a
  have f := (c.fr _ _ _ on).2.1.2.1
  rw [← e.hH.2.1] at f
  simp only [← e3Impl, e4, ← mulVec_mulVec]
  rw [← MvPolynomialIsHomogeneousCondition.colIdentity u.2, show matrixInProof_3.idealEqFinrank α *ᵥ ad D.L ℂ z *ᵥ z' = _ from MvPolynomialIsHomogeneousCondition.colIdentity (mapMatrixInProof k.2.1.1 (Rat.castHom ℂ)) z z', mulVec_mulVec _ E₀, f,
    ← mulVec_mulVec]
  rfl

omit [Fact p.Prime] in
theorem mvPolynomialEqAeval_2 (withLpEqStar : SubsemiringDepCoprimeCondition) (vIdentity_7 : CharZeroCastCondition) (powEqZero_2 : CharZeroMatrixCondition_2) (dEqSingle : SubalgebraStdCondition_4) : SubringCharZeroCondition_3 := fun D C g selImpl => by
  obtain ⟨c2, -, withLpEqStar⟩ := withLpEqStar D C g selImpl
  refine ⟨c2 + 3, by omega, fun p _ e eg hc Z c x h η j q a1 a2 hOneBound_26 j1Impl ⟨d, cd, α, hk, e1, e2, e3Impl⟩ coeffIffRange => ?_⟩
  obtain ⟨hRangeIffIdentity, arrGtSubring⟩ := withLpEqStar p e eg (by omega)
  have p3Impl : 3 < p := by omega
  have onePointSubfield := a1.2.1.2
  have z1Impl := K.mulEqOne_4 p3Impl onePointSubfield
  have z2Impl := K.mulEqOne_5 p3Impl onePointSubfield
  have spanBoundSubmodule : ∀ g ∈ e.subfieldOneMem, ∀ q, AlgebraMapAlgebraicClosureCondition D.L (evalIdentity_26 q (cjImpl z1Impl z2Impl g)) := fun g m q => by
    rw [show cjImpl z1Impl z2Impl g = _ * _ * _ from rfl, map_mul, map_mul]
    exact (hRangeIffIdentity g m q).cjImpl (lieEvalIdentity (arrGtSubring _ onePointSubfield).1 q).2 (by rw [← map_mul, z1Impl, map_one])
  have f1 : matrixInProof_10 p α⁻¹ * Z.a = Z.a * η := (congrArg (matrixInProof_10 p α⁻¹ * ·) e2).trans (by
    rw [← Matrix.mul_assoc, K.matrixEqOne_8 hk, Matrix.one_mul]; rfl)
  have f2 : e.C j * Z.E = Z.E * matrixInProof_3.idealEqFinrank α⁻¹ := by
    rw [← Matrix.mul_one (e.C j * Z.E), ← singleIdentity_4, ← K.mulEqOne_3 hk, castEqMatrix, ← Matrix.mul_assoc]
    exact congrArg (fun E : subringInProof_4 e => E * matrixInProof_3.idealEqFinrank α⁻¹) e3Impl
  have f3Impl : matrixInProof_3.algebraicIndependentEqZero α⁻¹ Z.y = Z.y := (congrArg (matrixInProof_3.algebraicIndependentEqZero α⁻¹) e1).trans (by rw [← mulIdentity_6, K.mulEqOne_2 hk, adjoinIff]; rfl)
  have hδ := K.addIff hk
  generalize α⁻¹ = δ at f1 f2 f3Impl hδ
  have f4 : matrixInProof_10 p δ = cjImpl z1Impl z2Impl η := matrixEqMulEqOneComm z1Impl f1
  obtain ⟨_, hy, -⟩ := a1.2.1.1
  obtain ⟨𝔱, mt, finiteTypeEqSpec⟩ := powEqZero_2 D _ hy d δ ℚ_[q.1.1] hδ f3Impl (f4 ▸ spanBoundSubmodule η hOneBound_26 q : AlgebraMapAlgebraicClosureCondition D.L (evalIdentity_26 q (matrixInProof_10 p δ))) fun m m0 a b k k' => by
    have t : ∀ a, δ ^ m *ᵥ a = a → evalIdentity_26 q (η ^ m) *ᵥ evalIdentity_26 q Z.a⁻¹ *ᵥ polynomialInProof_5 _ a = evalIdentity_26 q Z.a⁻¹ *ᵥ polynomialInProof_5 _ a := fun a k => by
      rw [mulVec_mulVec, ← map_mul, show η ^ m * Z.a⁻¹ = Z.a⁻¹ * matrixInProof_10 p (δ ^ m) by
        rw [matrixIdentity_103, f4, ← map_pow, show cjImpl z1Impl z2Impl _ = _ * _ * _ from rfl, ← Matrix.mul_assoc, ← Matrix.mul_assoc, z2Impl, Matrix.one_mul],
        map_mul, ← mulVec_mulVec, show evalIdentity_26 q (matrixInProof_10 p (δ ^ m)) *ᵥ polynomialInProof_5 _ a = _ from castEqPolynomial _ a, k]
    have u := lieEvalIdentity (arrGtSubring _ (K.mulEqSubgroupZMod p3Impl onePointSubfield).2).1 q
    have := coeffIffRange m m0 _ _ (t a k) (t b k')
    rw [← MvPolynomialIsHomogeneousCondition.colIdentity u.2, ← mulVec_zero (evalIdentity_26 q Z.a⁻¹), (mulVec_injective_iff_isUnit.2 u.1).eq_iff, polynomialEqCast, castEqPolynomial, ← polynomialEqZero_3] at this
    exact xEqY_24 this
  have f5 := finiteTypeEqSpec 1 one_pos
  rw [pow_one] at f5
  have i0 : DetTopCondition D 𝔱 δ := ⟨hδ.2.1, (rightNeZeroOfMulDet hδ).2.1, fun a m => (f5.1 a).2 m⟩
  refine ⟨𝔱, δ, d, mt, i0, cd, hδ, f1, f2, fun a => (f5.1 a).1, ?_, fun g m k a m' => ?_, fun ϱ t1 t2 => ?_⟩
  · have h1 := Submodule.finrank_add_le_finrank_add_finrank (filterInProof_6 ℚ_[q.1.1] 𝔱)
      (LinearMap.range ((δ - 1).map Rat.cast : FlipCondition D.n ℚ_[q.1.1]).mulVecLin)
    rw [show _ ⊔ _ = ⊤ from eq_top_iff.2 fun x _ => xMemFilter f5.2 x, finrank_top, Module.finrank_fin_fun] at h1
    have h2 : (evalIdentity_26 q (matrixInProof_10 p (δ - 1))).rank ≤ (evalIdentity_26 q (η - 1)).rank := by
      rw [matrixIdentity_198, matrixIdentity_22, f4, subIdentity_46, show cjImpl z1Impl z2Impl _ = _ * _ * _ from rfl, map_mul, map_mul]
      exact (rank_mul_le_left _ _).trans (rank_mul_le_right _ _)
    exact h1.trans ((Nat.add_le_add (finrankBound_51 𝔱) h2).trans_eq (add_comm _ _))
  · rw [mulVec_mulVec]
    exact aevalIff_17.2 fun q' => (vIdentity_7 D 𝔱 _ mt).1 δ i0 (fun m m0 a => ((finiteTypeEqSpec m m0).1 a).1) _ _ (spanBoundSubmodule g m q')
      (Commute.map (f4 ▸ Commute.map k (cjImpl z1Impl z2Impl) : Commute _ (matrixInProof_10 p δ)) (evalIdentity_26 q')) a m'
  · have σ := e.hH.1
    obtain ⟨hSizeLe, hEmptyMembership, hEmptyMembership_2⟩ := emptyMembership σ t1.1
    have oneLtValuation : ∀ i, e.H.wt i ≠ 0 → ∀ m : ℕ, 0 < m → (ϱ⁻¹ * e.C j * ϱ) i i ^ m ≠ 1 := fun i hi m m0 k => by
      obtain ⟨s, hs⟩ := ChevalleyGroups.tEqDiagonal t2.2
      have h1 : ∀ m : ℕ, diagonal (s ^ m) * (ϱ⁻¹ * Z.E) = ϱ⁻¹ * Z.E * matrixInProof_3.idealEqFinrank (δ ^ m) := fun m => by
        induction m with
        | zero => rw [pow_zero, pow_zero, singleIdentity_4, Matrix.mul_one]; exact Matrix.one_mul _
        | succ m ih => rw [← diagonal_pow, pow_succ, diagonal_pow, Matrix.mul_assoc, ← hs, Matrix.mul_assoc _ ϱ, ← Matrix.mul_assoc ϱ,
            hEmptyMembership, Matrix.one_mul, Matrix.mul_assoc ϱ⁻¹, f2, ← Matrix.mul_assoc ϱ⁻¹, ← Matrix.mul_assoc, ih, pow_succ, castEqMatrix,
            Matrix.mul_assoc]
      have h2 : ∀ i, (s ^ m) i = 1 → ∃ a ∈ filterInProof_6 ℂ 𝔱, ϱ⁻¹ *ᵥ Z.E *ᵥ a = Pi.single i 1 := fun i k => by
        obtain ⟨y, hy⟩ := a1.surjectiveMvPolynomial a2.1 (ϱ *ᵥ Pi.single i 1)
        obtain ⟨a, m1, _, ⟨z, rfl⟩, rfl⟩ := Submodule.mem_sup.1 (xMemFilter (finiteTypeEqSpec m m0).2 y)
        have h3 : matrixInProof_3.idealEqFinrank (δ ^ m) *ᵥ a - a = 0 := by
          have := wMembership_7 (W := ⊥) (matrixInProof_3.idealEqFinrank (δ ^ m) - 1) (fun x k => show _ = 0 by
            rw [sub_mulVec, one_mulVec, castEqPolynomial, ((finiteTypeEqSpec m m0).1 x).2 k, sub_self]) a m1
          rwa [sub_mulVec, one_mulVec] at this
        have h4 : ∀ x l, (ϱ⁻¹ *ᵥ Z.E *ᵥ (matrixInProof_3.idealEqFinrank (δ ^ m) *ᵥ x - x)) l = ((s ^ m) l - 1) * (ϱ⁻¹ *ᵥ Z.E *ᵥ x) l := fun x l => by
          rw [mulVec_mulVec, mulVec_sub, mulVec_mulVec, ← h1, ← mulVec_mulVec, Pi.sub_apply, mulVec_diagonal, mulVec_mulVec _ ϱ⁻¹,
            sub_one_mul]
        refine ⟨a, m1, funext fun l => ?_⟩
        have h5 := congrFun (congrArg (ϱ⁻¹ *ᵥ ·) hy) l
        have h6Impl := h4 a l
        simp only [mulVec_add, mulVecLin_apply, Pi.add_apply] at h5
        rw [show ((δ ^ m - 1).map Rat.cast : FlipCondition D.n ℂ) = matrixInProof_3.idealEqFinrank (δ ^ m) - matrixInProof_3.idealEqFinrank 1 from map_sub (Rat.castHom ℂ).mapMatrix _ _, singleIdentity_4,
          sub_mulVec, one_mulVec, h4, mulVec_mulVec _ ϱ⁻¹ ϱ, hEmptyMembership_2, one_mulVec] at h5
        rw [h3, mulVec_zero, mulVec_zero, Pi.zero_apply, zero_eq_mul] at h6Impl
        by_cases o : (s ^ m) l - 1 = 0
        · rwa [o, zero_mul, add_zero] at h5
        · rw [h6Impl.resolve_left o, Pi.single_eq_of_ne fun f => o (by rw [f, k, sub_self])]
      rw [hs, diagonal_apply_eq] at k
      obtain ⟨i', k', colIdentity⟩ := singleIdentity_90 σ (pow_mem t2.2 m) hi (by rwa [hs, diagonal_pow, diagonal_apply_eq])
      rw [hs, diagonal_pow, diagonal_apply_eq] at k'
      obtain ⟨a, m1, h3⟩ := h2 i k
      obtain ⟨b, prodEqMul, h4⟩ := h2 i' k'
      refine colIdentity ?_
      rw [← h3, ← h4, ← MvPolynomialIsHomogeneousCondition.colIdentity ((intermediateFieldIff σ ℂ).lieInProof_4 hSizeLe).2, ← a1.lieSub a2, filterEqZero (fun a m b m' => (mt.2 b).1 m' a m) a m1 b prodEqMul,
        mulVec_zero, mulVec_zero]
    exact ⟨fun i hi f => oneLtValuation i hi 1 one_pos ((pow_one _).trans f), fun j' m s k => ⟨s, dEqSingle _ _ _ σ ℂ _ t2.2 oneLtValuation _ (mul_mem (mul_mem hSizeLe
      (subalgebraMembership two_ne_zero.isUnit e.K.subtype (fun _ _ => Subring.mem_top _) m)) t1.1)
      (Commute.map k ((cjImpl hEmptyMembership_2 hEmptyMembership).comp e.K.subtype.mapMatrix))⟩⟩

end PureShimura.PadicFrobenius
