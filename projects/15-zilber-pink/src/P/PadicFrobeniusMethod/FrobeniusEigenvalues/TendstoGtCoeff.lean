import P.PadicFrobeniusMethod.FrobeniusEigenvalues.CommuteBs

set_option autoImplicit false
noncomputable section
namespace PureShimura.PadicFrobenius.A
open Matrix Dt PureShimura.L
variable {D : Dt} {p : ℕ} {U : CoeffConstantZeroCondition D.n}
theorem vMembership_25 {v : MatrixMvPolynomialCondition D.n (expAevalIdentity p)} (h : ∀ q : primesSubringMonomial p, (fun i => v i q) ∈ filterInProof_6 ℚ_[q.1.1] U) : v ∈ submoduleInProof_120 p U := by
  obtain ⟨f, hf⟩ := LinearMap.exists_leftInverse_of_injective U.subtype U.ker_subtype
  have k : ∀ x, LinearMap.toMatrix' (U.subtype ∘ₗ f) *ᵥ x = f x := fun x => LinearMap.toMatrix'_mulVec _ x
  generalize LinearMap.toMatrix' (U.subtype ∘ₗ f) = π at k
  have e : matrixInProof_10 p π *ᵥ v = v := funext fun i => funext fun q => by
    have := wMembership_7 (W := ⊥) (π.map Rat.cast - 1) (fun x m => by
      rw [sub_mulVec, castEqPolynomial, one_mulVec, k, show f x = ⟨x, m⟩ from LinearMap.congr_fun hf ⟨x, m⟩, sub_self]
      exact zero_mem _) _ (h q)
    rw [Submodule.mem_bot, sub_mulVec, one_mulVec, sub_eq_zero] at this
    exact congrFun ((evalIdentityIdentity_26 q (matrixInProof_10 p π) v).trans this) i
  rw [← e, show matrixInProof_10 p π *ᵥ v = ∑ j, v j • isAdicCompleteIdeal_2 p (π *ᵥ Pi.single j 1) from funext fun i => by
    simp only [mulVec_single_one, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact (dotProduct_comm _ _).trans rfl]
  exact sum_mem fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, Set.mem_of_eq_of_mem (k _) (f _).2, rfl⟩)
theorem filterMembership_7 {F : Type} [Field F] [CharZero F] (h : D.Sub U) {x : MatrixMvPolynomialCondition D.n F} (m : x ∈ filterInProof_6 F U) : ∀ y ∈ filterInProof_6 F U, ad D.L F x *ᵥ y ∈ filterInProof_6 F U :=
  wMembership_7 _ fun y u => mulVecDotProductEq (L := D.L) x _ ▸ neg_mem (wMembership_7 _ (fun z v => by rw [polynomialEqCast, castEqPolynomial]; exact polynomialMemFilter (h y u z v)) x m)
theorem powMemW_2 {n : ℕ} {F : Type} [Field F] {A : FlipCondition n F} {W : Submodule F (MatrixMvPolynomialCondition n F)} (h : ∀ x ∈ W, A *ᵥ x ∈ W) (k : ℕ) :
    ∀ x ∈ W, A ^ k *ᵥ x ∈ W := vMembership_7 h (pow_mem (Algebra.self_mem_adjoin_singleton F A) k)
theorem tendstoGtCoeff (grp : AddSubgroupMatrixCondition) (withLpEqStar : SubsemiringDepCoprimeCondition) (wr : CharZeroCastCondition) (evalEqSuccAbove : ElimInrFrameCondition) (addBoundZMod : CharZeroLieCondition) (keep : LieCondition_2) (evalEqSum : CoreConditionSpanInsertCondition) (subalgebraInProof_271 : SpecialPointFrobenius.DetMatrixCondition_2) : leRflLtPowSelf :=
    fun D C g selImpl => by
  obtain ⟨c1, -, grp⟩ := grp D C g selImpl
  obtain ⟨c2, -, withLpEqStar⟩ := withLpEqStar D C g selImpl
  refine ⟨c1 + c2 + 3, by omega, fun p hp e eg hc r₀ U t y u γ θ N a 𝔱 x δ f pr h2 ne gen mk lieSubalgebraLieSpan cg coeffIffRange polynomialMvPolynomial isNonarchimedeanFactorial mt tγ pairIdentity nonunitsCondition_3 hPowEqDivDiv
    ⟨m, θ', m0, hSubalgebraIdentity_8, hConeEquiv⟩ => ?_⟩
  obtain ⟨submonoidInProof, G2, -, subgroupInProof_6, -⟩ := grp p e eg (by omega)
  obtain ⟨hRangeIffIdentity, arrGtSubring⟩ := withLpEqStar p e eg (by omega)
  have h3 : 3 < p := by omega
  have I := (submonoidInProof e.subfieldOneMem (.inl (.inr rfl))).2
  have auImpl := fun g (m : g ∈ subgroupZMod D p) => (arrGtSubring g m).1
  obtain ⟨γ', hCopy, l'⟩ := subgroupInProof_6 _ _ _ mk
  obtain rfl : γ = γ' := aEqB_6 hp.out h3 fun M l => normIff_2.2 fun q =>
    (normIff_2.1 (lieSubalgebraLieSpan M l.1 l.2.2) q).symm.trans (normIff_2.1 (l' M l.1 l.2.2) q)
  have isSymmOneUnivIdentity := mulIdentity_32 gen.1.2.2 fun a h => valueEqZero_166 (gen.2.2.1 a h)
  have hCommuteEqOut : Commute γ (matrixInProof_10 p θ) := matrixIdentity_138 polynomialMvPolynomial.2.1 (auImpl _ hCopy.1) (matrixNormNonnegEq hp.out h3 lieSubalgebraLieSpan (evalEqSum D C _ y u mk t isSymmOneUnivIdentity))
  have r := K.mulEqOne_4 h3 isNonarchimedeanFactorial.1
  have l := K.mulEqOne_5 h3 isNonarchimedeanFactorial.1
  have algebraicIndependentElim := (K.existsSingleMembership h3 isNonarchimedeanFactorial).1
  let φ := cjImpl r l
  have complexInProof_19 : Function.Injective φ := fun z z' h => ((auImpl a isNonarchimedeanFactorial.1).1.mul_left_cancel ((auImpl _ algebraicIndependentElim).1.mul_right_cancel h))
  have ta : ∀ g, subalgebraExpSym a 𝔱 g ↔ ∀ q, ∀ z ∈ 𝔱, evalIdentity_26 q (φ g) *ᵥ polynomialInProof_5 _ z = polynomialInProof_5 _ z := fun g =>
    ⟨fun h q z m => aevalIff_17.1 ((mulVec_mulVec _ _ _).symm.trans (h z m)) q,
      fun h z m => (mulVec_mulVec _ _ _).trans (aevalIff_17.2 fun q => h q z m)⟩
  have mvPolynomialElimInr_13 : ∀ α g, matrixInProof_10 p α * a = a * g → φ g = matrixInProof_10 p α := fun α g h => (congrArg (· * a⁻¹) h.symm).trans (by
    rw [mul_assoc, r, mul_one])
  have detLog_5 : ∀ g ∈ subgroupZMod D p, φ g ∈ subgroupZMod D p := fun g m => K.mulMemSubgroupZMod (K.mulMemSubgroupZMod isNonarchimedeanFactorial.1 m) algebraicIndependentElim
  have φv : ∀ q g v, evalIdentity_26 q g *ᵥ evalIdentity_26 q a⁻¹ *ᵥ v = evalIdentity_26 q a⁻¹ *ᵥ evalIdentity_26 q (φ g) *ᵥ v := fun q g v => by
    rw [mulVec_mulVec, mulVec_mulVec, ← map_mul, ← map_mul, show φ g = a * g * a⁻¹ from rfl, ← mul_assoc, ← mul_assoc, l, one_mul]
  have lv : ∀ q v, evalIdentity_26 q a⁻¹ *ᵥ evalIdentity_26 q a *ᵥ v = v := fun q v => by rw [mulVec_mulVec, ← map_mul, l, map_one, one_mulVec]
  obtain ⟨q₀, rfl⟩ : ∃ q₀ : primesSubringMonomial p, q₀.1.1 = r₀ := ⟨⟨⟨r₀, pr⟩, ne⟩, rfl⟩
  obtain ⟨i, -, hi⟩ := polynomialMvPolynomial.evalEqZero subalgebraInProof_271 gen.1.1 isSymmOneUnivIdentity m0 (A := evalIdentity_26 q₀ γ ^ f) ((hCommuteEqOut.map (evalIdentity_26 q₀)).pow_left f)
  have hRestrictScalarsIdentity := nonunitsCondition_3.mul (hSubalgebraIdentity_8.pow i)
  have hElimIdentity_5 : φ (γ ^ f * matrixInProof_10 p θ ^ (m * i)) = matrixInProof_10 p (δ * θ' ^ i) := by
    rw [map_mul, pow_mul, map_pow φ _ i, mvPolynomialElimInr_13 _ _ hPowEqDivDiv, mvPolynomialElimInr_13 _ _ hConeEquiv, matrixIdentity_17, matrixIdentity_103]
  generalize δ * θ' ^ i = ρ at hRestrictScalarsIdentity hElimIdentity_5
  have fx : ∀ k, 0 < k → ∀ z, ρ ^ k *ᵥ z = z → ad D.L _ (polynomialInProof_5 _ (zeroLocusGt t)) *ᵥ evalIdentity_26 q₀ a⁻¹ *ᵥ polynomialInProof_5 _ z = 0 ∧
      evalIdentity_26 q₀ γ *ᵥ evalIdentity_26 q₀ a⁻¹ *ᵥ polynomialInProof_5 _ z = evalIdentity_26 q₀ a⁻¹ *ᵥ polynomialInProof_5 _ z := fun k mvPolynomialInProof z h => (hi k mvPolynomialInProof _ (by
    have := φv q₀ ((γ ^ f * matrixInProof_10 p θ ^ (m * i)) ^ k) (polynomialInProof_5 _ z)
    rw [map_pow φ, hElimIdentity_5, ← matrixIdentity_103 ρ, aevalIff_17.1 ((matrixIdentity_136 _ z).trans (congrArg _ h)) q₀, map_pow, map_mul, map_pow, map_pow] at this
    exact this)).imp_right fun w => powEqU_2 h2 (mul_pos pairIdentity mvPolynomialInProof) (expSymIffSubring lieSubalgebraLieSpan q₀ cg) (by rwa [pow_mul])
  have reg : ∀ k, 0 < k → ∀ z, ρ ^ k *ᵥ z = z → z ∈ 𝔱 := fun k mvPolynomialInProof z h => (mt.2 z).2 fun w v => by
    have s := fx k mvPolynomialInProof w ((hRestrictScalarsIdentity.pow k).2.2 w v)
    have := polynomialEvalIdentity q₀ lieSubalgebraLieSpan coeffIffRange s.1 (fx k mvPolynomialInProof z h).1 s.2 (fx k mvPolynomialInProof z h).2
    rw [← MvPolynomialIsHomogeneousCondition.colIdentity (lieEvalIdentity (auImpl _ algebraicIndependentElim) q₀).2, polynomialEqCast, castEqPolynomial, ← mulVec_zero (evalIdentity_26 q₀ a⁻¹), ← polynomialEqZero_3] at this
    exact xEqY_24 (mulVec_injective_of_isUnit (lieEvalIdentity (auImpl _ algebraicIndependentElim) q₀).1 this)
  obtain ⟨t₀, m₀, evalEqSuccAbove⟩ := evalEqSuccAbove D 𝔱 x mt
  have evalIdentity_4 := fun g (m : g ∈ subgroupZMod D p) (h : subalgebraExpSym a 𝔱 g) q => evalEqSuccAbove _ _ (lieEvalIdentity (auImpl _ (detLog_5 g m)) q) ((ta g).1 h q)
  have cm : ∀ g ∈ subgroupZMod D p, ∀ g' ∈ subgroupZMod D p, subalgebraExpSym a 𝔱 g → subalgebraExpSym a 𝔱 g' → g * g' = g' * g := fun g m g' m' h h' => complexInProof_19 (fIdentity_2 fun q => by
    rw [map_mul, map_mul, map_mul, map_mul]
    exact Algebra.commute_of_mem_adjoin_singleton_of_commute (evalIdentity_4 g' m' h' q)
      (Algebra.commute_of_mem_adjoin_singleton_of_commute (evalIdentity_4 g m h q) (Commute.refl _)).symm)
  have finiteTypeEqSpec : ∀ g ∈ subgroupZMod D p, subalgebraExpSym a 𝔱 g → g *ᵥ isAdicCompleteIdeal_2 p (zeroLocusGt t) = isAdicCompleteIdeal_2 p (zeroLocusGt t) := fun g m h => aevalIff_17.2 fun q =>
    polynomialMvPolynomial.aevalEqU (lieEvalIdentity (auImpl g m) q) m0 (by
      have := congrArg (evalIdentity_26 q) (cm g m _ (powMemSubgroupZMod (K.matrixMemSubgroupZMod polynomialMvPolynomial.1) _) h ((ta _).2 fun q z v => by
        rw [mvPolynomialElimInr_13 _ _ hConeEquiv]; exact (castEqPolynomial _ z).trans (congrArg _ (hSubalgebraIdentity_8.2.2 z v))))
      rwa [map_mul, map_mul, map_pow] at this)
  have submoduleInProof_36 : ∀ q, ∀ z ∈ 𝔱, evalIdentity_26 q a⁻¹ *ᵥ polynomialInProof_5 _ z ∈ filterInProof_6 _ U := fun q z v => by
    rw [← inv_eq_right_inv (A := evalIdentity_26 q a) (B := evalIdentity_26 q a⁻¹) (by rw [← map_mul, r, map_one])]
    refine addBoundZMod D U y 𝔱 x ρ gen.1 gen.2.2.2.2 mt hRestrictScalarsIdentity reg _ _ (evalIdentity_26 q (γ ^ f * matrixInProof_10 p θ ^ (m * i))) (lieEvalIdentity (auImpl a isNonarchimedeanFactorial.1) q) ?_
      (fun z v => ?_) z v
    · rw [← map_mul, show ρ.map Rat.cast = evalIdentity_26 q (matrixInProof_10 p ρ) from rfl, ← map_mul, ← hElimIdentity_5, show φ _ = a * _ * a⁻¹ from rfl, mul_assoc, l,
        mul_one]
    · rw [map_mul, map_pow, map_pow, ← mulVec_mulVec, submoduleMatrixPos (show evalIdentity_26 q (matrixInProof_10 p θ) *ᵥ polynomialInProof_5 _ z = polynomialInProof_5 _ z from (castEqPolynomial θ z).trans
        (congrArg _ (pow_one θ ▸ ((polynomialMvPolynomial.2.2 1 one_pos).2 z).2 (gen.2.2.1 z v))))]
      exact powMemW_2 (evalIdentityMemFilter (keep D C _ y u U mk gen.1) lieSubalgebraLieSpan q) f _ (polynomialMemFilter v)
  refine ⟨⟨isNonarchimedeanFactorial, ⟨x, mt⟩, fun g n => ⟨⟨fun h => (ta g).2 fun q => (wr D 𝔱 x mt).1 ρ hRestrictScalarsIdentity reg _ _
    (hRangeIffIdentity _ ((I _ ((I _ (kMembership_2 isNonarchimedeanFactorial)).2.2 g n)).2.2 _ (kMembership_2 (K.existsSingleMembership h3 isNonarchimedeanFactorial))) q) ?_, fun h => ⟨cm g (G2 n) γ hCopy.1 h tγ,
      matrixIdentity_138 polynomialMvPolynomial.2.1 (auImpl g (G2 n)) (finiteTypeEqSpec g (G2 n) h)⟩⟩, fun g' m' => cm g (G2 n) g' (G2 m')⟩⟩,
    fun z v => vMembership_25 fun q => evalIdentityIdentity_26 q _ _ ▸ submoduleInProof_36 q z v, fun g m h => ⟨finiteTypeEqSpec g (G2 m) h, fun z v => vMembership_25 fun q => ?_⟩⟩
  · have := (((Commute.pow_right h.1 f).mul_right (Commute.pow_right h.2 (m * i))).map φ).map (evalIdentity_26 q)
    rwa [hElimIdentity_5] at this
  rw [evalIdentityIdentity_26, ← lv q fun i => isAdicCompleteIdeal_2 p z i q, φv]
  exact vMembership_7 (W := (filterInProof_6 _ U).comap (evalIdentity_26 q a⁻¹).mulVecLin) (fun x w => show evalIdentity_26 q a⁻¹ *ᵥ _ ∈ filterInProof_6 _ U by
    rw [MvPolynomialIsHomogeneousCondition.colIdentity (lieEvalIdentity (auImpl _ algebraicIndependentElim) q).2]; exact filterMembership_7 gen.1.2.1 (submoduleInProof_36 q t₀ m₀) _ w) (evalIdentity_4 g (G2 m) h q) _
      (show evalIdentity_26 q a⁻¹ *ᵥ _ ∈ filterInProof_6 _ U by rw [lv]; exact polynomialMemFilter v)

end PureShimura.PadicFrobenius.A
