import P.PureShimuraVarieties.HermitianSymmetricDomains.SmulRightCommute

set_option autoImplicit false
noncomputable section
namespace PureShimura.H.DivisorsPrimePowOneMemDivisorsTheory
open Matrix Complex PureShimura.L
open NormedSpace (exp)
variable {D : Dt} {x : MatrixMvPolynomialCondition D.n ℝ} {u u' : FlipCondition D.n ℂ}

theorem totalDegreeEqElim {𝔸 E : Type} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] [FiniteDimensional ℝ 𝔸]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (l : 𝔸 →ₗ[ℝ] E) (A u : 𝔸)
    (h : ∀ t : ℝ, l (exp (t • -A) * u * exp (t • A)) = 0) : l (u * A - A * u) = 0 := by
  have d := l.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt (0 : ℝ)
    (((hasDerivAt_exp_smul_const (-A) (0 : ℝ)).mul_const u).fun_mul (hasDerivAt_exp_smul_const A (0 : ℝ)))
  refine (congrArg l ?_).trans (d.unique ((hasDerivAt_const (0 : ℝ) (0 : E)).congr_of_eventuallyEq (.of_forall h)))
  simp only [zero_smul, NormedSpace.exp_zero]
  noncomm_ring
variable (D) in
def elimAddCases (u : FlipCondition D.n ℂ) : Prop := ∀ x ∈ D.X, ∀ v, mvPolynomialInProof_6 D.L (comapIdentity x) v → mvPolynomialInProof_6 D.L (comapIdentity x) (u *ᵥ v)
open scoped Matrix.Norms.Operator in
theorem comapIdentity_35 (h : elimAddCases D u) (Z : MatrixMvPolynomialCondition D.n ℝ) : elimAddCases D (u * ad D.L ℂ (comapIdentity Z) - ad D.L ℂ (comapIdentity Z) * u) := fun x m v a => by
  refine sub_eq_zero.1 (totalDegreeEqElim ((((noncommRing (homogeneousComponentEqBind D.L (comapIdentity x))).mulVecLin - .id) ∘ₗ (mulVecBilin ℂ ℂ).flip v).restrictScalars ℝ) _ u
    fun t => sub_eq_zero.2 ?_)
  have e : t • ad D.L ℂ (comapIdentity Z) = ad D.L ℂ (comapIdentity (t • Z)) := by
    rw [show comapIdentity (t • Z) = (t : ℂ) • comapIdentity Z from funext fun _ => ofReal_mul _ _, matrixMapSmulEq, coe_smul]
  have c : exp (ad D.L ℂ (comapIdentity (t • Z))) *ᵥ comapIdentity x = comapIdentity (exp (ad D.L ℝ (t • Z)) *ᵥ x) := by
    rw [comapIdentityEqOfReal, comapIdentityEqOfRealHom]
    exact congrArg (· *ᵥ comapIdentity x) (NormedSpace.map_exp (ofRealHom.mapMatrix : FlipCondition D.n ℝ →+* FlipCondition D.n ℂ)
      (continuous_id.matrix_map continuous_ofReal) _).symm
  have i := expEqOne_2 (ad D.L ℂ (comapIdentity (t • Z)))
  have g := rangeEqExp (L := D.L) (comapIdentity (t • Z))
  have k := (g.fderivIdentity i).up (mul_eq_one_comm.1 i) (h _ (expMembership (t • Z) m) _ (c ▸ g.up i a))
  rw [← c, mulVec_mulVec (comapIdentity x), mul_eq_one_comm.1 i, one_mulVec, mulVec_mulVec, mulVec_mulVec] at k
  rw [smul_neg, e]
  exact k
theorem aevalElim {c : MatrixMvPolynomialCondition D.n ℂ} (h : elimAddCases D (ad D.L ℂ c)) (m : x ∈ D.X) : D.ofRealIdentity_2 x *ᵥ c = 0 := by
  let N : Submodule ℂ (MatrixMvPolynomialCondition D.n ℂ) :=
    { carrier := {c | elimAddCases D (ad D.L ℂ c)}
      add_mem' := fun a b x m v k => by rw [addIdentity_2, add_mulVec]; exact (a x m v k).add (b x m v k)
      zero_mem' := fun x m v k => by rw [valueEqZero, zero_mulVec]; exact mulVec_zero _
      smul_mem' := fun s c a x m v k => by
        rw [matrixMapSmulEq, smul_mulVec]; exact (mulVec_smul _ _ _).trans (congrArg (s • ·) (a x m v k)) }
  have id : ∀ c ∈ N, ∀ z, ad D.L ℂ c *ᵥ z ∈ N := fun c a z => by
    rw [pi_eq_sum_univ' z, mulVec_sum]
    refine sum_mem fun i _ => ?_
    rw [mulVec_smul, show (Pi.single i 1 : MatrixMvPolynomialCondition D.n ℂ) = comapIdentity (Pi.single i 1) from funext fun k => by
      simp [comapIdentity, Pi.single_apply, apply_ite ofReal]]
    exact N.smul_mem _ ((congrArg (elimAddCases D) (mulIdentity_3 c _)).mpr (comapIdentity_35 a _))
  have p : x ∈ pts D.L := connectedComponentIn_subset _ _ m
  have cbImpl := comapIdentity_5 p
  have hvImpl : ∀ a, homogeneousComponentEqBind D.L (comapIdentity x) *ᵥ a = I • ad D.L ℂ (comapIdentity x) *ᵥ a := fun a => smul_mulVec _ _ _
  have sk : ∀ a b, a ⬝ᵥ isKillingDistinct D.L ℂ *ᵥ homogeneousComponentEqBind D.L (comapIdentity x) *ᵥ b = -((homogeneousComponentEqBind D.L (comapIdentity x) *ᵥ a) ⬝ᵥ isKillingDistinct D.L ℂ *ᵥ b) := fun a b => by
    rw [hvImpl, hvImpl, smul_dotProduct, vecMulTransposeDotProductMulVecEq, mulVec_smul, dotProduct_smul, smul_neg, neg_neg]
  have oneMemPow : ∀ c ∈ N, ∀ v, homogeneousComponentEqBind D.L (comapIdentity x) *ᵥ v = -v → v ⬝ᵥ isKillingDistinct D.L ℂ *ᵥ c = 0 := fun c a v e => by
    have k := sk (ad D.L ℂ c *ᵥ v) (comapIdentity x)
    rw [mvPolynomialInProof_6.wt cbImpl (a x m v (by
      simp only [mvPolynomialInProof_6, noncommRing, smul_mulVec, sub_mulVec, ← mulVec_mulVec, e, mulVec_neg]; module)), hvImpl, valueEqZero_5, smul_zero,
      mulVec_zero, dotProduct_zero, neg_dotProduct, neg_neg, vecMulTransposeDotProductMulVecEq, mulVecDotProductEq, mulVec_neg, dotProduct_neg, neg_neg] at k
    rw [← neg_neg (v ⬝ᵥ _), ← neg_dotProduct, ← e, ← sk, hvImpl, mulVec_smul, dotProduct_smul, ← k, smul_zero]
  have nd : ∀ q, (∀ z, z ⬝ᵥ isKillingDistinct D.L ℂ *ᵥ q = 0) → q = 0 := fun q k => eq_zero_of_mulVec_eq_zero (detNeZero p)
    (funext fun i => (single_one_dotProduct i _).symm.trans (k _))
  have d1 : homogeneousComponentEqBind D.L (comapIdentity x) *ᵥ c ∈ N := by
    rw [hvImpl, mulVecDotProductEq]; exact N.smul_mem _ (neg_mem (id c h _))
  have d2 : homogeneousComponentEqBind D.L (comapIdentity x) *ᵥ homogeneousComponentEqBind D.L (comapIdentity x) *ᵥ c = -(homogeneousComponentEqBind D.L (comapIdentity x) *ᵥ c) := eq_neg_of_add_eq_zero_left (nd _ fun z => by
    rw [mulVec_add, dotProduct_add, sk, sk, sk, neg_neg, ← sub_eq_add_neg, ← sub_dotProduct]
    exact oneMemPow c h _ (by rw [mulVec_sub, mulVec_mulVec, mulVec_mulVec, cbImpl, neg_sub, mulVec_mulVec]))
  refine (smul_eq_zero.1 ((hvImpl c).symm.trans (nd _ fun z => (traceIdentity _ _).trans (isNilpotent_trace_of_isNilpotent
    ⟨2, ext_iff_mulVec.2 fun q => ?_⟩).eq_zero))).resolve_left I_ne_zero
  have r := id _ (id _ d1 q) z
  generalize homogeneousComponentEqBind D.L (comapIdentity x) *ᵥ c = d at d2 r
  rw [pow_two, ← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, mulVecDotProductEq z (_ *ᵥ q), mulVec_neg, mulVecDotProductEq d (_ *ᵥ z),
    nd (ad D.L ℂ (_ *ᵥ z) *ᵥ d) fun t => by rw [← neg_eq_zero, ← vecMulTransposeDotProductMulVecEq, traceIdentityTraceMulCommEq, oneMemPow _ (id _ r t) d d2]]
  simp
theorem triv (a : MvPolynomialIsHomogeneousCondition D.L u) (e : u * u' = 1) (h : elimAddCases D u) (Z : MatrixMvPolynomialCondition D.n ℝ) (m : x ∈ D.X) :
    D.ofRealIdentity_2 x *ᵥ (u *ᵥ comapIdentity Z - comapIdentity Z) = 0 := aevalElim (fun z k v b => by
  obtain ⟨w, c, rfl⟩ := (Submodule.eq_of_le_of_finrank_eq (Submodule.map_le_iff_le_comap.2 (h z k))
    (Submodule.equivMapOfInjective u.mulVecLin (mulVec_injective_iff_isUnit.2 (IsUnit.of_mul_eq_one _ e))
      (LinearMap.eqLocus (noncommRing (homogeneousComponentEqBind D.L (comapIdentity z))).mulVecLin .id)).finrank_eq.symm).ge b
  rw [mulVecLin_apply, mulVec_mulVec, subIdentity, sub_mul, ← a]
  exact comapIdentity_35 h Z z k w c) m
theorem memConnectedComponentInMem_3 (ch : N.EqvSymCondition) (auImpl : N.SubfieldCountableCondition) {S : Set (MatrixMvPolynomialCondition D.n ℝ)} (s : S ⊆ D.X) (d : ∀ P : MvPolynomial (Fin D.n) ℂ,
    (∀ x ∈ S, MvPolynomial.eval (D.co D.y₀ x) P = 0) → ∀ x ∈ D.X, MvPolynomial.eval (D.co D.y₀ x) P = 0)
    (h : ∀ x ∈ S, (1 - D.natDegreeNeEval_2 x) * u * D.natDegreeNeEval_2 x = 0) : elimAddCases D u := by
  have y0Impl : D.y₀ ∈ D.X := mem_connectedComponentIn D.mem
  have k : ∀ x ∈ D.X, (∀ v, mvPolynomialInProof_6 D.L (comapIdentity x) v → mvPolynomialInProof_6 D.L (comapIdentity D.y₀) (toFunInvFun_2 (-ad D.L ℂ (D.co D.y₀ x)) *ᵥ v)) ∧
      (∀ v, mvPolynomialInProof_6 D.L (comapIdentity D.y₀) v → mvPolynomialInProof_6 D.L (comapIdentity x) (toFunInvFun_2 (ad D.L ℂ (D.co D.y₀ x)) *ᵥ v)) ∧
      toFunInvFun_2 (ad D.L ℂ (D.co D.y₀ x)) * toFunInvFun_2 (-ad D.L ℂ (D.co D.y₀ x)) = 1 := fun x m => by
    obtain ⟨c1, c2, -⟩ := ((ch D).1 _ y0Impl).2 x m
    have c3Impl := ((auImpl D).2.2 _ y0Impl).2.1 _ c1
    have g := powThreeMulVecMulVec c3Impl
    have i := mulEqOne_20 c3Impl
    have t := mvPolynomialInProof_6.statement_eq_proof_type (comapIdentity_5 (connectedComponentIn_subset _ _ m)) (g.cbImpl i (comapIdentity_5 D.mem)) (by
      rw [mvPolynomialInProof_6, ← comapIdentityIdentity_2]; exact c2.2)
    refine ⟨fun v a => ?_, fun v a => (t _).2 (g.up i a), i⟩
    have := (g.fderivIdentity i).up (mul_eq_one_comm.1 i) ((t v).1 a)
    rwa [mulVec_mulVec (comapIdentity D.y₀), mul_eq_one_comm.1 i, one_mulVec] at this
  intro x m v a
  obtain ⟨w, hw⟩ : ∃ w, toFunInvFun_2 (-ad D.L ℂ (D.co D.y₀ x)) *ᵥ v = w := ⟨_, rfl⟩
  have b := hw ▸ (k x m).1 v a
  obtain ⟨P, hP⟩ : ∃ P : MatrixMvPolynomialCondition D.n (MvPolynomial (Fin D.n) ℂ), ∀ ξ i, MvPolynomial.eval ξ (P i) =
      (((noncommRing (homogeneousComponentEqBind D.L (comapIdentity D.y₀)) - 1) * toFunInvFun_2 (-ad D.L ℂ ξ) * u * toFunInvFun_2 (ad D.L ℂ ξ)) *ᵥ w) i :=
    ⟨((noncommRing (homogeneousComponentEqBind D.L (comapIdentity D.y₀)) - 1).map MvPolynomial.C * toFunInvFun_2 (-ad D.L _ MvPolynomial.X) * u.map MvPolynomial.C *
      toFunInvFun_2 (ad D.L _ MvPolynomial.X)) *ᵥ (MvPolynomial.C ∘ w), fun ξ i => by
      have e1 : ∀ M : FlipCondition D.n ℂ, (MvPolynomial.aeval ξ).mapMatrix (M.map MvPolynomial.C) = M :=
        fun M => Matrix.ext fun i j => MvPolynomial.aeval_C _ _
      have e2 : (MvPolynomial.aeval (R := ℂ) ξ).mapMatrix (ad D.L _ MvPolynomial.X) = ad D.L ℂ ξ :=
        (MaxStepsIsLeTheory.algebraMapIdentity_2 (MvPolynomial.eval ξ) _).trans (congrArg _ (funext fun i => MvPolynomial.eval_X i))
      refine ((MvPolynomial.eval ξ).map_mulVec _ _ i).trans (congrFun (congrArg₂ _ ?_
        (funext fun i => MvPolynomial.eval_C _)) i)
      change (MvPolynomial.aeval (R := ℂ) ξ).mapMatrix _ = _
      simp only [map_mul, toFunInvFun_2, map_add, map_one, map_smul, map_pow, map_neg, e1, e2]⟩
  simp only [← mulVec_mulVec, sub_mulVec, one_mulVec] at hP
  have z := (k x m).2.1 _ (sub_eq_zero.1 (funext fun i => (hP _ i).symm.trans (d _ (fun z c => (hP _ i).trans
    (congrFun (sub_eq_zero.2 ((k z (s c)).1 _ ?_)) i)) x m)))
  · rwa [← hw, mulVec_mulVec v, mulVec_mulVec, (k x m).2.2, one_mulVec, one_mulVec] at z
  have q := (k z (s c)).2.1 w b
  rw [mvPolynomialInProof_6, ← comapIdentityIdentity_2] at q ⊢
  have r := congrArg (· *ᵥ toFunInvFun_2 (ad D.L ℂ (D.co D.y₀ z)) *ᵥ w) (h z c)
  simp only [← mulVec_mulVec, q, sub_mulVec, one_mulVec, zero_mulVec] at r
  exact (sub_eq_zero.1 r).symm

end PureShimura.H.DivisorsPrimePowOneMemDivisorsTheory
