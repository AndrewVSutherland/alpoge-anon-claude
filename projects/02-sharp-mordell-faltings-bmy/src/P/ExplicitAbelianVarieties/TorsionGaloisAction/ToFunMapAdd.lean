import P.ExplicitAbelianVarieties.TorsionGaloisAction.AlgebraicClosure
import P.ExplicitAbelianVarieties.TorsionGaloisAction.AddSubgroupExpCondition

section

open ExplicitBounds.GroundNumberFieldCondition
namespace ExplicitBounds.ThetaFunctions

open Matrix
variable {n n' ι : Type} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n'] [Fintype ι]
    {M : intermediateFieldAlgebraicClosure_2}
  [NumberField M] {E : ℚ → algebraicClosureInProof} {θ : ExplicitBoundsCarrier n →
    algebraicClosureInProof} {Φ : algebraicClosureInProof_2 M →* AddMonoid.End (ExplicitBoundsCarrier n ⧸ submoduleInProof_55 n)}
  {θ' : ExplicitBoundsCarrier n' → algebraicClosureInProof} {Φ' : algebraicClosureInProof_2 M →* AddMonoid.End
    (ExplicitBoundsCarrier n' ⧸ submoduleInProof_55 n')} {e : algebraicClosureInProof →+* ℂ} {Ω : Matrix n n ℂ}
  {Ω' : Matrix n' n' ℂ} {c c' : ℂ} {φ : ι → ExplicitBoundsCarrier n →ₗ[ℚ] ExplicitBoundsCarrier n'} {N : ℕ}

omit [Fintype n] [DecidableEq n] in
theorem explicitBoundsIdentity_13 (k : ℕ) (a : ExplicitBoundsCarrier n) :
    explicitBounds_6 (k • a) = (k : ℝ) • explicitBounds_6 a := by ext <;> simp [explicitBounds_6]

omit [DecidableEq n'] [Fintype n'] in
theorem existsBasisFunProd_2 (φ : ExplicitBoundsCarrier n →ₗ[ℚ] ExplicitBoundsCarrier n') :
    ∃ T : FinInProof n →L[ℝ] FinInProof n', ∀ a, T (explicitBounds_6 a) = explicitBounds_6 (φ a) := by
  let b := (Pi.basisFun ℝ n).prod (Pi.basisFun ℝ n)
  let b' := (Pi.basisFun ℚ n).prod (Pi.basisFun ℚ n)
  let T := LinearMap.toContinuousLinearMap (b.constr ℝ fun i => explicitBounds_6 (φ (b' i)))
  exact ⟨T, LinearMap.congr_fun (b'.ext (f₁ := (T.toLinearMap.restrictScalars ℚ).comp
    (AddMonoidHom.mk' explicitBounds_6 explicitBoundsIdentity_7).toRatLinearMap)
    (f₂ := (AddMonoidHom.mk' explicitBounds_6 explicitBoundsIdentity_7).toRatLinearMap.comp φ) fun i => by
      have : explicitBounds_6 (b' i) = b i := by
        rcases i with i | i <;> ext j <;> simp [explicitBounds_6, b, b', Pi.single_apply, apply_ite]
      change b.constr ℝ _ (explicitBounds_6 (b' i)) = _
      rw [this, b.constr_basis]
      rfl)⟩

theorem castOfNatSmulFstEq (h : IsSymmPosDefCondition Ω) (l : (n → ℤ) × (n → ℤ)) :
    expDifferentiable 1 ((2 : ℝ) • explicitBounds_2 l) (expInProof_6 Ω) = expInProof_6 Ω := by
  have := h.expDifferentiableEqPow ((2 : ℤ) • l)
  rw [explicitBoundsEq, Int.cast_ofNat] at this
  rw [this, Prod.smul_fst, smul_dotProduct, smul_eq_mul, _root_.zpow_mul]
  simp

theorem castOfNatAddCommEq (h : IsSymmPosDefCondition Ω) {u l : ExplicitBoundsCarrier n}
    (hu : 2 • u ∈ submoduleInProof_55 n) (hl : l ∈ submoduleInProof_55 n) :
    expDifferentiable 1 (explicitBounds_6 (2 • l)) (expDifferentiable 1 (explicitBounds_6 u) (expInProof_6 Ω)) =
      expDifferentiable 1 (explicitBounds_6 u) (expInProof_6 Ω) := by
  obtain ⟨z, hz⟩ := zIdentity_17 hu hl
  obtain ⟨x, hx⟩ := submoduleIff_10.1 hl
  have := expIdentity_14 1 (explicitBounds_6 u) (explicitBounds_6 (2 • l)) (expInProof_6 Ω)
  rw [explicitBoundsIdentity_13 2 l, hx, Nat.cast_ofNat,
    castOfNatSmulFstEq h] at this
  rw [expIdentity_14, explicitBoundsIdentity_13 2 l, hx, Nat.cast_ofNat, this,
    add_comm, dotProductCommEq (explicitBounds_6 u)]
  congr 1
  refine expIdentity_9 z ?_
  rw [← hx, explicitBoundsIdentity, dotProductCommEq, ← Rat.cast_intCast (α := ℂ), ← hz,
    ← Complex.ofReal_ratCast,
    ← dotProductEq_3, explicitBoundsIdentity_13, explicitBoundsIdentity]
  push_cast
  ring

theorem submoduleEqProd_3 (h : MatrixLinMatrixConditionConstrData Ω Ω' φ N) (mvPowerSeriesPderiv : IsSymmPosDefCondition Ω)
    (isSymmInProof_34 : IsSymmPosDefCondition Ω') : ∃ T : ι → FinInProof n → FinInProof n',
    (∀ i a, T i (explicitBounds_6 a) = explicitBounds_6 (φ i a)) ∧ ∀ u : ι → ExplicitBoundsCarrier n',
      (∀ i, 2 • u i ∈ submoduleInProof_55 n') →
      DifferentiableExpCondition Ω 1 (fun a => ∏ i, expDifferentiable 1 (explicitBounds_6 (u i)) (expInProof_6 Ω')
        (T i a)) ∧ ∀ l, expDifferentiable 1 (((2 * N : ℕ) : ℝ) • explicitBounds_2 l)
        (fun a => ∏ i, expDifferentiable 1 (explicitBounds_6 (u i)) (expInProof_6 Ω') (T i a)) = fun a => ∏ i,
          expDifferentiable 1 (explicitBounds_6 (u i)) (expInProof_6 Ω') (T i a) := by
  choose T hT using fun i => existsBasisFunProd_2 (φ i)
  choose A hA using h.lin
  have s : ∀ x y, ∑ i, explicitBounds (T i x) (T i y) = explicitBounds x y :=
    fun x y => denseRangeInProof_4.induction_on₂
    (p := fun x y => ∑ i, explicitBounds (T i x) (T i y) = explicitBounds x y)
    (isClosed_eq (by unfold explicitBounds; fun_prop) (by
      unfold explicitBounds; fun_prop)) (fun a b => by
      simp only [hT, dotProductEq_3]
      exact_mod_cast h.sum a b) x y
  refine ⟨fun i => T i, hT, fun u hu => ⟨DifferentiableExpCondition.inlMemInr mvPowerSeriesPderiv (l := fun _ => 1) (fun _ =>
    isSymmInProof_34)
    (fun _ => isSymmInProof_34.isOpenUnivDifferentiableOnConst.expDifferentiable isSymmInProof_34 _) (fun i =>
      (T i).toLinearMap) A (fun i x => denseRangeInProof_4.induction_on
      (p := fun x => explicitBounds_3 Ω' (T i x) = A i *ᵥ explicitBounds_3 Ω x) x
      (isClosed_eq (by unfold explicitBounds_3 explicitBounds_5; fun_prop) (by
        unfold explicitBounds_3 explicitBounds_5; fun_prop)) fun a => by
        rw [hT, hA]) (by simpa using s), fun l => funext fun x => ?_⟩⟩
  obtain ⟨w, hw⟩ := xIdentity_11 (oneNeZeroInProof l)
  have w1Impl := submoduleIff_10.2 ⟨l, hw⟩
  rw [expDifferentiable, ← s, ← hw, ← explicitBoundsIdentity_13, Complex.ofReal_sum,
    Finset.mul_sum,
    show ∀ f : ι → ℂ, expInProof_3 (∑ i, f i) = ∏ i, expInProof_3 (f i) from fun f => by
      rw [expInProof_3, Finset.mul_sum, Complex.exp_sum]; rfl, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  beta_reduce
  rw [map_add, hT, map_nsmul, mul_smul]
  exact congrFun (castOfNatAddCommEq isSymmInProof_34 (hu i) (h.den i w w1Impl)) _

noncomputable def algebraicClosureInProof_9 (E : ℚ → algebraicClosureInProof) (θ : ExplicitBoundsCarrier n →
    algebraicClosureInProof) (b a : ExplicitBoundsCarrier n) : algebraicClosureInProof := E (explicitBounds_7 b a) * θ (a + b)

omit [DecidableEq n] in
theorem algebraicClosureIdentity_15 (k : AlgebraicClosureMatrixExpConstrData e Ω c E θ) (b a : ExplicitBoundsCarrier n) :
    expDifferentiable 1 (explicitBounds_6 b) (expInProof_6 Ω) (explicitBounds_6 a) = c * e
      (algebraicClosureInProof_9 E θ b a) := by
  rw [expDifferentiable, ← explicitBoundsIdentity_7, k.polynomialMvPolynomial, algebraicClosureInProof_9, map_mul, k.ex,
    dotProductEq_3, Complex.ofReal_one, one_mul,
    Complex.ofReal_ratCast, mul_left_comm]

theorem subalgebraOpensEqAlgebraicClosure (k : AlgebraicClosureMatrixExpConstrData e Ω c E θ) (a : ExplicitBoundsCarrier n)
    (b : FactorialCarrier n 2) :
    subalgebraOpens_2 2 Ω (explicitBounds_6 ((2 : ℚ)⁻¹ • a)) b = c * e (algebraicClosureInProof_9 E θ
      (explicitBounds_9 b) a) := by
  rw [subalgebraOpens_2, ← explicitBoundsIdentity_13, ← explicitBoundsIdentity_11,
    algebraicClosureIdentity_15 k, two_nsmul, ← add_smul]
  norm_num

theorem algebraicClosureNeZero (k : AlgebraicClosureMatrixExpConstrData e Ω c E θ) (a : ExplicitBoundsCarrier n) :
    ∃ b : FactorialCarrier n 2, c * e (algebraicClosureInProof_9 E θ (explicitBounds_9 b) a) ≠ 0 :=
  (Function.ne_iff.1 (k.sg.subalgebraOpensNeZero even_two two_ne_zero _)).imp fun b h =>
    subalgebraOpensEqAlgebraicClosure k a b ▸ h

theorem MatrixLinMatrixConditionConstrData.submoduleEqSum_3 (h : MatrixLinMatrixConditionConstrData Ω Ω' φ N) (mvPowerSeriesPderiv : IsSymmPosDefCondition Ω)
    (k' : AlgebraicClosureMatrixExpConstrData e Ω' c' E θ') :
    ∃ (y : ExplicitBoundsCarrier n) (u : ExplicitBoundsCarrier n') (d : ℂ), (2 * N) • y ∈ submoduleInProof_55 n ∧
      2 • u ∈ submoduleInProof_55 n' ∧
      ∀ a, expInProof_6 Ω (explicitBounds_6 a) = d * e (∑ b : FactorialCarrier n (2 * N),
        let x := (2 * N) • explicitBounds_9 b
        E (x.1 ⬝ᵥ x.2 + explicitBounds_7 x a + explicitBounds_7 y (a + x)) *
          ∏ i, E (explicitBounds_7 u (φ i (a + x + y))) * θ' (φ i (a + x + y) + u)) := by
  have N2 : 2 * N ≠ 0 := mul_ne_zero two_ne_zero h.ne
  have := NeZero.mk N2
  obtain ⟨T, t1, t2⟩ := submoduleEqProd_3 h mvPowerSeriesPderiv k'.sg
  obtain ⟨β, hβ⟩ := algebraicClosureNeZero k' 0
  obtain ⟨s1, s2⟩ :=
    t2 (fun _ => explicitBounds_9 β) fun i => submoduleMembership_13 two_ne_zero _
  have v : ∀ a, ∏ i, expDifferentiable 1 (explicitBounds_6 (explicitBounds_9 β)) (expInProof_6 Ω')
    (T i (explicitBounds_6 a)) =
      c' ^ Fintype.card ι * e (∏ i, algebraicClosureInProof_9 E θ' (explicitBounds_9 β) (φ i a)) :=
        fun a => by
    simp only [t1, algebraicClosureIdentity_15 k', Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_univ, map_prod]
  generalize hF :
    (fun a => ∏ i, expDifferentiable 1 (explicitBounds_6 (explicitBounds_9 β)) (expInProof_6 Ω') (T i a)) =
    F at s1 s2
  replace v : ∀ a, F (explicitBounds_6 a) = _ := fun a => (congrFun hF _).symm.trans (v a)
  choose κ hκ using submoduleEqExpDifferentiable mvPowerSeriesPderiv (even_two_mul N) s1 s2
  obtain ⟨b, hb⟩ : ∃ b, κ b ≠ 0 := by
    by_contra! z
    have := congrFun (submoduleEqCard (m := 2 * N) (F := F)) (explicitBounds_6 0)
    simp only [hκ, z, zero_smul, Finset.sum_const_zero, Pi.zero_apply, Pi.smul_apply, v, map_zero,
      Finset.prod_const, Finset.card_univ, map_pow, ← mul_pow] at this
    exact smul_ne_zero (Nat.cast_ne_zero.2 Fintype.card_ne_zero) (pow_ne_zero _ hβ) this.symm
  refine ⟨-explicitBounds_9 b, explicitBounds_9 β, c' ^ Fintype.card ι / κ b, by
    rw [smul_neg]; exact neg_mem (submoduleMembership_13 N2
      b), submoduleMembership_13 two_ne_zero _, fun a => ?_⟩
  have p := congrFun (hκ b) (explicitBounds_6 (a - explicitBounds_9 b))
  rw [Pi.smul_apply, expDifferentiable, ← explicitBoundsIdentity_11, ← explicitBoundsIdentity_7,
    sub_add_cancel, dotProductEq_3, smul_eq_mul, submoduleInProof_135,
    Finset.sum_apply] at p
  rw [div_mul_eq_mul_div, eq_div_iff hb, mul_comm, map_sum, Finset.mul_sum]
  refine mul_left_cancel₀ (expNeZero _) ((mul_left_comm _ _ _).trans (p.symm.trans ?_))
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  have e₁ : explicitBounds_2 (valuationInteger x) = explicitBounds_6 ((2 * N) • explicitBounds_9 x) := by
    rw [explicitBoundsIdentity_13, explicitBoundsIdentity_11,
      valuationIntegerIdentity, smul_inv_smul₀ (Nat.cast_ne_zero.2 N2)]
  have e₂ : (((valuationInteger x).1 ⬝ᵥ (valuationInteger x).2 : ℤ) : ℂ) =
      (((2 * N) • explicitBounds_9 x).1 ⬝ᵥ ((2 * N) • explicitBounds_9 x).2 : ℚ) := by
    have : ((2 * N : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.2 N2
    rw [show (2 * N) • explicitBounds_9 x = (fun i => (x.1 i : ℚ), fun i =>
      (x.2 i : ℚ)) from Prod.ext
      (funext fun i => (nsmul_eq_mul _ _).trans (mul_div_cancel₀ _ this))
      (funext fun i => (nsmul_eq_mul _ _).trans (mul_div_cancel₀ _ this))]
    simp [valuationInteger, dotProduct]
  simp only [Pi.smul_apply, expExpDifferentiable, expDifferentiable, smul_eq_mul, e₁, e₂,
    ← explicitBoundsIdentity_11, ← explicitBoundsIdentity_7, dotProductEq_3, v]
  generalize (2 * N) • explicitBounds_9 x = w, explicitBounds_9 b = y
  rw [map_mul e (E _), k'.ex, show a - y + w = a + w + -y by abel, ← mul_assoc, ← mul_assoc,
    ← expIdentity_4, ← expIdentity_4, mul_left_comm (c' ^ _), ← mul_assoc (expInProof_3 _) (expInProof_3 _),
      ← expIdentity_4]
  congr 2
  simp only [explicitBounds_7, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add, Prod.fst_neg,
    Prod.snd_neg,
    dotProduct_add, dotProduct_sub, sub_dotProduct, neg_dotProduct,
      dotProduct_comm y.2, dotProduct_comm w.2,
    dotProduct_neg]
  push_cast
  ring

end ExplicitBounds.ThetaFunctions

end

section

open ExplicitBounds.GroundNumberFieldCondition ExplicitBounds.NumberFieldFinrankCondition_18
open Module Matrix

open scoped InnerProductSpace
noncomputable section
namespace ExplicitBounds.ThetaFunctions

variable {n n' : Type} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n'] {Ω : Matrix n n ℂ}
  {Ω' : Matrix n' n' ℂ} {M : intermediateFieldAlgebraicClosure_2} [NumberField M] {e : algebraicClosureInProof_8 →+* ℂ} {ε : ℚ →
    algebraicClosureInProof_8}
section
variable (q : n ≃ n')

def explicitBounds_111 (a : FinInProof n') : FinInProof n := (a.1 ∘ q, a.2 ∘ q)

def toFunMapAdd_3 : ExplicitBoundsCarrier n' →ₗ[ℚ] ExplicitBoundsCarrier n where
  toFun a := (a.1 ∘ q, a.2 ∘ q)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n'] in
theorem explicitBoundsEqA (a : FinInProof n) : explicitBounds_111 q (explicitBounds_111 q.symm a) = a := by
  ext <;> simp [explicitBounds_111]

omit [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n'] in
theorem aIdentity_29 (a : ExplicitBoundsCarrier n) :
    toFunMapAdd_3 q (toFunMapAdd_3 q.symm a) = a := by ext <;> simp [toFunMapAdd_3]

omit [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n'] in
theorem submoduleMembership_34 {a : ExplicitBoundsCarrier n'} (h : a ∈ submoduleInProof_55 n') :
    toFunMapAdd_3 q a ∈ submoduleInProof_55 n :=
  ⟨fun i _ => h.1 (q i) trivial, fun i _ => h.2 (q i) trivial⟩

omit [DecidableEq n] [DecidableEq n'] in
theorem compEquivDotProductCompEquivEq_2 (a b : FinInProof n') :
    explicitBounds (explicitBounds_111 q a) (explicitBounds_111 q b) = explicitBounds a b := by
  simp only [explicitBounds, explicitBounds_111, comp_equiv_dotProduct_comp_equiv]

omit [DecidableEq n] [DecidableEq n'] in
theorem compEquivDotProductCompEquivEq (a b : ExplicitBoundsCarrier n') :
    explicitBounds_7 (toFunMapAdd_3 q a) (toFunMapAdd_3 q b) = explicitBounds_7 a b :=
  congrArg₂ (· - ·) (comp_equiv_dotProduct_comp_equiv _ _ q)
    (comp_equiv_dotProduct_comp_equiv _ _ q)

omit [DecidableEq n] [DecidableEq n'] in
theorem submatrixIdentity_54 (Ω : Matrix n' n' ℂ) (x : n' → ℂ) :
    Ω.submatrix q q *ᵥ (x ∘ q) = (Ω *ᵥ x) ∘ q := by
  rw [submatrix_mulVec_equiv]
  congr 2
  funext i
  simp

omit [DecidableEq n] [DecidableEq n'] in
theorem submatrixIdentity_29 (Ω : Matrix n' n' ℂ) (a : FinInProof n') :
    explicitBounds_3 (Ω.submatrix q q) (explicitBounds_111 q a) = explicitBounds_3 Ω a ∘ q :=
  congrArg (· + explicitBounds_5 a.2 ∘ q) (submatrixIdentity_54 q Ω (explicitBounds_5 a.1))

omit [DecidableEq n] [DecidableEq n'] in
theorem submatrixIdentity_42 (Ω : Matrix n' n' ℂ) (a : FinInProof n') :
    explicitBounds_5 (explicitBounds_111 q a).1 ⬝ᵥ explicitBounds_3 (Ω.submatrix q q)
      (explicitBounds_111 q a) = explicitBounds_5 a.1 ⬝ᵥ explicitBounds_3 Ω a := by
  rw [submatrixIdentity_29]
  exact comp_equiv_dotProduct_comp_equiv (explicitBounds_5 a.1) (explicitBounds_3 Ω a) q

omit [DecidableEq n] [DecidableEq n'] in
theorem submatrixIdentity_51 (Ω : Matrix n' n' ℂ) (a : FinInProof n') :
    expInProof_6 (Ω.submatrix q q) (explicitBounds_111 q a) = expInProof_6 Ω a := by
  rw [expInProof_6, expInProof_6, submatrixIdentity_42, submatrixIdentity_29]
  congr 1
  unfold expInProof_21
  rw [← (Equiv.arrowCongr q.symm (Equiv.refl ℤ)).tsum_eq]
  refine tsum_congr fun l => congrArg expInProof_3 ?_
  rw [← comp_equiv_dotProduct_comp_equiv (fun i => (l i : ℂ)) _ q]
  congr 1
  exact congrArg (· + 2 • (explicitBounds_3 Ω a ∘ q)) (submatrixIdentity_54 q Ω fun i => (l i : ℂ))

theorem submatrixInProof_4 (h : IsSymmPosDefCondition Ω') : IsSymmPosDefCondition (Ω'.submatrix q q) :=
  ⟨h.1.submatrix q, h.2.submatrix q.injective⟩

omit [DecidableEq n] [DecidableEq n'] in
theorem submatrixGt_3 {F : FinInProof n' →
    ℂ} (h : ExpDifferentiableExplicitBounds Ω' (submoduleInProof_55 n') F) :
    ExpDifferentiableExplicitBounds (Ω'.submatrix q q) (submoduleInProof_55 n) fun a => F (explicitBounds_111 q.symm a) := by
  obtain ⟨⟨f, f1, f2⟩, s⟩ := h
  refine ⟨⟨fun z => f (z ∘ q.symm), f1.comp (differentiable_pi.2 fun i => by fun_prop),
    fun a => ?_⟩, fun b hb => ?_⟩
  · obtain ⟨a, rfl⟩ : ∃ x, a = explicitBounds_111 q x := ⟨_, (explicitBoundsEqA q a).symm⟩
    have := explicitBoundsEqA q.symm a
    rw [Equiv.symm_symm] at this
    simp only [this, submatrixIdentity_42, f2]
    rw [submatrixIdentity_29]
    congr 2
    funext i
    simp
  · refine (s _ (submoduleMembership_34 q.symm hb)).imp fun ε k => ⟨k.1, funext fun a => ?_⟩
    have := congrFun k.2 (explicitBounds_111 q.symm a)
    simp only [expDifferentiable, Pi.smul_apply] at this ⊢
    rw [← this, ← compEquivDotProductCompEquivEq_2 q.symm]
    rfl

end

theorem submoduleDistinct_6 (h : IsSymmPosDefCondition Ω) (σ : RingAut ℂ) :
    ∃ Ω' F, IsSymmPosDefCondition Ω' ∧ ExpDifferentiableExplicitBounds Ω' (submoduleInProof_55 n) F ∧ ∀ N : ℕ, N ≠ 0 →
    ∃ U : ExplicitBoundsCarrier n →ₗ[ℚ] ExplicitBoundsCarrier n, (∀ l ∈ submoduleInProof_55 n, U l ∈ submoduleInProof_55 n) ∧ ∀ a,
      N • a ∈ submoduleInProof_55 n →
      σ (expInProof_6 Ω (explicitBounds_6 a)) = F (explicitBounds_6 (U a)) ∧
        ∀ b, N • b ∈ submoduleInProof_55 n →
          σ (expInProof_3 (explicitBounds_7 a b : ℚ)) = expInProof_3 (explicitBounds_7 (U a) (U b) : ℚ) := by
  let q := Fintype.equivFin n
  obtain ⟨Ω', F, s, f, k⟩ :=
    PermEquivPermPhaseData.submoduleDistinct_5 (submatrixInProof_4 q.symm h) σ
  refine ⟨_, _, submatrixInProof_4 q s, submatrixGt_3 q f, fun N hN => ?_⟩
  obtain ⟨U, u1, primrecGtUnpair⟩ := k N hN
  have m : ∀ a, N • a ∈ submoduleInProof_55 n → N • toFunMapAdd_3 q.symm a ∈ submoduleInProof_55 _ :=
    fun a ha => by
    rw [← map_nsmul]
    exact submoduleMembership_34 _ ha
  refine ⟨toFunMapAdd_3 q ∘ₗ U ∘ₗ toFunMapAdd_3 q.symm, fun l hl =>
    submoduleMembership_34 _ (u1 _ (submoduleMembership_34 _ hl)), fun a ha =>
    ⟨?_, fun b hb => ?_⟩⟩
  · rw [← submatrixIdentity_51 q.symm]
    refine (primrecGtUnpair _ (m a ha)).1.trans (congrArg F ?_)
    exact (explicitBoundsEqA q.symm _).symm
  · rw [← compEquivDotProductCompEquivEq q.symm, (primrecGtUnpair _ (m a ha)).2 _ (m b hb)]
    simp only [LinearMap.comp_apply, compEquivDotProductCompEquivEq]

theorem leftNeZeroOfMulInjective_2 {c : ℂ} {θ : ExplicitBoundsCarrier n →
    algebraicClosureInProof_8} {Φ : algebraicClosureInProof_2 M →* AddMonoid.End (ExplicitBoundsCarrier n ⧸ submoduleInProof_55 n)}
    (h : AlgebraicClosureMatrixExpConstrData e Ω c ε θ) (k : AlgebraicClosureAddMonoidEndConstr_2 ε θ Φ)
    (u : ∃ m, ∀ g : algebraicClosureInProof_2 M, PrimeAlgebraicClosureCondition m g.1 → ∀ (j : ℕ) y, 2 ^ j • y = 0 → Φ g y = y) :
    AlgebraicClosureAddMonoidEndConstr ε θ Φ := by
  have hc : c ≠ 0 := left_ne_zero_of_mul (algebraicClosureNeZero h 0).choose_spec
  refine ⟨fun r hr => EvenSubmoduleCardAddSubgroupData.keyMvPolynomial e.injective (RingHom.id _) hc (by
    simpa only [h.ex, ← h.polynomialMvPolynomial] using expGt_2 h.sg (r := r) (by
      omega)), k.law, k.cont, u,
    fun e' => ?_⟩
  have : Countable algebraicClosureInProof_8 := Cardinal.mk_le_aleph0_iff.1 (by
    have : Algebra.IsAlgebraic ℚ algebraicClosureInProof_8 := AlgebraicClosure.isAlgebraic ℚ
    exact (Algebra.IsAlgebraic.cardinalMk_le_max ℚ algebraicClosureInProof_8).trans (by simp))
  obtain ⟨σ, hσ⟩ := existsExplicitBounds e e'
  obtain ⟨Ω', F, s, ⟨f1, f2⟩, f3Impl⟩ := submoduleDistinct_6 h.sg σ
  refine ⟨Ω', (σ c)⁻¹ • F, s, ⟨f1.smul _, fun b hb => (f2 b hb).imp fun ε q =>
    ⟨q.1, funext fun a => by
    have := congrFun q.2 a
    simp only [expDifferentiable, Pi.smul_apply, smul_eq_mul] at this ⊢
    linear_combination (σ c)⁻¹ * this⟩⟩, fun N hN => (f3Impl N hN).imp fun U q => ⟨q.1, fun a ha =>
      ⟨?_, fun b hb => by rw [← hσ, h.ex, (q.2 a ha).2 b hb]⟩⟩⟩
  rw [Pi.smul_apply, ← (q.2 a ha).1, h.polynomialMvPolynomial, map_mul, hσ, smul_eq_mul,
    inv_mul_cancel_left₀ ((map_ne_zero σ).2 hc)]

end ExplicitBounds.ThetaFunctions

end

end
