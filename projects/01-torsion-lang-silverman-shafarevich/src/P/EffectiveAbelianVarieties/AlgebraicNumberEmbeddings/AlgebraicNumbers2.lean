import P.EffectiveAbelianVarieties.QuasiPeriodicFunctions.AddSubgroupNatCastPos
import P.EffectiveAbelianVarieties.AlgebraicNumberEmbeddings.AlgebraicNumbersMatrixIntermediate
import P.EffectiveAbelianVarieties.AnalyticCones.AddMonoidCont
import P.EffectiveAbelianVarieties.QuasiPeriodicFunctions.Matrix
import P.EffectiveAbelianVarieties.ComplexTori.TEqZero

namespace subgroupInProof_3

open AlgebraicNumberSetting ComplexTori ChartsAndUniformization ThetaCharacteristics.K Matrix
variable {n n' ι : Type} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n'] [Fintype ι] {M : snocLast}
  [NumberField M] {E : ℚ → AlgebraicNumbers} {θ : ZmultiplesCarrier n → AlgebraicNumbers} {Φ : DualCondition M →* AddMonoid.End (ZmultiplesCarrier n ⧸ ChartsAndUniformization.submoduleInProof_19 n)}
  {θ' : ZmultiplesCarrier n' → AlgebraicNumbers} {Φ' : DualCondition M →* AddMonoid.End (ZmultiplesCarrier n' ⧸ ChartsAndUniformization.submoduleInProof_19 n')} {e : AlgebraicNumbers →+* ℂ} {Ω : Matrix n n ℂ}
  {Ω' : Matrix n' n' ℂ} {c c' : ℂ} {φ : ι → ZmultiplesCarrier n →ₗ[ℚ] ZmultiplesCarrier n'} {N : ℕ}

omit [Fintype n] [DecidableEq n] in
theorem subgroupEq (k : ℕ) (a : ZmultiplesCarrier n) : existsEncArr (k • a) = (k : ℝ) • existsEncArr a := by ext <;> simp [existsEncArr]

omit [DecidableEq n'] [Fintype n'] in
theorem existsBasisFunProd (φ : ZmultiplesCarrier n →ₗ[ℚ] ZmultiplesCarrier n') : ∃ T : V n →L[ℝ] V n', ∀ a, T (existsEncArr a) = existsEncArr (φ a) := by
  let b := (Pi.basisFun ℝ n).prod (Pi.basisFun ℝ n)
  let b' := (Pi.basisFun ℚ n).prod (Pi.basisFun ℚ n)
  let T := LinearMap.toContinuousLinearMap (b.constr ℝ fun i => existsEncArr (φ (b' i)))
  exact ⟨T, LinearMap.congr_fun (b'.ext (f₁ := (T.toLinearMap.restrictScalars ℚ).comp
    (AddMonoidHom.mk' existsEncArr addIdentity_71).toRatLinearMap)
    (f₂ := (AddMonoidHom.mk' existsEncArr addIdentity_71).toRatLinearMap.comp φ) fun i => by
      have : existsEncArr (b' i) = b i := by
        rcases i with i | i <;> ext j <;> simp [existsEncArr, b, b', Pi.single_apply, apply_ite]
      change b.constr ℝ _ (existsEncArr (b' i)) = _
      rw [this, b.constr_basis]
      rfl)⟩

theorem intermediateFieldIdentity_16 (h : subringMvPolynomial Ω) (l : (n → ℤ) × (n → ℤ)) : algebraicIndependentEqZero 1 ((2 : ℝ) • weierstrassPIdentity l) (intermediateFieldInProof Ω) = intermediateFieldInProof Ω := by
  have := h.intermediateFieldIdentity_2 ((2 : ℤ) • l)
  rw [SpanBoundArithmeticActionCondition.symEq, Int.cast_ofNat] at this
  rw [this, Prod.smul_fst, smul_dotProduct, smul_eq_mul, _root_.zpow_mul]
  simp

theorem intermediateFieldIdentity_42 (h : subringMvPolynomial Ω) {u l : ZmultiplesCarrier n} (hu : 2 • u ∈ ChartsAndUniformization.submoduleInProof_19 n) (hl : l ∈ ChartsAndUniformization.submoduleInProof_19 n) :
    algebraicIndependentEqZero 1 (existsEncArr (2 • l)) (algebraicIndependentEqZero 1 (existsEncArr u) (intermediateFieldInProof Ω)) = algebraicIndependentEqZero 1 (existsEncArr u) (intermediateFieldInProof Ω) := by
  obtain ⟨z, hz⟩ := NatCastPosMemZmultiplesIffTheory.zIdentity_10 hu hl
  obtain ⟨x, hx⟩ := PadicAlgClRingAutTheory.submoduleIff_7.1 hl
  have := symIdentity_6 1 (existsEncArr u) (existsEncArr (2 • l)) (intermediateFieldInProof Ω)
  rw [subgroupEq 2 l, hx, Nat.cast_ofNat, intermediateFieldIdentity_16 h] at this
  rw [symIdentity_6, subgroupEq 2 l, hx, Nat.cast_ofNat, this, add_comm, SpanBoundArithmeticActionCondition.symIdentity_4 (existsEncArr u)]
  congr 1
  refine SpanBoundArithmeticActionCondition.mulOneMulRightCancelEq z ?_
  rw [← hx, SpanBoundArithmeticActionCondition.symIdentity, SpanBoundArithmeticActionCondition.symIdentity_4, ← Rat.cast_intCast (α := ℂ), ← hz, ← Complex.ofReal_ratCast,
    ← symIdentity_11, subgroupEq, SpanBoundArithmeticActionCondition.symIdentity]
  push_cast
  ring

theorem submoduleEqIntermediateField (h : subsemiringDep Ω Ω' φ N) (mvPowerSeriesPderiv : subringMvPolynomial Ω) (isSymmInProof_34 : subringMvPolynomial Ω') : ∃ T : ι → V n → V n',
    (∀ i a, T i (existsEncArr a) = existsEncArr (φ i a)) ∧ ∀ u : ι → ZmultiplesCarrier n', (∀ i, 2 • u i ∈ ChartsAndUniformization.submoduleInProof_19 n') →
      OpensDifferentiableAtToMulData Ω 1 (fun a => ∏ i, algebraicIndependentEqZero 1 (existsEncArr (u i)) (intermediateFieldInProof Ω') (T i a)) ∧ ∀ l, algebraicIndependentEqZero 1 (((2 * N : ℕ) : ℝ) • weierstrassPIdentity l)
        (fun a => ∏ i, algebraicIndependentEqZero 1 (existsEncArr (u i)) (intermediateFieldInProof Ω') (T i a)) = fun a => ∏ i, algebraicIndependentEqZero 1 (existsEncArr (u i)) (intermediateFieldInProof Ω') (T i a) := by
  choose T hT using fun i => existsBasisFunProd (φ i)
  choose A hA using h.lin
  have s : ∀ x y, ∑ i, sym (T i x) (T i y) = sym x y := fun x y => denseRangeInProof_3.induction_on₂
    (p := fun x y => ∑ i, sym (T i x) (T i y) = sym x y)
    (isClosed_eq (by unfold sym; fun_prop) (by unfold sym; fun_prop)) (fun a b => by
      simp only [hT, symIdentity_11]
      exact_mod_cast h.sum a b) x y
  refine ⟨fun i => T i, hT, fun u hu => ⟨OpensDifferentiableAtToMulData.inlMemInr mvPowerSeriesPderiv (l := fun _ => 1) (fun _ => isSymmInProof_34)
    (fun _ => isSymmInProof_34.differentiableAtGtTop.algebraicIndependentEqZero isSymmInProof_34 _) (fun i => (T i).toLinearMap) A (fun i x => denseRangeInProof_3.induction_on
      (p := fun x => mapsToIdentity Ω' (T i x) = A i *ᵥ mapsToIdentity Ω x) x
      (isClosed_eq (by unfold mapsToIdentity ofRealIdentity; fun_prop) (by unfold mapsToIdentity ofRealIdentity; fun_prop)) fun a => by
        rw [hT, hA]) (by simpa using s), fun l => funext fun x => ?_⟩⟩
  obtain ⟨w, hw⟩ := PadicAlgClRingAutTheory.xIdentity_7 (SpanBoundArithmeticActionCondition.isRatInProof_2 l)
  have w1Impl := PadicAlgClRingAutTheory.submoduleIff_7.2 ⟨l, hw⟩
  rw [algebraicIndependentEqZero, ← s, ← hw, ← subgroupEq, Complex.ofReal_sum, Finset.mul_sum,
    show ∀ f : ι → ℂ, ex (∑ i, f i) = ∏ i, ex (f i) from fun f => by
      rw [ex, Finset.mul_sum, Complex.exp_sum]; rfl, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  beta_reduce
  rw [map_add, hT, map_nsmul, mul_smul]
  exact congrFun (intermediateFieldIdentity_42 isSymmInProof_34 (hu i) (h.den i w w1Impl)) _

noncomputable def algebraicNumbers_10 (E : ℚ → AlgebraicNumbers) (θ : ZmultiplesCarrier n → AlgebraicNumbers) (b a : ZmultiplesCarrier n) : AlgebraicNumbers := E (subIsSymm b a) * θ (a + b)

omit [DecidableEq n] in
theorem intermediateFieldEqAlgebraic (k : AlgebraicNumbersMatrixIntermediate e Ω c E θ) (b a : ZmultiplesCarrier n) :
    algebraicIndependentEqZero 1 (existsEncArr b) (intermediateFieldInProof Ω) (existsEncArr a) = c * e (algebraicNumbers_10 E θ b a) := by
  rw [algebraicIndependentEqZero, ← addIdentity_71, k.polynomialMvPolynomial, algebraicNumbers_10, map_mul, k.ex, symIdentity_11, Complex.ofReal_one, one_mul,
    Complex.ofReal_ratCast, mul_left_comm]

omit [Fintype n] [DecidableEq n] in
theorem subgroupEq_2 {m : ℕ} (b : toLexInProof n m) : existsEncArr (natDegreeEqEval b) = mvPolynomialEqAeval b := by ext <;> simp [existsEncArr, natDegreeEqEval, mvPolynomialEqAeval]

theorem inlIdentityEqAlgebraicNumbers (k : AlgebraicNumbersMatrixIntermediate e Ω c E θ) (a : ZmultiplesCarrier n) (b : toLexInProof n 2) :
    ThetaCharacteristics.K.inlIdentity 2 Ω (existsEncArr ((2 : ℚ)⁻¹ • a)) b = c * e (algebraicNumbers_10 E θ (natDegreeEqEval b) a) := by
  rw [ThetaCharacteristics.K.inlIdentity, ← subgroupEq, ← subgroupEq_2, intermediateFieldEqAlgebraic k, two_nsmul, ← add_smul]
  norm_num

theorem algebraicNumbersNeZero (k : AlgebraicNumbersMatrixIntermediate e Ω c E θ) (a : ZmultiplesCarrier n) : ∃ b : toLexInProof n 2, c * e (algebraicNumbers_10 E θ (natDegreeEqEval b) a) ≠ 0 :=
  (Function.ne_iff.1 (k.sg.valueNeZero_10 even_two two_ne_zero _)).imp fun b h => inlIdentityEqAlgebraicNumbers k a b ▸ h

theorem subsemiringDep.affineHeightLeAdd (h : subsemiringDep Ω Ω' φ N) (mvPowerSeriesPderiv : subringMvPolynomial Ω) (k' : AlgebraicNumbersMatrixIntermediate e Ω' c' E θ') :
    ∃ (y : ZmultiplesCarrier n) (u : ZmultiplesCarrier n') (d : ℂ), (2 * N) • y ∈ ChartsAndUniformization.submoduleInProof_19 n ∧ 2 • u ∈ ChartsAndUniformization.submoduleInProof_19 n' ∧
      ∀ a, intermediateFieldInProof Ω (existsEncArr a) = d * e (∑ b : toLexInProof n (2 * N),
        let x := (2 * N) • natDegreeEqEval b
        E (x.1 ⬝ᵥ x.2 + subIsSymm x a + subIsSymm y (a + x)) *
          ∏ i, E (subIsSymm u (φ i (a + x + y))) * θ' (φ i (a + x + y) + u)) := by
  have N2 : 2 * N ≠ 0 := mul_ne_zero two_ne_zero h.ne
  have := NeZero.mk N2
  obtain ⟨T, t1, t2⟩ := submoduleEqIntermediateField h mvPowerSeriesPderiv k'.sg
  obtain ⟨β, hβ⟩ := algebraicNumbersNeZero k' 0
  obtain ⟨s1, s2⟩ := t2 (fun _ => natDegreeEqEval β) fun i => NatCastPosMemZmultiplesIffTheory.castNeZeroFieldSimpMem two_ne_zero _
  have v : ∀ a, ∏ i, algebraicIndependentEqZero 1 (existsEncArr (natDegreeEqEval β)) (intermediateFieldInProof Ω') (T i (existsEncArr a)) =
      c' ^ Fintype.card ι * e (∏ i, algebraicNumbers_10 E θ' (natDegreeEqEval β) (φ i a)) := fun a => by
    simp only [t1, intermediateFieldEqAlgebraic k', Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, map_prod]
  generalize hF : (fun a => ∏ i, algebraicIndependentEqZero 1 (existsEncArr (natDegreeEqEval β)) (intermediateFieldInProof Ω') (T i a)) = F at s1 s2
  replace v : ∀ a, F (existsEncArr a) = _ := fun a => (congrFun hF _).symm.trans (v a)
  choose κ hκ using SpanBoundArithmeticActionCondition.intermediateFieldIdentity_5 mvPowerSeriesPderiv (even_two_mul N) s1 s2
  obtain ⟨b, hb⟩ : ∃ b, κ b ≠ 0 := by
    by_contra! z
    have := congrFun (SpanBoundArithmeticActionCondition.sumEqCard_2 (m := 2 * N) (F := F)) (existsEncArr 0)
    simp only [hκ, z, zero_smul, Finset.sum_const_zero, Pi.zero_apply, Pi.smul_apply, v, map_zero,
      Finset.prod_const, Finset.card_univ, map_pow, ← mul_pow] at this
    exact smul_ne_zero (Nat.cast_ne_zero.2 Fintype.card_ne_zero) (pow_ne_zero _ hβ) this.symm
  refine ⟨-natDegreeEqEval b, natDegreeEqEval β, c' ^ Fintype.card ι / κ b, by
    rw [smul_neg]; exact neg_mem (NatCastPosMemZmultiplesIffTheory.castNeZeroFieldSimpMem N2 b), NatCastPosMemZmultiplesIffTheory.castNeZeroFieldSimpMem two_ne_zero _, fun a => ?_⟩
  have p := congrFun (hκ b) (existsEncArr (a - natDegreeEqEval b))
  rw [Pi.smul_apply, algebraicIndependentEqZero, ← subgroupEq_2, ← addIdentity_71, sub_add_cancel, symIdentity_11, smul_eq_mul, SpanBoundArithmeticActionCondition.P,
    Finset.sum_apply] at p
  rw [div_mul_eq_mul_div, eq_div_iff hb, mul_comm, map_sum, Finset.mul_sum]
  refine mul_left_cancel₀ (SpanBoundArithmeticActionCondition.valueNeZero _) ((mul_left_comm _ _ _).trans (p.symm.trans ?_))
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  have e₁ : weierstrassPIdentity (SpanBoundArithmeticActionCondition.up x) = existsEncArr ((2 * N) • natDegreeEqEval x) := by
    rw [subgroupEq, subgroupEq_2, SpanBoundArithmeticActionCondition.wittVectorIdentity, smul_inv_smul₀ (Nat.cast_ne_zero.2 N2)]
  have e₂ : (((SpanBoundArithmeticActionCondition.up x).1 ⬝ᵥ (SpanBoundArithmeticActionCondition.up x).2 : ℤ) : ℂ) =
      (((2 * N) • natDegreeEqEval x).1 ⬝ᵥ ((2 * N) • natDegreeEqEval x).2 : ℚ) := by
    have : ((2 * N : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.2 N2
    rw [show (2 * N) • natDegreeEqEval x = (fun i => (x.1 i : ℚ), fun i => (x.2 i : ℚ)) from Prod.ext
      (funext fun i => (nsmul_eq_mul _ _).trans (mul_div_cancel₀ _ this))
      (funext fun i => (nsmul_eq_mul _ _).trans (mul_div_cancel₀ _ this))]
    simp [SpanBoundArithmeticActionCondition.up, dotProduct]
  simp only [Pi.smul_apply, SpanBoundArithmeticActionCondition.S, algebraicIndependentEqZero, smul_eq_mul, e₁, e₂, ← subgroupEq_2, ← addIdentity_71, symIdentity_11, v]
  generalize (2 * N) • natDegreeEqEval x = w, natDegreeEqEval b = y
  rw [map_mul e (E _), k'.ex, show a - y + w = a + w + -y by abel, ← mul_assoc, ← mul_assoc,
    ← SpanBoundArithmeticActionCondition.addEqMul, ← SpanBoundArithmeticActionCondition.addEqMul, mul_left_comm (c' ^ _), ← mul_assoc (ex _) (ex _), ← SpanBoundArithmeticActionCondition.addEqMul]
  congr 2
  simp only [subIsSymm, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add, Prod.fst_neg, Prod.snd_neg,
    dotProduct_add, dotProduct_sub, sub_dotProduct, add_dotProduct, neg_dotProduct, dotProduct_comm y.2, dotProduct_comm w.2,
    dotProduct_neg]
  push_cast
  ring

end subgroupInProof_3
