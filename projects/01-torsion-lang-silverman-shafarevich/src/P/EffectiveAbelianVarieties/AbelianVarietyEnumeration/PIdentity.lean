import P.EffectiveAbelianVarieties.ThetaValueIntegrality.OriginPoints
import P.EffectiveAbelianVarieties.AbelianVarietyEnumeration.LowInfinitePlace
import P.EffectiveAbelianVarieties.ThetaValueIntegrality.Trans
import P.EffectiveAbelianVarieties.ThetaValueIntegrality.PMembership
import P.EffectiveAbelianVarieties.AbelianVarietyEnumeration.UNeIdeal

namespace ExplicitAbelianVarieties

open GaloisIsCommMonObjOfIsProperOfTheory ThetaCharacteristics.K

variable {K : snocLast} [NumberField K] {A : OverSpecGrpGaloisData K} {e : AlgebraicNumbers →+* ℂ} {g k : ℕ}

omit [NumberField K] in
theorem AlgebraicNumbersChartOpensComplex.ChartMvPolynomialChartAtSourceData.aIdentity_110 {F : AlgebraicNumbersChartOpensComplex A e g} {X : UniformlyEncardCondition g k _ _} (cover : F.ChartMvPolynomialChartAtSourceData X) :
    ∃ Y : UniformlyEncardCondition g (k * 9) _ _, F.ChartMvPolynomialChartAtSourceData Y ∧ ∀ a, Y.map a = 0 → ∃ l, a = (9 : ℝ) • weierstrassPIdentity l := by
  obtain ⟨⟨N, N₀, map⟩, act⟩ := cover
  let j := X.map.comp (DistribSMul.toAddMonoidHom (V (Fin g)) ((9 : ℕ) : ℝ)⁻¹)
  have up {a} (h : j a = 0) : X.map a = 0 := by
    rw [← aIdentity_8 (n := 9) (by decide) a, map_nsmul]
    exact smul_eq_zero_of_right 9 h
  refine ⟨⟨X.Ω, j, X.action, X.pNeEval, mul_ne_zero X.ne_zero (by decide), fun y => (X.surjective y).elim fun a h =>
    ⟨((9 : ℕ) : ℝ) • a, (congrArg X.map (inv_smul_smul₀ (by simp) a)).trans h⟩, fun a h => X.integral a (up h),
    fun l => .trans (congrArg X.map ?_) (X.exponent l), fun σ => (X.conjugate σ).imp fun G h => ⟨h.1, fun l o =>
      h.2.1 l (up o), fun n n₀ => (h.2.2 n n₀).imp fun U => .imp fun d u a o => ⟨(u _ ((congrArg X.map
        (smul_comm _ _ _)).trans o)).1.trans (congrArg X.map (U.map_smul _ a)), (u a (up o)).2.1, fun b q =>
          (u a (up o)).2.2 b (up q)⟩⟩⟩, ⟨⟨(9 : ℂ)⁻¹ • N, by simpa using N₀, fun a => (map _).trans (congrArg F.exp ?_)⟩,
    act⟩, fun a h => (X.integral _ h).imp fun l q => ((congrArg ((9 : ℝ) • ·) q).symm.trans (by simp)).symm⟩
  · change ((9 : ℕ) : ℝ)⁻¹ • (k * 9) • weierstrassPIdentity l = _
    rw [smul_comm, mul_smul, aIdentity_8 (by decide)]
  · obtain ⟨P, hP⟩ := X.pNeEval.algebraMapEqAeval
    change N.mulVec (mapsToIdentity X.Ω (((9 : ℕ) : ℝ)⁻¹ • a)) = ((9 : ℂ)⁻¹ • N).mulVec (mapsToIdentity X.Ω a)
    rw [← hP, map_smul, Matrix.smul_mulVec, ← Complex.coe_smul, Matrix.mulVec_smul]
    simp

open ChartsAndUniformization subgroupInProof_3 ThetaConstants in
theorem SubmoduleCondition_3.normStrictBound_9 {M : AlgebraicNumberSetting.snocLast} {ε C Γ} [AddCommGroup C] {X : UniformlyEncardCondition g (k * 9) C Γ} {Y : Ab M e ε (Fin g)}
    {p : ℕ} [Fact p.Prime] {ι : AlgebraicNumbers →+* PadicAlgCl p} {a₀} (h : SubmoduleCondition_3 ι Y.θ a₀) (t : p ≠ 3) (mvPowerSeriesPderiv : Y.Ω = X.Ω)
    (nine : ∀ a, X.map a = 0 → ∃ l, a = (9 : ℝ) • weierstrassPIdentity l) {σ : Γ} {γ : RingAut AlgebraicNumbers} (hσ : ∀ z, σ.1 (e z) = e (γ z))
    (f : SubalgebraMatrixCondition ι 1 γ) (fix : ∀ (i : ℕ) y, 3 ^ i • y = 0 → X.action σ y = y) {n : ℕ} (n₀ : n ≠ 0) {a a' : ZmultiplesCarrier (Fin g)}
    (ha : X.map (n ^ 2 • existsEncArr a) = 0) (move : X.action σ (X.map (existsEncArr a)) = X.map (existsEncArr a')) (b : toLexInProof (Fin g) 9) :
    ‖ι (subIffIdeal 9 ε Y.θ ((16 * n) • a) b - 1 * subIffIdeal 9 ε Y.θ ((16 * n) • a') b)‖ < ‖ι (Y.θ a₀)‖ := by
  have pos := norm_pos_iff.2 ((map_ne_zero ι).2 h.1)
  have c₀ : Y.c ≠ 0 := (algebraicNumbersNeZero Y.minpolyIdentity 0).elim fun _ => left_ne_zero_of_mul
  have one := K.normEqOne_2 (ε := ι) (K.expPeriod Y.minpolyIdentity)
  have vEqZero_11 (m : ℕ) (x : ZmultiplesCarrier (Fin g)) : existsEncArr (m • x) = m • existsEncArr x := map_nsmul (AddMonoidHom.mk' existsEncArr addIdentity_71) m x
  have k₀ : 0 < 16 * k := Nat.mul_pos (by decide) (Nat.pos_of_ne_zero (left_ne_zero_of_mul X.ne_zero))
  have lt (i : Fin 9) : 16 * k * i < 16 * (k * 9) := mul_assoc 16 k 9 ▸ Nat.mul_lt_mul_of_pos_left i.2 k₀
  let b' : toLexInProof (Fin g) (16 * (k * 9)) := (fun i => ⟨_, lt (b.1 i)⟩, fun i => ⟨_, lt (b.2 i)⟩)
  have hb : mvPolynomialEqAeval b' = mvPolynomialEqAeval b := by
    have : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (left_ne_zero_of_mul X.ne_zero)
    ext <;> simp only [mvPolynomialEqAeval, b'] <;> push_cast <;> field_simp
  have tb : X.evalIdentity_10 b' = algebraicIndependentEqZero 1 (existsEncArr (natDegreeEqEval b)) (intermediateFieldInProof X.Ω) := by
    rw [show existsEncArr (natDegreeEqEval b) = mvPolynomialEqAeval b by ext <;> simp [mvPolynomialEqAeval, existsEncArr, natDegreeEqEval], ← hb]
    refine if_pos fun l hl => ?_
    obtain ⟨l, rfl⟩ := nine l hl
    refine ⟨16 * ((SpanBoundArithmeticActionCondition.up b).1 ⬝ᵥ l.2 - (SpanBoundArithmeticActionCondition.up b).2 ⬝ᵥ l.1), ?_⟩
    rw [hb, SpanBoundArithmeticActionCondition.wittVectorIdentity, SpanBoundArithmeticActionCondition.symIdentity, SpanBoundArithmeticActionCondition.symIdentity, SpanBoundArithmeticActionCondition.symIdentity_3, SpanBoundArithmeticActionCondition.symEqSub]
    push_cast
    ring
  obtain ⟨κ, polynomialMvPolynomial⟩ : ∃ κ, ∀ x, κ * intermediateFieldInProof X.Ω (existsEncArr x) = e (Y.θ x / Y.θ a₀) := ⟨(Y.c * e (Y.θ a₀))⁻¹, fun x => by
    rw [← mvPowerSeriesPderiv, Y.minpolyIdentity.polynomialMvPolynomial, map_div₀, inv_mul_eq_div, mul_div_mul_left _ _ c₀]⟩
  have le (x) : ‖ι (Y.θ x / Y.θ a₀)‖ ≤ 1 := by
    rw [map_div₀, norm_div]
    exact (div_le_one pos).2 (h.2 x).1
  let v (x) := ε (subIsSymm (natDegreeEqEval b) x) * (Y.θ (x + natDegreeEqEval b) / Y.θ a₀)
  have v₁ (x) : κ * X.evalIdentity_10 b' (existsEncArr x) = e (v x) := by
    rw [tb, algebraicIndependentEqZero, mul_left_comm, ← addIdentity_71, polynomialMvPolynomial, symIdentity_11, map_mul, Y.minpolyIdentity.ex]
    simp
  have v₂ (x) : ‖ι (γ (v x) - v x)‖ < 1 := by
    simpa only [pow_one] using f (v x) (by simpa only [v, map_mul, norm_mul, one, one_mul] using le (x + natDegreeEqEval b))
  obtain ⟨G, hG, law⟩ := X.existsEvalIdentity σ b'
  have value (m : ℕ) (x x' : ZmultiplesCarrier (Fin g)) (m₀ : m ≠ 0) (hx : X.map (m ^ 2 • existsEncArr x) = 0)
      (u : X.action σ (X.map (existsEncArr x)) = X.map (existsEncArr x')) : (σ.1 κ • G + -κ • X.evalIdentity_10 b') (existsEncArr ((16 * m) • x')) =
        e (γ (v ((16 * m) • x)) - v ((16 * m) • x')) := by
    rw [map_sub, ← hσ, ← v₁, ← v₁, map_mul, vEqZero_11 _ x, law m _ _ m₀ hx u, ← vEqZero_11]
    simp [sub_eq_add_neg]
  have add (x y : AlgebraicNumbers) : ‖ι (x + y)‖ ≤ max ‖ι x‖ ‖ι y‖ := map_add ι x y ▸ IsUltrametricDist.norm_add_le_max _ _
  let R : Subring ℂ := Subring.map e
    { carrier := {q | ‖ι q‖ ≤ 1}
      mul_mem' := fun u w => by simpa using mul_le_one₀ u (norm_nonneg _) w
      one_mem' := by simp
      add_mem' := fun u w => (add _ _).trans (max_le u w)
      zero_mem' := by simp
      neg_mem' := by simp }
  let P : Submodule R ℂ :=
    { carrier := e '' {q | ‖ι q‖ < 1}
      add_mem' := by
        rintro _ _ ⟨x, u, rfl⟩ ⟨y, w, rfl⟩
        exact ⟨x + y, (add x y).trans_lt (max_lt u w), map_add e x y⟩
      zero_mem' := ⟨0, by simp, map_zero e⟩
      smul_mem' := by
        rintro ⟨_, x, u, rfl⟩ _ ⟨y, w, rfl⟩
        exact ⟨x * y, by simpa using mul_lt_one_of_nonneg_of_lt_one_right u (norm_nonneg _) w, map_mul e x y⟩ }
  have three : ‖(3 : PadicAlgCl p)‖ = 1 := padicAlgClEqOne (mt (Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_three).1 t)
  have theta : X.AddSubmonoidModelCondition (σ.1 κ • G + -κ • X.evalIdentity_10 b') := by
    have u := hG.smul (σ.1 κ)
    have w := (X.evalIdentity_36 b').smul (-κ)
    exact ⟨u.1.add w.1, fun l o => funext fun x =>
      (mul_add _ _ _).trans (congrArg₂ (· + ·) (congrFun (u.2 l o) x) (congrFun (w.2 l o) x))⟩
  obtain ⟨q, small, hq⟩ := theta.formInProof.pMembership_3 (P := P) (κ := κ) X.pNeEval (Even.mul_right (by decide) _)
    (mul_ne_zero (by decide) X.ne_zero) (fun q => ⟨ε q, (one q).le, Y.minpolyIdentity.ex q⟩)
    ⟨3⁻¹, by simp [map_ofNat, three], by simp [map_ofNat]⟩ (fun x hx => by
      obtain ⟨x, rfl⟩ := PadicAlgClRingAutTheory.xIdentity_7 hx
      exact ⟨_, le x, (polynomialMvPolynomial x).symm⟩) (fun x hx => by
      obtain ⟨x, rfl⟩ := PadicAlgClRingAutTheory.xIdentity_7 hx
      obtain ⟨y, y₁, y₂⟩ := (h.2 x).2
      obtain ⟨l, hl⟩ := PadicAlgClRingAutTheory.submoduleIff_7.1 y₁
      refine ⟨l, _, ⟨Y.θ a₀ / Y.θ (x + y), by simp [y₂, pos.ne'], rfl⟩, ?_⟩
      rw [nNeValuation, ← hl, vEqZero_11, smul_comm, aIdentity_8 (by decide), ← addIdentity_71, polynomialMvPolynomial, ← map_mul, div_mul_div_cancel₀
        fun o => pos.ne' (by simpa [o] using y₂.symm), div_self h.1, map_one]) (fun i l => by
      have m₀ : 3 ^ i ≠ 0 := by positivity
      obtain ⟨x, hx⟩ := PadicAlgClRingAutTheory.xIdentity_7 (x := (k * 9) • nNeValuation ((3 ^ i) ^ 2) l) ⟨(3 ^ i) ^ 2, ((k * 9 : ℕ) : ℤ) • l,
        by positivity, by rw [smul_comm, nNeValuation, smul_inv_smul₀ (by positivity), SpanBoundArithmeticActionCondition.symEq, Int.cast_natCast,
          Nat.cast_smul_eq_nsmul]⟩
      have o : X.map ((3 ^ i) ^ 2 • existsEncArr x) = 0 := by
        rw [hx, smul_comm, nNeValuation, aIdentity_8 (by positivity), X.exponent]
      refine ⟨_, v₂ _, (value _ x x m₀ o (fix (i * 2) _ (by rw [pow_mul, ← map_nsmul, o]))).symm.trans (congrArg _ ?_)⟩
      simp only [vEqZero_11, hx, nNeValuation, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
      congr 1
      push_cast
      field_simp) (a := existsEncArr ((16 * (9 * n)) • a')) (by
      obtain ⟨m, m₀, hm⟩ := PadicAlgClRingAutTheory.finitePlaceEqAlgebraMap ((16 * (9 * n)) • a')
      exact ⟨m, _, m₀, by rw [Nat.cast_smul_eq_nsmul, ← vEqZero_11, (PadicAlgClRingAutTheory.submoduleIff_7.1 hm).choose_spec]⟩)
  rw [value _ a a' (by positivity) (UniformlyEncardCondition.valueEqZero_119 ha (pow_dvd_pow_of_dvd (dvd_mul_left n 9) 2)) move,
    e.injective.eq_iff, mul_left_comm, mul_smul, mul_smul 9] at hq
  have := (add q (-_)).trans_lt (max_lt small (by rw [map_neg, norm_neg]; exact v₂ (9 • (16 * n) • a)))
  rw [hq, ← sub_eq_add_neg, sub_sub_sub_cancel_left] at this
  rw [← div_lt_one pos, ← norm_div, ← map_div₀, one_mul, sub_div]
  simpa only [subIffIdeal, mul_div_assoc] using this

open ChartsAndUniformization subgroupInProof_3 ThetaConstants ThetaConstants.repEqZero ComplexTori.T in
theorem AlgebraicNumbersChartOpensComplex.ChartMvPolynomialChartAtSourceData.pIdentity_24 {F : AlgebraicNumbersChartOpensComplex A e g} {X : UniformlyEncardCondition g k _ _} (cover : F.ChartMvPolynomialChartAtSourceData X) {p : ℕ}
    [Fact p.Prime] {ι : AlgebraicNumbers →+* PadicAlgCl p} (t : p ≠ 3)
    (h : ∀ γ : DualCondition K, SubalgebraMatrixCondition ι 1 γ.1 → ∀ (j : ℕ) (P : MatrixMvPolynomialMatrixZeroLocus A), 3 ^ j • P = 0 → γ • P = P) {γ : DualCondition K}
    (f : SubalgebraMatrixCondition ι 1 γ.1) {N : ℕ} {P : MatrixMvPolynomialMatrixZeroLocus A} (n : ¬ p ∣ N) (o : N • P = 0) : γ • P = P := by
  obtain ⟨X, cover, nine⟩ := cover.aIdentity_110
  obtain ⟨ε, hε⟩ := ThetaConstants.K.algebraicNumbersIdentity_2 e
  obtain ⟨T, T₀, map⟩ := cover.1
  obtain ⟨M, _, Y, π, b, mvPowerSeriesPderiv, hπ⟩ := existsNumberField_3 (A := comapIffValuation A) (j := X.map) ⟨F.dim_eq, X.pNeEval, ⟨fun a z => addSubgroupIff.2
    (X.integral a z), _, X.ne_zero, fun l hl => (addSubgroupIff.1 hl).elim fun a q => q ▸ X.exponent a⟩, _, F.parameter, F.exp,
      T, ⟨F.parameterExp.1, F.parameterExp.2, F.parameterExp.3, F.parameterExp.4⟩, T₀, map⟩ hε
  obtain ⟨m, m₀, hm⟩ := b.ker.2
  obtain ⟨a₀, -, bal⟩ := uNeIdeal (X := Y) (ι := ι) t fun τ f j y o => by
    obtain ⟨s, m, q, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd m₀ 3 (by decide)
    obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
    refine sub_eq_zero.1 (xEqZero_11 ((Nat.prime_three.coprime_iff_not_dvd.2 q).pow_left j) ?_ ?_)
    · rw [smul_sub, ← map_nsmul, o, map_zero, sub_zero]
    rw [smul_sub, ← map_nsmul, sub_eq_zero]
    refine b.overSpec τ (AlgebraicNumberSetting.finrankBound b.le τ) rfl (m • a) (m • a) (h (AlgebraicNumberSetting.finrankBound b.le τ) f (s + j) _
      ((π.map_nsmul _ _).symm.trans ?_))
    rw [pow_add, mul_smul, smul_comm _ m, ← mul_smul]
    exact hm _ ((QuotientAddGroup.eq_zero_iff (3 ^ j • a)).1 o)
  obtain ⟨σ, hσ⟩ := existsHeightOneSpectrumAsIdeal e γ.1
  let s : GaloisIsCommMonObjOfIsProperOfTheory.submoduleMatrix_2 (e '' K) := ⟨σ, by
    rintro _ ⟨z, hz, rfl⟩
    rw [hσ, γ.2 z hz]⟩
  have act := cover.actionIdentity_2 (σ := s) hσ
  have inj : Function.Injective (Pt.map A (i := algebraMap K AlgebraicNumbers) e rfl) := AllData.injectiveInProof_3 (comapIffValuation A) e rfl
  refine pIdentity_10 (A := comapIffValuation A) (γ := γ) (mul_ne_zero m₀ (by decide : 16 ≠ 0)) (fun N P n o => ?_) N P n o
  have N₀ : N ≠ 0 := fun c => n (c ▸ dvd_zero _)
  obtain ⟨Q, rfl⟩ : ∃ Q, N • Q = P := (ChartsAndUniformization.finInf K (comapIffValuation A) N N₀).1 P
  rw [← mul_smul] at o
  let δ : AlgebraicNumberSetting.DualCondition K := γ
  have o' : (N * N) • δ • Q = 0 := by rw [smul_comm, o, smul_zero]
  obtain ⟨a', ha'⟩ := b.gEqInl _ (isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨_, by positivity, o'⟩)
  obtain ⟨a, rfl⟩ := b.gEqInl Q (isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨_, by positivity, o⟩)
  have := hm _ (neg_mem (bal.aEqAdd t n (b.ker.1 (show π _ = 0 by
    rw [← smul_sub, smul_smul, mul_left_comm, mul_smul, map_nsmul, map_nsmul, map_sub, smul_sub, o, ha', o', sub_zero,
      smul_zero])) (bal.normStrictBound_9 t mvPowerSeriesPderiv nine (σ := s) hσ f (fun i y z => by
        obtain ⟨R, rfl⟩ := AllData.pIdentity_3 (A := comapIffValuation A) (AllData.isAlgebraicAlgebraicNumbers finInf) rfl (by positivity) z
        exact (act R).trans (congrArg _ (h γ f i R (inj ((map_nsmul _ _ _).trans (z.trans (map_zero _).symm))))))
      N₀ (a := a) (a' := a') ((map_nsmul _ _ _).trans ((congrArg _ (hπ a).symm).trans (((AllData.Pt.map (comapIffValuation A) e
        rfl).map_nsmul _ _).symm.trans (by rw [pow_two, o, map_zero]; rfl))))
      ((congrArg _ (hπ a).symm).trans ((act (π a)).trans ((congrArg _ ha'.symm).trans (hπ a')))))))
  change _ • (δ • _ - _) = 0
  rwa [neg_sub, ← smul_sub, mul_smul, ← mul_smul m, map_nsmul, map_nsmul, map_sub, ha', smul_sub N,
    ← smul_comm δ] at this

end ExplicitAbelianVarieties
