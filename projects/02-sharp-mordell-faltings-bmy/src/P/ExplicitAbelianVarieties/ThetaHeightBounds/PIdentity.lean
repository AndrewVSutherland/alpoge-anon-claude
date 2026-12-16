import P.ExplicitAbelianVarieties.ThetaHeightBounds.AlgebraicNumbersDistIdentityTable
import P.ExplicitAbelianVarieties.ThetaHeightBounds.PMembership

section

open ExplicitBounds.AbelianVarietyImpl ExplicitBounds.DimCondition ExplicitBounds.RingAutContinuousTheory ExplicitBounds.GroundNumberFieldCondition ExplicitBounds.ThetaFunctions
namespace ExplicitAbelianVarieties

variable {K : intermediateFieldInProof_5} [NumberField K] {A : OverSpecGrpData K} {e : AlgebraicClosureCarrier →+* ℂ} {g k : ℕ}

omit [NumberField K] in
theorem AlgebraicNumbersChartOpensComplex.ChartMvPolynomialChartAtSourceData.aIdentity_110 {F : AlgebraicNumbersChartOpensComplex A e g} {X : UniformlyEncardCondition g k _ _}
    (cover : F.ChartMvPolynomialChartAtSourceData X) :
    ∃ Y : UniformlyEncardCondition g (k * 9) _ _, F.ChartMvPolynomialChartAtSourceData Y ∧ ∀ a, Y.map a = 0 → ∃ l,
      a = (9 : ℝ) • explicitBounds_2 l := by
  obtain ⟨⟨N, N₀, map⟩, act⟩ := cover
  let j := X.map.comp (DistribSMul.toAddMonoidHom (FinInProof (Fin g)) ((9 : ℕ) : ℝ)⁻¹)
  have up {a} (h : j a = 0) : X.map a = 0 := by
    rw [← aIdentity_8 (n := 9) (by decide) a, map_nsmul]
    exact smul_eq_zero_of_right 9 h
  refine ⟨⟨X.Ω, j, X.action, X.pNeEval, mul_ne_zero X.ne_zero (by
    decide), fun y => (X.surjective y).elim fun a h =>
    ⟨((9 : ℕ) : ℝ) • a, (congrArg X.map (inv_smul_smul₀ (by simp) a)).trans h⟩, fun a h =>
      X.integral a (up h),
    fun l => .trans (congrArg X.map ?_) (X.exponent l), fun σ => (X.conjugate σ).imp fun G h =>
      ⟨h.1, fun l o =>
      h.2.1 l (up o), fun n n₀ => (h.2.2 n n₀).imp fun U => .imp fun d u a o =>
        ⟨(u _ ((congrArg X.map
        (smul_comm _ _ _)).trans o)).1.trans (congrArg X.map (U.map_smul _ a)), (u a (up o)).2.1,
          fun b q =>
          (u a (up o)).2.2 b (up q)⟩⟩⟩, ⟨⟨(9 : ℂ)⁻¹ • N, by
            simpa using N₀, fun a => (map _).trans (congrArg F.exp ?_)⟩,
    act⟩, fun a h => (X.integral _ h).imp fun l q => ((congrArg ((9 : ℝ) • ·) q).symm.trans (by
      simp)).symm⟩
  · change ((9 : ℕ) : ℝ)⁻¹ • (k * 9) • explicitBounds_2 l = _
    rw [smul_comm, mul_smul, aIdentity_8 (by decide)]
  · obtain ⟨P, hP⟩ := X.pNeEval.existsToFunMapAdd
    change N.mulVec (explicitBounds_3 X.Ω (((9 : ℕ) : ℝ)⁻¹ • a)) = ((9 : ℂ)⁻¹ • N).mulVec
      (explicitBounds_3 X.Ω a)
    rw [← hP, map_smul, Matrix.smul_mulVec, ← Complex.coe_smul, Matrix.mulVec_smul]
    simp

theorem SubmoduleCondition_3.normStrictBound_9 {M : intermediateFieldAlgebraicClosure_2} {ε C Γ} [AddCommGroup C] {X : UniformlyEncardCondition g (k * 9) C Γ}
    {Y : AddMonoidEndSubmoduleAltData M e ε (Fin g)}
    {p : ℕ} [Fact p.Prime] {ι : AlgebraicClosureCarrier →+* PadicAlgCl p} {a₀} (h : SubmoduleCondition_3 ι Y.θ a₀) (t : p ≠ 3)
      (mvPowerSeriesPderiv : Y.Ω = X.Ω)
    (nine : ∀ a, X.map a = 0 → ∃ l, a = (9 : ℝ) • explicitBounds_2 l) {σ : Γ} {γ : RingAut AlgebraicClosureCarrier}
      (hσ : ∀ z, σ.1 (e z) = e (γ z))
    (f : ExplicitBoundsDimConditionCondition ι 1 γ) (fix : ∀ (i : ℕ) y, 3 ^ i • y = 0 → X.action σ y = y) {n : ℕ}
      (n₀ : n ≠ 0) {a a' : ExplicitBoundsCarrier (Fin g)}
    (ha : X.map (n ^ 2 • explicitBounds_6 a) = 0) (move : X.action σ (X.map (explicitBounds_6 a)) = X.map
      (explicitBounds_6 a')) (b : FactorialCarrier (Fin g) 9) :
    ‖ι (explicitBounds_24 9 ε Y.θ ((16 * n) • a) b - 1 * explicitBounds_24 9 ε Y.θ ((16 * n) • a') b)‖ < ‖ι
      (Y.θ a₀)‖ := by
  have pos := norm_pos_iff.2 ((map_ne_zero ι).2 h.1)
  have c₀ : Y.c ≠ 0 := (algebraicClosureNeZero Y.minpolyIdentity 0).elim fun _ => left_ne_zero_of_mul
  have one := CompletionCondition.normEqOne_7 (ε := ι) (CompletionCondition.injectiveRingHom_3 Y.minpolyIdentity)
  have vEqZero_11 (m : ℕ) (x : ExplicitBoundsCarrier (Fin g)) : explicitBounds_6 (m • x) = m • explicitBounds_6 x :=
    map_nsmul (AddMonoidHom.mk' explicitBounds_6 explicitBoundsIdentity_7) m x
  have k₀ : 0 < 16 * k :=
    Nat.mul_pos (by decide) (Nat.pos_of_ne_zero (left_ne_zero_of_mul X.ne_zero))
  have lt (i : Fin 9) : 16 * k * i < 16 * (k * 9) :=
    mul_assoc 16 k 9 ▸ Nat.mul_lt_mul_of_pos_left i.2 k₀
  let b' : FactorialCarrier (Fin g) (16 * (k * 9)) := (fun i => ⟨_, lt (b.1 i)⟩, fun i => ⟨_, lt (b.2 i)⟩)
  have hb : explicitBounds_4 b' = explicitBounds_4 b := by
    have : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (left_ne_zero_of_mul X.ne_zero)
    ext <;> simp only [explicitBounds_4, b'] <;> push_cast <;> field_simp
  have tb : X.evalIdentity_10 b' = expDifferentiable 1 (explicitBounds_6 (explicitBounds_9 b))
    (expInProof_6 X.Ω) := by
    rw [show explicitBounds_6 (explicitBounds_9 b) = explicitBounds_4 b by
      ext <;> simp [explicitBounds_4, explicitBounds_6, explicitBounds_9], ← hb]
    refine ite_eq_left fun l hl => ?_
    obtain ⟨l, rfl⟩ := nine l hl
    refine ⟨16 * ((valuationInteger b).1 ⬝ᵥ l.2 - (valuationInteger b).2 ⬝ᵥ l.1), ?_⟩
    rw [hb, valuationIntegerIdentity, explicitBoundsIdentity,
      explicitBoundsIdentity, explicitBoundsIdentity_2, subIdentity_5]
    push_cast
    ring
  obtain ⟨κ, polynomialMvPolynomial⟩ : ∃ κ, ∀ x, κ * expInProof_6 X.Ω (explicitBounds_6 x) = e (Y.θ x / Y.θ a₀) :=
    ⟨(Y.c * e (Y.θ a₀))⁻¹, fun x => by
    rw [← mvPowerSeriesPderiv, Y.minpolyIdentity.polynomialMvPolynomial, map_div₀, inv_mul_eq_div, mul_div_mul_left _ _ c₀]⟩
  have le (x) : ‖ι (Y.θ x / Y.θ a₀)‖ ≤ 1 := by
    rw [map_div₀, norm_div]
    exact (div_le_one pos).2 (h.2 x).1
  let v (x) := ε (explicitBounds_7 (explicitBounds_9 b) x) * (Y.θ (x + explicitBounds_9 b) / Y.θ a₀)
  have v₁ (x) : κ * X.evalIdentity_10 b' (explicitBounds_6 x) = e (v x) := by
    rw [tb, expDifferentiable, mul_left_comm, ← explicitBoundsIdentity_7, polynomialMvPolynomial, dotProductEq_3,
      map_mul, Y.minpolyIdentity.ex]
    simp
  have v₂ (x) : ‖ι (γ (v x) - v x)‖ < 1 := by
    simpa only [pow_one] using f (v x) (by
      simpa only [v, map_mul, norm_mul, one, one_mul] using le (x + explicitBounds_9 b))
  obtain ⟨G, hG, law⟩ := X.existsEvalIdentity σ b'
  have value (m : ℕ) (x x' : ExplicitBoundsCarrier (Fin g)) (m₀ : m ≠ 0)
    (hx : X.map (m ^ 2 • explicitBounds_6 x) = 0)
      (u : X.action σ (X.map (explicitBounds_6 x)) = X.map (explicitBounds_6 x')) :
        (σ.1 κ • G + -κ • X.evalIdentity_10 b') (explicitBounds_6 ((16 * m) • x')) =
        e (γ (v ((16 * m) • x)) - v ((16 * m) • x')) := by
    rw [map_sub, ← hσ, ← v₁, ← v₁, map_mul, vEqZero_11 _ x, law m _ _ m₀ hx u, ← vEqZero_11]
    simp [sub_eq_add_neg]
  have add (x y : AlgebraicClosureCarrier) : ‖ι (x + y)‖ ≤ max ‖ι x‖ ‖ι y‖ :=
    map_add ι x y ▸ IsUltrametricDist.norm_add_le_max _ _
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
        exact ⟨x * y, by
          simpa using mul_lt_one_of_nonneg_of_lt_one_right u (norm_nonneg _) w, map_mul e x y⟩ }
  have three : ‖(3 : PadicAlgCl p)‖ = 1 :=
    padicAlgClEqOne_2 (mt (Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_three).1 t)
  have theta : X.AddSubmonoidModelCondition (σ.1 κ • G + -κ • X.evalIdentity_10 b') := by
    have u := hG.smul (σ.1 κ)
    have w := (X.evalIdentity_36 b').smul (-κ)
    exact ⟨u.1.add w.1, fun l o => funext fun x =>
      (mul_add _ _ _).trans (congrArg₂ (· + ·) (congrFun (u.2 l o) x) (congrFun (w.2 l o) x))⟩
  obtain ⟨q, small, hq⟩ :=
    theta.formInProof.pMembership_3 (P := P) (κ := κ) X.pNeEval (Even.mul_right (by decide) _)
    (mul_ne_zero (by decide) X.ne_zero) (fun q => ⟨ε q, (one q).le, Y.minpolyIdentity.ex q⟩)
    ⟨3⁻¹, by simp [map_ofNat, three], by simp [map_ofNat]⟩ (fun x hx => by
      obtain ⟨x, rfl⟩ := xIdentity_11 hx
      exact ⟨_, le x, (polynomialMvPolynomial x).symm⟩) (fun x hx => by
      obtain ⟨x, rfl⟩ := xIdentity_11 hx
      obtain ⟨y, y₁, y₂⟩ := (h.2 x).2
      obtain ⟨l, hl⟩ := submoduleIff_10.1 y₁
      refine ⟨l, _, ⟨Y.θ a₀ / Y.θ (x + y), by simp [y₂, pos.ne'], rfl⟩, ?_⟩
      rw [nNeValuation, ← hl, vEqZero_11, smul_comm, aIdentity_8 (by decide), ← explicitBoundsIdentity_7, polynomialMvPolynomial,
        ← map_mul, div_mul_div_cancel₀
        fun o => pos.ne' (by simpa [o] using y₂.symm), div_self h.1, map_one]) (fun i l => by
      have m₀ : 3 ^ i ≠ 0 := by positivity
      obtain ⟨x, hx⟩ :=
        xIdentity_11 (x := (k * 9) • nNeValuation ((3 ^ i) ^ 2) l) ⟨(3 ^ i) ^ 2,
        ((k * 9 : ℕ) : ℤ) • l,
        by positivity, by rw [smul_comm, nNeValuation, smul_inv_smul₀ (by
          positivity), explicitBoundsEq, Int.cast_natCast,
          Nat.cast_smul_eq_nsmul]⟩
      have o : X.map ((3 ^ i) ^ 2 • explicitBounds_6 x) = 0 := by
        rw [hx, smul_comm, nNeValuation, aIdentity_8 (by positivity), X.exponent]
      refine ⟨_, v₂ _, (value _ x x m₀ o (fix (i * 2) _ (by
        rw [pow_mul, ← map_nsmul, o]))).symm.trans (congrArg _ ?_)⟩
      simp only [vEqZero_11, hx, nNeValuation, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
      congr 1
      push_cast
      field_simp) (a := explicitBounds_6 ((16 * (9 * n)) • a')) (by
      obtain ⟨m, m₀, hm⟩ := mNeSubmodule ((16 * (9 * n)) • a')
      exact ⟨m, _, m₀, by
        rw [Nat.cast_smul_eq_nsmul, ← vEqZero_11,
          (submoduleIff_10.1 hm).choose_spec]⟩)
  rw [value _ a a' (by
    positivity) (UniformlyEncardCondition.valueEqZero_119 ha (pow_dvd_pow_of_dvd (dvd_mul_left n 9) 2)) move,
    e.injective.eq_iff, mul_left_comm, mul_smul, mul_smul 9] at hq
  have := (add q (-_)).trans_lt (max_lt small (by
    rw [map_neg, norm_neg]; exact v₂ (9 • (16 * n) • a)))
  rw [hq, ← sub_eq_add_neg, sub_sub_sub_cancel_left] at this
  rw [← div_lt_one pos, ← norm_div, ← map_div₀, one_mul, sub_div]
  simpa only [explicitBounds_24, mul_div_assoc] using this

theorem AlgebraicNumbersChartOpensComplex.ChartMvPolynomialChartAtSourceData.pIdentity_24 {F : AlgebraicNumbersChartOpensComplex A e g} {X : UniformlyEncardCondition g k _ _}
    (cover : F.ChartMvPolynomialChartAtSourceData X) {p : ℕ}
    [Fact p.Prime] {ι : AlgebraicClosureCarrier →+* PadicAlgCl p} (t : p ≠ 3)
    (h : ∀ γ : explicitBoundsDimCondition K, ExplicitBoundsDimConditionCondition ι 1 γ.1 → ∀ (j : ℕ) (P : AlgebraMapCarrier_2 A),
      3 ^ j • P = 0 → γ • P = P) {γ : explicitBoundsDimCondition K}
    (f : ExplicitBoundsDimConditionCondition ι 1 γ.1) {N : ℕ} {P : AlgebraMapCarrier_2 A} (n : ¬ p ∣ N) (o : N • P = 0) :
      γ • P = P := by
  obtain ⟨X, cover, nine⟩ := cover.aIdentity_110
  obtain ⟨ε, hε⟩ := CompletionCondition.existsXIdentity e
  obtain ⟨T, T₀, map⟩ := cover.1
  obtain ⟨M, _, Y, π, b, mvPowerSeriesPderiv, hπ⟩ :=
    IsAlgClosedValuationPrimesCondition.existsNumberField_5 (A := IsAlgClosedValuationPrimesCondition.grpProper A) (j := X.map) ⟨F.dim_eq, X.pNeEval,
    ⟨fun a z => addSubgroupIff_4.2
    (X.integral a z), _, X.ne_zero, fun l hl => (addSubgroupIff_4.1 hl).elim fun a q =>
      q ▸ X.exponent a⟩, _, F.parameter, F.exp,
      T, ⟨F.parameterExp.1, F.parameterExp.2, F.parameterExp.3, F.parameterExp.4⟩, T₀, map⟩ hε
  obtain ⟨m, m₀, hm⟩ := b.ker.2
  obtain ⟨a₀, -, bal⟩ := uNeIdeal (X := Y) (ι := ι) t fun τ f j y o => by
    obtain ⟨s, m, q, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd m₀ 3 (by decide)
    obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
    refine sub_eq_zero.1 (xEqZero_11 ((Nat.prime_three.coprime_iff_not_dvd.2 q).pow_left j)
      ?_ ?_)
    · rw [smul_sub, ← map_nsmul, o, map_zero, sub_zero]
    rw [smul_sub, ← map_nsmul, sub_eq_zero]
    refine b.overSpec τ (restrictImpl b.le τ) rfl (m • a) (m • a) (h (restrictImpl b.le τ) f (s + j) _
      ((π.map_nsmul _ _).symm.trans ?_))
    rw [pow_add, mul_smul, smul_comm _ m, ← mul_smul]
    exact hm _ ((QuotientAddGroup.eq_zero_iff (3 ^ j • a)).1 o)
  obtain ⟨σ, hσ⟩ := existsRingAut e γ.1
  let s : subgroupRingAut_2 (e '' K) := ⟨σ, by
    rintro _ ⟨z, hz, rfl⟩
    rw [hσ, γ.2 z hz]⟩
  have act := cover.actionIdentity_2 (σ := s) hσ
  have inj : Function.Injective (AdditiveOverSpecCarrier.toFunAdditive A (i := algebraMap K AlgebraicClosureCarrier) e rfl) :=
    injectiveInProof_10 (IsAlgClosedValuationPrimesCondition.grpProper A) e rfl
  refine pIdentity_10 (A := IsAlgClosedValuationPrimesCondition.grpProper A) (γ := γ) (mul_ne_zero m₀ (by
    decide : 16 ≠ 0)) (fun N P n o => ?_) N P n o
  have N₀ : N ≠ 0 := fun c => n (c ▸ dvd_zero _)
  obtain ⟨Q, rfl⟩ : ∃ Q, N • Q = P :=
    (explicitBoundsAbelianVariety K (IsAlgClosedValuationPrimesCondition.grpProper A) N N₀).1 P
  rw [← mul_smul] at o
  let δ : algebraicClosureInProof_2 K := γ
  have o' : (N * N) • δ • Q = 0 := by rw [smul_comm, o, smul_zero]
  obtain ⟨a', ha'⟩ := b.gEqInl _ (isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨_, by positivity, o'⟩)
  obtain ⟨a, rfl⟩ := b.gEqInl Q (isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨_, by positivity, o⟩)
  have := hm _ (neg_mem (bal.aEqAdd t n (b.ker.1 (show π _ = 0 by
    rw [← smul_sub, smul_smul, mul_left_comm, mul_smul, map_nsmul, map_nsmul, map_sub, smul_sub, o,
      ha', o', sub_zero,
      smul_zero])) (bal.normStrictBound_9 t mvPowerSeriesPderiv nine (σ := s) hσ f (fun i y z => by
        obtain ⟨R, rfl⟩ :=
          pIdentity_6 (A := IsAlgClosedValuationPrimesCondition.grpProper A)
          (isAlgebraicAlgebraicClosure explicitBoundsAbelianVariety) rfl (by
            positivity) z
        exact (act R).trans
          (congrArg _ (h γ f i R (inj ((map_nsmul _ _ _).trans (z.trans (map_zero _).symm))))))
      N₀ (a := a) (a' :=
        a') ((map_nsmul _ _ _).trans ((congrArg _ (hπ a).symm).trans
        (((AdditiveOverSpecCarrier_2.toFunAdditive (IsAlgClosedValuationPrimesCondition.grpProper A) e
        rfl).map_nsmul _ _).symm.trans (by rw [pow_two, o, map_zero]; rfl))))
      ((congrArg _ (hπ a).symm).trans ((act (π a)).trans ((congrArg _ ha'.symm).trans (hπ a')))))))
  change _ • (δ • _ - _) = 0
  rwa [neg_sub, ← smul_sub, mul_smul, ← mul_smul m, map_nsmul, map_nsmul, map_sub, ha', smul_sub N,
    ← smul_comm δ] at this

end ExplicitAbelianVarieties

end

section

open ExplicitBounds.AbelianVarietyImpl ExplicitBounds.DimCondition ExplicitBounds.RingAutContinuousTheory ExplicitBounds.GroundNumberFieldCondition ExplicitBounds.ThetaFunctions
namespace ExplicitAbelianVarieties

private theorem dEqZero_13 {G : Type} [AddCommGroup G] (U : AddMonoid.End G) {c : ℕ}
    (h : ¬ 3 ∣ c) {D : G}
    (q : c • D + 3 • U D = 0) (j : ℕ) (z : 3 ^ j • D = 0) : D = 0 := by
  induction j with
  | zero => simpa using z
  | succ j r =>
    refine r (xEqZero_11 ((Nat.prime_three.coprime_iff_not_dvd.2 h)) ?_ ?_)
    · rw [smul_smul, ← pow_succ', z]
    · rw [smul_comm, eq_neg_of_add_eq_zero_left q, smul_neg, smul_smul, ← pow_succ, ← map_nsmul, z,
        map_zero,
        neg_zero]

private theorem valueEqZero_752 {G : Type} [AddCommGroup G] (div : ∀ P : G, ∃ Q,
    3 • Q = P) {k : ℕ}
    (k₀ : k ≠ 0) (S : AddMonoid.End G)
    (h : ∀ (j : ℕ) (P : G), 3 ^ j • P = 0 → ((1 + 3 • S) ^ k : AddMonoid.End G) P = P) (j : ℕ)
      (P : G)
    (o : 3 ^ j • P = 0) : (3 • S) P = 0 := by
  have z : 3 ^ j • (3 • S) P = 0 := by rw [← map_nsmul, o, map_zero]
  induction k using Nat.strong_induction_on generalizing S j P with | _ k ih => ?_
  by_cases d : 3 ∣ k
  · obtain ⟨k, rfl⟩ := d
    have e : (1 + 3 • S) ^ 3 = 1 + 3 • ((1 + 3 • (S + S * S)) * (3 • S)) := by noncomm_ring
    obtain ⟨Q, rfl⟩ := div P
    have o' : 3 ^ (j + 1) • Q = 0 := by rw [pow_succ, mul_smul, o]
    have q := ih k (by omega) (by omega) _ (fun j P o => by
      rw [← e, ← pow_mul]; exact h j P o) (j + 1) Q o'
      (by rw [← map_nsmul, o', map_zero])
    refine dEqZero_13 (S + S * S) (c := 1) (by norm_num) ?_ j z
    rw [map_nsmul, map_nsmul, smul_comm 1, smul_comm 3 3, ← smul_add, one_smul]
    exact q
  obtain ⟨U, hU⟩ : ∃ U : AddMonoid.End G, (1 + 3 • S) ^ k = 1 + (k • 1 + 3 • U) * (3 • S) := by
    clear ih h d k₀
    induction k with
    | zero => exact ⟨0, by simp⟩
    | succ k r =>
      obtain ⟨U, hU⟩ := r
      refine ⟨U + S * (k • 1 + 3 • U), ?_⟩
      rw [pow_succ', hU, succ_nsmul 1 k]
      generalize (k • 1 : AddMonoid.End G) = T
      noncomm_ring
  refine dEqZero_13 U d ?_ j z
  have q := h j P o
  rw [hU] at q
  exact add_eq_left.1 q

theorem pIdentity_29 {G : Type} [AddCommGroup G] (div : ∀ n : ℕ, n ≠ 0 → ∀ P : G, ∃ Q,
    n • Q = P)
    (f : AddMonoid.End G) (three : ∀ P, 3 • P = 0 → f P = P) {k : ℕ} (k₀ : k ≠ 0)
    (h : ∀ (j : ℕ) P, 3 ^ j • P = 0 → (f ^ k) P = P) (j : ℕ) (P : G) (o : 3 ^ j • P = 0) :
      f P = P := by
  obtain ⟨S, rfl⟩ : ∃ S : AddMonoid.End G, f = 1 + 3 • S := by
    choose q hq using div 3 three_ne_zero
    refine ⟨AddMonoidHom.mk' (fun P => f (q P) - q P) fun a b => ?_, AddMonoidHom.ext fun P => ?_⟩
    · have := three (q (a + b) - (q a + q b)) (by rw [smul_sub, smul_add, hq, hq, hq, sub_self])
      rw [map_sub, map_add] at this
      rw [sub_add_sub_comm]
      exact sub_eq_sub_iff_sub_eq_sub.1 this
    · change f P = P + 3 • (f (q P) - q P)
      rw [smul_sub, ← map_nsmul, hq, add_sub_cancel]
  exact add_eq_left.2 (valueEqZero_752 (div 3 three_ne_zero) k₀ S h j P o)

section Model
open Matrix Module

theorem ToLexCondition.existsMaxNe {g p : ℕ} [Fact p.Prime] {ι : algebraicClosureInProof →+* PadicAlgCl p}
    {e : algebraicClosureInProof →+* ℂ} {c c' : ℂ}
    {y y' : FactorialCarrier (Fin g) 9 → algebraicClosureInProof} (z : c ≠ 0) (h : ∀ a, c * e (y a) = c' * e (y' a))
      (r : ToLexCondition ι y) :
    ToLexCondition ι y' := by
  intro a b
  obtain ⟨a₀, ha⟩ := Finite.exists_max fun a => ‖ι (y a)‖
  obtain ⟨b', t, q, ne, le⟩ := r a₀ b
  obtain ⟨ne', le'⟩ := normDistinct ι z h ⟨ne, fun a => (ha a).trans le⟩
  exact ⟨b', t, q, ne', le' a⟩

variable {K M : intermediateFieldAlgebraicClosure_2} [NumberField K] [NumberField M] {A : IrredInlCondition K}
    {e : algebraicClosureInProof →+* ℂ} {ε : ℚ → algebraicClosureInProof}
  {g p : ℕ} {X : AddMonoidEndSubmoduleAltData M e ε (Fin g)} {π : ExplicitBoundsCarrier (Fin g) →+ AlgebraMapCarrier A}
    [Fact p.Prime] {ι : algebraicClosureInProof →+* PadicAlgCl p}

omit [NumberField K] in
theorem iffPrimeOut_2 (b : IsAlgClosedValuationPrimesCondition.KerSubmoduleIsOfFinAddOrderData A X π) (t : p ≠ 3)
    (all : (∀ γ : algebraicClosureInProof_2 K, ExplicitBoundsCondition_4 ι 1 γ.1 → ∀ (j : ℕ) (P : AlgebraMapCarrier A),
      3 ^ j • P = 0 → γ • P = P) →
      ∀ γ : algebraicClosureInProof_2 K, ExplicitBoundsCondition_4 ι 1 γ.1 → ∀ (N : ℕ) (P : AlgebraMapCarrier A), ¬ p ∣ N →
        N • P = 0 → γ • P = P) :
    (∀ γ : algebraicClosureInProof_2 K, ExplicitBoundsCondition_4 ι 1 γ.1 → ∀ (N : ℕ) (P : AlgebraMapCarrier A), ¬ p ∣ N →
      N • P = 0 → γ • P = P) ↔
      (∀ γ : algebraicClosureInProof_2 K, ExplicitBoundsCondition_4 ι 1 γ.1 → ∀ P : AlgebraMapCarrier A, 3 • P = 0 →
        γ • P = P) ∧ ∃ a₀, SubmoduleCondition_3 ι X.θ a₀ := by
  have pp : p.Prime := Fact.out
  have odd (j : ℕ) : ¬ p ∣ 3 ^ j := fun d =>
    t ((Nat.prime_dvd_prime_iff_eq pp Nat.prime_three).1 (pp.dvd_of_dvd_pow d))
  obtain ⟨m, m₀, hm⟩ := b.ker.2
  refine ⟨fun h => ⟨fun γ f P => h γ f _ P (odd 1),
    (uNeIdeal t fun τ f j y o => ?_).imp fun _ k => k.2⟩, fun ⟨three, a₀, u⟩ =>
      all fun γ f => ?_⟩
  · obtain ⟨s, m, q, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd m₀ p pp.ne_one
    obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
    refine sub_eq_zero.1 (xEqZero_11 ((pp.coprime_iff_not_dvd.2 (odd j)).pow_left s) ?_ ?_)
    · rw [smul_sub, ← map_nsmul, sub_eq_zero]
      refine b.overSpec τ (restrictImpl b.le τ) rfl (p ^ s • a) (p ^ s • a)
        (h (restrictImpl b.le τ) f (m * 3 ^ j) _ (fun r => (pp.dvd_mul.1 r).elim q (odd j)) ?_)
      rw [← map_nsmul, smul_comm, mul_smul, ← mul_smul]
      exact hm _ ((QuotientAddGroup.eq_zero_iff (3 ^ j • a)).1 o)
    · rw [smul_sub, ← map_nsmul, o, map_zero, sub_zero]
  classical
  obtain ⟨S, hS⟩ := X.avImpl.cont 162 (by norm_num)
  let β := finBasis ℚ M
  obtain ⟨k, k₀, hk⟩ := powEqZ γ.1 (S ∪ Finset.univ.image fun i => (β i : algebraicClosureInProof))
  have mem : ∀ z ∈ M, (γ ^ k).1 z = z :=
    fun z hz => LinearMap.congr_fun (β.ext (f₁ := ((γ ^ k).1.toRingHom.toRatAlgHom.comp
    M.val).toLinearMap) (f₂ := M.val.toLinearMap) fun i => hk _ (by simp)) ⟨z, hz⟩
  have f' : ExplicitBoundsCondition_4 ι 1 (γ ^ k).1 := by
    simpa only [one_pow] using CompletionCondition.succInProof_5 f k
  refine pIdentity_29 (fun n z => (explicitBoundsAbelianVariety K A n z).1)
    (DistribMulAction.toAddMonoidEnd _ _ γ)
    (three γ f) k₀ fun j P o => ?_
  rw [← map_pow]
  refine pIdentity_10 m₀ (fun N P n o => ?_) _ P (odd j) o
  have N₀ : 0 < N := Nat.pos_of_ne_zero fun c => n (c ▸ dvd_zero _)
  obtain ⟨a', ha'⟩ :=
    b.gEqInl (γ ^ k • P) (isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨N, N₀, by
      rw [smul_comm, o, smul_zero]⟩)
  obtain ⟨a, rfl⟩ := b.gEqInl P (isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨N, N₀, o⟩)
  rw [← ha', ← map_sub, ← map_nsmul]
  exact hm _ (QuotientAddGroup.eq_iff_sub_mem.1
    ((b.overSpec ⟨_, mem⟩ (γ ^ k) rfl a a' ha'.symm).symm.trans
    (u.quotientAddGroupMkSurjective t (τ := ⟨_, mem⟩) f' (hS ⟨_, mem⟩ fun z hz => hk z (by simp [hz])) n a
      ((QuotientAddGroup.eq_zero_iff (N • a)).2 (b.ker.1 ((map_nsmul π N a).trans o))))))

end Model

variable {K : intermediateFieldInProof_5} [NumberField K] {A : OverSpecGrpData K} {e : AlgebraicClosureCarrier →+* ℂ} {g k : ℕ}

theorem AlgebraicNumbersChartOpensComplex.pIdentity_21 (F : AlgebraicNumbersChartOpensComplex A e g) {Ω} {y : FactorialCarrier (Fin g) 9 →
    AlgebraicClosureCarrier} (k₀ : k ≠ 0)
    (cover : ValuationSubringRegularOnCondition F.exp.ker Ω k) (rep : IdealSpanCondition e y (intermediateFieldInProof_3 9 Ω)) (mvPolynomialDistinct : TableCondition A)
      {w : heightOneSpectrum_2 K}
    (t : ¬ AsIdealCondition w 3) : RangePointsCondition A w ↔ ∀ E : CharZeroIsAlgClosedCondition_7 w, ToLexCondition E.e y ∧
      ∀ s : explicitBoundsDimCondition K, ExplicitBoundsDimConditionCondition E.e 1 s.1 →
      ∀ P : AlgebraMapCarrier_2 A, 3 • P = 0 → s • P = P := by
  obtain ⟨s, N, N₀, low, up⟩ := cover
  obtain ⟨κ, infinitePlaceInProof, hy⟩ := rep
  obtain ⟨_, Y, hY⟩ := mvPolynomialDistinct e g F
  obtain ⟨ε, hε⟩ := CompletionCondition.existsXIdentity e
  obtain ⟨P, hP⟩ := s.existsToFunMapAdd
  let j : FinInProof (Fin g) →+ IsAlgClosedValuationPrimesCondition.algebraMapAlgebraicClosure (IsAlgClosedValuationPrimesCondition.grpProper A) e :=
    (F.exp.comp N.mulVecLin.toAddMonoidHom).comp P.toLinearEquiv.toAddMonoidHom
  have hj (a) : j a = F.exp (N.mulVec (explicitBounds_3 Ω a)) := by rw [← hP]; rfl
  obtain ⟨M, _, X, π, b, rfl, -⟩ :=
    IsAlgClosedValuationPrimesCondition.existsNumberField_5 (A := IsAlgClosedValuationPrimesCondition.grpProper A) (j := j) ⟨F.dim_eq, s,
      ⟨fun a z => by
      obtain ⟨l, q⟩ := low _ ((hj a).symm.trans z)
      exact addSubgroupIff_4.2 ⟨_, P.injective (by
        rw [hP]; exact q.symm.trans (IsAlgClosedValuationPrimesCondition.inlEqFromCols_2 _
          l).symm)⟩, k, k₀, fun l hl => by
      obtain ⟨a, rfl⟩ := addSubgroupIff_4.1 hl
      rw [map_nsmul, hj]
      exact (F.exp.map_nsmul _ _).symm.trans (up _ ⟨Sum.elim a.1 a.2,
        (IsAlgClosedValuationPrimesCondition.inlEqFromCols_2 _ _).symm⟩)⟩,
    _, F.parameter, F.exp, N, ⟨F.parameterExp.1, F.parameterExp.2, F.parameterExp.3, F.parameterExp.4⟩, N₀, hj⟩ hε
  have point (c : FactorialCarrier (Fin g) 9) :
    explicitBounds_6 (explicitBounds_9 c) = explicitBounds_4 c := by
      ext <;> simp [explicitBounds_4, explicitBounds_6, explicitBounds_9]
  have value (c) : κ * e (y c) = X.c * e (X.θ (explicitBounds_9 c)) :=
    (congrFun hy c).symm.trans (point c ▸ X.minpolyIdentity.polynomialMvPolynomial (explicitBounds_9 c) :)
  have c₀ : X.c ≠ 0 := (algebraicClosureNeZero X.minpolyIdentity 0).elim fun _ => left_ne_zero_of_mul
  have natDegreeBound (E : CharZeroIsAlgClosedCondition_7 w) (m : ℕ) : AsIdealCondition w m ↔ E.p ∣ m :=
    (SubalgebraValuationCondition.iffAboveAlgebraicClosure ⟨E.p, E.e, E.above⟩ _).trans Int.natCast_dvd_natCast
  have ne (E : CharZeroIsAlgClosedCondition_7 w) : E.p ≠ 3 := fun q => t ((natDegreeBound E 3).2 q.dvd)
  have key (E : CharZeroIsAlgClosedCondition_7 w) := iffPrimeOut_2 (ι := E.e) b (ne E) fun h γ f N P n o =>
    hY.pIdentity_24 (ne E) h f n o
  refine ⟨fun h E => ?_, fun h γ ⟨E, f⟩ m R o => (key E).2 ⟨(h E).2, (iffMatrixSubmodule (ne E)).2
    ((h E).1.existsMaxNe infinitePlaceInProof value)⟩ γ f m R fun d => o ((natDegreeBound E m).2 d)⟩
  obtain ⟨three, valuationDistinct_8⟩ := (key E).1 fun γ f m R o => h γ ⟨E, f⟩ m R fun d => o ((natDegreeBound E m).1 d)
  exact ⟨((iffMatrixSubmodule (ne E)).1 valuationDistinct_8).existsMaxNe c₀ fun a => (value a).symm, three⟩

end ExplicitAbelianVarieties

end
