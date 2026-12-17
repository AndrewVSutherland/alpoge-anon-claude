import P.PureShimuraBounds.CongruenceSpans.MulPosThreePos
import P.PureShimuraVarieties.GaloisActionOnPoints.TransitionMap2

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace PureShimura.MBImpl
open PureShimura.AdelicGaloisAction hiding k
open Matrix PureShimura.L PureShimura.AdelicGaloisAction.ShimuraDatumOperations PureShimura.GradedRingModels PureShimura.GradedRingModels.subgroupInProof PureShimura.GradedRingModels.subgroupInProof.AlgebraicNumbersMatrixIntermediate PureShimura.distLeAdd.T PureShimura.IntegralExpansions
open PureShimura.matrixInProof_3 (DenEqvCondition algebraicIndependentEqZero ActValidCondition valuationSubringInProof MvPolynomialIsHomogeneousCondition_4 HasDerivAtCondition submoduleAddSubmonoid lamInProof IntermediateFieldIsAlgebraic)
variable {T : subgroupInProof} {D D' E : Dt} {o : SubgroupMatRangeMatData T D} {m m' : T.AlgebraicNumbersMatrixIntermediate} {x x' : T.X} {g : T.G} {V : ValuationSubring ℂ} {A A' : Subgroup T.G} {d M p : ℕ}

theorem expSym_41 (a : m.Pt V x) {t : ℂˣ} (u : V.valuation (t.1 - 1) < 1) : m.expSym V A (t • x) x := ⟨a.mvPolynomialIdentity (valuationEqOne_15 V u), a, fun f b => by
  have k : ∀ j : ℕ, V.valuation (t.1 ^ j - 1) < 1 := fun j => by
    induction j with
    | zero => simp
    | succ j i => rw [pow_succ]; exact valuationLtOne_98 V i u
  have e := gamIdentity_3 f x 1
  rw [one_smul] at e
  rw [← e, ← gamIdentity_3, Polynomial.eval₂_eq_sum_range, Polynomial.eval₂_eq_sum_range, ← Finset.sum_sub_distrib]
  refine Valuation.map_sum_lt _ one_ne_zero fun j _ => ?_
  rw [← mul_sub, map_mul, Units.val_one, one_pow]
  exact mul_lt_one_of_nonneg_of_lt_one_right ((V.valuation_le_one_iff _).2 (vMembership_2 a.1 (gamMembership b j))) zero_le (k j)⟩
theorem addIdentity_85 (le : A ≤ m.Γ) (a : g ∈ m.Γ) {s s' : ℂˣ} (c : m.expSym V A (s • g • x) (s' • x)) : m.expSym V A (g • s' • x) (s' • x) := by
  rw [show s • g • x = (s * s'⁻¹) • g • s' • x by rw [T.mvPolynomialNeAeval, mul_smul, inv_smul_smul]] at c
  obtain ⟨_, k, u⟩ := (supportIff.1 c.2.1).2
  obtain ⟨i, r⟩ := valueEqZero_7 k
  have e := c.2.2 _ (m.topBound le (m.lamMembership V i))
  rw [renameEqAeval (s * s'⁻¹), mulIdentity_171 a, ← sub_one_mul, map_mul, u i r, mul_one] at e
  exact ⟨c.2.1.smul a, c.2.1, fun f b => by
    simpa only [sub_sub_sub_cancel_left] using Valuation.map_sub_lt _ (c.2.2 f b) ((expSym_41 (c.2.1.smul a) e).2.2 f b)⟩
theorem expSym_21 (i : m.subsemiringDep V m' g) (cjImpl : ∀ a ∈ A, g * a * g⁻¹ ∈ A') (c : m.expSym V A x x') : m'.expSym V A' (g • x) (g • x') :=
  ⟨(i.2 x).2 c.1, (i.2 x').2 c.2.1, fun f b => by
    have := c.2.2 (T.ρ g⁻¹ f) (m.valuationBound_12.2 ⟨fun a r => by
      rw [← mulIdentity_26, show a * g⁻¹ = g⁻¹ * (g * a * g⁻¹) by group, mulIdentity_26, (m'.valuationBound_12.1 b).1 _ (cjImpl a r)], (m.valuationBound_12.1 ((i.1 _).1 (by
        rw [fIdentity_3]; exact m'.valuationBound_12.2 ⟨fun t r => by simp [Subgroup.mem_bot.1 r], (m'.valuationBound_12.1 b).2⟩))).2⟩)
    rwa [smulInvSmulMulIdentityEq, smulInvSmulMulIdentityEq, inv_inv] at this⟩
theorem subMembershipAddIff {α : PrimrecConstCondition D'.n D.n ℚ} {γ : memPts D.n} (h : DenEqvCondition D D' d α) (a : γ ∈ D.subMembership (M * d ^ 2)) :
    ∃ γ' ∈ D'.subMembership M, α * isAlgebraicIff γ.1 = isAlgebraicIff γ'.1 * α := by
  obtain ⟨β, k, k1Impl, k2Impl⟩ := mulIdentity_101 h
  obtain ⟨A, eA⟩ := existsMulIdentityExistsImp h
  obtain ⟨B, eB⟩ := existsMulIdentityExistsImp k
  choose Z hZImpl using zModEqOne a
  have e0 : isAlgebraicIff γ.1 = 1 + ((M : ℚ) * d ^ 2) • isAlgebraicIff (of Z) := Matrix.ext fun i j => by
    have := congrArg (Int.cast : ℤ → ℚ) (hZImpl i j)
    by_cases c : i = j <;> simp [c, one_apply] at this ⊢ <;> linear_combination this
  have e : isAlgebraicIff (1 + (M : ℤ) • (A * (of Z * B))) = α * (isAlgebraicIff γ.1 * β) := by
    rw [addIdentity_75, oneIdentity_124, matrixCastMulEq_5, Int.cast_natCast, mulIdentity_7, mulIdentity_7, eA, eB, e0]
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, k2Impl, Matrix.smul_mul, Matrix.mul_smul, smul_smul, pow_two]
  obtain ⟨γ', b, c⟩ := ratLog (M := M) (e ▸ subsemiringDep_5 (mulApplyOfRealAdd (mulApplyOfRealAdd k (existsRatLogSubsemiringDep a).choose_spec).choose_spec h).choose_spec)
    fun i j => by rw [add_sub_cancel_left]; exact Dvd.intro _ rfl
  exact ⟨γ', b, by rw [c, e, Matrix.mul_assoc, Matrix.mul_assoc, k1Impl, Matrix.mul_one]⟩
theorem mulMembership_31 {α : PrimrecConstCondition D'.n D.n ℚ} {β : PrimrecConstCondition E.n D.n ℚ} {δ : PrimrecConstCondition E.n D'.n ℚ} (h : β * o.mat g = δ * α) (k : DenEqvCondition D' E d δ)
    (l : MatrixZModCondition o α (M * d ^ 2) A) (l' : MatrixZModCondition o β M A') : ∀ a ∈ A, g * a * g⁻¹ ∈ A' := fun a r => by
  obtain ⟨γ, b, e⟩ := (l a).1 r
  obtain ⟨γ', b', e'⟩ := subMembershipAddIff k b
  refine (l' _).2 ⟨γ', b', ?_⟩
  rw [map_mul, map_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, h, Matrix.mul_assoc δ, e, ← Matrix.mul_assoc δ, e', Matrix.mul_assoc _ δ,
    ← h, Matrix.mul_assoc, Matrix.mul_assoc, ← map_mul, mul_inv_cancel, map_one, Matrix.mul_one]
theorem valuationDistinct_9 (c2 : F.C2Impl) : SubMembershipArithmeticAction_3 := fun _ _ a _ b => GaloisActionOnPoints.IsPreconnectedConnectedComponentInTheory.vEqAlgebraicIndependent c2 a b

theorem szpiro : MatCondition := by
  classical
  intro auImpl lieClosure natDegreeEqQ detMatrix sg fr ta bv h2 colIdentity b2Impl finsuppAntidiagIffDegree injectiveIdentity valuationEqOne_8 dl S D D'
  have valuationLePow : ∀ D D' : Dt, PrimeValuationSubringCondition fun p V => ∀ h d α y, DenEqvCondition D D' d α → AlgImpl (S.C D) y → MvPolynomialIsHomogeneousCondition_4 (p := p) ⟨V, h⟩ (S.C D) y →
      MvPolynomialIsHomogeneousCondition_4 (p := p) ⟨V, h⟩ (S.C D') (algebraicIndependentEqZero α y) := fun D D' => by
    obtain ⟨Q, q, k⟩ := dl D' (S.C D')
    refine impOnePos (maxGt_3 (valuationEqOne_8 D (S.C D)) (maxGt_3 k (primeFactorsCardMem D.n q))) fun p V _ _ ⟨a, b, c⟩ h d α y e al it => ?_
    obtain ⟨s, u⟩ := a h y al it
    have p3Impl := Nat.mul_pos three_pos (pow_pos e.1 2)
    refine b h (insert ((S.C D').ζ 3) (s ∪ topEqLam (S.C D) (3 * d ^ 2) y)) _ (subfieldInProof_23 auImpl finsuppAntidiagIffDegree e q (Finset.mem_insert_self _ _)
      (matrixBound_15 (fun a t => by simp [t]) (u Q c)) fun σ w f n _ => ?_)
    obtain ⟨w', n', c'⟩ := existsExpSym_3 auImpl p3Impl (Dvd.intro _ rfl) al fun a t => f a (by simp [t])
    exact expSym_2 (finsuppEqS natDegreeEqQ n' n p3Impl) c'
  have lv : ∀ {T D D' o α C m}, (∃ d, DenEqvCondition D D' d α) → Is (T := T) (D := D) (D' := D') o α C 3 m → ∀ {p} (v : valuationSubringInProof p) {N}, TwoFamGenSymData m v.V p →
      N ∈ ActValidCondition D'.n p → 3 ∣ N → ∃ A, MatrixZModCondition o α N A ∧ m.subringInProof A ∧ m.Et v.V A ∧ ∀ x x', submoduleAddSubmonoid v C N 0 (mvPolynomialEqAeval o α x) (mvPolynomialEqAeval o α x') ↔
        ∃ s s' : ℂˣ, m.expSym v.V A (s • x) (s' • x') := fun h is p v N valuationLtOne al t =>
    let ⟨A, a, b, c⟩ := (colIdentity _ _ _ _ _ _ _ h is).2.2.2.2 N al.1 t
    have e := ta _ _ _ _ valuationLtOne A b (c p valuationLtOne.1 al)
    ⟨A, a, b, e, b2Impl _ _ _ _ _ _ _ h is p v N A valuationLtOne al.1 t a e⟩
  have t1 : PrimeValuationSubringCondition fun p V => ∀ h, ∀ M ∈ ActValidCondition D.n p, lamInProof (p := p) ⟨V, h⟩ (S.C D) (3 * M) 0 := by
    obtain ⟨T, o, m, is⟩ := towerImpl detMatrix (S.C D)
    obtain ⟨c1, -, c3Impl, -⟩ := colIdentity T D D o 1 _ m (hk1Impl D) is
    refine impOnePos (maxGt_3 (sg T m o.can.1) (primeFactorsCardMem D.n three_pos)) fun p V _ _ ⟨valuationLtOne, a3⟩ h M al y y' sp => ?_
    obtain ⟨x, rfl, -⟩ := c1 y sp.choose_spec.1.1
    obtain ⟨x', rfl, -⟩ := c1 y' sp.choose_spec.2.1.1
    obtain ⟨A₀, l₀, -, -, k₀⟩ := lv (hk1Impl D) is ⟨V, h⟩ valuationLtOne a3 dvd_rfl
    obtain rfl : A₀ = m.Γ := Subgroup.ext fun g => (l₀ g).trans (is.subMembership g).symm
    obtain ⟨A, l, n, etaleLam, k⟩ := lv (hk1Impl D) is ⟨V, h⟩ valuationLtOne (subringCard_2 a3 al) (Dvd.intro _ rfl)
    refine ⟨?_, fun γ a sp => ⟨?_, fun z i _ j => ⟨∑ r, matrixInProof_3.idealEqFinrank (isAlgebraicIff γ.1 - 1) j r * z r, sum_mem fun r _ => mul_mem ?_ (i r), by
      rw [pow_zero, one_mul]; rfl⟩⟩⟩
    · obtain ⟨s, s', c⟩ := (k₀ x x').1 sp
      obtain ⟨g, a, c⟩ := (fr T m V p valuationLtOne A).2 n _ _ c
      obtain ⟨γ, b, e⟩ := (is.subMembership g).1 a
      exact ⟨γ, b, vMembership_4 e x ▸ (k _ _).2 ⟨s, s', T.mvPolynomialNeAeval g s x ▸ c⟩⟩
    · obtain ⟨g, e⟩ := c3Impl _ _ (existsRatLogSubsemiringDep a).choose_spec
      have b := (is.subMembership g).2 ⟨γ, a, e⟩
      obtain ⟨s, s', c⟩ := (k (g • x) x).1 ((vMembership_4 e x).symm ▸ sp)
      exact matSubMembership l e ((fr T m V p valuationLtOne A).1 n.op n.le etaleLam g b _ (addIdentity_85 n.le b c))
    · by_cases c : j = r <;> simp [c, one_apply, sub_mem]
  have t2 : PrimeValuationSubringCondition fun p V => ∀ h, ∀ y ∈ D.X, D.sd y = 0 → MvPolynomialIsHomogeneousCondition_4 (p := p) ⟨V, h⟩ (S.C D) y := by
    obtain ⟨Q, q, k⟩ := dl D (S.C D)
    exact impOnePos (maxGt_3 k (primeFactorsCardMem D.n q)) fun p V hp _ ⟨a, b⟩ h y i z =>
      let ⟨s, u⟩ := injectiveIdentity D (S.C D) y p ⟨V, h⟩ (((lieClosure D).2.1 y i).2 z) hp; a h s y (u Q b)
  have t3Impl : PrimeValuationSubringCondition fun p V => ∀ h d α, DenEqvCondition D D' d α → (∀ y, MvPolynomialIsHomogeneousCondition_4 (p := p) ⟨V, h⟩ (S.C D) y → MvPolynomialIsHomogeneousCondition_4 (p := p) ⟨V, h⟩ (S.C D') (algebraicIndependentEqZero α y)) ∧
      ∀ M ∈ ActValidCondition D.n p, d ∈ ActValidCondition D.n p → ∀ y y', submoduleAddSubmonoid (p := p) ⟨V, h⟩ (S.C D) (3 * M * d ^ 2) 0 y y' →
        submoduleAddSubmonoid (p := p) ⟨V, h⟩ (S.C D') (3 * M) 0 (algebraicIndependentEqZero α y) (algebraicIndependentEqZero α y') := by
    by_cases ex : ∃ α d, DenEqvCondition D D' d α
    swap
    · exact onePosMulPos fun _ _ _ d α k => absurd ⟨α, d, k⟩ ex
    obtain ⟨α₀, h₀⟩ := ex
    let P : Fin 2 → Σ E : Dt, PrimrecConstCondition E.n D.n ℚ := ![⟨D, 1⟩, ⟨D', α₀⟩]
    obtain ⟨T, o, k⟩ := detMatrix D 2 (fun i => (P i).1) (fun i => S.C _) (fun i => (P i).2) (fun _ => 3) two_pos
      (Fin.forall_fin_two.2 ⟨⟨hk1Impl D, three_pos, dvd_rfl⟩, h₀, three_pos, dvd_rfl⟩)
    obtain ⟨m, is⟩ : ∃ m, Is o 1 (S.C D) 3 m := k 0
    obtain ⟨m', is'⟩ : ∃ m, Is o α₀ (S.C D') 3 m := k 1
    clear k P
    obtain ⟨c1, c2, -⟩ := colIdentity T D D o 1 _ m (hk1Impl D) is
    obtain ⟨-, hAddEqBy, -⟩ := colIdentity T D D' o α₀ _ m' h₀ is'
    refine impOnePos (maxGt_3 (maxGt_3 (sg T m o.can.1) (sg T m' o.can.1)) (maxGt_3 (maxGt_3 (valuationLePow D D') (valuationLePow D' D)) (primeFactorsCardMem D.n three_pos)))
      fun p V _ _ ⟨⟨valuationLtOne, relativeInequalityAtValuation⟩, ⟨f, f'⟩, a3⟩ h d α k => ?_
    obtain ⟨β₀, k₀, -, j₀⟩ := mulIdentity_101 h₀.choose_spec
    obtain ⟨β, k', j, -⟩ := mulIdentity_101 k
    obtain ⟨g, e⟩ := (o.inj.2 _).2 (mulApplyOfRealAdd k k₀)
    have e1 : α₀ * o.mat g = α * (1 : FlipCondition D.n ℚ) := by rw [e, ← Matrix.mul_assoc, j₀, Matrix.one_mul, Matrix.mul_one]
    have e2 : (1 : FlipCondition D.n ℚ) * o.mat g⁻¹ = β * α₀ := by
      rw [← j, ← Matrix.mul_one α, ← e1, Matrix.mul_assoc, Matrix.mul_assoc, ← map_mul, mul_inv_cancel, map_one, Matrix.mul_one]
    have w := (bv T m m' V p g valuationLtOne fun x r a => ((hAddEqBy _).2.2.2 p ⟨V, h⟩).2 ((eqvMulIdentityEq e1 x).symm ▸ f h d α _ k ((c2 x).2.1 r)
      (((c2 x).2.2.2 p ⟨V, h⟩).1 ⟨1, (one_smul ℂˣ x).symm ▸ a⟩))).1
    have w' := (bv T m' m V p g⁻¹ relativeInequalityAtValuation fun x r a => ((c2 _).2.2.2 p ⟨V, h⟩).2 ((eqvMulIdentityEq e2 x).symm ▸ f' h d β _ k' ((hAddEqBy x).2.1 r)
      (((hAddEqBy x).2.2.2 p ⟨V, h⟩).1 ⟨1, (one_smul ℂˣ x).symm ▸ a⟩))).1
    have q : ∀ x, (∃ s : ℂˣ, m.Pt V (s • x)) ↔ ∃ s : ℂˣ, m'.Pt V (s • g • x) := fun x =>
      ⟨fun ⟨s, a⟩ => let ⟨t, b⟩ := w _ a; ⟨t * s, by rwa [mul_smul, ← T.mvPolynomialNeAeval g s]⟩,
        fun ⟨s, a⟩ => let ⟨t, b⟩ := w' _ a; ⟨t * s, by rwa [T.mvPolynomialNeAeval, inv_smul_smul, ← mul_smul] at b⟩⟩
    refine ⟨fun y it => ?_, fun M al ad y y' sp => ?_⟩
    · obtain ⟨x, rfl, -⟩ := c1 y it.choose_spec.1
      exact eqvMulIdentityEq e1 x ▸ ((hAddEqBy _).2.2.2 p ⟨V, h⟩).1 ((q x).1 (((c2 x).2.2.2 p ⟨V, h⟩).2 it))
    obtain ⟨x, rfl, -⟩ := c1 y sp.choose_spec.1.1
    obtain ⟨x', rfl, -⟩ := c1 y' sp.choose_spec.2.1.1
    have n := (subsemiringDep_5 k).2.1
    obtain ⟨A, l, n1, etaleLam, i1Impl⟩ := lv (hk1Impl D) is ⟨V, h⟩ valuationLtOne (subringCard_2 (subringCard_2 a3 al) (powMembership_2 ad 2)) ((Dvd.intro _ rfl).mul_right _)
    obtain ⟨A', l', n2Impl, -, i2Impl⟩ := lv h₀ is' ⟨V, h⟩ relativeInequalityAtValuation (n ▸ subringCard_2 a3 al) (Dvd.intro _ rfl)
    obtain ⟨B, l'', toNNRealSubmodule, et', -⟩ := lv h₀ is' ⟨V, h⟩ relativeInequalityAtValuation (n ▸ subringCard_2 a3 (powMembership_2 ad 2)) (Dvd.intro _ rfl)
    obtain ⟨s, s', c⟩ := (i1Impl x x').1 sp
    rw [← eqvMulIdentityEq e1, ← eqvMulIdentityEq e1]
    refine (i2Impl _ _).2 ⟨s, s', ?_⟩
    rw [← T.mvPolynomialNeAeval, ← T.mvPolynomialNeAeval]
    exact expSym_21 (h2 T m m' V p g A B o.can.1 valuationLtOne relativeInequalityAtValuation n1.le toNNRealSubmodule.le etaleLam et' (fun a r => n2Impl.le (mulMembership_31 e1 k l l' a r))
      (by simpa only [inv_inv] using mulMembership_31 e2 k' l'' is.subMembership) q) (mulMembership_31 e1 k l l') c
  obtain ⟨N, a, b⟩ := maxGt_3 t1 (maxGt_3 t2 t3Impl)
  refine ⟨N, a, fun p hp n v => ?_⟩
  obtain ⟨b1Impl, b2Impl, b3Impl⟩ := b p hp n v.V v.lt
  exact ⟨fun M al => ⟨b1Impl v.lt M al, fun d ad α y y' k => (b3Impl v.lt d α k).2 M al ad y y'⟩, fun d α y k => (b3Impl v.lt d α k).1 y, b2Impl v.lt⟩

end PureShimura.MBImpl
