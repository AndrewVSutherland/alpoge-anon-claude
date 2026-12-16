import P.IntegralShimuraModels.MaximalSpecialFiniteness.Tower2

set_option autoImplicit false
noncomputable section
namespace PureShimura.HeckeFrobenius.hInlGt
open Matrix MvPowerSeries PureShimura.GradedRingModels PureShimura.IntegralExpansions
open PureShimura.GradedRingModels.subgroupInProof hiding X ext
open matrixInProof_3 (valuationSubringInProof DenEqvCondition Eqv ValuationPrimesFinrankCondition ContainsSpecialLinearImpl isAlgebraicIff idealEqFinrank algebraicIndependentEqZero ActValidCondition MvPolynomialIsHomogeneousCondition_4 HasDerivAtCondition Bd subfieldInProof_2 OverValuationCondition_2 SubmoduleSubmoduleValuationCondition)
variable {D : Dt} {C : D.BaseBaseIsAlgebraicYData} {T : subgroupInProof} {o : SubgroupMatRangeMatData T D} {m : T.AlgebraicNumbersMatrixIntermediate} {p j j' : ℕ} {A Δ : Subgroup T.G} {x : T.X} {v : valuationSubringInProof p} {y : MatrixMvPolynomialCondition D.n ℝ}
  {f f' : T.R}

theorem mulIdentity_96 {h h' : MvPolynomial (Fin (C.r 3)) v.V} (d : h'.IsHomogeneous j) (a : subfieldInProof_2 v C h y) (b : subfieldInProof_2 v C h' y) : subfieldInProof_2 v C (h * h') y := by
  obtain ⟨i, a, u⟩ := a
  obtain ⟨i', b, u'⟩ := b
  have s : ∀ (ξ : _ → ℂ) (c : ℂ), MvPolynomial.aeval (fun i => ξ i * c) h' = MvPolynomial.aeval ξ h' * c ^ j := fun ξ c => by
    simp only [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun s k => ?_
    rw [← d (MvPolynomial.mem_support_iff.1 k)]
    simp [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, Finsupp.weight_apply, Finsupp.sum, mul_assoc]
  have e : v.V.valuation (C.θ 3 y i' / C.θ 3 y i) = 1 := ((v.V.valuation_le_one_iff _).2 (a.2.2.1 i')).antisymm
    ((inv_le_one₀ (v.V.valuation.pos_iff.2 (div_ne_zero b.2.1 a.2.1))).1 (by
      rw [← map_inv₀, inv_div]; exact (v.V.valuation_le_one_iff _).2 (b.2.2.1 i)))
  refine ⟨i, a, ?_⟩
  rw [map_mul, map_mul, u, one_mul, funext fun j => (div_mul_div_cancel₀ (a := C.θ 3 y j) (c := C.θ 3 y i) b.2.1).symm, s, map_mul, u', map_pow, e,
    one_pow, one_mul]
theorem idealMembership_2 (colIdentity : ∀ x, MvPolynomialIsHomogeneousCondition_4 v C (o.pr x) ↔ ∃ t : ℂˣ, m.Pt v.V (t • x)) (K : intermediateFieldAlgebraicClosure m v.V Δ) (pxImpl : m.Pt v.V x) (submatrixInProof : m.RationalPointInProof AlgebraicNumbersImpl x) {O}
    (h : IndexMatrixCondition_2 v o m A O) (a : y ∈ O) (i : MvPolynomialIsHomogeneousCondition_4 v C y) : ∃ z j, ∃ f ∈ m.B v.V A, m.Pt v.V z ∧ o.pr z = y ∧ T.matrixInProof_16 j f ∧ v.V.valuation (T.ev z f) = 1 ∧
      ∀ η ∈ Δ, v.V.valuation (T.ev (η • x) f) = 1 → algebraicIndependentEqZero (o.mat η) (o.pr x) ∈ O := by
  obtain ⟨z, rfl⟩ := o.im.1.ge i.choose_spec.1
  obtain ⟨t, P⟩ := (colIdentity z).1 i
  obtain ⟨j, f, b, d, u, k⟩ := h _ P ((secAdjoinIffEq t z).symm ▸ a)
  exact ⟨_, j, f, b, P, secAdjoinIffEq t z, d, u, fun η e w => o.eqv η x ▸ k _ (((K η e).1.2 x).2 pxImpl)
    (fun i => by rw [← inv_inv η, ← smulInvSmulMulIdentityEq]; exact totalDegreeEqAeval submatrixInProof _) w⟩
theorem valuationBound_4 (K : intermediateFieldAlgebraicClosure m v.V Δ) (pxImpl : m.Pt v.V x) (b : f ∈ m.B v.V A) (b' : f' ∈ m.B v.V A) (d : T.matrixInProof_16 j f) (d' : T.matrixInProof_16 j' f')
    (h : ¬ AevalNormCondition v.V Δ x (f * f')) : ∃ η ∈ Δ, v.V.valuation (T.ev (η • x) f) = 1 ∧ v.V.valuation (T.ev (η • x) f') = 1 := by
  by_contra! k
  refine h fun η e t u => ?_
  have P := ((K η e).1.2 x).2 pxImpl
  have l := (v.V.valuation_le_one_iff _).2 (vMembership_2 P b)
  have l' := (v.V.valuation_le_one_iff _).2 (vMembership_2 P b')
  rw [valuationIdentity_47 (totalDegreeLeC d d') u, map_mul, map_mul]
  exact l.eq_or_lt.elim (fun a => mul_lt_one_of_nonneg_of_lt_one_right l zero_le (l'.lt_of_ne (k η e a)))
    fun a => mul_lt_one_of_nonneg_of_lt_one_left zero_le a l'

theorem denseInProof_3 (lv : F.CanonicalHeightsImpl) : SubalgebraPrimeCondition_4 := by
  intro detMatrix subtypeEqIdeal injSubringIdentity leAntisymmFderivIdentity valuationCen adjoinIffDetMatrix pderivGt iffNeZero colIdentityIntegrableGt detMatrixInj tyInProof valuationEqMinpoly S al D c 𝔱 factorialBoundIdentity n n0
  have M0 : 0 < 3 * n := by omega
  have M3Impl := dvd_mul_right 3 n
  obtain ⟨T, o, m, is⟩ := towerImpl detMatrix (S.C D) M0 M3Impl
  obtain ⟨x, rfl, submatrixInProof⟩ := (adjoinIffDetMatrix _ _ _ _ o m M0 M3Impl is).1 _ (pderivGt D c 𝔱 factorialBoundIdentity).1
  obtain ⟨I, -⟩ := m.imm x
  have := (pderivGt D _ 𝔱 factorialBoundIdentity).2.1.to_subtype
  refine impValuationSubring (maxGt (detMatrixInj S al D _ 𝔱 _ T o m factorialBoundIdentity M0 M3Impl is) (tyInProof S al D _ 𝔱 _ T o m factorialBoundIdentity M0 M3Impl is)) fun r _ hr ⟨natDegreeEqQ, den⟩ => ?_
  choose W _ _ _ natDegreeEqQ using fun U : {U | ValuationPrimesFinrankCondition (o.pr x) 𝔱 U} => natDegreeEqQ U U.2 x rfl submatrixInProof I
  refine impValuationSubring (maxGt (maxGt (maxGtLeISup natDegreeEqQ) (maxGt den (matInProof colIdentityIntegrableGt al M0 M3Impl is hr))) (maxGt (maxGt (impPrime (adjoinIffDetMatrix _ _ _ _ o m M0 M3Impl is).2)
    (impPrime (iffNeZero _ _ _ _ o m M0 M3Impl is).2.1)) (maxGt (valuationEqMinpoly S al D _ 𝔱 _ T o m factorialBoundIdentity M0 M3Impl is) (impPrimeGt_2 ((subtypeEqIdeal T m m).2 x submatrixInProof)))))
    fun p v hp ⟨⟨natDegreeEqQ, den, K⟩, ⟨⟨G, colIdentity, op, _, op'⟩, logLeNatAbs⟩, etaleLam, pxImpl⟩ => ?_
  obtain ⟨Δ, -, g, -⟩ := (iffNeZero _ _ _ _ o m M0 M3Impl is).1 r (3 * n) ⊤
  have K₀ := K Δ fun η k => ((g η).1 k).1
  replace den := den Δ x g rfl pxImpl
  have top : ∀ η ∈ Δ, CenMatrixCondition r (3 * n) ⊤ (o.mat η) := fun η k => ⟨(g η).1 k, fun _ _ => trivial, fun a h => by
    rw [show a = 0 from L.xEqZero_2 D.mem (ext_iff_mulVec.2 fun z => by rw [L.mulVecDotProductEq, L.cenIff.1 h z trivial, neg_zero, zero_mulVec]), mulVec_zero]⟩
  have out : ∀ {U} {Q : FlipCondition D.n ℚ → Prop}, (∃ α, CenMatrixCondition r (3 * n) U α ∧ Q α) → ∃ j α, DenEqvCondition D D (r ^ j) α ∧ Eqv r (3 * n) α 1 ∧ (∀ x ∈ U, α *ᵥ x ∈ U) ∧
      (∀ a, (∀ x ∈ U, ad D.L ℚ a *ᵥ x = 0) → α *ᵥ a = a) ∧ Q α := fun ⟨α, ⟨⟨⟨j, a⟩, b⟩, c, d⟩, e⟩ =>
    ⟨j, α, a, b, c, fun z h => d z (L.cenIff.2 fun x k => by rw [L.mulVecDotProductEq, h x k, neg_zero]), e⟩
  have two : ∀ U, ValuationPrimesFinrankCondition (o.pr x) 𝔱 U → ∀ A, subringInProof m A → m.Et v.V A → ∀ O O', IndexMatrixCondition_2 v o m A O → IndexMatrixCondition_2 v o m A O' → (∃ y ∈ D.submoduleSubmodule U (o.pr x), y ∈ O) →
      (∃ y ∈ D.submoduleSubmodule U (o.pr x), y ∈ O') → ∃ α, CenMatrixCondition r (3 * n) U α ∧ algebraicIndependentEqZero α (o.pr x) ∈ O ∧ algebraicIndependentEqZero α (o.pr x) ∈ O' := by
    rintro U rk A l e O O' h h' ⟨y, w, a⟩ ⟨y', w', a'⟩
    obtain ⟨-, Δ, -, g⟩ := (iffNeZero _ _ _ _ o m M0 M3Impl is).1 r (3 * n) U
    have K := K Δ fun η k => ((g η).1 k).1.1
    obtain ⟨z, j, f, b, P, rfl, d, u, k⟩ := idealMembership_2 colIdentity K pxImpl submatrixInProof h a ((natDegreeEqQ ⟨U, rk⟩).1 _ w)
    obtain ⟨z', j', f', b', P', rfl, d', u', k'⟩ := idealMembership_2 colIdentity K pxImpl submatrixInProof h' a' ((natDegreeEqQ ⟨U, rk⟩).1 _ w')
    obtain ⟨η, s, t, t'⟩ := valuationBound_4 K pxImpl b b' d d' fun t => by
      have i := (injSubringIdentity T m _ p G A l.1 l.2.1 e).1
      obtain ⟨_, rfl | rfl, q, -⟩ := (natDegreeEqQ ⟨U, rk⟩).2 Δ j j' g f (cardLePow_5 bot_le b) f' (cardLePow_5 bot_le b') d d' (fun y I τ c => ⟨i y I τ c f b, i y I τ c f' b'⟩) t
      exacts [u.not_lt (q z P w), u'.not_lt (q z' P' w')]
    exact ⟨_, (g η).1 s, k η s t, k' η s t'⟩
  refine ⟨⟨fun k h h' d d' ⟨y, _, a⟩ ⟨y', _, a'⟩ => out ?_, fun U rk => ⟨fun k h h' d d' a a' => out ?_, (natDegreeEqQ ⟨U, rk⟩).1⟩⟩,
    fun M cp U u i f f' b b' e a a' => out ?_⟩
  · obtain ⟨z, j, f, b, P, rfl, c, u, k⟩ := idealMembership_2 colIdentity K₀ pxImpl submatrixInProof (op k h d) a (a.imp fun _ => And.left)
    obtain ⟨z', j', f', b', P', rfl, c', u', k'⟩ := idealMembership_2 colIdentity K₀ pxImpl submatrixInProof (op _ h' d') a' (a'.imp fun _ => And.left)
    obtain ⟨η, s, t, t'⟩ := valuationBound_4 K₀ pxImpl b b' c c' fun t => by
      have n : ∀ f (b : f ∈ m.B v.V m.Γ) z, m.Pt v.V z → ⟨f, (leAntisymmFderivIdentity T m _ p G).1.le b⟩ ∈ m.aevalIdentity_2 v.V ⊤ → v.V.valuation (T.ev z f) < 1 := fun f b z P s =>
        (valuationCen T m _ p G).1 f (cardLePow_5 bot_le b) (fun w W => (W _).2.2 s) z P
      obtain ⟨_, _, _, _, valuationLtOne⟩ := G.2
      exact (valuationLtOne.adjoinMembership_2.mem_or_mem (den (⟨f, _⟩ * ⟨f', _⟩) t)).elim (fun s => u.not_lt (n f b z P s)) fun s => u'.not_lt (n f' b' z' P' s)
    exact ⟨_, top η s, mulIdentity_96 d' (k η s t) (k' η s t')⟩
  · obtain ⟨A, i, l, -⟩ := logLeNatAbs 1 0 (Nat.coprime_one_left p)
    have w : ∀ O, IndexMatrixCondition_2 v o m m.Γ O → IndexMatrixCondition_2 v o m A O := fun O h x P a => (h x P a).imp fun _ => .imp fun _ => .imp_left (cardLePow_5 l.2.1)
    exact (two U rk A l (etaleLam 1 0 A (Nat.coprime_one_left p) i) _ _ (w _ (op k h d)) (w _ (op k h' d')) a a').imp fun _ t => ⟨t.1, mulIdentity_96 d' t.2.1 t.2.2⟩
  obtain ⟨A, s, l, -⟩ := logLeNatAbs M 0 cp
  have E := etaleLam M 0 A cp s
  have op := (op' M 0 A cp s E).2.2 i
  obtain rfl | rk := u
  · obtain rfl := e rfl
    obtain ⟨y, -, a⟩ := a
    obtain ⟨z, j, f, b, P, rfl, c, u, k⟩ := idealMembership_2 colIdentity K₀ pxImpl submatrixInProof (op _ b) a ⟨i, a.1⟩
    obtain ⟨η, s, t, -⟩ := valuationBound_4 K₀ pxImpl b b c c fun t => by
      have b := cardLePow_5 bot_le (mul_mem b b)
      have := (valuationCen T m _ p G).1 _ b (((valuationCen T m _ p G).2 Δ x K₀ (multiplicativeIff lv is g) pxImpl den).1 _ b t) z P
      simp [u] at this
    exact ⟨_, top η s, (k η s t).1, by rw [map_mul, (k η s t).2, one_mul]⟩
  · exact (two U rk A l E _ _ (op f b) (op f' b') a a').imp fun _ t => ⟨t.1, t.2.1.1, by rw [map_mul, t.2.1.2, t.2.2.2, one_mul]⟩

end PureShimura.HeckeFrobenius.hInlGt
