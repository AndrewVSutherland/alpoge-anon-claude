import P.FunctionFieldValuations.GaussValuationExtensions.ContractDataAtlasLocContractData

namespace Arithmetic.FunctionFieldValuations.SmulNonnegDTheory
open AlgebraicFunctionFields.V IsLocalRing

theorem withZeroIdentity_10 (h : ExpSymSubmoduleValuationSubringData) {k F : Type} [Field k] [IsAlgClosed k] [CharZero k] [Field F] [Algebra k F] [submoduleInProof_4 k F]
    {A : Set (valuationSubringInProof k F)} (hA : A.Finite) (M : ℤ) : ∃ (P : valuationSubringInProof k F) (n : ℤ) (y : F), P ∉ A ∧ M ≤ n ∧ 0 < n ∧
      y ∈ pImpl (n • mvPolynomialEqAeval P) ∧ P.1 y = WithZero.exp n ∧ ∀ R ∈ A, R.1 y < 1 := by
  classical
  lift A to Finset (valuationSubringInProof k F) using hA
  obtain ⟨P, hP⟩ := Infinite.exists_notMem_finset A
  obtain ⟨n, h1, h2⟩ : ∃ n : ℤ, M ≤ n ∧ 2 * (genusImpl k F : ℤ) + A.card + 1 ≤ n :=
    ⟨max _ _, le_max_left _ _, le_max_right _ _⟩
  set D : Dv k F := n • mvPolynomialEqAeval P - ∑ Q ∈ A, mvPolynomialEqAeval Q with hD
  have d : D.degree = n - A.card := by simp [hD]
  have d' : (D - mvPolynomialEqAeval P).degree = n - A.card - 1 := by simp [d]
  have e := (h k F).1 D (by omega)
  have e' := (h k F).1 (D - mvPolynomialEqAeval P) (by omega)
  obtain ⟨y, hy, ny⟩ : ∃ y ∈ pImpl D, y ∉ pImpl (D - mvPolynomialEqAeval P) := by
    by_contra! c
    have : canonicalHeights_2 D ≤ canonicalHeights_2 (D - mvPolynomialEqAeval P) := Submodule.finrank_mono c
    omega
  refine ⟨P, n, y, hP, h1, by omega, withZeroExpLeExpLe (sub_le_self _ (Finset.sum_nonneg fun _ _ => by simp)) hy, ?_,
    fun R hR => (withZeroIff.1 hy R).trans_lt ?_⟩
  · rw [withZeroIdentity_2 hy ny]; simp [hD, Finsupp.single_apply, hP]
  · have ne : P ≠ R := fun c => hP (c ▸ hR)
    have : D R = -1 := by simp [hD, Finsupp.single_apply, ne, Finset.mem_coe.1 hR]
    rw [this, ← WithZero.exp_zero, WithZero.exp_lt_exp]; omega

variable {K L : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field L] [Algebra K L] [submoduleInProof_4 K L]
  {W : ValuationSubring K} {f : L} {m : ℕ} {Q : Fin m → valuationSubringInProof K L}

open Classical in
theorem existsSectionsBasic (h : ContractData) (hW : ∀ q : ℚ, (q : K) ∈ W) (ν : ValuationSubringTranscendentalPair W f Q)
    (P : ∀ V : OrderEmbOfFinCondition L W, valuationSubringInProof (ResidueField W) V.AlgebraicClosureMvPolynomialCarrier) (n : OrderEmbOfFinCondition L W → ℤ) (hn : ∀ V, 0 ≤ n V)
    (hP : ∀ V, (⟨V, P V⟩ : AnalyticOnNhdSubfieldCondition L W) ∉ ν.N) (s : Finset (OrderEmbOfFinCondition L W)) (hs : ∀ V ∈ s, V ∈ isReducedCompleteOrthogonal W f) :
    ∃ c : SubringResidueFieldUnitData W f, 0 ≤ c.D ∧ ∀ V, c.E V = if V ∈ s then n V • mvPolynomialEqAeval (P V) else 0 := by
  obtain ⟨-, ⟨c₀, -⟩, add⟩ := h.sections K L W hW f ν.tr
  obtain ⟨-, -, -, hb, -⟩ := h.basic K L W hW
  induction s using Finset.induction_on with
  | empty =>
    obtain ⟨c, -, e, e'⟩ := add c₀ c₀ (-1)
    exact ⟨c, by simp [e], fun V => by simp [e']⟩
  | insert V s nV ih =>
    obtain ⟨c, d, e⟩ := ih fun V' a => hs V' (Finset.mem_insert_of_mem a)
    obtain ⟨R, hR⟩ := (h.contractInProof_2 K L W hW f ν.tr _ (hb ⟨V, P V⟩).1 ((hb ⟨V, P V⟩).2 f).1).2.1
    obtain ⟨⟨c', d', e₁, e₂⟩, -⟩ :=
      (h.gEqInl K L W hW f m Q ν).2 ⟨V, P V⟩ (hs V (Finset.mem_insert_self _ _)) (hP V) R hR
    obtain ⟨c'', -, d'', e''⟩ := add c c' (n V)
    refine ⟨c'', ?_, fun V' => ?_⟩
    · rw [d'', d']; exact add_nonneg d (smul_nonneg (hn V) (by simp))
    · rw [e'', e]
      by_cases a : V' = V
      · subst a
        rw [ite_eq_right nV, ite_eq_left (Finset.mem_insert_self _ _), zero_add]; exact congrArg _ e₁
      · simp [e₂ V' a, a]

theorem exists_liftImpl (h : ContractData) (hW : ∀ q : ℚ, (q : K) ∈ W) (ν : ValuationSubringTranscendentalPair W f Q) {V₀ : OrderEmbOfFinCondition L W}
    (h₀ : V₀ ∈ isReducedCompleteOrthogonal W f) (g₀ : V₀.g = 0)
    (self : ∀ b ∈ ν.N, ∀ b' ∈ ν.N, b.1 = V₀ → b'.1 = V₀ → b.detLog f = b'.detLog f → b = b') :
    ∃ x, ¬ MatrixAlgCondition K V₀.V x ∧ (∀ V ∈ isReducedCompleteOrthogonal W f, V ≠ V₀ → MatrixAlgCondition K V.V x) ∧
      ∀ U, HermiteCondition W U → x ∈ detLog W f U ∨ x⁻¹ ∈ detLog W f U := by
  classical
  obtain ⟨_, _, hV, hb, -⟩ := h.basic K L W hW
  have fn : ∀ V : OrderEmbOfFinCondition L W, submoduleInProof_4 (ResidueField W) V.AlgebraicClosureMvPolynomialCarrier := fun V => (hV V).1
  have fin := (h.closure K L W hW f ν.tr).1.subset (Set.sdiff_subset (t := {V₀}))
  have specInProof : ∀ V : OrderEmbOfFinCondition L W, {p : valuationSubringInProof (ResidueField W) V.AlgebraicClosureMvPolynomialCarrier | (⟨V, p⟩ : AnalyticOnNhdSubfieldCondition L W) ∈ ν.N}.Finite := fun V =>
    Set.Finite.preimage (f := fun p : valuationSubringInProof (ResidueField W) V.AlgebraicClosureMvPolynomialCarrier => (⟨V, p⟩ : AnalyticOnNhdSubfieldCondition L W)) (s := ↑ν.N)
      (fun p _ q _ e => by cases e; rfl) ν.N.finite_toSet
  choose P n y hP h1 h2 hy ex z using fun V : OrderEmbOfFinCondition L W =>
    withZeroIdentity_10 h.matrixNeZero (k := ResidueField W) (F := V.AlgebraicClosureMvPolynomialCarrier) (specInProof V) (2 * V.g - 1 + ν.rangeBound V)
  obtain ⟨c, d, e⟩ :=
    existsSectionsBasic h hW ν P n (fun V => (h2 V).le) hP fin.toFinset fun V a => (fin.mem_toFinset.1 a).1
  have e₀ : c.E V₀ = 0 := by simp [e]
  have e₁ : ∀ V ∈ isReducedCompleteOrthogonal W f, V ≠ V₀ → c.E V = n V • mvPolynomialEqAeval (P V) := fun V a b => by simp [e, a, b]
  have fderivEqAdd : ∀ b : AnalyticOnNhdSubfieldCondition L W, b.1 ∈ isReducedCompleteOrthogonal W f → b.2.1 (b.1.polynomialIdentity (c.t (b.detLog f))) = WithZero.exp (c.E b.1 b.2) :=
    fun b a => by rw [c.closed b a]; exact b.2.subtypeIdentity (b.1.polynomialIdentityIffValuation_2.2 (c.unit b a))
  have e₂ : ∀ b : AnalyticOnNhdSubfieldCondition L W, b.1 ∈ isReducedCompleteOrthogonal W f → b.1 = V₀ ∨ b.2 ≠ P b.1 → c.E b.1 b.2 = 0 := fun ⟨V, p⟩ a o => by
    by_cases a' : V = V₀
    · subst a'; simp [e₀]
    · simp [e₁ V a a', (o.resolve_left a').symm]
  have node : ∀ b ∈ ν.N, b.2.ev ((if b.1 = V₀ then 0 else y b.1) / b.1.polynomialIdentity (c.t (b.detLog f))) = 0 := fun b a => by
    refine b.2.optionEquivLeftEqAeval ?_
    rw [map_zero, sub_zero, map_div₀, fderivEqAdd b (ν.on b a), e₂ b (ν.on b a) (.inr fun q => hP b.1 (q ▸ a)),
      WithZero.exp_zero, div_one]
    split_ifs
    · simp
    · exact z b.1 b.2 a
  obtain ⟨x, subfieldInProof_10, hx⟩ := h.lift K L W hW f m Q ν c {V₀} (by simp [g₀, e₀]) self
    (fun V a b => by simpa [e₁ V a b] using h1 V) (fun V => if V = V₀ then 0 else y V) ⟨fun V a => by
      beta_reduce
      split_ifs with b
      · exact zero_mem _
      · exact e₁ V a b ▸ hy V, fun b b' a a' l => by
      by_cases q : b = b'
      · subst q; rfl
      · have two := (h.exact K L W hW f m Q ν).2.1
        exact (node b (two b b' a a' l q).1).trans (node b' (two b' b a' a l.symm (Ne.symm q)).1).symm⟩
  refine ⟨x, fun a => ?_, fun V a b => ((hV V).2.2.1 x).2 ?_, fun U hU => ?_⟩
  · have := ((hV V₀).2.2.1 x).1 a
    rw [(hx V₀ h₀).2, ite_eq_left rfl] at this
    exact this isAlgebraic_zero
  · rw [(hx V a).2, ite_eq_right b]
    refine transcendentalInProof_5 (P V) (fun q => by simpa [q] using (ex V).symm) ?_
    rw [ex, ← WithZero.exp_zero, Ne, WithZero.exp_inj]; exact (h2 V).ne'
  by_cases mv : MatrixAlgCondition K U f
  · rw [(h.contractInProof K L W hW f ν.tr U hU).2.2.2.2.2.1 mv]; exact U.mem_or_inv_mem x
  obtain ⟨b, submoduleInProof_8, l⟩ := (h.contractInProof_2 K L W hW f ν.tr U hU mv).1
  rw [← l]
  obtain ⟨t0, sec⟩ := (h.sections K L W hW f ν.tr).1 c
  obtain ⟨-, -, le, inv, -⟩ := h.contractInProof K L W hW f ν.tr _ (hb b).1
  have t0 : c.t (b.detLog f) ≠ 0 := t0 _ (hb b).1 ((hb b).2 f).1
  have a₁ : x / c.t (b.detLog f) ∈ b.detLog f := (sec x subfieldInProof_10 fun V a => (hx V a).1).1 _ (hb b).1 ((hb b).2 f).1
  have a₂ : 1 / c.t (b.detLog f) ∈ b.detLog f := (sec 1 (withZeroExpLeExpLe d (withZeroIff.2 fun _ => by simp)) fun V _ => one_mem _).1 _
    (hb b).1 ((hb b).2 f).1
  have unit : ∀ w ∈ b.1.V, w / c.t (b.detLog f) ∈ b.detLog f → b.2.1 (b.1.polynomialIdentity w) = WithZero.exp (c.E b.1 b.2) →
      (w / c.t (b.detLog f))⁻¹ ∈ b.detLog f := fun w a a' q => by
    refine inv _ a' (((b.ring.valuation_le_one_iff _).2 (le a')).antisymm (not_lt.1 fun s => ?_))
    have := (((hb b).2 _).2.2.1 s).2
    rw [b.1.redIdentity_3 a (c.unit b submoduleInProof_8), map_div₀, q, fderivEqAdd b submoduleInProof_8, div_self (by simp)] at this
    exact lt_irrefl _ this
  by_cases o : b.1 = V₀ ∨ b.2 ≠ P b.1
  · have := mul_mem a₁ (unit 1 (one_mem _) a₂ (by rw [e₂ b submoduleInProof_8 o, b.1.redEqOne]; simp))
    exact .inl (by simpa [t0] using this)
  · push Not at o
    have := mul_mem a₂ (unit x (hx _ submoduleInProof_8).1 a₁ (by rw [(hx _ submoduleInProof_8).2, ite_eq_right o.1, e₁ _ submoduleInProof_8 o.1, o.2, ex]; simp))
    exact .inr (by simpa [t0, div_eq_mul_inv] using this)

theorem toAddMonoidHomDistinct (h : ContractData) (hW : ∀ q : ℚ, (q : K) ∈ W) (ν : ValuationSubringTranscendentalPair W f Q) {V₀ V₁ : OrderEmbOfFinCondition L W}
    (h₀ : V₀ ∈ isReducedCompleteOrthogonal W f) (h₁ : V₁ ∈ isReducedCompleteOrthogonal W f) (ne : V₁ ≠ V₀) (g₀ : V₀.g = 0)
    (self : ∀ b ∈ ν.N, ∀ b' ∈ ν.N, b.1 = V₀ → b'.1 = V₀ → b.detLog f = b'.detLog f → b = b') :
    ∃ x, Transcendental K x ∧ isReducedCompleteOrthogonal W x = isReducedCompleteOrthogonal W f \ {V₀} ∧
      (∀ b b' : AnalyticOnNhdSubfieldCondition L W, b.detLog f = b'.detLog f → b.detLog x = b'.detLog x) ∧
      (∀ j, (ν.logLeLogHeight j).detLog x = detLog W x (bijectiveKer W (Q j))) ∧
      ∀ b b' : AnalyticOnNhdSubfieldCondition L W, b.1 = V₀ → b'.1 = V₀ → b.detLog x = b'.detLog x := by
  obtain ⟨x, n₀, mv, reg⟩ := exists_liftImpl h hW ν h₀ g₀ self
  obtain ⟨_, _, hV, hb, hQ⟩ := h.basic K L W hW
  have tr : Transcendental K x := ((hV V₁).2.2.2 x (mv V₁ h₁ ne)).1
  have keep := fun U hU => ((h.contractInProof K L W hW f ν.tr U hU).2.2.2.2.2.2.2.2 x tr (reg U hU)).2
  have one : ∀ b : AnalyticOnNhdSubfieldCondition L W, b.1 = V₀ → detLog W x V₀.V = b.detLog x := fun ⟨V, p⟩ a => by
    obtain rfl : V = V₀ := a
    obtain ⟨-, -, le, -, -, -, val, eq, -⟩ := h.contractInProof K L W hW x tr V.V V.above
    refine (eq _ (hb ⟨V, p⟩).1).2 fun z hz => ⟨((hb ⟨V, p⟩).2 z).2.1.2 ⟨le hz, ?_⟩,
      fun s => ((hb ⟨V, p⟩).2 z).2.2.2 ⟨le hz, ?_⟩⟩
    · obtain ⟨a, ha, s⟩ := val n₀ z hz
      have a' := (V.above a).2 ha
      have := (V.aevalAevalEqZero (sub_mem (le hz) a')).2 s
      rw [V.redIdentity (le hz) a', sub_eq_zero, V.polynomialIdentityEqAlgebraMap ⟨a, ha⟩] at this
      change p.1 (V.polynomialIdentity z) ≤ 1
      rw [this]; exact algebraMapLeOne p _
    · change p.1 (V.polynomialIdentity z) < 1
      rw [(V.aevalAevalEqZero (le hz)).2 s]; simp
  refine ⟨x, tr, Set.ext fun V => ⟨fun a => ⟨by_contra fun c => ?_, fun e => n₀ (e ▸ a)⟩, fun a => mv V a.1 a.2⟩,
    fun b b' => keep _ (hb b).1 _ (hb b').1, fun j => keep _ (hb _).1 _ (hQ _).1 (ν.centre j),
    fun b b' a a' => (one b a).symm.trans (one b' a')⟩
  have val := (h.contractInProof K L W hW f ν.tr V.V V.above).2.2.2.2.2.2.1 c
  rcases reg V.V V.above with r | r
  · obtain ⟨_, -, s⟩ := val _ r
    exact s.not_ge (a.2 _)
  · obtain ⟨_, -, s⟩ := val _ r
    rw [← (h.closure K L W hW x tr).2.2.1] at a
    exact s.not_ge (a.2 _)

end Arithmetic.FunctionFieldValuations.SmulNonnegDTheory
