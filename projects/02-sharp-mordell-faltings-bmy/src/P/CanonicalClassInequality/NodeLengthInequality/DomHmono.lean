import P.CanonicalClassInequality.NodeLengthInequality.Uniform
import P.CanonicalClassInequality.NodeLengthInequality.ToFunMatrixZMod

noncomputable section

namespace Arithmetic.Parshin.CanonicalClassInequality

open Module FunctionFieldCurves IntermediateField Parshin.NodalReduction
open scoped NNReal Classical Matrix

namespace MaxCandidateOrderCondition

variable {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω}

theorem valuationEqOne_2 (k : SchemeBranchSmoothCurveIntegralData) (hb : ElimInrCondition L t) (N : GenElimCondition L t) (b₀ : FieldPointAbsoluteValueStrictData L t) (s : ℝ≥0) : ∃ c : Ω, c ≠ 0 ∧
    ∀ b, (FieldPointAbsoluteValueStrictData.ReadCondition N b b₀ → s ≤ b.1 c) ∧ (¬FieldPointAbsoluteValueStrictData.ReadCondition N b b₀ → b.1 c ≤ 1) := by
  obtain ⟨hc, π, -, h1, h2, -⟩ := (k.meanInProof hb).maximalIdealEqLog N
  obtain ⟨Q, hQ⟩ := @exists_ne _ (@Infinite.instNontrivial _ (k.aevalEqAlgebraMap.ratFunc_8 L N.1)) (π b₀)
  obtain ⟨f, f1, f2⟩ := k.aevalEqAlgebraMap.placeCondition_3 L N.1 {Q} (π b₀) (fun _ => Q.aevalIff_4) (fun _ => 2) (by simpa using hQ.symm)
  have q1Impl := Q.evalIdentity_6 k.aevalEqAlgebraMap.ratFunc_3
  have mvPolynomialEval_2 : Q.valuationIdentity f = 1 := by
    rcases f1 Q (by simp) with h | h
    · rw [sub_eq_zero.1 h, q1Impl]
    · rw [← add_sub_cancel Q.aevalIff_4 f, Q.valuationIdentityIdentity_9 k.aevalEqAlgebraMap (Q.aevalIffNeZero k.aevalEqAlgebraMap.ratFunc_3) (by omega), q1Impl]
  have pairIdentity : f ≠ 0 := fun h => by simp [h, PlaceImpl.valuationEqWithZero] at mvPolynomialEval_2
  have reg : ∀ P, P ≠ π b₀ → P.oneLeFinrank 0 f := fun P hP => by
    by_cases h : P = Q
    · exact .inr (by rw [h, mvPolynomialEval_2]; norm_num)
    · exact f2 P (by simpa using h) hP
  have neg : (π b₀).valuationIdentity f < 0 := not_le.1 fun h => by
    obtain ⟨c, rfl⟩ := k.aevalEqAlgebraMap.ratFunc_15 L N.1 f fun P => (em (P = π b₀)).elim (fun e => .inr (e ▸ h)) (reg P)
    rw [k.aevalEqAlgebraMap.ratFunc L N.1 Q c (by simpa using pairIdentity)] at mvPolynomialEval_2
    omega
  have v0 : ∀ b : FieldPointAbsoluteValueStrictData L t, b.1 (f : Ω) ≠ 0 := fun b => by simpa using pairIdentity
  have factorialBound : 1 < b₀.1 (f : Ω) := not_le.1 fun h => by
    have := (iffUnfoldNegLeNegIff one_ne_zero (v0 b₀)).2 h
    rw [valueEqZero_15, h2] at this
    exact absurd (mul_neg_of_neg_of_pos (by exact_mod_cast neg) ((k.meanInProof hb).valuationIdentity_2 N b₀).1) this.not_gt
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt s factorialBound
  refine ⟨(f : Ω) ^ m, pow_ne_zero _ (by simpa using pairIdentity), fun b => ⟨fun h => ?_, fun h => ?_⟩⟩
  · rw [map_pow, h _ f.2]
    exact hm.le
  · rw [map_pow]
    refine pow_le_one₀ zero_le ((iffUnfoldNegLeNegIff one_ne_zero (v0 b)).1 ?_)
    rw [valueEqZero_15, h2]
    exact mul_nonneg (by exact_mod_cast ((π b).valuationIdentityIff pairIdentity).1 (reg _ (mt (h1 b b₀).1 h))) ((k.meanInProof hb).valuationIdentity_2 N b).1.le

end MaxCandidateOrderCondition

theorem domHmono : ArithmeticCondition_37 := by
  intro k L Ω _ _ _ t hb I N smImpl mv p dom hc hm hex hg hmono hs hbdImpl
  have aevalEqZero := k.meanInProof hb
  choose D hD using hex
  choose lv hlv using hc
  obtain ⟨b₀⟩ := k.algebraMapIff_4 hb
  obtain ⟨a, a0, ha⟩ := hg b₀ _ (hD b₀)
  obtain ⟨s, hs₁⟩ := aevalEqZero.finite N (fun b => b.1 a = 1) ⟨a, a0, fun _ h => h⟩
  obtain ⟨N₁, n1, n2Impl, toNNRealSubmodule, powBoundInProof_3⟩ := submoduleEqDep aevalEqZero (s.biUnion D) lv N {a}
  have step : ∀ b : FieldPointAbsoluteValueStrictData L t, ∃ d, (b.1 a = 1 → d = D b₀) ∧ ∀ b', FieldPointAbsoluteValueStrictData.ReadCondition N₁ b' b → p b' d := fun b => by
    by_cases h : b.1 a = 1
    · exact ⟨_, fun _ => rfl, fun b' e => ha b' ((e a (toNNRealSubmodule a (by simp))).trans h)⟩
    obtain ⟨b₁, hb₁, e⟩ := (hs₁ b).resolve_left h
    obtain ⟨γ, hγ⟩ := aevalEqZero.conj N b b₁ e
    refine ⟨(D b₁).image (mv γ), fun h' => (h h').elim, fun b' e' => ?_⟩
    obtain ⟨δ, hδ⟩ := aevalEqZero.conj N₁ b' b e'
    have := hm (γ.trans (finitePlaceLeInfinitePlace n1 δ)) b' b₁ _ (fun c => by rw [hγ c, hδ]; rfl) (hD b₁)
    rwa [Finset.image_congr (g := mv γ) fun i hi => hlv i _ _ fun c hc => ?_] at this
    have hc' : c ∈ N₁.1 := n2Impl i (Finset.mem_biUnion.2 ⟨b₁, hb₁, hi⟩) hc
    have e2 := ((γ.restrictScalars L⟮t⟯).restrictNormal_commutes N₁.1 ⟨c, hc'⟩).symm
    have : γ c ∈ N₁.1 := by
      rw [show γ c = _ from e2]
      exact SetLike.coe_mem _
    exact δ.commutes ⟨γ c, this⟩
  choose D' hD1 hD2Impl using step
  obtain ⟨s₁, hs₂⟩ := aevalEqZero.finite N₁ (fun b => b.1 a = 1) ⟨a, a0, fun _ h => h⟩
  set T : Finset (Finset I) := insert (D b₀) (s₁.image D') with hT
  have hPowEqPolynomial : ∀ d ∈ T, ∃ b, p b d := fun d hd => by
    rcases Finset.mem_insert.1 hd with rfl | hd
    · exact ⟨_, hD b₀⟩
    · obtain ⟨b, -, rfl⟩ := Finset.mem_image.1 hd
      exact ⟨b, hD2Impl b b fun _ _ => rfl⟩
  have hA : ∀ d d' : T, ∃ A : Finset Ω, ∀ b c c', c ≠ 0 → b.1 c' ≤ b.1 c → (∀ a ∈ A, b.1 (c' * a) ≤ b.1 c) →
      ∀ i ∈ d'.1, dom b (d.1.image (smImpl c)) (smImpl c' i) := fun d d' =>
    let ⟨b, h⟩ := hPowEqPolynomial d.1 d.2
    let ⟨b', h'⟩ := hPowEqPolynomial d'.1 d'.2
    hbdImpl b b' _ _ h h'
  choose A hA using hA
  set A₀ : Finset Ω := insert 1 (Finset.univ.biUnion fun q : T × T => A q.1 q.2) with hA₀
  obtain ⟨N₂, m1, prodEqMul, -⟩ := aevalEqZero.level N₁ A₀
  obtain ⟨hc₂, π, hπ, hπ', -⟩ := aevalEqZero.maximalIdealEqLog N₂
  obtain ⟨s₂, hs₃⟩ := aevalEqZero.finite N₂ _ (aevalEqZero.both _ _ ⟨a, a0, fun _ h => h⟩ (oneNeZeroMem aevalEqZero A₀))
  choose rep hrep using hπ
  have pick : ∀ b : FieldPointAbsoluteValueStrictData L t, ∃ d : T, ∀ b', FieldPointAbsoluteValueStrictData.ReadCondition N₂ b' b → p b' d.1 := fun b => by
    rcases hs₂ b with h | ⟨b₁, hb₁, e⟩
    · exact ⟨⟨_, Finset.mem_insert_self _ _⟩, fun b' e => ha b' ((e a (m1 (toNNRealSubmodule a (by simp)))).trans h)⟩
    · exact ⟨⟨_, Finset.mem_insert_of_mem (Finset.mem_image_of_mem D' hb₁)⟩,
        fun b' e' => hD2Impl b₁ b' fun c hc => (e' c (m1 hc)).trans (e c hc)⟩
  choose U hU using pick
  choose c c0 hc using fun b : FieldPointAbsoluteValueStrictData L t => MaxCandidateOrderCondition.valuationEqOne_2 k hb N₂ b (A₀.sup b.1)
  have one : (1 : Ω) ∈ A₀ := Finset.mem_insert_self _ _
  have sub : ∀ d d', ∀ a ∈ A d d', a ∈ A₀ := fun d d' a ha =>
    Finset.mem_insert_of_mem (Finset.mem_biUnion.2 ⟨(d, d'), Finset.mem_univ _, ha⟩)
  have key : ∀ (b : FieldPointAbsoluteValueStrictData L t) (d d' : T) e e', e ≠ 0 → (∀ a ∈ A₀, b.1 a ≤ b.1 e) → b.1 e' ≤ 1 →
      ∀ i ∈ d'.1.image (smImpl e'), dom b (d.1.image (smImpl e)) i := fun b d d' e e' e0 h1 h2 i hi => by
    obtain ⟨i, hi', rfl⟩ := Finset.mem_image.1 hi
    refine hA d d' b e e' e0 (h2.trans (by simpa using h1 1 one)) (fun a ha => ?_) i hi'
    rw [map_mul]
    exact (mul_le_of_le_one_left' h2).trans (h1 a (sub d d' a ha))
  refine ⟨(D b₀).image (smImpl 1) ∪ (s₂.image π).biUnion fun P => (U (rep P)).1.image (smImpl (c (rep P))), fun b => ?_⟩
  have signIdentity : ∀ P, P ≠ π b → b.1 (c (rep P)) ≤ 1 := fun P hP =>
    (hc _ b).2 fun e => hP ((hrep P).symm.trans ((hπ' _ _).2 e).symm)
  by_cases h : π b ∈ s₂.image π
  · have e : FieldPointAbsoluteValueStrictData.ReadCondition N₂ b (rep (π b)) := (hπ' _ _).1 (hrep _).symm
    have factorialBound : ∀ a ∈ A₀, b.1 a ≤ b.1 (c (rep (π b))) := fun a ha =>
      ((e a (prodEqMul a ha)).le.trans (Finset.le_sup (f := (rep (π b)).1) ha)).trans ((hc _ b).1 e)
    refine hmono b _ _ (hs b _ _ (c0 (rep (π b))) (hU _ b e))
      (fun i hi => Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨_, h, hi⟩)) fun i hi => ?_
    rcases Finset.mem_union.1 hi with hi | hi
    · exact .inr (key b _ ⟨_, Finset.mem_insert_self _ _⟩ _ 1 (c0 _) factorialBound (by simp) i hi)
    obtain ⟨P, -, hi⟩ := Finset.mem_biUnion.1 hi
    by_cases hP : P = π b
    · exact .inl (hP ▸ hi)
    · exact .inr (key b _ _ _ _ (c0 _) factorialBound (signIdentity P hP) i hi)
  · obtain ⟨g1, g2⟩ := (hs₃ b).resolve_right fun ⟨b', hb', e⟩ => h (Finset.mem_image.2 ⟨b', hb', ((hπ' _ _).2 e).symm⟩)
    refine hmono b _ _ (hs b _ 1 one_ne_zero (ha b g1)) Finset.subset_union_left fun i hi => ?_
    refine (Finset.mem_union.1 hi).imp id fun hi => ?_
    obtain ⟨P, hP, hi⟩ := Finset.mem_biUnion.1 hi
    exact key b ⟨_, Finset.mem_insert_self _ _⟩ _ 1 _ one_ne_zero (fun a ha => by simpa using (g2 a ha).1)
      (signIdentity P fun e => h (e ▸ hP)) i hi

end Arithmetic.Parshin.CanonicalClassInequality
