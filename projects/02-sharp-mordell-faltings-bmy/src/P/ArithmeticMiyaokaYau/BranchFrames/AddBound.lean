import P.ArithmeticMiyaokaYau.BranchFrames.Coord
import P.ArithmeticMiyaokaYau.BranchFrames.Mul

noncomputable section

namespace Arithmetic.EffectiveFormImpl.LamMvPolynomialCondition

open Module FunctionFieldCurves IntermediateField DynamicalSetting Parshin Parshin.DataImpl Parshin.UnivFilterCondition MvPolynomial
open scoped Classical

section
variable {P : Type} [CardNatAbsCondition P] {S : P → DepTauCardDepData} {n : P → ℕ}

theorem etaleCoordinatesGtSubring (minAnalyticAt : roleInProof) (wl : SubCondition_3) (hS : lamInProof S) (hn : lamInProof n) :
    EtaleCoordinatesSubmonoidEnd ((EtaleCoordinates.algebraMapIdentity P).ackBound fun π => LeadInlCarrier (S π) (n π) ⊕ CardZModCondition (S π)) fun _ x C =>
      subringInProof_3 (x.2 ∘ .inl) (x.2 ∘ .inr) C.z := fun _ ρ _ hC =>
  have h := (minAnalyticAt.defs.var (Γ := .algebraMapIdentity P) fun π => LeadInlCarrier (S π) (n π) ⊕ CardZModCondition (S π)).pull ρ
  submoduleGtSubring_2 minAnalyticAt wl hC (hS.comp ρ.powDvdIdeal) (hn.comp ρ.powDvdIdeal) (.intro fun _ ρ' j => (h.denumerableIdentity ρ' fun π => .inl (j π) :))
    (.intro fun _ ρ' j => (h.denumerableIdentity ρ' fun π => .inr (j π) :))

theorem defsVarGt (minAnalyticAt : roleInProof) (wl : SubCondition_3) (hS : lamInProof S) (hn : lamInProof n) {n' a : P → ℕ} (hn' : lamInProof n') (ha : lamInProof a)
    (p : ∀ π, Fin (n' π) → MvPolynomial (Fin (S π).s) ℤ) (hp : ∀ π j, primrecInProof_2 (p π j) ≤ a π) :
    SubmoduleEtaleCoordinatesCondition (fun π => LeadInlCarrier (S π) (n π) ⊕ CardZModCondition (S π)) fun π => ValuationSubmonoidCondition (p π) := by
  have h := minAnalyticAt.defs.var (Γ := .algebraMapIdentity P) fun π => LeadInlCarrier (S π) (n π) ⊕ CardZModCondition (S π)
  have hc : ComapDistinctCondition ((EtaleCoordinates.algebraMapIdentity P).ackBound fun π => LeadInlCarrier (S π) (n π) ⊕ CardZModCondition (S π)) (fun π => LeadInlCarrier (S π) (n π))
      fun _ x => x.2 ∘ .inl := .intro fun _ ρ j => (h.denumerableIdentity ρ fun π => .inl (j π) :)
  have h1 := wl.fderivEqZero_3 (Γ := (EtaleCoordinates.algebraMapIdentity P).ackBound fun π => LeadInlCarrier (S π) (n π) ⊕ CardZModCondition (S π)) p (evalEqUniv_2 hS).s (evalEqUniv_2 hS).r hn'
    ha hp (ptsGt hc) (inrInlGt_2 hc)
  have h2 := minAnalyticAt.cur.ex (Γ := (EtaleCoordinates.algebraMapIdentity P).ackBound fun π => LeadInlCarrier (S π) (n π) ⊕ CardZModCondition (S π)) ((lamInProof.const 2).mul hn)
    (etaleCoordinatesGtSubring minAnalyticAt wl hS hn)
  exact minAnalyticAt.defs.and h1 h2

end

section
variable {k K : Type} [Field k] [Field K] [Algebra k K] {n : ℕ}

theorem injectiveBox : Function.Injective (box (n := n)) := fun _ _ h =>
  Prod.ext (Fin.ext (DFunLike.congr_fun h 0)) (Fin.ext (DFunLike.congr_fun h 1))

theorem coeffGtProd (a : Fin (n + 1) × Fin (n + 1) → k) (z : Fin 2 → K) :
    aeval z (∑ t, monomial (box t) (a t)) = ∑ t, a t • (z 0 ^ (t.1 : ℕ) * z 1 ^ (t.2 : ℕ)) := by
  rw [map_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [aeval_monomial, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two, Algebra.smul_def]
  rfl

theorem monomialIdentity_44 (a : Fin (n + 1) × Fin (n + 1) → k) (t) :
    (∑ t, monomial (box t) (a t) : MvPolynomial (Fin 2) k).coeff (box t) = a t := by
  simp [coeff_monomial, injectiveBox.eq_iff]

theorem modelGtCoeff {z : Fin 2 → K} {G : MvPolynomial (Fin 2) k} (h : SmoothCurve.CoeffConditionCondition n z G) :
    ModelInProof (fun t : Fin (n + 1) × Fin (n + 1) => G.coeff (box t)) z := by
  have e : G = ∑ t : Fin (n + 1) × Fin (n + 1), monomial (box t) (G.coeff (box t)) := by
    ext μ
    by_cases hμ : ∃ t : Fin (n + 1) × Fin (n + 1), box t = μ
    · obtain ⟨t, rfl⟩ := hμ
      rw [monomialIdentity_44]
    · have h0 : G.coeff μ = 0 := by
        by_contra h0
        have h1 (j) : μ j ≤ n := (monomial_le_degreeOf j (mem_support_iff.mpr h0)).trans
          ((degreeOf_le_totalDegree G j).trans h.2.2.2)
        exact hμ (boxEqM μ (h1 0) (h1 1))
      push Not at hμ
      simp [h0, coeff_monomial, hμ]
  refine ⟨fun h0 => h.2.1 ?_, ?_⟩
  · rw [e]
    exact Finset.sum_eq_zero fun t _ => by rw [show G.coeff (box t) = 0 from congrFun h0 t, map_zero]
  · rw [← coeffGtProd, ← e]
    exact h.2.2.1

variable {S : DepTauCardDepData}

theorem coreCountable [IrreducibleSubmoduleCondition k K] (caImpl : SupportMonomialCondition) (c : LeadInlCarrier S n → k) {z : Fin 2 → K} {X : Frame k K}
    {e : ∀ w, Fin (dim S.g w) → K} (hf : DistCondition S.g S.n₀ S.n₁ S.L S.L z X (pts c) e) : {t | Core c X e t}.Countable := by
  rcases Set.eq_empty_or_nonempty {t | Core c X e t} with h | ⟨_, f, Q, o, -⟩
  · rw [h]
    exact Set.countable_empty
  obtain ⟨Z, hZImpl⟩ := caImpl k K S.g S.n₀ S.n₁ S.m S.s S.r S.L S.L S.L' S.L₁ z X _ e (inrInl_28 c) hf o.low.2.2.2 o.valuationBound_2.2.1
    o.valuationBound_2.2.2 _ _ o.basis.1 o.basis.2
  let T := Subfield.closure ((Z : Set k) ∪ Set.range c)
  have hT : (T : Set k).Countable := Cardinal.le_aleph0_iff_set_countable.mp
    ((Subfield.cardinalMk_closure_le_max _).trans (max_le (Cardinal.le_aleph0_iff_set_countable.mpr
      (Z.countable_toSet.union (Set.countable_range c))) le_rfl))
  have hc (i) : c i ∈ T := Subfield.subset_closure (.inr ⟨i, rfl⟩)
  refine (Set.countable_pi fun _ : CardZModCondition S => hT).mono ?_
  rintro _ ⟨f', Q', o', rfl⟩ i
  refine coord_mem (hZImpl T (fun a ha => Subfield.subset_closure (.inl ha)) S.A _ (differentiableAtEqToP c) S.M S.M' S.M₁ S.σ S.σ' S.σ₁
    _ _ _ _ _ (fun _ => hc _) (fun ν w i j => ?_) (existsMvPolynomialIdeal c X e f' Q') rfl o').1 i
  unfold differentiableAtEqToP
  split_ifs
  exacts [hc _, T.zero_mem]

theorem subringCountable [IrreducibleSubmoduleCondition k K] (caImpl : SupportMonomialCondition) (relIndexNeZero : CoeffFrameCondition) (c : LeadInlCarrier S n → k) (z : Fin 2 → K) :
    {t | subringInProof_3 c t z}.Countable := by
  obtain ⟨h1, h2⟩ := relIndexNeZero k K z S.g S.n₀ S.n₁ S.L S.s
  refine (h1.biUnion fun X _ => ((h2 X).2 (pts c)).biUnion (t := fun f _ => {t | Core c X (inlMemCone f) t}) ?_).mono ?_
  · rintro _ ⟨e, hf, rfl⟩
    rw [coreIdentity_8]
    exact coreCountable caImpl c hf
  · rintro t ⟨-, X, e, hf, ht⟩
    obtain ⟨j, l, l', -, -, hx⟩ := hf.x
    refine Set.mem_iUnion₂.mpr ⟨X, ⟨j, l, l', hx⟩, Set.mem_iUnion₂.mpr ⟨_, ⟨e, hf, rfl⟩, ?_⟩⟩
    rwa [coreIdentity_8]

theorem totalDegreeEqZero (minAnalyticAt : roleInProof) (wl : SubCondition_3) (caImpl : SupportMonomialCondition) (relIndexNeZero : CoeffFrameCondition) {n' : ℕ} (p : Fin n' → MvPolynomial (Fin S.s) ℤ) :
    ValFrameCondition Sum.inl (ValuationSubmonoidCondition (n := n) p) := by
  intro c
  by_cases h0 : (fun i => c (.inl i)) = 0
  · refine Set.countable_empty.mono ?_
    rintro y ⟨⟨-, C, -, h, -⟩, rfl⟩
    exact h.1 h0
  obtain ⟨m, T, hT⟩ := minAnalyticAt.cur.list (∑ t, monomial (box t) (c (.inl t))) fun h => h0 (funext fun t => by
    have := monomialIdentity_44 (fun i => c (.inl i)) t
    rw [h] at this
    exact this.symm)
  refine (Set.countable_iUnion fun i => (subringCountable caImpl relIndexNeZero c (T i).z).image (Sum.elim c)).mono ?_
  rintro y ⟨⟨-, C, -, h⟩, rfl⟩
  obtain ⟨i, hi⟩ := hT C ((coeffGtProd _ _).trans h.1.2)
  exact Set.mem_iUnion.mpr ⟨i, y ∘ .inr, (hi _ _ (etaleCoordinatesGtSubring (P := Unit) minAnalyticAt wl (.const S) (.const n)) () (⟨⟩, y)).mp h,
    Sum.elim_comp_inl_inr y⟩

end

theorem existsElim_3 (li : Lift) (totalDegreeIffEval : SubalgebraValuationSubringCondition) (arrGt : PushAckBoundCondition) (ta : TangentImpl) {S : DepTauCardDepData} {n n' : ℕ} {K : Type} [Field K]
    [Algebra AlgebraicClosureCarrier K] [IrreducibleSubmoduleCondition AlgebraicClosureCarrier K] {p : Fin n' → MvPolynomial (Fin S.s) ℤ} {c : LeadInlCarrier S n → AlgebraicClosureCarrier} {t : CardZModCondition S → AlgebraicClosureCarrier}
    {z : Fin 2 → K} (hz : adjoin AlgebraicClosureCarrier (Set.range z) = ⊤) (ht : LinearIndependentAevalCondition p (pts c) (inrInl_28 c)) (h : subringInProof_3 c t z) :
    ∃ σ : AlgebraicClosureCarrier →+* ℂ, ValuationSubmonoidCondition p (σ ∘ Sum.elim c t) := by
  obtain ⟨hm, X, e, hf, f, Q, o, rfl⟩ := h
  obtain ⟨σ, C, j, X', sp, h1, h2, hl, hs, h3, -⟩ := li K z X hz
  obtain ⟨h4, h5⟩ := h3 n _ hm
  have h6Impl := totalDegreeIffEval Unit _ AlgebraicClosureCarrier K ℂ _ _ _ hl X (fun _ => X') _ (.of_forall fun _ => h2) hs _ _ _ _ _ z _ _ e hf
  have h7 := arrGt Unit _ AlgebraicClosureCarrier K ℂ _ _ _ hl X (fun _ => X') _ (.of_forall fun _ => h2) hs S _ rfl o
  have h8Impl := (ta AlgebraicClosureCarrier _ _ _ p (pts c) (inrInl_28 c)).2 Unit ℂ _ _ hl.const
  obtain ⟨_, h6Impl, ⟨h7, hMulLeMulOfNonnegLeftIdentity⟩, h8Impl⟩ := (h6Impl.and (h7.and h8Impl)).exists
  have h9Impl : (existsMvPolynomialIdeal c X e f Q).push X' σ j sp = existsMvPolynomialIdeal (σ ∘ c) X' (fun w i => j (e w i)) (j ∘ f) (sp ∘ Q) := by
    unfold existsMvPolynomialIdeal BaseRedAlgebraMapOnFunData.push
    congr 1
    funext ν w i
    obtain ⟨_, h⟩ := (subfieldInProof_3.gramEqDet hl (differentiableAtEqToP c ν w i) (e w)).exists
    refine h.trans (Finset.sum_congr rfl fun l _ => ?_)
    unfold differentiableAtEqToP
    split_ifs <;> simp
  rw [h9Impl] at h7 hMulLeMulOfNonnegLeftIdentity
  refine ⟨σ, h8Impl.mpr ht, C, h5, h4, X', fun w i => j (e w i), h1 ▸ h6Impl, j ∘ f, sp ∘ Q, h7, ?_⟩
  exact ((congrArg coordImpl hMulLeMulOfNonnegLeftIdentity).trans (coordIdentity_5 _ _)).symm

theorem addBound_34 (sp : UnivFilterCondition.ModelCondition) (en : ValFrameConditionCondition_2) (no : SubMatrixLowRelEqCases) : FrameDimCondition_4 fun k _ _ _ _ g n₀ n₁ m s r L L' L₁ X b e u =>
    ∀ (A : ℕ) (q : Fin g → k) (c : Fin g → ∀ w, Matrix (Fin (dim g w)) (Fin (dim g w)) k),
    (∀ ν, q ν ≠ 0 ∧ ∀ w ∈ toNNRealIdentity n₀ n₁, (c ν w).det ≠ 0) → ∃ M ≤ s * s * (L + 1) * asIdealEqP X,
      ∃ M' ≤ s * s * (L' + 1) * asIdealEqP X, ∃ M₁ ≤ s * s * (L₁ + 1) * asIdealEqP X, ∃ σ σ' σ₁ f f₁ Q Q' Q₁,
        BaseRedAlgebraMapOnFunData.InjOnSubmoduleCondition (S := ⟨g, n₀, n₁, A, m, s, r, M, M', M₁, L, L', L₁, σ, σ', σ₁⟩)
          ⟨X, b, u, q, fun ν w i => ∑ j, c ν w i j • e w j, f, f₁, Q, Q', Q₁⟩ := by
  intro k K _ _ _ _ g n₀ n₁ m s r N L L' L₁ z X b e u hf hm hL' hL₁ A q c hc
  obtain ⟨M, hM, Q, hQ⟩ := en k K X s b hf.branch L
  obtain ⟨M', hM', Q', hQ'⟩ := en k K X s b hf.branch L'
  obtain ⟨M₁, hM₁, Q₁, hQ₁⟩ := en k K X s b hf.branch L₁
  obtain ⟨⟨f₁, h₁⟩, h⟩ := submoduleEqLinearMap sp X hf.genusImpl hf.low.1
  obtain ⟨f, h⟩ := h m hm
  obtain ⟨σ', f', a1, a2⟩ := (no k K X s b hf.branch L' m M' Q' _ f (by omega) hL' hQ' (BijectiveOfRealCondition.zModIff h) h).1
  obtain ⟨σ₁, f₁', b1Impl, b2Impl⟩ := (no k K X s b hf.branch L₁ 1 M₁ Q₁ _ f₁ one_pos hL₁ hQ₁ (BijectiveOfRealCondition.zModIff h₁) h₁).1
  have hw := (wBound n₀ n₁).2.2.2.2
  have n2Impl (f : Fin (dim g (2 * n₀ + n₁ + 1)) → K) (h : BijectiveOfRealCondition X _ f) :=
    no k K X s b hf.branch L _ M Q _ f (Nat.succ_pos _) hf.valuationBound_2.1 hQ (BijectiveOfRealCondition.zModIff h) h
  obtain ⟨σ, e', c1, c2⟩ := (n2Impl _ (hf.basis _ hw).1).1
  have hb (ν w) (hw : w ∈ toNNRealIdentity n₀ n₁) := BijectiveOfRealCondition.mul (hf.basis w hw).1 ((hc ν).2 w hw)
  exact ⟨M, hM, M', hM', M₁, hM₁, σ, σ', σ₁, f', f₁', Q, Q', Q₁, ⟨hf.low.1, hf.low.2.1, hf.low.2.2, hm⟩, hf.genusImpl,
    hf.branch, ⟨hQ, hQ', hQ₁⟩, ⟨hf.valuationBound_2.1, hL', hL₁⟩, fun ν => ⟨(hc ν).1, ((n2Impl _ (hb ν _ hw)).2 σ e' c1 c2).1, hb ν⟩,
    ⟨a1, b1Impl⟩, a2, b2Impl⟩

end Arithmetic.EffectiveFormImpl.LamMvPolynomialCondition
