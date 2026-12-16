import P.ArithmeticHyperbolicity.LogGeneralType.CardIdentity

noncomputable section

open MvPolynomial Arithmetic.V.SchemeSetting

namespace Arithmetic.Hyperbolic.Log

namespace IsHomogeneousZeroRenameIsTheory

theorem cardBound_306 {m M : ℕ} {ι : Fin m → Fin M} (hι : Function.Injective ι)
    {S' : Set (Space m)} {S : Set (Space M)} (hS : ∀ y ∈ S', cardBound ι y ∈ S) {L : ℝ}
    {p q : Space m} (h : Chain S' L p q) :
    Chain S L (cardBound ι p) (cardBound ι q) := by
  induction h with
  | refl p c hc =>
    rw [cardBoundIdentity_6 hι]
    exact Chain.refl _ c hc
  | step L p X a c hX hBallMembership_5 ha hc _ ih =>
    rw [cardBoundIdentity_6 hι]
    refine Chain.step L (cardBound ι p) (fun z => cardBound ι (X z)) a c ?_
      (fun z hz => hS _ (hBallMembership_5 z hz)) ha hc ih
    refine differentiableOn_pi.2 fun i => ?_
    by_cases hi : i ∈ Set.range ι
    · obtain ⟨j, rfl⟩ := hi
      simp only [cardBoundIdentity hι]
      exact differentiableOn_pi.1 hX j
    · simp only [cardBoundEqZero _ hi]
      exact differentiableOn_const 0

theorem impCardBound {m M : ℕ} {ι : Fin m → Fin M} (hι : Function.Injective ι)
    {S' Δ' : Set (Space m)} {S Δ : Set (Space M)} (hS : ∀ y ∈ S', cardBound ι y ∈ S)
    (hΔ : ∀ y ∈ S', cardBound ι y ∈ Δ → y ∈ Δ') (h : HyperbolicModulo S Δ) :
    HyperbolicModulo S' Δ' := by
  intro p hp q hq hch
  rcases h _ (hS p hp) _ (hS q hq)
      (fun ε hε => (hch ε hε).imp fun L hL => ⟨hL.1, cardBound_306 hι hS hL.2⟩) with
    ⟨c, hc⟩ | ⟨integerInProof_22, hWeierstrassCurveDistinct_2⟩
  · exact Or.inl ⟨c, injectiveCardBound hι (hc.trans (cardBoundIdentity_6 hι c p).symm)⟩
  · exact Or.inr ⟨hΔ p hp integerInProof_22, hΔ q hq hWeierstrassCurveDistinct_2⟩

variable {k K L : Type} [Field k] [Field K] [Algebra k K] [Field L] [Algebra k L]

theorem mulGt_24 {Y : Model k K} {y : Fin (Y.M + 1) → L} (hy : BombieriLang.AdditiveToMulCondition Y y)
    {a : L} (ha : a ≠ 0) : BombieriLang.AdditiveToMulCondition Y (a • y) := by
  refine ⟨smul_ne_zero ha hy.1, fun G e hG hEvalNeZero => ?_⟩
  rw [Decompose'EqInfiniteUnionTheory.aevalEqAlgebraMap_2 hG, hy.2 G e hG hEvalNeZero, mul_zero]

theorem offBoundary {m s d : ℕ} {g : Fin s → MvPolynomial (Fin (m + 1)) k}
    (hg : ∀ l, (g l).IsHomogeneous d) {y : Fin (m + 1) → L} {O : ValuationSubring L}
    (h : OffBoundary g d y O)
    {a : L} (ha : a ≠ 0) : OffBoundary g d (a • y) O := by
  intro b hb logHeightLeNum
  have hb' : y b ≠ 0 := fun h0 => hb (by simp [h0])
  obtain ⟨l, hl⟩ := h b hb' fun i => by
    have := logHeightLeNum i
    simpa only [Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ ha] using this
  refine ⟨l, ?_⟩
  rwa [Decompose'EqInfiniteUnionTheory.aevalEqAlgebraMap_2 (hg l), Pi.smul_apply, smul_eq_mul, mul_pow,
    mul_div_mul_left _ _ (pow_ne_zero d ha)]

theorem offBoundaryGtMvPolynomial {F : Type} [Field F] [Algebra k F] (V : ProjVariety F) {m s d : ℕ}
    {ι : Fin (m + 1) → Fin (V.M + 1)} (hι : Function.Injective ι)
    (hS : ∀ i, X i ∉ V.ideal ↔ i ∈ Set.range ι)
    (g : Fin s → MvPolynomial (Fin (V.M + 1)) k) {x : Fin (V.M + 1) → F} (hx : V.IsPointInProof x)
    {O : ValuationSubring F} (h : OffBoundary g d x O) :
    OffBoundary (fun l => mvPolynomialInProof_452 ι (map (algebraMap k F) (g l))) d (x ∘ ι) O := by
  intro b hb logHeightLeNum
  obtain ⟨l, hl⟩ := h (ι b) hb fun i => by
    by_cases hi : i ∈ Set.range ι
    · obtain ⟨j, rfl⟩ := hi
      exact logHeightLeNum j
    · rw [valueEqZero_496 V hS hx hi, zero_div]
      exact zero_mem O
  refine ⟨l, ?_⟩
  rwa [aevalIdentity_383 hι, cardBoundEqX V hS hι hx, aeval_map_algebraMap]

end IsHomogeneousZeroRenameIsTheory

open IsHomogeneousZeroRenameIsTheory in
theorem subsetFiniteEmpty_3 : ArithmeticHyperbolicCondition_53 := by
  intro hBoundaryEqCanonicalHeights hC seqInProof k _ _ _ N s d G H g hk hGH hg hhyp F _ _ _ T
  rcases N with _ | M
  · refine Set.Finite.subset Set.finite_empty fun x _ => ?_
    exact x.rep_nonzero (Subsingleton.elim _ _)
  by_contra hinf
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap k F).injective
  obtain ⟨V, hM, n, Q, hn, htrImpl, hQP, hQ⟩ := hC F M _ hinf
  subst hM
  have key : ∀ (P : MvPolynomial (Fin (V.M + 1)) F) (e : ℕ), P.IsHomogeneous e →
      ((∀ x ∈ Q, aeval x.rep P = 0) ↔ P ∈ V.ideal) := by
    intro P e hP
    have h := (hQ P e hP).1
    rwa [RenameIdRepNonzeroTheory.renameEqG] at h
  have hQV : ∀ x ∈ Q, V.IsPointInProof x.rep := fun x hx =>
    isPoint_2 V x.rep_nonzero fun P e hP hIntermediateFieldIdentity => (key P e hP).2 hIntermediateFieldIdentity x hx
  obtain ⟨m, ι, hι, hS⟩ : ∃ (m : ℕ) (ι : Fin (m + 1) → Fin (V.M + 1)),
      Function.Injective ι ∧ ∀ i, X i ∉ V.ideal ↔ i ∈ Set.range ι := by
    classical
    obtain ⟨b, hb⟩ := V.relevant
    set S := Finset.univ.filter fun i : Fin (V.M + 1) => X i ∉ V.ideal
    obtain ⟨m, hm⟩ : ∃ m, S.card = m + 1 :=
      Nat.exists_eq_succ_of_ne_zero (Finset.card_ne_zero.2 ⟨b, by simp [S, hb]⟩)
    refine ⟨m, S.orderEmbOfFin hm, (S.orderEmbOfFin hm).injective, fun i => ?_⟩
    rw [Finset.range_orderEmbOfFin]
    simp [S]
  let φ : F →ₐ[k] ℂ := IsAlgClosed.lift
  let _ : Algebra F ℂ := φ.toRingHom.toAlgebra
  have : IsScalarTower k F ℂ := IsScalarTower.of_algebraMap_eq fun a => (φ.commutes a).symm
  have hGNotMemIdeal : ∀ f ∈ G, map (algebraMap k F) f ∈ V.ideal := by
    intro f hf
    obtain ⟨e, he⟩ := hGH f (Or.inl hf)
    refine (key _ e (he.map _)).1 fun x hx => ?_
    rw [aeval_map_algebraMap]
    exact (hQP hx).1 f hf
  obtain ⟨x₀, hx₀⟩ := (hQ 0 0 (isHomogeneous_zero _ _ _)).2.2.nonempty
  obtain ⟨h, hH, hRepNonzero⟩ := (hQP hx₀).2.1
  obtain ⟨e, he⟩ := hGH h (Or.inr hH)
  have hDistLeMul : map (algebraMap k F) h ∉ V.ideal := fun hm => hRepNonzero (by
    rw [← aeval_map_algebraMap F]
    exact (key _ e (he.map _)).2 hm x₀ hx₀)
  obtain ⟨l₀, hl₀⟩ : ∃ l, map (algebraMap k F) (g l) ∉ V.ideal := by
    obtain ⟨b, hb⟩ : ∃ b, x₀.rep b ≠ 0 := by
      by_contra hcon
      push Not at hcon
      exact x₀.rep_nonzero (funext hcon)
    obtain ⟨l, hl⟩ := (hQP hx₀).2.2 ⊤ (fun c _ => ValuationSubring.mem_top c) b hb
      fun i => ValuationSubring.mem_top _
    refine ⟨l, fun hm => ?_⟩
    have h0 : aeval x₀.rep (g l) = 0 := by
      rw [← aeval_map_algebraMap F]
      exact (key _ d ((hg l).map _)).2 hm x₀ hx₀
    rw [h0, zero_div, map_zero] at hl
    simp at hl
  let Y := cardIdentity V hS
  let g' : Fin s → MvPolynomial (Fin (m + 1)) F := fun l =>
    mvPolynomialInProof_452 ι (map (algebraMap k F) (g l))
  let G' : MvPolynomial (Fin (m + 1)) F := mvPolynomialInProof_452 ι (map (algebraMap k F) h)
  have hg' : ∀ l, (g' l).IsHomogeneous d := fun l => mvPolynomialIsHomogeneous_28 hι ((hg l).map _)
  have hIsHomogeneousIdentity : G'.IsHomogeneous e := mvPolynomialIsHomogeneous_28 hι (he.map _)
  have hHgIdentity : ∃ l, aeval Y.x (g' l) ≠ 0 :=
    ⟨l₀, fun h0 =>
      hl₀ ((aevalIffIdeal_2 V hS hι ((hg l₀).map _)).1 h0)⟩
  have hMulZeroDistinct : aeval Y.x G' ≠ 0 := fun h0 =>
    hDistLeMul ((aevalIffIdeal_2 V hS hι (he.map _)).1 h0)
  have hmodImpl : HyperbolicModulo
      {y : Space (Y.M + 1) | BombieriLang.AdditiveToMulCondition Y y ∧ ∃ l, aeval y (g' l) ≠ 0}
      {y | aeval y G' = 0} := by
    refine impCardBound hι ?_ ?_ hhyp
    · rintro y ⟨hy, l, hl⟩
      have hP := isPointCardBound V hS hι hy
      refine ⟨hP.1, fun f hf => ?_, l, ?_⟩
      · have := hP.2 _ (hGNotMemIdeal f hf)
        rwa [aeval_map_algebraMap] at this
      · rwa [aevalIdentity_383 hι, aeval_map_algebraMap] at hl
    · rintro y - hΔ
      change aeval y G' = 0
      rw [aevalIdentity_383 hι, aeval_map_algebraMap]
      exact hΔ h hH
  have hGT := seqInProof F V.functionFieldInProof Y n s d e g' G' hn htrImpl hg' hHgIdentity hIsHomogeneousIdentity hMulZeroDistinct hmodImpl
  have hF : (⊤ : IntermediateField ℚ F).FG :=
    RepNonzeroFgTopTheory.intermediateFieldInProof_41 k F hk
  obtain ⟨G'', e'', hGEInProof_2, hGEInProof, hfin⟩ := hBoundaryEqCanonicalHeights F V.functionFieldInProof Y n s d g' hn hF hg' hHgIdentity hGT
  have hfin' := hfin F T (IntermediateField.fg_top F F)
  classical
  let π : Projectivization F (Fin (V.M + 1) → F) → Projectivization F (Fin (m + 1) → F) :=
    fun x => if hx : x.rep ∘ ι = 0 then
      Projectivization.mk F (fun _ => 1) fun h1 => one_ne_zero (congrFun h1 0)
    else Projectivization.mk F (x.rep ∘ ι) hx
  have hAevalEqBy_4 : {x ∈ Q | aeval (x.rep ∘ ι) G'' ≠ 0}.Finite := by
    refine Set.Finite.of_injOn (f := π) ?_ ?_ hfin'
    · rintro x ⟨hx, hx0⟩
      have hxp := cardIdentity_59 V hS hι (hQV x hx)
      obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep F (x.rep ∘ ι) hxp.1
      have hπ : π x = Projectivization.mk F (x.rep ∘ ι) hxp.1 := by simp [π, hxp.1]
      rw [hπ]
      change _ ∧ _ ∧ _
      rw [← ha, Units.smul_def]
      refine ⟨mulGt_24 hxp a.ne_zero, ?_, fun O hO => ?_⟩
      · rw [Decompose'EqInfiniteUnionTheory.aevalEqAlgebraMap_2 hGEInProof_2]
        exact mul_ne_zero (pow_ne_zero _ a.ne_zero) hx0
      · exact offBoundary hg'
          (offBoundaryGtMvPolynomial V hι hS g (hQV x hx) ((hQP hx).2.2 O hO)) a.ne_zero
    · rintro x ⟨hx, -⟩ x' ⟨hx', -⟩ hxx
      have hp := cardIdentity_59 V hS hι (hQV x hx)
      have hp' := cardIdentity_59 V hS hι (hQV x' hx')
      have hπ : π x = Projectivization.mk F (x.rep ∘ ι) hp.1 := by simp [π, hp.1]
      have hπ' : π x' = Projectivization.mk F (x'.rep ∘ ι) hp'.1 := by simp [π, hp'.1]
      rw [hπ, hπ'] at hxx
      obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff F _ _ hp.1 hp'.1).1 hxx
      rw [← Projectivization.mk_rep x, ← Projectivization.mk_rep x']
      refine (Projectivization.mk_eq_mk_iff F _ _ x.rep_nonzero x'.rep_nonzero).2 ⟨a, ?_⟩
      calc a • x'.rep = a • cardBound ι (x'.rep ∘ ι) := by
            rw [cardBoundEqX V hS hι (hQV x' hx')]
        _ = cardBound ι (a • (x'.rep ∘ ι)) := by
            rw [Units.smul_def, Units.smul_def, cardBoundIdentity_6 hι]
        _ = cardBound ι (x.rep ∘ ι) := by rw [ha]
        _ = x.rep := cardBoundEqX V hS hι (hQV x hx)
  have hAevalEqBy_16 : {x ∈ Q | aeval x.rep (rename ι G'') = 0}.Infinite := by
    intro hfz
    refine (hQ 0 0 (isHomogeneous_zero _ _ _)).2.2 ((hfz.union hAevalEqBy_4).subset fun x hx => ?_)
    by_cases h0 : aeval (x.rep ∘ ι) G'' = 0
    · exact Or.inl ⟨hx, by rwa [aeval_rename]⟩
    · exact Or.inr ⟨hx, h0⟩
  have hallImpl := (hQ (rename ι G'') e'' hGEInProof_2.rename_isHomogeneous).2.1 hAevalEqBy_16
  have hAevalIdentity_4 := (key _ e'' hGEInProof_2.rename_isHomogeneous).1 hallImpl
  exact hGEInProof ((aevalIffRename V hS hι hGEInProof_2).2 hAevalIdentity_4)

end Arithmetic.Hyperbolic.Log
