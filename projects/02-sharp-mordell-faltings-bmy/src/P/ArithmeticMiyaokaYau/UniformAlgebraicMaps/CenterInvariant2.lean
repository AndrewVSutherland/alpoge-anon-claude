import P.ArithmeticMiyaokaYau.BranchFrames.AddBound
import P.ArithmeticMiyaokaYau.BranchFrames.BranchFinish

noncomputable section

namespace Arithmetic.EffectiveFormImpl

open Module FunctionFieldCurves IntermediateField DynamicalSetting Parshin Parshin.DataImpl Parshin.UnivFilterCondition
open Parshin.SpecialisationHeights (avImpl)
open scoped Classical

namespace LamMvPolynomialCondition

structure IdealIndRenameBindData where
  S : DepTauCardDepData
  (n J a n' : ℕ)
  (A₀ ε : ℝ)
  p : Fin n' → MvPolynomial (Fin S.s) ℤ
  hp : ∀ j, primrecInProof_2 (p j) ≤ a
  le : S.s ≤ S.L ∧ S.r ≤ S.L ∧ n' ≤ S.L ∧ S.L' ≤ S.L * S.m * S.L + S.L
  le' : S.M ≤ S.L * S.L * (S.L + 1) * S.L ∧ S.M' ≤ S.L * S.L * (S.L' + 1) * S.L ∧ S.M₁ ≤ S.L * S.L * (S.L₁ + 1) * S.L

def IdealIndRenameBindData.centerInvariant (π : IdealIndRenameBindData) : ℕ × ℝ × AbsInvData :=
  (π.S.g + π.n + π.S.n₀ + π.S.n₁ + π.S.A + π.S.L + π.S.L₁ + π.J + π.S.m + π.a, π.A₀, inlEqOne π.ε)

instance : CardNatAbsCondition IdealIndRenameBindData := ⟨fun π => sz π.centerInvariant⟩

def IdealIndRenameBindData.oneInProof (π : IdealIndRenameBindData) : ℝ := π.ε / (Nat.card (LeadInlCarrier π.S π.n) * (π.A₀ + 1) + 1)

theorem lamGt_29 : lamInProof IdealIndRenameBindData.S ∧ lamInProof IdealIndRenameBindData.n ∧ lamInProof IdealIndRenameBindData.J ∧ lamInProof IdealIndRenameBindData.a ∧ lamInProof IdealIndRenameBindData.n' ∧ lamInProof fun π : IdealIndRenameBindData => π.oneInProof⁻¹ := by
  have k : lamInProof IdealIndRenameBindData.centerInvariant := lamInProof.id' (α := IdealIndRenameBindData)
  have t {f : IdealIndRenameBindData → ℕ} (h : ∀ π : IdealIndRenameBindData, f π ≤ π.S.g + π.n + π.S.n₀ + π.S.n₁ + π.S.A + π.S.L + π.S.L₁ + π.J + π.S.m +
    π.a) : lamInProof f := k.computableGt.lamInProof_2 h
  have L : lamInProof fun π : IdealIndRenameBindData => π.S.L := t fun _ => by omega
  have L₁ : lamInProof fun π : IdealIndRenameBindData => π.S.L₁ := t fun _ => by omega
  have m : lamInProof fun π : IdealIndRenameBindData => π.S.m := t fun _ => by omega
  have L' : lamInProof fun π : IdealIndRenameBindData => π.S.L' := lamInProof.lamInProof_2 (by fun_prop) fun π => π.le.2.2.2
  have M : lamInProof fun π : IdealIndRenameBindData => π.S.M := lamInProof.lamInProof_2 (by fun_prop) fun π => π.le'.1
  have M' : lamInProof fun π : IdealIndRenameBindData => π.S.M' := lamInProof.lamInProof_2 (by fun_prop) fun π => π.le'.2.1
  have M₁ : lamInProof fun π : IdealIndRenameBindData => π.S.M₁ := lamInProof.lamInProof_2 (by fun_prop) fun π => π.le'.2.2
  have n : lamInProof IdealIndRenameBindData.n := t fun _ => by omega
  have S : lamInProof IdealIndRenameBindData.S := ((((((k.computableGt.add L).add L).add L').add M).add M').add M₁).lamInProof_14 fun π => by
    have := π.le
    rw [addIdentity_277, subalgebraMatrix_2, IdealIndRenameBindData.centerInvariant]
    omega
  refine ⟨S, n, t fun _ => by omega, t fun _ => by omega, L.lamInProof_2 fun π => π.le.2.2.1, ?_⟩
  simp only [IdealIndRenameBindData.oneInProof, inv_div]
  exact (((finFunPropGt S n).2.ofRealIdentity_3.lamGtMul (k.snd.computableGt.lamGtAdd (.const 1))).lamGtAdd (.const 1)).lamGt_10 k.snd.snd

theorem xMemSub {k : Type} [Field k] {S : DepTauCardDepData} (z : PowBoundAddBoundLamSqLeData k S) : z.SubalgebraCondition (⊤ : Subfield k) := by
  simp [PowBoundAddBoundLamSqLeData.SubalgebraCondition, MatrixDimDimData.SubalgebraCondition]

theorem valuationBound_6 (ol : CramerGeneratesSolutionsGlobalData) (minAnalyticAt : roleInProof) (wl : SubCondition_3) (relIndexNeZero : CoeffFrameCondition) (gt : LamCondition_23) (caImpl : SupportMonomialCondition) (addBound_2 : SubringOrderExponentTestData.SubfieldSubalgebraConditionCondition_3)
    (aMemIntermediateField : SubringOrderExponentTestData.MatrixMvPolynomialMatrixZeroLocus) : ∃ B : ℕ → ℕ, lamInProof B ∧ ∀ π : IdealIndRenameBindData, 0 < π.oneInProof → SubringOrderExponentTestData.GenusDimCondition π.S.g π.S.n₀ π.S.n₁ π.S.A →
      ∀ (σ : AlgebraicClosureCarrier →+* ℂ) (c : LeadInlCarrier π.S π.n → AlgebraicClosureCarrier) (z : PowBoundAddBoundLamSqLeData AlgebraicClosureCarrier π.S), ValuationSubmonoidCondition π.p (σ ∘ Sum.elim c (coordImpl z)) →
        PluricanonicalDegree.NumberFieldCondition_2 fun E _ _ _ => ∀ T : Ext E, (∀ i, subalgebraInProof E (c i)) → z.SubalgebraCondition (algebraMap E AlgebraicClosureCarrier).fieldRange →
          submonoidAbsoluteValue T (fun v => z.minIntegralIdentity π.J v) ∧
            -(finrank ℚ E * (π.oneInProof * ht c + B (sz π.centerInvariant))) ≤ T.disjointUnionImpl fun v => z.minIntegralIdentity π.J v := by
  obtain ⟨S, n, J, a, n', erImpl⟩ := lamGt_29
  obtain ⟨C, submoduleMembership_4, hC⟩ := minAnalyticAt.transfer IdealIndRenameBindData (fun π => LeadInlCarrier π.S π.n ⊕ CardZModCondition π.S) (fun π => LeadInlCarrier π.S π.n) (fun _ => .inl)
    (fun π => ValuationSubmonoidCondition π.p) (finFunPropGt S n) (defsVarGt minAnalyticAt wl S n n' a IdealIndRenameBindData.p IdealIndRenameBindData.hp) (fun π => totalDegreeEqZero minAnalyticAt wl caImpl relIndexNeZero π.p) _ IdealIndRenameBindData.oneInProof
    (gt IdealIndRenameBindData _ IdealIndRenameBindData.S (fun π => (cardLeMul π.S).map .inr) IdealIndRenameBindData.J S J) erImpl
  obtain ⟨B, tB, -, hB⟩ := submoduleMembership_4.bound
  refine ⟨B, tB, fun π h0 hn σ c z hR E _ _ _ T hc hz => ?_⟩
  obtain ⟨h1, h2⟩ := hC π h0 (fun L τ hL x ⟨ht, C, _, _, X, e, _, f, Q, o, hx⟩ => by
    simp only [inrEqZ x _ hx]
    refine aMemIntermediateField _ ℂ C.K _ o L τ π.J π.n' π.p hL hn ht ?_
    obtain ⟨n, n0, h⟩ := (addBound_2 ℂ ⊤ _ (existsMvPolynomialIdeal (x ∘ .inl) X e f Q).ackBound π.J (xMemSub _)).1
    have := (ol.term.meanInProof ℂ L ℂ τ hL (.id ℂ)).1 ⊤ _ h
    have h2 := (ol.evalEqPow.spanRange_3.mean L ℂ τ hL).map₂ (fun a _ => (n : ℝ)⁻¹ * a) _ _ (by simp) this this
    simp only [ne_eq, Nat.cast_eq_zero, n0, not_false_eq_true, inv_mul_cancel_left₀] at h2
    exact h2) σ _ hR E T (by
      rintro (i | i)
      exacts [hc i, RingHom.mem_fieldRange.mp (coord_mem hz i)])
  refine ⟨h1, le_trans (neg_le_neg (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))) h2⟩
  exact add_le_add le_rfl ((le_abs_self _).trans (hB π))

end LamMvPolynomialCondition

open LamMvPolynomialCondition Parshin.DataImpl.SubringOrderExponentTestData in
theorem wloHcardHunit : SubConditionLiftCondition_4 := by
  intro ol minAnalyticAt wlo wf wl relIndexNeZero en li gt
  have ⟨k, oneLtValuation, v, hp, t, sp⟩ := ol
  have re := hcardHunit k.aevalEqAlgebraMap v.cardIffValuationIdentity
  have evalIdentity_4 := idealBoundTwo k.aevalEqAlgebraMap v.valuationInProof_4 re (powBoundEvalDistinct k.aevalEqAlgebraMap v re) (twoFin k.aevalEqAlgebraMap v v.valuationInProof_7 (evalIdentityValuation v.poly) re)
  have no := hruleMatrix t.mvPolynomialIffEval evalIdentity_4
  have ce := mulIdentityBranch wlo.1 t evalIdentity_4 (genGenBound k.aevalEqAlgebraMap t re)
  have polynomialMvPolynomial := basCell k.aevalEqAlgebraMap re
  have ta := tangentInProof_2 t.mvPolynomialIffEval
  have injectiveIdentity := disjointUnionUnion v.valuationInProof_4 hp
  have indexDistinct_3 := logHeightLeFinrank_3 t.mvPolynomialIffEval evalIdentity_4 no ce polynomialMvPolynomial injectiveIdentity (powNonnegIInfNonneg k.aevalEqAlgebraMap v.cardIffValuationIdentity t.mvPolynomialIffEval)
  have caImpl := mulIdentityEvalIdentity wlo.1 sp evalIdentity_4 (finParam k.aevalEqAlgebraMap v.cardIffValuationIdentity) no
  obtain ⟨B, tB, hB⟩ := LamMvPolynomialCondition.valuationBound_6 ol minAnalyticAt wl relIndexNeZero gt caImpl (modelAlg t (algMon_2 t) (algMon t (algMon_2 t)))
    (aMemIntermediateField k oneLtValuation wlo.1 wlo.2.2.1 wf ce polynomialMvPolynomial ta (charAlg_2 k.aevalEqAlgebraMap) (evalIdentityMatrixIdentity k.spanRange_3 wlo.2.1 t evalIdentity_4))
  refine ⟨fun x => B (sz x), (tB.comp (lamInProof.size .id')).ofRealIdentity_3, ?_⟩
  intro g n n₀ n₁ A N L₁ J m s n' A₀ ε p hA hn hm hε a ha
  refine ⟨_, rfl, fun F K _ _ _ _ _ _ C L X b e r u f₁ Z V hf hL hV hb hs f hspanImpl => ?_⟩
  have h (c : SubringOrderExponentTestData.FrameDimFixedBranchData g n n₀ n₁ N L₁ J m s r n' A₀ p) (hE : ∀ t, subalgebraInProof c.E (c.a t)) :
      c.l ≤ m * (m - 1) / 2 * c.y + finrank ℚ c.E * (c.V + ε * (c.C.H + 1) +
        (B (sz (g + n + n₀ + n₁ + A + N + L₁ + J + m + a, A₀, inlEqOne ε)) : ℝ) + ε * c.h) := by
    have hN := c.fixed.card
    have hr := c.fderivEqZero_3.1
    obtain ⟨M, hM, M', hM', M₁, hM₁, σ, σ', σ₁, f, f₁, Q, Q', Q₁, hD⟩ := addBound_34 sp en no AlgebraicClosureCarrier c.K g n₀ n₁ m s r N N _ L₁
      c.C.z c.X c.b c.e c.u c.fixed hm (addGePow hN m).1 ((addGePow hN m).2 _ hL) A c.q c.c
      fun ν => ⟨(c.hc ν).1, fun w hw => ((c.hc ν).2 w hw).1⟩
    obtain ⟨h1, h2⟩ := c.upper A M M' M₁ σ σ' σ₁ f f₁ Q Q' Q₁ _ rfl hD
    have le (L : ℕ) : s * s * (L + 1) * asIdealEqP c.X ≤ N * N * (L + 1) * N := by gcongr <;> omega
    let π : IdealIndRenameBindData := ⟨⟨g, n₀, n₁, A, m, s, r, M, M', M₁, N, N * m * N + N, L₁, σ, σ', σ₁⟩, n, J, a, n', A₀, ε, p, ha,
      ⟨by dsimp only; omega, by dsimp only; omega, by dsimp only; omega, le_rfl⟩,
      hM.trans (le _), hM'.trans (le _), hM₁.trans (le _)⟩
    obtain ⟨h3, h4⟩ := BaseRedAlgebraMapOnFunData.swap _ (fun ν w i => ∑ j, differentiableAtEqToP (S := π.S) c.a ν w i j • c.e w j) (fun ν w hw => by
      funext i
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [differentiableAtEqToP, dite_eq_left hw]
      rfl) hD
    obtain ⟨τ, hR⟩ := existsElim_3 li (dimRange sp) (genusLow sp) ta (S := π.S) (c := c.a) (p := p) c.C.finsuppEqAdd.1 c.fderivEqZero_3
      ⟨modelGtCoeff c.C.finsuppEqAdd, c.X, c.e, c.fixed, Sum.elim f f₁, Sum.elim Q (Sum.elim Q' Q₁), h3,
        congrArg coordImpl h4.symm⟩
    obtain ⟨h5, h6Impl, h7⟩ := c.cardNonneg_3 hp (submoduleSpanInProof hp injectiveIdentity) hA
    set κ : ℝ := Fintype.card (SubringOrderExponentTestData.NameSpanChartKindData g n n₀ n₁ s r) * (A₀ + 1) with hκ
    have hValueNonneg_22 : 0 ≤ κ := by positivity
    have he : π.oneInProof = ε / (κ + 1) := by rw [IdealIndRenameBindData.oneInProof, Nat.card_eq_fintype_card]
    obtain ⟨h8Impl, h9Impl⟩ := hB π (he ▸ by positivity) hn τ c.a _ hR c.E c.T hE h1
    rw [← mul_assoc, ← hκ] at h7
    have h10Impl : π.oneInProof * ht c.a ≤ ε * (c.C.H + 1 + c.h) := by
      rw [he, div_mul_eq_mul_div, div_le_iff₀ (by positivity), mul_assoc]
      exact mul_le_mul_of_nonneg_left (h7.trans (by nlinarith)) hε.le
    have h11Impl := mul_le_mul_of_nonneg_left h10Impl (Nat.cast_nonneg (finrank ℚ c.E))
    have h12 := (add_le_add h9Impl le_rfl).trans (h2 h8Impl)
    change _ ≤ _ + _ * (_ + (B (sz π.centerInvariant) : ℝ) + _)
    linarith
  have hbas : BijectiveOfRealCondition X m f := by
    obtain ⟨-, -, h3⟩ := sp.dim AlgebraicClosureCarrier K X m (hf.genusImpl ▸ hf.low.1)
    refine ⟨linearIndependent_iff_card_eq_finrank_span.mpr ?_, hspanImpl⟩
    rw [Set.finrank, hspanImpl, h3 hm, hf.genusImpl, Fintype.card_fin]
  obtain ⟨Z', hZ'⟩ := caImpl AlgebraicClosureCarrier K g n₀ n₁ m s _ N N _ L₁ C.z X b e u hf.top hm (addGePow hf.card m).1
    ((addGePow hf.card m).2 _ hL) f f₁ hbas hV.1
  let a₀ : (Fin (n + 1) × Fin (n + 1)) ⊕ Fin s ⊕ (Fin r × Fin s) → AlgebraicClosureCarrier :=
    Sum.elim (fun t => C.G.coeff (box t)) (Sum.elim b fun t => u t.1 t.2)
  refine ⟨Z' ∪ Z ∪ Finset.univ.image a₀, fun E _ _ _ T c q h' y l hZImpl hc hq hu hy hl hvol hinf hfin => ?_⟩
  have h₀ (i) : subalgebraInProof E (a₀ i) := hZImpl _ (by simp)
  refine h ⟨F, K, E, C, X, b, e, u, T, fun ν w i j => up (c ν w i j), fun ν => up (q ν), h', V, T.disjointUnionImpl y, T.disjointUnionImpl l,
    hf.top, hb, hs, fun ν => ⟨by simpa using (hc ν).1, fun w hw => ⟨?_, ((hc ν).2 w hw).2⟩⟩, hq, hu, ?_⟩ ?_
  · have := (algebraMap E AlgebraicClosureCarrier).map_det (c ν w)
    exact fun h0 => ((hc ν).2 w hw).1 ((map_eq_zero _).mp (this.trans h0))
  · intro A M M' M₁ σ σ' σ₁ f' f₁' Q Q' Q₁ D hD hOSubsetK
    obtain ⟨h1, h2, h3⟩ := hZ' (algebraMap E AlgebraicClosureCarrier).fieldRange (fun a ha => hZImpl a (by simp [ha])) A _ _
      M M' M₁ σ σ' σ₁ f' f₁' Q Q' Q₁ (fun ν => ⟨_, rfl⟩) (fun ν w i j => ⟨_, rfl⟩) D hD hOSubsetK
    subst hD
    have h4 := indexDistinct_3 E T ⟨g, n₀, n₁, A, m, s, r, M, M', M₁, N, N * m * N + N, L₁, σ, σ', σ₁⟩ K _ N J f f₁ Z V y l hOSubsetK
      le_rfl hbas hV (fun a ha => hZImpl a (by simp [ha])) (fun i j => RingHom.mem_fieldRange.mp (h2 i j))
      fun i j => RingHom.mem_fieldRange.mp (h3 i j)
    exact ⟨h1, h4 ⟨⟨hy, hl⟩, hvol, hinf, hfin⟩⟩
  · rintro (t | t | t | t | t)
    exacts [h₀ (.inl t), h₀ (.inr (.inl t)), h₀ (.inr (.inr t)), ⟨_, rfl⟩, ⟨_, rfl⟩]

end Arithmetic.EffectiveFormImpl
