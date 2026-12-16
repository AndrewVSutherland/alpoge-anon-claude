import P.ArithmeticMiyaokaYau.BranchFrames.Box2
import P.ArithmeticMiyaokaYau.BranchFrames.BranchInt

noncomputable section

namespace Arithmetic.EffectiveFormImpl.LamNumberFieldCondition

open Module FunctionFieldCurves IntermediateField DynamicalSetting Parshin Parshin.DataImpl Parshin.UnivFilterCondition DefsEquivFunOnFiniteSymmApplyApplyTheory Parshin.SlopeInequality.MatrixAddRightEmbeddingData
open scoped Classical

abbrev FamElimInrDepNilData (r M : ℕ) : Type := Fin r × Fin M ⊕ Fin r × Fin M

section
variable {k K : Type} [Field k] [Field K] [Algebra k K] {r M : ℕ}

def Dual (X : Frame k K) (Q : Fin M → PlaceImpl k K) (w : ℕ) (σ : Fin r → Fin M) (A : FamElimInrDepNilData r M → k) (f : Fin r → K) :
    Prop := BijectiveOfRealCondition X w f ∧ (∀ t : Fin r × Fin r, A (.inl (t.1, σ t.2)) = (if t.1 = t.2 then 1 else 0 : ℕ)) ∧
  (∀ t, A (.inl t) = (Q t.2).val (f t.1)) ∧ ∀ t, A (.inr t) = (Q t.2).val (X.D (f t.1))

variable {X : Frame k K} {Q : Fin M → PlaceImpl k K} {w : ℕ} {σ : Fin r → Fin M} {A A' : FamElimInrDepNilData r M → k} {f f' : Fin r → K}

theorem Dual.mvPolynomialIdentity (h : Dual X Q w σ A f) : (valuationBound_9 Q f).submatrix id σ = 1 := by
  ext i j
  refine (h.2.2.1 (i, σ j)).symm.trans ((h.2.1 (i, j)).trans ?_)
  simp [Matrix.one_apply]

variable [IrreducibleSubmoduleCondition k K] {s L : ℕ} {b : Fin s → k} (hb : AnalyticOnNhdSubfieldCondition X b) (hw : 0 < w) (hL : AtTopMeasureCondition X s w L)
  (hQ : Set.range Q = normLePow X b L)
include hb hw hL hQ

theorem Dual.isomorphicImpl (evalIdentity_4 : PointsImpl) (h : Dual X Q w σ A f) (h' : Dual X Q w σ A' f') : A = A' := by
  choose g hg using fun i => (Submodule.mem_span_range_iff_exists_fun k).1 (h.1.2 ▸ BijectiveOfRealCondition.zModIff h'.1 i)
  have e := ((evalIdentity_4 k K X s b hb L w M Q r f hw hL hQ (BijectiveOfRealCondition.zModIff h.1)).2.1 r (.of g)).1
  simp only [Matrix.of_apply, hg] at e
  have e1 : Matrix.of g = 1 := by
    rw [← h'.mvPolynomialIdentity, e, Matrix.submatrix_mul _ _ id id σ Function.bijective_id, h.mvPolynomialIdentity]
    simp
  obtain rfl : f = f' := funext fun i => by
    have this (j : Fin r) : g i j = if i = j then 1 else 0 := (congrFun (congrFun e1 i) j).trans Matrix.one_apply
    simp [← hg i, this]
  funext t
  rcases t with t | t
  exacts [(h.2.2.1 t).trans (h'.2.2.1 t).symm, (h.2.2.2 t).trans (h'.2.2.2 t).symm]

theorem isIntegralDistinct_2 (no : DataImpl.SubMatrixLowRelEqCases) (h : BijectiveOfRealCondition X w f) : ∃ (σ : Fin r → Fin M) (A : FamElimInrDepNilData r M → k) (f : Fin r → K),
    Dual X Q w σ A f := by
  obtain ⟨σ, f, h1, h2⟩ := (no k K X s b hb L w M Q r f hw hL hQ (BijectiveOfRealCondition.zModIff h) h).1
  refine ⟨σ, Sum.elim (fun t => (Q t.2).val (f t.1)) fun t => (Q t.2).val (X.D (f t.1)), f, h1, fun t => ?_,
    fun _ => rfl, fun _ => rfl⟩
  refine (congrFun (congrFun h2 t.1) t.2).trans ?_
  simp [Matrix.one_apply]

omit hb hL hQ in
theorem Dual.lift (sp : UnivFilterCondition.ModelCondition) {k' K' : Type} [Field k'] [Field K'] [Algebra k' K'] [IrreducibleSubmoduleCondition k' K']
    {φ : k →+* k'} {j : K →+* K'} {X' : Frame k' K'} {pl : PlaceImpl k K → PlaceImpl k' K'} (hx : X'.x = j X.x)
    (hl : subfieldInProof_3 (pure () : Ultrafilter Unit) (F := fun _ => K') (fun _ => φ) fun _ => j)
    (hσ : SubringIsHomogeneousOneData (pure () : Ultrafilter Unit) (F := fun _ => K') (fun _ => φ) (fun _ => j) fun _ => pl)
    (hg : 2 ≤ genusImpl k K) (h : Dual X Q w σ A f) :
    Dual X' (fun i => pl (Q i)) w σ (fun t => φ (A t)) fun i => j (f i) := by
  have val (P) (u : K) : (pl P).val (j u) = φ (P.val u) := (hσ.val P u).exists.choose_spec
  have aevalEqPolynomial (u : K) : X'.D (j u) = j (X.D u) := by
    have : X'.D (j u) = j (X.D u) * X'.D (j X.x) :=
      (sp.deriv _ _ _ _ _ _ _ _ hl X (fun _ => X'.D) u).exists.choose_spec
    rwa [← hx, X'.hD, mul_one] at this
  exact ⟨((sp.formsImpl _ _ _ _ _ _ _ _ hl X (fun _ => X') _ (.of_forall fun _ => hx) hσ w).2 hg hw r f
    h.1).exists.choose_spec,
      fun t => by simp only [h.2.1 t, map_natCast], fun t => by simp only [h.2.2.1 t, val],
      fun t => by simp only [h.2.2.2 t, aevalEqPolynomial, val]⟩

end

theorem submoduleGtDual (minAnalyticAt : roleInProof) (wl : SubCondition_3) {Γ : EtaleCoordinates} {C X s b} {r M : Γ.P → ℕ} (w : ℕ) {A Q}
    (σ : ∀ π, Fin (r π) → Fin (M π)) (h : EtaleCoordinatesFrameCurParData Γ C X s b) (hr : lamInProof r) (hM : lamInProof M)
    (hA : ComapDistinctCondition Γ (fun π => FamElimInrDepNilData (r π) (M π)) A) (hQ : ComapDistinctCondition_3 Γ C (fun π => Fin (M π)) Q) :
    submoduleInProof_43 Γ fun π x => ∃ f, Dual (X π x) (Q π x) w (σ π) (A π x) f := by
  obtain ⟨g, tg, hg⟩ := minAnalyticAt.fn.modelCondition h.cur
  obtain ⟨e, mapMulMulNeZeroEq, he⟩ := h.x.1
  refine minAnalyticAt.fn.ex (W := fun π => Fin (r π)) (R := fun π x f => Dual (X π x) (Q π x) w (σ π) (A π x) f)
    (fun π => w * (2 * g π + 2 * e π)) h.cur (by fun_prop) (fun π x f hf => ⟨f, fun i => ?_, hf⟩) fun Γ' ρ f hf => ?_
  · refine ((minAnalyticAt.form ℂ _).form _ w _ (BijectiveOfRealCondition.zModIff hf.1 i)).trans ?_
    have := hg π x
    have := he π x
    gcongr
  have p := pull h ρ
  have fr := FormsNcardCondition.fin (hr.comp ρ.powDvdIdeal)
  have ptsImage := FormsNcardCondition.fin (hM.comp ρ.powDvdIdeal)
  refine minAnalyticAt.defs.and (wl.basis p (.const w) (hr.comp ρ.powDvdIdeal) hf) (minAnalyticAt.defs.and
    (minAnalyticAt.defs.encodeInProof (fr.inlMemInr fr) fun Γ'' υ t => minAnalyticAt.matrixGtCoeff.eq ((hA.pull ρ).denumerableIdentity υ fun π => .inl ((t π).1, σ _ (t π).2))
      (minAnalyticAt.matrixGtCoeff.nat ((lamInProof.const 1).lamInProof_2 fun π => by split_ifs <;> simp)))
    (minAnalyticAt.defs.and (submoduleIdentity_90 minAnalyticAt p.cur fr ptsImage (intermediateFieldGt (hA.pull ρ) fun _ t => .inl t) (hQ.pull ρ) hf)
      (submoduleIdentity_90 minAnalyticAt (f := fun π x i => (X _ (ρ.pt x)).D (f π x i)) p.cur fr ptsImage (intermediateFieldGt (hA.pull ρ) fun _ t => .inr t)
        (hQ.pull ρ) (ComapDistinctCondition_2.intro fun Γ'' υ i => minAnalyticAt.fn.aevalEqPolynomial (p.cur.pull υ) (p.x.pull υ) (hf.denumerableIdentity υ i)))))

structure IdealIndRenameBindData where
  (g n N s M : ℕ)
  ε : ℝ
  σ₁ : Fin g → Fin M
  σ₂ : Fin (dim g 2) → Fin M
  σ₃ : Fin (dim g 7) → Fin M
  σ₄ : Fin (dim g 17) → Fin M

instance : CardNatAbsCondition IdealIndRenameBindData := ⟨fun π => π.g + π.n + π.N + π.s + π.M + sz π.ε⁻¹⟩

theorem addIdentity_507 (π : IdealIndRenameBindData) : sz π = π.g + π.n + π.N + π.s + π.M + sz π.ε⁻¹ := rfl

theorem powDvdIdeal {P : Type} [CardNatAbsCondition P] {ρ : P → IdealIndRenameBindData} (h : lamInProof ρ) : (lamInProof fun π => (ρ π).g) ∧ (lamInProof fun π => (ρ π).n) ∧
    (lamInProof fun π => (ρ π).N) ∧ (lamInProof fun π => (ρ π).s) ∧ (lamInProof fun π => (ρ π).M) ∧ lamInProof fun π => (ρ π).ε⁻¹ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> exact h.lamInProof_14 fun π => by simp only [addIdentity_507, subalgebraMatrix_2]; omega

abbrev elimInr (π : IdealIndRenameBindData) : Type := (Box π.n ⊕ Fin π.s) ⊕ Fin π.M ⊕ (FamElimInrDepNilData π.g π.M ⊕ FamElimInrDepNilData (dim π.g 2) π.M) ⊕
  FamElimInrDepNilData (dim π.g 7) π.M ⊕ FamElimInrDepNilData (dim π.g 17) π.M

def cardLeMul (π : IdealIndRenameBindData) : MatrixInProof (elimInr π) π.g π.s π.M := ⟨fun i => .inl (.inr i), fun j => .inr (.inl j),
  .of fun i j => .inr (.inr (.inl (.inl (.inl (i, j))))), .of fun i j => .inr (.inr (.inl (.inr (.inl (i, j))))),
  .of fun i j => .inr (.inr (.inr (.inl (.inl (i, j))))), .of fun i j => .inr (.inr (.inr (.inl (.inr (i, j))))),
  .of fun i j => .inr (.inr (.inr (.inr (.inl (i, j)))))⟩

section
variable (π : IdealIndRenameBindData) {k K : Type} [Field k] [Field K] [Algebra k K] (y : elimInr π → k) (X : Frame k K)

def LimTendstoAtTopAntiData (Q : Fin π.M → PlaceImpl k K) : Prop :=
  ArithmeticCondition_54 X (fun i => y (.inl (.inr i))) (33 * π.N ^ 2) (fun j => y (.inr (.inl j))) Q ∧
    (∃ f, Dual X Q 1 π.σ₁ (fun t => y (.inr (.inr (.inl (.inl t))))) f) ∧
    (∃ f, Dual X Q 2 π.σ₂ (fun t => y (.inr (.inr (.inl (.inr t))))) f) ∧
    (∃ f, Dual X Q 7 π.σ₃ (fun t => y (.inr (.inr (.inr (.inl t))))) f) ∧
    ∃ f, Dual X Q 17 π.σ₄ (fun t => y (.inr (.inr (.inr (.inr t))))) f

variable {π y X}

theorem valuationBound_2 {s N : ℕ} (h : asIdealEqP X + s ≤ N) : AtTopMeasureCondition X s 32 (33 * N ^ 2) :=
  le_trans (addGePow h 32).1 (by nlinarith [Nat.le_mul_self N])

theorem LimTendstoAtTopAntiData.distIdentity_6 {z e Q} (hf : DistCondition π.g 2 2 π.N π.N z X (fun i => y (.inl (.inr i))) e) (h : LimTendstoAtTopAntiData π y X Q) :
    ∃ D : FramePlaceDimDimData k K π.g π.s π.M, D.InjOnSubmoduleCondition (33 * π.N ^ 2) ∧ (cardLeMul π).map y = D.matrixEqAeval ∧ D.X = X := by
  obtain ⟨h0, ⟨f₁, h₁⟩, ⟨f₂, h₂⟩, ⟨f₃, h₃⟩, f₄, h₄⟩ := h
  refine ⟨⟨X, _, Q, f₁, f₂, f₃, f₄⟩, ⟨hf.low.1, hf.genusImpl, hf.branch, h0.1, valuationBound_2 hf.card, h₁.1, h₂.1, h₃.1, h₄.1⟩, ?_, rfl⟩
  simp only [cardLeMul, MatrixInProof.map, FramePlaceDimDimData.matrixEqAeval, MatrixInProof.mk.injEq, true_and]
  exact ⟨funext h0.2, Matrix.ext fun i j => h₁.2.2.1 (i, j), Matrix.ext fun i j => h₂.2.2.1 (i, j),
    Matrix.ext fun i j => h₃.2.2.1 (i, j), Matrix.ext fun i j => h₃.2.2.2 (i, j), Matrix.ext fun i j => h₄.2.2.1 (i, j)⟩

end

def ChainLiftValidData (π : IdealIndRenameBindData) (y : elimInr π → ℂ) (C : FieldAlgTopParData) : Prop := ∃ X e,
  DistCondition π.g 2 2 π.N π.N C.z X (fun i => y (.inl (.inr i))) e ∧ ∃ Q, LimTendstoAtTopAntiData π y X Q

theorem submoduleGt_37 (minAnalyticAt : roleInProof) (wl : SubCondition_3) (Γ : EtaleCoordinates) (ρ : Γ.P → IdealIndRenameBindData) (y : ∀ π, Γ.X π → elimInr (ρ π) → ℂ) (C)
    (h : lamInProof ρ) (hy : ComapDistinctCondition Γ (fun π => elimInr (ρ π)) y) (hC : submonoidEnd Γ C) :
    submoduleInProof_43 Γ fun π x => ChainLiftValidData (ρ π) (y π x) (C π x) := by
  obtain ⟨hg, -, hN, hs, hM, -⟩ := powDvdIdeal h
  refine wl.submoduleGtDistCondition (n₀ := fun _ => 2) (n₁ := fun _ => 2) (R := fun π x X _ => ∃ Q, LimTendstoAtTopAntiData (ρ π) (y π x) X Q) hC hs
    (intermediateFieldGt hy fun _ i => .inl (.inr i)) hg (.const 2) (.const 2) hN fun Γ' τ X e hX he _ => ?_
  have p : EtaleCoordinatesFrameCurParData Γ' (τ.expMemC C) X _ _ := ⟨hC.pull τ, hX, hs.comp τ.powDvdIdeal, intermediateFieldGt (hy.pull τ) fun _ i => .inl (.inr i)⟩
  refine minAnalyticAt.pl.ex p.cur (.fin (hM.comp τ.powDvdIdeal)) fun Γ'' υ Q hQ => ?_
  have t := τ.powDvdIdeal.comp υ.powDvdIdeal
  have hy' := (hy.pull τ).pull υ
  have p' := pull p υ
  have d (w : ℕ) := (lamInProof.const (2 * w - 1)).mul (lamInProof.intermediateFieldGt (g := fun _ => 1) (hg.comp t))
  exact minAnalyticAt.defs.and (submoduleGt_42 minAnalyticAt wl p' ((lamInProof.const 33).mul ((hN.comp t).pow (.const 2))) (hM.comp t)
    (intermediateFieldGt hy' fun _ j => .inr (.inl j)) hQ) <| minAnalyticAt.defs.and
    (submoduleGtDual minAnalyticAt wl 1 _ p' (hg.comp t) (hM.comp t) (intermediateFieldGt hy' fun _ t => .inr (.inr (.inl (.inl t)))) hQ) <| minAnalyticAt.defs.and
    (submoduleGtDual minAnalyticAt wl 2 _ p' (d 2) (hM.comp t) (intermediateFieldGt hy' fun _ t => .inr (.inr (.inl (.inr t)))) hQ) <| minAnalyticAt.defs.and
    (submoduleGtDual minAnalyticAt wl 7 _ p' (d 7) (hM.comp t) (intermediateFieldGt hy' fun _ t => .inr (.inr (.inr (.inl t)))) hQ)
    (submoduleGtDual minAnalyticAt wl 17 _ p' (d 17) (hM.comp t) (intermediateFieldGt hy' fun _ t => .inr (.inr (.inr (.inr t)))) hQ)

theorem inlGt_4 (evalIdentity_4 : PointsImpl) (relIndexNeZero : CoeffFrameCondition) (π : IdealIndRenameBindData) (C : FieldAlgTopParData) : ValFrameCondition .inl fun y => ChainLiftValidData π y C := fun c => by
  have one (X : Frame ℂ C.K) (Q) : {y | (∃ e, DistCondition π.g 2 2 π.N π.N C.z X (fun i => c (.inr i)) e) ∧ LimTendstoAtTopAntiData π y X Q ∧
      y ∘ .inl = c}.Subsingleton := by
    rintro y ⟨⟨e, hf⟩, ⟨h0, ⟨_, h₁⟩, ⟨_, h₂⟩, ⟨_, h₃⟩, _, h₄⟩, rfl⟩ y' ⟨-, ⟨h0Impl, ⟨_, h₁'⟩, ⟨_, h₂'⟩, ⟨_, h₃'⟩, _, hPowDvdAdd⟩, hc⟩
    have singleMembership := valuationBound_2 hf.card
    funext v
    rcases v with t | t | (t | t) | t | t
    exacts [(congrFun hc t).symm, (h0.2 t).trans (h0Impl.2 t).symm,
      congrFun (h₁.isomorphicImpl hf.branch (by omega) (singleMembership.mono (by omega)) h0.1 evalIdentity_4 h₁') t,
      congrFun (h₂.isomorphicImpl hf.branch (by omega) (singleMembership.mono (by omega)) h0.1 evalIdentity_4 h₂') t,
      congrFun (h₃.isomorphicImpl hf.branch (by omega) (singleMembership.mono (by omega)) h0.1 evalIdentity_4 h₃') t,
      congrFun (h₄.isomorphicImpl hf.branch (by omega) (singleMembership.mono (by omega)) h0.1 evalIdentity_4 hPowDvdAdd) t]
  refine ((relIndexNeZero ℂ C.K C.z π.g 2 2 π.N π.s).1.biUnion fun X _ =>
    (cardLeN_3 (normLePow X (fun i => c (.inr i)) (33 * π.N ^ 2)) π.M).biUnion fun Q _ => (one X Q).countable).mono ?_
  rintro y ⟨⟨X, e, h1, Q, h2⟩, rfl⟩
  obtain ⟨j, l, l', -, -, hx⟩ := h1.x
  exact Set.mem_biUnion (x := X) ⟨j, l, l', hx⟩ (Set.mem_biUnion (x := Q) h2.1.1 ⟨⟨e, h1⟩, h2, rfl⟩)

end Arithmetic.EffectiveFormImpl.LamNumberFieldCondition
