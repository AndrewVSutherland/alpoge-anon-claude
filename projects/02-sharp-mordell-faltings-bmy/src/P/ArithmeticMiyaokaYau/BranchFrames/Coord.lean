import P.ArithmeticMiyaokaYau.BranchFrames.IdFin
import P.ArithmeticMiyaokaYau.BranchFrames.AuxNatCast

noncomputable section

namespace Arithmetic.EffectiveFormImpl.LamMvPolynomialCondition

open Module FunctionFieldCurves IntermediateField DynamicalSetting Parshin Parshin.DataImpl Parshin.UnivFilterCondition
open scoped Classical

structure EtaleCoordinatesShapeLamDefsData (Γ : EtaleCoordinates) (C : ∀ π, Γ.X π → FieldAlgTopParData) (S : Γ.P → DepTauCardDepData) (D : ∀ π x, BaseRedAlgebraMapOnFunData ℂ (C π x).K (S π)) :
    Prop where
  shape : lamInProof S
  evalIff_7 : EtaleCoordinatesFrameCurParData Γ C (fun π x => (D π x).X) (fun π => (S π).s) fun π x => (D π x).b
  u : ComapDistinctCondition Γ (fun π => Fin (S π).r × Fin (S π).s) fun π x j => (D π x).u j.1 j.2
  q : ComapDistinctCondition Γ (fun π => Fin (S π).g) fun π x => (D π x).q
  G : ComapDistinctCondition_2 Γ C (fun π => Fin (S π).g × IntermediateFieldAlgebraicClosure (S π).g (S π).n₀ (S π).n₁) fun π x j => (D π x).G j.1 j.2.1 j.2.2
  f : ComapDistinctCondition_2 Γ C (fun π => Fin (dim (S π).g (S π).m)) fun π x => (D π x).f
  f₁ : ComapDistinctCondition_2 Γ C (fun π => Fin (S π).g) fun π x => (D π x).f₁
  Q : ComapDistinctCondition_3 Γ C (fun π => Fin (S π).M) fun π x => (D π x).Q
  Q' : ComapDistinctCondition_3 Γ C (fun π => Fin (S π).M') fun π x => (D π x).Q'
  Q₁ : ComapDistinctCondition_3 Γ C (fun π => Fin (S π).M₁) fun π x => (D π x).Q₁

variable {Γ Γ' : EtaleCoordinates} {C : ∀ π, Γ.X π → FieldAlgTopParData} {S : Γ.P → DepTauCardDepData} {D : ∀ π x, BaseRedAlgebraMapOnFunData ℂ (C π x).K (S π)}

theorem parGt_2 {X s b} (h : EtaleCoordinatesFrameCurParData Γ C X s b) (ρ : Hom Γ' Γ) : EtaleCoordinatesFrameCurParData Γ' (ρ.expMemC C)
    (fun π x => X (ρ.par π) (ρ.pt x)) (fun π => s (ρ.par π)) fun π x => b (ρ.par π) (ρ.pt x) :=
  ⟨h.cur.pull ρ, h.x.pull ρ, h.card.comp ρ.powDvdIdeal, h.pts.pull ρ⟩

theorem EtaleCoordinatesShapeLamDefsData.pull (h : EtaleCoordinatesShapeLamDefsData Γ C S D) (ρ : Hom Γ' Γ) :
    EtaleCoordinatesShapeLamDefsData Γ' (ρ.expMemC C) (fun π => S (ρ.par π)) fun π x => D (ρ.par π) (ρ.pt x) :=
  ⟨h.shape.comp ρ.powDvdIdeal, parGt_2 h.evalIff_7 ρ, h.u.pull ρ, h.q.pull ρ, h.G.pull ρ, h.f.pull ρ, h.f₁.pull ρ, h.Q.pull ρ,
    h.Q'.pull ρ, h.Q₁.pull ρ⟩

theorem EtaleCoordinatesShapeLamDefsData.existsNeZeroInjective (minAnalyticAt : roleInProof) (h : EtaleCoordinatesShapeLamDefsData Γ C S D) (w : Γ.P → ℕ) (hw : ∀ π, w π ∈ toNNRealIdentity (S π).n₀ (S π).n₁) :
    ComapDistinctCondition Γ (fun π => ContinuousDifferentiableCondition (S π) (w π)) fun π x t => valuationBound_9 (D π x).Q ((D π x).G t.1 (w π)) t.2.1 t.2.2 :=
  .intro fun _ ρ j => (minAnalyticAt.pl.val (h.evalIff_7.cur.pull ρ) (h.Q.denumerableIdentity ρ fun π => (j π).2.2)
    (h.G.denumerableIdentity ρ fun π => ((j π).1, ⟨⟨w _, hw _⟩, (j π).2.1⟩)) :)

theorem valuationBoundGt_4 (minAnalyticAt : roleInProof) (h : submonoidEnd Γ C) {r M : Γ.P → ℕ} {Q f} (hQ : ComapDistinctCondition_3 Γ C (fun π => Fin (M π)) Q)
    (hf : ComapDistinctCondition_2 Γ C (fun π => Fin (r π)) f) :
    ComapDistinctCondition Γ (fun π => Fin (r π) × Fin (M π)) fun π x t => valuationBound_9 (Q π x) (f π x) t.1 t.2 :=
  .intro fun _ ρ j => (minAnalyticAt.pl.val (h.pull ρ) (hQ.denumerableIdentity ρ fun π => (j π).2) (hf.denumerableIdentity ρ fun π => (j π).1) :)

theorem submoduleEqOne_6 (minAnalyticAt : roleInProof) {r M : Γ.P → ℕ} (hr : lamInProof r) {V : ∀ π, Γ.X π → Matrix (Fin (r π)) (Fin (M π)) ℂ}
    (h : ComapDistinctCondition Γ (fun π => Fin (r π) × Fin (M π)) fun π x t => V π x t.1 t.2) (σ : ∀ π, Fin (r π) → Fin (M π)) :
    submoduleInProof_43 Γ fun π x => (V π x).submatrix id (σ π) = 1 := by
  refine (minAnalyticAt.defs.encodeInProof (R := fun π x (j : Fin (r π) × Fin (r π)) => V π x j.1 (σ π j.2) = if j.1 = j.2 then 1 else 0)
    ((FormsNcardCondition.fin hr).inlMemInr (.fin hr)) fun _ ρ j => minAnalyticAt.matrixGtCoeff.eq (h.denumerableIdentity ρ fun π => ((j π).1, σ _ (j π).2))
      (minAnalyticAt.matrixGtCoeff.ite (minAnalyticAt.defs.pure fun π => (j π).1 = (j π).2) minAnalyticAt.matrixGtCoeff.one minAnalyticAt.matrixGtCoeff.zero)).congr fun π x => ?_
  simp only [← Matrix.ext_iff, Matrix.submatrix_apply, id, Matrix.one_apply, Prod.forall]

theorem EtaleCoordinatesShapeLamDefsData.subalgebraSubring (minAnalyticAt : roleInProof) (wl : SubCondition_3) (h : EtaleCoordinatesShapeLamDefsData Γ C S D) : submoduleInProof_43 Γ fun π x => (D π x).InjOnSubmoduleCondition := by
  obtain ⟨g, n₀, n₁, m, s, r, M, M', M₁, L, L', L₁⟩ := evalEqUniv_2 h.shape
  have hE := h.existsNeZeroInjective minAnalyticAt (fun π => 2 * (S π).n₀ + (S π).n₁ + 1) fun π => (wBound _ _).2.2.2.2
  have finrankEqLinearMap : lamInProof fun π => dim (S π).g (2 * (S π).n₀ + (S π).n₁ + 1) := lamGtDim g (by fun_prop)
  have c1 : submoduleInProof_43 Γ fun π x => ∀ ν, (D π x).q ν ≠ 0 :=
    minAnalyticAt.defs.encodeInProof (.fin g) fun _ ρ j => minAnalyticAt.matrixGtCoeff.ne (h.q.denumerableIdentity ρ j) minAnalyticAt.matrixGtCoeff.zero
  have c2 : submoduleInProof_43 Γ fun π x => ∀ ν, (((D π x).oneLeValuation ν).E.submatrix id (S π).σ).det ≠ 0 :=
    minAnalyticAt.defs.encodeInProof (.fin g) fun _ ρ j => minAnalyticAt.matrixGtCoeff.ne (minAnalyticAt.matrixGtCoeff.det (finrankEqLinearMap.comp ρ.powDvdIdeal) (.intro fun _ ρ' i =>
      ((hE.pull ρ).denumerableIdentity ρ' fun π => (j _, (i π).1, (S _).σ (i π).2) :))) minAnalyticAt.matrixGtCoeff.zero
  have c3Impl : submoduleInProof_43 Γ fun π x => ∀ t : Fin (S π).g × toNNRealIdentity (S π).n₀ (S π).n₁,
      BijectiveOfRealCondition (D π x).X t.2 ((D π x).G t.1 t.2) :=
    minAnalyticAt.defs.encodeInProof ((FormsNcardCondition.fin g).inlMemInr (lamConstGt _ _)) fun _ ρ j =>
      have hw := lamInProof_41 (n₀.comp ρ.powDvdIdeal) (n₁.comp ρ.powDvdIdeal) fun π => (j π).2.2
      wl.basis (parGt_2 h.evalIff_7 ρ) hw (lamGtDim (g.comp ρ.powDvdIdeal) hw) (.intro fun _ ρ' i =>
        ((h.G.pull ρ).denumerableIdentity ρ' fun π => ((j _).1, ⟨(j _).2, i π⟩) :))
  have d := minAnalyticAt.defs
  refine (d.and (d.pure fun π => 2 ≤ (S π).g ∧ 2 ≤ (S π).n₀ ∧ 2 ≤ (S π).n₁ ∧ 2 ≤ (S π).m) <|
    d.and (minAnalyticAt.pl.genusImpl h.evalIff_7.cur g) <| d.and (wl.branch h.evalIff_7) <|
    d.and (d.and (wl.normLePow h.evalIff_7 L M h.Q) <| d.and (wl.normLePow h.evalIff_7 L' M' h.Q') (wl.normLePow h.evalIff_7 L₁ M₁ h.Q₁)) <|
    d.and (d.and (wl.valuationBound_2 (w := fun π => 2 * (S π).n₀ + (S π).n₁ + 1) h.evalIff_7 L) <|
      d.and (wl.valuationBound_2 (w := fun π => (S π).m) h.evalIff_7 L') (wl.valuationBound_2 (w := fun _ => 1) h.evalIff_7 L₁)) <|
    d.and (d.and c1 <| d.and c2 c3Impl) <|
    d.and (d.and (wl.basis h.evalIff_7 m (lamGtDim g m) h.f) (wl.basis h.evalIff_7 (.const 1) g h.f₁)) <|
    d.and (submoduleEqOne_6 minAnalyticAt (lamGtDim g m) (valuationBoundGt_4 minAnalyticAt h.evalIff_7.cur h.Q' h.f) fun π => (S π).σ')
      (submoduleEqOne_6 minAnalyticAt g (valuationBoundGt_4 minAnalyticAt h.evalIff_7.cur h.Q₁ h.f₁) fun π => (S π).σ₁)).congr fun π x => ?_
  exact ⟨fun o => ⟨o.low, o.genusImpl, o.branch, o.normLePow, o.valuationBound_2, ⟨fun ν => (o.cell ν).1, fun ν => (o.cell ν).2.1,
    fun t => (o.cell t.1).2.2 _ t.2.2⟩, o.basis, o.unit⟩, fun ⟨h1, h2, h3, h4, h5, h6Impl, h7, h8Impl⟩ =>
    ⟨h1, h2, h3, h4, h5, fun ν => ⟨h6Impl.1 ν, h6Impl.2.1 ν, fun w hw => h6Impl.2.2 (ν, ⟨w, hw⟩)⟩, h7, h8Impl⟩⟩

theorem EtaleCoordinatesShapeLamDefsData.coordImpl (minAnalyticAt : roleInProof) (wl : SubCondition_3) (h : EtaleCoordinatesShapeLamDefsData Γ C S D) (ok : ∀ π x, (D π x).InjOnSubmoduleCondition) :
    ComapDistinctCondition Γ (fun π => CardZModCondition (S π)) fun π x => coordImpl (D π x).ackBound := by
  have w (π) := wBound (S π).n₀ (S π).n₁
  have hB : ComapDistinctCondition Γ (fun π => ContinuousDifferentiableCondition (S π) (S π).n₀) fun π x t => ((D π x).oneLeValuation t.1).B' t.2.1 t.2.2 :=
    .intro fun _ ρ j => (minAnalyticAt.pl.val (h.evalIff_7.cur.pull ρ) (h.Q.denumerableIdentity ρ fun π => (j π).2.2) (minAnalyticAt.fn.aevalEqPolynomial
      (X := fun π x => (D (ρ.par π) (ρ.pt x)).X) (h.evalIff_7.cur.pull ρ) (h.evalIff_7.x.pull ρ)
      (h.G.denumerableIdentity ρ fun π => ((j π).1, ⟨⟨_, (w _).2.1⟩, (j π).2.1⟩))) :)
  have hp : ComapDistinctCondition Γ (fun π => Fin (S π).g × Fin (S π).r × Fin (dim (S π).g 2)) fun π x t =>
      ((D π x).oneLeValuation t.1).p t.2.1 t.2.2 :=
    .intro fun _ ρ j => (wl.pair (u := fun π x => (D (ρ.par π) (ρ.pt x)).u (j π).2.1) (parGt_2 h.evalIff_7 ρ)
      (.intro fun _ ρ' i => ((h.u.pull ρ).denumerableIdentity ρ' fun π => ((j _).2.1, i π) :))
      (h.G.denumerableIdentity ρ fun π => ((j π).1, ⟨⟨_, (w _).1⟩, (j π).2.2⟩))
      fun π x => ⟨(ok _ _).branch, BijectiveOfRealCondition.zModIff (((ok _ _).cell _).2.2 2 (w _).1) _⟩ :)
  have hx {M : Γ.P → ℕ} {Q} (hQ : ComapDistinctCondition_3 Γ C (fun π => Fin (M π)) Q) :
      ComapDistinctCondition Γ (fun π => Fin (M π)) fun π x j => (Q π x j).val (D π x).X.x :=
    .intro fun _ ρ j => (minAnalyticAt.pl.val (h.evalIff_7.cur.pull ρ) (hQ.denumerableIdentity ρ j) (h.evalIff_7.x.pull ρ) :)
  have t := minAnalyticAt.matrixGtCoeff
  exact (t.elim (t.elim h.q <| t.elim (h.existsNeZeroInjective minAnalyticAt _ fun π => (w π).1) <| t.elim (h.existsNeZeroInjective minAnalyticAt _ fun π => (w π).2.1) <|
    t.elim hB <| t.elim (h.existsNeZeroInjective minAnalyticAt _ fun π => (w π).2.2.1) <| t.elim (h.existsNeZeroInjective minAnalyticAt _ fun π => (w π).2.2.2.1) <|
    t.elim (h.existsNeZeroInjective minAnalyticAt _ fun π => (w π).2.2.2.2) hp) <| t.elim h.evalIff_7.pts <| t.elim h.u <| t.elim (hx h.Q) <|
    t.elim (hx h.Q') <| t.elim (hx h.Q₁) <| t.elim (valuationBoundGt_4 minAnalyticAt h.evalIff_7.cur h.Q' h.f)
      (valuationBoundGt_4 minAnalyticAt h.evalIff_7.cur h.Q₁ h.f₁) :)

theorem EtaleCoordinatesShapeLamDefsData.both (minAnalyticAt : roleInProof) (wl : SubCondition_3) (h : EtaleCoordinatesShapeLamDefsData Γ C S D) {t} (ht : ComapDistinctCondition Γ (fun π => CardZModCondition (S π)) t) :
    submoduleInProof_43 Γ fun π x => (D π x).InjOnSubmoduleCondition ∧ t π x = LamMvPolynomialCondition.coordImpl (D π x).ackBound :=
  minAnalyticAt.defs.encodeInProof_6 (h.subalgebraSubring minAnalyticAt wl) fun _ ρ ok => (minAnalyticAt.defs.encodeInProof (lamFinGt (h.pull ρ).shape)
    (R := fun π x i => t (ρ.par π) (ρ.pt x) i = LamMvPolynomialCondition.coordImpl (D (ρ.par π) (ρ.pt x)).ackBound i) fun _ ρ' j =>
      minAnalyticAt.matrixGtCoeff.eq ((ht.pull ρ).denumerableIdentity ρ' j) (((h.pull ρ).coordImpl minAnalyticAt wl ok).denumerableIdentity ρ' j)).congr fun _ _ => funext_iff

variable {n : Γ.P → ℕ} {c : ∀ π, Γ.X π → LeadInlCarrier (S π) (n π) → ℂ} {t : ∀ π, Γ.X π → CardZModCondition (S π) → ℂ}
  {X : ∀ π x, Frame ℂ (C π x).K} {e : ∀ π x w, Fin (dim (S π).g w) → (C π x).K}

theorem ptsGt (hc : ComapDistinctCondition Γ (fun π => LeadInlCarrier (S π) (n π)) c) :
    ComapDistinctCondition Γ (fun π => Fin (S π).s) fun π x => pts (c π x) :=
  .intro fun _ ρ j => (hc.denumerableIdentity ρ fun π => .inr (.inl (j π)) :)

theorem inrInlGt_2 (hc : ComapDistinctCondition Γ (fun π => LeadInlCarrier (S π) (n π)) c) :
    ComapDistinctCondition Γ (fun π => Fin (S π).r × Fin (S π).s) fun π x j => inrInl_28 (c π x) j.1 j.2 :=
  .intro fun _ ρ j => (hc.denumerableIdentity ρ fun π => .inr (.inr (.inl (j π))) :)

theorem ptsGtDenumerableIdentityGt (minAnalyticAt : roleInProof) (hC : submonoidEnd Γ C) (hS : lamInProof S) (hc : ComapDistinctCondition Γ (fun π => LeadInlCarrier (S π) (n π)) c)
    (hX : LamToNatCondition Γ C fun π x => (X π x).x)
    (he : ComapDistinctCondition_2 Γ C (fun π => IntermediateFieldAlgebraicClosure (S π).g (S π).n₀ (S π).n₁) fun π x j => e π x j.1 j.2) {f Q}
    (hf : ComapDistinctCondition_2 Γ C (fun π => Fin (dim (S π).g (S π).m) ⊕ Fin (S π).g) f)
    (hQ : ComapDistinctCondition_3 Γ C (fun π => Fin (S π).M ⊕ Fin (S π).M' ⊕ Fin (S π).M₁) Q) :
    EtaleCoordinatesShapeLamDefsData Γ C S fun π x => existsMvPolynomialIdeal (c π x) (X π x) (e π x) (f π x) (Q π x) := by
  have p := evalEqUniv_2 hS
  refine ⟨hS, ⟨hC, hX, p.s, ptsGt hc⟩, inrInlGt_2 hc,
    .intro fun _ ρ j => (hc.denumerableIdentity ρ fun π => .inr (.inr (.inr (.inl (j π)))) :), .intro fun _ ρ j => ?_,
    .intro fun _ ρ j => (hf.denumerableIdentity ρ fun π => .inl (j π) :), .intro fun _ ρ j => (hf.denumerableIdentity ρ fun π => .inr (j π) :),
    .intro fun _ ρ j => (hQ.denumerableIdentity ρ fun π => .inl (j π) :), .intro fun _ ρ j => (hQ.denumerableIdentity ρ fun π => .inr (.inl (j π)) :),
    .intro fun _ ρ j => (hQ.denumerableIdentity ρ fun π => .inr (.inr (j π)) :)⟩
  have hw := lamInProof_41 (p.n₀.comp ρ.powDvdIdeal) (p.n₁.comp ρ.powDvdIdeal) fun π => (j π).2.1.2
  refine (minAnalyticAt.fn.sum (J := fun π => Fin (dim (S (ρ.par π)).g (j π).2.1)) (φ := fun π x i =>
    c (ρ.par π) (ρ.pt x) (.inr (.inr (.inr (.inr ⟨((j π).1, (j π).2.1), ((j π).2.2, i)⟩)))) •
      e (ρ.par π) (ρ.pt x) (j π).2.1 i) (hC.pull ρ) (.fin (lamGtDim (p.g.comp ρ.powDvdIdeal) hw))
    (.intro fun _ ρ' i => (minAnalyticAt.fn.smul ((hC.pull ρ).pull ρ') ((hc.pull ρ).denumerableIdentity ρ' fun π =>
      .inr (.inr (.inr (.inr ⟨((j _).1, (j _).2.1), ((j _).2.2, i π)⟩))))
      ((he.pull ρ).denumerableIdentity ρ' fun π => ⟨(j _).2.1, i π⟩) :))).congr fun π x => ?_
  simp only [existsMvPolynomialIdeal, differentiableAtEqToP, dite_eq_left (j π).2.1.2]

theorem submoduleGtCore (minAnalyticAt : roleInProof) (wl : SubCondition_3) (hC : submonoidEnd Γ C) (hS : lamInProof S) (hc : ComapDistinctCondition Γ (fun π => LeadInlCarrier (S π) (n π)) c)
    (ht : ComapDistinctCondition Γ (fun π => CardZModCondition (S π)) t) (hX : LamToNatCondition Γ C fun π x => (X π x).x)
    (he : ComapDistinctCondition_2 Γ C (fun π => IntermediateFieldAlgebraicClosure (S π).g (S π).n₀ (S π).n₁) fun π x j => e π x j.1 j.2) :
    submoduleInProof_43 Γ fun π x => Core (c π x) (X π x) (e π x) (t π x) := by
  obtain ⟨g, -, -, m, -, -, M, M', M₁, -, -, -⟩ := evalEqUniv_2 hS
  obtain ⟨d, aevalLeMul, hd⟩ := hX.1
  refine minAnalyticAt.fn.ex (fun π => (S π).m * (2 * (S π).g + 2 * d π)) hC (by fun_prop) (fun π x f hf => ⟨f, ?_, hf⟩)
    fun _ ρ f hf => minAnalyticAt.pl.ex (hC.pull ρ) (((FormsNcardCondition.fin M).mprInProof ((FormsNcardCondition.fin M').mprInProof (.fin M₁))).comp ρ.powDvdIdeal)
      fun _ ρ' Q hQ => ?_
  · obtain ⟨Q, o, -⟩ := hf
    have h1 : toNatInProof ℂ (X π x).x ≤ d π := hd π x
    have h2 := o.low.2.2.2
    have h3 (w) := (minAnalyticAt.form ℂ (C π x).K).form (X π x) w
    rw [o.genusImpl] at h3
    rintro (i | i)
    · exact (h3 _ _ (BijectiveOfRealCondition.zModIff o.basis.1 i)).trans (Nat.mul_le_mul_left _ (by omega))
    · exact (h3 _ _ (BijectiveOfRealCondition.zModIff o.basis.2 i)).trans (Nat.mul_le_mul (by omega) (by omega))
  · exact ((ptsGtDenumerableIdentityGt (X := fun π x => X (ρ.par (ρ'.par π)) (ρ.pt (ρ'.pt x)))
      (e := fun π x => e (ρ.par (ρ'.par π)) (ρ.pt (ρ'.pt x))) minAnalyticAt ((hC.pull ρ).pull ρ')
      ((hS.comp ρ.powDvdIdeal).comp ρ'.powDvdIdeal) ((hc.pull ρ).pull ρ') ((hX.pull ρ).pull ρ') ((he.pull ρ).pull ρ') (hf.pull ρ')
      hQ).both minAnalyticAt wl ((ht.pull ρ).pull ρ') :)

theorem submoduleGtSubring_2 (minAnalyticAt : roleInProof) (wl : SubCondition_3) (hC : submonoidEnd Γ C) (hS : lamInProof S) (hn : lamInProof n)
    (hc : ComapDistinctCondition Γ (fun π => LeadInlCarrier (S π) (n π)) c) (ht : ComapDistinctCondition Γ (fun π => CardZModCondition (S π)) t) :
    submoduleInProof_43 Γ fun π x => subringInProof_3 (c π x) (t π x) (C π x).z := by
  have p := evalEqUniv_2 hS
  refine minAnalyticAt.defs.and (wl.model hC hn (.intro fun _ ρ j => (hc.denumerableIdentity ρ fun π => .inl (j π) :)))
    ((wl.submoduleGtDistCondition (R := fun π x X f => Core (c π x) X (inlMemCone f) (t π x)) hC p.s (ptsGt hc) p.g p.n₀ p.n₁ p.L
      fun _ ρ X e hX he _ => ?_).congr fun π x => by simp only [coreIdentity_8])
  exact (submoduleGtCore (X := X) (e := e) minAnalyticAt wl (hC.pull ρ) (hS.comp ρ.powDvdIdeal) (hc.pull ρ) (ht.pull ρ) hX he).congr
    fun π x => by rw [coreIdentity_8]

end Arithmetic.EffectiveFormImpl.LamMvPolynomialCondition
