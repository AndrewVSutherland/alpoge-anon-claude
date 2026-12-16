import P.ArithmeticMiyaokaYau.FunctionDegrees.TotalDegreeEqElim
noncomputable section
namespace Arithmetic.EffectiveFormImpl.PullRelTheory
open FunctionFieldCurves

abbrev uLiftPlace (Γ : EtaleCoordinates) (C : ∀ π, Γ.X π → FieldAlgTopParData) (W : Γ.P → Type) : ∀ π, Γ.X π → Type 1 :=
  fun π x => ULift.{1} (W π → PlaceImpl ℂ (C π x).K)

abbrev ElimSubmonoidCondition (Γ : EtaleCoordinates) (W : Γ.P → Type) : Γ.P → Type := fun π => W π × (Bool × ℕ × ℕ)

def degreeOfEqMinpoly (Γ : EtaleCoordinates) (C : ∀ π, Γ.X π → FieldAlgTopParData) (W : Γ.P → Type) (D : Γ.P → ℕ) :
    ∀ π x, uLiftPlace Γ C W π x → (ElimSubmonoidCondition Γ W π → ℂ) → Prop :=
  fun π x a y => ∀ w (Q : PlaceImpl ℂ (C π x).K),
    Q.oneLeFinrank 1 ((C π x).analyticAtIdentity (D π) fun m => y (w, m)) ↔ Q = ULift.down a w

theorem placeULiftGt (fd : ArithmeticEffectiveFormCondition_4) (rep : InlCondition) {Γ : EtaleCoordinates} {C : ∀ π, Γ.X π → FieldAlgTopParData}
    {W : Γ.P → Type} {n g : Γ.P → ℕ} (hn : ∀ π x, (C π x).TotalDegreeTopCondition (n π))
    (hg : ∀ π x, genusImpl ℂ (C π x).K ≤ g π) :
    ∀ π x a, ∃ y, degreeOfEqMinpoly Γ C W (fun π => totalDegreeEqElim (g π) (n π)) π x a y := by
  intro π x a
  have : ∀ w, ∃ expSymPowerSeries : Bool × ℕ × ℕ → ℂ, ∀ Q : PlaceImpl ℂ (C π x).K,
      Q.oneLeFinrank 1 ((C π x).analyticAtIdentity (totalDegreeEqElim (g π) (n π)) expSymPowerSeries) ↔ Q = ULift.down a w := by
    intro w
    obtain ⟨f, hfd, hf⟩ := (fd ℂ (C π x).K).single (ULift.down a w)
    obtain ⟨expSymPowerSeries, rfl⟩ := (rep (C π x) (n π) (hn π x)).2 f (totalDegreeEqElim (g π) (n π))
      (Nat.add_le_add_right (hfd.trans (Nat.add_le_add_right (hg π x) 1)) _)
    exact ⟨expSymPowerSeries, hf⟩
  choose expSymPowerSeries hyw using this
  exact ⟨fun p => expSymPowerSeries p.1 p.2, hyw⟩

abbrev etaleCoordinates_4 (Γ : EtaleCoordinates) (C : ∀ π, Γ.X π → FieldAlgTopParData) (W : Γ.P → Type) (D : Γ.P → ℕ)
    (h : ∀ π x a, ∃ y, degreeOfEqMinpoly Γ C W D π x a y) : EtaleCoordinates :=
  Γ.ext (uLiftPlace Γ C W) (ElimSubmonoidCondition Γ W) (degreeOfEqMinpoly Γ C W D) h

abbrev submonoidInProof (Γ : EtaleCoordinates) (C : ∀ π, Γ.X π → FieldAlgTopParData) (W : Γ.P → Type) (D : Γ.P → ℕ)
    (h : ∀ π x a, ∃ y, degreeOfEqMinpoly Γ C W D π x a y) : EtaleCoordinates :=
  (((Γ.comapDistinct W).contDiffAtEqFderiv_2).ackBound fun _ => Bool × ℕ × ℕ).ext (fun p x => uLiftPlace Γ C W p.1.1 x.1)
    (fun p => ElimSubmonoidCondition Γ W p.1.1) (fun p x a y => degreeOfEqMinpoly Γ C W D p.1.1 x.1 a y) fun p x a => h p.1.1 x.1 a

def etaleCoordinatesComapDistinct_2 (Γ : EtaleCoordinates) (C : ∀ π, Γ.X π → FieldAlgTopParData) (W : Γ.P → Type) (D : Γ.P → ℕ)
    (h : ∀ π x a, ∃ y, degreeOfEqMinpoly Γ C W D π x a y) :
    Hom ((((etaleCoordinates_4 Γ C W D h).comapDistinct W).contDiffAtEqFderiv_2).ackBound fun _ => Bool × ℕ × ℕ) (submonoidInProof Γ C W D h) :=
  ⟨fun p => p, lamInProof.id', fun x => ⟨(x.1.1, x.2), x.1.2⟩,
    fun _ => Sum.elim (Sum.elim (fun v => .inl (.inl v)) .inr) (fun w => .inl (.inr w)),
    fun _ _ _ hy => ⟨⟨hy.1.1, hy.2⟩, hy.1.2⟩⟩

abbrev EvalEvalCondition (Γ : EtaleCoordinates) (W : Γ.P → Type) : EtaleCoordinates := ((Γ.comapDistinct W).contDiffAtEqFderiv_2).ackBound fun _ => Bool × ℕ × ℕ

abbrev uniformPointsIffValuationSubring (Γ : EtaleCoordinates) (W : Γ.P → Type) : (EvalEvalCondition Γ W).P → Type := fun p => ElimSubmonoidCondition Γ W p.1.1

abbrev ackBound_4 (Γ : EtaleCoordinates) (W : Γ.P → Type) : Hom ((EvalEvalCondition Γ W).ackBound (uniformPointsIffValuationSubring Γ W)) Γ :=
  (Hom.ackBound_11 _ _).trans ((Hom.ackBound_11 _ _).trans ((Hom.ofNatGt _).trans (Hom.comapDistinct_2 Γ W)))

theorem etaleCoordinatesGtULift (dl : PureEtaleCoordinatesSubmoduleData) (tendstoGtCoeff : GraphEtaleCoordinatesSubmoduleData) (rel : CoprimeCoeffConditionCondition) (kl : ModelConditionSubmonoidEndLamParData) {Γ : EtaleCoordinates}
    {C : ∀ π, Γ.X π → FieldAlgTopParData} {W : Γ.P → Type} {D : Γ.P → ℕ} (hc : submonoidEnd Γ C) (explicitBounds_8 : lamInProof D)
    (h : ∀ π x a, ∃ y, degreeOfEqMinpoly Γ C W D π x a y) :
    ComapDistinctCondition_3 (etaleCoordinates_4 Γ C W D h) ((Hom.idInl Γ _ _ _ h).expMemC C) W fun π x => ULift.down x.2 := by
  have E := dl.complexInProof_4 (Γ := EvalEvalCondition Γ W)
    (Y := fun p x => uLiftPlace Γ C W p.1.1 x.1) (W := uniformPointsIffValuationSubring Γ W)
    (r := fun p x a y => degreeOfEqMinpoly Γ C W D p.1.1 x.1 a y) (h := fun p x a => h p.1.1 x.1 a)
    (R := fun p x a => (ULift.down a p.1.2).oneLeFinrank 1 ((C p.1.1 x.1).analyticAtIdentity p.2 x.2))
    (R' := fun p x y => Z ((C p.1.1 x.1).analyticAtIdentity (D p.1.1) fun m => y (p.1.2, m))
      ((C p.1.1 x.1).analyticAtIdentity p.2 x.2)) ?_ ?_
  · exact submoduleInProof_43.pull E (etaleCoordinatesComapDistinct_2 Γ C W D h)
  · have hc0 := hc.pull (ackBound_4 Γ W)
    have hu := kl.el hc0 (explicitBounds_8.comp (ackBound_4 Γ W).powDvdIdeal)
      (denumerableIdentityGt (V := fun _ => Bool × ℕ × ℕ) (dl.var (uniformPointsIffValuationSubring Γ W)) fun p m => (p.1.2, m))
    have hvImpl := kl.el (D := fun p : (Σ π, W π) × ℕ => p.2) hc0 (lamInProof.snd lamInProof.id')
      ((dl.var (Γ := (Γ.comapDistinct W).contDiffAtEqFderiv_2) fun _ => Bool × ℕ × ℕ).pull (Hom.ackBound_11 (EvalEvalCondition Γ W) (uniformPointsIffValuationSubring Γ W)))
    exact submoduleGt_40 dl tendstoGtCoeff rel kl hc0 hu hvImpl
  · intro p x a y hr
    exact ⟨fun h' => ⟨_, (hr _ _).2 rfl, h'⟩, fun ⟨Q, hQ, hvImpl⟩ => (hr _ _).1 hQ ▸ hvImpl⟩

end Arithmetic.EffectiveFormImpl.PullRelTheory
