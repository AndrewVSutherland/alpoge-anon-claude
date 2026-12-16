import P.ArithmeticMiyaokaYau.SearchProcedure.SubmoduleEqZero
noncomputable section
namespace Arithmetic.EffectiveFormImpl.EncodablePureTheory
open Arithmetic.EffectiveFormImpl MvPolynomial SearchHeights Encodable
open scoped Classical

variable {G : ℕ → ℕ}

theorem submoduleGt_52 (hG : lamInProof G) (L : PureMvPolynomialPrimrecEncodeData G) (SL : AddSubmonoidCoeffCondition) {Γ : EtaleCoordinates} {W : Γ.P → Type}
    {R : ∀ π, Γ.X π → (W π → ℂ) → Prop} {a : ∀ π, Γ.X π → W π → ℂ}
    (h : submoduleInProof_43 (Γ.ackBound W) fun π x => R π x.1 x.2) (ha : ComapDistinctCondition Γ W a) : submoduleInProof_43 Γ fun π x => R π x (a π x) := by
  obtain ⟨c, hc, h⟩ := h
  obtain ⟨d, hd, ha⟩ := ha
  obtain ⟨d', hd', le⟩ := hd.iocLeB
  have hb : lamInProof fun π => max (max (G 0) (d' π)) (c π) := ((lamInProof.const _).max hd').max hc
  refine ⟨fun π => G (G (max (G (max (max (G 0) (d' π)) (c π))) (c π) + 2)),
    hG.comp (hG.comp (((hG.comp hb).max hc).add (.const 2))), fun π => ?_⟩
  obtain ⟨R1Impl, ⟨E, v, hE, hR1⟩, e1⟩ := h π
  choose T natDegreeLeIffCoeffEqZeroCoeffEq eT using fun j : W π => ha ⟨π, j⟩
  have hQ : SearchProcedureEncodeCondition (G (max (max (G 0) (d' π)) (c π))) fun y : Γ.V π ⊕ Fin (c π) → ℂ => ∀ i, ElimInlCondition_4 v T i y :=
    L.all _ _ _ _ (by simp) fun i => elimInl_15 L (fun j => arithmeticEffectiveForm_9 (natDegreeLeIffCoeffEqZeroCoeffEq j)
      (le_max_of_le_left (le_max_of_le_right (le π j)))) (le_max_of_le_left (le_max_left _ _)) i
  have hS : SearchProcedureEncodeCondition (c π) fun y : Γ.V π ⊕ Fin (c π) → ℂ => ArithmeticSearchHeightsCondition E fun i => (aevalEqRange (c π) v i).elim 0 y :=
    ⟨E, aevalEqRange (c π) v, hE, fun _ => Iff.rfl⟩
  refine ⟨fun y => ∃ u : Fin (c π) → ℂ, (∀ i, ElimInlCondition_4 v T i (Sum.elim y u)) ∧
      ArithmeticSearchHeightsCondition E fun i => (aevalEqRange (c π) v i).elim 0 (Sum.elim y u),
    L.ex _ _ _ _ (addGt_43 L (arithmeticEffectiveForm_9 hQ (le_max_left _ _)) (arithmeticEffectiveForm_9 hS (le_max_right _ _))), fun x y hr => ?_⟩
  have key : ∀ (j : W π) (t : ℂ), T j (Sum.elim y fun _ => t) ↔ t = a π x j := fun j t =>
    (eT j (x, fun _ => t) (Sum.elim y fun _ => t) ⟨hr, rfl⟩).symm
  refine (e1 (x, a π x) (Sum.elim y (a π x)) ⟨hr, rfl⟩).trans ((hR1 _).trans ?_)
  constructor
  · intro hs
    refine ⟨fun i => (v i).elim 0 (Sum.elim (fun _ => 0) (a π x)), fun i => elimInProof_106 fun j hvImpl =>
      (key j _).2 (by simp [hvImpl]), SL.isOpenMemTarget E _ _ (fun i hi =>
        (elimIdentity_69 (lt_of_lt_of_le hi hE) fun j hvImpl => by simp [hvImpl]).symm) hs⟩
  · rintro ⟨u, hw, hs⟩
    refine SL.isOpenMemTarget E _ _ (fun i hi => elimIdentity_69 (lt_of_lt_of_le hi hE) fun j hvImpl => ?_) hs
    exact (key j _).1 ((elimIff_9 (i := ⟨i, lt_of_lt_of_le hi hE⟩) hvImpl).1 (hw _))

theorem hRKey (leRflLtPowSelf : TopCondition_2) {P : Type} [CardNatAbsCondition P] {V : P → Type} {R : ∀ π, (V π → ℂ) → Prop} (h : SubmoduleEtaleCoordinatesCondition V R)
    (π : P) (y y' : V π → ℂ) (hs : ReadCondition y y') (hy : R π y) : R π y' := by
  obtain ⟨c, -, h⟩ := h
  obtain ⟨R', ⟨E, v, -, hR'⟩, e⟩ := h π
  have key : ∀ z : V π → ℂ, R π z ↔ ArithmeticSearchHeightsCondition E fun i => (v i).elim 0 (Sum.elim Empty.elim z) := fun z =>
    (e (PUnit.unit, z) (Sum.elim Empty.elim z) ⟨trivial, rfl⟩).trans (hR' _)
  have hf : ∀ z : V π → ℂ, (fun i => (v i).elim 0 (Sum.elim Empty.elim z)) =
      fun i => aeval z ((v i).elim 0 (Sum.elim Empty.elim X : Empty ⊕ V π → MvPolynomial (V π) ℤ)) := by
    intro z
    funext i
    cases v i with
    | none => simp
    | some s =>
      cases s with
      | inl k => exact k.elim
      | inr k => simp
  refine (key y').2 (leRflLtPowSelf.shadow E _ _ (fun p => ?_) ((key y).1 hy))
  rw [hf y, hf y', ← aeval_bind₁, ← aeval_bind₁]
  exact hs _

abbrev etaleCoordinates_11 {Γ : EtaleCoordinates} (R : ∀ π, Γ.X π → Prop) : EtaleCoordinates :=
  Γ.ext (fun π x => ULift.{1} (PLift (R π x))) (fun _ => Empty) (fun _ _ _ _ => True)
    fun _ _ _ => ⟨fun e => e.elim, trivial⟩

theorem submoduleGt_105 (hG : lamInProof G) (L : PureMvPolynomialPrimrecEncodeData G) {Γ : EtaleCoordinates} {R : ∀ π, Γ.X π → Prop} (hR : submoduleInProof_43 Γ R)
    {S : ∀ π x, R π x → Prop} (h : submoduleInProof_43 (etaleCoordinates_11 R) fun π x => S π x.1 x.2.down.down) :
    submoduleInProof_43 Γ fun π x => ∃ h, S π x h :=
  (submoduleGt_41 hG L (R := fun π x a => S π x a.down.down) ((hR.pull (.ackBound_11 Γ _)).congr fun _ _ =>
      ⟨fun ⟨a, _⟩ => a.down.down, fun h => ⟨⟨⟨h⟩⟩, trivial⟩⟩) h).congr fun _ _ =>
    ⟨fun ⟨h, hs⟩ => ⟨⟨⟨h⟩⟩, hs⟩, fun ⟨a, hs⟩ => ⟨a.down.down, hs⟩⟩

theorem submoduleGt_74 (hG : lamInProof G) (L : PureMvPolynomialPrimrecEncodeData G) {Γ : EtaleCoordinates} {R : ∀ π, Γ.X π → Prop} {S : ∀ π x, R π x → Prop}
    (hR : submoduleInProof_43 Γ R) (h : ∀ (Γ' : EtaleCoordinates) (ρ : Hom Γ' Γ) (h : ∀ π (x : Γ'.X π), R (ρ.par π) (ρ.pt x)),
      submoduleInProof_43 Γ' fun π x => S (ρ.par π) (ρ.pt x) (h π x)) : submoduleInProof_43 Γ fun π x => ∃ h, S π x h :=
  submoduleGt_105 hG L hR (h _ (.idInl _ _ _ _ _) fun _ x => x.2.down.down)

theorem submoduleGt_49 (hG : lamInProof G) (L : PureMvPolynomialPrimrecEncodeData G) {Γ : EtaleCoordinates} {R S : ∀ π, Γ.X π → Prop} (hR : submoduleInProof_43 Γ R)
    (h : ∀ (Γ' : EtaleCoordinates) (ρ : Hom Γ' Γ), (∀ π (x : Γ'.X π), R (ρ.par π) (ρ.pt x)) →
      submoduleInProof_43 Γ' fun π x => S (ρ.par π) (ρ.pt x)) : submoduleInProof_43 Γ fun π x => R π x ∧ S π x :=
  (submoduleGt_105 hG L (S := fun π x _ => S π x) hR (h _ (.idInl _ _ _ _ _) fun _ x => x.2.down.down)).congr
    fun _ _ => ⟨fun ⟨h, hs⟩ => ⟨h, hs⟩, fun ⟨h, hs⟩ => ⟨h, hs⟩⟩

end Arithmetic.EffectiveFormImpl.EncodablePureTheory
