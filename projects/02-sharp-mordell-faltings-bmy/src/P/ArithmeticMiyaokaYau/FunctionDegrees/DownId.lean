import P.ArithmeticMiyaokaYau.FunctionDegrees.VarPure
noncomputable section
namespace Arithmetic.EffectiveFormImpl
namespace IdVarTheory
open MvPolynomial FunctionFieldCurves
open scoped Classical

abbrev FamImpl {Γ : EtaleCoordinates} (C : ∀ π, Γ.X π → FieldAlgTopParData) (W : Γ.P → Type) (D : Γ.P → ℕ) (π : Γ.P) (x : Γ.X π) : Type 1 :=
  ULift.{1} {f : W π → (C π x).K // ∀ w, ∃ y, f w = (C π x).analyticAtIdentity (D π) y}

def DownCondition {Γ : EtaleCoordinates} (C : ∀ π, Γ.X π → FieldAlgTopParData) (W : Γ.P → Type) (D : Γ.P → ℕ) (π : Γ.P) (x : Γ.X π)
    (a : FamImpl C W D π x) (v : W π × B → ℂ) : Prop :=
  ∀ w, a.down.1 w = (C π x).analyticAtIdentity (D π) fun m => v (w, m)

theorem existsDownCondition {Γ : EtaleCoordinates} (C : ∀ π, Γ.X π → FieldAlgTopParData) (W : Γ.P → Type) (D : Γ.P → ℕ) (π : Γ.P) (x : Γ.X π)
    (a : FamImpl C W D π x) : ∃ v, DownCondition C W D π x a v := by
  choose y hy using a.down.2
  exact ⟨fun q => y q.1 q.2, hy⟩

abbrev etaleCoordinates_12 (Γ : EtaleCoordinates) (C : ∀ π, Γ.X π → FieldAlgTopParData) (W : Γ.P → Type) (D : Γ.P → ℕ) : EtaleCoordinates :=
  Γ.ext (FamImpl C W D) (fun π => W π × B) (DownCondition C W D) (existsDownCondition C W D)

abbrev etaleCoordinates_15 (Γ : EtaleCoordinates) (W : Γ.P → Type) : EtaleCoordinates := (Γ.comapDistinct W).contDiffAtEqFderiv_2.ackBound fun _ => B

abbrev etaleCoordinates_16 (Γ : EtaleCoordinates) (C : ∀ π, Γ.X π → FieldAlgTopParData) (W : Γ.P → Type) (D : Γ.P → ℕ) : EtaleCoordinates :=
  (etaleCoordinates_15 Γ W).ext (fun q x => FamImpl C W D q.1.1 x.1) (fun q => W q.1.1 × B)
    (fun q x a v => DownCondition C W D q.1.1 x.1 a v) (fun q x a => existsDownCondition C W D q.1.1 x.1 a)

def etaleCoordinatesComapDistinct (Γ : EtaleCoordinates) (C : ∀ π, Γ.X π → FieldAlgTopParData) (W : Γ.P → Type) (D : Γ.P → ℕ) :
    Hom (((etaleCoordinates_12 Γ C W D).comapDistinct W).contDiffAtEqFderiv_2.ackBound fun _ => B) (etaleCoordinates_16 Γ C W D) :=
  ⟨fun q => q, lamInProof.id', fun s => ⟨(s.1.1, s.2), s.1.2⟩,
    fun _ => Sum.elim (Sum.elim (fun g => .inl (.inl g)) .inr) (fun w => .inl (.inr w)),
    fun _ _ _ h => ⟨⟨h.1.1, h.2⟩, h.1.2⟩⟩

def etaleCoordinatesAckBound_2 (Γ : EtaleCoordinates) (W : Γ.P → Type) (W' : (etaleCoordinates_15 Γ W).P → Type) : Hom ((etaleCoordinates_15 Γ W).ackBound W') Γ :=
  (Hom.ackBound_11 _ _).trans ((Hom.ackBound_11 _ _).trans ((Hom.ofNatGt _).trans (Hom.comapDistinct_2 Γ W)))

section
variable (hD : PureEtaleCoordinatesSubmoduleData) (hT : GraphEtaleCoordinatesSubmoduleData) (hP : MvPolynomialDegreeOfCoeffParData) (hR : InlCondition)
variable {Γ : EtaleCoordinates} {C : ∀ π, Γ.X π → FieldAlgTopParData}
include hD hT hP hR

theorem submoduleRecInl (hC : submonoidEnd Γ C) {φ : ∀ π x, (C π x).K} {e : Γ.P → ℕ} (mapMulMulNeZeroEq : lamInProof e) (he : ∀ π x, toNatInProof ℂ (φ π x) ≤ e π)
    (h : ∀ (Γ' : EtaleCoordinates) (ρ : Hom Γ' Γ) ψ, LamToNatCondition Γ' (ρ.expMemC C) ψ → submoduleInProof_43 Γ' fun π x => ψ π x = φ (ρ.par π) (ρ.pt x)) :
    LamToNatCondition Γ C φ :=
  ⟨⟨e, mapMulMulNeZeroEq, he⟩, submoduleInProof_43.congr (h _ (recInl_4 Γ) _ (matrixLamGt hD hT hP hR (hC.pull (recInl_4 Γ)) (lamInProof.snd lamInProof.id')
    (hD.var (Γ := Γ.contDiffAtEqFderiv_2) fun _ => B))) fun _ _ => eq_comm⟩

theorem etaleCoordinatesGtDown (hC : submonoidEnd Γ C) {W : Γ.P → Type} {D : Γ.P → ℕ} (explicitBounds_8 : lamInProof D) :
    ComapDistinctCondition_2 (etaleCoordinates_12 Γ C W D) ((Hom.idInl Γ _ _ _ _).expMemC C) W fun _ x => x.2.down.1 := by
  obtain ⟨n, matrixInProof_26, hn⟩ := hC.1
  refine ⟨⟨fun p => 4 * D p.1 * n p.1, (((lamInProof.const 4).mul explicitBounds_8).mul matrixInProof_26).comp (lamInProof.matrixGt_2 lamInProof.id'), fun p x => ?_⟩, ?_⟩
  · show toNatInProof ℂ (x.2.down.1 p.2) ≤ 4 * D p.1 * n p.1
    obtain ⟨y, hy⟩ := x.2.down.2 p.2
    rw [hy]
    exact (hR _ _ (hn p.1 x.1)).1 _ _
  have hb : submoduleInProof_43 ((etaleCoordinates_15 Γ W).ackBound fun q => W q.1.1 × B) fun q x =>
      (C q.1.1 x.1.1).analyticAtIdentity (D q.1.1) (fun m => x.2 (q.1.2, m)) = (C q.1.1 x.1.1).analyticAtIdentity q.2 x.1.2 :=
    submoduleIdentity_95 hD hT hP (hC.pull (etaleCoordinatesAckBound_2 Γ W fun q => W q.1.1 × B))
      (explicitBounds_8.comp (etaleCoordinatesAckBound_2 Γ W fun q => W q.1.1 × B).powDvdIdeal) (lamInProof.snd lamInProof.id')
      (pullComapDistinctGt (hD.var (Γ := etaleCoordinates_15 Γ W) fun q => W q.1.1 × B) fun q m => (q.1.2, m))
      (ComapDistinctCondition.pull (hD.var (Γ := (Γ.comapDistinct W).contDiffAtEqFderiv_2) fun _ => B) (Hom.ackBound_11 (etaleCoordinates_15 Γ W) _))
  have he : submoduleInProof_43 (etaleCoordinates_16 Γ C W D) fun q x => x.2.down.1 q.1.2 = (C q.1.1 x.1.1).analyticAtIdentity q.2 x.1.2 :=
    hD.complexInProof_4 (Γ := etaleCoordinates_15 Γ W) (Y := fun q x => FamImpl C W D q.1.1 x.1) (W := fun q => W q.1.1 × B)
      (r := fun q x a v => DownCondition C W D q.1.1 x.1 a v) (h := fun q x a => existsDownCondition C W D q.1.1 x.1 a)
      (R := fun q x a => a.down.1 q.1.2 = (C q.1.1 x.1).analyticAtIdentity q.2 x.2)
      (R' := fun q x v => (C q.1.1 x.1).analyticAtIdentity (D q.1.1) (fun m => v (q.1.2, m)) = (C q.1.1 x.1).analyticAtIdentity q.2 x.2) hb
      fun q x a v hvImpl => by rw [hvImpl q.1.2]
  exact submoduleInProof_43.congr (he.pull (etaleCoordinatesComapDistinct Γ C W D)) fun _ _ => Iff.rfl

theorem submoduleGt_67 (hC : submonoidEnd Γ C) {W : Γ.P → Type} {R : ∀ π x, (W π → (C π x).K) → Prop} (e : Γ.P → ℕ) (mapMulMulNeZeroEq : lamInProof e)
    (hb : ∀ π x f, R π x f → ∃ f', (∀ w, toNatInProof ℂ (f' w) ≤ e π) ∧ R π x f')
    (hInsertNotMem : ∀ (Γ' : EtaleCoordinates) (ρ : Hom Γ' Γ) f, ComapDistinctCondition_2 Γ' (ρ.expMemC C) (fun π => W (ρ.par π)) f →
      submoduleInProof_43 Γ' fun π x => R (ρ.par π) (ρ.pt x) (f π x)) : submoduleInProof_43 Γ fun π x => ∃ f, R π x f := by
  obtain ⟨n, matrixInProof_26, hn⟩ := hC.1
  obtain ⟨D, explicitBounds_8, hDle⟩ : ∃ D : Γ.P → ℕ, lamInProof D ∧ ∀ π k, k ≤ e π → k + (n π + 1) ^ 2 ≤ D π :=
    ⟨_, mapMulMulNeZeroEq.add ((matrixInProof_26.add (lamInProof.const 1)).pow (lamInProof.const 2)), fun π k hk => Nat.add_le_add_right hk _⟩
  have h1 : submoduleInProof_43 (Γ.ackBound fun π => W π × B) fun π x => ∃ a, DownCondition C W D π x.1 a x.2 :=
    submoduleInProof_43.congr (hD.pure fun _ => True) fun π x => iff_true_intro
      ⟨⟨⟨fun w => (C π x.1).analyticAtIdentity (D π) fun m => x.2 (w, m), fun _ => ⟨_, rfl⟩⟩⟩, fun _ => rfl⟩
  have h2 : submoduleInProof_43 (etaleCoordinates_12 Γ C W D) fun π x => R π x.1 x.2.down.1 :=
    hInsertNotMem (etaleCoordinates_12 Γ C W D) (Hom.idInl Γ (FamImpl C W D) (fun π => W π × B) (DownCondition C W D) (existsDownCondition C W D))
      (fun _ x => x.2.down.1) (etaleCoordinatesGtDown hD hT hP hR hC explicitBounds_8)
  refine submoduleInProof_43.congr (hD.hSubmoduleGt (Γ := Γ) (Y := FamImpl C W D) (W := fun π => W π × B) (r := DownCondition C W D)
    (h := existsDownCondition C W D) (R := fun π x a => R π x a.down.1) h1 h2) fun π x =>
    ⟨fun ⟨f, hf⟩ => ?_, fun ⟨a, ha⟩ => ⟨_, ha⟩⟩
  obtain ⟨f', hf', hr⟩ := hb π x f hf
  exact ⟨⟨⟨f', fun w => (hR _ _ (hn π x)).2 _ _ (hDle π _ (hf' w))⟩⟩, hr⟩

end
end IdVarTheory
end Arithmetic.EffectiveFormImpl

