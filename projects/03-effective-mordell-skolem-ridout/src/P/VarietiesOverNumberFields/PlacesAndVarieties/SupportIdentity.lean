module
public import P.VarietiesOverNumberFields.RegularFunctions.ArithmeticCondition
public import P.VarietiesOverNumberFields.RegularFunctions.LocalRing

@[expose] public section

namespace Arithmetic.CompleteVarieties

open AlgebraicGeometry TopologicalSpace Arithmetic.V.SchemeSetting Variety

namespace ClosedsSupportIdentityCondition

variable {k : Type} [Field k] {V : Variety k}

private theorem topIffGenericPoint (Z : Closeds V.X) : Z ≠ ⊤ ↔ genericPoint V.X ∉ Z := by
  constructor
  · intro hZImpl hη
    refine hZImpl (eq_top_iff.2 fun x _ => ?_)
    exact ((genericPoint_spec V.X).specializes (Set.mem_univ x)).mem_closed Z.isClosed hη
  · rintro hη rfl
    exact hη trivial

private theorem existsOpensGenericPoint (f : V.K) :
    ∃ U : V.X.Opens, genericPoint V.X ∈ U ∧ (f ≠ 0 → ∀ y ∈ U, IsUnitAt y f) := by
  obtain ⟨U₁, h₁, hU₁⟩ := genericPointMemRegAt (regAtGenericPoint (X := V.X) f)
  obtain ⟨U₂, h₂, hU₂⟩ := genericPointMemRegAt (regAtGenericPoint (X := V.X) f⁻¹)
  exact ⟨U₁ ⊓ U₂, ⟨h₁, h₂⟩, fun hf y hy => ⟨hf, hU₁ y hy.1, hU₂ y hy.2⟩⟩

private theorem sumEqSubmodule (Φ : Set V.K) (hΦ : Φ.Finite) (h0 : 0 ∉ Φ) :
    ∃ Z : Closeds V.X, Z ≠ ⊤ ∧ ∀ x ∉ Z, ∀ f ∈ Φ, IsUnitAt x f := by
  choose U hHCEqBy hU using existsOpensGenericPoint (V := V)
  refine ⟨⟨⋃ f ∈ Φ, ((U f : Set V.X))ᶜ,
    hΦ.isClosed_biUnion fun f _ => (U f).isOpen.isClosed_compl⟩, ?_, ?_⟩
  · refine (topIffGenericPoint _).2 fun hη => ?_
    obtain ⟨f, _, hf⟩ := Set.mem_iUnion₂.mp hη
    exact hf (hHCEqBy f)
  · intro x hx f hf
    refine hU f (fun h => h0 (h ▸ hf)) x ?_
    by_contra hn
    exact hx (Set.mem_iUnion₂.mpr ⟨f, hf, hn⟩)

private theorem supportIdentity_2 (D : V.Divisor) : ∃ Z : Closeds V.X, Z ≠ ⊤ ∧ D.supportIdentity_2 ⊆ Z := by
  obtain ⟨U, hHCEqBy, hU⟩ := D.locally (genericPoint V.X)
  obtain ⟨U', hHUEqn, hU'⟩ := existsOpensGenericPoint (D.eqn (genericPoint V.X))
  refine ⟨⟨((U ⊓ U' : V.X.Opens) : Set V.X)ᶜ, (U ⊓ U').isOpen.isClosed_compl⟩, ?_, ?_⟩
  · exact (topIffGenericPoint _).2 fun hη => hη ⟨hHCEqBy, hHUEqn⟩
  · intro y hy hyU
    apply hy
    have h₁ := hU y hyU.1
    have h₂ := hU' (D.eqnNeZero _) y hyU.2
    have hy0 := D.eqnNeZero y
    have hValueNonneg_21 := D.eqnNeZero (genericPoint V.X)
    have heq : D.eqn y = D.eqn (genericPoint V.X) * (D.eqn (genericPoint V.X) / D.eqn y)⁻¹ := by
      field_simp
    rw [heq]
    exact h₂.mul h₁.fderivIdentity

private theorem mvPolynomialNeAeval_2 (ι : Type) [Finite ι] (Z : ι → Closeds V.X) (hZImpl : ∀ i, Z i ≠ ⊤) :
    ∃ Z' : Closeds V.X, Z' ≠ ⊤ ∧ ∀ i, Z i ≤ Z' := by
  refine ⟨⟨⋃ i, (Z i : Set V.X), isClosed_iUnion_of_finite fun i => (Z i).isClosed⟩, ?_, ?_⟩
  · refine (topIffGenericPoint _).2 fun hη => ?_
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hη
    exact (topIffGenericPoint _).1 (hZImpl i) hi
  · intro i x hx
    exact Set.mem_iUnion.mpr ⟨i, hx⟩

end ClosedsSupportIdentityCondition

open ClosedsSupportIdentityCondition in
theorem supportIdentity_8 : ClosedsSupportIdentityCondition := fun _ _ _ =>
  ⟨sumEqSubmodule, supportIdentity_2, mvPolynomialNeAeval_2⟩

end Arithmetic.CompleteVarieties
