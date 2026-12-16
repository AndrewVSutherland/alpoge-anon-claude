module

public import P.Framework.SubmoduleSystems.MeasuredSystems.ComapSubmodule2

@[expose] public section

open scoped BigOperators
noncomputable section
namespace ArithmeticProofFramework.CompLeftFromRowsTheory
open SubmoduleSystem
universe u
variable {R : Type} [CommRing R] {M : SubmoduleSystem.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ]
  {𝒰 : Set (M.Sub Unit)}

def SubMatrixLowRelEqCases (𝒰 : Set (M.Sub Unit)) {ι : Type} (A : M.Sub ι) : Prop :=
  ∃ (n m : Type) (_ : Fintype n) (_ : Fintype m) (U : n → M.Sub Unit) (k : Matrix m n R)
    (p : Matrix ι n R),
    (∀ j, U j ∈ 𝒰 ∨ U j = ⊤) ∧
      ∀ y, y ∈ A.1 ↔ ∃ x, (∀ j, (fun _ => x j) ∈ (U j).1) ∧ arithmeticAction M.W k x = 0 ∧ arithmeticAction M.W p x = y

private theorem elimIff_2 {α β : Type} {f : α → M.W} {g : β → M.W} :
    Sum.elim f g = 0 ↔ f = 0 ∧ g = 0 := by
  rw [← Sum.elim_zero_zero, Sum.elim_eq_iff]

theorem SubMatrixLowRelEqCases.gen {U} (hU : U ∈ 𝒰) : SubMatrixLowRelEqCases 𝒰 U :=
  ⟨Unit, Empty, inferInstance, inferInstance, fun _ => U, 0, 1, fun _ => .inl hU, fun y => by
    simp; exact ⟨fun h _ => h, (· ())⟩⟩

theorem SubMatrixLowRelEqCases.numberFieldEqOne : SubMatrixLowRelEqCases 𝒰 (⊥ : M.Sub ι) :=
  ⟨Empty, Empty, inferInstance, inferInstance, Empty.elim, 0, 0, (·.elim), fun y => by
    simp [eq_comm]⟩

theorem SubMatrixLowRelEqCases.map (t : Matrix κ ι R) {A : M.Sub ι} (h : SubMatrixLowRelEqCases 𝒰 A) : SubMatrixLowRelEqCases 𝒰 (A.map t) := by
  obtain ⟨n, m, _, _, U, k, p, hU, hA⟩ := h
  exact ⟨n, m, inferInstance, inferInstance, U, k, t * p, hU, fun y => by
    simp [hA, arithmeticActionIdentity, and_assoc]⟩

theorem SubMatrixLowRelEqCases.comapSubmodule (t : Matrix κ ι R) {B : M.Sub κ} (h : SubMatrixLowRelEqCases 𝒰 B) : SubMatrixLowRelEqCases 𝒰 (B.comap t) := by
  obtain ⟨n, m, _, _, U, k, p, hU, hB⟩ := h
  refine ⟨n ⊕ ι, m ⊕ κ, inferInstance, inferInstance, Sum.elim U fun _ => ⊤,
    Matrix.fromRows (Matrix.fromCols k 0) (Matrix.fromCols p (-t)), selImpl R Sum.inr,
    Sum.forall.2 ⟨hU, fun _ => .inr rfl⟩, fun y => ?_⟩
  simp only [Sub.submoduleSystemIffArithmeticAction, hB, arithmeticActionEqElim, arithmeticActionIdentity_6, arithmeticActionEqZero, arithmeticActionIdentity_11, add_zero,
    add_neg_eq_zero, arithmeticActionIdentity_7, elimIff_2, Sum.forall, Sum.elim_inl, Sum.elim_inr,
    Sub.subEqTop_6, Submodule.mem_top, implies_true, and_true]
  constructor
  · rintro ⟨x, hx, hk, hp⟩
    exact ⟨Sum.elim x y, hx, ⟨hk, hp⟩, Sum.elim_comp_inr _ _⟩
  · rintro ⟨w, hw, ⟨hk, hp⟩, rfl⟩
    exact ⟨_, hw, hk, hp⟩

theorem SubMatrixLowRelEqCases.submoduleEqTop {A B : M.Sub ι} (h : SubMatrixLowRelEqCases 𝒰 A) (h' : SubMatrixLowRelEqCases 𝒰 B) : SubMatrixLowRelEqCases 𝒰 (A ⊔ B) := by
  obtain ⟨n, m, _, _, U, k, p, hU, hA⟩ := h
  obtain ⟨n', m', _, _, U', k', p', hU', hB⟩ := h'
  refine ⟨n ⊕ n', m ⊕ m', inferInstance, inferInstance, Sum.elim U U',
    Matrix.fromRows (Matrix.fromCols k 0) (Matrix.fromCols 0 k'), Matrix.fromCols p p',
    Sum.forall.2 ⟨hU, hU'⟩, fun y => ?_⟩
  simp only [Sub.subMatrixEq_2, Submodule.mem_sup, hA, hB, arithmeticActionEqElim, arithmeticActionIdentity_6, arithmeticActionEqZero, add_zero,
    zero_add, elimIff_2, Sum.forall, Sum.elim_inl, Sum.elim_inr]
  constructor
  · rintro ⟨_, ⟨x, hx, hk, rfl⟩, _, ⟨x', hx', hk', rfl⟩, rfl⟩
    exact ⟨Sum.elim x x', ⟨hx, hx'⟩, ⟨hk, hk'⟩, rfl⟩
  · rintro ⟨w, ⟨hw, hw'⟩, ⟨hk, hk'⟩, rfl⟩
    exact ⟨_, ⟨_, hw, hk, rfl⟩, _, ⟨_, hw', hk', rfl⟩, rfl⟩

theorem SubMatrixLowRelEqCases.degreeOfLeN {A B : M.Sub ι} (h : SubMatrixLowRelEqCases 𝒰 A) (h' : SubMatrixLowRelEqCases 𝒰 B) : SubMatrixLowRelEqCases 𝒰 (A ⊓ B) := by
  obtain ⟨n, m, _, _, U, k, p, hU, hA⟩ := h
  obtain ⟨n', m', _, _, U', k', p', hU', hB⟩ := h'
  refine ⟨n ⊕ n', (m ⊕ m') ⊕ ι, inferInstance, inferInstance, Sum.elim U U',
    Matrix.fromRows (Matrix.fromRows (Matrix.fromCols k 0) (Matrix.fromCols 0 k'))
      (Matrix.fromCols p (-p')), Matrix.fromCols p 0, Sum.forall.2 ⟨hU, hU'⟩, fun y => ?_⟩
  simp only [Sub.subMatrixEq, Submodule.mem_inf, hA, hB, arithmeticActionEqElim, arithmeticActionIdentity_6, arithmeticActionEqZero, arithmeticActionIdentity_11,
    add_zero, zero_add, add_neg_eq_zero, elimIff_2, Sum.forall, Sum.elim_inl, Sum.elim_inr]
  constructor
  · rintro ⟨⟨x, hx, hk, rfl⟩, x', hx', hk', hp⟩
    exact ⟨Sum.elim x x', ⟨hx, hx'⟩, ⟨⟨hk, hk'⟩, hp.symm⟩, rfl⟩
  · rintro ⟨w, ⟨hw, hw'⟩, ⟨⟨hk, hk'⟩, hp⟩, rfl⟩
    exact ⟨⟨_, hw, hk, rfl⟩, _, hw', hk', hp.symm⟩

theorem genBot_2 {A : M.Sub ι} (h : GeneratedBy 𝒰 ι A) : SubMatrixLowRelEqCases 𝒰 A := by
  induction h with
  | gen hU => exact SubMatrixLowRelEqCases.gen hU
  | bot => exact SubMatrixLowRelEqCases.numberFieldEqOne
  | inf _ _ ha hb => exact ha.degreeOfLeN hb
  | sup _ _ ha hb => exact ha.submoduleEqTop hb
  | map t _ ha => exact ha.map t
  | comap t _ hb => exact hb.comapSubmodule t

theorem SubMatrixLowRelEqCases.fin {A : M.Sub ι} (h : SubMatrixLowRelEqCases 𝒰 A) :
    ∃ (n m : ℕ) (U : Fin n → M.Sub Unit) (k : Matrix (Fin m) (Unit × Fin n) R)
      (p : Matrix ι (Unit × Fin n) R),
      (∀ j, U j ∈ 𝒰 ∨ U j = ⊤) ∧ A = (Sub.pi U ⊓ Sub.comap k ⊥).map p := by
  obtain ⟨n, m, _, _, U, k, p, hU, hA⟩ := h
  let e := Fintype.equivFin n
  let e' := Fintype.equivFin m
  let g : n → Unit × Fin (Fintype.card n) := fun j => ((), e j)
  refine ⟨_, _, U ∘ e.symm, selImpl R e'.symm * k * selImpl R g, p * selImpl R g, fun j => hU _, ?_⟩
  ext y
  rw [hA, Sub.specIffTop]
  simp only [Sub.subMatrixEq, Submodule.mem_inf, Sub.submoduleSystemIff, Sub.submoduleSystemIffArithmeticAction, Sub.subEqBot_3,
    Submodule.mem_bot, arithmeticActionIdentity, arithmeticActionIdentity_7]
  constructor
  · rintro ⟨x, hx, hk, rfl⟩
    exact ⟨fun q => x (e.symm q.2), ⟨fun j => hx _, by simp [g, Function.comp_def, hk]; rfl⟩,
      by simp [g, Function.comp_def]⟩
  · rintro ⟨z, ⟨hz, hk⟩, rfl⟩
    refine ⟨z ∘ g, fun j => by simpa [g] using hz (e j), funext fun j => ?_, rfl⟩
    simpa using congrFun hk (e' j)

end ArithmeticProofFramework.CompLeftFromRowsTheory
