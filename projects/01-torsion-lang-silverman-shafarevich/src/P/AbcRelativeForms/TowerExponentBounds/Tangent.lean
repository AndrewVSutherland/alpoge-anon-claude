import P.AbcRelativeForms.TowerExponentBounds.DerivationPderiv

noncomputable section
namespace Arithmetic.RelativeForm.PderivCInrInjectiveTheory
open MvPolynomial Arithmetic.V Arithmetic.V.GrowthSteps Arithmetic.RelativeForm.PderivXSubstitutionTheory
open Arithmetic.V.EffectiveLogDerivatives.TopologicalSpaceENNRealCondition (subst)

variable {k : Type} [Field k] {d N : ℕ} (𝓛 : IsAlgClosedCharZeroCondition_2 (Fin d) 0) (a : Fin d → k) (ξ : Fin N → MvPolynomial (Fin d) ℤ)

abbrev UnivCarrier : Type := {l : Fin d // l ∉ Finset.univ.map 𝓛.e}

abbrev AevalCarrier : Type := {i : Fin N // aeval a (ξ i) ≠ 0}

instance : Fintype (AevalCarrier a ξ) := Fintype.ofFinite _

abbrev VariantsImpl : Type := UnivCarrier 𝓛 ⊕ (Unit ⊕ AevalCarrier a ξ)

abbrev uNeFinrank : ℕ := Fintype.card (VariantsImpl 𝓛 a ξ)

def cardOnePoint_2 : Fin (uNeFinrank 𝓛 a ξ) ≃ VariantsImpl 𝓛 a ξ := (Fintype.equivFin _).symm

abbrev ArithmeticRelativeFormCarrier : Type := Fin 𝓛.s ⊕ Fin (uNeFinrank 𝓛 a ξ)

variable {𝓛} in
def memMap {l : Fin d} (h : l ∈ Finset.univ.map 𝓛.e) : Fin 𝓛.s := (Finset.mem_map.1 h).choose

variable {𝓛} in
theorem memMapEqL {l : Fin d} (h : l ∈ Finset.univ.map 𝓛.e) : 𝓛.e (memMap h) = l :=
  (Finset.mem_map.1 h).choose_spec.2

theorem univMembership_2 (j : Fin 𝓛.s) : 𝓛.e j ∈ Finset.univ.map 𝓛.e := Finset.mem_map_of_mem _ (Finset.mem_univ j)

def shift (l : Fin d) : ℤ := by
  classical
  exact if a l = 0 then 1 else 0

theorem shiftNeZero_2 (l : Fin d) : a l + shift a l ≠ 0 := by
  unfold shift
  split_ifs with h <;> simp [h]

theorem shiftLeOne (l : Fin d) : (shift a l).natAbs ≤ 1 := by
  unfold shift
  split_ifs <;> simp

def mvPolynomialInProof_197 (δ : VariantsImpl 𝓛 a ξ) : MvPolynomial (ArithmeticRelativeFormCarrier 𝓛 a ξ) ℤ := X (.inr ((cardOnePoint_2 𝓛 a ξ).symm δ))

def coordImpl (l : Fin d) : MvPolynomial (ArithmeticRelativeFormCarrier 𝓛 a ξ) ℤ :=
  if h : l ∈ Finset.univ.map 𝓛.e then X (.inl (memMap h)) else mvPolynomialInProof_197 𝓛 a ξ (.inl ⟨l, h⟩) - C (shift a l)

omit [Field k] in
theorem memMapEqJ (j : Fin 𝓛.s) (h : 𝓛.e j ∈ Finset.univ.map 𝓛.e) : memMap h = j :=
  𝓛.e.injective (memMapEqL h)

theorem coordEqInl (j : Fin 𝓛.s) : coordImpl 𝓛 a ξ (𝓛.e j) = X (.inl j) := by
  simp only [coordImpl, univMembership_2, ↓reduceDIte, memMapEqJ]

theorem coordEqMvPolynomial (u : UnivCarrier 𝓛) : coordImpl 𝓛 a ξ u.1 = mvPolynomialInProof_197 𝓛 a ξ (.inl u) - C (shift a u.1) := by
  simp only [coordImpl, u.2, ↓reduceDIte]

def lift (P : MvPolynomial (𝓛.γ ⊕ Fin d) ℤ) : MvPolynomial (𝓛.γ ⊕ ArithmeticRelativeFormCarrier 𝓛 a ξ) ℤ :=
  aeval (Sum.elim (fun g => X (.inl g)) fun l => rename .inr (coordImpl 𝓛 a ξ l)) P

def matrixCard : VariantsImpl 𝓛 a ξ → MvPolynomial (𝓛.γ ⊕ ArithmeticRelativeFormCarrier 𝓛 a ξ) ℤ
  | .inl u => lift 𝓛 a ξ (𝓛.R u.1)
  | .inr (.inl _) => rename .inr (mvPolynomialInProof_197 𝓛 a ξ (.inr (.inl ()))) - 1
  | .inr (.inr z) => rename .inr (mvPolynomialInProof_197 𝓛 a ξ (.inr (.inr z))) - lift 𝓛 a ξ (rename .inr (ξ z.1))

def supportMatrix : IsAlgClosedCharZeroCondition_2 (Fin 𝓛.s) (uNeFinrank 𝓛 a ξ) where
  γ := 𝓛.γ
  c := 𝓛.c
  s := 𝓛.s
  e := Function.Embedding.refl _
  R := fun _ => 0
  ρ := fun j => matrixCard 𝓛 a ξ (cardOnePoint_2 𝓛 a ξ j)

def variantsInProof_2 : VariantsImpl 𝓛 a ξ → k
  | .inl u => a u.1 + shift a u.1
  | .inr (.inl _) => 1
  | .inr (.inr z) => aeval a (ξ z.1)

def valuationIdentity_4 : ArithmeticRelativeFormCarrier 𝓛 a ξ → k := Sum.elim (a ∘ 𝓛.e) fun j => variantsInProof_2 𝓛 a ξ (cardOnePoint_2 𝓛 a ξ j)

def variantsInProof (v : Matrix (Fin 𝓛.s) (Fin d) k) (i : Fin 𝓛.s) : VariantsImpl 𝓛 a ξ → k
  | .inl u => v i u.1
  | .inr (.inl _) => 0
  | .inr (.inr z) => ∑ l, aeval a (pderiv l (ξ z.1)) * v i l

def tangentImpl (v : Matrix (Fin 𝓛.s) (Fin d) k) : Matrix (Fin 𝓛.s) (ArithmeticRelativeFormCarrier 𝓛 a ξ) k :=
  fun i => Sum.elim (fun j => if i = j then 1 else 0) fun j => variantsInProof 𝓛 a ξ v i (cardOnePoint_2 𝓛 a ξ j)

theorem aevalEqVariants (δ : VariantsImpl 𝓛 a ξ) : aeval (valuationIdentity_4 𝓛 a ξ) (mvPolynomialInProof_197 𝓛 a ξ δ) = variantsInProof_2 𝓛 a ξ δ := by
  simp [mvPolynomialInProof_197, valuationIdentity_4]

theorem aevalEqAlgebraMap_7 (l : Fin d) : aeval (valuationIdentity_4 𝓛 a ξ) (coordImpl 𝓛 a ξ l) = a l := by
  by_cases h : l ∈ Finset.univ.map 𝓛.e
  · simp only [coordImpl, h, ↓reduceDIte]
    simp [valuationIdentity_4, memMapEqL h]
  · rw [coordEqMvPolynomial 𝓛 a ξ ⟨l, h⟩, map_sub, aevalEqVariants]
    simp [variantsInProof_2]

theorem aevalEqElim (c : 𝓛.γ → k) :
    (fun m => aeval (Sum.elim c (valuationIdentity_4 𝓛 a ξ))
      (Sum.elim (fun g => X (.inl g)) (fun l => rename .inr (coordImpl 𝓛 a ξ l)) m : MvPolynomial _ ℤ)) =
      Sum.elim c a := by
  funext m
  rcases m with g | l
  · simp
  · simp only [Sum.elim_inr, aeval_rename]
    exact aevalEqAlgebraMap_7 𝓛 a ξ l

theorem derivationIdentity_8 (c : 𝓛.γ → k) (P : MvPolynomial (𝓛.γ ⊕ Fin d) ℤ) :
    derivationInProof_2 c (valuationIdentity_4 𝓛 a ξ) (lift 𝓛 a ξ P) = derivationInProof_2 c a P := by
  rw [derivationEqAeval, derivationEqAeval, lift, aevalIdentity_52, aevalEqElim]

variable {𝓛 a}

theorem derivationEqZero_3 (c : 𝓛.γ → k) (hS : LamAevalCondition 𝓛 c a) (δ : VariantsImpl 𝓛 a ξ) :
    derivationInProof_2 c (valuationIdentity_4 𝓛 a ξ) (matrixCard 𝓛 a ξ δ) = 0 := by
  rcases δ with u | _ | z
  · rw [matrixCard, derivationIdentity_8, ← aevalIdentity_15]
    exact hS.1 u.1 u.2
  · simp [matrixCard, derivationEqAeval, aeval_rename, aevalEqVariants, variantsInProof_2]
  · rw [matrixCard, map_sub, derivationIdentity_8, derivationEqAeval, derivationEqAeval, aeval_rename, aeval_rename]
    simp [Function.comp_def, aevalEqVariants, variantsInProof_2]

theorem valuationIdentityNeZero (ha : ∀ i, a (𝓛.e i) ≠ 0) (l : ArithmeticRelativeFormCarrier 𝓛 a ξ) : valuationIdentity_4 𝓛 a ξ l ≠ 0 := by
  rcases l with j | j
  · exact ha j
  · simp only [valuationIdentity_4, Sum.elim_inr]
    rcases cardOnePoint_2 𝓛 a ξ j with u | _ | z
    · exact shiftNeZero_2 a u.1
    · exact one_ne_zero
    · exact z.2

end Arithmetic.RelativeForm.PderivCInrInjectiveTheory
