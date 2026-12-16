import P.BombieriLangHeights.SearchProcedures.AvoidsCenters
import P.EffectiveAbelianVarieties.RiemannForms.ComputablePredComputable

noncomputable section

namespace Arithmetic.SearchHeights

open MvPolynomial V.SchemeSetting

namespace ArithmeticSearchHeightsCondition_2

def supportEqAlgebraMap (ρ : ℕ → ℕ) (c : SearchProcedure) : SearchProcedure := c.map fun m => (m.1, m.2.map ρ)

def pre (t : ℕ) (c : SearchProcedure) : SearchProcedure := c.map fun m => (m.1, t :: m.2)

def ackMembership : SearchProcedure := [(false, [])]

def IsSaturatedImpl (E : List SearchProcedure) (z : ℕ → ℂ) : Prop := ∀ c ∈ E, c.val z = 0

theorem searchProcedureCompDefEq {R : Type} [CommRing R] (ρ : ℕ → ℕ) (c : SearchProcedure) (z : ℕ → R) :
    (supportEqAlgebraMap ρ c).val z = c.val (z ∘ ρ) := by
  simp [supportEqAlgebraMap, SearchProcedure.val, Function.comp_def]

theorem preEqMul {R : Type} [CommRing R] (t : ℕ) (c : SearchProcedure) (z : ℕ → R) :
    (pre t c).val z = z t * c.val z := by
  induction c with
  | nil => simp [pre, SearchProcedure.val]
  | cons m c ih =>
    simp only [pre, SearchProcedure.val, List.map_cons, List.sum_cons, List.prod_cons] at ih ⊢
    rw [ih]; ring

theorem searchProcedureIdentity_2 {R : Type} [CommRing R] (p q : SearchProcedure) (z : ℕ → R) :
    (p ++ q).val z = p.val z + q.val z := by
  simp [SearchProcedure.val]

theorem valuationEqOne {R : Type} [CommRing R] (z : ℕ → R) : ackMembership.val z = 1 := by
  simp [ackMembership, SearchProcedure.val]

theorem searchProcedureIdentity_3 {R : Type} [CommRing R] (z : ℕ → R) : SearchProcedure.val z [(true, [])] = -1 := by
  simp [SearchProcedure.val]

theorem submonoidEndAppEq {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (c : SearchProcedure) (z : ℕ → R) :
    f (c.val z) = c.val (f ∘ z) := by
  simp [SearchProcedure.val, map_list_sum, map_list_prod, List.map_map, Function.comp_def, apply_ite]

theorem polynomialIdentity_19 (c : SearchProcedure) (x : ℕ → ℂ) : aeval x (c.val (X : ℕ → MvPolynomial ℕ ℤ)) = c.val x := by
  have h := submonoidEndAppEq (R := MvPolynomial ℕ ℤ) (S := ℂ) (aeval (R := ℤ) x).toRingHom c X
  simpa [Function.comp_def] using h

theorem mulIdentity_58 (x y : ℕ → ℂ) (k : ℕ) : normLeBoundedContinuousFunction x y (2 * k) = x k := by
  unfold normLeBoundedContinuousFunction; split_ifs with h
  · congr 1; omega
  · omega

theorem addIdentity_38 (x y : ℕ → ℂ) (k : ℕ) : normLeBoundedContinuousFunction x y (2 * k + 1) = y k := by
  unfold normLeBoundedContinuousFunction; split_ifs with h
  · omega
  · congr 1; omega

theorem addIdentity_179 (u : ℕ → ℂ) : normLeBoundedContinuousFunction (fun i => u (2 * i)) (fun i => u (2 * i + 1)) = u := by
  funext j; unfold normLeBoundedContinuousFunction; split_ifs with h <;> dsimp only <;> congr 1 <;> omega

theorem unfoldEqInProof_18 (σ : ℂ →+* ℂ) (x y : ℕ → ℂ) : normLeBoundedContinuousFunction (σ ∘ x) (σ ∘ y) = σ ∘ normLeBoundedContinuousFunction x y := by
  funext j; unfold normLeBoundedContinuousFunction; simp only [Function.comp]; split_ifs <;> rfl

theorem isSaturated_9 (z : ℕ → ℂ) : IsSaturatedImpl [] z := by simp [IsSaturatedImpl]

theorem isSaturatedIff_6 (c : SearchProcedure) (z : ℕ → ℂ) : IsSaturatedImpl [c] z ↔ c.val z = 0 := by simp [IsSaturatedImpl]

theorem iffIsSaturated (c : SearchProcedure) (E : List SearchProcedure) (z : ℕ → ℂ) : IsSaturatedImpl (c :: E) z ↔ c.val z = 0 ∧ IsSaturatedImpl E z := by
  simp [IsSaturatedImpl]

theorem isSaturatedIff_4 (ρ : ℕ → ℕ) (E : List SearchProcedure) (z : ℕ → ℂ) : IsSaturatedImpl (E.map (supportEqAlgebraMap ρ)) z ↔ IsSaturatedImpl E (z ∘ ρ) := by
  simp only [IsSaturatedImpl, List.forall_mem_map, searchProcedureCompDefEq]

theorem isSaturatedIff_5 {β : Type} (l : List β) (g : β → List SearchProcedure) (z : ℕ → ℂ) :
    IsSaturatedImpl (l.flatMap g) z ↔ ∀ b ∈ l, IsSaturatedImpl (g b) z :=
  ⟨fun h b hb c hc => h c (List.mem_flatMap.2 ⟨b, hb, hc⟩), fun h c hc => by
    obtain ⟨b, hb, hc⟩ := List.mem_flatMap.1 hc; exact h b hb c hc⟩

section Computability

variable {α : Type} [Primcodable α]

theorem computableGt_98 {ρ : α × ℕ → ℕ} {c : α → SearchProcedure} (hρ : Computable ρ) (hc : Computable c) :
    Computable fun a => supportEqAlgebraMap (fun j => ρ (a, j)) (c a) :=
  ComputableAlgebraicNumbers.affineHeightIdeal.map hc (h := fun a m => (m.1, m.2.map fun j => ρ (a, j)))
    ((Computable.fst.comp Computable.snd).pair (ComputableAlgebraicNumbers.affineHeightIdeal.map (Computable.snd.comp Computable.snd)
      (h := fun x j => ρ (x.1, j)) (hρ.comp ((Computable.fst.comp Computable.fst).pair Computable.snd))))

theorem computableGt_56 {ρ : α × ℕ → ℕ} {E : α → List SearchProcedure} (hρ : Computable ρ) (hE : Computable E) :
    Computable fun a => (E a).map (supportEqAlgebraMap fun j => ρ (a, j)) :=
  ComputableAlgebraicNumbers.affineHeightIdeal.map hE (h := fun a c => supportEqAlgebraMap (fun j => ρ (a, j)) c)
    (computableGt_98 (ρ := fun p : (α × SearchProcedure) × ℕ => ρ (p.1.1, p.2))
      (hρ.comp ((Computable.fst.comp Computable.fst).pair Computable.snd)) Computable.snd)

theorem computableGtPre {t : ℕ} {c : α → SearchProcedure} (hc : Computable c) : Computable fun a => pre t (c a) :=
  ComputableAlgebraicNumbers.affineHeightIdeal.map hc (h := fun _ m => (m.1, t :: m.2))
    ((Computable.fst.comp Computable.snd).pair
      (ComputableAlgebraicNumbers.affineHeightIdeal.logGtRec (Computable.snd.comp Computable.snd) (Computable.const t)))

end Computability

end ArithmeticSearchHeightsCondition_2

end Arithmetic.SearchHeights
