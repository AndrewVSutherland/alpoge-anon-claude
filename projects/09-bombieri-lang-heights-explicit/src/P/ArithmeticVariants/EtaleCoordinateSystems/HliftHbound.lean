module
public import P.ArithmeticVariants.EtaleCoordinateSystems.LiftConditionCondition

@[expose] public section

noncomputable section
namespace Arithmetic.Variants.LogDerivativeLemmas.StrictDerivationTheory
open Arithmetic.V Arithmetic.V.EffectiveForm

namespace DerivationFamCondition_3

private theorem aevalIdentity_27 {σ K L : Type} [CommRing K] [CommRing L] (f : K →+* L) (v : σ → K)
    (P : MvPolynomial σ ℤ) : MvPolynomial.aeval (f ∘ v) P = f (MvPolynomial.aeval v P) := by
  have h := congrArg (fun ψ => ψ P) (MvPolynomial.comp_aeval (R := ℤ) v f.toIntAlgHom)
  change MvPolynomial.aeval (fun i => f (v i)) P = _
  simpa using h.symm

theorem algOfSizeIff_2 {τ K L : Type} [CommRing K] [CommRing L] (f : K →+* L) (hf : Function.Injective f)
    (g : ℕ) (y : τ → K) (x : K) : AlgOfSize g (f ∘ y) (f x) ↔ AlgOfSize g y x := by
  have hvImpl : (fun o : Option τ => o.elim (f x) (f ∘ y)) = f ∘ fun o : Option τ => o.elim x y := by
    funext o; cases o <;> rfl
  unfold AlgOfSize Exceptional
  simp only [hvImpl, aevalIdentity_27, map_eq_zero_iff f hf]

theorem matrixDetIdentity_6 {K L : Type} [Field K] [CharZero K] [Field L] [CharZero L] {s : ℕ} (f : K →+* L)
    (D : Fin s → Derivation ℚ K K) (D' : Fin s → Derivation ℚ L L) (hD : ∀ a u, D' a (f u) = f (D a u))
    (u : Fin s → K) : matrixDet_2 D' (f ∘ u) = f (matrixDet_2 D u) := by
  unfold matrixDet_2
  rw [RingHom.map_det]
  congr 1
  ext a i
  simp [hD, map_div₀]

theorem unfoldMapDivEq {K L : Type} [Field K] [CharZero K] [Field L] [CharZero L] {s : ℕ} (f : K →+* L)
    (D : Fin s → Derivation ℚ K K) (D' : Fin s → Derivation ℚ L L) (hD : ∀ a u, D' a (f u) = f (D a u))
    (τ : Fin s → K) (b : Fin s) (u : K) : matrixDetUpdate D' (f ∘ τ) b (f u) = f (matrixDetUpdate D τ b u) := by
  unfold matrixDetUpdate
  rw [map_div₀, ← matrixDetIdentity_6 f D D' hD, ← matrixDetIdentity_6 f D D' hD, Function.comp_update]

end DerivationFamCondition_3

open DerivationFamCondition_3 in
theorem hliftHbound : ValuationConditionCondition_53 := by
  intro hlift G hbound E g s γ _ c D τ b hc hτ O hO strict hgen x hx hxs
  let ι := algebraMap E.K (AlgebraicClosure E.K)
  let φ : E.K →ₐ[ℚ] AlgebraicClosure E.K := (Algebra.ofId E.K (AlgebraicClosure E.K)).restrictScalars ℚ
  have hι : Function.Injective ι := ι.injective
  let E' : FieldCharZeroCharZeroQuotData := ⟨AlgebraicClosure E.K, E.τ, ι ∘ E.y, E.indep.map' (f := φ) hι⟩
  have : IsAlgClosed E'.K := inferInstanceAs (IsAlgClosed (AlgebraicClosure E.K))
  choose D' hD' using fun a => hlift E.K (D a)
  have hGenIdentity_3 : gen (ι ∘ c) = (gen c).map φ := by
    rw [IntermediateField.adjoin_map, ← Set.range_comp]
    rfl
  have hmem : ∀ z : gen c, ι z ∈ gen (ι ∘ c) := fun z => by
    rw [hGenIdentity_3]
    exact (IntermediateField.mem_map _).2 ⟨z, z.2, rfl⟩
  let ψ : gen c →+* gen (ι ∘ c) := (ι.comp (algebraMap (gen c) E.K)).codRestrict (gen (ι ∘ c)) hmem
  have hψ : Function.Injective ψ := fun z w h => Subtype.ext (hι (congrArg Subtype.val h))
  have halg : IsAlgebraic (gen (ι ∘ c)) (ι x) := hx.ringHom_of_comp_eq ψ ι hψ (by ext z; rfl)
  have hfam : E'.FamImpl g (ι ∘ c) := ⟨hc.1, hc.2.1, fun l => (algOfSizeIff_2 ι hι g E.y (c l)).2 (hc.2.2 l)⟩
  have hjacImpl : matrixDet_2 D' (ι ∘ τ) ≠ 0 := by
    rw [matrixDetIdentity_6 ι D D' hD']
    exact (map_ne_zero ι).2 hτ
  have finsuppSingle_53 : ∀ f ∈ gen (ι ∘ c), AlgOfSize (G g) E'.y f →
      ValuationStrictCondition_2 O strict (matrixDetUpdate D' (ι ∘ τ) b f) f := by
    intro f hf hfsImpl
    rw [hGenIdentity_3] at hf
    obtain ⟨f₀, hf₀, rfl⟩ := (IntermediateField.mem_map _).1 hf
    change AlgOfSize _ (ι ∘ E.y) (ι f₀) at hfsImpl
    change ValuationStrictCondition_2 O strict (matrixDetUpdate D' (ι ∘ τ) b (ι f₀)) (ι f₀)
    rw [unfoldMapDivEq ι D D' hD']
    exact hgen f₀ hf₀ ((algOfSizeIff_2 ι hι _ E.y f₀).1 hfsImpl)
  have key := hbound E' O g s γ (ι ∘ c) D' (ι ∘ τ) b hO hfam hjacImpl strict finsuppSingle_53 (ι x) halg
    ((algOfSizeIff_2 ι hι g E.y x).2 hxs)
  rwa [unfoldMapDivEq ι D D' hD'] at key

end Arithmetic.Variants.LogDerivativeLemmas.StrictDerivationTheory
