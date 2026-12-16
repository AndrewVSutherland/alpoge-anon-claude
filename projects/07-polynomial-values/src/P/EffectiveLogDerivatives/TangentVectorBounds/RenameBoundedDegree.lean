module
public import P.EffectiveLogDerivatives.TangentVectorBounds.DualConditionEtaleCoordinates

@[expose] public section

namespace Arithmetic.Variants.LogDerivativeLemmas.RenameSubfieldTheory
open MvPolynomial Arithmetic.V Arithmetic.V.EffectiveForm

namespace InjectiveAlgOfSizeCondition

theorem boundedDegreeRename {σ σ' : Type} {f : σ → σ'} (hf : Function.Injective f) {g : ℕ} {H : MvPolynomial σ ℤ}
    (hH : Bounded g H) : Bounded g (rename f H) := by
  classical
  refine ⟨(totalDegree_rename_le f H).trans hH.1, ?_⟩
  rw [support_rename_of_injective hf, Finset.sum_image fun a _ b _ h => Finsupp.mapDomain_injective hf h]
  simpa only [coeff_rename_mapDomain f hf] using hH.2

theorem boundedDegree {g g' : ℕ} {σ : Type} {H : MvPolynomial σ ℤ} (h : g ≤ g') (hH : Bounded g H) :
    Bounded g' H :=
  ⟨hH.1.trans h, hH.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

end InjectiveAlgOfSizeCondition

open InjectiveAlgOfSizeCondition in
theorem renameBoundedDegree : InjectiveAlgOfSizeCondition := by
  intro g g' τ τ' K K' _ _ φ e y y' x he hy hg hx
  obtain ⟨H, hH0, boundedDegree_138, hAevalIdentity_5⟩ := hx
  refine ⟨rename (Option.map e) H, ?_, boundedDegree hg (boundedDegreeRename (Option.map_injective he) boundedDegree_138), ?_⟩
  · exact fun h => hH0 (rename_injective _ (Option.map_injective he) (h.trans (map_zero _).symm))
  · have hfunImpl : ((fun o : Option τ' => o.elim (φ x) y') ∘ Option.map e) = φ ∘ fun o : Option τ => o.elim x y := by
      funext o
      cases o with
      | none => rfl
      | some t => exact hy t
    rw [aeval_rename, hfunImpl]
    have h := AlgHom.congr_fun (MvPolynomial.comp_aeval (R := ℤ) (fun o : Option τ => o.elim x y) φ.toIntAlgHom) H
    simp only [AlgHom.comp_apply, hAevalIdentity_5, map_zero] at h
    exact h.symm

end Arithmetic.Variants.LogDerivativeLemmas.RenameSubfieldTheory
