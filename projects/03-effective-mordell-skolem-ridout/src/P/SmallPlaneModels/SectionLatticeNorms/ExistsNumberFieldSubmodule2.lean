module
public import P.SmallPlaneModels.SectionLatticeNorms.IsIntegralStrictBound
public import P.SmallPlaneModels.SectionLatticeNorms.ExistsNumberFieldSubmodule
import all P.SmallPlaneModels.SectionLatticeNorms.ExistsNumberFieldSubmodule

@[expose] public section

noncomputable section

open Module NumberField IsDedekindDomain AbcStatement
open Arithmetic.V.EffectiveForm

namespace Arithmetic.CurveReduction

theorem SubmoduleInfinitePlacePosHPPData.existsNumberFieldSubmodule {G : ℕ → ℕ} (hG : ValuationCondition G) {F K : Type} [Field F] [NumberField F] [Field K]
    [Algebra F K] {b m M : ℕ} {E : Submodule F K} {Λ : Submodule (𝓞 F) K} {N : InfinitePlace F → K → ℝ}
    {u : Fin m → K} (h : SubmoduleInfinitePlacePosHPPData E Λ N M u) (hd : finrank ℚ F ≤ b) (hm : m ≤ b)
    (haddImpl : ∀ v s t, N v (s + t) ≤ N v s + N v t) (hsmulImpl : ∀ v (a : F) s, N v (a • s) = v a * N v s) :
    ∃ (f : Fin m → K) (lam : Fin m → ℝ),
      SubmoduleInfinitePlaceLamNormLeData E Λ N ((jump G b : ℕ) * ((discr F).natAbs : ℝ) ^ jump G b) f lam := by
  have : FiniteDimensional F E := Module.Finite.of_basis (basisInProof_6 h)
  have hAlgebraMapBound_7 : finrank F E = m := by simpa using Module.finrank_eq_card_basis (basisInProof_6 h)
  obtain ⟨b', lam, N₀, C, hmem, hN₀, hint, hnorm, hcoord, hLeOfDvdIdentity_2, hCLeSetoidSmul⟩ :=
    MatrixPosDefCondition_2.isIntegralStrictBound hG hd (hAlgebraMapBound_7 ▸ hm) (toFunAddLe h haddImpl hsmulImpl) (submoduleInProof_380 h)
      (submoduleEqTop_15 h)
  subst hAlgebraMapBound_7
  refine ⟨fun a => (b' a : K), lam, ⟨?_, ?_, fun a => hmem a, ?_, fun v a => hnorm a v, ?_⟩⟩
  · exact b'.linearIndependent.map' E.subtype (Submodule.ker_subtype E)
  · have he : (fun a => (b' a : K)) = E.subtype ∘ b' := rfl
    rw [he, Set.range_comp, Submodule.span_image, b'.span_eq, Submodule.map_subtype_top]
  · refine ⟨N₀, hN₀, hLeOfDvdIdentity_2, fun s hs => ?_⟩
    set s' : E := ⟨s, h.subset s hs⟩
    have hs' : s' ∈ submoduleInProof_421 E Λ := hs
    refine ⟨fun a => ⟨(N₀ : F) * b'.repr s' a, hint s' hs' a⟩, ?_⟩
    calc (N₀ : F) • s = (N₀ : F) • (s' : K) := rfl
      _ = _ := by
        conv_lhs => rw [← b'.sum_repr s']
        rw [Submodule.coe_sum, Finset.smul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Submodule.coe_smul, smul_smul]
        rfl
  · intro v x a
    have key := hcoord a v (∑ i, x i • b' i)
    rw [b'.repr_sum_self] at key
    have hsum : ((∑ i, x i • b' i : E) : K) = ∑ i, x i • (b' i : K) := by
      rw [Submodule.coe_sum]
      rfl
    calc v (x a) * lam a ≤ C * N v (∑ i, x i • (b' i : K)) := by rw [← hsum]; exact key
      _ ≤ _ := mul_le_mul_of_nonneg_right hCLeSetoidSmul (valueNonneg_201 haddImpl hsmulImpl v _)

end Arithmetic.CurveReduction
