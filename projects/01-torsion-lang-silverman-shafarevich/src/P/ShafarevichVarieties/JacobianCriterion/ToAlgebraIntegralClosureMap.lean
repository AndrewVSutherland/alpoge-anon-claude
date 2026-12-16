import P.ShafarevichVarieties.ComputableSearch.ConductorLevelGenConditionSearchData
import P.ShafarevichVarieties.JacobianCriterion.MulBoundCanMap
import P.ShafarevichVarieties.JacobianCriterion.Ext2
import P.ShafarevichVarieties.JacobianCriterion.Lift
set_option autoImplicit false

open MvPolynomial

namespace ProjectiveVarieties.E
open CompLeftSmulEqZeroOfLeftTheory

theorem toAlgebraIntegralClosureMap : CramerGeneratesSolutionsGlobalData → SizedSizedTransferSearchData → InjectiveRangeCondition_5 := fun o _ N n d a b e e' A L J _ _ _ ι Z G i hZImpl _ => by
  refine ⟨fun ⟨P, P', q, h⟩ k _ _ φ => ?_, fun γ nN ⟨c1, c2⟩ => ?_⟩
  · let _ := ι.toAlgebra
    obtain ⟨ψ, hψ⟩ := LiftsIffCoeffsSubsetRangeAlgebraTheory.ext (B := integralClosure A L) (fun x y u => i (congrArg Subtype.val u)) φ
    exact genInProof q (fun m => ⟨(h m).1, fun j => ⟨int hZImpl ((h m).2 j).1, int hZImpl ((h m).2 j).2⟩⟩) ψ hψ
  have finrankEqSubmodule : ∀ {k : Type} [Field k] (φ : A →+* k) {x : Fin N → k} {l : Fin N} (m : ℕ), x l ≠ 0 →
      eval₂ φ x (X l ^ m : AddSubmonoidSubmoduleCarrier N A) ≠ 0 := fun φ x l m h => by
    rw [eval₂_pow, eval₂_X]
    exact pow_ne_zero m h
  have smImpl : SubringGenCondition_2 (N - (n + 1)) G := fun k _ φ x on => by
    obtain ⟨l, hl⟩ := Function.ne_iff.1 on.1
    obtain ⟨h, h1, m, -, h2⟩ := (c2 l).1
    choose h₀ e₀ using fun u => lift hZImpl (h1 u).1.2
    have z := on.2 _ (transitionMapImpl i hZImpl h2 (H₀ := G) (f₀ := X l ^ m - ∑ u, h₀ u * adjugateEqPerm G u.1 u.2) (fun _ => rfl)
      (by simp only [map_sub, map_pow, map_X, map_sum, map_mul, e₀, singleMemSubmodule]))
    rw [eval₂_sub, sub_eq_zero, eval₂_sum] at z
    obtain ⟨u, -, hu⟩ := Finset.exists_ne_zero_of_sum_ne_zero (z ▸ finrankEqSubmodule φ m hl)
    exact ⟨u.1, u.2, h₀ u, fun j => transitionMapImpl i hZImpl ((h1 u).2 j) (fun _ => rfl) (by rw [map_mul, e₀]; rfl), hu⟩
  choose γ₀ e₀ using fun l S => lift hZImpl (c1 l S).2.2
  refine ⟨smImpl, γ₀, e₀, (o.globalInProof_5 N n a b e' A J G γ₀ smImpl nN fun l S => IsHomogeneous.of_map i
    ((e₀ l S).symm ▸ (c1 l S).1)).2 fun k _ φ x on => ?_⟩
  obtain ⟨l, hl⟩ := Function.ne_iff.1 on.1
  refine ⟨by_contra fun z => ?_, fun s κ μ l₁ l₂ S S' => ?_⟩
  · obtain ⟨m, -, h⟩ := (c2 l).2.1
    refine finrankEqSubmodule φ m hl (valuationBound_4 (H := Sum.elim G fun u : Fin N × _ => γ₀ u.1 u.2) ?_ _ (transitionMapImpl i hZImpl h ?_ (by rw [map_pow, map_X])))
    · rintro (j | u)
      · exact on.2 _ (Ideal.subset_span ⟨j, rfl⟩)
      · exact by_contra fun w => z ⟨u.1, u.2, w⟩
    · rintro (j | u)
      exacts [rfl, e₀ _ _]
  · obtain ⟨m, -, h⟩ := (c2 l).2.2 s κ μ l₁ l₂ S S'
    have z := on.2 _ (transitionMapImpl i hZImpl h (H₀ := G) (f₀ := X l ^ m * rel e' γ₀ (G ∘ s) κ μ l₁ l₂ S S') (fun _ => rfl) (by
      rw [map_mul, map_pow, map_X, hPowEqLtOfLtOfLe.isRelPrimeAlgebraMap o.cramer]
      simp only [e₀]
      rfl))
    rw [eval₂_mul] at z
    exact (mul_eq_zero.1 z).resolve_left (finrankEqSubmodule φ m hl)

end ProjectiveVarieties.E
