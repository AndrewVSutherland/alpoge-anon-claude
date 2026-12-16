import P.PureShimuraBounds.ZariskiClosureBounds.DenIsIntegral
import P.PureShimuraBounds.ZariskiClosureBounds.StarRingEndIdentity
import P.PureShimuraBounds.ZariskiClosureBounds.Range

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.K.OptMemAlgebraicClosureIffTheory
open MvPolynomial PureShimuraBounds.AckLeAckLtAckRightTheory

theorem rtImpl (K : Type) [Field K] : subringInProof_3 K fun α β _ _ R => ∀ (a : α) (b : β), MvPolynomialMatrixCondition K R a → SubmoduleMatrixCondition K R a b → MvPolynomialMatrixCondition K (A 1 R) b := by
  intro α β _ _ R g n _ a b h r j
  obtain ⟨P, s, e, t, e'⟩ := r j
  have l : R + 2 ≤ finrankEqSubmodule R := (Nat.le_mul_self _).trans (idealLeValuationBound R)
  have q := matrixBind (σ := Unit) (τ := LstSubgroupCondition.ι K α ⊕ Unit) (R := finrankEqSubmodule R) (f := Sum.elim (fun i => C (LstSubgroupCondition.e (K := K) a i)) X) (T := P)
    (by simp; omega) (by unfold contDiffAtEqFderiv at n; simp; omega) (by omega)
    (Sum.forall.2 ⟨fun i => matrixMvPolynomial_4 (subringMono (h i) (bLePow_2 R)), matrixMvPolynomial_2 (by omega)⟩) (matrixInProof_46 s (bLePow_2 R))
  obtain ⟨p, p1, p2, p3Impl⟩ := aevalIdentity (bind₁ (Sum.elim (fun i => C (LstSubgroupCondition.e (K := K) a i)) X) (P : MvPolynomial (LstSubgroupCondition.ι K α ⊕ Unit) K))
  have v : ∀ u : K, p.eval u = ev (a, u) P := fun u => (p3Impl u).trans ((eval₂Hom_bind₁ _ _ _ _).trans
    (congrArg (eval₂Hom _ · P) (funext (Sum.forall.2 ⟨fun i => eval₂Hom_C _ _ _, fun i => eval₂Hom_X' _ _ _⟩))))
  have := rangeInProof_17 ((show 2 ≤ finrankEqSubmodule R by omega).trans (xLePow_2 28 _)) (fun z => e' (by rw [← v, z, Polynomial.eval_zero])) (p1.trans q.1)
    (fun i => p2 i ▸ q.2 _) ((v _).trans e)
  rw [← Function.iterate_add_apply, ← Function.iterate_succ_apply] at this
  exact subringMono this (powBoundUnfold g)
theorem existsEncArr {R : ℕ} {z : ℂ} (l : 2 ≤ R) (h : IsAlgebraicSubringCondition R z) : IsAlgebraicSubringCondition (finrankEqSubmodule^[4] (finrankEqSubmodule^[4] R)) z.re :=
  memLiftsLiftsIffCoeffLifts Complex.ofRealHom ((starRingEndIdentity_3 z).symm.subst (motive := IsAlgebraicSubringCondition _) (subringCard_2 (subringCard_3 h (algebraMapIff_2 _ h) l)
    (subringMono (subringFderivIdentity (subringInProof_14 (by simpa using Int.ofNat_le.2 l) (by omega))) (xLePow_2 4 R)) (l.trans (xLePow_2 4 R))))
theorem algebraicIndependentAlgebraic_2 : SubringContainsSpecialLinear_6 := ⟨rtImpl ℂ, rtImpl ℝ, fun R z g => by
  have l : 2 ≤ R := by unfold ContainsSpecialLinearImpl at g; omega
  have i : IsAlgebraicSubringCondition R Complex.I := mulEqY_2 l
  refine ⟨fun h => Fin.forall_fin_two.2 ⟨?_, ?_⟩, fun h => ?_⟩
  · have := existsEncArr l h
    rw [← Function.iterate_add_apply] at this
    exact subringMono this (powBoundUnfold g)
  · have := existsEncArr (l.trans (xLePow_2 4 R)) (subringCard_2 h (algebraMapIff_2 (starRingEnd ℂ) i) l)
    rw [← starRingEndIdentity_6, ← Function.iterate_add_apply, ← Function.iterate_add_apply] at this
    exact subringMono this (powBoundUnfold g)
  · have := subringCard_3 (subringMono (algebraMapIff_2 Complex.ofRealHom (h (0 : Fin 2))) (xLePow_2 4 R))
      (subringCard_2 (algebraMapIff_2 Complex.ofRealHom (h (1 : Fin 2))) i l) (l.trans (xLePow_2 4 R))
    rw [← Function.iterate_add_apply] at this
    exact subringMono ((Complex.re_add_im z).subst (motive := IsAlgebraicSubringCondition _) this) (powBoundUnfold g)⟩

end PureShimuraBounds.K.OptMemAlgebraicClosureIffTheory
