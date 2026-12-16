import P.ShafarevichVarieties.DerivationsAtValuations.RingsPatchesGlobalData
import P.ShafarevichVarieties.EffectiveVarietyCounts.IsIntegrallyClosedInIsIntegrallyClosedIffIsIntegrallyClosedIn
set_option autoImplicit false

namespace ProjectiveVarieties
open MvPolynomial SmoothHypersurfaces
namespace IsHomogeneousXPowEmptyTheory
variable {k K σ τ : Type} [Field k] [Field K] [Algebra k K] [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ] (ε : τ ≃ σ) {D : σ → Derivation k K K}

theorem isHomogeneousIdentity {z : σ → K} (h : UniformBounds.subringInProof_4 z D) : UniformBounds.subringInProof_4 (z ∘ ε) (D ∘ ε) :=
  ⟨h.fg, (isTranscendenceBasis_equiv ε).2 h.tb, fun a b => (h.dual (ε a) (ε b)).trans (if_congr ε.apply_eq_iff_eq rfl rfl)⟩

theorem valuationLtOne {m : ℕ} {g : K} (h : UniformBounds.TwoFamGenSymData D m (fun _ => 1) g) : UniformBounds.TwoFamGenSymData (D ∘ ε) m (fun _ => 1) g := fun O o => by
  obtain ⟨u, a, b⟩ := h O o
  have e : UniformBoundedness.ReductionModP.J.evalInProof (D ∘ ε) (u ∘ ε) = UniformBoundedness.ReductionModP.J.evalInProof D u := Matrix.det_submatrix_equiv_self ε (Matrix.of fun a b => D a (u b))
  exact ⟨u ∘ ε, fun i => a _, by rw [e]; exact b⟩

theorem on {N d : ℕ} {J : Type} {G : J → AddSubmonoidSubmoduleCarrier N k} {x : Fin N → K} (hG : ∀ j, (G j).IsHomogeneous d) (h : FilterCondition G x) : subringInProof_3 (gen G) (algebraMap k K) x := by
  have le : gen G ≤ RingHom.ker (aeval x : AddSubmonoidSubmoduleCarrier N k →ₐ[k] K) := Ideal.span_le.2 (by
    rintro _ ⟨j, rfl⟩
    exact (h.2 _ d (hG j)).1 fun _ => ⟨0, Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨j, rfl⟩)⟩)
  exact ⟨h.1, fun f m => le m⟩
end IsHomogeneousXPowEmptyTheory
open IsHomogeneousXPowEmptyTheory

theorem integralInProof_24 : CramerGeneratesSolutionsGlobalData → UniformBoundsValuationIffUniformData → CharZeroIsDomainCondition → IsHomogeneousFilterCondition → Integral → GenUniformBoundsCondition := by
  intro o _ isUnitEqMul cs int N n d E R J _ _ _ _ _ G l S x D hG pt a b e γ a0 b0Impl smImpl can
  obtain ⟨e₀, u, u0, hu⟩ := o.reg N E J G (fun _ => d) hG
  have coeffIffRange : IsHomogeneousIsSaturatedCondition e₀ (gen (toAffinePoint (RingHom.id E) G)) := hu E (RingHom.id E) u0
  rw [show toAffinePoint (RingHom.id E) G = G from _root_.funext fun j => map_id (G j)] at coeffIffRange
  refine ⟨e₀, fun k hk g hg => ?_⟩
  have hUniformBoundsEqBy : UniformBounds.subringInProof_4 (Sum.elim Empty.elim fun u : Unit × Fin n => x (S u.2)) (D ∘ inlEqOne n) := by
    have := isHomogeneousIdentity (inlEqOne n) pt.frame
    rwa [show (x ∘ S) ∘ inlEqOne n = Sum.elim Empty.elim fun u : Unit × Fin n => x (S u.2) from _root_.funext (by rintro (⟨⟨⟩⟩ | _); rfl)] at this
  have top : IntermediateField.adjoin E (Set.range (Fin.elim0 : Fin 0 → R) ∪ Set.range fun u : Unit × Fin N => x u.2) = ⊤ :=
    top_le_iff.1 (pt.top.ge.trans (IntermediateField.adjoin.mono _ _ _ (by
      rintro _ ⟨i, rfl⟩
      exact .inr ⟨((), i), rfl⟩)))
  obtain ⟨t, P, hP⟩ := topEqLam (E := E) (x := x) (z := g * aeval x (gam γ l S) ^ k) (k := b * k) fun l' n0 => by
    have := mvPolynomialEqEval pt.one pt.top n0
    have s : Algebra.Smooth E (Algebra.adjoin E (Set.range fun i => x i / x l')) := cs N _ d E R J G x l' hG smImpl pt.specIdentity n0
    have := isUnitEqMul E (Algebra.adjoin E (Set.range fun i => x i / x l'))
    refine zModIff _ fun O hO => pNeNatDegree O a0 ?_
    have q := int N n d a b e 0 (a * k) E E R J Empty Unit (algebraMap E R) G γ l S Empty.elim Fin.elim0 (fun _ => x) (D ∘ inlEqOne n) g hG can
      (fun _ => ⟨on hG pt.specIdentity, pt.one⟩) (fun c => Subalgebra.algebraMap_mem _ c) (fun i => i.elim0) top hUniformBoundsEqBy (valuationLtOne (inlEqOne n) hg) O (fun _ => l')
      (fun c => hO _ (Subalgebra.algebraMap_mem _ c)) (fun i => i.elim0) fun _ => ⟨n0, fun j => hO _ (Algebra.subset_adjoin ⟨j, rfl⟩)⟩
    rw [Fintype.prod_unique, ← aeval_def] at q
    rw [mul_div_assoc, pow_mul, ← div_pow, mul_pow, ← pow_mul, mul_comm k a]
    exact q
  obtain ⟨f, f1, f2⟩ := (coeffIffRange (b * k) (hk.le.trans (Nat.le_mul_of_pos_left k b0Impl))).2 t P (fun i => (hP i).1) fun i j =>
    (pt.specIdentity.2 _ _ (((isHomogeneous_X_pow j t).mul (hP i).1).sub ((isHomogeneous_X_pow i t).mul (hP j).1))).2 (by
      rw [map_sub, map_mul, map_mul, map_pow, map_pow, aeval_X, aeval_X, (hP i).2, (hP j).2]
      ring)
  refine ⟨f, f1, ?_⟩
  have z := (pt.specIdentity.2 _ _ ((hP l).1.sub ((isHomogeneous_X_pow l t).mul f1))).1 (f2 l)
  rw [map_sub, map_mul, map_pow, aeval_X, (hP l).2, pt.one, one_pow, one_mul, one_mul] at z
  exact (sub_eq_zero.1 z).symm

end ProjectiveVarieties
