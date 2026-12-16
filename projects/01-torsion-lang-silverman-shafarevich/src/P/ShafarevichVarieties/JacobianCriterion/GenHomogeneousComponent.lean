import P.ShafarevichVarieties.JacobianCriterion.EtaleCoordinates3
import P.ShafarevichVarieties.JacobianCriterion.DetIsHomogeneous

set_option autoImplicit false
noncomputable section
open MvPolynomial
namespace ProjectiveVarieties
namespace submoduleMatrix_4
variable {N : ℕ} {A J : Type} [CommRing A] {G : J → AddSubmonoidSubmoduleCarrier N A}
theorem zModIff (j : J) : G j ∈ gen G := Ideal.subset_span ⟨j, rfl⟩
section
variable {k : Type} [Field k] {φ : A →+* k} {x : Fin N → k}
theorem subringIffEval : subringInProof_3 (gen G) φ x ↔ x ≠ 0 ∧ ∀ j, eval₂ φ x (G j) = 0 := ⟨fun h => ⟨h.1, fun j => h.2 _ (zModIff j)⟩, fun h => ⟨h.1, fun _ hf =>
  (Ideal.span_le.2 (Set.range_subset_iff.2 h.2) : gen G ≤ RingHom.ker (eval₂Hom φ x)) hf⟩⟩
theorem valueEqZero_407 (o : subringInProof_3 (gen G) φ x) (w : Fin N → k) : w ∈ tangent (gen G) φ x ↔ ∀ j, ∑ i, eval₂ φ x (pderiv i (G j)) * w i = 0 := by
  refine ⟨fun h j => h _ (zModIff j), fun h f hf => Submodule.span_induction (p := fun f _ => ∑ i, eval₂ φ x (pderiv i f) * w i = 0) ?_ (by simp) ?_ ?_ hf⟩
  · rintro _ ⟨j, rfl⟩
    exact h j
  · intro f g _ _ a b
    simp only [map_add, eval₂_add, add_mul, Finset.sum_add_distrib, a, b, add_zero]
  · intro c f m a
    simp only [smul_eq_mul, Derivation.leibniz, eval₂_add, eval₂_mul, o.2 f m, zero_mul, add_zero, mul_assoc, ← Finset.mul_sum, a, mul_zero]
theorem evalEqMatrix_4 {c : ℕ} (ι : Fin c → J) (κ : Fin c → Fin N) :
    eval₂ φ x (adjugateEqPerm G ι κ) = ((Matrix.of fun j i => eval₂ φ x (pderiv i (G j))).submatrix ι κ).det := (eval₂Hom φ x).map_det _
end
section
variable [Fintype J] {d : J → ℕ} (h : ∀ j, (G j).IsHomogeneous (d j))
include h
theorem comp {f : AddSubmonoidSubmoduleCarrier N A} (hf : f ∈ gen G) (k : ℕ) :
    ∃ q : J → AddSubmonoidSubmoduleCarrier N A, (∀ j, (q j).IsHomogeneous (k - d j) ∧ (k < d j → q j = 0)) ∧ homogeneousComponent k f = ∑ j, q j * G j := by
  obtain ⟨q, rfl⟩ := Ideal.mem_span_range_iff_exists_fun.1 hf
  refine ⟨fun j => if d j ≤ k then homogeneousComponent (k - d j) (q j) else 0, fun j => ⟨?_, fun l => if_neg (not_le.2 l)⟩, ?_⟩
  · beta_reduce
    split_ifs
    exacts [homogeneousComponent_isHomogeneous _ _, isHomogeneous_zero _ _ _]
  · rw [map_sum]
    exact Finset.sum_congr rfl fun j _ => homogeneousComponentEqBind _ (h j) k
theorem homogeneousComponentMemGen {f : AddSubmonoidSubmoduleCarrier N A} (hf : f ∈ gen G) (k : ℕ) : homogeneousComponent k f ∈ gen G := by
  obtain ⟨q, -, e⟩ := comp h hf k
  rw [e]
  exact Ideal.sum_mem _ fun j _ => Ideal.mul_mem_left _ _ (zModIff j)
theorem homogeneousComponentMemInrBound {f : AddSubmonoidSubmoduleCarrier N A} (hf : f ∈ inrBound (gen G)) (k : ℕ) : homogeneousComponent k f ∈ inrBound (gen G) := fun l => by
  obtain ⟨e, he⟩ := hf l
  have := homogeneousComponentMemGen h he (k + e)
  rw [mul_comm, homogeneousComponentEqBind f (isHomogeneous_X_pow l e), if_pos (Nat.le_add_left _ _), Nat.add_sub_cancel, mul_comm] at this
  exact ⟨e, this⟩
end
variable {B : Type} [CommRing B] (ψ : A →+* B)
theorem genIdentity_22 : gen (toAffinePoint ψ G) = (gen G).map (map ψ) := by
  rw [gen, gen, Ideal.map_span, ← Set.range_comp]
  rfl
theorem ringHomMapDetEq_3 {c : ℕ} (ι : Fin c → J) (κ : Fin c → Fin N) : adjugateEqPerm (toAffinePoint ψ G) ι κ = map ψ (adjugateEqPerm G ι κ) := by
  rw [adjugateEqPerm, adjugateEqPerm, RingHom.map_det]
  exact congrArg Matrix.det (Matrix.ext fun i j => pderiv_map)
theorem subringIff_14 {k : Type} [Field k] {φ : B →+* k} {x : Fin N → k} : subringInProof_3 (gen (toAffinePoint ψ G)) φ x ↔ subringInProof_3 (gen G) (φ.comp ψ) x := by
  simp only [subringIffEval, toAffinePoint, eval₂_map]
theorem subringIffGenIdentity {c : ℕ} (h : SubringGenCondition_2 c G) : SubringGenCondition_2 c (toAffinePoint ψ G) := fun k _ φ x o => by
  obtain ⟨ι, κ, u, a, b⟩ := h k _ x ((subringIff_14 ψ).1 o)
  refine ⟨ι, κ, map ψ u, fun j => (genIdentity_22 (G := G ∘ ι) ψ).ge ?_, by rwa [ringHomMapDetEq_3, ← map_mul, eval₂_map]⟩
  have := Ideal.mem_map_of_mem (map (σ := Fin N) ψ) (a j)
  rwa [map_mul] at this
end submoduleMatrix_4
open submoduleMatrix_4 in
theorem pderivGenIdentity : SubringGenCondition := by
  intro N A J _ _ G
  refine ⟨fun k _ φ x => ⟨subringIffEval, fun o => ⟨valueEqZero_407 o, fun n w fr => ?_⟩⟩, fun d h => ⟨fun f hf => homogeneousComponentMemGen h hf, fun f hf => homogeneousComponentMemInrBound h hf, fun f hf k hk => ?_⟩,
    fun d c h ι κ => detIsHomogeneous_4 _ fun i j => (h _).pderiv, fun B _ ψ => ⟨genIdentity_22 ψ, fun c => ringHomMapDetEq_3 ψ, fun c => ⟨fun h k _ φ x o => ?_, subringIffGenIdentity ψ⟩, ?_⟩⟩
  · have r := finrankLeMinpoly (Matrix.of fun j i => eval₂ φ x (pderiv i (G j))) fr.1 fun v =>
      ((Set.ext_iff.1 fr.2 v).trans (valueEqZero_407 o v)).trans funext_iff.symm
    rw [Fintype.card_fin] at r
    have r' := Nat.eq_sub_of_add_eq r
    simp only [evalEqMatrix_4]
    exact ⟨by omega, valuationStrictBound_5 _ r', submatrixEqZero _ r'⟩
  · have := comp h hf k
    rwa [homogeneousComponent_eq_self hk] at this
  · obtain ⟨ι, κ, a⟩ := h k _ x ((subringIff_14 ψ).1 o)
    exact ⟨ι, κ, by rwa [ringHomMapDetEq_3, eval₂_map]⟩
  · rintro n d a b ⟨h, s, e, γ, c1, c2⟩
    refine ⟨fun j => (h j).map ψ, subringIffGenIdentity ψ s, e, fun l S => map ψ (γ l S), fun l S => (c1 l S).map ψ, fun k _ φ x x0 hx => ?_⟩
    have o : subringInProof_3 (gen (toAffinePoint ψ G)) φ x := ⟨x0, hx⟩
    have o' := (subringIff_14 ψ).1 o
    obtain ⟨w, c, li, sp, c0, v⟩ := c2 k (φ.comp ψ) x x0 o'.2
    refine ⟨w, c, li, sp.trans (Set.ext fun u => ?_), c0, fun l S => (eval₂_map _ _ _ _).trans (v l S)⟩
    rw [valueEqZero_407 o, valueEqZero_407 o']
    simp only [toAffinePoint, pderiv_map, eval₂_map]
end ProjectiveVarieties
