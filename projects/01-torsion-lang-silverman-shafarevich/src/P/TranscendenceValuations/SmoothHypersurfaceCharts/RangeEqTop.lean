import P.ShafarevichVarieties.ReductionOfIdeals.ComponentsSummandData

noncomputable section
open MvPolynomial
namespace ProjectiveVarieties.K.IsOpenConvexCondition
variable {N n d : ℕ} {A B J K : Type} [CommRing A] [CommRing B] [Field K]

theorem idealIdentity (ψ : A →+* B) (G : J → AddSubmonoidSubmoduleCarrier N A) : gen (toAffinePoint ψ G) = (gen G).map (map ψ) := by
  rw [gen, gen, Ideal.map_span, ← Set.range_comp]; rfl

attribute [local instance] MvPolynomial.algebraMvPolynomial in
theorem inrBoundBound_6 [Algebra A K] [IsFractionRing A K] (I : Ideal (AddSubmonoidSubmoduleCarrier N A)) : inrBound (I.map (map (algebraMap A K))) ≤ (inrBound I).map (map (algebraMap A K)) := by
  intro f h
  obtain ⟨⟨g, a⟩, e⟩ := IsLocalization.surj ((nonZeroDivisors A).map (C (σ := Fin N))) f
  choose r hr using h
  choose b b1Impl b2Impl using fun l => (IsLocalization.algebraMap_mem_map_algebraMap_iff ((nonZeroDivisors A).map (C (σ := Fin N))) (AddSubmonoidSubmoduleCarrier N K) I (X l ^ r l * g)).1 (by
    rw [map_mul, ← e, ← mul_assoc]
    exact Ideal.mul_mem_right _ _ (by simpa using hr l))
  refine (Ideal.mul_unit_mem_iff_mem _ (IsLocalization.map_units (AddSubmonoidSubmoduleCarrier N K) a)).1 (e ▸ (IsLocalization.algebraMap_mem_map_algebraMap_iff
    ((nonZeroDivisors A).map (C (σ := Fin N))) (AddSubmonoidSubmoduleCarrier N K) _ g).2 ⟨∏ l, b l, prod_mem fun l _ => b1Impl l, fun l => ⟨r l, ?_⟩⟩)
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ l), mul_left_comm, mul_assoc]
  exact I.mul_mem_left _ (b2Impl l)

variable [Fintype J] (constantCoeffEqAdd : IdealInrBoundCondition) (gb : SubringGenCondition) {G : J → AddSubmonoidSubmoduleCarrier N A} (smImpl : SmoothCase.IsSmooth n (inrBound (gen G)))
include constantCoeffEqAdd smImpl
theorem overEqLift (ψ : A →+* B) : ∃ γ, IsHomogeneousEvalCondition n 0 0 0 (gen (toAffinePoint ψ G)) γ :=
  ⟨_, idealIdentity ψ G ▸ ((constantCoeffEqAdd N A _).2.2.2.2.2.2 B ψ).2.2.1 n 0 0 0 (fun _ _ => 1) (((constantCoeffEqAdd N A _).2.2.2.2.2.1 _ _ _ _ _).1 ⟨fun _ _ => by simpa using isHomogeneous_one (Fin N) A,
    fun k _ φ x a b => let ⟨w, q⟩ := smImpl.smooth k φ x a b; ⟨w, 1, q.1, q.2, one_ne_zero, by simp⟩⟩)⟩

theorem adjoinMembership_2 (ψ : A →+* K) (e : inrBound (gen (toAffinePoint ψ G)) = (inrBound (gen G)).map (map ψ)) : (inrBound (gen (toAffinePoint ψ G))).IsPrime ∧ ∀ l, X l ∉ inrBound (gen (toAffinePoint ψ G)) := by
  obtain ⟨P, p, q, r⟩ := smImpl.integral K ψ
  rw [← e] at q
  obtain rfl : P = _ := (Ideal.ext q : P = inrBound _).trans (constantCoeffEqAdd N K _).2.1
  exact ⟨p, fun l m => X_ne_zero l (r _ m (isHomogeneous_X K l))⟩

include gb
theorem finrankLeMinpoly (ψ : A →+* B) (k : Type) [Field k] (φ : B →+* k) (x) (o : subringInProof_3 (gen (toAffinePoint ψ G)) φ x) : (∃ (ι : Fin (N - (n + 1)) → J) (κ : _),
    eval₂ φ x (adjugateEqPerm (toAffinePoint ψ G) ι κ) ≠ 0) ∧ ∀ (ι : Fin (N - (n + 1) + 1) → J) (κ : _), eval₂ φ x (adjugateEqPerm (toAffinePoint ψ G) ι κ) = 0 :=
  let ⟨_, c⟩ := overEqLift constantCoeffEqAdd smImpl ψ
  let ⟨w, _, q⟩ := c.2 k φ x o.1 o.2
  ((((gb N B J _).1 k φ x).2 o).2 n w ⟨q.1, q.2.1⟩).2

theorem evalEqZero_3 [CharZero K] (ge : GeneratesInProof) (ψ : A →+* K) (e : inrBound (gen (toAffinePoint ψ G)) = (inrBound (gen G)).map (map ψ)) (h : ∀ j, (G j).IsHomogeneous d) :
    IsHomogeneousGenCondition n d 0 0 (toAffinePoint ψ G) := by
  refine ⟨fun j => (h j).map _, ge N _ K J _ (fun L _ φ x o => (finrankLeMinpoly constantCoeffEqAdd gb smImpl ψ L φ x o).1) fun ι κ l => ?_, 0, overEqLift constantCoeffEqAdd smImpl ψ⟩
  obtain ⟨p, r⟩ := adjoinMembership_2 constantCoeffEqAdd smImpl ψ e
  obtain ⟨j, z⟩ := (constantCoeffEqAdd N K _).2.2.2.2.1 _ (fun L _ φ x o => (finrankLeMinpoly constantCoeffEqAdd gb smImpl ψ L φ x o).2 ι κ) l
  exact (p.mem_or_mem (p.mem_of_pow_mem j ((constantCoeffEqAdd N K _).1 z))).resolve_left (r l) l

omit constantCoeffEqAdd gb smImpl in
theorem rangeEqTop [IsNoetherianRing A] {I : Ideal (AddSubmonoidSubmoduleCarrier N A)} (h : ∀ f, f ∈ I ↔ IsSaturated (Ideal.span {g | g ∈ I ∧ g.IsHomogeneous d}) f) :
    ∃ s : Finset (AddSubmonoidSubmoduleCarrier N A), (∀ j : s, j.1.IsHomogeneous d) ∧ inrBound (gen (Subtype.val : s → _)) = I := by
  obtain ⟨s, u, v⟩ := (Submodule.fg_span_iff_fg_span_finset_subset {g | g ∈ I ∧ g.IsHomogeneous d}).1 (IsNoetherian.noetherian (Ideal.span _))
  refine ⟨s, fun j => (u j.2).2, ?_⟩
  rw [gen, Subtype.range_coe_subtype, Finset.setOf_mem, ← show Ideal.span _ = Ideal.span (s : Set (AddSubmonoidSubmoduleCarrier N A)) from v]
  exact Ideal.ext fun f => (h f).symm

end ProjectiveVarieties.K.IsOpenConvexCondition
