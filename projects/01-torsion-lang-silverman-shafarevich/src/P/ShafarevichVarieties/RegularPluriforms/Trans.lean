import Mathlib
set_option autoImplicit false
noncomputable section
open Set AlgebraicIndependent Polynomial
namespace ProjectiveVarieties.B.mvPolynomialInProof_18
variable {L L' : Type} [Field L] [Field L'] {S S' : Set L} {y : L}

abbrev IsAlgebraicSubringCondition (S : Set L) (y : L) : Prop := IsAlgebraic (Subring.closure S) y

theorem isAlgebraicAlgebraMapSubring (h : y ∈ S) : IsAlgebraicSubringCondition S y := isAlgebraic_algebraMap (⟨y, Subring.subset_closure h⟩ : Subring.closure S)
theorem algebraMapIff_2 (f : L →+* L') (h : IsAlgebraicSubringCondition S y) : IsAlgebraicSubringCondition (f '' S) (f y) :=
  h.ringHom_of_comp_eq (f.restrict (Subring.closure S) (Subring.closure (f '' S)) fun x m => (RingHom.map_closure f S).le ⟨x, m, rfl⟩) f
    (fun _ _ e => Subtype.ext (f.injective (congrArg Subtype.val e))) rfl
theorem memLiftsLiftsIffCoeffLifts {p : L[X]} (n : p ≠ 0) (e : p.eval y = 0) (h : ∀ i, p.coeff i ∈ S) : IsAlgebraicSubringCondition S y := by
  obtain ⟨q, rfl⟩ := (mem_lifts p).1 ((lifts_iff_coeff_lifts (f := algebraMap (Subring.closure S) L) p).2 fun i => ⟨⟨_, Subring.subset_closure (h i)⟩, rfl⟩)
  exact ⟨q, fun z => n (by simp [z]), by rwa [eval_map_algebraMap] at e⟩
theorem ackInProof_11 (A : Subring L) (h : IsAlgebraic A y) : IsAlgebraicSubringCondition A y := by rwa [IsAlgebraicSubringCondition, Subring.closure_eq]

variable [CharZero L]
theorem isAlgebraicIffElim : IsAlgebraicSubringCondition S y ↔ y ∈ (matroid ℤ L).closure S := by
  rw [matroid_closure_eq, Algebra.adjoin_int]
  rfl
theorem IsAlgebraicSubringCondition.trans (h : IsAlgebraicSubringCondition S y) (h' : ∀ s ∈ S, IsAlgebraicSubringCondition S' s) : IsAlgebraicSubringCondition S' y :=
  isAlgebraicIffElim.2 (Matroid.closure_subset_closure_of_subset_closure (fun s m => isAlgebraicIffElim.1 (h' s m)) (isAlgebraicIffElim.1 h))

def detIdentity_2 (S : Set L) : Subfield L where
  toSubring := (Subalgebra.algebraicClosure (Subring.closure S) L).toSubring
  inv_mem' _ h := IsAlgebraic.inv h
theorem ackDetIdentity (h : IsAlgebraic (detIdentity_2 S) y) : IsAlgebraicSubringCondition S y := (ackInProof_11 (detIdentity_2 S).toSubring h).trans fun _ m => m
theorem isAlgClosedDetIdentity [IsAlgClosed L] : IsAlgClosed (detIdentity_2 S) := .of_exists_root _ fun p m i => by
  obtain ⟨x, e⟩ := IsAlgClosed.exists_aeval_eq_zero L p (degree_pos_of_irreducible i).ne'
  exact ⟨⟨x, ackDetIdentity ⟨p, m.ne_zero, e⟩⟩, (algebraMap (detIdentity_2 S) L).injective ((aeval_algebraMap_apply_eq_algebraMap_eval _ p).symm.trans (e.trans (map_zero _).symm))⟩

theorem rangeIdentity_5 {Ω : Type} [Field Ω] [Algebra Ω L] {n m : ℕ} (h : Algebra.trdeg Ω L = n) (w : Fin m → L) :
    ∃ (q : ℕ) (τ : Fin q → Ω) (η : Fin n → L), ∀ i, IsAlgebraicSubringCondition (range (algebraMap Ω L ∘ τ) ∪ range η) (w i) := by
  obtain ⟨ι, t, b⟩ := exists_isTranscendenceBasis' Ω L
  obtain ⟨e⟩ := Cardinal.mk_eq_nat_iff.1 (b.cardinalMk_eq_trdeg.trans h)
  have a : ∀ y, IsAlgebraicSubringCondition (range (algebraMap Ω L) ∪ range t) y := fun y => by
    rw [IsAlgebraicSubringCondition, ← Algebra.adjoin_eq_ring_closure]
    exact b.isAlgebraic.isAlgebraic y
  choose I s f _ c using fun i => Matroid.exists_mem_finite_closure_of_mem_closure (isAlgebraicIffElim.1 (a (w i)))
  obtain ⟨q, τ, r⟩ := ((finite_iUnion f).preimage (algebraMap Ω L).injective.injOn).fin_embedding
  refine ⟨q, τ, t ∘ e.symm, fun i => (isAlgebraicIffElim.2 (c i)).trans fun y m => isAlgebraicAlgebraMapSubring ((s i m).imp ?_ fun ⟨l, p⟩ => ⟨e l, by simpa using p⟩)⟩
  rintro ⟨u, rfl⟩
  obtain ⟨l, rfl⟩ := r.ge (mem_iUnion.2 ⟨i, m⟩)
  exact ⟨l, rfl⟩

theorem overSpec {K : Type} [Field K] [CharZero K] [Algebra K L] [Normal K L] {p : ℕ} (t : Fin p → L)
    (h : ∀ (s : L ≃ₐ[K] L) a, IsAlgebraicSubringCondition (range t) (s (t a))) : ∃ q ≤ p, ∃ τ : Fin q → K, AlgebraicIndependent ℚ τ ∧
      ∀ a, IsAlgebraicSubringCondition (range (algebraMap K L ∘ τ)) (t a) := by
  obtain ⟨I, b⟩ := (matroid ℤ L).exists_isBasis (range (algebraMap K L) ∩ detIdentity_2 (range t)) (subset_univ _)
  have c : I.encard ≤ p := by
    rw [b.encard_eq_eRk]
    refine ((matroid ℤ L).eRk_mono fun y m => isAlgebraicIffElim.1 m.2).trans (((matroid ℤ L).eRk_closure_eq _).le.trans (((matroid ℤ L).eRk_le_encard _).trans ?_))
    simpa using encard_image_le t univ
  obtain ⟨q, u, rfl⟩ := (finite_of_encard_le_coe c).fin_embedding
  choose τ e using fun i => (b.subset ⟨i, rfl⟩).1
  have e' : algebraMap K L ∘ τ = u := funext e
  refine ⟨q, by simpa [← image_univ, u.injective.encard_image] using c, τ, .of_comp (IsScalarTower.toAlgHom ℚ K L) ?_, fun a => ?_⟩
  · change AlgebraicIndependent ℚ (algebraMap K L ∘ τ)
    have : Algebra.IsAlgebraic ℤ ℚ := IsLocalization.isAlgebraic ℚ (nonZeroDivisors ℤ)
    rw [e']
    exact ((algebraicIndependent_subtype_range u.injective).1 (matroid_indep_iff.1 b.indep)).extendScalars ℚ
  have i := (Normal.isIntegral inferInstance (t a) : IsIntegral K (t a))
  have finsuppAntidiagIffDegree := (minpoly.monic i).map (algebraMap K L)
  refine (memLiftsLiftsIffCoeffLifts (S := range (algebraMap K L) ∩ detIdentity_2 (range t)) finsuppAntidiagIffDegree.ne_zero (by rw [eval_map_algebraMap, minpoly.aeval]) fun l =>
    ⟨⟨_, (coeff_map _ l).symm⟩, ?_⟩).trans fun y m => e' ▸ isAlgebraicIffElim.2 (b.subset_closure m)
  have : (minpoly K (t a)).map (algebraMap K L) ∈ liftsRing (detIdentity_2 (range t)).subtype := by
    rw [(Normal.splits inferInstance (t a)).eq_prod_roots_of_monic finsuppAntidiagIffDegree]
    refine Subring.multiset_prod_mem _ _ fun f m => ?_
    obtain ⟨x, r, rfl⟩ := Multiset.mem_map.1 m
    obtain ⟨s, rfl⟩ := minpoly.exists_algEquiv_of_root' i.isAlgebraic (by simpa using ((mem_roots finsuppAntidiagIffDegree.ne_zero).1 r))
    exact ⟨X - C ⟨_, h s a⟩, by simp⟩
  obtain ⟨f, r⟩ := this
  rw [← r]
  simp

end ProjectiveVarieties.B.mvPolynomialInProof_18
