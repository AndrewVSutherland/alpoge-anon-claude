module
public import P.EffectiveFaltingsCosets.TorsionFrobeniusBounds.GCondition2

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent.GPointConditionCondition_3

open Matrix

private theorem algebraMapIdentity_84 {S S' : Type} [CommRing S] [CommRing S'] [Algebra ℚ S] [Algebra ℚ S']
    {n : Type} [Fintype n] (f : S →+* S') (M : Matrix n n ℚ) (x : n → S) :
    (fun p => f ((M.map (algebraMap ℚ S) *ᵥ x) p)) = M.map (algebraMap ℚ S') *ᵥ fun p => f (x p) := by
  funext p
  have h : (M.map (algebraMap ℚ S)).map f = M.map (algebraMap ℚ S') := by
    ext a b
    exact RingHom.congr_fun (RingHom.ext_rat (f.comp (algebraMap ℚ S)) (algebraMap ℚ S')) (M a b)
  rw [RingHom.map_mulVec, h]
  rfl

private theorem algebraMapIdentity_368 {E Ω N : Type} [Field E] [CharZero E] [Field Ω] [CharZero Ω] [Fintype N] [DecidableEq N] (σ : E ≃+* E)
    (s : Ω ≃+* Ω) (A : Matrix N N ℚ) (hA : IsUnit A) (V : Submodule Ω (N → Ω))
    (hV : ∀ v ∈ V, ∃ u ∈ V, (fun i => s (v i)) = (A.map (algebraMap ℚ Ω)).mulVec u) (R : Subalgebra ℚ Ω)
    (φ : R →ₐ[ℚ] E) {m : ℕ} (e : Fin m → N → Ω) (finiteIndexInProof_25 : Fin m → N) (heVImpl : ∀ t, e t ∈ V)
    (hspanImpl : ∀ v ∈ V, v = ∑ t, v (finiteIndexInProof_25 t) • e t)
    (heR : ∀ t i, e t i ∈ R) (sumApply_2 : ∀ t i, s (e t i) ∈ R)
    (hasCompactSupportInProof_6 : ∀ t i, φ ⟨s (e t i), sumApply_2 t i⟩ = σ (φ ⟨e t i, heR t i⟩)) (t : Fin m) :
    ∃ c : Fin m → E, (fun i => σ (φ ⟨e t i, heR t i⟩)) =
      A.map (algebraMap ℚ E) *ᵥ ∑ t', c t' • fun i => φ ⟨e t' i, heR t' i⟩ := by
  have hMulEqMatrix_2 : (A⁻¹).map (algebraMap ℚ Ω) * A.map (algebraMap ℚ Ω) = 1 := by
    rw [← Matrix.map_mul, Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det A).mp hA),
      Matrix.map_one _ (map_zero _) (map_one _)]
  obtain ⟨u, huV, hsuImpl⟩ := hV (e t) (heVImpl t)
  have hu : u = (A⁻¹).map (algebraMap ℚ Ω) *ᵥ fun i => s (e t i) := by
    rw [hsuImpl, Matrix.mulVec_mulVec, hMulEqMatrix_2, Matrix.one_mulVec]
  set algebraMapInProof_10 : N → R := (A⁻¹).map (algebraMap ℚ R) *ᵥ fun q => ⟨s (e t q), sumApply_2 t q⟩
  have valueNeZero_14 : ∀ p, (algebraMapInProof_10 p : Ω) = u p := by
    intro p
    rw [hu]
    exact congrFun (algebraMapIdentity_84 (R.val : R →+* Ω) A⁻¹ fun q => ⟨s (e t q), sumApply_2 t q⟩) p
  set xR : N → R := ∑ t', algebraMapInProof_10 (finiteIndexInProof_25 t') • fun i => (⟨e t' i, heR t' i⟩ : R) with algebraMapInProof_217
  have hx : (fun p => (R.val : R →+* Ω) (xR p)) = u := by
    rw [hspanImpl u huV]
    funext p
    simp only [algebraMapInProof_217, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sum, map_mul]
    exact Finset.sum_congr rfl fun x _ => by rw [← valueNeZero_14]; rfl
  have hAlgebraMapIdentity_195 : ∀ i, (⟨s (e t i), sumApply_2 t i⟩ : R) = (A.map (algebraMap ℚ R) *ᵥ xR) i := by
    intro i
    apply Subtype.ext
    have h := congrFun (algebraMapIdentity_84 (R.val : R →+* Ω) A xR) i
    rw [hx, ← hsuImpl] at h
    exact h.symm
  refine ⟨fun t' => φ (algebraMapInProof_10 (finiteIndexInProof_25 t')), ?_⟩
  funext i
  rw [← hasCompactSupportInProof_6, hAlgebraMapIdentity_195 i]
  have h := congrFun (algebraMapIdentity_84 (φ : R →+* E) A xR) i
  refine h.trans (congrArg (fun w => (A.map (algebraMap ℚ E) *ᵥ w) i) ?_)
  funext p
  simp only [algebraMapInProof_217, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sum, map_mul]
  rfl

theorem cardIdentity_130 {G : ℕ → ℕ} (hdescInProof_3 : CharZeroIsAlgClosedCondition_51 G) {E Ω N : Type} [Field E] [CharZero E] [IsAlgClosed E]
    [Field Ω] [CharZero Ω] [Fintype N] [DecidableEq N] (σ : E ≃+* E) (hσ : ∀ a, ∃ j : ℕ, j ≠ 0 ∧ (σ ^ j) a = a)
    (s : Ω ≃+* Ω) (A : Matrix N N ℚ) (hA : IsUnit A) (V : Submodule Ω (N → Ω))
    (hV : ∀ v ∈ V, ∃ u ∈ V, (fun i => s (v i)) = (A.map (algebraMap ℚ Ω)).mulVec u) (R : Subalgebra ℚ Ω)
    (φ : R →ₐ[ℚ] E) {m : ℕ} (e : Fin m → N → Ω) (finiteIndexInProof_25 : Fin m → N) (heVImpl : ∀ t, e t ∈ V)
    (sumApply : ∀ t t', e t (finiteIndexInProof_25 t') = if t = t' then 1 else 0) (hspanImpl : ∀ v ∈ V, v = ∑ t, v (finiteIndexInProof_25 t) • e t)
    (heR : ∀ t i, e t i ∈ R) (sumApply_2 : ∀ t i, s (e t i) ∈ R)
    (hasCompactSupportInProof_6 : ∀ t i, φ ⟨s (e t i), sumApply_2 t i⟩ = σ (φ ⟨e t i, heR t i⟩)) (t : Fin m) (i : N) :
    (σ ^ (G (Fintype.card N)).factorial) (φ ⟨e t i, heR t i⟩) = φ ⟨e t i, heR t i⟩ := by
  set f : Fin m → N → E := fun t i => φ ⟨e t i, heR t i⟩ with eNNReal_17
  choose c hc using algebraMapIdentity_368 σ s A hA V hV R φ e finiteIndexInProof_25 heVImpl hspanImpl heR sumApply_2 hasCompactSupportInProof_6
  have hT : ∀ v ∈ Submodule.span E (Set.range f), ∃ u ∈ Submodule.span E (Set.range f),
      (fun p => σ (v p)) = A.map (algebraMap ℚ E) *ᵥ u := by
    intro v hvImpl
    obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun E).mp hvImpl
    refine ⟨∑ k, σ (a k) • ∑ l, c k l • f l, Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _
      (Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self l))), ?_⟩
    rw [Matrix.mulVec_sum]
    funext p
    simp only [Matrix.mulVec_smul, ← hc, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sum, map_mul, eNNReal_17]
  have hJImpl := hdescInProof_3 E σ hσ N A hA _ hT (f t) (Submodule.subset_span (Set.mem_range_self t))
  obtain ⟨d, hd⟩ := (Submodule.mem_span_range_iff_exists_fun E).mp hJImpl
  have hSumApply : ∀ k l, f k (finiteIndexInProof_25 l) = if k = l then 1 else 0 := by
    intro k l
    have h : (⟨e k (finiteIndexInProof_25 l), heR k (finiteIndexInProof_25 l)⟩ : R) = if k = l then 1 else 0 := by
      apply Subtype.ext
      change e k (finiteIndexInProof_25 l) = _
      rw [sumApply k l]
      split_ifs <;> rfl
    simp only [eNNReal_17, h]
    split_ifs <;> simp
  have hdl : ∀ l, d l = if t = l then 1 else 0 := by
    intro l
    have h := congrFun hd (finiteIndexInProof_25 l)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hSumApply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h
    rw [h]
    split_ifs <;> simp
  have h := congrFun hd i
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hdl, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true] at h
  exact h.symm

end Corollaries.LogCotangent.GPointConditionCondition_3
