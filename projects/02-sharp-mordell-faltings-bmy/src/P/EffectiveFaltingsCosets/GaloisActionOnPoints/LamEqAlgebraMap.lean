module
public import P.EffectiveFaltingsCosets.GaloisActionOnPoints.ConjHomogeneous

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent.GPointConditionCondition_3
open MvPolynomial CorollariesLogCotangentCondition_2

theorem lamEqAlgebraMap_2 (S : UltrafilterTendstoTendstoCharZero) {Ω₁ : Type} [Field Ω₁] [CharZero Ω₁] [Algebra S.k Ω₁] [Algebra S.E Ω₁]
    [IsScalarTower S.k S.E Ω₁] {p : ℕ} (lam : Fin p → Fin S.ω.g → S.E) (Φ : Polynomial ℤ) (hn : 1 ≤ Φ.natDegree)
    (Pt : Fin (Φ.natDegree + 1) → S.G.Point Ω₁) (s : Ω₁ ≃ₐ[S.k] Ω₁) (τ : S.E ≃+* S.E)
    (hs : ∀ a, s (algebraMap S.E Ω₁ a) = algebraMap S.E Ω₁ (τ a)) (hτ : ∀ b a, τ (lam b a) = lam b a)
    (hshift : ∀ i : Fin Φ.natDegree, S.G.map S.homogeneous (s : Ω₁ →ₐ[S.k] Ω₁) (Pt i.castSucc) = Pt i.succ)
    (hrel : ∀ (D : Derivation S.E Ω₁ Ω₁) (b : Fin p),
      ∑ i : Fin (Φ.natDegree + 1), (Φ.coeff i : Ω₁) * ∑ a, lam b a • S.homogeneousRestrictScalars D (Pt i) a = 0) :
    ∀ v ∈ Submodule.span Ω₁ (Set.range fun (D : Derivation S.E Ω₁ Ω₁) (ib : Fin Φ.natDegree × Fin p) =>
        ∑ a, lam ib.2 a • S.homogeneousRestrictScalars D (Pt ib.1.castSucc) a),
      ∃ u ∈ Submodule.span Ω₁ (Set.range fun (D : Derivation S.E Ω₁ Ω₁) (ib : Fin Φ.natDegree × Fin p) =>
        ∑ a, lam ib.2 a • S.homogeneousRestrictScalars D (Pt ib.1.castSucc) a),
        (fun i => s (v i)) = ((matrixNatDegree Φ p).map (algebraMap ℚ Ω₁)).mulVec u := by
  classical
  let W : Derivation S.E Ω₁ Ω₁ →ₗ[Ω₁] (Fin Φ.natDegree × Fin p → Ω₁) :=
    { toFun := fun D ib => ∑ a, lam ib.2 a • S.homogeneousRestrictScalars D (Pt ib.1.castSucc) a
      map_add' := fun D D' => by
        funext ib
        simp only [addIdentity_102, Pi.add_apply, smul_add, Finset.sum_add_distrib]
      map_smul' := fun c D => by
        funext ib
        simp only [mulIdentity_352, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, RingHom.id_apply]
        exact Finset.sum_congr rfl fun a _ => by rw [Algebra.smul_def, Algebra.smul_def]; ring }
  have hLamIdentity_28 : ∀ b a (x : Ω₁), s (lam b a • x) = lam b a • s x := by
    intro b a x
    rw [Algebra.smul_def, map_mul, hs, hτ, ← Algebra.smul_def]
  have hvs : ∀ D (i : Fin Φ.natDegree) a, s (S.homogeneousRestrictScalars D (Pt i.castSucc) a) =
      S.homogeneousRestrictScalars (conj S s.toRingEquiv τ hs D) (Pt i.succ) a := by
    intro D i a
    rw [← hshift i, conjIdentity_4 S s τ hs]
  have hlead : (Φ.leadingCoeff : Ω₁) ≠ 0 := by
    have : Φ ≠ 0 := by
      rintro rfl
      simp at hn
    exact_mod_cast Polynomial.leadingCoeff_ne_zero.2 this
  have hstepImpl : ∀ D, (fun ib => s (W D ib)) =
      ((matrixNatDegree Φ p).map (algebraMap ℚ Ω₁)).mulVec (W (conj S s.toRingEquiv τ hs D)) := by
    intro D
    funext ib
    rw [algebraMapEqNatDegree_2]
    simp only [W, LinearMap.coe_mk, AddHom.coe_mk, map_sum, hLamIdentity_28, hvs]
    split_ifs with h
    · have e : ib.1.succ = (⟨(ib.1 : ℕ) + 1, h⟩ : Fin Φ.natDegree).castSucc := Fin.ext (by simp)
      rw [e]
    · have hi : (ib.1 : ℕ) + 1 = Φ.natDegree := by omega
      have e : ib.1.succ = Fin.last Φ.natDegree := Fin.ext (by simp [hi])
      have hr := hrel (conj S s.toRingEquiv τ hs D) ib.2
      rw [Fin.sum_univ_castSucc] at hr
      simp only [Fin.val_castSucc, Fin.val_last, Polynomial.coeff_natDegree] at hr
      rw [e, eq_div_iff hlead]
      linear_combination hr
  intro v hvImpl
  change v ∈ Submodule.span Ω₁ (Set.range W) at hvImpl
  rw [← LinearMap.coe_range, Submodule.span_eq] at hvImpl
  obtain ⟨D, rfl⟩ := hvImpl
  exact ⟨W (conj S s.toRingEquiv τ hs D), Submodule.subset_span ⟨conj S s.toRingEquiv τ hs D, rfl⟩, hstepImpl D⟩

end Corollaries.LogCotangent.GPointConditionCondition_3
