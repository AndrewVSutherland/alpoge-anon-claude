import P.MilnorWoodMethod.FiberDiscriminants.Subst
import P.MilnorWoodMethod.FiberDiscriminants.PtsLeK

noncomputable section

open Set Filter Polynomial
open scoped LaurentSeries

namespace Arithmetic.MilnorWood.PointedCurveAlgebra
open GenusImpl

variable {A : Subalgebra ℂ ℂ⸨X⸩} {k d : ℕ} {φ f : A} {b : Fin k → A} {u : ComputableIrreducibleCondition k d}

theorem isRootInProof_5 (hu : existsMvPolynomialAeval_2 u.1 φ f = 0) {T : ℂ} {x : A →ₐ[ℂ] ℂ} (hx : x ∈ pts φ T) :
    (u.F T).IsRoot (x f) := by
  have h := evalRingHomIdentity_5 x φ f (arithmeticInProof_171 u)
  rw [mapAddMapSubEq, hu, map_zero, show x φ = T from hx, evalRingHomIdentity_3] at h
  exact h.symm

private theorem aevalIdentity_428 (φ f : A) (q : ℂ[X]) : subst φ f (C q) = aeval φ q := eval₂_C _ _

private theorem smoothHypersurfacesEqSum (φ f : A) : subst φ f X = f := eval₂_X _ _

private theorem BijectiveOfRealCondition.mvPolynomialIdentity_10 (hb : BijectiveOfRealCondition φ b) (Q : Ideal A) [Q.IsMaximal] {T : ℂ}
    (hT : φ - algebraMap ℂ A T ∈ Q) : ∃ x : A →ₐ[ℂ] ℂ, ∀ y ∈ Q, x y = 0 := by
  have hφ : Ideal.Quotient.mkₐ ℂ Q φ = algebraMap ℂ (A ⧸ Q) T := Ideal.Quotient.eq.2 hT
  have : Module.Finite ℂ (A ⧸ Q) := by
    refine ⟨Submodule.fg_def.2 ⟨range fun a => Ideal.Quotient.mkₐ ℂ Q (b a), finite_range _,
      eq_top_iff.2 fun z _ => ?_⟩⟩
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mkₐ_surjective ℂ Q z
    obtain ⟨q, hq⟩ := (hb y).exists
    rw [hq, map_sum]
    refine Submodule.sum_mem _ fun a _ => ?_
    rw [map_mul, ← aeval_algHom_apply, hφ, aeval_algebraMap_apply, ← Algebra.smul_def]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)
  have : Algebra.IsIntegral ℂ (A ⧸ Q) := Algebra.IsIntegral.of_finite ℂ _
  let e := AlgEquiv.ofBijective (Algebra.ofId ℂ (A ⧸ Q)) IsAlgClosed.algebraMap_bijective_of_isIntegral
  refine ⟨e.symm.toAlgHom.comp (Ideal.Quotient.mkₐ ℂ Q), fun y hy => ?_⟩
  rw [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem.2 hy, map_zero]

theorem BijectiveOfRealCondition.yIdentity_63 (hb : BijectiveOfRealCondition φ b) (hk : 0 < k) (hφ : CoeffCondition_2 k φ.1) (hf : CoeffCondition_2 (k + 1) f.1)
    (hu : existsMvPolynomialAeval_2 u.1 φ f = 0) {T Y : ℂ} (hY : (u.F T).IsRoot Y) : ∃ x ∈ pts φ T, x f = Y := by
  let _ := (subst φ f).toAlgebra
  have : Module.Finite ℂ[X][X] A := by
    refine ⟨Submodule.fg_def.2 ⟨range b, finite_range _, eq_top_iff.2 fun y _ => ?_⟩⟩
    obtain ⟨q, hq⟩ := (hb y).exists
    rw [hq]
    refine Submodule.sum_mem _ fun a _ => ?_
    rw [← aevalIdentity_428 φ f]
    exact Submodule.smul_mem _ (C (q a)) (Submodule.subset_span ⟨a, rfl⟩)
  let ev : ℂ[X][X] →+* ℂ := (evalRingHom Y).comp (mapRingHom (evalRingHom T))
  have : (RingHom.ker ev).IsMaximal := RingHom.ker_isMaximal_of_surjective ev fun c => ⟨C (C c), by simp [ev]⟩
  obtain ⟨Q, _, hQ⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral (S := A) (RingHom.ker ev) fun P hP => by
    obtain ⟨P', rfl⟩ := (iffMonicMapMul hk hφ hf hu P).1 hP
    refine Ideal.mul_mem_right _ _ ?_
    change ((arithmeticInProof_171 u).map (evalRingHom T)).eval Y = 0
    rw [evalRingHomIdentity_3]
    exact hY
  have key : ∀ P, ev P = 0 → subst φ f P ∈ Q := fun P hP => show P ∈ Q.under ℂ[X][X] from hQ ▸ hP
  have h₁ := key (C (X - C T)) (by simp [ev])
  have h₂ := key (X - C (C Y)) (by simp [ev])
  rw [aevalIdentity_428, map_sub, aeval_X, aeval_C] at h₁
  rw [map_sub, smoothHypersurfacesEqSum, aevalIdentity_428, aeval_C] at h₂
  obtain ⟨x, hx⟩ := hb.mvPolynomialIdentity_10 Q h₁
  refine ⟨x, ?_, ?_⟩
  · simpa [pts, sub_eq_zero] using hx _ h₁
  · simpa [sub_eq_zero] using hx _ h₂

theorem BijectiveOfRealCondition.bijOnGtPts (hb : BijectiveOfRealCondition φ b) (hk : 0 < k) (hφ : CoeffCondition_2 k φ.1) (hf : CoeffCondition_2 (k + 1) f.1)
    (hu : existsMvPolynomialAeval_2 u.1 φ f = 0) {T : ℂ} (hT : (u.F T).Separable) :
    BijOn (fun x => x f) (pts φ T) ((u.F T).rootSet ℂ) := by
  have hmem : ∀ Y, Y ∈ (u.F T).rootSet ℂ ↔ (u.F T).IsRoot Y := fun Y => by
    rw [mem_rootSet_of_ne (monicEqK hk u T).ne_zero, coe_aeval_eq_eval, IsRoot.def]
  have himage : (fun x : A →ₐ[ℂ] ℂ => x f) '' pts φ T = (u.F T).rootSet ℂ := by
    ext Y
    refine ⟨?_, fun hY => hb.yIdentity_63 hk hφ hf hu ((hmem Y).1 hY)⟩
    rintro ⟨x, hx, rfl⟩
    exact (hmem _).2 (isRootInProof_5 hu hx)
  have hcard : ((u.F T).rootSet ℂ).ncard = k := by
    rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card, card_rootSet_eq_natDegree hT (IsAlgClosed.splits _),
      natDegreeEqK hk]
  rw [← himage] at hcard ⊢
  exact (injOn_of_ncard_image_eq (le_antisymm (ncard_image_le (hb.pts_2 T)) (hcard ▸ hb.ptsLeK T))
    (hb.pts_2 T)).bijOn_image

end Arithmetic.MilnorWood.PointedCurveAlgebra
