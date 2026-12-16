module
public import P.ThetaIntegralModels.UniformCechExactness.ArithmeticAbelianHeightsCondition

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights.UniformCechExactness

open MvPolynomial TensorProduct RankTwistDiffVertexData

universe u

attribute [local instance] MvPolynomial.gradedAlgebra

variable {ι B : Type u} [CommRing B]

private theorem directSumEqHomogeneousComponent (p : MvPolynomial ι B) (n : ℕ) :
    (DirectSum.decompose (homogeneousSubmodule ι B) p n : MvPolynomial ι B) =
      homogeneousComponent n p :=
  decomposition.decompose'_apply p n

private theorem homogeneousComponentIdentity {p : MvPolynomial ι B} {n : ℕ}
    (hp : p.IsHomogeneous n) (q : MvPolynomial ι B) (m : ℕ) :
    homogeneousComponent m (p * q) = if n ≤ m then p * homogeneousComponent (m - n) q else 0 := by
  have h := DirectSum.coe_decompose_mul_of_left_mem (homogeneousSubmodule ι B) (b := q) m
    ((mem_homogeneousSubmodule n p).2 hp)
  simpa only [directSumEqHomogeneousComponent] using h

private def rankMvPolynomial {κ : Type*} (t : κ → ℤ) (d : ℤ) (u : κ → MvPolynomial ι B) :
    κ → MvPolynomial ι B :=
  fun l => if 0 ≤ d - t l then homogeneousComponent (d - t l).toNat (u l) else 0

namespace RankTwistDiffVertexData

variable (C : RankTwistDiffVertexData ι B)

private theorem twistMemIteratedPreimage (j : ℕ) (d : ℤ)
    (u : Fin (C.rank j) → MvPolynomial ι B) :
    rankMvPolynomial (C.twist j) d u ∈ C.iteratedPreimage j d := by
  refine Submodule.mem_pi.2 fun l _ => ?_
  simp only [rankMvPolynomial]
  split_ifs
  · exact homogeneousComponent_mem _ _
  · exact Submodule.zero_mem _

private theorem diffIdentity {j : ℕ} {d : ℤ} {v : Fin (C.rank j) → MvPolynomial ι B}
    (hvImpl : v ∈ C.iteratedPreimage j d) (u : Fin (C.rank (j + 1)) → MvPolynomial ι B)
    (hu : (C.diff j).mulVec u = v) : (C.diff j).mulVec (rankMvPolynomial (C.twist (j + 1)) d u) = v := by
  ext k : 1
  have zMod_270 := Submodule.mem_pi.1 hvImpl k (Set.mem_univ _)
  subst hu
  by_cases hk : 0 ≤ d - C.twist j k
  · simp only [hk, ↓reduceIte, mem_homogeneousSubmodule] at zMod_270
    rw [← homogeneousComponent_eq_self zMod_270]
    simp only [Matrix.mulVec, dotProduct, map_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    by_cases hD : C.diff j k l = 0
    · simp [hD]
    obtain ⟨n, hn, hh⟩ := C.homogeneous j k l hD
    rw [homogeneousComponentIdentity hh, rankMvPolynomial]
    split_ifs with hl hnm hnm
    · rw [show (d - C.twist (j + 1) l).toNat = (d - C.twist j k).toNat - n by omega]
    · omega
    · omega
    · rw [mul_zero]
  · simp only [hk, ↓reduceIte, Submodule.mem_bot] at zMod_270
    rw [zMod_270]
    simp only [Matrix.mulVec, dotProduct]
    refine Finset.sum_eq_zero fun l _ => ?_
    by_cases hD : C.diff j k l = 0
    · simp [hD]
    obtain ⟨n, hn, -⟩ := C.homogeneous j k l hD
    simp only [rankMvPolynomial, show ¬0 ≤ d - C.twist (j + 1) l by omega, ↓reduceIte, mul_zero]

variable [Fintype ι]

private def iteratedPreimage_6 (h : IteratedPreimageDiffCondition_2.{u}) (j : ℕ) (d : ℤ) :
    C.iteratedPreimage (j + 1) d →ₗ[B] C.iteratedPreimage j d :=
  LinearMap.codRestrict _
    ((Matrix.mulVecLin (C.diff j)).restrictScalars B ∘ₗ (C.iteratedPreimage (j + 1) d).subtype)
    fun v => (h ι B C j).1 d v v.2

private theorem mvPolynomialEqDiff (h : IteratedPreimageDiffCondition_2.{u}) (j : ℕ) (d : ℤ) (v : C.iteratedPreimage (j + 1) d) :
    (C.iteratedPreimage_6 h j d v : Fin (C.rank j) → MvPolynomial ι B) = (C.diff j).mulVec v :=
  rfl

private theorem linearMapIdentity_22 (h : IteratedPreimageDiffCondition_2.{u}) {j : ℕ} {d₀ d : ℤ}
    (hC : C.IteratedPreimageDiffCondition j d₀) (hd : d₀ ≤ d) : LinearMap.range (C.iteratedPreimage_6 h (j + 1) d) =
      LinearMap.ker (C.iteratedPreimage_6 h j d) := by
  ext v
  constructor
  · rintro ⟨w, rfl⟩
    refine Subtype.ext ?_
    simp [mvPolynomialEqDiff, Matrix.mulVec_mulVec, C.diff_mul_diff]
  · intro hvImpl
    have hv0Impl : (C.diff j).mulVec v = 0 := congrArg Subtype.val hvImpl
    obtain ⟨w, hw, hwv⟩ := ((h ι B C j).2 d₀).1 hC d hd v v.2 hv0Impl
    exact ⟨⟨w, hw⟩, Subtype.ext hwv⟩

private theorem linearMapIdentity_56 (h : IteratedPreimageDiffCondition_2.{u}) (d : ℤ) :
    LinearMap.range (C.iteratedPreimage_6 h 0 d) =
      (LinearMap.range ((Matrix.mulVecLin (C.diff 0)).restrictScalars B)).comap
        (C.iteratedPreimage 0 d).subtype := by
  ext v
  constructor
  · rintro ⟨w, rfl⟩
    exact ⟨w, rfl⟩
  · rintro ⟨w, hw⟩
    exact ⟨⟨_, C.twistMemIteratedPreimage 1 d w⟩, Subtype.ext (C.diffIdentity v.2 w hw)⟩

end RankTwistDiffVertexData

theorem hstepHexact : ArithmeticAbelianHeightsCondition_410.{u} := by
  intro transcendentalAlgebraMap_9 hbc hmul hstepImpl ι B B' _ _ _ _ C d₀ k hexact hflatImpl j hj d hd v hvImpl hv0Impl
  choose e he using fun i => hbc ι B B' C i d
  have hfl : ∀ i, Module.Flat B (C.iteratedPreimage i d) := fun i =>
    have := (transcendentalAlgebraMap_9 ι B C i d).1
    inferInstance
  have hex : ∀ i < k, LinearMap.range (C.iteratedPreimage_6 hmul (i + 1) d) =
      LinearMap.ker (C.iteratedPreimage_6 hmul i d) := fun i hi => C.linearMapIdentity_22 hmul (hexact i hi) hd
  have hupImpl : ∀ i < k, Module.Flat B (C.iteratedPreimage i d ⧸ LinearMap.range (C.iteratedPreimage_6 hmul i d)) →
      Module.Flat B (C.iteratedPreimage (i + 1) d ⧸ LinearMap.range (C.iteratedPreimage_6 hmul (i + 1) d)) ∧
        LinearMap.range ((C.iteratedPreimage_6 hmul (i + 1) d).baseChange B') =
          LinearMap.ker ((C.iteratedPreimage_6 hmul i d).baseChange B') := fun i hi hM =>
    have := hfl (i + 1)
    have := hfl i
    have h := hstepImpl B _ _ _ _ _ (hex i hi) inferInstance inferInstance hM
    ⟨h.1, h.2 B'⟩
  have hLinearMapIdentity : ∀ i ≤ k,
      Module.Flat B (C.iteratedPreimage i d ⧸ LinearMap.range (C.iteratedPreimage_6 hmul i d)) := by
    intro i hi
    induction i with
    | zero =>
      have := hflatImpl d hd
      exact Module.Flat.of_linearEquiv (Submodule.quotEquivOfEq _ _ (C.linearMapIdentity_56 hmul d))
    | succ i ih => exact (hupImpl i (by omega) (ih (by omega))).1
  have hcomm : ∀ i, (e i).toLinearMap ∘ₗ (C.iteratedPreimage_6 hmul i d).baseChange B' =
      (C.baseChangeImpl (algebraMap B B')).iteratedPreimage_6 hmul i d ∘ₗ (e (i + 1)).toLinearMap := by
    intro i
    refine TensorProduct.AlgebraTensorModule.ext fun a x => ?_
    rw [← mul_one a, ← smul_eq_mul, ← smul_tmul', map_smul, map_smul]
    refine congrArg _ (Subtype.ext (funext fun (l : Fin (C.rank i)) => ?_))
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.baseChange_tmul]
    rw [he, RankTwistDiffVertexData.mvPolynomialEqDiff, RankTwistDiffVertexData.mvPolynomialEqDiff, RingHom.map_mulVec]
    congr 1
    exact funext fun l => (he (i + 1) x l).symm
  have ht :
      (e (j + 1)).symm ⟨v, hvImpl⟩ ∈ LinearMap.ker ((C.iteratedPreimage_6 hmul j d).baseChange B') := by
    rw [LinearMap.mem_ker, ← (e j).map_eq_zero_iff]
    have := LinearMap.congr_fun (hcomm j) ((e (j + 1)).symm ⟨v, hvImpl⟩)
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at this
    rw [this, LinearEquiv.apply_symm_apply]
    exact Subtype.ext hv0Impl
  rw [← (hupImpl j hj (hLinearMapIdentity j hj.le)).2] at ht
  obtain ⟨s, hs⟩ := ht
  refine ⟨(e (j + 2) s).1, ?_⟩
  have := congrArg Subtype.val (LinearMap.congr_fun (hcomm (j + 1)) s)
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, hs, LinearEquiv.apply_symm_apply,
    RankTwistDiffVertexData.mvPolynomialEqDiff] at this
  exact this.symm

end Arithmetic.AbelianHeights.UniformCechExactness
