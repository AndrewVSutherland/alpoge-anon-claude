import P.CurvesOverFunctionFields.RepartitionDuality.GenusConditionCondition

namespace Arithmetic.FunctionFieldCurves

open scoped Classical

namespace MapRingEquivMaximalIdealApplyMemOfTheory

variable {k F F' : Type} [Field k] [Field F] [Field F'] [Algebra k F] [Algebra k F']

private theorem injectiveIdentityIff_2 (φ : CommAlgebraMapNeTopData k F F') (P : PlaceImpl k F) (a : F) :
    φ.σ a ∈ (P.injectiveIdentity_2 φ).R ↔ a ∈ P.R := by
  change φ.σ a ∈ P.R.comap φ.σ.symm.toRingHom ↔ _
  rw [ValuationSubring.mem_comap]
  simp

private def injectiveIdentity_14 (φ : CommAlgebraMapNeTopData k F F') (P : PlaceImpl k F) :
    P.R ≃+* (P.injectiveIdentity_2 φ).R where
  toFun x := ⟨φ.σ x, (injectiveIdentityIff_2 φ P x).mpr x.2⟩
  invFun y := ⟨φ.σ.symm y, by
    have hy := y.2
    change (y : F') ∈ P.R.comap φ.σ.symm.toRingHom at hy
    rw [ValuationSubring.mem_comap] at hy
    simpa using hy⟩
  left_inv x := by ext; simp
  right_inv y := by ext; simp
  map_mul' x y := by ext; simp
  map_add' x y := by ext; simp

private theorem injectiveIdentityIdentity_8 (φ : CommAlgebraMapNeTopData k F F') (P : PlaceImpl k F) (a : F) :
    (P.injectiveIdentity_2 φ).sSupIsLocalRing (φ.σ a) = P.sSupIsLocalRing a := by
  unfold PlaceImpl.sSupIsLocalRing
  congr 1
  ext n
  simp only [Set.mem_ofPred_eq]
  have hpowImpl : ∀ ha : a ∈ P.R, (⟨a, ha⟩ : P.R) ∈ IsLocalRing.maximalIdeal P.R ^ n ↔
      injectiveIdentity_14 φ P ⟨a, ha⟩ ∈ IsLocalRing.maximalIdeal (P.injectiveIdentity_2 φ).R ^ n := by
    intro ha
    rw [← IsLocalRing.map_ringEquiv_maximalIdeal (injectiveIdentity_14 φ P), ← Ideal.map_pow]
    exact Ideal.apply_mem_of_equiv_iff.symm
  constructor
  · rintro ⟨h, hn⟩
    have ha : a ∈ P.R := (injectiveIdentityIff_2 φ P a).mp h
    exact ⟨ha, (hpowImpl ha).mpr hn⟩
  · rintro ⟨ha, hn⟩
    exact ⟨(injectiveIdentityIff_2 φ P a).mpr ha, (hpowImpl ha).mp hn⟩

private theorem injectiveIdentityEqValuation_2 (φ : CommAlgebraMapNeTopData k F F') (P : PlaceImpl k F) (a : F) :
    (P.injectiveIdentity_2 φ).valuationIdentity (φ.σ a) = P.valuationIdentity a := by
  unfold PlaceImpl.valuationIdentity
  rw [show (φ.σ a)⁻¹ = φ.σ a⁻¹ from (map_inv₀ φ.σ a).symm, injectiveIdentityIdentity_8, injectiveIdentityIdentity_8]
  simp only [injectiveIdentityIff_2]

private theorem injectiveIdentityIff (φ : CommAlgebraMapNeTopData k F F') (P : PlaceImpl k F) (n : ℤ) (a : F) :
    (P.injectiveIdentity_2 φ).oneLeFinrank n (φ.σ a) ↔ P.oneLeFinrank n a := by
  unfold PlaceImpl.oneLeFinrank
  rw [injectiveIdentityEqValuation_2]
  simp

private theorem cEqD_5 [IrreducibleSubmoduleCondition k F] (hM : PlaceValuationIdentityCondition_2) (hA : PlaceCondition) (hC : PlaceValuationIdentityCondition_3)
    (P : PlaceImpl k F) {a : F} {c d : k} (hc : P.oneLeFinrank 1 (a - algebraMap k F c))
    (hd : P.oneLeFinrank 1 (a - algebraMap k F d)) : c = d := by
  have h := P.subEqAddNeg hM hA hd hc
  have h2 : a - algebraMap k F d - (a - algebraMap k F c) = algebraMap k F (c - d) := by
    rw [map_sub]; ring
  rw [h2] at h
  exact sub_eq_zero.mp (P.cEqZero_2 hC h)

private theorem injectiveIdentityIdentity_5 [IrreducibleSubmoduleCondition k F] (hM : PlaceValuationIdentityCondition_2) (hA : PlaceCondition) (hC : PlaceValuationIdentityCondition_3)
    (φ : CommAlgebraMapNeTopData k F F') (P : PlaceImpl k F) (a : F) :
    (P.injectiveIdentity_2 φ).val (φ.σ a) = φ.τ (P.val a) := by
  have hcong : ∀ c : k, (P.injectiveIdentity_2 φ).oneLeFinrank 1 (φ.σ a - algebraMap k F' c) ↔
      P.oneLeFinrank 1 (a - algebraMap k F (φ.τ.symm c)) := by
    intro c
    have hs : φ.σ a - algebraMap k F' c = φ.σ (a - algebraMap k F (φ.τ.symm c)) := by
      rw [map_sub, φ.comm, RingEquiv.apply_symm_apply]
    rw [hs, injectiveIdentityIff]
  unfold PlaceImpl.val
  by_cases h : ∃ c : k, P.oneLeFinrank 1 (a - algebraMap k F c)
  · have h' : ∃ c : k, (P.injectiveIdentity_2 φ).oneLeFinrank 1 (φ.σ a - algebraMap k F' c) := by
      obtain ⟨c, hc⟩ := h
      exact ⟨φ.τ c, (hcong _).mpr (by simpa using hc)⟩
    rw [dite_eq_left h, dite_eq_left h',
      cEqD_5 hM hA hC P (Classical.choose_spec h) ((hcong _).mp (Classical.choose_spec h'))]
    simp
  · have h' : ¬∃ c : k, (P.injectiveIdentity_2 φ).oneLeFinrank 1 (φ.σ a - algebraMap k F' c) :=
      fun ⟨c, hc⟩ => h ⟨_, (hcong c).mp hc⟩
    rw [dite_eq_right h, dite_eq_right h', map_zero]

end MapRingEquivMaximalIdealApplyMemOfTheory

theorem hcongInProof_2 : PlaceConditionCondition_3 := by
  intro hM hA hC _ k F F' _ _ _ _ _ _ φ P f
  exact ⟨MapRingEquivMaximalIdealApplyMemOfTheory.injectiveIdentityEqValuation_2 φ P f, MapRingEquivMaximalIdealApplyMemOfTheory.injectiveIdentityIdentity_5 hM hA hC φ P f⟩

end Arithmetic.FunctionFieldCurves
