module
public import P.EffectiveFunctionFields.DivisorialForms.DenNum

@[expose] public section

noncomputable section
namespace Arithmetic.EffectiveAlgebra.NumInvSelfTheory
open MvPolynomial Arithmetic.V.EffectiveForm
open scoped Nat

section Helpers
variable {ι : Type}

theorem boundedDegree {σ : Type} {g g' : ℕ} (h : g ≤ g') {P : MvPolynomial σ ℤ} (hP : Bounded g P) :
    Bounded g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right two_pos h)⟩

theorem yMemI {Λ : Type} [Field Λ] {I : Ideal (MvPolynomial ι Λ)} {n : ℕ} (hn : (n : Λ) ≠ 0)
    {y : MvPolynomial ι Λ} (hy : n • y ∈ I) : y ∈ I := by
  have hC : (n : MvPolynomial ι Λ) = C (n : Λ) := (map_natCast C n).symm
  have h : y = C (n : Λ)⁻¹ * (n • y) := by
    rw [nsmul_eq_mul, hC, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hn, map_one, one_mul]
  rw [h]
  exact I.mul_mem_left _ hy

theorem aevalIdentity_395 {K : Type} [Field K] [CharZero K] (w : ι → K) (F : MvPolynomial ι ℤ) :
    aeval w (mvPolynomialInProof_39 ℚ F) = aeval w F := by
  rw [mvPolynomialInProof_39, ← algebraMap_int_eq, MvPolynomial.aeval_map_algebraMap]

theorem idealIdentity_79 (Λ : Type) [CommRing Λ] {κ : Type} (f : κ → MvPolynomial ι ℤ) :
    (Ideal.span (Set.range f)).map (mvPolynomialInProof_39 Λ) = idealMvPolynomial_13 Λ f := by
  rw [Ideal.map_span, idealMvPolynomial_13, ← Set.range_comp]
  rfl

theorem leAntisymmIdealEq {Λ κ : Type} [Field Λ] (I : Ideal (MvPolynomial ι ℤ)) (f : κ → MvPolynomial ι ℤ)
    (N : ℕ) (hf : ∀ j, f j ∈ I) (hI : ∀ F ∈ I, ∃ a : ℕ, N ^ a • F ∈ Ideal.span (Set.range f))
    (hN : (N : Λ) ≠ 0) : I.map (mvPolynomialInProof_39 Λ) = idealMvPolynomial_13 Λ f := by
  apply le_antisymm
  · rw [Ideal.map_le_iff_le_comap]
    intro F hF
    obtain ⟨a, ha⟩ := hI F hF
    have h := Ideal.mem_map_of_mem (mvPolynomialInProof_39 Λ) ha
    rw [idealIdentity_79, map_nsmul] at h
    exact Ideal.mem_comap.mpr (yMemI (by rw [Nat.cast_pow]; exact pow_ne_zero a hN) h)
  · rw [← idealIdentity_79]
    exact Ideal.map_mono (Ideal.span_le.mpr (Set.range_subset_iff.mpr hf))

theorem mvPolynomialIdentity_630 (F : MvPolynomial ι ℚ) :
    ∃ (d : ℕ) (F' : MvPolynomial ι ℤ), 0 < d ∧ mvPolynomialInProof_39 ℚ F' = (d : MvPolynomial ι ℚ) * F := by
  induction F using MvPolynomial.induction_on' with
  | monomial m q =>
    refine ⟨q.den, monomial m q.num, q.den_pos, ?_⟩
    rw [mvPolynomialInProof_39, map_monomial, ← map_natCast (C : ℚ →+* MvPolynomial ι ℚ), C_mul_monomial]
    congr 1
    simp [mul_comm, Rat.mul_den_eq_num]
  | add F₁ F₂ h₁ h₂ =>
    obtain ⟨d₁, F₁', hd₁, e₁⟩ := h₁
    obtain ⟨d₂, F₂', hd₂, e₂⟩ := h₂
    refine ⟨d₁ * d₂, (d₂ : MvPolynomial ι ℤ) * F₁' + (d₁ : MvPolynomial ι ℤ) * F₂', Nat.mul_pos hd₁ hd₂, ?_⟩
    rw [map_add, map_mul, map_mul, map_natCast, map_natCast, e₁, e₂]
    push_cast
    ring

theorem ringHomIdentity_8 {K : Type} [Field K] [CharZero K] (w : ι → K) :
    RingHom.ker (aeval w : MvPolynomial ι ℚ →ₐ[ℚ] K) = (evalEqZero_4 w).map (mvPolynomialInProof_39 ℚ) := by
  apply le_antisymm
  · intro F hF
    obtain ⟨d, F', hd, e⟩ := mvPolynomialIdentity_630 F
    have hF' : F' ∈ evalEqZero_4 w := by
      refine RingHom.mem_ker.mpr ?_
      rw [← aevalIdentity_395, e, map_mul, RingHom.mem_ker.mp hF, mul_zero]
    have h := Ideal.mem_map_of_mem (mvPolynomialInProof_39 ℚ) hF'
    rw [e, ← nsmul_eq_mul] at h
    exact yMemI (Nat.cast_ne_zero.mpr hd.ne') h
  · rw [Ideal.map_le_iff_le_comap]
    intro F hF
    refine Ideal.mem_comap.mpr (RingHom.mem_ker.mpr ?_)
    rw [aevalIdentity_395]
    exact RingHom.mem_ker.mp hF

theorem elimEqIdeal (Λ : Type) [CommRing Λ] {κ : Type} (f : κ → MvPolynomial ι ℤ)
    (h₀ : MvPolynomial ι ℤ) :
    idealMvPolynomial_13 Λ (Sum.elim f fun _ : Unit => h₀) = idealMvPolynomial_13 Λ f ⊔ Ideal.span {mvPolynomialInProof_39 Λ h₀} := by
  have e : (fun j => mvPolynomialInProof_39 Λ (Sum.elim f (fun _ : Unit => h₀) j)) =
      Sum.elim (fun j => mvPolynomialInProof_39 Λ (f j)) (fun _ : Unit => mvPolynomialInProof_39 Λ h₀) := by
    funext j
    cases j <;> rfl
  unfold idealMvPolynomial_13
  rw [e, Set.Sum.elim_range, Set.range_const, Ideal.span_union]

theorem xMemIdeal_8 {k : Type} [Field k] (A : Ideal (MvPolynomial ι k)) (U H : MvPolynomial ι k) (ω : k)
    (c : Polynomial k) (hA : ∀ x, H * x ∈ A → x ∈ A) (hcU : Polynomial.aeval U c ∈ A) (hPolynomialEqZero_4 : c.IsRoot ω)
    (hc' : (Polynomial.derivative c).eval ω ≠ 0) (x : MvPolynomial ι k)
    (hx : H * x ∈ A ⊔ Ideal.span {U - C ω}) : x ∈ A ⊔ Ideal.span {U - C ω} := by
  obtain ⟨r, rfl⟩ : ∃ r, (Polynomial.X - Polynomial.C ω) * r = c :=
    ⟨_, Polynomial.mul_divByMonic_eq_iff_isRoot.mpr hPolynomialEqZero_4⟩
  have hEvalNePolynomial : r.eval ω ≠ 0 := by simpa [Polynomial.derivative_mul] using hc'
  have hrUImpl : Polynomial.aeval U ((Polynomial.X - Polynomial.C ω) * r) = (U - C ω) * Polynomial.aeval U r := by
    rw [map_mul, map_sub, Polynomial.aeval_X, Polynomial.aeval_C, MvPolynomial.algebraMap_eq]
  have hdiff : Polynomial.aeval U r - C (r.eval ω) ∈ Ideal.span {U - C ω} := by
    rw [Ideal.mem_span_singleton]
    have h := map_dvd (Polynomial.aeval U) (Polynomial.X_sub_C_dvd_sub_C_eval (a := ω) (p := r))
    simpa [MvPolynomial.algebraMap_eq] using h
  obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp hx
  obtain ⟨y, rfl⟩ := Ideal.mem_span_singleton'.mp hb
  have hxr : x * Polynomial.aeval U r ∈ A := by
    apply hA
    have e : H * (x * Polynomial.aeval U r) =
        a * Polynomial.aeval U r + y * Polynomial.aeval U ((Polynomial.X - Polynomial.C ω) * r) := by
      linear_combination (-(Polynomial.aeval U r)) * hab - y * hrUImpl
    rw [e]
    exact A.add_mem (A.mul_mem_right _ ha) (A.mul_mem_left _ hcU)
  have hmainImpl : C (r.eval ω) * x ∈ A ⊔ Ideal.span {U - C ω} := by
    have e : C (r.eval ω) * x = x * Polynomial.aeval U r - x * (Polynomial.aeval U r - C (r.eval ω)) := by
      ring
    rw [e]
    exact Ideal.sub_mem _ (Ideal.mem_sup_left hxr) (Ideal.mem_sup_right (Ideal.mul_mem_left _ _ hdiff))
  have e : x = C (r.eval ω)⁻¹ * (C (r.eval ω) * x) := by
    rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hEvalNePolynomial, map_one, one_mul]
  rw [e]
  exact Ideal.mul_mem_left _ _ hmainImpl

end Helpers

theorem xMemIdeal_3 (G : ℕ → ℕ) (hG : ValuationCondition G) (hL : CharZeroIntermediateFieldCondition_2 G) (hR : SpecialLinearGroupData G) (E : FieldCharZeroCharZeroQuotData) (g s : ℕ) (ι : Type)
    [Fintype ι] (w : ι → E.K) (u : MvPolynomial ι ℤ) (hw : E.FamImpl g w) (hs : G g + g + 2 ≤ s) (c : Polynomial ℤ)
    (hc : Polynomial.aeval (aeval w u) c = 0) (h₀ h' : MvPolynomial ι ℤ) (hh₀ : Bounded s h₀) (hh' : Bounded s h')
    (hreg : ∀ x : MvPolynomial ι ℚ, mvPolynomialInProof_39 ℚ h' * x ∈
        RingHom.ker (aeval w : MvPolynomial ι ℚ →ₐ[ℚ] E.K) ⊔ Ideal.span {mvPolynomialInProof_39 ℚ h₀} →
      x ∈ RingHom.ker (aeval w : MvPolynomial ι ℚ →ₐ[ℚ] E.K) ⊔ Ideal.span {mvPolynomialInProof_39 ℚ h₀})
    (k : Type) [Field k] (ω : k) (hk : ((G s)! : k) ≠ 0) (hPolynomialEqZero_4 : Polynomial.aeval ω c = 0)
    (hc' : Polynomial.aeval ω (Polynomial.derivative c) ≠ 0) (x : MvPolynomial ι k)
    (hx : mvPolynomialInProof_39 k h' * x ∈ detLogIff w u ω ⊔ Ideal.span {mvPolynomialInProof_39 k h₀}) :
    x ∈ detLogIff w u ω ⊔ Ideal.span {mvPolynomialInProof_39 k h₀} := by
  obtain ⟨f, hf, hgen⟩ := hR E g ι w hw
  have hgs : G g ≤ G s := hG.1 (by omega)
  have hFInProof : ((G g)! : k) ≠ 0 := by
    intro h0
    apply hk
    obtain ⟨m, hm⟩ := Nat.factorial_dvd_factorial hgs
    rw [hm, Nat.cast_mul, h0, zero_mul]
  have hQ : ((G g)! : ℚ) ≠ 0 := by positivity
  have eQImpl : RingHom.ker (aeval w : MvPolynomial ι ℚ →ₐ[ℚ] E.K) = idealMvPolynomial_13 ℚ f := by
    rw [ringHomIdentity_8, leAntisymmIdealEq _ f _ (fun j => (hf j).1) hgen hQ]
  have algebraMapIdentity_6 : (evalEqZero_4 w).map (mvPolynomialInProof_39 k) = idealMvPolynomial_13 k f :=
    leAntisymmIdealEq _ f _ (fun j => (hf j).1) hgen hFInProof
  have hcard : Fintype.card ι + Fintype.card (Fin (G g) ⊕ Unit) ≤ s := by
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_unit]
    have := hw.2.1
    omega
  have hbdImpl : ∀ j, Bounded s (Sum.elim f (fun _ : Unit => h₀) j) := by
    rintro (j | _)
    · exact boundedDegree (by omega) (hf j).2
    · exact hh₀
  have hElimIdentity_30 := hL.2.2.2.2.2.2.1 s ι (Fin (G g) ⊕ Unit) (Sum.elim f fun _ : Unit => h₀) h' hcard hbdImpl hh'
    (by rw [elimEqIdeal, ← eQImpl]; exact hreg) k (isUnit_iff_ne_zero.mpr hk)
  rw [elimEqIdeal, ← algebraMapIdentity_6] at hElimIdentity_30
  rw [detLogIff, sup_right_comm] at hx ⊢
  have hrel : Polynomial.aeval u c ∈ evalEqZero_4 w :=
    RingHom.mem_ker.mpr (by rw [← Polynomial.aeval_algHom_apply]; exact hc)
  have hcU : Polynomial.aeval (mvPolynomialInProof_39 k u) (c.map (algebraMap ℤ k)) ∈
      (evalEqZero_4 w).map (mvPolynomialInProof_39 k) ⊔ Ideal.span {mvPolynomialInProof_39 k h₀} := by
    apply Ideal.mem_sup_left
    have e : Polynomial.aeval (mvPolynomialInProof_39 k u) (c.map (algebraMap ℤ k)) = mvPolynomialInProof_39 k (Polynomial.aeval u c) := by
      rw [Polynomial.aeval_map_algebraMap, Polynomial.aeval_def, Polynomial.aeval_def, Polynomial.hom_eval₂]
      congr 1
      exact RingHom.ext_int _ _
    rw [e]
    exact Ideal.mem_map_of_mem _ hrel
  refine xMemIdeal_8 _ _ _ ω _ hElimIdentity_30 hcU ?_ ?_ x hx
  · show Polynomial.eval ω (c.map (algebraMap ℤ k)) = 0
    rw [Polynomial.eval_map, ← Polynomial.aeval_def]
    exact hPolynomialEqZero_4
  · rw [Polynomial.derivative_map, Polynomial.eval_map, ← Polynomial.aeval_def]
    exact hc'

theorem xMemRingHom {K ι : Type} [Field K] [CharZero K] (w : ι → K) (h h' : MvPolynomial ι ℤ)
    (hh : aeval w h ≠ 0)
    (H : ∀ x ∈ subalgebraInProof_16 w, aeval w h' * x / aeval w h ∈ subalgebraInProof_16 w → x / aeval w h ∈ subalgebraInProof_16 w)
    (x : MvPolynomial ι ℚ)
    (hx : mvPolynomialInProof_39 ℚ h' * x ∈ RingHom.ker (aeval w : MvPolynomial ι ℚ →ₐ[ℚ] K) ⊔ Ideal.span {mvPolynomialInProof_39 ℚ h}) :
    x ∈ RingHom.ker (aeval w : MvPolynomial ι ℚ →ₐ[ℚ] K) ⊔ Ideal.span {mvPolynomialInProof_39 ℚ h} := by
  have key : ∀ F P : MvPolynomial ι ℚ, F ∈ RingHom.ker (aeval w : MvPolynomial ι ℚ →ₐ[ℚ] K) ⊔ Ideal.span {P} ↔
      ∃ y : MvPolynomial ι ℚ, aeval w F = aeval w P * aeval w y := by
    intro F P
    constructor
    · intro hF
      obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hF
      obtain ⟨y, rfl⟩ := Ideal.mem_span_singleton'.mp hb
      refine ⟨y, ?_⟩
      rw [map_add, RingHom.mem_ker.mp ha, map_mul]
      ring
    · rintro ⟨y, hy⟩
      have e : F = (F - P * y) + P * y := by ring
      rw [e]
      refine Ideal.add_mem _ (Ideal.mem_sup_left (RingHom.mem_ker.mpr ?_))
        (Ideal.mem_sup_right (Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)))
      rw [map_sub, map_mul, hy, sub_self]
  have hrange : ∀ z, z ∈ subalgebraInProof_16 w ↔ ∃ y : MvPolynomial ι ℚ, aeval w y = z := by
    intro z
    rw [subalgebraInProof_16, Algebra.adjoin_range_eq_range_aeval, AlgHom.mem_range]
  rw [key] at hx ⊢
  obtain ⟨y, hy⟩ := hx
  rw [map_mul, aevalIdentity_395, aevalIdentity_395] at hy
  have hxr : aeval w x ∈ subalgebraInProof_16 w := (hrange _).mpr ⟨x, rfl⟩
  have h1 : aeval w h' * aeval w x / aeval w h ∈ subalgebraInProof_16 w := by
    rw [hy, mul_div_cancel_left₀ _ hh]
    exact (hrange _).mpr ⟨y, rfl⟩
  obtain ⟨y', hy'⟩ := (hrange _).mp (H _ hxr h1)
  refine ⟨y', ?_⟩
  rw [aevalIdentity_395, hy']
  field_simp

end Arithmetic.EffectiveAlgebra.NumInvSelfTheory
