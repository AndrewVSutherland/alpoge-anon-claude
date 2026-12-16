import P.AbcPolynomialMethod.Specialization.AddSubCancel
import P.AbcPolynomialMethod.Specialization.HkCastNonneg
import P.AbcPolynomialMethod.Specialization.Specialize
import P.AbcPolynomialMethod.Specialization.GrpOverInr
import P.AbcPolynomialMethod.Specialization.PrimeCharP

noncomputable section

namespace ExplicitBounds.AbcToolkit.AlgOfSizeQuotOfSizeCondition

open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial SharpInequalityReduction

section grpOverPrimes_2
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type}

theorem grpOverMemSubmoduleDep_2 (m : ℕ) (F : MvPolynomial ι K) (τ : ι → ℝ) (t₀ : ℝ)
    (ht : 0 ≤ t₀) (hτ : ∀ l ∈ F.vars, τ l ≤ t₀) :
    grpOver p (fun _ : ι => m + 1) K F ∈ submoduleDep p _ K τ (t₀ * F.totalDegree) :=
  ExplicitBounds.CosSinDistCondition.grpOverMemSubmoduleDep_2 m F τ t₀ ht hτ

theorem depMembership_4 (m : ℕ) (τ : ι → ℝ) (l : ι) (hl : 0 ≤ τ l) :
    grpOver p (fun _ : ι => m + 1) K (X l) ∈ submoduleDep p _ K τ (τ l) := by
  simpa using grpOverMemSubmoduleDep_2 (p := p) (K := K) m (X l) τ (τ l) hl
    fun l' hl' => by rw [vars_X, Finset.mem_singleton] at hl'; rw [hl']

end grpOverPrimes_2

section frobenius
variable {p : ℕ} [Fact p.Prime]

def wittVector_71 (R : Type) [CommRing R] [ExpChar R p] (m : ℕ) : WittVector p R →+* R :=
  (iterateFrobenius R p m).comp WittVector.constantCoeff

theorem wittVectorEqCoeff_31 (R : Type) [CommRing R] [ExpChar R p] (m : ℕ) (w : WittVector p R) :
    wittVector_71 R m w = w.coeff 0 ^ p ^ m := rfl

variable {K : Type} [Field K] [CharP K p]

theorem wittVectorEqGrpOver_2 {ι γ : Type} (m : ℕ) (y : γ → ι)
    (P : MvPolynomial γ (WittVector p K)) :
    wittVector_71 (idealMvPowerSeries K fun _ : ι => m + 1) m
        (eval₂ (WittVector.map C) (fun l => aevalIdentity p (fun _ : ι => m + 1) K (y l)) P) =
      grpOver p (fun _ : ι => m + 1) K (rename y (map (wittVector_71 K m) P)) := by
  have h : (wittVector_71 (idealMvPowerSeries K fun _ : ι => m + 1) m).comp
        (eval₂Hom (WittVector.map C) fun l => aevalIdentity p (fun _ : ι => m + 1) K (y l)) =
      (grpOver p (fun _ : ι => m + 1) K).toRingHom.comp
        ((rename y).toRingHom.comp (map (wittVector_71 K m))) := by
    refine MvPolynomial.ringHom_ext (fun w => ?_) (fun l => ?_)
    · simp only [RingHom.coe_comp, Function.comp_apply, eval₂Hom_C, wittVectorEqCoeff_31,
        WittVector.map_coeff, map_C, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, rename_C, grpOver,
        aeval_C, MvPolynomial.algebraMap_eq, map_pow]
    · simp only [RingHom.coe_comp, Function.comp_apply, eval₂Hom_X', wittVectorEqCoeff_31, map_X,
        AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, rename_X, grpOver, aeval_X, Nat.add_sub_cancel]
  exact RingHom.congr_fun h P

end frobenius

section submoduleInProof_82
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type} {dep : ι → ℕ}

theorem prodMemDep {ι' : Type} {ω : ι → ℝ} (S : Finset ι') (f : ι' → idealMvPowerSeries K dep)
    (b : ι' → ℝ) (h : ∀ i ∈ S, f i ∈ submoduleDep p dep K ω (b i)) :
    ∏ i ∈ S, f i ∈ submoduleDep p dep K ω (∑ i ∈ S, b i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using depMemSubmoduleDep_16 (p := p) (dep := dep) (K := K) (ω := ω) le_rfl
  | insert j S hj ih =>
    rw [Finset.prod_insert hj, Finset.sum_insert hj]
    exact mulMemDep (h j (Finset.mem_insert_self j S))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem powMemDep_3 {M : Submodule K (idealMvPowerSeries K dep)} {x y : idealMvPowerSeries K dep} {c : ℝ} (hc : 0 ≤ c)
    (hx : x ∈ submoduleDep p dep K 1 c) (hy : y ∈ submoduleDep p dep K 1 c) (hxy : x - y ∈ M) (E : ℕ) :
    x ^ E - y ^ E ∈ M * submoduleDep p dep K 1 (2 * E * c) := by
  have hs : ∑ i ∈ Finset.range E, x ^ i * y ^ (E - 1 - i) ∈ submoduleDep p dep K 1 (2 * E * c) := by
    refine Submodule.sum_mem _ fun i hi => ?_
    have hi' : i ≤ E := (Finset.mem_range.1 hi).le
    refine submoduleDepBound_8 ?_ (mulMemDep (powMemDep hx i) (powMemDep hy (E - 1 - i)))
    have h1 : (i : ℝ) * c ≤ E * c := mul_le_mul_of_nonneg_right (Nat.cast_le.2 hi') hc
    have h2 : ((E - 1 - i : ℕ) : ℝ) * c ≤ E * c :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.2 (by omega)) hc
    linarith
  rw [← (Commute.all x y).geom_sum₂_mul E, Submodule.mul_comm]
  exact Submodule.mul_mem_mul hs hxy

theorem depMembership_11 {ι' : Type} {M : Submodule K (idealMvPowerSeries K dep)} (S : Finset ι')
    (f g : ι' → idealMvPowerSeries K dep) {c s : ℝ} (hc : 0 ≤ c) (hf : ∀ i ∈ S, f i ∈ submoduleDep p dep K 1 c)
    (hg : ∀ i ∈ S, g i ∈ submoduleDep p dep K 1 c)
    (hfg : ∀ i ∈ S, f i - g i ∈ M * submoduleDep p dep K 1 s) :
    ∏ i ∈ S, f i - ∏ i ∈ S, g i ∈ M * submoduleDep p dep K 1 (s + S.card * c) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert j S hj ih =>
    have hgSImpl : ∏ i ∈ S, g i ∈ submoduleDep p dep K 1 (S.card * c) := by
      have := prodMemDep S g (fun _ => c) fun i hi => hg i (Finset.mem_insert_of_mem hi)
      rwa [Finset.sum_const, nsmul_eq_mul] at this
    rw [Finset.prod_insert hj, Finset.prod_insert hj, Finset.card_insert_of_notMem hj]
    rw [show f j * ∏ i ∈ S, f i - g j * ∏ i ∈ S, g i =
        (∏ i ∈ S, f i - ∏ i ∈ S, g i) * f j + (f j - g j) * ∏ i ∈ S, g i by ring]
    have hS0 : (0 : ℝ) ≤ S.card * c := mul_nonneg (Nat.cast_nonneg _) hc
    refine add_mem (xMemSubmoduleDep_3 le_rfl ?_ (mulMemSubmoduleDep_4
        (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
          (fun i hi => hg i (Finset.mem_insert_of_mem hi))
          (fun i hi => hfg i (Finset.mem_insert_of_mem hi)))
        (hf j (Finset.mem_insert_self j S))))
      (xMemSubmoduleDep_3 le_rfl ?_
        (mulMemSubmoduleDep_4 (hfg j (Finset.mem_insert_self j S)) hgSImpl)) <;>
      · push_cast
        linarith

theorem submoduleBound_10 {M : Submodule K (idealMvPowerSeries K dep)} {y : idealMvPowerSeries K dep} {s t : ℝ}
    (hy : y ∈ M * submoduleDep p dep K 1 s) :
    Submodule.span K {y} * submoduleDep p dep K 1 t ≤ M * submoduleDep p dep K 1 (s + t) := by
  refine Submodule.mul_le.2 fun a ha b hb => ?_
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 ha
  rw [smul_mul_assoc]
  exact Submodule.smul_mem _ c (mulMemSubmoduleDep_4 hy hb)

private theorem submoduleDepMembership_12 {ι' : Type} [Fintype ι']
    (V : ι' → Submodule K (idealMvPowerSeries K dep)) (N Z : Submodule K (idealMvPowerSeries K dep)) (g : ι' → idealMvPowerSeries K dep)
    {c c₁ c₂ : ℝ} (hc : 0 ≤ c) (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂)
    (hV : ∀ i, V i ≤ submoduleDep p dep K 1 c₁) (hg : ∀ i, g i ∈ submoduleDep p dep K 1 c₂)
    (hZImpl : ∀ q : ι' → idealMvPowerSeries K dep, (∀ i, q i ∈ V i) → ∏ i, g i * q i ∈ Z) (S : Finset ι') :
    ∀ z : ι' → idealMvPowerSeries K dep, (∀ i, z i ∈ submoduleDep p dep K 1 c₁) →
      (∀ i ∈ S, z i ∈ (V i ⊔ N) * submoduleDep p dep K 1 c) → (∀ i ∉ S, z i ∈ V i) →
      ∏ i, g i * z i ∈
        (Z ⊔ N) * submoduleDep p dep K 1 (S.card * c + Fintype.card ι' * (c₁ + c₂)) := by
  classical
  have hA : (0 : ℝ) ≤ Fintype.card ι' * (c₁ + c₂) :=
    mul_nonneg (Nat.cast_nonneg _) (by linarith)
  induction S using Finset.induction_on with
  | empty =>
    intro z _ _ hz
    exact xMemSubmoduleDep_2 (by simpa using hA)
      (Submodule.mem_sup_left (hZImpl z fun i => hz i (Finset.notMem_empty i)))
  | insert j S hj ih =>
    intro z hz₁ hCoeffMemS hzV
    let sumMemSubmodule_2 : idealMvPowerSeries K dep → idealMvPowerSeries K dep := fun y => ∏ i, g i * Function.update z j y i
    have hrestImpl : ∀ y, sumMemSubmodule_2 y = y * sumMemSubmodule_2 1 := by
      have h : ∀ w, ∏ i ∈ Finset.univ.erase j, g i * Function.update z j w i =
          ∏ i ∈ Finset.univ.erase j, g i * z i := fun w =>
        Finset.prod_congr rfl fun i hi => by
          rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
      intro y
      simp only [sumMemSubmodule_2, ← Finset.mul_prod_erase _ _ (Finset.mem_univ j), Function.update_self, h]
      ring
    have hφ : sumMemSubmodule_2 1 ∈ submoduleDep p dep K 1 (Fintype.card ι' * (c₁ + c₂)) := by
      have := prodMemDep Finset.univ (fun i => g i * Function.update z j 1 i)
        (fun _ => c₂ + c₁) fun i _ => mulMemDep (hg i) (by
          rcases eq_or_ne i j with rfl | hij
          · rw [Function.update_self]; exact depMemSubmoduleDep_16 hc₁
          · rw [Function.update_of_ne hij]; exact hz₁ i)
      rwa [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, add_comm c₂] at this
    have hcard : ((insert j S).card : ℝ) = S.card + 1 := by
      rw [Finset.card_insert_of_notMem hj]; push_cast; ring
    have hS0 : (0 : ℝ) ≤ S.card * c := mul_nonneg (Nat.cast_nonneg _) hc
    have hz : ∏ i, g i * z i = z j * sumMemSubmodule_2 1 := by
      rw [← hrestImpl]; simp only [sumMemSubmodule_2, Function.update_eq_self]
    rw [hz]
    refine Submodule.mul_induction_on (C := fun y => y * sumMemSubmodule_2 1 ∈
        (Z ⊔ N) * submoduleDep p dep K 1 ((insert j S).card * c + Fintype.card ι' * (c₁ + c₂)))
      (hCoeffMemS j (Finset.mem_insert_self j S)) (fun v hvImpl b hb => ?_) (fun x y hx hy => ?_)
    · obtain ⟨v₁, hv₁, n₁, hn₁, rfl⟩ := Submodule.mem_sup.1 hvImpl
      have h1 : v₁ * sumMemSubmodule_2 1 ∈
          (Z ⊔ N) * submoduleDep p dep K 1 (S.card * c + Fintype.card ι' * (c₁ + c₂)) := by
        rw [← hrestImpl]
        refine ih (Function.update z j v₁) (fun i => ?_) (fun i hi => ?_) (fun i hi => ?_)
        · rcases eq_or_ne i j with rfl | hij
          · rw [Function.update_self]; exact hV i hv₁
          · rw [Function.update_of_ne hij]; exact hz₁ i
        · rw [Function.update_of_ne (ne_of_mem_of_not_mem hi hj)]
          exact hCoeffMemS i (Finset.mem_insert_of_mem hi)
        · rcases eq_or_ne i j with rfl | hij
          · rw [Function.update_self]; exact hv₁
          · rw [Function.update_of_ne hij]
            exact hzV i fun h => hi ((Finset.mem_insert.1 h).resolve_left hij)
      have h2 : n₁ * sumMemSubmodule_2 1 ∈ (Z ⊔ N) * submoduleDep p dep K 1 (Fintype.card ι' * (c₁ + c₂)) :=
        xMemSubmoduleDep_3 le_sup_right le_rfl (Submodule.mul_mem_mul hn₁ hφ)
      rw [show (v₁ + n₁) * b * sumMemSubmodule_2 1 = v₁ * sumMemSubmodule_2 1 * b + n₁ * sumMemSubmodule_2 1 * b by ring]
      refine add_mem (xMemSubmoduleDep_3 le_rfl ?_ (mulMemSubmoduleDep_4 h1 hb))
        (xMemSubmoduleDep_3 le_rfl ?_ (mulMemSubmoduleDep_4 h2 hb)) <;>
        rw [hcard] <;> linarith
    · rw [add_mul]
      exact add_mem hx hy

theorem prodMemSubmoduleDep_3 {ι' : Type} [Fintype ι']
    (V : ι' → Submodule K (idealMvPowerSeries K dep)) (N Z : Submodule K (idealMvPowerSeries K dep)) (g z : ι' → idealMvPowerSeries K dep)
    {c c₁ c₂ : ℝ} (hc : 0 ≤ c) (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂)
    (hV : ∀ i, V i ≤ submoduleDep p dep K 1 c₁) (hg : ∀ i, g i ∈ submoduleDep p dep K 1 c₂)
    (hZImpl : ∀ q : ι' → idealMvPowerSeries K dep, (∀ i, q i ∈ V i) → ∏ i, g i * q i ∈ Z)
    (hz : ∀ i, z i ∈ (V i ⊔ N) * submoduleDep p dep K 1 c) (hz₁ : ∀ i, z i ∈ submoduleDep p dep K 1 c₁) :
    ∏ i, g i * z i ∈ (Z ⊔ N) * submoduleDep p dep K 1 (Fintype.card ι' * (c + c₁ + c₂)) := by
  have h := submoduleDepMembership_12 V N Z g hc hc₁ hc₂ hV hg hZImpl Finset.univ z hz₁
    (fun i _ => hz i) (fun i hi => absurd (Finset.mem_univ i) hi)
  rw [Finset.card_univ] at h
  exact xMemSubmoduleDep_3 le_rfl (le_of_eq (by ring)) h

end submoduleInProof_82

section depInProof_164
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p]

theorem denGrpOver {α β : Type} (m : ℕ) (den : MvPolynomial α (WittVector p K)) :
    aevalIdentityInl_4 p K (m + 1) (β := β) den =
      grpOver p _ K (rename Sum.inl (map (wittVector_71 K m) den)) := by
  rw [← wittVectorEqGrpOver_2 m Sum.inl den, wittVectorEqCoeff_31, aevalIdentityInl_4, mvPolynomialWittVector,
    MvPolynomial.algebraMap_eq, Nat.add_sub_cancel, coe_eval₂Hom]

omit [Fact p.Prime] [CharP K p] in
theorem grpOverInl {α β : Type} (n : ℕ) (a : α) :
    aevalIdentityInl_7 p K n (β := β) a = grpOver p _ K (X (.inl a)) := by
  rw [aevalIdentityInl_7, grpOver, aeval_X]

end depInProof_164

theorem mvPolynomialLeTotalDegree {γ R S : Type} [CommSemiring R] [CommSemiring S] (f : R →+* S)
    (P : MvPolynomial γ R) : (map f P).totalDegree ≤ P.totalDegree :=
  Finset.sup_mono (support_map_subset _ _)

end ExplicitBounds.AbcToolkit.AlgOfSizeQuotOfSizeCondition
