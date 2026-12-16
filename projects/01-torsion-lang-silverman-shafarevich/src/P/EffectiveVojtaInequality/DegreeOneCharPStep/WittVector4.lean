module
public import P.EffectiveVojtaInequality.DegreeOneCharPStep.DataAt
public import P.EffectiveVojtaInequality.DegreeOneTransfer.HkCastNonneg
public import P.AbcPolynomialMethod.Specialization.InductionLinearSupportSum

@[expose] public section

noncomputable section
namespace Arithmetic.Variants.DegreeOneTransferLemmas.PrimeCharPCondition_33
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial Arithmetic.WittVectorMethod.RationalPointInProof Arithmetic.V.DegreeOneTransfer Arithmetic.WittVectorMethod.IntegerPointTransfer

namespace PrimeCharPCondition_168

section grpOverPrimes_2
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type}

def elimInrDep_8 (m : ℕ) (l : ι) : elimInr fun _ : ι => m + 1 := ⟨(l, 0), Nat.succ_pos m⟩

theorem aevalIdentityEqSuccPos (m : ℕ) (l : ι) :
    (aevalIdentity p (fun _ : ι => m + 1) K l).coeff 0 = X (elimInrDep_8 m l) := by
  simp only [aevalIdentity, WittVector.coeff_mk, dif_pos (Nat.succ_pos m)]
  try rfl

theorem grpOverEqSuccPos (m : ℕ) (l : ι) :
    grpOver p (fun _ : ι => m + 1) K (X l) = X (elimInrDep_8 m l) ^ p ^ m := by
  rw [grpOver, aeval_X, aevalIdentityEqSuccPos, Nat.add_sub_cancel]
  try rfl

theorem depInProof_48 (m : ℕ) (τ : ι → ℝ) (l : ι) :
    ((p ^ m : ℕ) : ℝ) * (τ l * natDegreeBound p (elimInrDep_8 m l)) = τ l := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  simp only [natDegreeBound, elimInrDep_8, Nat.cast_pow, zero_add, pow_one]
  rw [pow_succ]
  field_simp

theorem grpOverMemSubmoduleDep_2 (m : ℕ) (F : MvPolynomial ι K) (τ : ι → ℝ) (t₀ : ℝ) (ht : 0 ≤ t₀)
    (hτ : ∀ l ∈ F.vars, τ l ≤ t₀) :
    grpOver p (fun _ : ι => m + 1) K F ∈ submoduleDep p _ K τ (t₀ * F.totalDegree) := by
  classical
  refine depIffSupport.2 fun b hb => ?_
  obtain ⟨a, ha, rfl⟩ := FinsuppWeightTheory.bMemMonomial
    (f := fun l => (elimInrDep_8 m l)) (e := fun _ => p ^ m)
    (fun l => grpOverEqSuccPos m l) hb
  have hw : asIdealEqP p τ (FinsuppWeightTheory.up (fun l => (elimInrDep_8 m l))
      (fun _ => p ^ m) a) = Finsupp.weight τ a :=
    FinsuppWeightTheory.finsuppIdentity_9 (fun l => depInProof_48 m τ l) a
  have hle : ∑ l ∈ a.support, (a l : ℝ) ≤ F.totalDegree := by
    have := le_totalDegree ha
    rw [Finsupp.sum] at this
    exact_mod_cast this
  rw [hw, Finsupp.weight_apply, Finsupp.sum]
  calc ∑ l ∈ a.support, a l • τ l ≤ ∑ l ∈ a.support, (a l : ℝ) * t₀ :=
        Finset.sum_le_sum fun l hl => by
          rw [nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_left (hτ l ((mem_vars l).2 ⟨a, ha, hl⟩)) (Nat.cast_nonneg _)
    _ = t₀ * ∑ l ∈ a.support, (a l : ℝ) := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
    _ ≤ t₀ * F.totalDegree := mul_le_mul_of_nonneg_left hle ht
end grpOverPrimes_2

section frobenius
variable {p : ℕ} [Fact p.Prime]

def wittVector_25 (R : Type) [CommRing R] [ExpChar R p] (m : ℕ) : WittVector p R →+* R :=
  (iterateFrobenius R p m).comp WittVector.constantCoeff

theorem wittVectorEqCoeff_3 (R : Type) [CommRing R] [ExpChar R p] (m : ℕ) (w : WittVector p R) :
    wittVector_25 R m w = w.coeff 0 ^ p ^ m := rfl

variable {K : Type} [Field K] [CharP K p]

theorem wittVectorEqGrpOver {ι γ : Type} (m : ℕ) (y : γ → ι) (P : MvPolynomial γ (WittVector p K)) :
    wittVector_25 (idealMvPowerSeries K fun _ : ι => m + 1) m
        (eval₂ (WittVector.map C) (fun l => aevalIdentity p (fun _ : ι => m + 1) K (y l)) P) =
      grpOver p (fun _ : ι => m + 1) K (rename y (map (wittVector_25 K m) P)) := by
  have h : (wittVector_25 (idealMvPowerSeries K fun _ : ι => m + 1) m).comp
        (eval₂Hom (WittVector.map C) fun l => aevalIdentity p (fun _ : ι => m + 1) K (y l)) =
      (grpOver p (fun _ : ι => m + 1) K).toRingHom.comp ((rename y).toRingHom.comp (map (wittVector_25 K m))) := by
    refine MvPolynomial.ringHom_ext (fun w => ?_) (fun l => ?_)
    · simp only [RingHom.coe_comp, Function.comp_apply, eval₂Hom_C, wittVectorEqCoeff_3, WittVector.map_coeff, map_C,
        AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, rename_C, grpOver, aeval_C, MvPolynomial.algebraMap_eq, map_pow]
    · simp only [RingHom.coe_comp, Function.comp_apply, eval₂Hom_X', wittVectorEqCoeff_3, map_X,
        AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, rename_X, grpOver, aeval_X, Nat.add_sub_cancel]
  exact RingHom.congr_fun h P

theorem denGrpOver {α β : Type} (m : ℕ) (den : MvPolynomial α (WittVector p K)) :
    aevalIdentityInl p K (m + 1) (β := β) den = grpOver p _ K (rename Sum.inl (map (wittVector_25 K m) den)) := by
  rw [← wittVectorEqGrpOver m Sum.inl den, wittVectorEqCoeff_3, aevalIdentityInl, mvPolynomialWittVector, MvPolynomial.algebraMap_eq, Nat.add_sub_cancel,
    coe_eval₂Hom]

theorem grpOverInl {α β : Type} (n : ℕ) (a : α) : aevalIdentityInl_2 p K n (β := β) a = grpOver p _ K (X (.inl a)) := by
  rw [aevalIdentityInl_2, grpOver, aeval_X]

theorem mvPolynomialLeTotalDegree {γ R S : Type} [CommSemiring R] [CommSemiring S] (f : R →+* S) (P : MvPolynomial γ R) :
    (map f P).totalDegree ≤ P.totalDegree := by
  unfold MvPolynomial.totalDegree
  exact Finset.sup_mono (support_map_subset _ _)

theorem depMembership_4 {ι : Type} (m : ℕ) (τ : ι → ℝ) (l : ι) (hl : 0 ≤ τ l) :
    grpOver p (fun _ : ι => m + 1) K (X l) ∈ submoduleDep p _ K τ (τ l) := by
  have h := grpOverMemSubmoduleDep_2 (p := p) (K := K) m (X l) τ (τ l) hl (fun l' hl' => by
    rw [vars_X, Finset.mem_singleton] at hl'
    rw [hl'])
  rwa [totalDegree_X, Nat.cast_one, mul_one] at h
end frobenius


section submoduleInProof_82
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type} {dep : ι → ℕ}

theorem prodMemDep {ι' : Type} {ω : ι → ℝ} (S : Finset ι') (f : ι' → idealMvPowerSeries K dep) (b : ι' → ℝ)
    (h : ∀ i ∈ S, f i ∈ submoduleDep p dep K ω (b i)) : ∏ i ∈ S, f i ∈ submoduleDep p dep K ω (∑ i ∈ S, b i) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.sum_empty]
    exact depMembership_2 le_rfl
  | insert j S hj ih =>
    rw [Finset.prod_insert hj, Finset.sum_insert hj]
    exact mulMemDep (h j (Finset.mem_insert_self j S)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem powMemDep_3 {M : Submodule K (idealMvPowerSeries K dep)} {x y : idealMvPowerSeries K dep} {c : ℝ} (hc : 0 ≤ c) (hx : x ∈ submoduleDep p dep K 1 c)
    (hy : y ∈ submoduleDep p dep K 1 c) (hxy : x - y ∈ M) (E : ℕ) : x ^ E - y ^ E ∈ M * submoduleDep p dep K 1 (2 * E * c) := by
  have hs : ∑ i ∈ Finset.range E, x ^ i * y ^ (E - 1 - i) ∈ submoduleDep p dep K 1 (2 * E * c) := by
    refine Submodule.sum_mem _ fun i hi => ?_
    have hi' : i ≤ E := (Finset.mem_range.1 hi).le
    refine depBound_5 ?_ (mulMemDep (powMemDep hx i) (powMemDep hy (E - 1 - i)))
    have h1 : (i : ℝ) * c ≤ E * c := mul_le_mul_of_nonneg_right (Nat.cast_le.2 hi') hc
    have h2 : ((E - 1 - i : ℕ) : ℝ) * c ≤ E * c := mul_le_mul_of_nonneg_right (Nat.cast_le.2 (by omega)) hc
    linarith
  rw [← (Commute.all x y).geom_sum₂_mul E, Submodule.mul_comm]
  exact Submodule.mul_mem_mul hs hxy

theorem updateIdentity_17 {ι' : Type} [Fintype ι'] [DecidableEq ι'] (g z : ι' → idealMvPowerSeries K dep) (j : ι') (y : idealMvPowerSeries K dep) :
    ∏ i, g i * Function.update z j y i = y * ∏ i, g i * Function.update z j 1 i := by
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j), ← Finset.mul_prod_erase _ _ (Finset.mem_univ j),
    Function.update_self, Function.update_self]
  have hrestImpl : ∀ w, ∏ i ∈ Finset.univ.erase j, g i * Function.update z j w i =
      ∏ i ∈ Finset.univ.erase j, g i * z i :=
    fun w => Finset.prod_congr rfl fun i hi => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
  rw [hrestImpl, hrestImpl]
  ring

theorem submoduleDepMembership_12 {ι' : Type} [Fintype ι'] [DecidableEq ι'] (V : ι' → Submodule K (idealMvPowerSeries K dep))
    (N Z : Submodule K (idealMvPowerSeries K dep)) (g : ι' → idealMvPowerSeries K dep) {c c₁ c₂ : ℝ} (hc : 0 ≤ c) (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂)
    (hV : ∀ i, V i ≤ submoduleDep p dep K 1 c₁) (hg : ∀ i, g i ∈ submoduleDep p dep K 1 c₂)
    (hZImpl : ∀ q : ι' → idealMvPowerSeries K dep, (∀ i, q i ∈ V i) → ∏ i, g i * q i ∈ Z) (S : Finset ι') :
    ∀ z : ι' → idealMvPowerSeries K dep, (∀ i, z i ∈ submoduleDep p dep K 1 c₁) → (∀ i ∈ S, z i ∈ (V i ⊔ N) * submoduleDep p dep K 1 c) →
      (∀ i ∉ S, z i ∈ V i) →
      ∏ i, g i * z i ∈ (Z ⊔ N) * submoduleDep p dep K 1 (S.card * c + Fintype.card ι' * (c₁ + c₂)) := by
  have hA : (0 : ℝ) ≤ Fintype.card ι' * (c₁ + c₂) := mul_nonneg (Nat.cast_nonneg _) (by linarith)
  induction S using Finset.induction_on with
  | empty =>
    intro z _ _ hz
    refine xMemDep_2 (by simpa using hA) (Submodule.mem_sup_left (hZImpl z fun i => hz i ?_))
    exact Finset.notMem_empty i
  | insert j S hj ih =>
    intro z hz₁ hCoeffMemS hzV
    have hφ : ∏ i, g i * Function.update z j 1 i ∈ submoduleDep p dep K 1 (Fintype.card ι' * (c₁ + c₂)) := by
      have := prodMemDep Finset.univ (fun i => g i * Function.update z j 1 i) (fun _ => c₂ + c₁) fun i _ => by
        refine mulMemDep (hg i) ?_
        by_cases hij : i = j
        · subst hij
          rw [Function.update_self]
          exact depMembership_2 hc₁
        · rw [Function.update_of_ne hij]
          exact hz₁ i
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at this
      rwa [add_comm c₂] at this
    have hcard : ((insert j S).card : ℝ) = S.card + 1 := by
      rw [Finset.card_insert_of_notMem hj]
      push_cast
      ring
    have hS0 : (0 : ℝ) ≤ S.card * c := mul_nonneg (Nat.cast_nonneg _) hc
    have key : z j * ∏ i, g i * Function.update z j 1 i ∈
        (Z ⊔ N) * submoduleDep p dep K 1 ((insert j S).card * c + Fintype.card ι' * (c₁ + c₂)) := by
      refine Submodule.mul_induction_on (C := fun y => y * ∏ i, g i * Function.update z j 1 i ∈
          (Z ⊔ N) * submoduleDep p dep K 1 ((insert j S).card * c + Fintype.card ι' * (c₁ + c₂)))
        (hCoeffMemS j (Finset.mem_insert_self j S)) (fun v hvImpl b hb => ?_) (fun x y hx hy => ?_)
      · obtain ⟨v₁, hv₁, n₁, hn₁, rfl⟩ := Submodule.mem_sup.1 hvImpl
        have e : (v₁ + n₁) * b * ∏ i, g i * Function.update z j 1 i =
            (v₁ * ∏ i, g i * Function.update z j 1 i) * b + (n₁ * ∏ i, g i * Function.update z j 1 i) * b := by
          ring
        rw [e]
        refine add_mem ?_ ?_
        · have h1 : v₁ * ∏ i, g i * Function.update z j 1 i ∈
              (Z ⊔ N) * submoduleDep p dep K 1 (S.card * c + Fintype.card ι' * (c₁ + c₂)) := by
            rw [← updateIdentity_17]
            refine ih (Function.update z j v₁) (fun i => ?_) (fun i hi => ?_) (fun i hi => ?_)
            · by_cases hij : i = j
              · subst hij
                rw [Function.update_self]
                exact hV i hv₁
              · rw [Function.update_of_ne hij]
                exact hz₁ i
            · have hij : i ≠ j := fun h => hj (h ▸ hi)
              rw [Function.update_of_ne hij]
              exact hCoeffMemS i (Finset.mem_insert_of_mem hi)
            · by_cases hij : i = j
              · subst hij
                rw [Function.update_self]
                exact hv₁
              · rw [Function.update_of_ne hij]
                exact hzV i fun h => hi ((Finset.mem_insert.1 h).resolve_left hij)
          refine xMemDep le_rfl ?_ (mulMemDep_2 h1 hb)
          rw [hcard]
          linarith
        · have h2 : n₁ * ∏ i, g i * Function.update z j 1 i ∈
              (Z ⊔ N) * submoduleDep p dep K 1 (Fintype.card ι' * (c₁ + c₂)) :=
            xMemDep le_sup_right le_rfl (Submodule.mul_mem_mul hn₁ hφ)
          refine xMemDep le_rfl ?_ (mulMemDep_2 h2 hb)
          rw [hcard]
          linarith
      · rw [add_mul]
        exact add_mem hx hy
    have e : ∏ i, g i * z i = z j * ∏ i, g i * Function.update z j 1 i := by
      rw [← updateIdentity_17, Function.update_eq_self]
    rw [e]
    exact key

theorem prodMemSubmoduleDep_3 {ι' : Type} [Fintype ι'] [DecidableEq ι'] (V : ι' → Submodule K (idealMvPowerSeries K dep))
    (N Z : Submodule K (idealMvPowerSeries K dep)) (g z : ι' → idealMvPowerSeries K dep) {c c₁ c₂ : ℝ} (hc : 0 ≤ c) (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂)
    (hV : ∀ i, V i ≤ submoduleDep p dep K 1 c₁) (hg : ∀ i, g i ∈ submoduleDep p dep K 1 c₂)
    (hZImpl : ∀ q : ι' → idealMvPowerSeries K dep, (∀ i, q i ∈ V i) → ∏ i, g i * q i ∈ Z)
    (hz : ∀ i, z i ∈ (V i ⊔ N) * submoduleDep p dep K 1 c) (hz₁ : ∀ i, z i ∈ submoduleDep p dep K 1 c₁) :
    ∏ i, g i * z i ∈ (Z ⊔ N) * submoduleDep p dep K 1 (Fintype.card ι' * (c + c₁ + c₂)) := by
  have h := submoduleDepMembership_12 V N Z g hc hc₁ hc₂ hV hg hZImpl Finset.univ z hz₁ (fun i _ => hz i)
    (fun i hi => absurd (Finset.mem_univ i) hi)
  rw [Finset.card_univ] at h
  refine xMemDep le_rfl (le_of_eq ?_) h
  ring
end submoduleInProof_82


end PrimeCharPCondition_168

open PrimeCharPCondition_168 in
theorem hkDen_3 : ArithmeticVariantsCondition_81 := by
  intro hGGIndepHspanHsize grpOverPrimes_2 d N n k a a' κ E hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  refine ⟨d * (2 * E * (N + 1) + a + 2 * E + 2 * k + 1 + E * N + a' * κ) + k + 1, fun k' hk' p _ K α β σ μ _ _ _ _ _ _
    den num e u mon τ γ' t γ G hden hτ hkill hValueNonneg_24 => ?_⟩
  have hc : ((d * (2 * E * (N + 1) + a + 2 * E + 2 * k + 1 + E * N + a' * κ) + k + 1 : ℕ) : ℝ) ≤ k' :=
    Nat.cast_le.2 hk'
  push_cast at hc
  have hd0Impl : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hE0 : (0 : ℝ) ≤ E := Nat.cast_nonneg E
  have inlInr : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hk0Impl : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have ha0 : (0 : ℝ) ≤ a := Nat.cast_nonneg a
  have primesInProof_23 : (0 : ℝ) ≤ E * N := by positivity
  have hAddIdentity_456 : (0 : ℝ) ≤ 2 * E * (N + 1) := by positivity
  have hMulLeMulOfNonnegLeftIdentity_19 : (0 : ℝ) ≤ a' * κ := by positivity
  have hbound : ∀ x : ℝ, x ≤ 2 * E * (N + 1) + a + 2 * E + 2 * k + 1 + E * N + a' * κ →
      (d : ℝ) * x ≤ d * (2 * E * (N + 1) + a + 2 * E + 2 * k + 1 + E * N + a' * κ) + k + 1 := fun x hx => by
    nlinarith [mul_le_mul_of_nonneg_left hx hd0Impl]
  have hk1Impl : 1 ≤ k' := le_trans (Nat.le_add_left 1 _) hk'
  have hkkImpl : k ≤ k' := le_trans (by omega) hk'
  have hb := grpOverPrimes_2 p K α β σ μ (m + 1) d k' a E den num e u mon (Nat.succ_pos m) hk1Impl
  have pf := fun i : Fin d => (hGGIndepHspanHsize p K (m + 1)).2.2.2.1 (fun l : α ⊕ β => ((.inl l : ArithmeticCarrier_2 α β μ), i))
    fun x y hxy => Sum.inl_injective (Prod.ext_iff.1 hxy).1
  choose 𝒳 hBoundedDegreeIdentity hArithmeticCarrier hLocIdentity_16 h listHeightLog hhom hkill_5 using hkill
  have hSubmoduleMembership_5 : ∀ i : Fin d, ∀ x ∈ submoduleInProof_15 p K (m + 1) k (rel p K (m + 1) (den i) (num i)) * submoduleDep p _ K 1 k,
      pull p K (m + 1) (fun l : α ⊕ β => ((.inl l : ArithmeticCarrier_2 α β μ), i)) x ∈
        submoduleInProof_15 p K (m + 1) k' (evalWittVector_6 p K (m + 1) den num e u a E mon) * submoduleDep p _ K 1 k := by
    intro i x hx
    have h1 := Submodule.mem_map_of_mem
      (f := (pull p K (m + 1) (fun l : α ⊕ β => ((.inl l : ArithmeticCarrier_2 α β μ), i))).toLinearMap) hx
    rw [Submodule.map_mul] at h1
    have hdl : (submoduleDep p _ K 1 k).map
        (pull p K (m + 1) (fun l : α ⊕ β => ((.inl l : ArithmeticCarrier_2 α β μ), i))).toLinearMap ≤ submoduleDep p _ K 1 k := by
      rintro _ ⟨y, hy, rfl⟩
      exact (pf i).1 1 k y hy
    exact Submodule.mul_le.2 (fun _ ha _ hb' => Submodule.mul_mem_mul ((hb i).2.2.2 k hkkImpl ha) (hdl hb')) h1
  have hmapS : ∀ i : Fin d, ∀ x ∈ (𝒳 i ⊔ submoduleInProof_15 p K (m + 1) k (rel p K (m + 1) (den i) (num i))) * submoduleDep p _ K 1 k,
      pull p K (m + 1) (fun l : α ⊕ β => ((.inl l : ArithmeticCarrier_2 α β μ), i)) x ∈
        ((𝒳 i).map (pull p K (m + 1) (fun l : α ⊕ β => ((.inl l : ArithmeticCarrier_2 α β μ), i))).toLinearMap ⊔
          submoduleInProof_15 p K (m + 1) k' (evalWittVector_6 p K (m + 1) den num e u a E mon)) * submoduleDep p _ K 1 k := by
    intro i x hx
    have h1 := Submodule.mem_map_of_mem
      (f := (pull p K (m + 1) (fun l : α ⊕ β => ((.inl l : ArithmeticCarrier_2 α β μ), i))).toLinearMap) hx
    rw [Submodule.map_mul, Submodule.map_sup] at h1
    have hdl : (submoduleDep p _ K 1 k).map
        (pull p K (m + 1) (fun l : α ⊕ β => ((.inl l : ArithmeticCarrier_2 α β μ), i))).toLinearMap ≤ submoduleDep p _ K 1 k := by
      rintro _ ⟨y, hy, rfl⟩
      exact (pf i).1 1 k y hy
    exact Submodule.mul_le.2 (fun _ ha _ hb' => Submodule.mul_mem_mul (sup_le_sup le_rfl ((hb i).2.2.2 k hkkImpl) ha) (hdl hb')) h1
  have hDenIdentity_12 : ∀ i : Fin d, evalWittVector_5 (β := β) (μ := μ) p K (m + 1) den i =
      grpOver p _ K (rename (fun l => ((.inl (.inl l) : ArithmeticCarrier_2 α β μ), i)) (map (wittVector_25 K m) (den i))) := by
    intro i
    rw [← wittVectorEqGrpOver, evalWittVector_5, Nat.add_sub_cancel]
    rfl
  have hPullGtInl_2 : ∀ i : Fin d, pull p K (m + 1) (fun l : α ⊕ β => ((.inl l : ArithmeticCarrier_2 α β μ), i))
      (aevalIdentityInl p K (m + 1) (β := β) (den i)) = evalWittVector_5 (β := β) (μ := μ) p K (m + 1) den i := by
    intro i
    rw [denGrpOver, (pf i).2.2.2.1, rename_rename, hDenIdentity_12]
    rfl
  have hPullGtInl : ∀ i : Fin d, pull p K (m + 1) (fun l : α ⊕ β => ((.inl l : ArithmeticCarrier_2 α β μ), i))
      (aevalIdentityInl_2 p K (m + 1) (β := β) u) = grpOver p _ K (X ((.inl (.inl u) : ArithmeticCarrier_2 α β μ), i)) := by
    intro i
    rw [grpOverInl, (pf i).2.2.2.1, rename_X]
  have mulIdentity_827 : ∀ i : Fin d, pull p K (m + 1) (fun l : α ⊕ β => ((.inl l : ArithmeticCarrier_2 α β μ), i))
      (grpOver p _ K (rename (fun s => Sum.inl (e s)) (h i))) = grpOverRename (β := β) (μ := μ) p K (m + 1) e (h i) i := by
    intro i
    rw [(pf i).2.2.2.1, rename_rename]
    rfl
  have hGrpOverMembership_2 : ∀ l : ArithmeticCarrier_2 α β μ × Fin d, grpOver p (fun _ : ArithmeticCarrier_2 α β μ × Fin d => m + 1) K (X l) ∈
      submoduleDep p _ K 1 1 := fun l => depMembership_4 m 1 l zero_le_one
  have hδ : ∀ i : Fin d, evalWittVector_5 (β := β) (μ := μ) p K (m + 1) den i ∈ submoduleDep p _ K 1 N := by
    intro i
    rw [hDenIdentity_12]
    refine depBound_5 ?_ (grpOverMemSubmoduleDep_2 m _ 1 1 zero_le_one fun _ _ => le_rfl)
    rw [one_mul]
    exact_mod_cast (totalDegree_rename_le _ _).trans ((mvPolynomialLeTotalDegree _ _).trans (hden i))
  have hf : ∀ i : Fin d, grpOverRename (β := β) (μ := μ) p K (m + 1) e (h i) i ∈ submoduleDep p _ K 1 κ := by
    intro i
    refine depBound_5 ?_ (grpOverMemSubmoduleDep_2 m _ 1 1 zero_le_one fun _ _ => le_rfl)
    rw [one_mul]
    exact_mod_cast (totalDegree_rename_le _ _).trans ((hhom i).totalDegree_le)
  have hcong : ∀ (i : Fin d), ∀ q ∈ (𝒳 i).map
      (pull p K (m + 1) (fun l : α ⊕ β => ((.inl l : ArithmeticCarrier_2 α β μ), i))).toLinearMap,
      grpOverInr (β := β) (μ := μ) p K (m + 1) 1 i ^ E * q ∈
        (Submodule.span K {grpOverInr (β := β) (μ := μ) p K (m + 1) 2 i} ⊔
          submoduleInProof_15 p K (m + 1) k' (evalWittVector_6 p K (m + 1) den num e u a E mon)) *
          submoduleDep p _ K 1 (2 * E * (N + 1) + a + E + k : ℝ) := by
    intro i q hq
    obtain ⟨Q, hQ, rfl⟩ := Submodule.mem_map.1 hq
    obtain ⟨B, hB, hQLeB⟩ := hLocIdentity_16 i Q hQ
    have hDep_2 := hSubmoduleMembership_5 i _ hQLeB
    rw [map_mul, map_pow, map_sub, map_mul, map_pow, hPullGtInl_2, hPullGtInl] at hDep_2
    have hq' := (pf i).1 1 k Q (hBoundedDegreeIdentity i hQ)
    have hB' := (pf i).1 1 k B hB
    have hg : grpOverInr (β := β) (μ := μ) p K (m + 1) 1 i ∈ submoduleDep p _ K 1 (N + 1 : ℝ) :=
      depBound_5 (by linarith) (hGrpOverMembership_2 _)
    have hMinLeRightIdentity_3 : grpOverInr (β := β) (μ := μ) p K (m + 1) 0 i * evalWittVector_5 (β := β) (μ := μ) p K (m + 1) den i ∈
        submoduleDep p _ K 1 (N + 1 : ℝ) := depBound_5 (le_of_eq (by ring)) (mulMemDep (hGrpOverMembership_2 _) (hδ i))
    have h1 := powMemDep_3 (by linarith) hg hMinLeRightIdentity_3 (hb i).1 E
    have hU := (hb i).2.1
    have e1 : grpOverInr (β := β) (μ := μ) p K (m + 1) 1 i ^ E *
          pull p K (m + 1) (fun l : α ⊕ β => ((.inl l : ArithmeticCarrier_2 α β μ), i)) Q =
        grpOverInr (β := β) (μ := μ) p K (m + 1) 2 i *
            pull p K (m + 1) (fun l : α ⊕ β => ((.inl l : ArithmeticCarrier_2 α β μ), i)) B +
          ((grpOverInr (β := β) (μ := μ) p K (m + 1) 1 i ^ E -
              (grpOverInr (β := β) (μ := μ) p K (m + 1) 0 i * evalWittVector_5 (β := β) (μ := μ) p K (m + 1) den i) ^ E) *
              pull p K (m + 1) (fun l : α ⊕ β => ((.inl l : ArithmeticCarrier_2 α β μ), i)) Q +
            evalWittVector_5 (β := β) (μ := μ) p K (m + 1) den i ^ E *
                (pull p K (m + 1) (fun l : α ⊕ β => ((.inl l : ArithmeticCarrier_2 α β μ), i)) Q -
                  grpOver p _ K (X ((.inl (.inl u) : ArithmeticCarrier_2 α β μ), i)) ^ a *
                    pull p K (m + 1) (fun l : α ⊕ β => ((.inl l : ArithmeticCarrier_2 α β μ), i)) B) *
              grpOverInr (β := β) (μ := μ) p K (m + 1) 0 i ^ E +
            -(grpOverInr (β := β) (μ := μ) p K (m + 1) 1 i ^ E -
                (grpOverInr (β := β) (μ := μ) p K (m + 1) 0 i * evalWittVector_5 (β := β) (μ := μ) p K (m + 1) den i) ^ E) *
              (grpOver p _ K (X ((.inl (.inl u) : ArithmeticCarrier_2 α β μ), i)) ^ a *
                pull p K (m + 1) (fun l : α ⊕ β => ((.inl l : ArithmeticCarrier_2 α β μ), i)) B) +
            -(grpOverInr (β := β) (μ := μ) p K (m + 1) 2 i -
                grpOver p _ K (X ((.inl (.inl u) : ArithmeticCarrier_2 α β μ), i)) ^ a *
                  grpOverInr (β := β) (μ := μ) p K (m + 1) 1 i ^ E) *
              pull p K (m + 1) (fun l : α ⊕ β => ((.inl l : ArithmeticCarrier_2 α β μ), i)) B) := by
      ring
    rw [AlgHom.toLinearMap_apply, e1]
    refine add_mem (xMemDep le_sup_left (by linarith)
      (Submodule.mul_mem_mul (Submodule.mem_span_singleton_self _) hB')) (xMemDep le_sup_right le_rfl ?_)
    refine add_mem (add_mem (add_mem ?_ ?_) ?_) ?_
    · exact xMemDep le_rfl (by linarith) (mulMemDep_2 h1 hq')
    · exact xMemDep le_rfl (by linarith) (mulMemDep_2 hDep_2 (powMemDep (hGrpOverMembership_2 _) E))
    · exact xMemDep le_rfl (by linarith)
        (mulMemDep_2 (neg_mem h1) (mulMemDep (powMemDep (hGrpOverMembership_2 _) a) hB'))
    · exact xMemDep le_rfl (by linarith)
        (mulMemDep_2 (xMemDep_2 le_rfl (neg_mem hU)) hB')
  have hZImpl : ∀ q : Fin d → MatrixCoeffCarrier K (m + 1) (ArithmeticCarrier_2 α β μ × Fin d), (∀ i, q i ∈ (𝒳 i).map
      (pull p K (m + 1) (fun l : α ⊕ β => ((.inl l : ArithmeticCarrier_2 α β μ), i))).toLinearMap) →
      ∏ i, grpOverInr (β := β) (μ := μ) p K (m + 1) 1 i ^ E * q i ∈
        dataAt p K (m + 1) k' den num e u a E mon τ γ G 1 := by
    intro q hq
    have hEquivIdentity_2 : ∀ i, q i ∈ submoduleDep p _ K 1 k := fun i => by
      obtain ⟨Q, hQ, hQq⟩ := Submodule.mem_map.1 (hq i)
      rw [← hQq]
      exact (pf i).1 1 k Q (hBoundedDegreeIdentity i hQ)
    have hAevalEqMapSub : ∀ i, q i ∈ submoduleDep p _ K (fun l : ArithmeticCarrier_2 α β μ × Fin d => τ l.1) γ' := fun i => by
      obtain ⟨Q, hQ, hQq⟩ := Submodule.mem_map.1 (hq i)
      rw [← hQq]
      exact (pf i).1 _ γ' Q (hArithmeticCarrier i hQ)
    have h1 : ∏ i, grpOverInr (β := β) (μ := μ) p K (m + 1) 1 i ^ E * q i ∈ submoduleDep p _ K 1 k' := by
      have := prodMemDep Finset.univ (fun i => grpOverInr (β := β) (μ := μ) p K (m + 1) 1 i ^ E * q i)
        (fun _ => (E * 1 + k : ℝ)) fun i _ => mulMemDep (powMemDep (hGrpOverMembership_2 _) E) (hEquivIdentity_2 i)
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
      exact depBound_5 (by linarith [hbound (E * 1 + k) (by linarith)]) this
    have h2 : ∏ i, grpOverInr (β := β) (μ := μ) p K (m + 1) 1 i ^ E * q i ∈
        submoduleDep p _ K (fun l : ArithmeticCarrier_2 α β μ × Fin d => τ l.1) (γ 0) := by
      have := prodMemDep Finset.univ (fun i => grpOverInr (β := β) (μ := μ) p K (m + 1) 1 i ^ E * q i)
        (fun _ => (E * τ (.inr (.inl 1)) + γ' : ℝ)) fun i _ => mulMemDep (powMemDep (depMembership_4 m
          (fun l : ArithmeticCarrier_2 α β μ × Fin d => τ l.1) ((.inr (.inl 1) : ArithmeticCarrier_2 α β μ), i) (hτ _).1) E) (hAevalEqMapSub i)
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
      refine depBound_5 ?_ this
      linarith [hValueNonneg_24, show (d : ℝ) * (E * τ (.inr (.inl 1)) + γ') = d * (γ' + E * τ (.inr (.inl 1))) by ring]
    have hZ' : ∀ q' : Fin d → MatrixCoeffCarrier K (m + 1) (ArithmeticCarrier_2 α β μ × Fin d),
        (∀ i, q' i ∈ Submodule.span K {grpOverInr (β := β) (μ := μ) p K (m + 1) 2 i}) →
        ∏ i, (fun _ => (1 : MatrixCoeffCarrier K (m + 1) (ArithmeticCarrier_2 α β μ × Fin d))) i * q' i ∈
          Submodule.span K {∏ i, grpOverInr (β := β) (μ := μ) p K (m + 1) 2 i} := by
      intro q' hq'
      choose c hc' using fun i => Submodule.mem_span_singleton.1 (hq' i)
      refine Submodule.mem_span_singleton.2 ⟨∏ i, c i, ?_⟩
      simp only [one_mul, ← hc', smul_eq_C_mul, Finset.prod_mul_distrib, map_prod]
    have h3 := prodMemSubmoduleDep_3 (fun i => Submodule.span K {grpOverInr (β := β) (μ := μ) p K (m + 1) 2 i})
      (submoduleInProof_15 p K (m + 1) k' (evalWittVector_6 p K (m + 1) den num e u a E mon))
      (Submodule.span K {∏ i, grpOverInr (β := β) (μ := μ) p K (m + 1) 2 i}) (fun _ => 1)
      (fun i => grpOverInr (β := β) (μ := μ) p K (m + 1) 1 i ^ E * q i)
      (c := 2 * E * (N + 1) + a + E + k) (c₁ := E + k + 1) (c₂ := 0) (by linarith) (by linarith) le_rfl
      (fun i => (Submodule.span_singleton_le_iff_mem _ _).2 (depBound_5 (by linarith) (hGrpOverMembership_2 _)))
      (fun _ => depMembership_2 le_rfl) hZ' (fun i => hcong i (q i) (hq i))
      (fun i => depBound_5 (by linarith) (mulMemDep (powMemDep (hGrpOverMembership_2 _) E) (hEquivIdentity_2 i)))
    simp only [one_mul, Fintype.card_fin] at h3
    refine Submodule.mem_sup_right (Submodule.mem_inf.2 ⟨Submodule.mem_inf.2 ⟨h1, h2⟩,
      (Submodule.mem_iInf _).2 fun _ => ?_⟩)
    simp only [surjectiveIffValuation, ite_true, pow_one]
    exact xMemDep le_sup_left
      (by linarith [hbound (2 * E * (N + 1) + a + E + k + (E + k + 1) + 0) (by linarith)]) h3
  have xRepInProof_6 := prodMemSubmoduleDep_3
    (fun i => (𝒳 i).map (pull p K (m + 1) (fun l : α ⊕ β => ((.inl l : ArithmeticCarrier_2 α β μ), i))).toLinearMap)
    (submoduleInProof_15 p K (m + 1) k' (evalWittVector_6 p K (m + 1) den num e u a E mon))
    (dataAt p K (m + 1) k' den num e u a E mon τ γ G 1)
    (fun i => grpOverInr (β := β) (μ := μ) p K (m + 1) 1 i ^ E)
    (fun i => evalWittVector_5 (β := β) (μ := μ) p K (m + 1) den i ^ E *
      grpOverRename (β := β) (μ := μ) p K (m + 1) e (h i) i ^ a')
    (c := k) (c₁ := E * N + a' * κ + k) (c₂ := E) hk0Impl (by positivity) hE0
    (fun i => by
      rintro _ ⟨Q, hQ, rfl⟩
      exact depBound_5 (by linarith) ((pf i).1 1 k Q (hBoundedDegreeIdentity i hQ)))
    (fun i => depBound_5 (le_of_eq (mul_one _)) (powMemDep (hGrpOverMembership_2 _) E)) hZImpl
    (fun i => by
      have := hmapS i _ (hkill_5 i)
      rwa [map_mul, map_pow, map_pow, hPullGtInl_2, mulIdentity_827] at this)
    (fun i => depBound_5 (by linarith) (mulMemDep (powMemDep (hδ i) E) (powMemDep (hf i) a')))
  refine ⟨h, fun i => ⟨listHeightLog i, hhom i⟩, ?_⟩
  have heq : denInProof_3 (β := β) (μ := μ) p K (m + 1) den E *
      ∏ i, grpOverRename (β := β) (μ := μ) p K (m + 1) e (h i) i ^ a' =
      ∏ i, grpOverInr (β := β) (μ := μ) p K (m + 1) 1 i ^ E * (evalWittVector_5 (β := β) (μ := μ) p K (m + 1) den i ^ E *
        grpOverRename (β := β) (μ := μ) p K (m + 1) e (h i) i ^ a') := by
    rw [denInProof_3, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => by ring
  rw [heq]
  rw [Fintype.card_fin] at xRepInProof_6
  refine xMemDep le_rfl ?_ xRepInProof_6
  push_cast
  linarith [hbound (k + (E * N + a' * κ + k) + E) (by linarith)]

end Arithmetic.Variants.DegreeOneTransferLemmas.PrimeCharPCondition_33
