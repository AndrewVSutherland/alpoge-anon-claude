module
public import P.EffectiveVojtaInequality.DegreeOneTransfer.Specialize
public import P.EffectiveVojtaInequality.DegreeOneTransfer.HkCastNonneg
public import P.AbcPolynomialMethod.Specialization.InductionLinearSupportSum
public import P.AbcPolynomialMethod.WittCoordinatePolynomials.PderivEqZero

@[expose] public section

open scoped BigOperators
noncomputable section
namespace Arithmetic.V.DegreeOneTransfer.RelMemVarsTheory
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial Arithmetic.WittVectorMethod.RationalPointInProof Arithmetic.WittVectorMethod.IntegerPointTransfer

section grpOverPrimes_2
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type}

def elimInr_16 (m : ℕ) (l : ι) : elimInr fun _ : ι => m + 1 := ⟨(l, 0), Nat.succ_pos m⟩

theorem aevalIdentityEqSuccPos (m : ℕ) (l : ι) :
    (aevalIdentity p (fun _ : ι => m + 1) K l).coeff 0 = X (elimInr_16 m l) := by
  simp only [aevalIdentity, WittVector.coeff_mk, dif_pos (Nat.succ_pos m)]
  rfl

theorem grpOverEqSuccPos (m : ℕ) (l : ι) :
    grpOver p (fun _ : ι => m + 1) K (X l) = X (elimInr_16 m l) ^ p ^ m := by
  rw [grpOver, aeval_X, aevalIdentityEqSuccPos, Nat.add_sub_cancel]

theorem depInProof_48 (m : ℕ) (τ : ι → ℝ) (l : ι) :
    ((p ^ m : ℕ) : ℝ) * (τ l * natDegreeBound p (elimInr_16 m l)) = τ l := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  simp only [natDegreeBound, elimInr_16, Nat.cast_pow, zero_add, pow_one]
  rw [pow_succ]
  field_simp

theorem coeffMemAdd (m : ℕ) {κ : Type} (r : Pt p κ (idealMvPowerSeries K fun _ : ι => m + 1)) (k : ℕ) (i : κ)
    (hk : 1 ≤ k) : (r i).coeff 0 ^ p ^ m ∈ submoduleInProof_15 p K (m + 1) k r := by
  have hd : asIdealEqP p (1 : κ → ℝ)
      (Finsupp.single (elimInr_16 m i) (p ^ m)) = 1 := by
    rw [asIdealEqP, Finsupp.weight_single, nsmul_eq_mul]
    exact depInProof_48 m 1 i
  have hs : ∀ a ∈ (X (elimInr_16 m i) ^ p ^ m :
      idealMvPowerSeries K fun _ : κ => m + 1).support, a = Finsupp.single (elimInr_16 m i) (p ^ m) := by
    intro a ha
    rw [X_pow_eq_monomial] at ha
    exact Finset.mem_singleton.1 (support_monomial_subset ha)
  refine Submodule.mem_map.2 ⟨X (elimInr_16 m i) ^ p ^ m, Submodule.mem_inf.2 ⟨depIffSupport_3.2 fun a ha => ?_, depIffSupport.2 fun a ha => ?_⟩, ?_⟩
  · rw [hs a ha, hd]
  · rw [hs a ha, hd]
    exact_mod_cast hk
  · change ev K (fun _ : κ => m + 1) r (X (elimInr_16 m i) ^ p ^ m) = (r i).coeff 0 ^ p ^ m
    rw [map_pow, ev, aeval_X]
    try rfl

theorem grpOverMemSubmoduleDep_2 (m : ℕ) (F : MvPolynomial ι K) (τ : ι → ℝ) (t₀ : ℝ) (ht : 0 ≤ t₀)
    (hτ : ∀ l ∈ F.vars, τ l ≤ t₀) :
    grpOver p (fun _ : ι => m + 1) K F ∈ submoduleDep p _ K τ (t₀ * F.totalDegree) := by
  classical
  refine depIffSupport.2 fun b hb => ?_
  obtain ⟨a, ha, rfl⟩ := FinsuppWeightTheory.bMemMonomial
    (f := fun l => elimInr_16 m l) (e := fun _ => p ^ m)
    (fun l => grpOverEqSuccPos m l) hb
  have hw : asIdealEqP p τ (FinsuppWeightTheory.up (fun l => elimInr_16 m l)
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

theorem grpOverMemEval {ι κ γ : Type} (m k : ℕ) (hk : 1 ≤ k) (Rel : κ → MvPolynomial γ (WittVector p K))
    (y : κ → γ → ι) (q : κ) :
    grpOver p (fun _ : ι => m + 1) K (rename (y q) (map (wittVector_25 K m) (Rel q))) ∈
      submoduleInProof_15 p K (m + 1) k
        (fun q => eval₂ (WittVector.map C) (fun l => aevalIdentity p (fun _ : ι => m + 1) K (y q l)) (Rel q)) := by
  rw [← wittVectorEqGrpOver, wittVectorEqCoeff_3]
  exact coeffMemAdd m _ k q hk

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

section pull
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

theorem pullIdentity_23 {σ ι : Type} (n : ℕ) (e : σ → ι) (c : K) : pull p K n e (C c) = C c := by
  rw [← MvPolynomial.algebraMap_eq]
  exact (pull p K n e).commutes c

theorem wittVectorEqAevalIdentity_3 {σ ι : Type} (n : ℕ) (e : σ → ι) (l : σ) :
    WittVector.map (pull p K n e).toRingHom (aevalIdentity p (fun _ : σ => n) K l) = aevalIdentity p (fun _ : ι => n) K (e l) := by
  refine WittVector.ext fun j => ?_
  rw [WittVector.map_coeff]
  by_cases h : j < n
  · have hX : (aevalIdentity p (fun _ : σ => n) K l).coeff j = X ⟨(l, j), h⟩ := by
      simp only [aevalIdentity, WittVector.coeff_mk, h, ↓reduceDIte]
    rw [hX, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, pull]
    exact depEqCoeff _ _
  · simp only [aevalIdentity, WittVector.coeff_mk, h, ↓reduceDIte, map_zero]

theorem wittVectorEqEval {σ ι γ : Type} (n : ℕ) (e : σ → ι) (y : γ → σ) (P : MvPolynomial γ (WittVector p K)) :
    WittVector.map (pull p K n e).toRingHom
        (eval₂ (WittVector.map C) (fun l => aevalIdentity p (fun _ : σ => n) K (y l)) P) =
      eval₂ (WittVector.map C) (fun l => aevalIdentity p (fun _ : ι => n) K (e (y l))) P := by
  rw [eval₂_comp_left]
  congr 1
  · refine RingHom.ext fun w => ?_
    ext j
    simp only [RingHom.coe_comp, Function.comp_apply, WittVector.map_coeff, AlgHom.toRingHom_eq_coe,
      AlgHom.coe_toRingHom, pullIdentity_23]
  · funext l
    exact wittVectorEqAevalIdentity_3 n e (y l)
end pull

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

theorem depMembership_11 {ι' : Type} {M : Submodule K (idealMvPowerSeries K dep)} (S : Finset ι') (f g : ι' → idealMvPowerSeries K dep) {c s : ℝ}
    (hc : 0 ≤ c) (hf : ∀ i ∈ S, f i ∈ submoduleDep p dep K 1 c) (hg : ∀ i ∈ S, g i ∈ submoduleDep p dep K 1 c)
    (hfg : ∀ i ∈ S, f i - g i ∈ M * submoduleDep p dep K 1 s) :
    ∏ i ∈ S, f i - ∏ i ∈ S, g i ∈ M * submoduleDep p dep K 1 (s + S.card * c) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert j S hj ih =>
    have hf' : ∀ i ∈ S, f i ∈ submoduleDep p dep K 1 c := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hg' : ∀ i ∈ S, g i ∈ submoduleDep p dep K 1 c := fun i hi => hg i (Finset.mem_insert_of_mem hi)
    have hfg' : ∀ i ∈ S, f i - g i ∈ M * submoduleDep p dep K 1 s := fun i hi => hfg i (Finset.mem_insert_of_mem hi)
    have hgSImpl : ∏ i ∈ S, g i ∈ submoduleDep p dep K 1 (S.card * c) := by
      have := prodMemDep S g (fun _ => c) hg'
      rwa [Finset.sum_const, nsmul_eq_mul] at this
    rw [Finset.prod_insert hj, Finset.prod_insert hj, Finset.card_insert_of_notMem hj]
    have e : f j * ∏ i ∈ S, f i - g j * ∏ i ∈ S, g i =
        (∏ i ∈ S, f i - ∏ i ∈ S, g i) * f j + (f j - g j) * ∏ i ∈ S, g i := by ring
    rw [e]
    have hS0 : (0 : ℝ) ≤ S.card * c := mul_nonneg (Nat.cast_nonneg _) hc
    refine add_mem ?_ ?_
    · refine xMemDep le_rfl ?_ (mulMemDep_2 (ih hf' hg' hfg') (hf j (Finset.mem_insert_self j S)))
      push_cast
      linarith
    · refine xMemDep le_rfl ?_ (mulMemDep_2 (hfg j (Finset.mem_insert_self j S)) hgSImpl)
      push_cast
      linarith

theorem powMemDep_3 {M : Submodule K (idealMvPowerSeries K dep)} {x y : idealMvPowerSeries K dep} {c : ℝ} (hc : 0 ≤ c) (hx : x ∈ submoduleDep p dep K 1 c)
    (hy : y ∈ submoduleDep p dep K 1 c) (hxy : x - y ∈ M) (E : ℕ) : x ^ E - y ^ E ∈ M * submoduleDep p dep K 1 (2 * E * c) := by
  rw [← (Commute.all x y).geom_sum₂_mul E, mul_comm (∑ i ∈ Finset.range E, x ^ i * y ^ (E - 1 - i))]
  refine Submodule.mul_mem_mul hxy (Submodule.sum_mem _ fun i hi => ?_)
  have hi' : i ≤ E := (Finset.mem_range.1 hi).le
  refine depBound_5 ?_ (mulMemDep (powMemDep hx i) (powMemDep hy (E - 1 - i)))
  have h1 : (i : ℝ) * c ≤ E * c := mul_le_mul_of_nonneg_right (Nat.cast_le.2 hi') hc
  have h2 : ((E - 1 - i : ℕ) : ℝ) * c ≤ E * c := mul_le_mul_of_nonneg_right (Nat.cast_le.2 (by omega)) hc
  linarith

theorem submoduleBound_10 {M : Submodule K (idealMvPowerSeries K dep)} {y : idealMvPowerSeries K dep} {s t : ℝ} (hy : y ∈ M * submoduleDep p dep K 1 s) :
    Submodule.span K {y} * submoduleDep p dep K 1 t ≤ M * submoduleDep p dep K 1 (s + t) := by
  refine Submodule.mul_le.2 fun a ha b hb => ?_
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 ha
  rw [smul_mul_assoc]
  exact Submodule.smul_mem _ c (mulMemDep_2 hy hb)

theorem updateIdentity_17 {ι' : Type} [Fintype ι'] [DecidableEq ι'] (g z : ι' → idealMvPowerSeries K dep) (j : ι') (y : idealMvPowerSeries K dep) :
    ∏ i, g i * Function.update z j y i = y * ∏ i, g i * Function.update z j 1 i := by
  have h1 : ∀ y' : idealMvPowerSeries K dep,
      ∏ i, g i * Function.update z j y' i = g j * y' * ∏ i ∈ Finset.univ.erase j, g i * z i := by
    intro y'
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j), Function.update_self]
    congr 1
    exact Finset.prod_congr rfl fun i hi => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
  rw [h1 y, h1 1]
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

end Arithmetic.V.DegreeOneTransfer.RelMemVarsTheory
