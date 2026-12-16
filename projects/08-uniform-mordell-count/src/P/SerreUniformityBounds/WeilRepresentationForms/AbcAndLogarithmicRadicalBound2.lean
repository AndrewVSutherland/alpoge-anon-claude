module
public import P.SerreUniformityBounds.WeilRepresentationForms.CorollariesCondition

@[expose] public section

namespace Corollaries

open UpperHalfPlane CongruenceSubgroup Polynomial
open scoped MatrixGroups ModularForm Manifold

namespace ArithmeticConditionCondition_17

section MaxMulOfNonnegApplyNatCastLeOneTheory

variable {L : Type*} [Field L] {v : AbsoluteValue L ℝ}

theorem sumLeB_16 (hvImpl : IsNonarchimedean v) {ι : Type*} (s : Finset ι) (z : ι → L) {B : ℝ}
    (hB : 0 ≤ B) (hz : ∀ i ∈ s, v (z i) ≤ B) : v (∑ i ∈ s, z i) ≤ B := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hB
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hvImpl _ _).trans (max_le (hz a (by simp)) (ih fun i hi => hz i (by simp [hi])))

theorem sumLtB_2 (hvImpl : IsNonarchimedean v) {ι : Type*} (s : Finset ι) (z : ι → L) {B : ℝ}
    (hB : 0 < B) (hz : ∀ i ∈ s, v (z i) < B) : v (∑ i ∈ s, z i) < B := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hB
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hvImpl _ _).trans_lt (max_lt (hz a (by simp)) (ih fun i hi => hz i (by simp [hi])))

theorem sumNeZero_18 (hvImpl : IsNonarchimedean v) {ι : Type*} (s : Finset ι) (x : L) (z : ι → L)
    (hx : x ≠ 0) (hz : ∀ i ∈ s, v (z i) < v x) : x + ∑ i ∈ s, z i ≠ 0 := by
  intro h
  have hlt := sumLtB_2 hvImpl s z (v.pos hx) hz
  rw [eq_neg_of_add_eq_zero_left h, map_neg_eq_map] at hlt
  exact lt_irrefl _ hlt

variable {K : Subfield ℂ} {w : AbsoluteValue K ℝ}

def abc_and_logarithmicRadicalBound (hw : IsNonarchimedean w) : Subring ℂ where
  carrier := {x | ∃ a : K, (a : ℂ) = x ∧ w a ≤ 1}
  mul_mem' := by
    rintro _ _ ⟨a, rfl, ha⟩ ⟨b, rfl, hb⟩
    exact ⟨a * b, by simp, by rw [map_mul]; nlinarith [w.nonneg a, w.nonneg b]⟩
  one_mem' := ⟨1, by simp, by simp⟩
  add_mem' := by
    rintro _ _ ⟨a, rfl, ha⟩ ⟨b, rfl, hb⟩
    exact ⟨a + b, by simp, (hw a b).trans (max_le ha hb)⟩
  zero_mem' := ⟨0, by simp, by simp⟩
  neg_mem' := by
    rintro _ ⟨a, rfl, ha⟩
    exact ⟨-a, by simp, by rwa [map_neg_eq_map]⟩

end MaxMulOfNonnegApplyNatCastLeOneTheory

section PerfectFieldSmoothCurveCondition

def subringInProof_373 (N : ℕ) (hN : 0 < N) (A : Subring ℂ) : Subring (ℍ → ℂ) where
  carrier := {f | Function.Periodic (f ∘ ofComplex) N ∧ MDiff f ∧ IsBoundedAtImInfty f ∧
    ∀ n, (qExpansion N f).coeff n ∈ A}
  mul_mem' := by
    rintro f g ⟨hfp, hfd, hfb, hfc⟩ ⟨hgp, hgd, hgb, hgcImpl⟩
    have hN' : (0 : ℝ) < N := by exact_mod_cast hN
    refine ⟨hfp.mul hgp, hfd.mul hgd, hfb.mul hgb, fun n => ?_⟩
    rw [qExpansion_mul (analyticAt_cuspFunction_zero hN' hfp hfd hfb)
      (analyticAt_cuspFunction_zero hN' hgp hgd hgb), PowerSeries.coeff_mul]
    exact A.sum_mem fun p _ => A.mul_mem (hfc _) (hgcImpl _)
  one_mem' := by
    refine ⟨fun _ => rfl, mdifferentiable_const, Filter.const_boundedAtFilter _ _, fun n => ?_⟩
    rw [qExpansion_one, PowerSeries.coeff_one]
    split_ifs
    exacts [A.one_mem, A.zero_mem]
  add_mem' := by
    rintro f g ⟨hfp, hfd, hfb, hfc⟩ ⟨hgp, hgd, hgb, hgcImpl⟩
    have hN' : (0 : ℝ) < N := by exact_mod_cast hN
    refine ⟨hfp.add hgp, hfd.add hgd, hfb.add hgb, fun n => ?_⟩
    rw [qExpansion_add (analyticAt_cuspFunction_zero hN' hfp hfd hfb)
      (analyticAt_cuspFunction_zero hN' hgp hgd hgb), map_add]
    exact A.add_mem (hfc _) (hgcImpl _)
  zero_mem' := by
    refine ⟨fun _ => rfl, mdifferentiable_const, Filter.const_boundedAtFilter _ _, fun n => ?_⟩
    rw [qExpansion_zero]
    simp
  neg_mem' := by
    rintro f ⟨hfp, hfd, hfb, hfc⟩
    have hN' : (0 : ℝ) < N := by exact_mod_cast hN
    refine ⟨fun x => congrArg Neg.neg (hfp x), hfd.neg, hfb.neg, fun n => ?_⟩
    rw [qExpansion_neg (analyticAt_cuspFunction_zero hN' hfp hfd hfb), map_neg]
    exact A.neg_mem (hfc _)

theorem qExpansionIdentity_6 {N : ℕ} (hN : 0 < N) {A : Subring ℂ} {ι : Type*} (s : Finset ι)
    (F : ι → ℍ → ℂ) (hF : ∀ i, F i ∈ subringInProof_373 N hN A) :
    qExpansion N (∏ i ∈ s, F i) = ∏ i ∈ s, qExpansion N (F i) := by
  classical
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  induction s using Finset.induction_on with
  | empty => simpa using qExpansion_one (N : ℝ)
  | insert a s ha ih =>
    have hP : ∏ i ∈ s, F i ∈ subringInProof_373 N hN A := Subring.prod_mem _ fun i _ => hF i
    obtain ⟨hap, sumBound, hab, -⟩ := hF a
    obtain ⟨hPp, hNatDegreeLeN, hPb, -⟩ := hP
    rw [Finset.prod_insert ha, Finset.prod_insert ha, qExpansion_mul
      (analyticAt_cuspFunction_zero hN' hap sumBound hab) (analyticAt_cuspFunction_zero hN' hPp hNatDegreeLeN hPb),
      ih]

def modularFormInProof_14 (K : ℤ) (F : ℍ → ℂ) (hinv : ∀ δ : SL(2, ℤ), F ∣[K] δ = F) (hd : MDiff F)
    (hb : IsBoundedAtImInfty F) : ModularForm 𝒮ℒ K where
  toFun := F
  slash_action_eq' := by
    rintro _ ⟨δ, rfl⟩
    have h := hinv δ
    rw [ModularForm.SL_slash] at h
    exact h
  holo' := hd
  bdd_at_cusps' := by
    intro c hc
    rw [OnePoint.isBoundedAt_iff_exists_SL2Z hc]
    obtain ⟨δ, rfl⟩ := isCusp_SL2Z_iff'.mp hc
    exact ⟨δ, rfl, by rw [hinv δ]; exact hb⟩

theorem qExpansionIdentity_4 {K : ℤ} (F : ModularForm 𝒮ℒ K) {N : ℕ} (hN : 0 < N) (n : ℕ) :
    (qExpansion N F).coeff n = if N ∣ n then (qExpansion 1 F).coeff (n / N) else 0 := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hs : ∀ τ : ℍ, HasSum (fun n => (if N ∣ n then (qExpansion 1 F).coeff (n / N) else 0) •
      Function.Periodic.qParam N τ ^ n) (F τ) := by
    intro τ
    rw [← (mul_right_injective₀ hN.ne').hasSum_iff]
    · convert ModularForm.hasSum_qExpansion (h := 1) F one_pos (by simp) τ using 1
      funext j
      have hq : Function.Periodic.qParam N τ ^ N = Function.Periodic.qParam 1 τ := by
        simp only [Function.Periodic.qParam, ← Complex.exp_nat_mul]
        congr 1
        have : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
        push_cast
        field_simp
      simp [Nat.mul_div_cancel_left j hN, pow_mul, hq]
    · rintro x hx
      rw [ite_eq_right_iff.mpr fun h => absurd h ?_]
      · simp
      · rintro ⟨j, rfl⟩
        exact hx ⟨j, rfl⟩
  exact (ModularFormClass.qExpansion_coeff_unique hN'
    (by simpa using AddSubgroup.mem_zmultiples_iff.mpr ⟨(N : ℤ), by simp⟩) hs n).symm

end PerfectFieldSmoothCurveCondition

section PointsIntermediateFieldCondition

attribute [local instance] Gamma_normal

variable {N : ℕ} {k : ℤ} (g : ModularForm (Gamma N) k)

theorem modularFormSLSlashApplyEq_3 {t : SL(2, ℤ)} (ht : t ∈ Gamma N) : ⇑g ∣[k] t = ⇑g := by
  funext z
  rw [ModularForm.SL_slash_apply, SlashInvariantForm.slash_action_eqn_SL'' g ht z]
  rw [mul_comm, ← mul_assoc, ← zpow_add₀ (denom_ne_zero _ _)]
  simp

theorem mulIdentity_1534 (x : SL(2, ℤ)) {t : SL(2, ℤ)} (ht : t ∈ Gamma N) :
    ⇑g ∣[k] (x * t) = ⇑g ∣[k] x := by
  have hc : x * t * x⁻¹ ∈ Gamma N := (Gamma_normal N).conj_mem t ht x
  rw [show x * t = x * t * x⁻¹ * x by group, SlashAction.slash_mul, modularFormSLSlashApplyEq_3 g hc]

noncomputable def evalIdentity_10 (q : SL(2, ℤ) ⧸ Gamma N) : ℍ → ℂ := ⇑g ∣[k] q.out

theorem evalIdentityIdentity_39 (x : SL(2, ℤ)) : evalIdentity_10 g (x : SL(2, ℤ) ⧸ Gamma N) = ⇑g ∣[k] x := by
  obtain ⟨t, ht⟩ := QuotientGroup.mk_out_eq_mul (Gamma N) x
  rw [evalIdentity_10, ht, mulIdentity_1534 g x t.2]

theorem evalIdentityIdentity_43 : evalIdentity_10 g 1 = ⇑g := by
  rw [← QuotientGroup.mk_one, evalIdentityIdentity_39, SlashAction.slash_one]

theorem addGt_42 (q : SL(2, ℤ) ⧸ Gamma N) (δ : SL(2, ℤ)) :
    evalIdentity_10 g (q * δ) = evalIdentity_10 g q ∣[k] δ := by
  rw [← QuotientGroup.out_eq' q, ← QuotientGroup.mk_mul, evalIdentityIdentity_39, QuotientGroup.out_eq',
    evalIdentity_10, SlashAction.slash_mul]

noncomputable def slashInvariantFormGamma (x : SL(2, ℤ)) : SlashInvariantForm (Gamma N) k where
  toFun := ⇑g ∣[k] x
  slash_action_eq' := by
    rintro _ ⟨t, ht, rfl⟩
    have h : (⇑g ∣[k] x) ∣[k] t = ⇑g ∣[k] x := by
      rw [← SlashAction.slash_mul, mulIdentity_1534 g x ht]
    rw [ModularForm.SL_slash] at h
    exact h

theorem periodicDvdOfComplex (x : SL(2, ℤ)) : Function.Periodic ((⇑g ∣[k] x) ∘ ofComplex) N :=
  SlashInvariantFormClass.periodic_comp_ofComplex (slashInvariantFormGamma g x) (by simp)

theorem addMembership_22 (hN : 0 < N) {A : Subring ℂ}
    (hA : ∀ (x : SL(2, ℤ)) n, (qExpansion N (⇑g ∣[k] x)).coeff n ∈ A) (q : SL(2, ℤ) ⧸ Gamma N) :
    evalIdentity_10 g q ∈ subringInProof_373 N hN A :=
  haveI : NeZero N := ⟨hN.ne'⟩
  ⟨periodicDvdOfComplex g _, (ModularFormClass.holo g).slash k _,
    ModularFormClass.bdd_at_infty_slash g _, hA _⟩


theorem esymmIdentity_3 {R S : Type*} [CommSemiring R] [CommSemiring S] (φ : R →+* S) (s : Multiset R)
    (n : ℕ) : φ (s.esymm n) = (s.map φ).esymm n := by
  simp [Multiset.esymm, map_multiset_sum, map_multiset_prod, Multiset.powersetCard_map,
    Multiset.map_map]

variable [Fintype (SL(2, ℤ) ⧸ Gamma N)]

noncomputable def univEvalIdentity (i : ℕ) : ℍ → ℂ := fun τ =>
  (Finset.univ.val.map fun q => evalIdentity_10 g q τ).esymm i

theorem subringMembership_71 (hN : 0 < N) {A : Subring ℂ}
    (hA : ∀ (x : SL(2, ℤ)) n, (qExpansion N (⇑g ∣[k] x)).coeff n ∈ A) (i : ℕ) :
    univEvalIdentity g i ∈ subringInProof_373 N hN A := by
  let s : Multiset (subringInProof_373 N hN A) :=
    Finset.univ.val.map fun q => ⟨evalIdentity_10 g q, addMembership_22 g hN hA q⟩
  convert (s.esymm i).2 using 1
  funext τ
  have h := esymmIdentity_3 ((Pi.evalRingHom (fun _ : ℍ => ℂ) τ).comp (subringInProof_373 N hN A).subtype) s i
  simp only [s, Multiset.map_map] at h
  exact h.symm

theorem mulIdentity_1528 (i : ℕ) (δ : SL(2, ℤ)) :
    univEvalIdentity g i ∣[k * i] δ = univEvalIdentity g i := by
  funext τ
  rw [ModularForm.SL_slash_apply]
  generalize hd : denom _ _ = d
  have hd0Impl : d ≠ 0 := hd ▸ denom_ne_zero _ _
  have ht : ∀ q, evalIdentity_10 g q (δ • τ) = d ^ k * evalIdentity_10 g (q * δ) τ := by
    intro q
    rw [addGt_42, ModularForm.SL_slash_apply, hd, mul_comm (evalIdentity_10 g q _), ← mul_assoc,
      ← zpow_add₀ hd0Impl]
    simp
  have permInProof_11 : (Finset.univ.val.map fun q : SL(2, ℤ) ⧸ Gamma N => evalIdentity_10 g (q * δ) τ) =
      Finset.univ.val.map fun q => evalIdentity_10 g q τ := by
    have h : Finset.univ.val.map (Equiv.mulRight ((δ : SL(2, ℤ) ⧸ Gamma N))) = Finset.univ.val := by
      have h' := congrArg Finset.val
        (Finset.map_univ_equiv (Equiv.mulRight ((δ : SL(2, ℤ) ⧸ Gamma N))))
      rwa [Finset.map_val] at h'
    calc (Finset.univ.val.map fun q : SL(2, ℤ) ⧸ Gamma N => evalIdentity_10 g (q * δ) τ)
        = (Finset.univ.val.map (Equiv.mulRight ((δ : SL(2, ℤ) ⧸ Gamma N)))).map
            fun q => evalIdentity_10 g q τ := by rw [Multiset.map_map]; rfl
      _ = _ := by rw [h]
  simp only [univEvalIdentity, ht]
  rw [show (Finset.univ.val.map fun q => d ^ k * evalIdentity_10 g (q * δ) τ) =
      (Finset.univ.val.map fun q : SL(2, ℤ) ⧸ Gamma N => evalIdentity_10 g (q * δ) τ).map
        ((d ^ k) • ·) by simp [Multiset.map_map, smul_eq_mul],
    ← Multiset.pow_smul_esymm, permInProof_11, smul_eq_mul, mul_comm, ← mul_assoc, ← zpow_natCast,
    ← zpow_mul, ← zpow_add₀ hd0Impl]
  simp [mul_comm k]

noncomputable def modularFormInProof_17 (hN : 0 < N) (i : ℕ) (K : ℤ) (hK : K = k * i) : ModularForm 𝒮ℒ K :=
  modularFormInProof_14 K (univEvalIdentity g i) (by subst hK; exact mulIdentity_1528 g i)
    (subringMembership_71 g hN (A := ⊤) (fun _ _ => trivial) i).2.1
    (subringMembership_71 g hN (A := ⊤) (fun _ _ => trivial) i).2.2.1

theorem modularFormIdentity_17 (hN : 0 < N) (i : ℕ) (K : ℤ) (hK : K = k * i) :
    ⇑(modularFormInProof_17 g hN i K hK) = univEvalIdentity g i :=
  rfl

theorem qExpansionMemA (hN : 0 < N) {A : Subring ℂ}
    (hA : ∀ (x : SL(2, ℤ)) n, (qExpansion N (⇑g ∣[k] x)).coeff n ∈ A) (i : ℕ) (K : ℤ)
    (hK : K = k * i) (j : ℕ) : (qExpansion 1 (modularFormInProof_17 g hN i K hK)).coeff j ∈ A := by
  have h := qExpansionIdentity_4 (modularFormInProof_17 g hN i K hK) hN (N * j)
  simp only [dvd_mul_right, ↓reduceIte, Nat.mul_div_cancel_left j hN] at h
  rw [← h, modularFormIdentity_17]
  exact (subringMembership_71 g hN hA i).2.2.2 _

theorem cardEqEvalIdentity :
    univEvalIdentity g (Fintype.card (SL(2, ℤ) ⧸ Gamma N)) = ∏ q, evalIdentity_10 g q := by
  funext τ
  have hc : (Finset.univ.val.map fun q : SL(2, ℤ) ⧸ Gamma N => evalIdentity_10 g q τ).card =
      Fintype.card (SL(2, ℤ) ⧸ Gamma N) := by simp
  rw [univEvalIdentity, ← hc, Multiset.esymm, Multiset.powersetCard_self, Finset.prod_apply]
  simp only [Multiset.map_singleton, Multiset.sum_singleton]
  rfl

end PointsIntermediateFieldCondition


section Values

variable {L : Subfield ℂ} {v : AbsoluteValue L ℝ}

theorem rangeEqPow_21 {m : ℕ} {F : ℍ → ℂ} {τ : ℍ} {μ : ℂ} {c D : L}
    (hc : (c : ℂ) = μ ^ 12 * ModularForm.E₄ τ ^ 3) (hD : (D : ℂ) = μ ^ 12 * ModularForm.discriminant τ)
    (l : ℕ → L) (hF : F τ = ∑ i ∈ Finset.range (m + 1),
      (l i : ℂ) * ModularForm.discriminant τ ^ i * ModularForm.E₄ τ ^ (3 * (m - i))) :
    ((∑ i ∈ Finset.range (m + 1), l i * D ^ i * c ^ (m - i) : L) : ℂ) = μ ^ (12 * m) * F τ := by
  rw [hF, Finset.mul_sum]
  push_cast
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [hc, hD, show 12 * m = 12 * i + 12 * (m - i) by omega, pow_add]
  ring

theorem maxIdentity_262 (hvImpl : IsNonarchimedean v) (hL : SubringModularFormCondition) {m : ℕ}
    (F : ModularForm 𝒮ℒ ((12 * m : ℕ) : ℤ)) (hF : ∀ i, (qExpansion 1 F).coeff i ∈ abc_and_logarithmicRadicalBound hvImpl)
    {τ : ℍ} {μ : ℂ} {c D : L} (hc : (c : ℂ) = μ ^ 12 * ModularForm.E₄ τ ^ 3)
    (hD : (D : ℂ) = μ ^ 12 * ModularForm.discriminant τ) :
    ∃ w : L, (w : ℂ) = μ ^ (12 * m) * F τ ∧ v w ≤ max (v c) (v D) ^ m := by
  obtain ⟨a, ha, -, -, -, hFa⟩ := hL (abc_and_logarithmicRadicalBound hvImpl) m 0 F hF (by simp)
  choose l hl hlv using ha
  refine ⟨∑ i ∈ Finset.range (m + 1), l i * D ^ i * c ^ (m - i), rangeEqPow_21 hc hD l ?_, ?_⟩
  · simp only [hl]
    exact hFa τ
  · refine sumLeB_16 hvImpl _ _ (by positivity) fun i hi => ?_
    have hi' : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [map_mul, map_mul, map_pow, map_pow]
    calc v (l i) * v D ^ i * v c ^ (m - i)
        ≤ 1 * max (v c) (v D) ^ i * max (v c) (v D) ^ (m - i) := by
          gcongr
          exacts [hlv i, le_max_right _ _, le_max_left _ _]
      _ = max (v c) (v D) ^ m := by rw [one_mul, ← pow_add, Nat.add_sub_cancel' hi']

end Values

end ArithmeticConditionCondition_17

open ArithmeticConditionCondition_17 in
theorem hcoefInlInr : ArithmeticConditionCondition_17 := by
  intro hL N m g L v τ μ c D hN hvImpl hμ hc hD hcoefImpl
  classical
  have inlInr : 0 < N := hN
  have : NeZero N := ⟨inlInr.ne'⟩
  have : (Gamma N).Normal := Gamma_normal N
  let : Fintype (SL(2, ℤ) ⧸ Gamma N) := Fintype.ofFinite _
  have hA : ∀ (x : SL(2, ℤ)) n,
      (qExpansion N (⇑g ∣[((12 * m : ℕ) : ℤ)] x)).coeff n ∈ abc_and_logarithmicRadicalBound hvImpl := by
    intro x n
    obtain ⟨a, ha, hav⟩ := hcoefImpl x n
    exact ⟨a, ha.symm, hav⟩
  have hK : ∀ i : ℕ, ((12 * (m * i) : ℕ) : ℤ) = ((12 * m : ℕ) : ℤ) * i := fun i => by
    push_cast
    ring
  set M := max (v c) (v D) with hM
  have hM0Impl : 0 ≤ M := le_max_of_le_left (v.nonneg c)
  have hw : ∀ i, ∃ w : L, (w : ℂ) = μ ^ (12 * (m * i)) * univEvalIdentity g i τ ∧
      v w ≤ M ^ (m * i) := fun i =>
    maxIdentity_262 hvImpl hL (modularFormInProof_17 g inlInr i _ (hK i)) (qExpansionMemA g inlInr hA i _ (hK i)) hc hD
  choose w hw hwv using hw
  have htop : ∀ q : SL(2, ℤ) ⧸ Gamma N, q = 1 → evalIdentity_10 g q τ = g τ := by
    rintro q rfl
    rw [evalIdentityIdentity_43]
  constructor
  ·
    intro y hy
    by_contra hgt
    rw [not_le] at hgt
    set n := Fintype.card (SL(2, ℤ) ⧸ Gamma N)
    have hy0 : y ≠ 0 := by
      rintro rfl
      simp only [map_zero] at hgt
      exact absurd hgt (not_lt.mpr (pow_nonneg hM0Impl m))
    let s : Multiset ℂ := Finset.univ.val.map fun q => -(μ ^ (12 * m) * evalIdentity_10 g q τ)
    have hs : ∀ j, s.esymm j = (((-1) ^ j * w j : L) : ℂ) := by
      intro j
      have : s = (Finset.univ.val.map fun q => evalIdentity_10 g q τ).map ((-μ ^ (12 * m)) • ·) := by
        simp [s, Multiset.map_map, smul_eq_mul]
      rw [this, ← Multiset.pow_smul_esymm, smul_eq_mul]
      push_cast
      rw [hw j, univEvalIdentity]
      ring
    have hcard : s.card = n := by simp [s, n]
    have hprodImpl : ((s.map fun r => X + C r).prod).eval (y : ℂ) = 0 := by
      rw [Polynomial.eval_multiset_prod]
      apply Multiset.prod_eq_zero
      simp only [s, Multiset.map_map, Function.comp_def]
      refine Multiset.mem_map.mpr ⟨1, Finset.mem_univ _, ?_⟩
      simp [htop 1 rfl, hy]
    rw [Multiset.prod_X_add_C_eq_sum_esymm, Polynomial.eval_finsetSum, hcard,
      Finset.sum_range_succ'] at hprodImpl
    simp only [eval_mul, eval_C, eval_pow, eval_X, Multiset.esymm_zero, Nat.sub_zero, one_mul]
      at hprodImpl
    have hLEqLog : y ^ n + ∑ j ∈ Finset.range n, (-1) ^ (j + 1) * w (j + 1) * y ^ (n - (j + 1)) = 0 := by
      apply Subtype.val_injective
      push_cast
      rw [← hprodImpl, add_comm]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hs (j + 1)]
      push_cast
      ring
    refine sumNeZero_18 hvImpl _ _ _ (pow_ne_zero _ hy0) (fun j hj => ?_) hLEqLog
    have hj : j + 1 ≤ n := Finset.mem_range.mp hj
    rw [map_mul, map_mul, map_pow, map_pow, map_neg_eq_map, map_one, one_pow, one_mul, map_pow]
    calc v (w (j + 1)) * v y ^ (n - (j + 1)) ≤ (M ^ m) ^ (j + 1) * v y ^ (n - (j + 1)) := by
          gcongr
          rw [← pow_mul]
          exact hwv _
      _ < v y ^ (j + 1) * v y ^ (n - (j + 1)) := by
          exact mul_lt_mul_of_pos_right (pow_lt_pow_left₀ hgt (pow_nonneg hM0Impl m) (Nat.succ_ne_zero j))
            (pow_pos (v.pos hy0) _)
      _ = v y ^ n := by rw [← pow_add, Nat.add_sub_cancel' hj]
  ·
    intro hlt hlead hg0
    set n := Fintype.card (SL(2, ℤ) ⧸ Gamma N)
    choose r a hav hra hbelow using fun q : SL(2, ℤ) ⧸ Gamma N => hlead q.out
    have hdvd : ∀ q, PowerSeries.X ^ r q ∣ qExpansion N (evalIdentity_10 g q) := fun q =>
      PowerSeries.X_pow_dvd_iff.mpr (hbelow q)
    choose U hU using hdvd
    have hU0Impl : ∀ q, PowerSeries.constantCoeff (U q) = (a q : ℂ) := by
      intro q
      have h := hra q
      change (qExpansion N (evalIdentity_10 g q)).coeff (r q) = _ at h
      rw [hU q, PowerSeries.coeff_X_pow_mul'] at h
      simpa using h
    set R := ∑ q, r q
    have hQExpansionEqPowerSeries_3 : qExpansion N (∏ q, evalIdentity_10 g q) = PowerSeries.X ^ R * ∏ q, U q := by
      rw [qExpansionIdentity_6 inlInr Finset.univ _ (addMembership_22 g inlInr (A := ⊤) (fun _ _ => trivial))]
      simp_rw [hU]
      rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
    set E := modularFormInProof_17 g inlInr n _ (hK n)
    have hEvalIdentityIdentity_8 : ⇑E = ∏ q, evalIdentity_10 g q := by rw [modularFormIdentity_17, cardEqEvalIdentity]
    have hCoeffEqBy_7 : ∀ i, (qExpansion N E).coeff i =
        if R ≤ i then (∏ q, U q).coeff (i - R) else 0 := by
      intro i
      rw [hEvalIdentityIdentity_8, hQExpansionEqPowerSeries_3, PowerSeries.coeff_X_pow_mul']
    have hQExpansionEqProd : (qExpansion N E).coeff R = ((∏ q, a q : L) : ℂ) := by
      rw [hCoeffEqBy_7]
      simp [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_prod, hU0Impl]
    have hProdIdentity_5 : v (∏ q, a q) = 1 := by
      rw [map_prod]
      simp [hav]
    have hGenNeMulNeZero : ((∏ q, a q : L) : ℂ) ≠ 0 := by
      intro h0
      have h1 : (∏ q, a q) = 0 := Subtype.ext h0
      rw [h1, map_zero] at hProdIdentity_5
      exact zero_ne_one hProdIdentity_5
    have hlev : ∀ i, (qExpansion 1 E).coeff i = (qExpansion N E).coeff (N * i) := by
      intro i
      have h := qExpansionIdentity_4 E inlInr (N * i)
      simp only [dvd_mul_right, ↓reduceIte, Nat.mul_div_cancel_left i inlInr] at h
      exact h.symm
    have hdivImpl : N ∣ R := by
      by_contra hnd
      have h := qExpansionIdentity_4 E inlInr R
      simp only [hnd, ↓reduceIte, hQExpansionEqProd] at h
      exact hGenNeMulNeZero h
    obtain ⟨b, hb⟩ := hdivImpl
    have hzeroImpl : ∀ i < b, (qExpansion 1 E).coeff i = 0 := by
      intro i hi
      have hlt' : ¬ R ≤ N * i := by
        rw [hb, not_le]
        exact Nat.mul_lt_mul_of_pos_left hi inlInr
      rw [hlev, hCoeffEqBy_7]
      simp [hlt']
    have hQExpansionEqProd_2 : (qExpansion 1 E).coeff b = ((∏ q, a q : L) : ℂ) := by rw [hlev, ← hb, hQExpansionEqProd]
    obtain ⟨cc, hcc, hcc0, hQExpansion_3, hQExpansion_2, hEqImpl⟩ :=
      hL (abc_and_logarithmicRadicalBound hvImpl) (m * n) b E (qExpansionMemA g inlInr hA n _ (hK n)) hzeroImpl
    choose l hl hlv using hcc
    have hlb : l b = ∏ q, a q := Subtype.ext (by rw [hl, hQExpansion_3, hQExpansionEqProd_2])
    have hMulEqBy_171 : b ≤ m * n := by
      by_contra hgt
      have h := hQExpansion_2 b (by omega)
      rw [hQExpansion_3, hQExpansionEqProd_2] at h
      exact hGenNeMulNeZero h
    have hE0 : E τ = 0 := by
      rw [hEvalIdentityIdentity_8, Finset.prod_apply]
      exact Finset.prod_eq_zero (Finset.mem_univ 1) (by rw [htop 1 rfl]; exact hg0)
    have hsum : (∑ i ∈ Finset.range (m * n + 1), l i * D ^ i * c ^ (m * n - i) : L) = 0 := by
      apply Subtype.val_injective
      rw [rangeEqPow_21 hc hD l (F := ⇑E) (by simp only [hl]; exact hEqImpl τ), hE0, mul_zero]
      rfl
    have hD0 : D ≠ 0 := by
      intro h0
      have h1 : (D : ℂ) = 0 := by rw [h0]; rfl
      rw [hD] at h1
      exact mul_ne_zero (pow_ne_zero _ hμ) (by simpa using ModularForm.discriminant_ne_zero τ) h1
    have rationalInProof_3 : 0 < v D := v.pos hD0
    have hvc : 0 < v c := rationalInProof_3.trans hlt
    have hc0 : c ≠ 0 := fun h0 => by rw [h0, map_zero] at hvc; exact lt_irrefl _ hvc
    have hLogEqLeTrans_6 : l b ≠ 0 := fun h0 => by rw [hlb] at h0; exact hGenNeMulNeZero (by rw [h0]; rfl)
    rw [← Finset.add_sum_erase _ _ (Finset.mem_range.mpr (by omega : b < m * n + 1))] at hsum
    refine sumNeZero_18 hvImpl _ _ _ (mul_ne_zero (mul_ne_zero hLogEqLeTrans_6 (pow_ne_zero _ hD0))
      (pow_ne_zero _ hc0)) (fun i hi => ?_) hsum
    obtain ⟨hib, hi⟩ := Finset.mem_erase.mp hi
    have hi' : i ≤ m * n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hAevalDistinct_20 : v (l b * D ^ b * c ^ (m * n - b)) = v D ^ b * v c ^ (m * n - b) := by
      rw [map_mul, map_mul, map_pow, map_pow, hlb, hProdIdentity_5, one_mul]
    rw [hAevalDistinct_20]
    rcases lt_or_gt_of_ne hib with hlt' | hgtImpl
    · have h0 : l i = 0 := Subtype.ext (by rw [hl]; exact hcc0 i hlt')
      rw [h0, zero_mul, zero_mul, map_zero]
      positivity
    · calc v (l i * D ^ i * c ^ (m * n - i)) ≤ 1 * v D ^ i * v c ^ (m * n - i) := by
            rw [map_mul, map_mul, map_pow, map_pow]
            gcongr
            exact hlv i
        _ = v D ^ b * (v D ^ (i - b) * v c ^ (m * n - i)) := by
            rw [one_mul, ← mul_assoc, ← pow_add, Nat.add_sub_cancel' hgtImpl.le]
        _ < v D ^ b * (v c ^ (i - b) * v c ^ (m * n - i)) :=
            mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_right
              (pow_lt_pow_left₀ hlt (v.nonneg _) (by omega)) (pow_pos hvc _)) (pow_pos rationalInProof_3 _)
        _ = v D ^ b * v c ^ (m * n - b) := by
            rw [← pow_add]
            congr 2
            omega

end Corollaries
