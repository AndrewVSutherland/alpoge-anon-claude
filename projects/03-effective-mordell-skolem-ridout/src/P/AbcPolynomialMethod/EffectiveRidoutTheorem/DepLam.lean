module
public import P.AbcPolynomialMethod.EffectiveRidoutTheorem.PrimeMvPolynomialCondition
public import P.AbcPolynomialMethod.EffectiveRidoutTheorem.WittStructureIntIsWeightedHomogeneous

@[expose] public section

noncomputable section
namespace Arithmetic.Roth
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial

section Degrees
variable {p : ℕ} [Fact p.Prime] {ι ι' : Type} {dep : ι → ℕ} {naturalInProof_37 : ι' → ℕ} {K : Type} [CommRing K]

theorem supportIdentity_5 (ω : ι → ℝ) (a : ProjectiveVarietiesCondition dep) :
    asIdealEqP p ω a = ∑ v ∈ a.support, (a v : ℝ) * (ω v.1.1 * natDegreeBound p v) := by
  simp only [asIdealEqP, Finsupp.weight_apply, Finsupp.sum, nsmul_eq_mul]

theorem supportIdentitySumEqZeroIffOfLe {ν ω ω' : ι → ℝ} (hν : ∀ l, 0 ≤ ν l) (h : ∀ l, ν l = 0 → ω l ≤ ω' l)
    {a : ProjectiveVarietiesCondition dep} (ha : asIdealEqP p ν a = 0) : asIdealEqP p ω a ≤ asIdealEqP p ω' a := by
  rw [supportIdentity_5] at ha
  rw [supportIdentity_5, supportIdentity_5]
  have hz := (Finset.sum_eq_zero_iff_of_nonneg fun v _ =>
    mul_nonneg (Nat.cast_nonneg (a v)) (mul_nonneg (hν v.1.1) (valuePos_16 (p := p) v).le)).1 ha
  refine Finset.sum_le_sum fun v hvImpl => ?_
  have hav : (0 : ℝ) < a v := Nat.cast_pos.2 (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.1 hvImpl))
  have h0 : ν v.1.1 = 0 := by
    rcases mul_eq_zero.1 (hz v hvImpl) with h1 | h1
    · exact absurd h1 hav.ne'
    · rcases mul_eq_zero.1 h1 with h2 | h2
      · exact h2
      · exact absurd h2 (valuePos_16 (p := p) v).ne'
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (h _ h0) (valuePos_16 (p := p) v).le) hav.le

theorem mulIdentity_1304 (c : ℝ) (ω : ι → ℝ) (a : ProjectiveVarietiesCondition dep) : asIdealEqP p (fun l => c * ω l) a = c * asIdealEqP p ω a := by
  rw [supportIdentity_5, supportIdentity_5, Finset.mul_sum]
  exact Finset.sum_congr rfl fun v _ => by ring

theorem depMemSubmoduleDep_23 {ω : ι → ℝ} {v : elimInr dep} {γ : ℝ} (h : ω v.1.1 * natDegreeBound p v ≤ γ) :
    (X v : idealMvPowerSeries K dep) ∈ submoduleDep p dep K ω γ :=
  depIffSupport.2 fun a ha => by
    have : a = Finsupp.single v 1 := by
      classical
      exact Finset.mem_singleton.1 (support_monomial_subset ha)
    rw [this, asIdealEqP, Finsupp.weight_single, one_smul]
    exact h

theorem depMemSubmoduleDep_26 {ω : ι → ℝ} {v : elimInr dep} {γ : ℝ} (h : γ ≤ ω v.1.1 * natDegreeBound p v) :
    (X v : idealMvPowerSeries K dep) ∈ submoduleDep_3 p dep K ω γ :=
  depIffSupport_3.2 fun a ha => by
    have : a = Finsupp.single v 1 := by
      classical
      exact Finset.mem_singleton.1 (support_monomial_subset ha)
    rw [this, asIdealEqP, Finsupp.weight_single, one_smul]
    exact h

theorem aevalMemDep {ω : ι → ℝ} {ω' : ι' → ℝ} {g : elimInr dep → idealMvPowerSeries K naturalInProof_37}
    (hg : ∀ v, g v ∈ submoduleDep p naturalInProof_37 K ω' (ω v.1.1 * natDegreeBound p v)) {Q : idealMvPowerSeries K dep} {γ : ℝ}
    (hQ : Q ∈ submoduleDep p dep K ω γ) : aeval g Q ∈ submoduleDep p naturalInProof_37 K ω' γ := by
  classical
  have hprodImpl : ∀ (a : ProjectiveVarietiesCondition dep) (s : Finset (elimInr dep)),
      ∏ v ∈ s, g v ^ a v ∈ submoduleDep p naturalInProof_37 K ω' (∑ v ∈ s, (a v : ℝ) * (ω v.1.1 * natDegreeBound p v)) := by
    intro a s
    induction s using Finset.induction_on with
    | empty => simpa using powMemDep (Submodule.zero_mem (submoduleDep p naturalInProof_37 K ω' 0)) 0
    | insert v s hvImpl ih =>
      rw [Finset.prod_insert hvImpl, Finset.sum_insert hvImpl]
      exact mulMemDep (powMemDep (hg v) (a v)) ih
  rw [Q.as_sum, map_sum]
  refine Submodule.sum_mem _ fun a ha => ?_
  rw [aeval_monomial, ← Algebra.smul_def]
  refine Submodule.smul_mem _ _ (depIffSupport.2 fun b hb => ?_)
  rw [Finsupp.prod] at hb
  exact (depIffSupport.1 (hprodImpl a a.support) b hb).trans
    ((supportIdentity_5 ω a).symm.trans_le (depIffSupport.1 hQ a ha))

theorem aevalMemSubmoduleDep_6 {ω : ι → ℝ} {ω' : ι' → ℝ} {g : elimInr dep → idealMvPowerSeries K naturalInProof_37}
    (hg : ∀ v, g v ∈ submoduleDep_3 p naturalInProof_37 K ω' (ω v.1.1 * natDegreeBound p v)) {Q : idealMvPowerSeries K dep} {γ : ℝ}
    (hQ : Q ∈ submoduleDep_3 p dep K ω γ) : aeval g Q ∈ submoduleDep_3 p naturalInProof_37 K ω' γ := by
  classical
  have hprodImpl : ∀ (a : ProjectiveVarietiesCondition dep) (s : Finset (elimInr dep)),
      ∏ v ∈ s, g v ^ a v ∈ submoduleDep_3 p naturalInProof_37 K ω' (∑ v ∈ s, (a v : ℝ) * (ω v.1.1 * natDegreeBound p v)) := by
    intro a s
    induction s using Finset.induction_on with
    | empty => simpa using powMemDep_5 (Submodule.zero_mem (submoduleDep_3 p naturalInProof_37 K ω' 0)) 0
    | insert v s hvImpl ih =>
      rw [Finset.prod_insert hvImpl, Finset.sum_insert hvImpl]
      exact mulMemDep_4 (powMemDep_5 (hg v) (a v)) ih
  rw [Q.as_sum, map_sum]
  refine Submodule.sum_mem _ fun a ha => ?_
  rw [aeval_monomial, ← Algebra.smul_def]
  refine Submodule.smul_mem _ _ (depIffSupport_3.2 fun b hb => ?_)
  rw [Finsupp.prod] at hb
  exact (depIffSupport_3.1 hQ a ha).trans
    ((supportIdentity_5 ω a).trans_le (depIffSupport_3.1 (hprodImpl a a.support) b hb))

theorem powIdentity_554 {n : ℕ} (ω : Option (Fin 3) → ℝ) (a : ProjectiveVarietiesCondition fun _ : Option (Fin 3) => n) :
    asIdealEqP p ω a = ω none * ((mapDomainEqDegree p a none : ℝ) * p / (p : ℝ) ^ n)
      + ω (some 0) * ((mapDomainEqDegree p a (some 0) : ℝ) * p / (p : ℝ) ^ n)
      + ω (some 1) * ((mapDomainEqDegree p a (some 1) : ℝ) * p / (p : ℝ) ^ n)
      + ω (some 2) * ((mapDomainEqDegree p a (some 2) : ℝ) * p / (p : ℝ) ^ n) := by
  rw [depIdentity, Fintype.sum_option, Fin.sum_univ_three]
  ring

end Degrees

section Relation

def inlInProof_47 (d R : ℕ) : ArithmeticRothCarrier R → ℕ := fun l =>
  if l = Sum.inl 2 then d else if l = Sum.inl 0 ∨ l = Sum.inl 1 then 1 else 0

def inlInProof_54 (R : ℕ) : ArithmeticRothCarrier R → ℕ := fun l =>
  if l = Sum.inl 0 ∨ l = Sum.inl 1 ∨ l = Sum.inl 2 then 0 else 1

theorem lEqInl {R : ℕ} {l : ArithmeticRothCarrier R} (h : (inlInProof_54 R l : ℝ) = 0) :
    l = Sum.inl 0 ∨ l = Sum.inl 1 ∨ l = Sum.inl 2 := by
  by_contra hc
  simp only [inlInProof_54, if_neg hc] at h
  norm_num at h

theorem isWeightedHomogeneousRename_2 {R c e : ℕ} (w : ArithmeticRothCarrier R → ℕ)
    (hxy : ∀ i, w (inlCastSucc R i) = c) {F : MvPolynomial (Fin 2) ℤ}
    (hF : IsWeightedHomogeneous (fun _ => c) F e) : IsWeightedHomogeneous w (rename (inlCastSucc R) F) e := by
  classical
  have hinj : Function.Injective (inlCastSucc R) := fun i j h => by
    simp only [inlCastSucc, Sum.inl.injEq, Fin.castSucc_inj] at h
    exact h
  intro b hb
  have hb' : b ∈ (rename (inlCastSucc R) F).support := mem_support_iff.2 hb
  rw [support_rename_of_injective hinj, Finset.mem_image] at hb'
  obtain ⟨a, ha, rfl⟩ := hb'
  rw [Finsupp.weight_apply,
    Finsupp.sum_mapDomain_index (fun b => zero_smul ℕ (w b)) (fun b m₁ m₂ => add_smul m₁ m₂ (w b)),
    ← hF (mem_support_iff.1 ha), Finsupp.weight_apply]
  exact Finsupp.sum_congr fun i _ => by rw [hxy i]

theorem isWeightedHomogeneousInl_2 {R c e : ℕ} (w : ArithmeticRothCarrier R → ℕ) (hm : w (Sum.inl 2) = e)
    (hxy : ∀ i, w (inlCastSucc R i) = c) {F : MvPolynomial (Fin 2) ℤ}
    (hF : IsWeightedHomogeneous (fun _ => c) F e) :
    IsWeightedHomogeneous w (mvPolynomialInProof_121 F R (Sum.inl 0)) e := by
  have h0 : mvPolynomialInProof_121 F R (Sum.inl 0) = X (Sum.inl 2) - rename (inlCastSucc R) F := rfl
  rw [h0]
  have hX : IsWeightedHomogeneous w (X (Sum.inl 2) : MvPolynomial (ArithmeticRothCarrier R) ℤ) e := by
    rw [← hm]
    exact isWeightedHomogeneous_X ℤ w _
  exact hX.sub (isWeightedHomogeneousRename_2 w hxy hF)

theorem inlIdentity_117 {p : ℕ} [Fact p.Prime] {n d R j : ℕ} {F : MvPolynomial (Fin 2) ℤ}
    (hF : F.IsHomogeneous d) (hj : j < n) {a : ProjectiveVarietiesCondition fun _ : ArithmeticRothCarrier R => n}
    (ha : a ∈ ((subfieldInProof_19 p n R F (Sum.inl 0)).coeff j).support) :
    asIdealEqP p (fun l => (inlInProof_47 d R l : ℝ)) a = (d : ℝ) * (p : ℝ) ^ (j + 1) / (p : ℝ) ^ n ∧
      asIdealEqP p (fun l => (inlInProof_54 R l : ℝ)) a = 0 := by
  have hx : ∀ i, inlInProof_47 d R (inlCastSucc R i) = 1 := by
    intro i
    fin_cases i <;> simp [inlInProof_47, inlCastSucc]
  have hx0 : ∀ i, inlInProof_54 R (inlCastSucc R i) = 0 := by
    intro i
    fin_cases i <;> simp [inlInProof_54, inlCastSucc]
  have hF0 : IsWeightedHomogeneous (fun _ => (0 : ℕ)) F 0 := fun b _ => by
    simp [Finsupp.weight_apply, Finsupp.sum]
  have h1 := submoduleDepMemRestrictSupportIff p (ArithmeticRothCarrier R) (inlInProof_47 d R) n d j (mvPolynomialInProof_121 F R (Sum.inl 0))
    (isWeightedHomogeneousInl_2 (inlInProof_47 d R) (by simp [inlInProof_47]) hx hF) hj
  have h2 := submoduleDepMemRestrictSupportIff p (ArithmeticRothCarrier R) (inlInProof_54 R) n 0 j (mvPolynomialInProof_121 F R (Sum.inl 0))
    (isWeightedHomogeneousInl_2 (inlInProof_54 R) (by simp [inlInProof_54]) hx0 hF0) hj
  refine ⟨depIffSupport_2.1 h1 a ha, ?_⟩
  have := depIffSupport_2.1 h2 a ha
  simpa using this

end Relation

theorem lamSubmodule_5 : PrimeMvPolynomialCondition_63 := by
  classical
  intro p _ n d t R F Q E lam s M τ hd hF hlam hM hInlEqBy hYIdentity_3 hInrIdentity_2 hQ
  obtain ⟨algebraMapInProof_155, hg⟩ := Submodule.mem_inf.1 hQ
  obtain ⟨hE, hmgImpl⟩ := Submodule.mem_inf.1 algebraMapInProof_155
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  obtain ⟨hw0, hw1, hw2Impl, hPowIdentity_11⟩ : arithmeticRoth_45 d none = d ∧ arithmeticRoth_45 d (some 0) = 1 ∧ arithmeticRoth_45 d (some 1) = 1 ∧
      arithmeticRoth_45 d (some 2) = d := by simp [arithmeticRoth_45]
  obtain ⟨hm0, hm1, hm2Impl, hMBound⟩ : arithmeticRoth_55 none = 1 ∧ arithmeticRoth_55 (some 0) = 0 ∧ arithmeticRoth_55 (some 1) = 0 ∧
      arithmeticRoth_55 (some 2) = 1 := by simp [arithmeticRoth_55]
  obtain ⟨hg0, hg1, hg2, hg3⟩ : arithmeticRoth_65 none = 1 ∧ arithmeticRoth_65 (some 0) = 0 ∧ arithmeticRoth_65 (some 1) = 0 ∧
      arithmeticRoth_65 (some 2) = 0 := by simp [arithmeticRoth_65]
  have hr0 : (inlInProof_47 d R (Sum.inl 0) : ℝ) = 1 := by simp [inlInProof_47]
  have hr1 : (inlInProof_47 d R (Sum.inl 1) : ℝ) = 1 := by simp [inlInProof_47]
  have hr2Impl : (inlInProof_47 d R (Sum.inl 2) : ℝ) = d := by simp [inlInProof_47]
  have hrestImpl : ∀ l, (0 : ℝ) ≤ inlInProof_54 R l := fun l => Nat.cast_nonneg _
  have hx0 : inlCastSucc_2 R 0 = Sum.inl 0 := rfl
  have hx1 : inlCastSucc_2 R 1 = Sum.inl 1 := rfl
  have hx2 : inlCastSucc_2 R 2 = Sum.inl 2 := rfl
  have hmonImpl : ∀ a ∈ Q.support, ∃ Tn powerSeries T1 T2Impl : ℝ, 0 ≤ Tn ∧ 0 ≤ powerSeries ∧ 0 ≤ T1 ∧ 0 ≤ T2Impl ∧
      E = d * Tn + powerSeries + T1 + d * T2Impl ∧ (t : ℝ) ≤ Tn + T2Impl ∧ Tn < 1 ∧
      ∀ ω : Option (Fin 3) → ℝ, asIdealEqP p ω a = ω none * Tn + ω (some 0) * powerSeries + ω (some 1) * T1 + ω (some 2) * T2Impl := by
    intro a ha
    have hT : ∀ ω : Option (Fin 3) → ℝ, _ := fun ω => powIdentity_554 (p := p) ω a
    have h1 := depIffSupport_2.1 hE a ha
    have h2 := depIffSupport_3.1 hmgImpl a ha
    have h3 := depIffSupport_4.1 hg a ha
    rw [hT, hw0, hw1, hw2Impl, hPowIdentity_11] at h1
    rw [hT, hm0, hm1, hm2Impl, hMBound] at h2
    rw [hT, hg0, hg1, hg2, hg3] at h3
    refine ⟨_, _, _, _, by positivity, by positivity, by positivity, by positivity, by linarith, by linarith,
      by linarith, hT⟩
  have hrel : ∀ (j : ℕ) (hj : j < n) (a : ProjectiveVarietiesCondition fun _ : ArithmeticRothCarrier R => n),
      a ∈ ((subfieldInProof_19 p n R F (Sum.inl 0)).coeff j).support →
      asIdealEqP p (fun l => (inlInProof_47 d R l : ℝ)) a = (d : ℝ) * (p : ℝ) ^ (j + 1) / (p : ℝ) ^ n ∧
        asIdealEqP p (fun l => (inlInProof_54 R l : ℝ)) a = 0 :=
    fun j hj a ha => inlIdentity_117 hF hj ha
  rw [subfieldInProof_50]
  refine Submodule.mem_inf.2 ⟨Submodule.mem_inf.2 ⟨?_, ?_⟩, ?_⟩
  ·
    refine aevalMemDep (ω := arithmeticRoth_45 d) ?_ (depIffSupport.2 fun a ha => (depIffSupport_2.1 hE a ha).le)
    rintro ⟨⟨_ | i, j⟩, hj⟩
    · refine depIffSupport.2 fun a ha => ?_
      obtain ⟨h1, h2⟩ := hrel j hj a ha
      have hle := supportIdentitySumEqZeroIffOfLe (ω := 1) (ω' := fun l => (inlInProof_47 d R l : ℝ)) hrestImpl
        (fun l hl => by
          rcases lEqInl hl with rfl | rfl | rfl
          · rw [hr0]; rfl
          · rw [hr1]; rfl
          · rw [hr2Impl]; exact hd') h2
      rw [h1] at hle
      refine hle.trans (le_of_eq ?_)
      show (d : ℝ) * (p : ℝ) ^ (j + 1) / (p : ℝ) ^ n = arithmeticRoth_45 d none * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n)
      rw [hw0]
      ring
    · refine depMemSubmoduleDep_23 (mul_le_mul_of_nonneg_right ?_ (valuePos_16 _).le)
      show (1 : ℝ) ≤ arithmeticRoth_45 d (some i)
      have a2 : (1 : ℝ) ≤ arithmeticRoth_45 d (some 2) := by rw [hPowIdentity_11]; exact hd'
      fin_cases i <;> first | exact hw1.ge | exact hw2Impl.ge | exact a2
  ·
    refine aevalMemDep (ω := fun l => (1 + s) * lam * arithmeticRoth_45 d l - lam * ((1 + s) * d - M) * arithmeticRoth_55 l +
      lam * ((1 + s) * d - M) * arithmeticRoth_65 l) ?_ (depIffSupport.2 fun a ha => ?_)
    · rintro ⟨⟨_ | i, j⟩, hj⟩
      · refine depIffSupport.2 fun a ha => ?_
        obtain ⟨h1, h2⟩ := hrel j hj a ha
        have hle := supportIdentitySumEqZeroIffOfLe (ω := τ) (ω' := fun l => (1 + s) * lam * (inlInProof_47 d R l : ℝ)) hrestImpl
          (fun l hl => by
            rcases lEqInl hl with rfl | rfl | rfl
            · rw [hr0, mul_one]; exact hInlEqBy
            · rw [hr1, mul_one]; exact hYIdentity_3
            · rw [hr2Impl]; nlinarith) h2
        rw [mulIdentity_1304, h1] at hle
        refine hle.trans (le_of_eq ?_)
        show (1 + s) * lam * ((d : ℝ) * (p : ℝ) ^ (j + 1) / (p : ℝ) ^ n) =
          ((1 + s) * lam * arithmeticRoth_45 d none - lam * ((1 + s) * d - M) * arithmeticRoth_55 none +
            lam * ((1 + s) * d - M) * arithmeticRoth_65 none) * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n)
        rw [hw0, hm0, hg0]
        ring
      · refine depMemSubmoduleDep_23 (mul_le_mul_of_nonneg_right ?_ (valuePos_16 _).le)
        show τ (inlCastSucc_2 R i) ≤ (1 + s) * lam * arithmeticRoth_45 d (some i) - lam * ((1 + s) * d - M) * arithmeticRoth_55 (some i) +
            lam * ((1 + s) * d - M) * arithmeticRoth_65 (some i)
        have b0Impl : τ (inlCastSucc_2 R 0) ≤ (1 + s) * lam * arithmeticRoth_45 d (some 0) - lam * ((1 + s) * d - M) * arithmeticRoth_55 (some 0) +
            lam * ((1 + s) * d - M) * arithmeticRoth_65 (some 0) := by rw [hx0, hw1, hm1, hg1]; linarith
        have b1Impl : τ (inlCastSucc_2 R 1) ≤ (1 + s) * lam * arithmeticRoth_45 d (some 1) - lam * ((1 + s) * d - M) * arithmeticRoth_55 (some 1) +
            lam * ((1 + s) * d - M) * arithmeticRoth_65 (some 1) := by rw [hx1, hw2Impl, hm2Impl, hg2]; linarith
        have b2Impl : τ (inlCastSucc_2 R 2) ≤ (1 + s) * lam * arithmeticRoth_45 d (some 2) - lam * ((1 + s) * d - M) * arithmeticRoth_55 (some 2) +
            lam * ((1 + s) * d - M) * arithmeticRoth_65 (some 2) := by rw [hx2, hPowIdentity_11, hMBound, hg3]; linarith
        fin_cases i <;> first | exact b0Impl | exact b1Impl | exact b2Impl
    · obtain ⟨Tn, powerSeries, T1, T2Impl, hTn, hT0Impl, coefficientNormInProof, hT2Impl, hEqImpl, ht, h1, hT⟩ := hmonImpl a ha
      rw [hT]
      simp only [hw0, hw1, hw2Impl, hPowIdentity_11, hm0, hm1, hm2Impl, hMBound, hg0, hg1, hg2, hg3]
      have hc : 0 ≤ lam * ((1 + s) * d - M) := mul_nonneg hlam (by linarith)
      have hc2Impl : 0 ≤ T2Impl - ((t : ℝ) - 1) := by linarith
      subst hEqImpl
      nlinarith [mul_nonneg hc hc2Impl]
  ·
    refine aevalMemSubmoduleDep_6 (ω := fun l => arithmeticRoth_55 l - arithmeticRoth_65 l) ?_ (depIffSupport_3.2 fun a ha => ?_)
    · rintro ⟨⟨_ | i, j⟩, hj⟩
      · refine depIffSupport_3.2 fun a _ => ?_
        show (arithmeticRoth_55 none - arithmeticRoth_65 none) * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n) ≤ _
        rw [hm0, hg0, sub_self, zero_mul]
        exact degreeNonneg (fun l => by unfold inlInProof_24; split_ifs <;> norm_num) a
      · refine depMemSubmoduleDep_26 (mul_le_mul_of_nonneg_right ?_ (valuePos_16 _).le)
        show arithmeticRoth_55 (some i) - arithmeticRoth_65 (some i) ≤ inlInProof_24 R (inlCastSucc_2 R i)
        have c0 : arithmeticRoth_55 (some 0) - arithmeticRoth_65 (some 0) ≤ inlInProof_24 R (inlCastSucc_2 R 0) := by rw [hx0, hm1, hg1]; simp [inlInProof_24]
        have c1 : arithmeticRoth_55 (some 1) - arithmeticRoth_65 (some 1) ≤ inlInProof_24 R (inlCastSucc_2 R 1) := by rw [hx1, hm2Impl, hg2]; simp [inlInProof_24]
        have c2 : arithmeticRoth_55 (some 2) - arithmeticRoth_65 (some 2) ≤ inlInProof_24 R (inlCastSucc_2 R 2) := by rw [hx2, hMBound, hg3]; simp [inlInProof_24]
        fin_cases i <;> first | exact c0 | exact c1 | exact c2
    · obtain ⟨Tn, powerSeries, T1, T2Impl, hTn, hT0Impl, coefficientNormInProof, hT2Impl, hEqImpl, ht, h1, hT⟩ := hmonImpl a ha
      rw [hT]
      simp only [hm0, hm1, hm2Impl, hMBound, hg0, hg1, hg2, hg3]
      linarith

end Arithmetic.Roth
