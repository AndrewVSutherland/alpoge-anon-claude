module
public import P.EffectiveFunctionFields.BirationalPresentations.Shift

public section
namespace Arithmetic.CurveReduction.EffectiveFormImpl
open ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial

variable {p : ℕ} [Fact p.Prime]

private def wittVector_100 (S : Type) [CommRing S] : WittVector p S →+* S where
  toFun x := x.coeff 0
  map_one' := WittVector.one_coeff_zero _ _
  map_mul' := WittVector.mul_coeff_zero
  map_zero' := by simp
  map_add' := WittVector.add_coeff_zero

private theorem mvPolynomialIdentity_7 {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) {L : Type}
    (y : L → A) (F : MvPolynomial L ℤ) : f (aeval y F) = aeval (fun l => f (y l)) F :=
  comp_aeval_apply y f.toIntAlgHom F

private theorem icoEqPow {R : Type} [CommRing R] (a b : R) :
    (p : R) * ∑ i ∈ Finset.Ico 1 p, ((-((p.choose i : ℤ) / p) : ℤ) : R) * (a ^ i * b ^ (p - i)) =
      a ^ p + b ^ p - (a + b) ^ p := by
  have htermImpl : ∀ i ∈ Finset.Ico 1 p, (p : R) * (((-((p.choose i : ℤ) / p) : ℤ) : R) *
      (a ^ i * b ^ (p - i))) = -(a ^ i * b ^ (p - i) * p.choose i) := by
    intro i hi
    rw [Finset.mem_Ico] at hi
    have hd : (p : ℤ) ∣ p.choose i := by
      exact_mod_cast (Fact.out : p.Prime).dvd_choose_self (by omega) hi.2
    have hc : (p : R) * (((p.choose i : ℤ) / p : ℤ) : R) = p.choose i := by
      exact_mod_cast congrArg (Int.cast (R := R)) (Int.mul_ediv_cancel' hd)
    rw [Int.cast_neg]
    linear_combination (-(a ^ i * b ^ (p - i))) * hc
  rw [Finset.mul_sum, Finset.sum_congr rfl htermImpl, add_pow, Finset.sum_range_succ,
    Finset.sum_range_eq_add_Ico _ (Fact.out : p.Prime).pos, Finset.sum_neg_distrib]
  simp only [pow_zero, Nat.sub_zero, Nat.choose_zero_right, Nat.sub_self, Nat.choose_self,
    Nat.cast_one, one_mul, mul_one]
  ring

private theorem coeffIdentity_56 {S : Type} [CommRing S] (a b : WittVector p S) :
    (a + b).coeff 1 = a.coeff 1 + b.coeff 1 + ∑ i ∈ Finset.Ico 1 p,
      ((-((p.choose i : ℤ) / p) : ℤ) : S) * (a.coeff 0 ^ i * b.coeff 0 ^ (p - i)) := by
  have h : WittVector.wittAdd p 1 = X (0, 1) + X (1, 1) + ∑ i ∈ Finset.Ico 1 p,
      ((-((p.choose i : ℤ) / p) : ℤ) : MvPolynomial (Fin 2 × ℕ) ℤ) *
        (X (0, 0) ^ i * X (1, 0) ^ (p - i)) := by
    have hW := wittStructureInt_prop p (X 0 + X 1 : MvPolynomial (Fin 2) ℤ) 1
    change bind₁ (WittVector.wittAdd p) _ = _ at hW
    simp only [wittPolynomial_one, map_add, map_mul, map_pow, bind₁_X_right,
      rename_X, WittVector.wittAdd_zero, map_natCast] at hW
    apply mul_left_cancel₀ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero :
      (p : MvPolynomial (Fin 2 × ℕ) ℤ) ≠ 0)
    rw [mul_add, icoEqPow]
    linear_combination hW
  rw [WittVector.add_coeff, h]
  simp [WittVector.peval, Function.uncurry]

section weights
variable {K : Type} [Field K] {κ : Type} {dep : κ → ℕ} {ω : κ → ℝ}

private theorem depBound {γ γ' : ℝ} (h : γ ≤ γ') {Q : idealMvPowerSeries K dep} (hQ : Q ∈ submoduleDep p dep K ω γ) :
    Q ∈ submoduleDep p dep K ω γ' :=
  depIffSupport.2 fun a ha => (depIffSupport.1 hQ a ha).trans h

private theorem depMembership_6 (v : elimInr dep) : (X v : idealMvPowerSeries K dep) ∈ submoduleDep p dep K ω (ω v.1.1 * natDegreeBound p v) :=
  depIffSupport.2 fun a ha => by
    rw [support_X, Finset.mem_singleton] at ha
    rw [ha, asIdealEqP, Finsupp.weight_single, one_smul]

private theorem prodMemDep_3 {τ : Type} {f : τ → idealMvPowerSeries K dep} {w : τ → ℝ}
    (hf : ∀ i, f i ∈ submoduleDep p dep K ω (w i)) (e : τ → ℕ) (s : Finset τ) :
    ∏ i ∈ s, f i ^ e i ∈ submoduleDep p dep K ω (∑ i ∈ s, (e i : ℝ) * w i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using powMemDep (Submodule.zero_mem (submoduleDep p dep K ω 0)) 0
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact mulMemDep (powMemDep (hf i) (e i)) ih

private theorem aevalMemDep {κ' : Type} {naturalInProof_37 : κ' → ℕ} {ω' : κ' → ℝ}
    {g : elimInr dep → idealMvPowerSeries K naturalInProof_37} (hg : ∀ v, g v ∈ submoduleDep p naturalInProof_37 K ω' (ω v.1.1 * natDegreeBound p v)) {Q : idealMvPowerSeries K dep}
    {γ : ℝ} (hQ : Q ∈ submoduleDep p dep K ω γ) : aeval g Q ∈ submoduleDep p naturalInProof_37 K ω' γ := by
  rw [Q.as_sum, map_sum]
  refine Submodule.sum_mem _ fun a ha => ?_
  rw [aeval_monomial, ← Algebra.smul_def, Finsupp.prod]
  refine Submodule.smul_mem _ _ (depBound ?_ (prodMemDep_3 hg a a.support))
  refine le_of_eq_of_le ?_ (depIffSupport.1 hQ a ha)
  simp [asIdealEqP, Finsupp.weight_apply, Finsupp.sum]

private theorem aevalMemSubmoduleDep_7 {σ : Type} [Fintype σ] {g : σ → idealMvPowerSeries K dep} {w : σ → ℝ}
    (hg : ∀ e, g e ∈ submoduleDep p dep K ω (w e)) {f : MvPolynomial σ ℤ} {γ : ℝ}
    (hf : ∀ m ∈ f.support, ∑ e, (m e : ℝ) * w e ≤ γ) : aeval g f ∈ submoduleDep p dep K ω γ := by
  rw [f.as_sum, map_sum]
  refine Submodule.sum_mem _ fun m hm => ?_
  rw [aeval_monomial, Finsupp.prod_fintype _ _ fun _ => pow_zero _, eq_intCast, ← zsmul_eq_mul]
  exact zsmul_mem (depBound (hf m hm) (prodMemDep_3 hg m Finset.univ)) _

private theorem sumMemIco_2 {u w : idealMvPowerSeries K dep} {b : ℝ} (hu : u ∈ submoduleDep p dep K ω b)
    (hw : w ∈ submoduleDep p dep K ω b) : ∑ i ∈ Finset.Ico 1 p,
      ((-((p.choose i : ℤ) / p) : ℤ) : idealMvPowerSeries K dep) * (u ^ i * w ^ (p - i)) ∈
        submoduleDep p dep K ω (p * b) := by
  refine Submodule.sum_mem _ fun i hi => ?_
  rw [← zsmul_eq_mul]
  refine zsmul_mem (depBound (le_of_eq ?_) (mulMemDep (powMemDep hu i) (powMemDep hw (p - i)))) _
  rw [Nat.cast_sub (Finset.mem_Ico.1 hi).2.le]
  ring

private theorem castNeZeroOutEq_3 {v : elimInr fun _ : κ => 2} (hvImpl : v.1.2 = 0) : natDegreeBound p v = 1 / p := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  simp only [natDegreeBound, hvImpl, zero_add, pow_one]
  field_simp

private theorem oneIdentity_304 {v : elimInr fun _ : κ => 2} (hvImpl : v.1.2 = 1) : natDegreeBound p v = 1 := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  simp only [natDegreeBound, hvImpl]
  field_simp

private theorem aevalIdentityMemSubmoduleDep_5 (v : elimInr fun _ : κ => 2) :
    (aevalIdentity p (fun _ : κ => 2) K v.1.1).coeff v.1.2 ∈ submoduleDep p _ K ω (ω v.1.1 * natDegreeBound p v) := by
  obtain ⟨⟨l, i⟩, hi⟩ := v
  have hi' : i < 2 := hi
  simp only [aevalIdentity, WittVector.coeff_mk, hi', dite_true]
  exact depMembership_6 _

end weights

section shift
variable {ι κ : Type} [Fintype ι] [Fintype κ] {c : ℕ} {τ : ι → ℝ} {t₀ s : ℝ}

variable (κ) in
private def elimInProof_158 (τ : ι → ℝ) (c : ℕ) (t₀ s : ℝ) : ι ⊕ Option κ → ℝ :=
  Sum.elim τ fun e => e.elim s fun _ => -(2 * s + c * t₀)

private theorem elimNonpos (ht : 0 ≤ t₀) (hs : 0 ≤ s) (hτ : ∀ l, τ l ≤ t₀)
    {m : ι ⊕ Option κ →₀ ℕ} (hvImpl : m (.inr none) ≤ 2 * ∑ i, m (.inr (some i)))
    (hx : ∑ l, m (.inl l) ≤ c * ∑ i, m (.inr (some i))) :
    ∑ e, (m e : ℝ) * Sum.elim τ (fun e => e.elim s fun _ => -(2 * s + c * t₀)) e ≤ 0 := by
  rw [Fintype.sum_sum_type, Fintype.sum_option]
  simp only [Sum.elim_inl, Sum.elim_inr, Option.elim_none, Option.elim_some, ← Finset.sum_mul]
  have hτ' : ∑ l, (m (.inl l) : ℝ) * τ l ≤ (∑ l, (m (.inl l) : ℝ)) * t₀ := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun l _ => mul_le_mul_of_nonneg_left (hτ l) (Nat.cast_nonneg _)
  have hv' : (m (.inr none) : ℝ) ≤ 2 * ∑ i, (m (.inr (some i)) : ℝ) := by exact_mod_cast hvImpl
  have hx' : ∑ l, (m (.inl l) : ℝ) ≤ c * ∑ i, (m (.inr (some i)) : ℝ) := by exact_mod_cast hx
  nlinarith [mul_le_mul_of_nonneg_right hx' ht, mul_le_mul_of_nonneg_right hv' hs]

variable (S : NormedAddCommGroupInnerProduct_4 ι κ c p) (K : Type) [Field K]

private theorem coeffMemSubmoduleDep_19 (ht : 0 ≤ t₀) (hs : 0 ≤ s) (hτ : ∀ l, τ l ≤ t₀) (l : ι) :
    (wittVector_20 p K (S.η l)).coeff 0 ∈
      submoduleDep p _ K (elimInProof_158 κ τ c t₀ s) 0 := by
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  change wittVector_100 _ (aeval _ (S.η l)) ∈ _
  rw [mvPolynomialIdentity_7]
  refine aevalMemSubmoduleDep_7 (w := fun e => elimInProof_158 κ τ c t₀ s e / p)
    (fun e => ?_) fun m hm => ?_
  · have h := aevalIdentityMemSubmoduleDep_5 (p := p) (K := K) (ω := elimInProof_158 κ τ c t₀ s)
      (Subtype.mk (e, 0) (by norm_num))
    rw [castNeZeroOutEq_3 (p := p) (κ := ι ⊕ Option κ) (v := Subtype.mk (e, 0) (by norm_num)) rfl,
      mul_one_div] at h
    exact h
  · obtain ⟨-, hvImpl, hx⟩ := S.support l m hm
    simp_rw [← mul_div_assoc, ← Finset.sum_div]
    exact div_nonpos_of_nonpos_of_nonneg (elimNonpos ht hs hτ hvImpl hx) hp.le

private theorem aevalIdentityMemSubmoduleDep_6 (ht : 0 ≤ t₀) (hs : 0 ≤ s) (hτ : ∀ l, 0 ≤ τ l ∧ τ l ≤ t₀)
    (v : elimInr fun _ : ι => 2) :
    (aevalIdentity p (fun _ : ι ⊕ Option κ => 2) K (.inl v.1.1) +
      WittVector.teichmuller p ((wittVector_20 p K (S.η v.1.1)).coeff 0)).coeff v.1.2 ∈
        submoduleDep p _ K (elimInProof_158 κ τ c t₀ s) (τ v.1.1 * natDegreeBound p v) := by
  have hη := coeffMemSubmoduleDep_19 S K ht hs (fun l => (hτ l).2) v.1.1
  obtain ⟨⟨l, j⟩, hj⟩ := v
  have hl := (hτ l).1
  have hX : ∀ (i : ℕ) (hi : i < 2), (aevalIdentity p (fun _ : ι ⊕ Option κ => 2) K (.inl l)).coeff i ∈
      submoduleDep p _ K (elimInProof_158 κ τ c t₀ s)
        (τ l * natDegreeBound (dep := fun _ : ι => 2) p (Subtype.mk (l, i) hi)) := fun i hi => by
    have h := aevalIdentityMemSubmoduleDep_5 (p := p) (K := K) (ω := elimInProof_158 κ τ c t₀ s)
      (Subtype.mk (Sum.inl l, i) hi)
    simp only [elimInProof_158, Sum.elim_inl] at h
    exact h
  have hj : j < 2 := hj
  interval_cases j
  · rw [WittVector.add_coeff_zero, WittVector.teichmuller_coeff_zero]
    exact add_mem (hX 0 hj) (depBound (mul_nonneg hl (valuePos_16 _).le) hη)
  · rw [coeffIdentity_56, WittVector.teichmuller_coeff_pos p _ 1 one_pos, add_zero,
      WittVector.teichmuller_coeff_zero]
    refine add_mem (hX 1 hj) (depBound (le_of_eq ?_) (sumMemIco_2 (hX 0 (by norm_num))
      (depBound (mul_nonneg hl (valuePos_16 _).le) hη)))
    rw [castNeZeroOutEq_3 (p := p) (κ := ι) (v := Subtype.mk (l, 0) (by norm_num)) rfl,
      oneIdentity_304 (p := p) (κ := ι) (v := Subtype.mk (l, 1) hj) rfl]
    have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
    field_simp

end shift

theorem arithmeticEffectiveForm_28 : SubmoduleDepShiftCondition := by
  intro ι κ _ _ c p _ S K _ _ τ t₀ s γ ht hs hτ A hA
  exact aevalMemDep (aevalIdentityMemSubmoduleDep_6 S K ht hs hτ) hA

end Arithmetic.CurveReduction.EffectiveFormImpl
