module
public import P.EffectiveFunctionFields.BirationalPresentations.LiftCondition4

public section
namespace Arithmetic.CurveReduction.EffectiveFormImpl
open ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial

variable {p : ℕ}

private theorem mvPolynomialIdentity_7 {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) {L : Type}
    (y : L → A) (F : MvPolynomial L ℤ) : f (aeval y F) = aeval (fun l => f (y l)) F :=
  comp_aeval_apply y f.toIntAlgHom F

private theorem aevalIdentity_761 [Fact p.Prime] {S L : Type} [CommRing S]
    {y y' : L → WittVector p S}
    (h : ∀ l, ∀ i < 2, (y l).coeff i = (y' l).coeff i) (F : MvPolynomial L ℤ) {j : ℕ}
    (hj : j < 2) : (aeval y F).coeff j = (aeval y' F).coeff j := by
  have key : WittVector.truncate 2 (aeval y F) = WittVector.truncate 2 (aeval y' F) := by
    have hy : (fun l => WittVector.truncate 2 (y l)) = fun l => WittVector.truncate 2 (y' l) :=
      funext fun l => TruncatedWittVector.ext fun i => by
        simpa only [WittVector.coeff_truncate] using h l i i.2
    rw [mvPolynomialIdentity_7, mvPolynomialIdentity_7, hy]
  simpa only [WittVector.coeff_truncate] using
    congrArg (TruncatedWittVector.coeff (⟨j, hj⟩ : Fin 2)) key

private theorem icoEqPow [hp : Fact p.Prime] {R : Type} [CommRing R] (a b : R) :
    (p : R) * ∑ i ∈ Finset.Ico 1 p, ((-((p.choose i : ℤ) / p) : ℤ) : R) * (a ^ i * b ^ (p - i)) =
      a ^ p + b ^ p - (a + b) ^ p := by
  have htermImpl : ∀ i ∈ Finset.Ico 1 p, (p : R) * (((-((p.choose i : ℤ) / p) : ℤ) : R) *
      (a ^ i * b ^ (p - i))) = -(a ^ i * b ^ (p - i) * p.choose i) := by
    intro i hi
    rw [Finset.mem_Ico] at hi
    have hd : (p : ℤ) ∣ p.choose i := by
      exact_mod_cast hp.out.dvd_choose_self (by omega) hi.2
    have hc : (p : R) * (((p.choose i : ℤ) / p : ℤ) : R) = p.choose i := by
      exact_mod_cast congrArg (Int.cast (R := R)) (Int.mul_ediv_cancel' hd)
    rw [Int.cast_neg]
    linear_combination (-(a ^ i * b ^ (p - i))) * hc
  rw [Finset.mul_sum, Finset.sum_congr rfl htermImpl, add_pow, Finset.sum_range_succ,
    Finset.sum_range_eq_add_Ico _ hp.out.pos, Finset.sum_neg_distrib]
  simp only [pow_zero, Nat.sub_zero, Nat.choose_zero_right, Nat.sub_self, Nat.choose_self,
    Nat.cast_one, one_mul, mul_one]
  ring

private theorem mvPolynomialNeZero_24 [hp : Fact p.Prime] {σ : Type} : (p : MvPolynomial σ ℤ) ≠ 0 :=
  Nat.cast_ne_zero.2 hp.out.ne_zero

private theorem coeffIdentity_56 [Fact p.Prime] {S : Type} [CommRing S] (a b : WittVector p S) :
    (a + b).coeff 1 = a.coeff 1 + b.coeff 1 + ∑ i ∈ Finset.Ico 1 p,
      ((-((p.choose i : ℤ) / p) : ℤ) : S) * (a.coeff 0 ^ i * b.coeff 0 ^ (p - i)) := by
  have h : WittVector.wittAdd p 1 = X (0, 1) + X (1, 1) + ∑ i ∈ Finset.Ico 1 p,
      ((-((p.choose i : ℤ) / p) : ℤ) : MvPolynomial (Fin 2 × ℕ) ℤ) *
        (X (0, 0) ^ i * X (1, 0) ^ (p - i)) := by
    have hW := wittStructureInt_prop p (X 0 + X 1 : MvPolynomial (Fin 2) ℤ) 1
    change bind₁ (WittVector.wittAdd p) _ = _ at hW
    simp only [wittPolynomial_one, map_add, map_mul, map_pow, bind₁_X_right,
      rename_X, WittVector.wittAdd_zero, map_natCast] at hW
    apply mul_left_cancel₀ (mvPolynomialNeZero_24 (p := p))
    rw [mul_add, icoEqPow]
    linear_combination hW
  rw [WittVector.add_coeff, h]
  simp [WittVector.peval, Function.uncurry]

private theorem coeffIdentity_80 [Fact p.Prime] {S : Type} [CommRing S] (a b : WittVector p S) :
    (a * b).coeff 1 = a.coeff 0 ^ p * b.coeff 1 + a.coeff 1 * b.coeff 0 ^ p +
      p * (a.coeff 1 * b.coeff 1) := by
  have h : WittVector.wittMul p 1 = X (0, 0) ^ p * X (1, 1) + X (0, 1) * X (1, 0) ^ p +
      (p : MvPolynomial (Fin 2 × ℕ) ℤ) * (X (0, 1) * X (1, 1)) := by
    have hW := wittStructureInt_prop p (X 0 * X 1 : MvPolynomial (Fin 2) ℤ) 1
    change bind₁ (WittVector.wittMul p) _ = _ at hW
    simp only [wittPolynomial_one, map_add, map_mul, map_pow, bind₁_X_right,
      rename_X, WittVector.wittMul_zero, map_natCast] at hW
    apply mul_left_cancel₀ (mvPolynomialNeZero_24 (p := p))
    linear_combination hW
  rw [WittVector.mul_coeff, h]
  simp [WittVector.peval, Function.uncurry]

section degrees
variable {K ι : Type} [Field K] {dep : ι → ℕ} {ω : ι → ℝ}

private theorem mulMemSubmoduleDep_7 {a b : idealMvPowerSeries K dep} {g g' : ℝ} (ha : a ∈ submoduleDep p dep K ω g)
    (hb : b ∈ submoduleDep p dep K ω g') : a * b ∈ submoduleDep p dep K ω (g + g') := by
  classical
  rw [submoduleDep, mem_restrictSupport_iff] at ha hb ⊢
  intro m hm
  obtain ⟨x, hx, y, hy, rfl⟩ := Finset.mem_add.1 (support_mul a b hm)
  have hx' : asIdealEqP p ω x ≤ g := ha hx
  have hy' : asIdealEqP p ω y ≤ g' := hb hy
  change asIdealEqP p ω (x + y) ≤ g + g'
  rw [asIdealEqP, map_add]
  exact add_le_add hx' hy'

private theorem depMembership_5 (c : K) {g : ℝ} (hg : 0 ≤ g) : C c ∈ submoduleDep p dep K ω g := by
  classical
  rw [submoduleDep, mem_restrictSupport_iff]
  intro m hm
  have hm0 : m = 0 := by
    by_contra h
    exact mem_support_iff.1 hm (by rw [coeff_C, ite_eq_right_iff.2 fun h' => (h h'.symm).elim])
  subst hm0
  change asIdealEqP p ω 0 ≤ g
  rwa [asIdealEqP, map_zero]

private theorem depMembership_6 (v : elimInr dep) : (X v : idealMvPowerSeries K dep) ∈ submoduleDep p dep K ω (ω v.1.1 * natDegreeBound p v) := by
  classical
  rw [submoduleDep, mem_restrictSupport_iff, support_X]
  intro m hm
  rw [Finset.coe_singleton, Set.mem_singleton_iff] at hm
  subst hm
  change asIdealEqP p ω _ ≤ _
  simp [asIdealEqP, Finsupp.weight_apply]

private theorem powMemDep_4 {a : idealMvPowerSeries K dep} {g : ℝ} (ha : a ∈ submoduleDep p dep K ω g) (k : ℕ) :
    a ^ k ∈ submoduleDep p dep K ω (k * g) := by
  induction k with
  | zero => simpa using depMembership_5 (p := p) (dep := dep) (ω := ω) (1 : K) le_rfl
  | succ k ih =>
    rw [pow_succ]
    convert mulMemSubmoduleDep_7 ih ha using 2
    push_cast
    ring

private def CoeffSubmoduleDepCondition_2 (ω : ι → ℝ) (g : ℝ) (a : WittVector p (idealMvPowerSeries K dep)) : Prop :=
  a.coeff 0 ∈ submoduleDep p dep K ω (g / p) ∧ a.coeff 1 ∈ submoduleDep p dep K ω g

private theorem CoeffSubmoduleDepCondition_2.mono {g g' : ℝ} {a : WittVector p (idealMvPowerSeries K dep)}
    (ha : CoeffSubmoduleDepCondition_2 ω g a) (h : g ≤ g') : CoeffSubmoduleDepCondition_2 ω g' a := by
  have hmono : ∀ {c c' : ℝ}, c ≤ c' → submoduleDep p dep K ω c ≤ submoduleDep p dep K ω c' := fun hc =>
    restrictSupport_mono _ fun m hm => le_trans hm hc
  exact ⟨hmono (div_le_div_of_nonneg_right h (Nat.cast_nonneg p)) ha.1, hmono h ha.2⟩

variable [hp : Fact p.Prime]

private theorem wittVectorDep_2 (g : ℝ) :
    CoeffSubmoduleDepCondition_2 ω g (0 : WittVector p (idealMvPowerSeries K dep)) := by
  simp [CoeffSubmoduleDepCondition_2, WittVector.zero_coeff]

private theorem CoeffSubmoduleDepCondition_2.add {g : ℝ} {a b : WittVector p (idealMvPowerSeries K dep)}
    (ha : CoeffSubmoduleDepCondition_2 ω g a) (hb : CoeffSubmoduleDepCondition_2 ω g b) : CoeffSubmoduleDepCondition_2 ω g (a + b) := by
  refine ⟨by simpa [WittVector.add_coeff_zero] using add_mem ha.1 hb.1, ?_⟩
  rw [coeffIdentity_56]
  refine add_mem (add_mem ha.2 hb.2) (Submodule.sum_mem _ fun i hi => ?_)
  rw [Finset.mem_Ico] at hi
  rw [← zsmul_eq_mul]
  refine Submodule.smul_of_tower_mem _ _ ?_
  convert mulMemSubmoduleDep_7 (powMemDep_4 ha.1 i) (powMemDep_4 hb.1 (p - i)) using 2
  have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hp.out.ne_zero
  rw [← add_mul, ← Nat.cast_add, Nat.add_sub_cancel' hi.2.le, mul_div_cancel₀ _ hp0]

private theorem CoeffSubmoduleDepCondition_2.mul {g g' : ℝ} {a b : WittVector p (idealMvPowerSeries K dep)}
    (ha : CoeffSubmoduleDepCondition_2 ω g a) (hb : CoeffSubmoduleDepCondition_2 ω g' b) :
    CoeffSubmoduleDepCondition_2 ω (g + g') (a * b) := by
  have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hp.out.ne_zero
  have hpowImpl : ∀ {c : ℝ} {x : idealMvPowerSeries K dep}, x ∈ submoduleDep p dep K ω (c / p) → x ^ p ∈ submoduleDep p dep K ω c :=
    fun hx => by simpa [mul_div_cancel₀ _ hp0] using powMemDep_4 hx p
  refine ⟨by simpa [WittVector.mul_coeff_zero, add_div] using mulMemSubmoduleDep_7 ha.1 hb.1, ?_⟩
  rw [coeffIdentity_80, ← nsmul_eq_mul]
  exact add_mem (add_mem (mulMemSubmoduleDep_7 (hpowImpl ha.1) hb.2) (mulMemSubmoduleDep_7 ha.2 (hpowImpl hb.1)))
    (Submodule.smul_of_tower_mem _ _ (mulMemSubmoduleDep_7 ha.2 hb.2))

private theorem wittVectorDep_3 (c : ℤ) :
    CoeffSubmoduleDepCondition_2 ω 0 (c : WittVector p (idealMvPowerSeries K dep)) := by
  have hc : ∀ j, (c : WittVector p (idealMvPowerSeries K dep)).coeff j = C ((c : WittVector p K).coeff j) := by
    intro j
    rw [← map_intCast (WittVector.map (p := p) (algebraMap K (idealMvPowerSeries K dep))), WittVector.map_coeff,
      algebraMap_eq]
  rw [CoeffSubmoduleDepCondition_2, hc, hc, zero_div]
  exact ⟨depMembership_5 _ le_rfl, depMembership_5 _ le_rfl⟩

private theorem CoeffSubmoduleDepCondition_2.pow {g : ℝ} {a : WittVector p (idealMvPowerSeries K dep)}
    (ha : CoeffSubmoduleDepCondition_2 ω g a) (k : ℕ) : CoeffSubmoduleDepCondition_2 ω (k * g) (a ^ k) := by
  induction k with
  | zero => simpa using wittVectorDep_3 (p := p) (ω := ω) (dep := dep) 1
  | succ k ih =>
    rw [pow_succ]
    convert ih.mul ha using 2
    push_cast
    ring

private theorem sumMemProd_11 {α : Type} (s : Finset α) (g : α → ℝ)
    (a : α → WittVector p (idealMvPowerSeries K dep)) (h : ∀ i ∈ s, CoeffSubmoduleDepCondition_2 ω (g i) (a i)) :
    CoeffSubmoduleDepCondition_2 ω (∑ i ∈ s, g i) (∏ i ∈ s, a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using wittVectorDep_3 (p := p) (ω := ω) (dep := dep) 1
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i s)).mul
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

end degrees

variable {K ι : Type} [Field K]

private theorem aevalIdentityEqZero (l : ι) {j : ℕ} (hj : j < 2) :
    (aevalIdentity p (fun _ : ι => 2) K l).coeff j = X ⟨(l, j), hj⟩ := by
  simp only [aevalIdentity, WittVector.coeff_mk, hj, ↓reduceDIte]

variable [hp : Fact p.Prime]

private theorem aevalIdentityGt_10 (τ : ι → ℝ) (l : ι) :
    CoeffSubmoduleDepCondition_2 τ (τ l) (aevalIdentity p (fun _ : ι => 2) K l) := by
  have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hp.out.ne_zero
  refine ⟨?_, ?_⟩
  · rw [aevalIdentityEqZero l (j := 0) (by norm_num)]
    convert depMembership_6 (p := p) (K := K) (ω := τ) (dep := fun _ : ι => 2) ⟨(l, 0), by norm_num⟩
      using 2
    simp [natDegreeBound]
    field_simp
  · rw [aevalIdentityEqZero l (j := 1) (by norm_num)]
    convert depMembership_6 (p := p) (K := K) (ω := τ) (dep := fun _ : ι => 2) ⟨(l, 1), by norm_num⟩
      using 2
    simp [natDegreeBound, hp0]

private theorem supportLeMul (τ : ι → ℝ) {c : ℕ} {t : ℝ} (ht : 0 ≤ t) (hτ : ∀ l, τ l ≤ t)
    (f : MvPolynomial ι ℤ) (hc : f.totalDegree ≤ c) {m : ι →₀ ℕ} (hm : m ∈ f.support) :
    ∑ l ∈ m.support, (m l : ℝ) * τ l ≤ c * t :=
  calc ∑ l ∈ m.support, (m l : ℝ) * τ l ≤ ∑ l ∈ m.support, (m l : ℝ) * t :=
        Finset.sum_le_sum fun l _ => mul_le_mul_of_nonneg_left (hτ l) (Nat.cast_nonneg _)
    _ = (m.degree : ℝ) * t := by rw [← Finset.sum_mul, Finsupp.degree_apply, Nat.cast_sum]
    _ ≤ c * t :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast (le_totalDegree hm).trans hc) ht

private theorem keySupport_3 (τ : ι → ℝ) {c : ℕ} {t : ℝ} (ht : 0 ≤ t)
    (hτ : ∀ l, τ l ≤ t) (f : MvPolynomial ι ℤ) (hc : f.totalDegree ≤ c) :
    CoeffSubmoduleDepCondition_2 τ (c * t) (wittVector_20 p K f) := by
  classical
  have key : ∀ m ∈ f.support, CoeffSubmoduleDepCondition_2 τ (c * t)
      (aeval (aevalIdentity p (fun _ : ι => 2) K) (monomial m (f.coeff m))) := by
    intro m hm
    rw [aeval_monomial, algebraMap_int_eq, eq_intCast]
    refine ((wittVectorDep_3 _).mul (sumMemProd_11 m.support _ _
      fun l _ => (aevalIdentityGt_10 τ l).pow (m l))).mono ?_
    rw [zero_add]
    exact supportLeMul τ ht hτ f hc hm
  have hf : wittVector_20 p K f =
      ∑ m ∈ f.support, aeval (aevalIdentity p (fun _ : ι => 2) K) (monomial m (f.coeff m)) := by
    conv_lhs => rw [wittVector_20, as_sum f]
    exact map_sum _ _ _
  rw [hf]
  exact Finset.sum_induction _ _ (fun _ _ => CoeffSubmoduleDepCondition_2.add) (wittVectorDep_2 _) key

theorem keySupportFrobenius : PrimeCharPCondition_42 := by
  intro p _ K ι _ _ f
  refine ⟨fun c τ t hc ht hτ => keySupport_3 τ ht hτ f hc, ?_,
    fun S _ _ x j hj => ?_⟩
  · have hf := mvPolynomialIdentity_7 (frobenius (idealMvPowerSeries K fun _ : ι => 2) p)
      (fun l => (aevalIdentity p (fun _ : ι => 2) K l).coeff 0) f
    have h0 := mvPolynomialIdentity_7 (WittVector.constantCoeff (p := p) (R := idealMvPowerSeries K fun _ : ι => 2))
      (aevalIdentity p (fun _ : ι => 2) K) f
    simp only [frobenius_def, WittVector.constantCoeff_apply] at hf h0
    rw [mvPolynomialSubfield, wittVector_20, h0, hf, grpOver, ← algebraMap_int_eq, aeval_map_algebraMap]
    rw [show p ^ (2 - 1) = p by norm_num]
    congr 1
  · calc ev K (fun _ : ι => 2) x ((wittVector_20 p K f).coeff j)
        = (WittVector.map (ev K (fun _ : ι => 2) x).toRingHom (wittVector_20 p K f)).coeff j :=
          (WittVector.map_coeff _ _ _).symm
      _ = (aeval (fun l => WittVector.map (ev K (fun _ : ι => 2) x).toRingHom
            (aevalIdentity p (fun _ : ι => 2) K l)) f).coeff j := by rw [wittVector_20, mvPolynomialIdentity_7]
      _ = (aeval x f).coeff j := aevalIdentity_761 (fun l i hi => by
            rw [WittVector.map_coeff, aevalIdentityEqZero l hi]
            exact aeval_X (R := K) _ _) f hj

end Arithmetic.CurveReduction.EffectiveFormImpl
