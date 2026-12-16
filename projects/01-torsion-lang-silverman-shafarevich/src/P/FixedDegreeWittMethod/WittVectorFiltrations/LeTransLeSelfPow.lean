import P.FixedDegreeWittMethod.WittVectorFiltrations.ArithmeticFixedDegreeCondition

noncomputable section
namespace Arithmetic.FixedDegree
open MvPolynomial ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials Arithmetic.V Arithmetic.V.GrowthSteps
open Arithmetic.WittVectorMethod.RationalPointInProof (MatrixCoeffCarrier mvPolynomialWittVector)
open Arithmetic.V.UniformlyEncardCondition (submoduleInProof_17 OfEquivEquivCondition)

private def depInProof_4 (p : ℕ) (m c : ℕ) (K : Type) [Field K] {S η : Type} [CommRing S]
    [Algebra K S] (w : η → WittVector p S) (n : ℤ) : Submodule K S :=
  submoduleInProof_17 p K (m + 1) w (c * n / p ^ m)

private def wittVector_38 (p m Γ : ℕ) {κ : Type} (v : elimInr fun _ : κ => m + 1) : ℤ :=
  (p : ℤ) ^ v.1.2 * (Γ - 2 * v.1.2)

private theorem monotoneLeDep (hSLImpl : UniformlyEncardCondition.PrimeCharPCondition_2) {p : ℕ} [Fact p.Prime] {m c : ℕ} {K S η : Type}
    [Field K] [CharP K p] [CommRing S] [Algebra K S] (w : η → WittVector p S) :
    Monotone (depInProof_4 p m c K w) ∧ (1 : S) ∈ depInProof_4 p m c K w 0 ∧
      ∀ a b, depInProof_4 p m c K w a * depInProof_4 p m c K w b ≤ depInProof_4 p m c K w (a + b) := by
  obtain ⟨hmono, h1, hmul, -⟩ := hSLImpl p K (m + 1) η S w
  have hp : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) m
  refine ⟨fun a b hab => hmono ?_, by simpa [depInProof_4] using h1, fun a b => ?_⟩
  · exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (by exact_mod_cast hab) (Nat.cast_nonneg c)) hp.le
  · refine Submodule.mul_le.2 fun y hy z hz => ?_
    have := hmul _ _ y z hy hz
    simp only [depInProof_4, Int.cast_add] at this ⊢
    convert this using 2
    ring

private def IsLocalRingIdealCondition (p : ℕ) (m Γ c : ℕ) (K : Type) [Field K] {S η κ : Type}
    [CommRing S] [Algebra K S] (w : η → WittVector p S) (γ : ℤ)
    (a : WittVector p (idealMvPowerSeries S fun _ : κ => m + 1)) : Prop :=
  ∀ j ≤ m, ∀ I, (a.coeff j).coeff I ∈
    depInProof_4 p m c K w (Finsupp.weight (wittVector_38 p m Γ) I - p ^ j * (γ - 2 * j))

section Graded
variable {p : ℕ} [Fact p.Prime] {m Γ c : ℕ} {K S η κ : Type} [Field K] [CharP K p] [CommRing S]
  [Algebra K S] {w : η → WittVector p S}

private theorem IsLocalRingIdealCondition.mono (hSLImpl : UniformlyEncardCondition.PrimeCharPCondition_2) {γ γ' : ℤ} (h : γ' ≤ γ)
    {a : WittVector p (idealMvPowerSeries S fun _ : κ => m + 1)} (ha : IsLocalRingIdealCondition p m Γ c K w γ a) :
    IsLocalRingIdealCondition p m Γ c K w γ' a := by
  intro j hj I
  refine (monotoneLeDep hSLImpl w).1 ?_ (ha j hj I)
  have : (0 : ℤ) ≤ (p : ℤ) ^ j := pow_nonneg (Int.natCast_nonneg p) j
  nlinarith

omit [CharP K p] in
private theorem wittVectorGtAdd_2 (γ : ℤ) :
    IsLocalRingIdealCondition p m Γ c K w γ (0 : WittVector p (idealMvPowerSeries S fun _ : κ => m + 1)) := by
  intro j _ I
  simp

private theorem wittVectorGtAdd (hSLImpl : UniformlyEncardCondition.PrimeCharPCondition_2) {n : ℕ} {D : ℝ} (hD : D ≤ c * n)
    {s : WittVector p S} (hs : OfEquivEquivCondition p K (m + 1) w D s) :
    IsLocalRingIdealCondition p m Γ c K w (-(n : ℤ)) (WittVector.map (C : S →+* idealMvPowerSeries S fun _ : κ => m + 1) s) := by
  classical
  intro j hj I
  rw [WittVector.map_coeff, coeff_C]
  split_ifs with hI
  · subst hI
    refine (SetLike.le_def.1 ((hSLImpl p K (m + 1) η S w).1 ?_)) (hs j (Nat.lt_succ_of_le hj))
    have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
    have hpmImpl : (0 : ℝ) < (p : ℝ) ^ m := pow_pos hp m
    simp only [map_zero, zero_sub, Int.cast_neg, Int.cast_mul, Int.cast_pow,
      Int.cast_natCast, Int.cast_sub, Int.cast_ofNat]
    have e : D * p ^ (j + 1) / p ^ (m + 1) = D * p ^ j / p ^ m := by
      rw [pow_succ, pow_succ]
      field_simp
    rw [e]
    refine div_le_div_of_nonneg_right ?_ hpmImpl.le
    have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    have hpj : (0 : ℝ) ≤ (p : ℝ) ^ j := pow_nonneg hp.le j
    have hc : (0 : ℝ) ≤ c := Nat.cast_nonneg c
    nlinarith [mul_le_mul_of_nonneg_right hD hpj, mul_nonneg (mul_nonneg hc hpj) hj0]
  · exact Submodule.zero_mem _

private theorem depInProof_34 (hSLImpl : UniformlyEncardCondition.PrimeCharPCondition_2) :
    IsLocalRingIdealCondition p m Γ c K w 0 (1 : WittVector p (idealMvPowerSeries S fun _ : κ => m + 1)) := by
  have h := wittVectorGtAdd (p := p) (m := m) (Γ := Γ) (c := c) (K := K) (w := w) (κ := κ) (n := 0)
    (D := 0) hSLImpl (by simp) (s := ((1 : ℤ) : WittVector p S)) ((hSLImpl p K (m + 1) η S w).2.2.2.2.1 1)
  simpa using h

private theorem sumMembership_11 (hSLImpl : UniformlyEncardCondition.PrimeCharPCondition_2) (hSub : PhaseSurjectiveSurjectivePhaseData) {ι : Type} (s : Finset ι)
    (γ : ℤ) (f : ι → WittVector p (idealMvPowerSeries S fun _ : κ => m + 1))
    (h : ∀ i ∈ s, IsLocalRingIdealCondition p m Γ c K w γ (f i)) : IsLocalRingIdealCondition p m Γ c K w γ (∑ i ∈ s, f i) := by
  classical
  obtain ⟨hmono, h1, hmul⟩ := monotoneLeDep (p := p) (m := m) (c := c) (K := K) hSLImpl w
  obtain ⟨haddImpl, -, -⟩ := hSub p m K S κ (depInProof_4 p m c K w) (wittVector_38 p m Γ) hmono h1 hmul
  induction s using Finset.induction_on with
  | empty => simpa using wittVectorGtAdd_2 (p := p) (m := m) (Γ := Γ) (c := c) (K := K) (w := w) γ
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (haddImpl _ _ _ (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))).1

private theorem prodMemRange (hSLImpl : UniformlyEncardCondition.PrimeCharPCondition_2) (hSub : PhaseSurjectiveSurjectivePhaseData) {ι : Type} (s : Finset ι)
    (γ : ι → ℤ) (f : ι → WittVector p (idealMvPowerSeries S fun _ : κ => m + 1))
    (h : ∀ i ∈ s, IsLocalRingIdealCondition p m Γ c K w (γ i) (f i)) :
    IsLocalRingIdealCondition p m Γ c K w (∑ i ∈ s, γ i) (∏ i ∈ s, f i) := by
  classical
  obtain ⟨hmono, h1, hmul⟩ := monotoneLeDep (p := p) (m := m) (c := c) (K := K) hSLImpl w
  obtain ⟨-, hprodImpl, -⟩ := hSub p m K S κ (depInProof_4 p m c K w) (wittVector_38 p m Γ) hmono h1 hmul
  induction s using Finset.induction_on with
  | empty => simpa using depInProof_34 (p := p) (m := m) (Γ := Γ) (c := c) (K := K) (w := w) hSLImpl
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    exact hprodImpl _ _ _ _ (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

private theorem rangeInProof_76 (hSLImpl : UniformlyEncardCondition.PrimeCharPCondition_2) (hSub : PhaseSurjectiveSurjectivePhaseData) {γ : ℤ}
    {a : WittVector p (idealMvPowerSeries S fun _ : κ => m + 1)} (ha : IsLocalRingIdealCondition p m Γ c K w γ a) (e : ℕ) :
    IsLocalRingIdealCondition p m Γ c K w (e * γ) (a ^ e) := by
  have h := prodMemRange (p := p) (m := m) (Γ := Γ) (c := c) (K := K) (w := w) hSLImpl hSub
    (Finset.range e) (fun _ => γ) (fun _ => a) (fun _ _ => ha)
  simpa using h

private theorem aevalIdentityGtAdd (hSLImpl : UniformlyEncardCondition.PrimeCharPCondition_2) (a : κ) :
    IsLocalRingIdealCondition p m Γ c K w (Γ : ℤ) (aevalIdentity p (fun _ : κ => m + 1) S a) := by
  classical
  intro j hj I
  simp only [aevalIdentity, WittVector.coeff_mk, Nat.lt_succ_of_le hj, dite_true, X, coeff_monomial]
  split_ifs with hI
  · subst hI
    have hw : ∀ v : elimInr fun _ : κ => m + 1,
        Finsupp.weight (wittVector_38 p m Γ) (Finsupp.single v 1) = wittVector_38 p m Γ v := fun v => by
      simp [Finsupp.weight_apply]
    erw [hw]
    simp only [wittVector_38, sub_self]
    simpa [depInProof_4] using (hSLImpl p K (m + 1) η S w).2.1
  · exact Submodule.zero_mem _
private theorem degreeMemSupport (hSLImpl : UniformlyEncardCondition.PrimeCharPCondition_2) (hSub : PhaseSurjectiveSurjectivePhaseData) (d : κ →₀ ℕ) :
    IsLocalRingIdealCondition p m Γ c K w (Γ * d.degree : ℤ)
      (∏ i ∈ d.support, aevalIdentity p (fun _ : κ => m + 1) S i ^ d i) := by
  have h := prodMemRange (p := p) (m := m) (Γ := Γ) (c := c) (K := K) (w := w) hSLImpl hSub d.support
    (fun i => (d i : ℤ) * Γ) _ fun i _ => rangeInProof_76 hSLImpl hSub (aevalIdentityGtAdd hSLImpl i) (d i)
  convert h using 1
  rw [Finsupp.degree_apply, Nat.cast_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring
end Graded

private theorem wittVectorGtAdd_3 (hSLImpl : UniformlyEncardCondition.PrimeCharPCondition_2) (hSub : PhaseSurjectiveSurjectivePhaseData) {p : ℕ}
    [Fact p.Prime] {m Γ c c' : ℕ} {K S ι η : Type} [Field K] [CharP K p] [CommRing S] [Algebra K S]
    {w : η → WittVector p S} (hΓ : 1 ≤ Γ) (hc : c' ≤ c) (x : Pt p ι S)
    (g : ι → MvPolynomial ι (WittVector p S)) (hx : ∀ l, OfEquivEquivCondition p K (m + 1) w c' (x l))
    (hg : ∀ l, (g l).coeff 0 = 0 ∧ ∀ a, OfEquivEquivCondition p K (m + 1) w (c * a.degree : ℕ) ((g l).coeff a))
    (l : ι) :
    IsLocalRingIdealCondition p m Γ c K w (-1) (WittVector.map C (x l) +
      eval₂Hom (WittVector.map C) (aevalIdentity p (fun _ : ι => m + 1) S) (g l)) := by
  classical
  obtain ⟨hmono, h1, hmul⟩ := monotoneLeDep (p := p) (m := m) (c := c) (K := K) hSLImpl w
  obtain ⟨haddImpl, hprodImpl, -⟩ := hSub p m K S ι (depInProof_4 p m c K w) (wittVector_38 p m Γ) hmono h1 hmul
  have hxl : IsLocalRingIdealCondition p m Γ c K w (-1) (WittVector.map (C : S →+* idealMvPowerSeries S fun _ : ι => m + 1) (x l)) := by
    simpa using wittVectorGtAdd (p := p) (m := m) (Γ := Γ) (K := K) (w := w) (κ := ι) (n := 1)
      (D := c') hSLImpl (by simpa using (Nat.cast_le.2 hc : (c' : ℝ) ≤ c)) (hx l)
  refine (haddImpl _ _ _ hxl ?_).1
  rw [coe_eval₂Hom, eval₂_eq]
  refine sumMembership_11 hSLImpl hSub _ _ _ fun a ha => ?_
  have ha0 : a ≠ 0 := fun h => (mem_support_iff.1 ha) (h ▸ (hg l).1)
  have hdegImpl : 1 ≤ a.degree :=
    Nat.one_le_iff_ne_zero.2 fun h => ha0 ((Finsupp.degree_eq_zero_iff a).1 h)
  have hcoefImpl := wittVectorGtAdd (p := p) (m := m) (Γ := Γ) (K := K) (w := w) (κ := ι) (n := a.degree)
    (D := ((c * a.degree : ℕ) : ℝ)) hSLImpl (by push_cast; rfl) ((hg l).2 a)
  refine IsLocalRingIdealCondition.mono hSLImpl ?_ (hprodImpl _ _ _ _ hcoefImpl (degreeMemSupport hSLImpl hSub a))
  have h1Impl : (1 : ℤ) ≤ a.degree := by exact_mod_cast hdegImpl
  have hLe_67 : (1 : ℤ) ≤ Γ := by exact_mod_cast hΓ
  nlinarith

private theorem finsuppLeMul {p : ℕ} [Fact p.Prime] {m : ℕ} {ι : Type} {k : ℝ}
    (I : ProjectiveVarietiesCondition fun _ : ι => m + 1) (h : asIdealEqP p 1 I ≤ k) :
    (Finsupp.weight (fun v : elimInr fun _ : ι => m + 1 => (p : ℤ) ^ v.1.2) I : ℝ) ≤ k * p ^ m := by
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  have hpmImpl : (0 : ℝ) < (p : ℝ) ^ m := pow_pos hp m
  have e : (Finsupp.weight (fun v : elimInr fun _ : ι => m + 1 => (p : ℤ) ^ v.1.2) I : ℝ) =
      asIdealEqP p 1 I * p ^ m := by
    simp only [asIdealEqP, natDegreeBound, Finsupp.weight_apply, Finsupp.sum, Int.cast_sum, Finset.sum_mul,
      Int.cast_mul, Int.cast_natCast, Int.cast_pow,
      nsmul_eq_mul, Pi.one_apply, one_mul]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [pow_succ, pow_succ]
    field_simp
  rw [e]
  exact mul_le_mul_of_nonneg_right h hpmImpl.le

private theorem finsuppBound_7 {p m : ℕ} {ι : Type} (I : ProjectiveVarietiesCondition fun _ : ι => m + 1) :
    -((2 * m + 1 : ℕ) : ℤ) * Finsupp.weight (fun v : elimInr fun _ : ι => m + 1 => (p : ℤ) ^ v.1.2) I ≤
      Finsupp.weight (fun v : elimInr fun _ : ι => m + 1 =>
        (p : ℤ) ^ v.1.2 * ((fun _ : ι => (-1 : ℤ)) v.1.1 - 2 * v.1.2)) I := by
  simp only [Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum, nsmul_eq_mul]
  refine Finset.sum_le_sum fun v _ => ?_
  have hj : v.1.2 < m + 1 := v.2
  have h0 : (0 : ℤ) ≤ (p : ℤ) ^ v.1.2 := pow_nonneg (Int.natCast_nonneg p) _
  have h1 : (0 : ℤ) ≤ (I v : ℤ) := Int.natCast_nonneg _
  have h2 : ((v.1.2 : ℕ) : ℤ) ≤ m := by exact_mod_cast Nat.lt_succ_iff.mp hj
  push_cast
  nlinarith [mul_nonneg h0 h1, mul_le_mul_of_nonneg_left h2 (mul_nonneg h0 h1)]

private theorem coeffMemDep_7 (hSLImpl : UniformlyEncardCondition.PrimeCharPCondition_2) (hSub : PhaseSurjectiveSurjectivePhaseData) {p : ℕ}
    [Fact p.Prime] {m Γ c k : ℕ} {K S ι κ η : Type} [Field K] [CharP K p] [CommRing S] [Algebra K S]
    {w : η → WittVector p S} (y : Pt p ι (idealMvPowerSeries S fun _ : κ => m + 1))
    (hy : ∀ l, IsLocalRingIdealCondition p m Γ c K w (-1) (y l)) (Q : MatrixCoeffCarrier K (m + 1) ι) (hQ : Q ∈ submoduleDep p _ K 1 k)
    (I : ProjectiveVarietiesCondition fun _ : κ => m + 1) :
    (ev K _ y Q).coeff I ∈ depInProof_4 p m c K w
      (Finsupp.weight (wittVector_38 p m Γ) I + (2 * m + 1 : ℕ) * k * p ^ m) := by
  classical
  obtain ⟨hmono, h1, hmul⟩ := monotoneLeDep (p := p) (m := m) (c := c) (K := K) hSLImpl w
  obtain ⟨-, -, hmonImpl⟩ := hSub p m K S κ (depInProof_4 p m c K w) (wittVector_38 p m Γ) hmono h1 hmul
  have hm := hmonImpl ι (fun _ => -1) _ hy
  rw [Q.as_sum, map_sum, coeff_sum]
  refine Submodule.sum_mem _ fun I' hI' => ?_
  rw [show monomial I' (Q.coeff I') = Q.coeff I' • monomial I' (1 : K) by
    rw [smul_monomial, smul_eq_mul, mul_one], map_smul, coeff_smul]
  refine Submodule.smul_mem _ _ (hmono ?_ (hm I' I))
  have hdegImpl : asIdealEqP p 1 I' ≤ k := hQ hI'
  have hw := finsuppLeMul I' hdegImpl
  have hw' : Finsupp.weight (fun v : elimInr fun _ : ι => m + 1 => (p : ℤ) ^ v.1.2) I' ≤ k * p ^ m := by
    exact_mod_cast hw
  have hn := finsuppBound_7 (p := p) I'
  have : (0 : ℤ) ≤ ((2 * m + 1 : ℕ) : ℤ) := Int.natCast_nonneg _
  nlinarith

private theorem indexEqFinsupp {p : ℕ} {m Γ : ℕ} {κ : Type} (hΓ : 2 * m ≤ Γ)
    (I : ProjectiveVarietiesCondition fun _ : κ => m + 1) :
    (index p m Γ I : ℤ) = Finsupp.weight (wittVector_38 p m Γ) I := by
  simp only [index, wittVector_38, Finsupp.weight_apply, Finsupp.sum, Nat.cast_sum, smul_eq_mul,
    Nat.cast_mul, Nat.cast_pow]
  refine Finset.sum_congr rfl fun v _ => ?_
  have hj : v.1.2 < m + 1 := v.2
  rw [Nat.cast_sub (by omega)]
  push_cast
  ring

theorem leTransLeSelfPow_2 : ArithmeticFixedDegreeCondition_29 := by
  intro hSLImpl hSub p _ m Γ θ c k T K S σ ν η _ _ _ _ _ _ _ _ ρ Q x g w I' hΓ hk hQ hx hg hI
  classical
  have hcCImpl : c ≤ (c + k + 2) ^ 4 :=
    le_trans (by omega) (Nat.le_self_pow (by norm_num) (c + k + 2))
  have hptImpl := wittVectorGtAdd_3 (Γ := Γ) (c := (c + k + 2) ^ 4) hSLImpl hSub (by omega) hcCImpl x g hx
    (fun l => ⟨(hg l).1, (hg l).2.1⟩)
  have hmem := coeffMemDep_7 hSLImpl hSub _ hptImpl Q hQ I'
  unfold depInProof_4 at hmem
  refine (hSLImpl p K (m + 1) η S w).1 ?_ hmem
  have hw : (Finsupp.weight (wittVector_38 p m Γ) I' : ℤ) + (2 * m + 1 : ℕ) * k * p ^ m ≤
      ((θ + k + 1 + (2 * m + 1) * k : ℕ) : ℤ) * p ^ m := by
    rw [← indexEqFinsupp (by omega)]
    have h : (index p m Γ I' : ℤ) ≤ ((θ + k + 1) * p ^ m : ℕ) := by exact_mod_cast hI
    push_cast at h ⊢
    nlinarith
  have hnum : θ + k + 1 + (2 * m + 1) * k ≤ (c + k + 2) ^ 2 := by nlinarith
  have hp : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) m
  have hLogLeR : (((Finsupp.weight (wittVector_38 p m Γ) I' : ℤ) + (2 * m + 1 : ℕ) * k * p ^ m : ℤ) : ℝ) ≤
      ((θ + k + 1 + (2 * m + 1) * k : ℕ) : ℝ) * p ^ m := by exact_mod_cast hw
  have hNumEqDen : ((θ + k + 1 + (2 * m + 1) * k : ℕ) : ℝ) ≤ ((c + k + 2) ^ 2 : ℕ) := by
    exact_mod_cast hnum
  rw [div_le_iff₀ hp]
  have hC : (0 : ℝ) ≤ (((c + k + 2) ^ 4 : ℕ) : ℝ) := Nat.cast_nonneg _
  calc (((c + k + 2) ^ 4 : ℕ) : ℝ) *
        (((Finsupp.weight (wittVector_38 p m Γ) I' : ℤ) + (2 * m + 1 : ℕ) * k * p ^ m : ℤ) : ℝ)
      ≤ (((c + k + 2) ^ 4 : ℕ) : ℝ) * (((c + k + 2) ^ 2 : ℕ) * p ^ m) :=
        mul_le_mul_of_nonneg_left (hLogLeR.trans (mul_le_mul_of_nonneg_right hNumEqDen hp.le)) hC
    _ = (((c + k + 2) ^ 6 : ℕ) : ℝ) * p ^ m := by push_cast; ring

end Arithmetic.FixedDegree
