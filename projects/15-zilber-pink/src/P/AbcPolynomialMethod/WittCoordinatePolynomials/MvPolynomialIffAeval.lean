module
public import P.AbcPolynomialMethod.WittCoordinatePolynomials.PderivEqZero
public import Q.WittVectorsAndTensors.WittAuxiliaryPolynomial.ArithmeticAction2

@[expose] public section

noncomputable section
namespace ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ}

private theorem castPosOutLt : (0 : ℝ) < p := by
  exact_mod_cast (Fact.out : p.Prime).pos
omit [Fact p.Prime] in
private theorem finsuppEqMul (ω : ι → ℝ) (v : elimInr dep) (k : ℕ) :
    asIdealEqP p ω (Finsupp.single v k) = k * (ω v.1.1 * natDegreeBound p v) := by
  simp [asIdealEqP, Finsupp.weight_single]
omit [Fact p.Prime] in
private theorem depEqZero_3 (ω : ι → ℝ) : asIdealEqP p ω (0 : ProjectiveVarietiesCondition dep) = 0 := by
  simp [asIdealEqP]
omit [Fact p.Prime] in
private theorem supportIdentity_6 (ω : ι → ℝ) (a : ProjectiveVarietiesCondition dep) :
    asIdealEqP p ω a = ∑ v ∈ a.support, (a v : ℝ) * (ω v.1.1 * natDegreeBound p v) := by
  simp [asIdealEqP, Finsupp.weight_apply, Finsupp.sum]
omit [Fact p.Prime] in
private theorem addIdentity_111 (ω₁ ω₂ : ι → ℝ) (a : ProjectiveVarietiesCondition dep) :
    asIdealEqP p (fun l => ω₁ l + ω₂ l) a = asIdealEqP p ω₁ a + asIdealEqP p ω₂ a := by
  simp [supportIdentity_6, add_mul, mul_add, Finset.sum_add_distrib]
omit [Fact p.Prime] in
private theorem depEqZero [DecidableEq ι] (l : ι) : mapDomainEqDegree p (0 : ProjectiveVarietiesCondition dep) l = 0 := by
  simp [mapDomainEqDegree]
omit [Fact p.Prime] in
private theorem addIdentity_15 [DecidableEq ι] (a b : ProjectiveVarietiesCondition dep) (l : ι) : mapDomainEqDegree p (a + b) l = mapDomainEqDegree p a l + mapDomainEqDegree p
    b l := by
  simp [mapDomainEqDegree]
omit [Fact p.Prime] in
private theorem finsuppEqSingle [DecidableEq ι] (v : elimInr dep) (k : ℕ) (l : ι) :
    mapDomainEqDegree p (Finsupp.single v k) l = if v.1.1 = l then k * p ^ v.1.2 else 0 := by
  simp [mapDomainEqDegree, Finsupp.weight_single, smul_ite]
theorem valuePos_16 (v : elimInr dep) : 0 < natDegreeBound p v := by
  exact div_pos (pow_pos castPosOutLt _) (pow_pos castPosOutLt _)
theorem oneBound_93 (v : elimInr dep) : natDegreeBound p v ≤ 1 := by
  exact div_le_one_of_le₀ (pow_le_pow_right₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt.le) v.2)
    (pow_pos castPosOutLt _).le
theorem mLeAdd (ω : ι → ℝ) (a b : ProjectiveVarietiesCondition dep) : asIdealEqP p ω (a + b) = asIdealEqP p ω a + asIdealEqP p ω b := by
  simp [asIdealEqP]
theorem degreeNonneg {ω : ι → ℝ} (h : ∀ l, 0 ≤ ω l) (a : ProjectiveVarietiesCondition dep) : 0 ≤ asIdealEqP p ω a := by
  rw [supportIdentity_6]
  exact Finset.sum_nonneg fun v _ => mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (h _) (valuePos_16 v).le)
theorem supportIdentitySumLeSumLe {ω ω' : ι → ℝ} (h : ∀ l, ω l ≤ ω' l) (a : ProjectiveVarietiesCondition dep) : asIdealEqP p ω a ≤ asIdealEqP p ω' a := by
  simp only [supportIdentity_6]
  exact Finset.sum_le_sum fun v _ =>
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (h _) (valuePos_16 v).le) (Nat.cast_nonneg _)
private theorem finsuppEqSum_30 {R : Type} [CommSemiring R] [Fintype ι] [DecidableEq ι] (c : ι → R)
    (a : ProjectiveVarietiesCondition dep) :
    Finsupp.weight (fun v : elimInr dep => c v.1.1 * (p : R) ^ v.1.2) a = ∑ l, c l * (mapDomainEqDegree p a l : R) :=
      by
  induction a using Finsupp.induction_linear with
  | zero => simp [depEqZero]
  | add a b ha hb => simp [addIdentity_15, ha, hb, mul_add, Finset.sum_add_distrib]
  | single v k => simp [finsuppEqSingle, Finsupp.weight_single] <;> ring
theorem depIdentity [Fintype ι] [DecidableEq ι] (ω : ι → ℝ) (a : ProjectiveVarietiesCondition dep) :
    asIdealEqP p ω a = ∑ l, ω l * ((mapDomainEqDegree p a l : ℝ) * p / (p : ℝ) ^ dep l) := by
  rw [asIdealEqP, show (fun v : elimInr dep => ω v.1.1 * natDegreeBound p v) =
      fun v => ω v.1.1 * p / p ^ dep v.1.1 * (p : ℝ) ^ v.1.2 from funext fun v => by
        rw [natDegreeBound, pow_succ]; ring, finsuppEqSum_30 (fun l => ω l * p / p ^ dep l)]
  exact Finset.sum_congr rfl fun _ _ => by ring
theorem depBound_4 [Finite ι] (γ : ℝ) : {a : ProjectiveVarietiesCondition dep | asIdealEqP p 1 a ≤ γ}.Finite := by
  classical
  refine (Set.finite_Iic (Finsupp.equivFunOnFinite.symm fun v => ⌈γ / natDegreeBound p v⌉₊)).subset
    fun a ha => Finsupp.le_def.2 fun v => ?_
  have h : (a v : ℝ) * natDegreeBound p v ≤ asIdealEqP p 1 a := by
    simp only [asIdealEqP, Finsupp.weight_eq_sum, Pi.one_apply, one_mul, nsmul_eq_mul]
    exact Finset.single_le_sum (fun u _ => mul_nonneg (Nat.cast_nonneg _) (valuePos_16 u).le)
      (Finset.mem_univ v)
  exact_mod_cast ((le_div_iff₀ (valuePos_16 v)).2 (h.trans ha)).trans (Nat.le_ceil _)
section ring
variable {K : Type} [CommRing K] {ω : ι → ℝ} {γ γ' : ℝ} {Q R : idealMvPowerSeries K dep}

theorem depIffSupport : Q ∈ submoduleDep p dep K ω γ ↔ ∀ a ∈ Q.support, asIdealEqP p ω a ≤ γ := Iff.rfl
theorem depIffSupport_4 : Q ∈ submoduleDep_6 p dep K ω γ ↔ ∀ a ∈ Q.support, asIdealEqP p ω a < γ := Iff.rfl
theorem depIffSupport_3 : Q ∈ submoduleDep_3 p dep K ω γ ↔ ∀ a ∈ Q.support, γ ≤ asIdealEqP p ω a := Iff.rfl
theorem depIffSupport_5 : Q ∈ submoduleDep_7 p dep K ω γ ↔ ∀ a ∈ Q.support, γ < asIdealEqP p ω a := Iff.rfl
theorem depIffSupport_2 : Q ∈ submoduleDep_2 p dep K ω γ ↔ ∀ a ∈ Q.support, asIdealEqP p ω a = γ := Iff.rfl
theorem supportEqAdd {a : ProjectiveVarietiesCondition dep} (ha : a ∈ (Q * R).support) :
    ∃ b ∈ Q.support, ∃ c ∈ R.support, a = b + c := by
  classical
  obtain ⟨b, hb, c, hc, e⟩ := Finset.mem_add.1 (support_mul Q R ha)
  exact ⟨b, hb, c, hc, e.symm⟩
theorem mulMemDep (h : Q ∈ submoduleDep p dep K ω γ) (h' : R ∈ submoduleDep p dep K ω γ') : Q * R ∈ submoduleDep p dep K ω (γ +
    γ') := by
  refine depIffSupport.2 fun a ha => ?_
  obtain ⟨b, hb, c, hc, rfl⟩ := supportEqAdd ha
  rw [mLeAdd]; linarith [depIffSupport.1 h b hb, depIffSupport.1 h' c hc]
theorem mulMemDep_9 (h : Q ∈ submoduleDep p dep K ω γ) (h' : R ∈ submoduleDep_6 p dep K ω γ') : Q * R ∈ submoduleDep_6 p dep K ω
    (γ + γ') := by
  refine depIffSupport_4.2 fun a ha => ?_
  obtain ⟨b, hb, c, hc, rfl⟩ := supportEqAdd ha
  rw [mLeAdd]; linarith [depIffSupport.1 h b hb, depIffSupport_4.1 h' c hc]
theorem mulMemDep_4 (h : Q ∈ submoduleDep_3 p dep K ω γ) (h' : R ∈ submoduleDep_3 p dep K ω γ') : Q * R ∈ submoduleDep_3 p dep K ω (γ +
    γ') := by
  refine depIffSupport_3.2 fun a ha => ?_
  obtain ⟨b, hb, c, hc, rfl⟩ := supportEqAdd ha
  rw [mLeAdd]; linarith [depIffSupport_3.1 h b hb, depIffSupport_3.1 h' c hc]
theorem mulMemDep_6 (h : Q ∈ submoduleDep_7 p dep K ω γ) (h' : R ∈ submoduleDep_3 p dep K ω γ') : Q * R ∈ submoduleDep_7 p dep K ω
    (γ + γ') := by
  refine depIffSupport_5.2 fun a ha => ?_
  obtain ⟨b, hb, c, hc, rfl⟩ := supportEqAdd ha
  rw [mLeAdd]; linarith [depIffSupport_5.1 h b hb, depIffSupport_3.1 h' c hc]
theorem mulMemDep_3 (h : Q ∈ submoduleDep_2 p dep K ω γ) (h' : R ∈ submoduleDep_2 p dep K ω γ') : Q * R ∈ submoduleDep_2 p dep K ω (γ +
    γ') := by
  refine depIffSupport_2.2 fun a ha => ?_
  obtain ⟨b, hb, c, hc, rfl⟩ := supportEqAdd ha
  rw [mLeAdd]; linarith [depIffSupport_2.1 h b hb, depIffSupport_2.1 h' c hc]
omit [Fact p.Prime] in
private theorem valueEqZero_480 {a : ProjectiveVarietiesCondition dep} (ha : a ∈ (1 : idealMvPowerSeries K dep).support) : asIdealEqP p ω a
    = 0 := by
  classical
  rw [mem_support_iff, coeff_one] at ha
  split_ifs at ha with h
  exacts [h ▸ depEqZero_3 ω, absurd rfl ha]
theorem powMemDep (h : Q ∈ submoduleDep p dep K ω γ) (k : ℕ) : Q ^ k ∈ submoduleDep p dep K ω (k * γ) := by
  induction k with
  | zero =>
    rw [pow_zero, Nat.cast_zero, zero_mul]
    exact depIffSupport.2 fun a ha => (valueEqZero_480 ha).le
  | succ k ih => rw [pow_succ, Nat.cast_succ, add_mul, one_mul]; exact mulMemDep ih h
theorem powMemDep_5 (h : Q ∈ submoduleDep_3 p dep K ω γ) (k : ℕ) : Q ^ k ∈ submoduleDep_3 p dep K ω (k * γ) := by
  induction k with
  | zero =>
    rw [pow_zero, Nat.cast_zero, zero_mul]
    exact depIffSupport_3.2 fun a ha => (valueEqZero_480 ha).ge
  | succ k ih => rw [pow_succ, Nat.cast_succ, add_mul, one_mul]; exact mulMemDep_4 ih h
theorem powMemDep_2 (h : Q ∈ submoduleDep_2 p dep K ω γ) (k : ℕ) : Q ^ k ∈ submoduleDep_2 p dep K ω (k * γ) := by
  induction k with
  | zero =>
    rw [pow_zero, Nat.cast_zero, zero_mul]
    exact depIffSupport_2.2 fun a ha => valueEqZero_480 ha
  | succ k ih => rw [pow_succ, Nat.cast_succ, add_mul, one_mul]; exact mulMemDep_3 ih h
variable [Fintype ι] [DecidableEq ι]

private theorem subIdentity_176 {I a : ProjectiveVarietiesCondition dep} (ha : a ∈ (D p K I Q).support) (ω : ι → ℝ) :
    ∃ b ∈ Q.support, asIdealEqP p ω a = asIdealEqP p ω b - asIdealEqP p ω I := by
  obtain ⟨b, hb, e⟩ := addIdentity_12 ha
  refine ⟨b, hb, ?_⟩
  simp only [depIdentity, e, Pi.add_apply, Nat.cast_add, add_mul, add_div, mul_add,
    Finset.sum_add_distrib]
  ring
private theorem existsSupport_2 (hω : ∀ l, 0 ≤ ω l) {y : Pt p ι K} {a : ProjectiveVarietiesCondition dep} (ha : a ∈ (algebraicIndependentEqZero dep K y
    Q).support) :
    ∃ b ∈ Q.support, asIdealEqP p ω a ≤ asIdealEqP p ω b := by
  obtain ⟨b, hb, h, -⟩ := existsSupport ha
  refine ⟨b, hb, ?_⟩
  simp only [depIdentity]
  exact Finset.sum_le_sum fun l _ => by have := h l; gcongr; exact hω l
private theorem existsSupport_3 {y : Pt p ι K} (hy : ∀ l, ω l ≠ 0 → y l = 0) {a : ProjectiveVarietiesCondition dep}
    (ha : a ∈ (algebraicIndependentEqZero dep K y Q).support) : ∃ b ∈ Q.support, asIdealEqP p ω a = asIdealEqP p ω b := by
  obtain ⟨b, hb, -, e⟩ := existsSupport ha
  refine ⟨b, hb, ?_⟩
  simp only [depIdentity]
  refine Finset.sum_congr rfl fun l _ => ?_
  rcases eq_or_ne (ω l) 0 with h | h
  · simp [h]
  · rw [e l (hy l h)]
theorem depMembership (I : ProjectiveVarietiesCondition dep) (h : Q ∈ submoduleDep p dep K ω γ) : D p K I Q ∈ submoduleDep p dep K ω (γ - asIdealEqP p ω I)
    := by
  refine depIffSupport.2 fun a ha => ?_
  obtain ⟨b, hb, e⟩ := subIdentity_176 ha ω
  rw [e]; linarith [depIffSupport.1 h b hb]
theorem depMembership_10 (I : ProjectiveVarietiesCondition dep) (h : Q ∈ submoduleDep_2 p dep K ω γ) : D p K I Q ∈ submoduleDep_2 p dep K ω (γ - asIdealEqP p ω I)
    := by
  refine depIffSupport_2.2 fun a ha => ?_
  obtain ⟨b, hb, e⟩ := subIdentity_176 ha ω
  rw [e]; linarith [depIffSupport_2.1 h b hb]
theorem depMembership_16 (hω : ∀ l, 0 ≤ ω l) (y : Pt p ι K) (h : Q ∈ submoduleDep_6 p dep K ω γ) : algebraicIndependentEqZero dep K y Q ∈ submoduleDep_6 p
    dep K ω γ := by
  refine depIffSupport_4.2 fun a ha => ?_
  obtain ⟨b, hb, e⟩ := existsSupport_2 hω ha
  linarith [depIffSupport_4.1 h b hb]

omit [Fintype ι] [DecidableEq ι] in
private theorem depIff_7 {y : Pt p ι K} : Q ∈ submoduleDep_4 dep K y ω γ ↔ algebraicIndependentEqZero dep K y Q ∈ submoduleDep_7 p dep K ω
    γ := Iff.rfl
theorem depEqZero_2 {y : Pt p ι K} :
    Q ∈ submoduleDep_4 dep K y ω γ ↔ ∀ I : ProjectiveVarietiesCondition dep, asIdealEqP p ω I ≤ γ → ev K dep y (D p K I Q) = 0 := by
  simp only [depIff_7, depIffSupport_5, mem_support_iff, ← depIdentity_14, ← not_le, ne_eq, not_imp_not]
theorem depIdentity_9 : submoduleDep_4 dep K (0 : Pt p ι K) ω γ = submoduleDep_7 p dep K ω γ := by
  ext; simp [depIff_7, depEqAlgHom]
theorem mulMemDep_5 (hω : ∀ l, 0 ≤ ω l) {y : Pt p ι K} (h : Q ∈ submoduleDep_4 dep K y ω γ) (R : idealMvPowerSeries K dep) :
    Q * R ∈ submoduleDep_4 dep K y ω γ := by
  rw [depIff_7, map_mul, ← add_zero γ]
  exact mulMemDep_6 h (depIffSupport_3.2 fun a _ => degreeNonneg hω a)
theorem depMembership_14 {y : Pt p ι K} (I : ProjectiveVarietiesCondition dep) (h : Q ∈ submoduleDep_4 dep K y ω γ) :
    D p K I Q ∈ submoduleDep_4 dep K y ω (γ - asIdealEqP p ω I) := by
  rw [depIff_7, depIdentity_38]
  refine depIffSupport_5.2 fun a ha => ?_
  obtain ⟨b, hb, e⟩ := subIdentity_176 ha ω
  rw [e]; linarith [depIffSupport_5.1 (depIff_7.1 h) b hb]
private theorem depBound_24 {y y' : Pt p ι K}
    (h : ∀ l, ω l ≠ 0 → WittVector.truncate (dep l) (y l) = WittVector.truncate (dep l) (y' l)) :
    submoduleDep_4 dep K y ω γ ≤ submoduleDep_4 dep K y' ω γ := by
  classical
  intro Q hQ
  let d : Pt p ι K := fun l => if ω l = 0 then y' l - y l else 0
  have e : algebraicIndependentEqZero dep K y' = algebraicIndependentEqZero dep K (d + y) := depIdentity_27 fun l => by
    by_cases hl : ω l = 0 <;> simp [d, hl, h]
  rw [depIff_7, e, trdegIdentity_2]
  exact depIffSupport_5.2 fun a ha => by
    obtain ⟨b, hb, hab⟩ := existsSupport_3 (fun l hl => if_neg hl) ha
    rw [hab]; exact hQ hb
theorem depIdentity_11 {y y' : Pt p ι K}
    (h : ∀ l, ω l ≠ 0 → WittVector.truncate (dep l) (y l) = WittVector.truncate (dep l) (y' l)) :
    submoduleDep_4 dep K y ω γ = submoduleDep_4 dep K y' ω γ := by
  exact le_antisymm (depBound_24 h)
    (depBound_24 fun l hl => (h l hl).symm)
theorem qMemDep_10 {y : Pt p ι K} {ω₁ ω₂ : ι → ℝ} (h₂ : ∀ l, 0 ≤ ω₂ l) (hω : ∀ l, ω l ≤ ω₁ l + ω₂ l)
    (h : Q ∈ submoduleDep_4 dep K y ω (γ + γ')) (h' : Q ∈ submoduleDep_6 p dep K ω₂ γ') : Q ∈ submoduleDep_4 dep K y ω₁ γ := by
  rw [depIff_7]
  refine depIffSupport_5.2 fun a ha => ?_
  obtain ⟨b, hb, hab⟩ := existsSupport_2 h₂ ha
  linarith [depIffSupport_5.1 (depIff_7.1 h) a ha, depIffSupport_4.1 h' b hb, supportIdentitySumLeSumLe (p := p) hω a,
    addIdentity_111 (p := p) ω₁ ω₂ a]

variable (p) in
def depInProof_3 (n : ℕ) (T : Finset ι) (v : elimInr dep) : ℕ := if v.1.1 ∈ T then p ^ (v.1.2 + (n - dep
    v.1.1)) else 0

omit [Fintype ι] in
theorem finsuppEqPow {n : ℕ} (hn : ∀ l, dep l ≤ n) (T : Finset ι) (a : ProjectiveVarietiesCondition dep) :
    (Finsupp.weight (depInProof_3 p n T) a : ℝ) * p = asIdealEqP p (valuationLtOne_2 T) a * (p : ℝ) ^ n := by
  simp only [Finsupp.weight_apply, supportIdentity_6, Finsupp.sum, Nat.cast_sum, Finset.sum_mul,
    smul_eq_mul, Nat.cast_mul]
  refine Finset.sum_congr rfl fun v _ => ?_
  have := (castPosOutLt (p := p)).ne'
  have e : (p : ℝ) ^ n = p ^ (n - dep v.1.1) * p ^ dep v.1.1 := by
    rw [← pow_add, Nat.sub_add_cancel (hn _)]
  simp only [depInProof_3, valuationLtOne_2, natDegreeBound, e]
  split_ifs <;> push_cast <;> field_simp <;> ring
variable (p dep K) in
def depInProof_4 (n : ℕ) (T : Finset ι) : WittVectorDegrees.MulCompatibleAddSubgroups (idealMvPowerSeries K dep) := WittVectorDegrees.mvPolynomialInProof_14 K fun v => (depInProof_3 p n T v : ℤ)

variable (dep K) in
def depInProof_10 (n : ℕ) (T : Finset ι) (y : Pt p ι K) : WittVectorDegrees.MulCompatibleAddSubgroups (idealMvPowerSeries K dep) where
  F x := ((WittVectorDegrees.mvPolynomialInProof_14 K fun v : elimInr dep => -(depInProof_3 p n T v : ℤ)).F x).comap (algebraicIndependentEqZero dep K y : idealMvPowerSeries K dep →+*
    idealMvPowerSeries K dep).toAddMonoidHom
  one := by simpa using (WittVectorDegrees.mvPolynomialInProof_14 K fun v : elimInr dep => -(depInProof_3 p n T v : ℤ)).one
  mul := fun ha hb => by
    simpa using (WittVectorDegrees.mvPolynomialInProof_14 K fun v : elimInr dep => -(depInProof_3 p n T v : ℤ)).mul ha hb

omit [Fact p.Prime] [Fintype ι] [DecidableEq ι] in
private theorem aevalIdentityEqElimInr (l : ι) {j : ℕ} (hj : j < dep l) :
    (aevalIdentity p dep K l).coeff j = X (⟨(l, j), hj⟩ : elimInr dep) := by
  simp [aevalIdentity, hj]; rfl
omit [Fact p.Prime] [Fintype ι] in
private theorem depIdentity_75 (n : ℕ) (T : Finset ι) (l : ι) {j : ℕ} (hj : j < dep l) :
    (depInProof_3 p n T (⟨(l, j), hj⟩ : elimInr dep) : ℤ) = (if l ∈ T then (p : ℤ) ^ (n - dep l) else 0) * (p :
      ℤ) ^ j := by
  simp only [depInProof_3]
  split_ifs <;> push_cast [pow_add] <;> ring
theorem depMembership_3 {n : ℕ} (T : Finset ι) (l : ι) (m : ℕ) :
    WittVectorDegrees.AnalyticAtCondition (depInProof_4 p dep K n T) (if l ∈ T then (p : ℤ) ^ (n - dep l) else 0) m (aevalIdentity p dep K l) :=
      by
  intro j _
  by_cases hj : j < dep l
  · rw [aevalIdentityEqElimInr l hj, ← depIdentity_75 n T l hj]; exact WittVectorDegrees.mvPolynomialMembership_2 _ _
  · simp [aevalIdentity, hj]
omit [Fintype ι] [DecidableEq ι] in
private theorem depEqElimInr_2 (y : Pt p ι K) (l : ι) {j : ℕ} (hj : j < dep l) :
    algebraicIndependentEqZero dep K y ((aevalIdentity p dep K l - Pt.map (C : K →+* idealMvPowerSeries K dep) y l).coeff j) = X (⟨(l, j), hj⟩ : elimInr
      dep) := by
  have h1 : WittVector.truncate (dep l) (WittVector.map (algebraicIndependentEqZero dep K y : idealMvPowerSeries K dep →+* idealMvPowerSeries K dep)
      (aevalIdentity p dep K l)) = WittVector.truncate (dep l)
        ((Pt.map (C : K →+* idealMvPowerSeries K dep) y + aevalIdentity p dep K : Pt p ι (idealMvPowerSeries K dep)) l) :=
    wittVectorIdentity_2 _ l
  have hc (c : K) : algebraicIndependentEqZero dep K y (C c) = C c := (algebraicIndependentEqZero dep K y).commutes c
  have h2 : WittVector.map (algebraicIndependentEqZero dep K y : idealMvPowerSeries K dep →+* idealMvPowerSeries K dep) (Pt.map (C : K →+* idealMvPowerSeries K dep) y l) =
      Pt.map (C : K →+* idealMvPowerSeries K dep) y l := by
    ext; simp [Pt.map, hc]
  have h3 : WittVector.truncate (dep l) (WittVector.map (algebraicIndependentEqZero dep K y : idealMvPowerSeries K dep →+* idealMvPowerSeries K dep)
      (aevalIdentity p dep K l - Pt.map (C : K →+* idealMvPowerSeries K dep) y l)) =
        WittVector.truncate (dep l) (aevalIdentity p dep K l) := by
    rw [map_sub, map_sub, h1, h2, Pi.add_apply, map_add, add_sub_cancel_left]
  have h4 := congrArg (fun w => w.coeff ⟨j, hj⟩) h3
  simp only [WittVector.coeff_truncate, WittVector.map_coeff, aevalIdentityEqElimInr l hj] at h4
  exact h4
theorem depMembership_9 {n : ℕ} (T : Finset ι) (y : Pt p ι K) (l : ι) {m : ℕ} (hm : m < dep l) :
    WittVectorDegrees.AnalyticAtCondition (depInProof_10 dep K n T y) (if l ∈ T then -(p : ℤ) ^ (n - dep l) else 0) m
      (aevalIdentity p dep K l - Pt.map (C : K →+* idealMvPowerSeries K dep) y l) := by
  intro j hj
  refine AddSubgroup.mem_comap.2 ?_
  show algebraicIndependentEqZero dep K y _ ∈ _
  rw [depEqElimInr_2 y l (hj.trans_lt hm)]
  refine WittVectorDegrees.mvPolynomialIffSupport.2 fun a ha => ?_
  rw [WittVectorDegrees.WeightedHomogeneousComponentEqZeroTheory.aEqFinsupp ha]
  refine (WittVectorDegrees.WeightedHomogeneousComponentEqZeroTheory.finsuppIdentity_10 _ _).trans_le ?_
  simp only [depIdentity_75]
  split_ifs <;> simp
theorem depMembership_7 {S : Type} [CommRing S] [Algebra K S] (Φ : WittVectorDegrees.MulCompatibleAddSubgroups S) (hm : Monotone Φ.F)
    (hK : ∀ c : K, algebraMap K S c ∈ Φ.F 0) {z : Pt p ι S} {g : ι → ℤ}
    (hz : ∀ l, ∀ j < dep l, (z l).coeff j ∈ Φ.F (g l * (p : ℤ) ^ j)) {x : ℤ}
    (hQ : ∀ a ∈ Q.support, ∑ l, g l * (mapDomainEqDegree p a l : ℤ) ≤ x) : ev K dep z Q ∈ Φ.F x := by
  exact WittVectorDegrees.MulCompatibleAddSubgroups.mvPolynomialLeSupport Φ hm hK (fun v : elimInr dep => g v.1.1 * (p : ℤ) ^ v.1.2) _ x Q
    (fun v _ => hz _ _ v.2) fun a ha => (finsuppEqSum_30 g a).trans_le (hQ a ha)
end ring

section field
variable {K : Type} [Field K] [Finite ι] {N : ℝ}

theorem depInProof_91 (N : ℝ) : Module.Finite K (submoduleDep_5 p dep K N) := by
  have h : {a : ProjectiveVarietiesCondition dep | asIdealEqP p 1 a < N}.Finite := (depBound_4 (p := p) N).subset
    (Set.setOf_subset_setOf.2 fun _ h => h.le)
  have := h.to_subtype
  change Module.Finite K (restrictSupport K {a : ProjectiveVarietiesCondition dep | asIdealEqP p 1 a < N})
  exact Module.Finite.of_basis (basisRestrictSupport K _)
instance (N : ℝ) : Module.Finite K (submoduleDep_5 p dep K N) := depInProof_91 N

variable (p dep K) in
def mvPolynomialIffAeval (N : ℝ) (b : Submodule K (DualSubmoduleDepCarrier p dep K N)) : Submodule K (idealMvPowerSeries K dep) :=
  b.dualCoannihilator.map (submoduleDep_5 p dep K N).subtype

theorem depIdentity_12 (M : Submodule K (idealMvPowerSeries K dep)) : mvPolynomialIffAeval p dep K N (natDegreeEqPolynomial p dep K N M) = M ⊓ submoduleDep_5 p dep K N
    := by
  rw [mvPolynomialIffAeval, natDegreeEqPolynomial, Subspace.dualAnnihilator_dualCoannihilator_eq, Submodule.map_comap_subtype,
    inf_comm]
theorem depIdentity_34 (a b : Submodule K (DualSubmoduleDepCarrier p dep K N)) : mvPolynomialIffAeval p dep K N (a ⊔ b) = mvPolynomialIffAeval p dep K N a ⊓ mvPolynomialIffAeval
    p dep K N b := by
  rw [mvPolynomialIffAeval, Submodule.dualCoannihilator_sup_eq,
    Submodule.map_inf _ (Submodule.injective_subtype _)]
  rfl
private theorem dualCoannihilatorIdentity {V : Type} [AddCommGroup V] [Module K V] [Module.Finite K V]
    (a b : Submodule K (Module.Dual K V)) :
    (a ⊓ b).dualCoannihilator = a.dualCoannihilator ⊔ b.dualCoannihilator := by
  conv_lhs => rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (W := a),
    ← Subspace.dualCoannihilator_dualAnnihilator_eq (W := b)]
  rw [← Submodule.dualAnnihilator_sup_eq, Subspace.dualAnnihilator_dualCoannihilator_eq]
theorem depIdentity_53 (a b : Submodule K (DualSubmoduleDepCarrier p dep K N)) : mvPolynomialIffAeval p dep K N (a ⊓ b) = mvPolynomialIffAeval p dep K N a ⊔ mvPolynomialIffAeval
    p dep K N b := by
  rw [mvPolynomialIffAeval, dualCoannihilatorIdentity, Submodule.map_sup]
  rfl
theorem depIff {a b : Submodule K (DualSubmoduleDepCarrier p dep K N)} : a ≤ b ↔ mvPolynomialIffAeval p dep K N b ≤ mvPolynomialIffAeval p dep K N a
    := by
  rw [mvPolynomialIffAeval, mvPolynomialIffAeval, Submodule.map_le_map_iff_of_injective (Submodule.injective_subtype _)]
  exact ⟨Submodule.dualCoannihilator_anti, fun h => by
    simpa [Subspace.dualCoannihilator_dualAnnihilator_eq] using Submodule.dualAnnihilator_anti h⟩
private theorem depInProof_87 (b : Submodule K (DualSubmoduleDepCarrier p dep K N)) : Module.Finite K (mvPolynomialIffAeval p dep K N b) :=
    by
  exact Module.Finite.map _ _
private theorem finrankIdentity_60 (b : Submodule K (DualSubmoduleDepCarrier p dep K N)) :
    Module.finrank K b + Module.finrank K (mvPolynomialIffAeval p dep K N b) = Module.finrank K (submoduleDep_5 p dep K N) := by
  rw [mvPolynomialIffAeval, Submodule.finrank_map_subtype_eq,
    Subspace.finrank_add_finrank_dualCoannihilator_eq]
theorem finrankBound_25 {a b : Submodule K (DualSubmoduleDepCarrier p dep K N)} {M : Submodule K (idealMvPowerSeries K dep)} (hb : M ≤
    mvPolynomialIffAeval p dep K N b)
    (ha : Disjoint M (mvPolynomialIffAeval p dep K N a)) :
    Module.finrank K M + Module.finrank K b ≤ Module.finrank K ↥(a ⊔ b) := by
  have := depInProof_87 a
  have := depInProof_87 b
  have := Submodule.finiteDimensional_of_le hb
  have h1 := finrankIdentity_60 b
  have h2 := finrankIdentity_60 (a ⊔ b)
  rw [depIdentity_34] at h2
  have h3 := Submodule.finrank_sup_add_finrank_inf_eq M (mvPolynomialIffAeval p dep K N a ⊓ mvPolynomialIffAeval p dep K N b)
  have h4 := Submodule.finrank_mono (sup_le hb (inf_le_right : mvPolynomialIffAeval p dep K N a ⊓ _ ≤ _))
  rw [(ha.mono_right inf_le_left).eq_bot, finrank_bot] at h3
  omega
private theorem depIff_6 [DecidableEq ι] (γ : ℝ) : ∃ (w : elimInr dep → ℕ) (s : ℕ),
    ∀ Q : idealMvPowerSeries K dep, Q ∈ submoduleDep_7 p dep K 1 γ ↔ WittVectorDegrees.SupportFinsuppCondition w s Q := by
  have := Fintype.ofFinite ι
  obtain ⟨M, hM⟩ := Finite.bddAbove_range dep
  refine ⟨depInProof_3 p M Finset.univ, (⌊γ * p ^ M / p⌋ + 1).toNat,
    fun Q => forall₂_congr fun a _ => ?_⟩
  have h := finsuppEqPow (p := p) (fun l => hM ⟨l, rfl⟩) Finset.univ a
  rw [show valuationLtOne_2 (Finset.univ : Finset ι) = 1 from
    funext fun l => if_pos (Finset.mem_univ l)] at h
  rw [Int.toNat_le, Int.add_one_le_iff, Int.floor_lt, Int.cast_natCast, div_lt_iff₀ castPosOutLt,
    h]
  exact (mul_lt_mul_iff_left₀ (pow_pos castPosOutLt M)).symm
theorem qMemDep_7 [DecidableEq ι] {y : Pt p ι K} {F Q : idealMvPowerSeries K dep} {γ : ℝ} (hF : ev K dep y F ≠ 0)
    (h : F * Q ∈ submoduleDep_4 dep K y 1 γ) : Q ∈ submoduleDep_4 dep K y 1 γ := by
  obtain ⟨w, s, hw⟩ := depIff_6 (p := p) (K := K) (dep := dep) γ
  rw [depIff_7, hw] at h ⊢
  rw [map_mul] at h
  refine WittVectorDegrees.SupportFinsuppCondition.aInProof h ?_
  rw [constantCoeff_eq, depIdentity_14, depEqOne]
  exact hF
end field

end ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials
