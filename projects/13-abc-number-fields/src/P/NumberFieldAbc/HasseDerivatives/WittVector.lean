import P.NumberFieldAbc.HasseDerivatives.IsPoint

section

noncomputable section
namespace Arithmetic.V.WittTaylorExpansion
open ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial

section natCastNonneg_2
variable {σ S : Type} [CommRing S]

def mvPolynomialInProof_29 (Φ : WittVectorDegrees.MulCompatibleAddSubgroups S) (w : (σ →₀ ℕ) →+ ℤ) : WittVectorDegrees.MulCompatibleAddSubgroups (MvPolynomial σ S) where
  F x :=
    { carrier := {P | ∀ J, P.coeff J ∈ Φ.F (x + w J)}
      add_mem' := fun {a b} ha hb J => add_mem (ha J) (hb J)
      zero_mem' := fun J => zero_mem _
      neg_mem' := fun {a} ha J => by rw [coeff_neg]; exact neg_mem (ha J) }
  one J := by
    classical
    show (1 : MvPolynomial σ S).coeff J ∈ Φ.F (0 + w J)
    rw [coeff_one]
    split_ifs with h
    · subst h; simpa using Φ.one
    · exact zero_mem _
  mul {x y a b} ha hb J := by
    classical
    show (a * b).coeff J ∈ Φ.F (x + y + w J)
    rw [coeff_mul]
    refine sum_mem fun e he => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at he
    have hxy : x + y + w J = x + w e.1 + (y + w e.2) := by rw [← he, map_add]; ring
    rw [hxy]
    exact Φ.mul (ha e.1) (hb e.2)

theorem mvPolynomialIffCoeff {Φ : WittVectorDegrees.MulCompatibleAddSubgroups S} {w : (σ →₀ ℕ) →+ ℤ} {x : ℤ} {P : MvPolynomial σ S} :
    P ∈ (mvPolynomialInProof_29 Φ w).F x ↔ ∀ J, P.coeff J ∈ Φ.F (x + w J) := Iff.rfl

theorem monotoneMvPolynomial_2 {Φ : WittVectorDegrees.MulCompatibleAddSubgroups S} (hΦ : Monotone Φ.F) (w : (σ →₀ ℕ) →+ ℤ) :
    Monotone (mvPolynomialInProof_29 Φ w).F := fun x y h P hP J =>
  hΦ (by linarith) ((mvPolynomialIffCoeff.1 hP) J)

variable (S) in
def submoduleInProof_137 : WittVectorDegrees.MulCompatibleAddSubgroups S where
  F x := if 0 ≤ x then ⊤ else ⊥
  one := by simp
  mul {x y a b} ha hb := by
    by_cases hx : 0 ≤ x
    · by_cases hy : 0 ≤ y
      · simp [add_nonneg hx hy]
      · simp only [hy, ite_false, AddSubgroup.mem_bot] at hb
        rw [hb, mul_zero]; exact zero_mem _
    · simp only [hx, ite_false, AddSubgroup.mem_bot] at ha
      rw [ha, zero_mul]; exact zero_mem _

theorem submoduleIff_22 {x : ℤ} {a : S} : a ∈ (submoduleInProof_137 S).F x ↔ 0 ≤ x ∨ a = 0 := by
  show a ∈ (if 0 ≤ x then ⊤ else ⊥ : AddSubgroup S) ↔ _
  split_ifs with h <;> simp [h]

theorem monotoneSubmodule : Monotone (submoduleInProof_137 S).F := fun x y h a ha => by
  rw [submoduleIff_22] at ha ⊢
  rcases ha with ha | ha
  · exact Or.inl (ha.trans h)
  · exact Or.inr ha

end natCastNonneg_2

section submoduleInProof_82
variable {p : ℕ} [Fact p.Prime] {σ R : Type} [CommRing R] {F : WittVectorDegrees.MulCompatibleAddSubgroups R} {m : ℕ}

theorem finsuppGtPow (z : σ → WittVector p R) (γ : σ → ℤ) (hz : ∀ v, WittVectorDegrees.AnalyticAtCondition F (γ v) m (z v))
    (d : σ →₀ ℕ) : WittVectorDegrees.AnalyticAtCondition F (Finsupp.weight γ d) m (d.prod fun v e => z v ^ e) := by
  induction d using Finsupp.induction with
  | zero => simpa using (WittVectorDegrees.AnalyticAtCondition.ackMembership : WittVectorDegrees.AnalyticAtCondition F 0 m (1 : WittVector p R))
  | single_add v k b _ _ ih =>
    rw [Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _),
      Finsupp.prod_single_index (h := fun v e => z v ^ e) (pow_zero _), map_add,
          Finsupp.weight_single,
      nsmul_eq_mul]
    exact ((hz v).pow k).mul ih

theorem powZeroSubSelf_2 {z z' : WittVector p R} {γ δ : ℤ} (hz : WittVectorDegrees.AnalyticAtCondition F γ m z)
    (hz' : WittVectorDegrees.AnalyticAtCondition F γ m z') (hd : WittVectorDegrees.AnalyticAtCondition F (δ + γ) m (z - z')) (k : ℕ) :
    WittVectorDegrees.AnalyticAtCondition F (δ + k * γ) m (z ^ k - z' ^ k) := by
  rcases k with _ | k
  · simp only [pow_zero, sub_self]; exact WittVectorDegrees.AnalyticAtCondition.aevalIff
  rw [← geom_sum₂_mul]
  refine ((WittVectorDegrees.AnalyticAtCondition.mprInProof (γ := k * γ) fun i hi => ?_).mul hd).of_eqImpl (by push_cast; ring)
  have hi : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  refine ((hz.pow i).mul (hz'.pow (k + 1 - 1 - i))).of_eqImpl ?_
  rw [Nat.add_sub_cancel, Nat.cast_sub hi]; ring

theorem finsuppGtPow_2 (z z' : σ → WittVector p R) (γ : σ → ℤ) (δ : ℤ)
    (hz : ∀ v, WittVectorDegrees.AnalyticAtCondition F (γ v) m (z v)) (hz' : ∀ v, WittVectorDegrees.AnalyticAtCondition F (γ v) m (z' v))
    (hd : ∀ v, WittVectorDegrees.AnalyticAtCondition F (δ + γ v) m (z v - z' v)) (d : σ →₀ ℕ) :
    WittVectorDegrees.AnalyticAtCondition F (δ + Finsupp.weight γ d) m
        ((d.prod fun v e => z v ^ e) - d.prod fun v e => z' v ^ e) := by
  induction d using Finsupp.induction with
  | zero => simp only [Finsupp.prod_zero_index, sub_self]; exact WittVectorDegrees.AnalyticAtCondition.aevalIff
  | single_add v k b _ _ ih =>
    rw [Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _),
      Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _),
      Finsupp.prod_single_index (h := fun v e => z v ^ e) (pow_zero _),
      Finsupp.prod_single_index (h := fun v e => z' v ^ e) (pow_zero _), map_add,
      Finsupp.weight_single, nsmul_eq_mul,
      show ∀ a a' c c' : WittVector p R, a * c - a' * c' = a * (c - c') + (a - a') * c' from
        fun _ _ _ _ => by ring]
    exact ((((hz v).pow k).mul ih).of_eqImpl (by ring)).add
      (((powZeroSubSelf_2 (hz v) (hz' v) (hd v) k).mul (finsuppGtPow z' γ hz' b)).of_eqImpl (by ring))

end submoduleInProof_82

section weights
variable {κ : Type} {dep : κ → ℕ}

def depInProof_2 (p : ℕ) (dep : κ → ℕ) : ProjectiveVarietiesCondition dep →+ ℤ :=
  Finsupp.weight fun v : elimInr dep => (p : ℤ) ^ v.1.2

theorem depEqSum_3 (p : ℕ) [Fintype κ] [DecidableEq κ] (J : ProjectiveVarietiesCondition dep) :
    depInProof_2 p dep J = ∑ l, (mapDomainEqDegree p J l : ℤ) := by
  induction J using Finsupp.induction_linear with
  | zero => simp [mapDomainEqDegree]
  | add a b ha hb =>
    rw [map_add, ha, hb, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp only [mapDomainEqDegree, map_add, Nat.cast_add]
  | single v k =>
    rw [depInProof_2, Finsupp.weight_single, Finset.sum_eq_single v.1.1]
    · simp [mapDomainEqDegree, Finsupp.weight_single]
    · intro l _ hl
      simp [mapDomainEqDegree, Finsupp.weight_single, Ne.symm hl]
    · simp

theorem depIdentity_78 {p : ℕ} [Fact p.Prime] [Fintype κ] [DecidableEq κ] {m : ℕ}
    (J : ProjectiveVarietiesCondition fun _ : κ => m + 1) : asIdealEqP p 1 J = (depInProof_2 p _ J : ℝ) / (p : ℝ) ^ m := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  rw [depIdentity, depEqSum_3]
  push_cast
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun l _ => ?_
  simp only [Pi.one_apply, one_mul]
  rw [pow_succ, mul_div_mul_right _ _ hp]

theorem finsuppEqInl_2 {ν : Type} [Fintype ν] [Fintype κ] (a b : ℤ) (d : ν ⊕ κ →₀ ℕ) :
    Finsupp.weight (Sum.elim (fun _ : ν => a) fun _ : κ => b) d =
      a * ∑ l, (d (.inl l) : ℤ) + b * ∑ k, (d (.inr k) : ℤ) := by
  rw [Finsupp.weight_eq_sum, Fintype.sum_sum_type, Finset.mul_sum, Finset.mul_sum]
  simp only [Sum.elim_inl, Sum.elim_inr, nsmul_eq_mul, mul_comm]

end weights

section points
variable {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S]

theorem mvPolynomialWittVector_9 {σ : Type} (Φ : WittVectorDegrees.MulCompatibleAddSubgroups S) (w : (σ →₀ ℕ) →+ ℤ) {γ : ℤ} {m : ℕ}
    {a : WittVector p S}
    (ha : WittVectorDegrees.AnalyticAtCondition Φ γ m a) :
    WittVectorDegrees.AnalyticAtCondition (mvPolynomialInProof_29 Φ w) γ m (WittVector.map (C : S →+* MvPolynomial σ S) a) := by
  classical
  intro j hj
  rw [WittVector.map_coeff, mvPolynomialIffCoeff]
  intro J
  rw [coeff_C]
  split_ifs with hJImpl
  · subst hJImpl; simpa using ha j hj
  · exact zero_mem _

omit [Fact p.Prime] in
theorem submoduleInProof_315 {m : ℕ} (a : WittVector p S) : WittVectorDegrees.AnalyticAtCondition (submoduleInProof_137 S) 0 m a := fun j _ => by
  rw [submoduleIff_22]; left; simp

omit [Fact p.Prime] in
theorem mvPolynomialMembership_3 {σ : Type} {Φ : WittVectorDegrees.MulCompatibleAddSubgroups S} {w : (σ →₀ ℕ) →+ ℤ} {x : ℤ} (v : σ)
    (h1 : x + w (Finsupp.single v 1) = 0) : (X v : MvPolynomial σ S) ∈ (mvPolynomialInProof_29 Φ w).F x := by
  classical
  rw [mvPolynomialIffCoeff]
  intro J
  rw [coeff_X]
  split_ifs with hJImpl
  · subst hJImpl; rw [h1]; exact Φ.one
  · exact zero_mem _

omit [Fact p.Prime] in
theorem depMemMvPolynomial {κ : Type} {dep : κ → ℕ} (Φ : WittVectorDegrees.MulCompatibleAddSubgroups S) (k : ℤ) (v : elimInr dep) :
    (X v : idealMvPowerSeries S dep) ∈ (mvPolynomialInProof_29 Φ (k • depInProof_2 p dep)).F (-k * (p : ℤ) ^ v.1.2) :=
  mvPolynomialMembership_3 v (by simp [depInProof_2, Finsupp.weight_single])

omit [Fact p.Prime] in
theorem depAevalIdentity {κ : Type} {dep : κ → ℕ} (Φ : WittVectorDegrees.MulCompatibleAddSubgroups S) (k : ℤ) (m : ℕ) (l : κ) :
    WittVectorDegrees.AnalyticAtCondition (mvPolynomialInProof_29 Φ (k • depInProof_2 p dep)) (-k) m (aevalIdentity p dep S l) := by
  intro j _
  show (if h : j < dep l then (X (⟨(l, j), h⟩ : elimInr dep) : MvPolynomial (elimInr dep) S) else 0) ∈
    (mvPolynomialInProof_29 Φ (k • depInProof_2 p dep)).F (-k * (p : ℤ) ^ j)
  split_ifs with h
  · exact depMemMvPolynomial Φ k ⟨(l, j), h⟩
  · exact zero_mem _

end points

section natCastNonneg_3
variable {ν κ : Type} [Fintype ν] [Fintype κ]

theorem inlBound_8 {d : ν ⊕ κ →₀ ℕ} (h : (∃ k, d (.inr k) ≠ 0) ∨ 2 ≤ ∑ l, d (.inl l)) :
    2 ≤ ∑ l, (d (.inl l) : ℤ) + 2 * ∑ k, (d (.inr k) : ℤ) ∧
      1 ≤ ∑ l, (d (.inl l) : ℤ) + ∑ k, (d (.inr k) : ℤ) := by
  have hA : 0 ≤ ∑ l, (d (.inl l) : ℤ) := Finset.sum_nonneg fun _ _ => Int.natCast_nonneg _
  have hB : 0 ≤ ∑ k, (d (.inr k) : ℤ) := Finset.sum_nonneg fun _ _ => Int.natCast_nonneg _
  rcases h with ⟨k, hk⟩ | h
  · have h1 : (1 : ℤ) ≤ d (.inr k) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hk
    have h2 : (d (.inr k) : ℤ) ≤ ∑ k, (d (.inr k) : ℤ) :=
      Finset.single_le_sum (f := fun k => (d (.inr k) : ℤ)) (fun _ _ => Int.natCast_nonneg _)
        (Finset.mem_univ k)
    constructor <;> linarith
  · have h2 : (2 : ℤ) ≤ ∑ l, (d (.inl l) : ℤ) := by exact_mod_cast h
    constructor <;> linarith

theorem inlBound_7 {d : ν ⊕ κ →₀ ℕ}
    (h : (∃ k, d (.inr k) ≠ 0) ∨ 2 ≤ ∑ l, d (.inl l))
    (hl : ∃ l, d (.inl l) ≠ 0) : 2 ≤ ∑ l, (d (.inl l) : ℤ) + ∑ k, (d (.inr k) : ℤ) := by
  have hA : 0 ≤ ∑ l, (d (.inl l) : ℤ) := Finset.sum_nonneg fun _ _ => Int.natCast_nonneg _
  have hB : 0 ≤ ∑ k, (d (.inr k) : ℤ) := Finset.sum_nonneg fun _ _ => Int.natCast_nonneg _
  obtain ⟨l, hl⟩ := hl
  have h1 : (1 : ℤ) ≤ d (.inl l) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hl
  have h2 : (d (.inl l) : ℤ) ≤ ∑ l, (d (.inl l) : ℤ) :=
    Finset.single_le_sum (f := fun l => (d (.inl l) : ℤ)) (fun _ _ => Int.natCast_nonneg _)
        (Finset.mem_univ l)
  rcases h with ⟨k, hk⟩ | h
  · have h3 : (1 : ℤ) ≤ d (.inr k) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hk
    have h4 : (d (.inr k) : ℤ) ≤ ∑ k, (d (.inr k) : ℤ) :=
      Finset.single_le_sum (f := fun k => (d (.inr k) : ℤ)) (fun _ _ => Int.natCast_nonneg _)
        (Finset.mem_univ k)
    linarith
  · have h3 : (2 : ℤ) ≤ ∑ l, (d (.inl l) : ℤ) := by exact_mod_cast h
    linarith

end natCastNonneg_3

section iteration
variable {p : ℕ} [Fact p.Prime] {S ν κ : Type} [CommRing S]

def wittVector_81 (m : ℕ) (N : ν → MvPolynomial (ν ⊕ κ) (WittVector p S))
    (η : Pt p ν (idealMvPowerSeries S fun _ : κ => m + 1)) (i : ν) : WittVector p (idealMvPowerSeries S fun _ : κ => m + 1) :=
  eval₂ (WittVector.map C) (Sum.elim η (aevalIdentity p _ S)) (N i)

theorem mvPolynomialGtWittVector_3 [Fintype ν] [Fintype κ] {Φ : WittVectorDegrees.MulCompatibleAddSubgroups S} (hΦ : Monotone Φ.F) {m c : ℕ}
    {N : ν → MvPolynomial (ν ⊕ κ) (WittVector p S)} (hN : ∀ i a, WittVectorDegrees.AnalyticAtCondition Φ c m ((N i).coeff a))
    (hsupp : ∀ i, ∀ a ∈ (N i).support, (∃ k, a (.inr k) ≠ 0) ∨ 2 ≤ ∑ l, a (.inl l))
    {η : Pt p ν (idealMvPowerSeries S fun _ : κ => m + 1)}
    (hΨ : ∀ i, WittVectorDegrees.AnalyticAtCondition (mvPolynomialInProof_29 Φ ((2 * c : ℤ) • depInProof_2 p fun _ : κ => m + 1)) (-c) m (η i))
    (hΓ : ∀ i, WittVectorDegrees.AnalyticAtCondition (mvPolynomialInProof_29 (submoduleInProof_137 S) (depInProof_2 p fun _ : κ => m + 1)) (-1) m (η i))
    (i : ν) :
    WittVectorDegrees.AnalyticAtCondition (mvPolynomialInProof_29 Φ ((2 * c : ℤ) • depInProof_2 p fun _ : κ => m + 1)) (-c) m
        (wittVector_81 m N η i) ∧
      WittVectorDegrees.AnalyticAtCondition (mvPolynomialInProof_29 (submoduleInProof_137 S) (depInProof_2 p fun _ : κ => m + 1)) (-1) m
          (wittVector_81 m N η i) := by
  rw [wittVector_81, eval₂_eq]
  constructor
  · have hz : ∀ v, WittVectorDegrees.AnalyticAtCondition (mvPolynomialInProof_29 Φ ((2 * c : ℤ) • depInProof_2 p fun _ : κ => m + 1))
        (Sum.elim (fun _ : ν => -(c : ℤ)) (fun _ : κ => -(2 * c : ℤ)) v) m
            (Sum.elim η (aevalIdentity p _ S) v) := by
      rintro (l | l)
      · exact hΨ l
      · exact depAevalIdentity Φ (2 * c) m l
    refine WittVectorDegrees.AnalyticAtCondition.mprInProof fun d hd => ?_
    refine ((mvPolynomialWittVector_9 Φ _ (hN i d)).mul (finsuppGtPow _ _ hz d)).mono (monotoneMvPolynomial_2 hΦ _) ?_
    rw [finsuppEqInl_2]
    have h2 := (inlBound_8 (hsupp i d hd)).1
    nlinarith [mul_le_mul_of_nonneg_left h2 (Int.natCast_nonneg c)]
  · have hz : ∀ v, WittVectorDegrees.AnalyticAtCondition (mvPolynomialInProof_29 (submoduleInProof_137 S) (depInProof_2 p fun _ : κ => m + 1))
        (Sum.elim (fun _ : ν => (-1 : ℤ)) (fun _ : κ => -1) v) m (Sum.elim η (aevalIdentity p _ S) v) := by
      rintro (l | l)
      · exact hΓ l
      · simpa using depAevalIdentity (submoduleInProof_137 S) 1 m l
    refine WittVectorDegrees.AnalyticAtCondition.mprInProof fun d hd => ?_
    refine ((mvPolynomialWittVector_9 (submoduleInProof_137 S) _ (submoduleInProof_315 (m := m) ((N i).coeff d))).mul
      (finsuppGtPow _ _ hz d)).mono (monotoneMvPolynomial_2 monotoneSubmodule _) ?_
    rw [finsuppEqInl_2]
    have h1 := (inlBound_8 (hsupp i d hd)).2
    linarith

theorem mvPolynomialGtWittVector_2 [Fintype ν] [Fintype κ] {m : ℕ}
    {N : ν → MvPolynomial (ν ⊕ κ) (WittVector p S)}
    (hsupp : ∀ i, ∀ a ∈ (N i).support, (∃ k, a (.inr k) ≠ 0) ∨ 2 ≤ ∑ l, a (.inl l))
    {η η' : Pt p ν (idealMvPowerSeries S fun _ : κ => m + 1)} {r : ℕ}
    (hη : ∀ i, WittVectorDegrees.AnalyticAtCondition (mvPolynomialInProof_29 (submoduleInProof_137 S) (depInProof_2 p fun _ : κ => m + 1)) (-1) m (η i))
    (existsCongr : ∀ i, WittVectorDegrees.AnalyticAtCondition (mvPolynomialInProof_29 (submoduleInProof_137 S) (depInProof_2 p fun _ : κ => m + 1)) (-1) m (η' i))
    (hd : ∀ i, WittVectorDegrees.AnalyticAtCondition (mvPolynomialInProof_29 (submoduleInProof_137 S) (depInProof_2 p fun _ : κ => m + 1)) (-(r : ℤ) - 1) m
      (η i - η' i)) (i : ν) :
    WittVectorDegrees.AnalyticAtCondition (mvPolynomialInProof_29 (submoduleInProof_137 S) (depInProof_2 p fun _ : κ => m + 1)) (-(r : ℤ) - 2) m
      (wittVector_81 m N η i - wittVector_81 m N η' i) := by
  rw [wittVector_81, wittVector_81, eval₂_eq, eval₂_eq, ← Finset.sum_sub_distrib]
  refine WittVectorDegrees.AnalyticAtCondition.mprInProof fun d hd' => ?_
  rw [← mul_sub]
  by_cases hA : ∀ l, d (.inl l) = 0
  · have he : (∏ v ∈ d.support, Sum.elim η (aevalIdentity p _ S) v ^ d v) =
        ∏ v ∈ d.support, Sum.elim η' (aevalIdentity p _ S) v ^ d v := by
      refine Finset.prod_congr rfl fun v hvImpl => ?_
      rcases v with l | l
      · exact absurd (hA l) (Finsupp.mem_support_iff.mp hvImpl)
      · rfl
    rw [he, sub_self, mul_zero]
    exact WittVectorDegrees.AnalyticAtCondition.aevalIff
  · push Not at hA
    have hz : ∀ ζ : Pt p ν (idealMvPowerSeries S fun _ : κ => m + 1),
        (∀ i, WittVectorDegrees.AnalyticAtCondition (mvPolynomialInProof_29 (submoduleInProof_137 S) (depInProof_2 p fun _ : κ => m + 1)) (-1) m (ζ i)) →
        ∀ v, WittVectorDegrees.AnalyticAtCondition (mvPolynomialInProof_29 (submoduleInProof_137 S) (depInProof_2 p fun _ : κ => m + 1))
          (Sum.elim (fun _ : ν => (-1 : ℤ)) (fun _ : κ => -1) v) m (Sum.elim ζ (aevalIdentity p _ S) v) := by
      intro ζ hζ v
      rcases v with l | l
      · exact hζ l
      · simpa using depAevalIdentity (submoduleInProof_137 S) 1 m l
    have hRangeNotMem : ∀ v, WittVectorDegrees.AnalyticAtCondition (mvPolynomialInProof_29 (submoduleInProof_137 S) (depInProof_2 p fun _ : κ => m + 1))
        (-(r : ℤ) + Sum.elim (fun _ : ν => (-1 : ℤ)) (fun _ : κ => -1) v) m
        (Sum.elim η (aevalIdentity p _ S) v - Sum.elim η' (aevalIdentity p _ S) v) := by
      rintro (l | l)
      · exact (hd l).of_eqImpl (by simp only [Sum.elim_inl]; ring)
      · simp only [Sum.elim_inr, sub_self]
        exact WittVectorDegrees.AnalyticAtCondition.aevalIff
    refine ((mvPolynomialWittVector_9 (submoduleInProof_137 S) _ (submoduleInProof_315 (m := m) ((N i).coeff d))).mul
      (finsuppGtPow_2 _ _ _ _ (hz η hη) (hz η' existsCongr) hRangeNotMem d)).mono (monotoneMvPolynomial_2 monotoneSubmodule _) ?_
    rw [finsuppEqInl_2]
    have h2 := inlBound_7 (hsupp i d hd') hA
    linarith

end iteration

theorem hsuppWittVector : PrimeMvPolynomialCondition := by
  intro p _ S ν κ _ _ _ _ Φ m c t N hΦ hN hsupp
  have e : ∀ n, (wittVector_81 m N)^[n + 1] 0 = wittVector_81 m N ((wittVector_81 m N)^[n] 0) :=
    fun n => Function.iterate_succ_apply' _ _ _
  have good : ∀ r i,
      WittVectorDegrees.AnalyticAtCondition (mvPolynomialInProof_29 Φ ((2 * c : ℤ) • depInProof_2 p fun _ : κ => m + 1)) (-c) m
        ((wittVector_81 m N)^[r] 0 i) ∧
      WittVectorDegrees.AnalyticAtCondition (mvPolynomialInProof_29 (submoduleInProof_137 S) (depInProof_2 p fun _ : κ => m + 1)) (-1) m
        ((wittVector_81 m N)^[r] 0 i) := by
    intro r
    induction r with
    | zero => intro i; exact ⟨WittVectorDegrees.AnalyticAtCondition.aevalIff, WittVectorDegrees.AnalyticAtCondition.aevalIff⟩
    | succ r ih =>
      intro i
      rw [e r]
      exact mvPolynomialGtWittVector_3 hΦ hN hsupp (fun i => (ih i).1) (fun i => (ih i).2) i
  have diff : ∀ r : ℕ, ∀ i, WittVectorDegrees.AnalyticAtCondition (mvPolynomialInProof_29 (submoduleInProof_137 S) (depInProof_2 p fun _ : κ => m + 1))
      (-(r : ℤ) - 1) m
      ((wittVector_81 m N)^[r + 1] 0 i - (wittVector_81 m N)^[r] 0 i) := by
    intro r
    induction r with
    | zero => intro i; simpa using (good 1 i).2
    | succ r ih =>
      intro i
      have h := mvPolynomialGtWittVector_2 hsupp (fun i => (good (r + 1) i).2) (fun i => (good r i).2) ih i
      rw [← e (r + 1), ← e r] at h
      exact h.of_eqImpl (by push_cast; ring)
  have hp1 : (1 : ℤ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  have hpmImpl : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) m
  refine ⟨(wittVector_81 m N)^[t * p ^ m] 0, fun i j hj => ⟨?_, ?_, ?_⟩⟩
  · have h := mvPolynomialIffCoeff.1 ((good (t * p ^ m) i).2 j hj)
    rw [submoduleDep_3, mem_restrictSupport_iff]
    intro J hJImpl
    rcases submoduleIff_22.1 (h J) with h0 | h0
    · show (p : ℝ) ^ j / (p : ℝ) ^ m ≤ asIdealEqP p 1 J
      rw [depIdentity_78, div_le_div_iff_of_pos_right hpmImpl]
      have h1 : (p : ℤ) ^ j ≤ depInProof_2 p (fun _ : κ => m + 1) J := by linarith
      exact_mod_cast h1
    · exact absurd h0 (mem_support_iff.mp hJImpl)
  · intro J
    refine hΦ ?_ (mvPolynomialIffCoeff.1 ((good (t * p ^ m) i).1 j hj) J)
    rw [AddMonoidHom.smul_apply, smul_eq_mul, depEqSum_3]
    have h0 : (0 : ℤ) ≤ c * p ^ j := by positivity
    linarith
  · have e' : eval₂ (WittVector.map C) (Sum.elim ((wittVector_81 m N)^[t * p ^ m] 0)
        (aevalIdentity p (fun _ : κ => m + 1) S)) (N i) = (wittVector_81 m N)^[t * p ^ m + 1] 0 i := by
      rw [e]; rfl
    rw [e', ← neg_sub]
    have h := mvPolynomialIffCoeff.1 ((diff (t * p ^ m) i).existsCharZeroIsAlgClosed j hj)
    rw [submoduleDep_3, mem_restrictSupport_iff]
    intro J hJImpl
    rcases submoduleIff_22.1 (h J) with h0 | h0
    · show (t : ℝ) ≤ asIdealEqP p 1 J
      rw [depIdentity_78, le_div_iff₀ hpmImpl]
      have h1 : (1 : ℤ) ≤ (p : ℤ) ^ j := one_le_pow₀ hp1
      have h2 : ((t * p ^ m : ℕ) : ℤ) + 1 ≤ (((t * p ^ m : ℕ) : ℤ) + 1) * (p : ℤ) ^ j :=
        le_mul_of_one_le_right (by positivity) h1
      have h3 : ((t * p ^ m : ℕ) : ℤ) ≤ depInProof_2 p (fun _ : κ => m + 1) J := by nlinarith
      push_cast at h3
      exact_mod_cast h3
    · exact absurd h0 (mem_support_iff.mp hJImpl)

end Arithmetic.V.WittTaylorExpansion
