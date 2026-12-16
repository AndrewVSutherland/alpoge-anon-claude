module
public import P.AbcPolynomialMethod.WittCoordinatePolynomials.MvPolynomialIffAeval

@[expose] public section

noncomputable section
namespace ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials.SigDepTheory
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {ι κ : Type} {dep : ι → ℕ} {naturalInProof_37 : κ → ℕ} {K : Type} [CommRing K]

def elimInrDep_2 (φ : κ → ι) (h : ∀ k, naturalInProof_37 k = dep (φ k)) (v : elimInr naturalInProof_37) : elimInr dep :=
  ⟨(φ v.1.1, v.1.2), h v.1.1 ▸ v.2⟩

variable {φ : κ → ι} (h : ∀ k, naturalInProof_37 k = dep (φ k))

omit [Fact p.Prime] in
theorem aevalIdentityEqRename : ev K naturalInProof_37 (fun k => aevalIdentity p dep K (φ k)) = rename (elimInrDep_2 φ h) :=
  MvPolynomial.algHom_ext fun v => by rw [depEqCoeff, rename_X]; exact dite_eq_left (h v.1.1 ▸ v.2)

theorem wittVectorEqAevalIdentity (k : κ) :
    WittVector.map (rename (elimInrDep_2 φ h) : idealMvPowerSeries K naturalInProof_37 →ₐ[K] idealMvPowerSeries K dep).toRingHom (aevalIdentity p naturalInProof_37 K k) =
      aevalIdentity p dep K (φ k) := by
  ext1 j
  simp only [WittVector.map_coeff, aevalIdentity, WittVector.coeff_mk]
  split_ifs with h1 h2 h2
  exacts [rename_X _ _, absurd (by rwa [h k] at h1) h2, absurd (by rwa [h k]) h1, map_zero _]

omit [Fact p.Prime] in
theorem finsuppIdentity_5 (ω : ι → ℝ) (a : ProjectiveVarietiesCondition naturalInProof_37) :
    asIdealEqP p ω (Finsupp.mapDomain (elimInrDep_2 φ h) a) = asIdealEqP p (fun k => ω (φ k)) a := by
  induction a using Finsupp.induction_linear with
  | zero => rw [Finsupp.mapDomain_zero, asIdealEqP, asIdealEqP, map_zero, map_zero]
  | add a b ha hb => simp only [Finsupp.mapDomain_add, asIdealEqP, map_add] at ha hb ⊢; rw [ha, hb]
  | single v c =>
    rw [Finsupp.mapDomain_single, asIdealEqP, asIdealEqP, Finsupp.weight_single, Finsupp.weight_single]
    simp only [elimInrDep_2, natDegreeBound, h]

omit [Fact p.Prime] in
theorem renameMemSubmoduleDep {ω : ι → ℝ} {γ : ℝ} {Q : idealMvPowerSeries K naturalInProof_37} (hQ : Q ∈ submoduleDep p naturalInProof_37 K (fun k => ω (φ k)) γ) :
    rename (elimInrDep_2 φ h) Q ∈ submoduleDep p dep K ω γ := by
  classical
  intro a ha
  obtain ⟨b, rfl, hb⟩ := coeff_rename_ne_zero _ _ _ (mem_support_iff.1 ha)
  exact (finsuppIdentity_5 h ω b).trans_le (hQ (mem_support_iff.2 hb))

variable {ω : ι → ℝ} {γ γ' : ℝ} {Q : idealMvPowerSeries K dep}

omit [Fact p.Prime] in
theorem finsuppEqMul (v : elimInr dep) (k : ℕ) :
    asIdealEqP p ω (Finsupp.single v k) = k * (ω v.1.1 * natDegreeBound p v) := by
  simp only [asIdealEqP, Finsupp.weight_single, nsmul_eq_mul]

theorem depMemSubmoduleDep_2 (v : elimInr dep) (k : ℕ) :
    (X v ^ k : idealMvPowerSeries K dep) ∈ submoduleDep_2 p dep K ω (k * (ω v.1.1 * natDegreeBound p v)) := by
  classical
  rw [depIffSupport_2, X_pow_eq_monomial]
  exact fun a ha => by rw [Finset.mem_singleton.1 (support_monomial_subset ha), finsuppEqMul]

theorem qMemSubmoduleDep (hQ : Q ∈ submoduleDep_2 p dep K ω γ) : Q ∈ submoduleDep p dep K ω γ :=
  depIffSupport.2 fun a ha => le_of_eq (depIffSupport_2.1 hQ a ha)

theorem qMemSubmoduleDep_5 (hQ : Q ∈ submoduleDep_2 p dep K ω γ) : Q ∈ submoduleDep_3 p dep K ω γ :=
  depIffSupport_3.2 fun a ha => ge_of_eq (depIffSupport_2.1 hQ a ha)

theorem qMemSubmoduleDep_2 (hQ : Q ∈ submoduleDep_3 p dep K ω γ) (hγ : γ' < γ) : Q ∈ submoduleDep_7 p dep K ω γ' :=
  depIffSupport_5.2 fun a ha => lt_of_lt_of_le hγ (depIffSupport_3.1 hQ a ha)

theorem qMemSubmoduleDep_3 (hQ : Q ∈ submoduleDep p dep K ω γ) (hγ : γ < γ') : Q ∈ submoduleDep_6 p dep K ω γ' :=
  depIffSupport_4.2 fun a ha => lt_of_le_of_lt (depIffSupport.1 hQ a ha) hγ

theorem mulMemSubmoduleDep (hω : ∀ l, 0 ≤ ω l) (hQ : Q ∈ submoduleDep_7 p dep K ω γ) (R : idealMvPowerSeries K dep) :
    Q * R ∈ submoduleDep_7 p dep K ω γ := by
  simpa only [add_zero] using mulMemDep_6 hQ (R := R) (depIffSupport_3.2 fun a _ => degreeNonneg hω a)

theorem qMemSubmoduleDep_10 {v : elimInr dep} {k : ℕ} (hQ : X v ^ k * Q ∈ submoduleDep_6 p dep K ω γ) :
    Q ∈ submoduleDep_6 p dep K ω (γ - k * (ω v.1.1 * natDegreeBound p v)) := by
  refine depIffSupport_4.2 fun a ha => ?_
  have hm : Finsupp.single v k + a ∈ (X v ^ k * Q).support := by
    rw [mem_support_iff, X_pow_eq_monomial, coeff_monomial_mul, one_mul]
    exact mem_support_iff.1 ha
  have := depIffSupport_4.1 hQ _ hm
  rw [mLeAdd, finsuppEqMul] at this
  linarith

theorem powDvdA_2 {σ : Type} {A : MvPolynomial σ K} {v : σ} {k : ℕ}
    (hA : ∀ a ∈ A.support, k ≤ a v) : X v ^ k ∣ A := by
  rw [A.as_sum, X_pow_eq_monomial]
  exact Finset.dvd_sum fun a ha =>
    monomial_dvd_monomial.2 ⟨Or.inr (Finsupp.single_le_iff.2 (hA a ha)), one_dvd _⟩

theorem valueNonneg_21 [DecidableEq ι] (T : Finset ι) (l : ι) : 0 ≤ valuationLtOne_2 T l :=
  ite_nonneg zero_le_one le_rfl

theorem univEqOne [Fintype ι] [DecidableEq ι] : valuationLtOne_2 (Finset.univ : Finset ι) = 1 :=
  funext fun l => ite_eq_left (Finset.mem_univ l)

variable [DecidableEq ι] {n : ℕ} {T : Finset ι}

private theorem pStrictBound_4 : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos

private theorem finsuppIdentity_116 (hn : ∀ l, dep l ≤ n) (a : ProjectiveVarietiesCondition dep) :
    asIdealEqP p (valuationLtOne_2 T) a = (Finsupp.weight (depInProof_3 p n T) a : ℝ) * p / (p : ℝ) ^ n := by
  rw [eq_div_iff (pow_pos pStrictBound_4 n).ne', finsuppEqPow hn]

omit [Fact p.Prime] in
theorem monotoneDep : Monotone (depInProof_4 p dep K n T).F := WittVectorDegrees.monotoneMvPolynomial _

omit [Fact p.Prime] in
theorem algebraMapMemDep (c : K) : algebraMap K (idealMvPowerSeries K dep) c ∈ (depInProof_4 p dep K n T).F 0 :=
  WittVectorDegrees.mvPolynomialMembership _ c

theorem monotoneDep_2 (y : Pt p ι K) : Monotone (depInProof_10 dep K n T y).F :=
  fun _ _ hx _ hQ => WittVectorDegrees.monotoneMvPolynomial (R := K) (fun v : elimInr dep => -(depInProof_3 p n T v : ℤ)) hx hQ

theorem algebraMapMemDep_2 (y : Pt p ι K) (c : K) : algebraMap K (idealMvPowerSeries K dep) c ∈ (depInProof_10 dep K n T y).F 0 := by
  change algebraicIndependentEqZero dep K y (algebraMap K (idealMvPowerSeries K dep) c) ∈
    (WittVectorDegrees.mvPolynomialInProof_14 K fun v : elimInr dep => -(depInProof_3 p n T v : ℤ)).F 0
  rw [AlgHom.commutes]
  exact WittVectorDegrees.mvPolynomialMembership _ c

theorem qMemSubmoduleDep_4 (hn : ∀ l, dep l ≤ n) {x : ℤ} (hQ : Q ∈ (depInProof_4 p dep K n T).F x) :
    Q ∈ submoduleDep p dep K (valuationLtOne_2 T) (x * p / (p : ℝ) ^ n) := by
  refine depIffSupport.2 fun a ha => ?_
  have h1 := WittVectorDegrees.mvPolynomialIffSupport.1 hQ a ha
  rw [WittVectorDegrees.finsuppIdentity_2] at h1
  rw [finsuppIdentity_116 hn, div_le_div_iff_of_pos_right (pow_pos pStrictBound_4 n)]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast h1) (Nat.cast_nonneg p)

theorem depMemSubmoduleDep_7 (hn : ∀ l, dep l ≤ n) {y : Pt p ι K} {s : ℕ}
    (hQ : Q ∈ (depInProof_10 dep K n T y).F (-s)) :
    algebraicIndependentEqZero dep K y Q ∈ submoduleDep_3 p dep K (valuationLtOne_2 T) (s * p / (p : ℝ) ^ n) := by
  refine depIffSupport_3.2 fun a ha => ?_
  have h1 : s ≤ Finsupp.weight (depInProof_3 p n T) a := WittVectorDegrees.mvPolynomialIff_3.1 hQ a ha
  rw [finsuppIdentity_116 hn, div_le_div_iff_of_pos_right (pow_pos pStrictBound_4 n)]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast h1) (Nat.cast_nonneg p)

variable [Fintype ι] [Fintype κ] [DecidableEq κ] {m : ℕ}

theorem sumIdentity_14 (a : ProjectiveVarietiesCondition fun _ : κ => m + 1) :
    asIdealEqP p 1 a = (∑ l, mapDomainEqDegree p a l : ℕ) * p / (p : ℝ) ^ (m + 1) := by
  simp only [depIdentity, Pi.one_apply, one_mul, Nat.cast_sum, Finset.sum_mul, Finset.sum_div]

theorem depMemSubmoduleDep (hn : ∀ l, dep l ≤ m + 1) {c : ℕ} {z : Pt p κ (idealMvPowerSeries K dep)}
    (hz : ∀ l, WittVectorDegrees.AnalyticAtCondition (depInProof_4 p dep K (m + 1) Finset.univ) c m (z l)) {A : idealMvPowerSeries K fun _ : κ => m + 1}
    (hA : A ∈ submoduleDep p _ K 1 γ) : ev K _ z A ∈ submoduleDep p dep K 1 (c * γ) := by
  have hpmImpl : (0 : ℝ) < (p : ℝ) ^ m := pow_pos pStrictBound_4 m
  have key : ∀ a ∈ A.support, ((∑ l, mapDomainEqDegree p a l : ℕ) : ℝ) ≤ γ * (p : ℝ) ^ m := fun a ha => by
    have h := depIffSupport.1 hA a ha
    rwa [sumIdentity_14, pow_succ, mul_div_mul_right _ _ pStrictBound_4.ne', div_le_iff₀ hpmImpl] at h
  have h1 := depMembership_7 (Q := A) (depInProof_4 p dep K (m + 1) Finset.univ) monotoneDep algebraMapMemDep (z := z)
    (g := fun _ => (c : ℤ)) (fun l j hj => hz l j (Nat.lt_succ_iff.1 hj))
    (x := ⌊c * γ * (p : ℝ) ^ m⌋) fun a ha => by
      rw [Int.le_floor]
      push_cast
      rw [← Finset.mul_sum, mul_assoc]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast key a ha) (Nat.cast_nonneg c)
  have h2 := qMemSubmoduleDep_4 hn h1
  rw [univEqOne] at h2
  refine depIffSupport.2 fun a ha => (depIffSupport.1 h2 a ha).trans ?_
  rw [pow_succ, mul_div_mul_right _ _ pStrictBound_4.ne', div_le_iff₀ hpmImpl]
  exact Int.floor_le _

omit [Fintype ι] in
theorem depMemSubmoduleDep_5 (hn : ∀ l, dep l ≤ m + 1) {y : Pt p ι K} {η : Pt p κ (idealMvPowerSeries K dep)}
    (hη : ∀ l, WittVectorDegrees.AnalyticAtCondition (depInProof_10 dep K (m + 1) T y) (-1) m (η l)) (I : ProjectiveVarietiesCondition fun _ : κ => m + 1) :
    algebraicIndependentEqZero dep K y (ev K _ η (monomial I 1)) ∈ submoduleDep_3 p dep K (valuationLtOne_2 T) (asIdealEqP p 1 I) := by
  classical
  rw [sumIdentity_14]
  refine depMemSubmoduleDep_7 hn (depMembership_7 _ (monotoneDep_2 y) (algebraMapMemDep_2 y) (g := fun _ => -1)
    (fun l j hj => hη l j (Nat.lt_succ_iff.1 hj)) fun a ha => ?_)
  obtain rfl := Finset.mem_singleton.1 (support_monomial_subset ha)
  simp

end ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials.SigDepTheory
