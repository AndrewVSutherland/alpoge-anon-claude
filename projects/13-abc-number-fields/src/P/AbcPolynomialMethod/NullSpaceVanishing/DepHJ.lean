import P.AbcPolynomialMethod.NullSpaceVanishing.ArithmeticConstantTupleCondition
import P.AbcPolynomialMethod.WittCoordinatePolynomials.PderivEqZero
import P.AbcPolynomialMethod.WittCoordinatePolynomials.MvPolynomialIffAeval
import P.AbcPolynomialMethod.NumberFieldAtomBounds.MonomialMemSubmoduleDep

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.ConstantTuple
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial
open ArithmeticProofFramework.PrimePowerModules (submoduleInProof_6 finrankInProof)

namespace RenameXSupportMonomialSubsetTheory
open ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials.SupportMonomialSubsetWeightTheory
  (qMemDep_2 qMemSubmoduleDep_4 depMemSubmoduleDep_7 qMemSubmoduleDep_2 univEqOne valueNonneg_21)

section gen
variable {p : ℕ} [Fact p.Prime] {σ : Type} [Fintype σ] [DecidableEq σ] {m : ℕ}
  {ι : Type} [DecidableEq ι] {dep : ι → ℕ} {K : Type} [CommRing K] {γ : ℝ}

theorem subEqAddNeg_2 {S : Type} [CommRing S] {Φ : WittVectorDegrees.MulCompatibleAddSubgroups S} {g : ℤ} {a b : WittVector p S}
    (ha : WittVectorDegrees.AnalyticAtCondition Φ g m a) (hb : WittVectorDegrees.AnalyticAtCondition Φ g m b) : WittVectorDegrees.AnalyticAtCondition Φ g m (a - b) := by
  rw [sub_eq_add_neg]; exact ha.add hb.existsCharZeroIsAlgClosed

theorem monomialMemSum {S : Type} [CommRing S] [Algebra K S] {Φ : WittVectorDegrees.MulCompatibleAddSubgroups S} (hm : Monotone Φ.F)
    (hK : ∀ c : K, algebraMap K S c ∈ Φ.F 0) {z : Pt p σ S} {g : ℤ} (hz : ∀ l, WittVectorDegrees.AnalyticAtCondition Φ g m (z l))
    (I : ProjectiveVarietiesCondition (fun _ : σ => m + 1)) (c : K) :
    ev K _ z (monomial I c) ∈ Φ.F (g * ∑ l, (mapDomainEqDegree p I l : ℤ)) :=
  depMembership_7 Φ hm hK (g := fun _ => g) (fun l j hj => hz l j (Nat.lt_succ_iff.1 hj)) fun a ha => by
    classical
    rw [Finset.mem_singleton.1 (support_monomial_subset ha), Finset.mul_sum]

theorem sumEqMul_10 (g : ℤ) (I : ProjectiveVarietiesCondition (fun _ : σ => m + 1)) :
    ((g * ∑ l, (mapDomainEqDegree p I l : ℤ) : ℤ) : ℝ) * p / (p : ℝ) ^ (m + 1) = g * asIdealEqP p 1 I := by
  rw [depIdentity]
  push_cast
  simp only [Pi.one_apply, one_mul, Finset.mul_sum, Finset.sum_mul, Finset.sum_div]
  exact Finset.sum_congr rfl fun l _ => by ring

theorem monomialMemDep_2 (hn : ∀ l, dep l ≤ m + 1) {T : Finset ι} {z : Pt p σ (idealMvPowerSeries K dep)} {g : ℤ}
    (hz : ∀ l, WittVectorDegrees.AnalyticAtCondition (depInProof_4 p dep K (m + 1) T) g m (z l)) (I : ProjectiveVarietiesCondition (fun _ : σ => m + 1))
    (c : K) :
    ev K _ z (monomial I c) ∈ submoduleDep p dep K (valuationLtOne_2 T) (g * asIdealEqP p 1 I) := by
  rw [← sumEqMul_10]
  exact qMemSubmoduleDep_4 hn (monomialMemSum (Φ := depInProof_4 p dep K (m + 1) T) (WittVectorDegrees.monotoneMvPolynomial _)
    (fun c => WittVectorDegrees.mvPolynomialMembership _ c) hz I c)

theorem depMembership_18 (hn : ∀ l, dep l ≤ m + 1) {T : Finset ι} {z : Pt p σ (idealMvPowerSeries K dep)} {g : ℤ} (hg : 0 ≤ g)
    (hz : ∀ l, WittVectorDegrees.AnalyticAtCondition (depInProof_4 p dep K (m + 1) T) g m (z l)) {A : idealMvPowerSeries K (fun _ : σ => m + 1)}
    (hA : A ∈ submoduleDep p _ K 1 γ) : ev K _ z A ∈ submoduleDep p dep K (valuationLtOne_2 T) (g * γ) := by
  rw [A.as_sum, map_sum]
  refine Submodule.sum_mem _ fun a ha => qMemDep_2 (fun _ => le_rfl) ?_ (monomialMemDep_2 hn hz a _)
  exact mul_le_mul_of_nonneg_left (depIffSupport.1 hA a ha) (by exact_mod_cast hg)

theorem monomialMemDep (hn : ∀ l, dep l ≤ m + 1) {T : Finset ι} {y : Pt p ι K}
    {z : Pt p σ (idealMvPowerSeries K dep)}
    (hz : ∀ l, WittVectorDegrees.AnalyticAtCondition (depInProof_10 dep K (m + 1) T y) (-1) m (z l)) {I : ProjectiveVarietiesCondition (fun _ : σ => m + 1)}
    (hI : γ < asIdealEqP p 1 I) : ev K _ z (monomial I 1) ∈ submoduleDep_4 dep K y (valuationLtOne_2 T) γ := by
  have h := monomialMemSum (K := K) (Φ := depInProof_10 dep K (m + 1) T y)
    (fun _ _ hxy _ hP => WittVectorDegrees.monotoneMvPolynomial _ hxy hP)
    (fun c => by
      show algebraicIndependentEqZero dep K y (algebraMap K _ c) ∈ (WittVectorDegrees.mvPolynomialInProof_14 K _).F 0
      rw [AlgHom.commutes]
      exact WittVectorDegrees.mvPolynomialMembership _ c) hz I 1
  rw [neg_mul] at h
  have h' := depMemSubmoduleDep_7 hn h
  rw [sumEqMul_10, Int.cast_one, one_mul] at h'
  exact qMemSubmoduleDep_2 hI h'
end gen

section pts
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {m s : ℕ} {p : ℕ} [Fact p.Prime]

variable (p) in
def pointSubmodule (i : Fin s) : Pt p ι (idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) (subgroupInProof_11 ι κ φ (m + 1) s)) :=
  fun l => subgroupSubfield (κ := κ) (φ := φ) (n := m + 1) p (.inr (.inr (.inr (.inl (i, l)))))

variable (p) in
def inlInProof : Pt p ι (idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) (subgroupInProof_11 ι κ φ (m + 1) s)) :=
  fun l => subgroupSubfield (κ := κ) (φ := φ) (n := m + 1) p (.inl l)

theorem pointSubmodule_3 (i : Fin s) : pointSubmodule (ι := ι) (κ := κ) (φ := φ) (m := m) p i + totalDegreeLeAeval (κ := κ) (φ := φ)
    (n := m + 1) p i =
    inlInProof (ι := ι) (κ := κ) (φ := φ) (m := m) (s := s) p := by
  funext l
  simp only [Pi.add_apply, pointSubmodule, inlInProof, totalDegreeLeAeval]
  abel

theorem inlGt_2 (C : idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) (fun _ : ι => m + 1)) :
    ev (ResidueGeometry.PrimeFieldClosure p) (fun _ : ι => m + 1) (inlInProof (ι := ι) (κ := κ) (φ := φ) (m := m) (s := s) p) C =
      supIdentity (κ := κ) (φ := φ) (s := s) p (m + 1) C := by
  have : ev (ResidueGeometry.PrimeFieldClosure p) (fun _ : ι => m + 1)
      (inlInProof (ι := ι) (κ := κ) (φ := φ) (m := m) (s := s) p) =
      supIdentity (κ := κ) (φ := φ) (s := s) p (m + 1) := by
    refine algHom_ext fun v => ?_
    rw [depEqCoeff, supIdentity, rename_X]
    show (aevalIdentity p (subgroupInProof_11 ι κ φ (m + 1) s) (ResidueGeometry.PrimeFieldClosure p) (.inl v.1.1)).coeff v.1.2 = _
    simp only [aevalIdentity, WittVector.coeff_mk]
    rw [dif_pos (show v.1.2 < subgroupInProof_11 ι κ φ (m + 1) s (.inl v.1.1) from v.2)]
    rfl
  rw [this]

theorem pointSubmoduleGt (i : Fin s) (C : idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) (fun _ : ι => m + 1)) :
    ev (ResidueGeometry.PrimeFieldClosure p) (fun _ : ι => m + 1) (pointSubmodule (ι := ι) (κ := κ) (φ := φ) (m := m) p i) C =
      subfieldSubgroup (κ := κ) (φ := φ) p i C := by
  have : ev (ResidueGeometry.PrimeFieldClosure p) (fun _ : ι => m + 1) (pointSubmodule (ι := ι) (κ := κ) (φ := φ) (m := m) p i) =
      subfieldSubgroup (κ := κ) (φ := φ) p i := by
    refine algHom_ext fun v => ?_
    rw [depEqCoeff, subfieldSubgroup, rename_X]
    show (aevalIdentity p (subgroupInProof_11 ι κ φ (m + 1) s) (ResidueGeometry.PrimeFieldClosure p)
        (.inr (.inr (.inr (.inl (i, v.1.1)))))).coeff v.1.2 = _
    simp only [aevalIdentity, WittVector.coeff_mk]
    rw [dif_pos (show v.1.2 < subgroupInProof_11 ι κ φ (m + 1) s (.inr (.inr (.inr (.inl (i, v.1.1))))) from v.2)]
    rfl
  rw [this]

theorem univGt (T : Finset (subgroupInProof ι κ φ s)) (t : subgroupInProof ι κ φ s) (ht : subgroupInProof_11 ι κ φ (m + 1) s t = m + 1) :
    WittVectorDegrees.AnalyticAtCondition (depInProof_4 p (subgroupInProof_11 ι κ φ (m + 1) s) (ResidueGeometry.PrimeFieldClosure p) (m + 1) T) (if t ∈ T then 1 else 0) m
      (subgroupSubfield (κ := κ) (φ := φ) (n := m + 1) p t) :=
  (depMembership_3 T t m).of_eqImpl (by rw [ht, Nat.sub_self, pow_zero])

theorem depInProof_88 (T : Finset (subgroupInProof ι κ φ s)) (t : subgroupInProof ι κ φ s)
    (ht : subgroupInProof_11 ι κ φ (m + 1) s t = m + 1) :
    WittVectorDegrees.AnalyticAtCondition (depInProof_4 p (subgroupInProof_11 ι κ φ (m + 1) s) (ResidueGeometry.PrimeFieldClosure p) (m + 1) T) 1 m
      (subgroupSubfield (κ := κ) (φ := φ) (n := m + 1) p t) :=
  (univGt T t ht).mono (WittVectorDegrees.monotoneMvPolynomial _) (by split_ifs <;> norm_num)

theorem depInProof_42 (T : Finset (subgroupInProof ι κ φ s)) (i : Fin s) (l : ι) :
    WittVectorDegrees.AnalyticAtCondition (depInProof_4 p (subgroupInProof_11 ι κ φ (m + 1) s) (ResidueGeometry.PrimeFieldClosure p) (m + 1) T) 1 m
      (totalDegreeLeAeval (κ := κ) (φ := φ) (n := m + 1) p i l) :=
  subEqAddNeg_2 (depInProof_88 T _ rfl) (depInProof_88 T _ rfl)

theorem depUniv (i : Fin s) (l : ι) :
    WittVectorDegrees.AnalyticAtCondition (depInProof_4 p (subgroupInProof_11 ι κ φ (m + 1) s) (ResidueGeometry.PrimeFieldClosure p) (m + 1) Finset.univ) 1 m
      (pointSubmodule (ι := ι) (κ := κ) (φ := φ) (m := m) p i l) :=
  (univGt Finset.univ _ rfl).of_eqImpl (by simp)

theorem depPointSubmodule {i i' : Fin s} (hi : i' < i) (l : ι) :
    WittVectorDegrees.AnalyticAtCondition (depInProof_4 p (subgroupInProof_11 ι κ φ (m + 1) s) (ResidueGeometry.PrimeFieldClosure p) (m + 1) (subgroupInProof_10 κ i')) 0 m
      (pointSubmodule (ι := ι) (κ := κ) (φ := φ) (m := m) p i l) := by
  have h : (.inr (.inr (.inr (.inl (i, l)))) : subgroupInProof ι κ φ s) ∉ subgroupInProof_10 κ i' := by
    simp [subgroupInProof_10, not_le.2 hi]
  exact (univGt (subgroupInProof_10 κ i') _ rfl).of_eqImpl (by simp [h])

theorem inlMembership_3 (i : Fin s) (l : ι) : (.inl l : subgroupInProof ι κ φ s) ∈ subgroupInProof_10 κ i := by
  simp [subgroupInProof_10]

theorem inrMembership_4 (i : Fin s) (l : ι) :
    (.inr (.inr (.inr (.inl (i, l)))) : subgroupInProof ι κ φ s) ∈ subgroupInProof_10 κ i := by
  simp [subgroupInProof_10]

end pts

end RenameXSupportMonomialSubsetTheory

end Arithmetic.ConstantTuple
