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
open ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials.SupportMonomialSubsetWeightTheory (qMemDep_2 qMemSubmoduleDep_4 depMemSubmoduleDep_7 qMemSubmoduleDep_2 univEqOne valueNonneg_21)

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
    (hz : ∀ l, WittVectorDegrees.AnalyticAtCondition (depInProof_4 p dep K (m + 1) T) g m (z l)) (I : ProjectiveVarietiesCondition (fun _ : σ => m + 1)) (c : K) :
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

theorem monomialMemDep (hn : ∀ l, dep l ≤ m + 1) {T : Finset ι} {y : Pt p ι K} {z : Pt p σ (idealMvPowerSeries K dep)}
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

private theorem qMemDep_11 {ι V : Type} [Fintype ι] [DecidableEq ι] {p : ℕ} [Fact p.Prime] {dep : ι → ℕ} {N : ℝ}
    {y : V → ι → ℤ} {q : submoduleDep_5 p dep (ResidueGeometry.PrimeFieldClosure p) N} (x₀ : submoduleInProof_6 (IhCases ι V)) (l : List (submoduleInProof_6 (IhCases ι V)))
    (h0 : q ∈ submoduleSubmodule_3 p dep N y x₀) (hl : ∀ w ∈ l, q ∈ submoduleSubmodule_3 p dep N y w) : q ∈ submoduleSubmodule_3 p dep N y (submoduleInProof_6.submoduleInProof_45 x₀ l) := by
  induction l with
  | nil => exact h0
  | cons a l ih =>
    show q ∈ submoduleSubmodule_3 p dep N y a ⊓ submoduleSubmodule_3 p dep N y (submoduleInProof_6.submoduleInProof_45 x₀ l)
    exact Submodule.mem_inf.2 ⟨hl a (List.mem_cons_self ..), ih fun w hw => hl w (List.mem_cons_of_mem _ hw)⟩


section pts
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {m s : ℕ} {p : ℕ} [Fact p.Prime]

variable (p) in
def pointSubmodule (i : Fin s) : Pt p ι (idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) (subgroupInProof_11 ι κ φ (m + 1) s)) :=
  fun l => subgroupSubfield (κ := κ) (φ := φ) (n := m + 1) p (.inr (.inr (.inr (.inl (i, l)))))

variable (p) in
def inlInProof : Pt p ι (idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) (subgroupInProof_11 ι κ φ (m + 1) s)) :=
  fun l => subgroupSubfield (κ := κ) (φ := φ) (n := m + 1) p (.inl l)

theorem pointSubmodule_3 (i : Fin s) : pointSubmodule (ι := ι) (κ := κ) (φ := φ) (m := m) p i + totalDegreeLeAeval (κ := κ) (φ := φ) (n := m + 1) p i =
    inlInProof (ι := ι) (κ := κ) (φ := φ) (m := m) (s := s) p := by
  funext l
  simp only [Pi.add_apply, pointSubmodule, inlInProof, totalDegreeLeAeval]
  abel

theorem inlGt_2 (C : idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) (fun _ : ι => m + 1)) :
    ev (ResidueGeometry.PrimeFieldClosure p) (fun _ : ι => m + 1) (inlInProof (ι := ι) (κ := κ) (φ := φ) (m := m) (s := s) p) C =
      supIdentity (κ := κ) (φ := φ) (s := s) p (m + 1) C := by
  have : ev (ResidueGeometry.PrimeFieldClosure p) (fun _ : ι => m + 1) (inlInProof (ι := ι) (κ := κ) (φ := φ) (m := m) (s := s) p) =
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
    show (aevalIdentity p (subgroupInProof_11 ι κ φ (m + 1) s) (ResidueGeometry.PrimeFieldClosure p) (.inr (.inr (.inr (.inl (i, v.1.1)))))).coeff v.1.2 = _
    simp only [aevalIdentity, WittVector.coeff_mk]
    rw [dif_pos (show v.1.2 < subgroupInProof_11 ι κ φ (m + 1) s (.inr (.inr (.inr (.inl (i, v.1.1))))) from v.2)]
    rfl
  rw [this]

private theorem addBound_32 : ∀ t, subgroupInProof_11 ι κ φ (m + 1) s t ≤ m + 1 := by
  intro t
  unfold subgroupInProof_11
  split <;> omega

theorem univGt (T : Finset (subgroupInProof ι κ φ s)) (t : subgroupInProof ι κ φ s) (ht : subgroupInProof_11 ι κ φ (m + 1) s t = m + 1) :
    WittVectorDegrees.AnalyticAtCondition (depInProof_4 p (subgroupInProof_11 ι κ φ (m + 1) s) (ResidueGeometry.PrimeFieldClosure p) (m + 1) T) (if t ∈ T then 1 else 0) m
      (subgroupSubfield (κ := κ) (φ := φ) (n := m + 1) p t) :=
  (depMembership_3 T t m).of_eqImpl (by rw [ht, Nat.sub_self, pow_zero])

theorem depInProof_88 (T : Finset (subgroupInProof ι κ φ s)) (t : subgroupInProof ι κ φ s) (ht : subgroupInProof_11 ι κ φ (m + 1) s t = m + 1) :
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

theorem inrMembership_4 (i : Fin s) (l : ι) : (.inr (.inr (.inr (.inl (i, l)))) : subgroupInProof ι κ φ s) ∈ subgroupInProof_10 κ i := by
  simp [subgroupInProof_10]

theorem depInl (i : Fin s) (y : subgroupInProof ι κ φ s → ℤ)
    (hy : ∀ l, y (.inr (.inr (.inr (.inl (i, l))))) ≡ y (.inl l) [ZMOD (p : ℤ) ^ (m + 1)]) (l : ι) :
    WittVectorDegrees.AnalyticAtCondition (depInProof_10 (subgroupInProof_11 ι κ φ (m + 1) s) (ResidueGeometry.PrimeFieldClosure p) (m + 1) (subgroupInProof_10 κ i) (wittVector_2 p _ y)) (-1) m
      (totalDegreeLeAeval (κ := κ) (φ := φ) (n := m + 1) p i l) := by
  have hm := depMembership_9 (dep := subgroupInProof_11 ι κ φ (m + 1) s) (K := ResidueGeometry.PrimeFieldClosure p) (n := m + 1) (subgroupInProof_10 κ i)
    (wittVector_2 p (ResidueGeometry.PrimeFieldClosure p) y) (.inl l : subgroupInProof ι κ φ s) (show m < subgroupInProof_11 ι κ φ (m + 1) s (.inl l) from Nat.lt_succ_self m)
  have hc := depMembership_9 (dep := subgroupInProof_11 ι κ φ (m + 1) s) (K := ResidueGeometry.PrimeFieldClosure p) (n := m + 1) (subgroupInProof_10 κ i)
    (wittVector_2 p (ResidueGeometry.PrimeFieldClosure p) y) (.inr (.inr (.inr (.inl (i, l)))) : subgroupInProof ι κ φ s)
    (show m < subgroupInProof_11 ι κ φ (m + 1) s (.inr (.inr (.inr (.inl (i, l))))) from Nat.lt_succ_self m)
  rw [if_pos (inlMembership_3 i l)] at hm
  rw [if_pos (inrMembership_4 i l)] at hc
  have e1 : -(p : ℤ) ^ (m + 1 - subgroupInProof_11 ι κ φ (m + 1) s (.inl l)) = -1 := by
    show -(p : ℤ) ^ (m + 1 - (m + 1)) = -1
    rw [Nat.sub_self, pow_zero]
  have e2 : -(p : ℤ) ^ (m + 1 - subgroupInProof_11 ι κ φ (m + 1) s (.inr (.inr (.inr (.inl (i, l)))))) = -1 := by
    show -(p : ℤ) ^ (m + 1 - (m + 1)) = -1
    rw [Nat.sub_self, pow_zero]
  rw [e1] at hm
  rw [e2] at hc
  rw [Pt.wittVectorIdentity_4] at hm hc
  have hE : WittVectorDegrees.AnalyticAtCondition (depInProof_10 (subgroupInProof_11 ι κ φ (m + 1) s) (ResidueGeometry.PrimeFieldClosure p) (m + 1) (subgroupInProof_10 κ i) (wittVector_2 p _ y)) (-1) m
      (wittVector_2 p (idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) (subgroupInProof_11 ι κ φ (m + 1) s)) y (.inl l) -
        wittVector_2 p (idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) (subgroupInProof_11 ι κ φ (m + 1) s)) y (.inr (.inr (.inr (.inl (i, l)))))) := by
    intro j hj
    have h1 : WittVector.truncate (m + 1)
          (wittVector_2 p (idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) (subgroupInProof_11 ι κ φ (m + 1) s)) y (.inr (.inr (.inr (.inl (i, l)))))) =
        WittVector.truncate (m + 1) (wittVector_2 p (idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) (subgroupInProof_11 ι κ φ (m + 1) s)) (fun _ : subgroupInProof ι κ φ s => y (.inl l))
          (.inr (.inr (.inr (.inl (i, l)))))) :=
      wittVectorIdentity_5 (hy l)
    have ht : WittVector.truncate (m + 1)
        (wittVector_2 p (idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) (subgroupInProof_11 ι κ φ (m + 1) s)) y (.inl l) -
          wittVector_2 p (idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) (subgroupInProof_11 ι κ φ (m + 1) s)) y (.inr (.inr (.inr (.inl (i, l)))))) = 0 := by
      rw [map_sub, h1, sub_eq_zero]
      rfl
    have h2 := congrArg (TruncatedWittVector.coeff ⟨j, Nat.lt_succ_of_le hj⟩) ht
    rw [WittVector.coeff_truncate] at h2
    rw [h2]
    simp
  have key : totalDegreeLeAeval (κ := κ) (φ := φ) (n := m + 1) p i l =
      ((aevalIdentity p (subgroupInProof_11 ι κ φ (m + 1) s) (ResidueGeometry.PrimeFieldClosure p) (.inl l) -
          wittVector_2 p (idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) (subgroupInProof_11 ι κ φ (m + 1) s)) y (.inl l)) -
        (aevalIdentity p (subgroupInProof_11 ι κ φ (m + 1) s) (ResidueGeometry.PrimeFieldClosure p) (.inr (.inr (.inr (.inl (i, l))))) -
          wittVector_2 p (idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) (subgroupInProof_11 ι κ φ (m + 1) s)) y (.inr (.inr (.inr (.inl (i, l))))))) +
      (wittVector_2 p (idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) (subgroupInProof_11 ι κ φ (m + 1) s)) y (.inl l) -
        wittVector_2 p (idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) (subgroupInProof_11 ι κ φ (m + 1) s)) y (.inr (.inr (.inr (.inl (i, l)))))) := by
    simp only [totalDegreeLeAeval, subgroupSubfield]
    abel
  rw [key]
  exact (subEqAddNeg_2 hm hc).add hE
end pts

end RenameXSupportMonomialSubsetTheory

open ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials.SupportMonomialSubsetWeightTheory (qMemDep_2 valueNonneg_21) in
theorem hcongSupIdentity : CardMvPolynomialCondition_8 := by
  intro hcongInProof_5 ι κ φ _ _ _ n s k _ _ _ hn _ _ z ρ u p _ N y' _ _ hcong i C A ElimCardValuationSubringCondition DA _ hC hA hN
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  classical
  have hZModIdentity_7 : supIdentity (κ := κ) (φ := φ) (s := s) p (m + 1) C =
      ∑ J ∈ (isRelPrimeBind p (fun _ : ι => m + 1) (ResidueGeometry.PrimeFieldClosure p) C).support,
        subfieldSubgroup (κ := κ) (φ := φ) p i (D p (ResidueGeometry.PrimeFieldClosure p) J C) *
          ev (ResidueGeometry.PrimeFieldClosure p) (fun _ : ι => m + 1) (totalDegreeLeAeval (κ := κ) (φ := φ) (n := m + 1) p i) (monomial J 1) := by
    rw [← RenameXSupportMonomialSubsetTheory.inlGt_2 (κ := κ) (φ := φ) (m := m) (s := s) (p := p) C,
      ← RenameXSupportMonomialSubsetTheory.pointSubmodule_3 (ι := ι) (κ := κ) (φ := φ) (m := m) (p := p) i,
      aevalIdentity_10 _ _ _ (Finset.Subset.refl _)]
    exact Finset.sum_congr rfl fun J _ => by rw [RenameXSupportMonomialSubsetTheory.pointSubmoduleGt]
  have hdegImpl : ∀ J : ProjectiveVarietiesCondition (fun _ : ι => m + 1),
      subfieldSubgroup (κ := κ) (φ := φ) p i (D p (ResidueGeometry.PrimeFieldClosure p) J C) *
        ev (ResidueGeometry.PrimeFieldClosure p) (fun _ : ι => m + 1) (totalDegreeLeAeval (κ := κ) (φ := φ) (n := m + 1) p i) (monomial J 1) ∈
        submoduleDep p _ _ 1 ElimCardValuationSubringCondition := by
    intro J
    have hB := RenameXSupportMonomialSubsetTheory.depMembership_18 (RenameXSupportMonomialSubsetTheory.addBound_32 (ι := ι) (κ := κ) (φ := φ) (s := s)) zero_le_one
      (RenameXSupportMonomialSubsetTheory.depUniv (p := p) i) (depMembership J hC)
    have hH := RenameXSupportMonomialSubsetTheory.monomialMemDep_2 (RenameXSupportMonomialSubsetTheory.addBound_32 (ι := ι) (κ := κ) (φ := φ) (s := s))
      (RenameXSupportMonomialSubsetTheory.depInProof_42 (p := p) Finset.univ i) J 1
    rw [RenameXSupportMonomialSubsetTheory.pointSubmoduleGt, ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials.SupportMonomialSubsetWeightTheory.univEqOne] at hB
    rw [ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials.SupportMonomialSubsetWeightTheory.univEqOne] at hH
    exact qMemDep_2 (fun _ => le_rfl) (by simp only [Int.cast_one, one_mul, sub_add_cancel, le_refl])
      (mulMemDep hB hH)
  have hoff : ∀ J : ProjectiveVarietiesCondition (fun _ : ι => m + 1), asIdealEqP p 1 J ≤ 2 * intermediateFieldInProof_2 k s * N → ∀ i' : Fin s, i' < i →
      subfieldSubgroup (κ := κ) (φ := φ) p i (D p (ResidueGeometry.PrimeFieldClosure p) J C) *
        ev (ResidueGeometry.PrimeFieldClosure p) (fun _ : ι => m + 1) (totalDegreeLeAeval (κ := κ) (φ := φ) (n := m + 1) p i) (monomial J 1) ∈
        submoduleDep p _ _ (valuationLtOne_2 (subgroupInProof_10 κ i')) (2 * intermediateFieldInProof_2 k s * N) := by
    intro J hJImpl i' hi'
    have hB := RenameXSupportMonomialSubsetTheory.depMembership_18 (RenameXSupportMonomialSubsetTheory.addBound_32 (ι := ι) (κ := κ) (φ := φ) (s := s)) le_rfl
      (RenameXSupportMonomialSubsetTheory.depPointSubmodule (p := p) hi') (depMembership J hC)
    have hH := RenameXSupportMonomialSubsetTheory.monomialMemDep_2 (RenameXSupportMonomialSubsetTheory.addBound_32 (ι := ι) (κ := κ) (φ := φ) (s := s))
      (RenameXSupportMonomialSubsetTheory.depInProof_42 (p := p) (subgroupInProof_10 κ i') i) J 1
    rw [RenameXSupportMonomialSubsetTheory.pointSubmoduleGt] at hB
    exact qMemDep_2 (fun _ => le_rfl) (by simp only [Int.cast_zero, Int.cast_one, zero_mul, one_mul, zero_add]; exact hJImpl)
      (mulMemDep hB hH)
  refine ⟨(isRelPrimeBind p (fun _ : ι => m + 1) (ResidueGeometry.PrimeFieldClosure p) C).support.filter (fun J => asIdealEqP p 1 J ≤ 2 * intermediateFieldInProof_2 k s * N),
    fun J hJImpl => ?_, ?_⟩
  · have hJ' := (Finset.mem_filter.1 hJImpl).2
    exact ⟨hJ', hdegImpl J, hoff J hJ'⟩
  ·
    have hsplit : supIdentity (κ := κ) (φ := φ) (s := s) p (m + 1) C * A -
        ∑ J ∈ (isRelPrimeBind p (fun _ : ι => m + 1) (ResidueGeometry.PrimeFieldClosure p) C).support.filter
            (fun J => asIdealEqP p 1 J ≤ 2 * intermediateFieldInProof_2 k s * N),
          subfieldSubgroup (κ := κ) (φ := φ) p i (D p (ResidueGeometry.PrimeFieldClosure p) J C) *
            ev (ResidueGeometry.PrimeFieldClosure p) (fun _ : ι => m + 1) (totalDegreeLeAeval (κ := κ) (φ := φ) (n := m + 1) p i) (monomial J 1) * A =
        ∑ J ∈ (isRelPrimeBind p (fun _ : ι => m + 1) (ResidueGeometry.PrimeFieldClosure p) C).support.filter
            (fun J => ¬ asIdealEqP p 1 J ≤ 2 * intermediateFieldInProof_2 k s * N),
          subfieldSubgroup (κ := κ) (φ := φ) p i (D p (ResidueGeometry.PrimeFieldClosure p) J C) *
            ev (ResidueGeometry.PrimeFieldClosure p) (fun _ : ι => m + 1) (totalDegreeLeAeval (κ := κ) (φ := φ) (n := m + 1) p i) (monomial J 1) * A := by
      rw [hZModIdentity_7, Finset.sum_mul, ← Finset.sum_filter_add_sum_filter_not
        (isRelPrimeBind p (fun _ : ι => m + 1) (ResidueGeometry.PrimeFieldClosure p) C).support (fun J => asIdealEqP p 1 J ≤ 2 * intermediateFieldInProof_2 k s * N)]
      exact add_sub_cancel_left _ _
    rw [hsplit]
    have hOT : ∑ J ∈ (isRelPrimeBind p (fun _ : ι => m + 1) (ResidueGeometry.PrimeFieldClosure p) C).support.filter
            (fun J => ¬ asIdealEqP p 1 J ≤ 2 * intermediateFieldInProof_2 k s * N),
          subfieldSubgroup (κ := κ) (φ := φ) p i (D p (ResidueGeometry.PrimeFieldClosure p) J C) *
            ev (ResidueGeometry.PrimeFieldClosure p) (fun _ : ι => m + 1) (totalDegreeLeAeval (κ := κ) (φ := φ) (n := m + 1) p i) (monomial J 1) * A ∈
        submoduleDep_5 p (subgroupInProof_11 ι κ φ (m + 1) s) (ResidueGeometry.PrimeFieldClosure p) N :=
      Submodule.sum_mem _ fun J _ => depIffSupport_4.2 fun a ha => (depIffSupport.1 (mulMemDep (hdegImpl J) hA) a ha).trans_lt hN
    have hptImpl : ∀ g : ι → Fin (traceEnd ι (m + 1) s k + 1),
        ∑ J ∈ (isRelPrimeBind p (fun _ : ι => m + 1) (ResidueGeometry.PrimeFieldClosure p) C).support.filter
            (fun J => ¬ asIdealEqP p 1 J ≤ 2 * intermediateFieldInProof_2 k s * N),
          subfieldSubgroup (κ := κ) (φ := φ) p i (D p (ResidueGeometry.PrimeFieldClosure p) J C) *
            ev (ResidueGeometry.PrimeFieldClosure p) (fun _ : ι => m + 1) (totalDegreeLeAeval (κ := κ) (φ := φ) (n := m + 1) p i) (monomial J 1) * A ∈
        submoduleDep_4 (subgroupInProof_11 ι κ φ (m + 1) s) (ResidueGeometry.PrimeFieldClosure p) (wittVector_2 p _ (y' (.inr (.inr (i, g))))) (valuationLtOne_2 (subgroupInProof_10 κ i))
          (2 * intermediateFieldInProof_2 k s * N) := by
      intro g
      have hy : ∀ l, y' (.inr (.inr (i, g))) (.inr (.inr (.inr (.inl (i, l))))) ≡
          y' (.inr (.inr (i, g))) (.inl l) [ZMOD (p : ℤ) ^ (m + 1)] := by
        intro l
        have h1 := hcong (.inr (.inr (i, g))) (.inl l)
        have h2 := hcong (.inr (.inr (i, g))) (.inr (.inr (.inr (.inl (i, l)))))
        have e : eisensteinSeriesUpperHalfPlane (s := s) (k := k) (m + 1) z ρ u (.inr (.inr (i, g))) (.inr (.inr (.inr (.inl (i, l))))) =
            eisensteinSeriesUpperHalfPlane (s := s) (k := k) (m + 1) z ρ u (.inr (.inr (i, g))) (.inl l) := by
          simp [eisensteinSeriesUpperHalfPlane]
        rw [e] at h2
        exact h2.trans h1.symm
      refine Submodule.sum_mem _ fun J hJImpl => ?_
      have hJ' : 2 * intermediateFieldInProof_2 k s * N < asIdealEqP p 1 J := not_le.1 (Finset.mem_filter.1 hJImpl).2
      have hI := RenameXSupportMonomialSubsetTheory.monomialMemDep (RenameXSupportMonomialSubsetTheory.addBound_32 (ι := ι) (κ := κ) (φ := φ) (s := s))
        (RenameXSupportMonomialSubsetTheory.depInl (p := p) i _ hy) hJ'
      have := mulMemDep_5 (valueNonneg_21 _) hI (subfieldSubgroup (κ := κ) (φ := φ) p i (D p (ResidueGeometry.PrimeFieldClosure p) J C) * A)
      convert this using 1
      ring
    refine ⟨hOT, ?_⟩
    unfold singleIdentityLeD
    refine RenameXSupportMonomialSubsetTheory.qMemDep_11 _ _ (hptImpl _) fun w hw => ?_
    obtain ⟨g, -, rfl⟩ := List.mem_map.1 hw
    exact hptImpl g

end Arithmetic.ConstantTuple
