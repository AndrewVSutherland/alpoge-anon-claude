module
public import P.AbcPolynomialMethod.WittCoordinatePolynomials.ElimInrDep

@[expose] public section

noncomputable section
namespace ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials.DepWittVectorTheory
open MvPolynomial WittVectorDegrees

variable {p : ℕ} {ι : Type} {dep : ι → ℕ} {K : Type} [CommRing K] [DecidableEq ι]

theorem addIdentity_15 (a b : ProjectiveVarietiesCondition dep) : mapDomainEqDegree p (a + b) = mapDomainEqDegree p a + mapDomainEqDegree p b := by
  ext l; exact map_add (Finsupp.weight _) a b

theorem depEqZero : mapDomainEqDegree p (0 : ProjectiveVarietiesCondition dep) = 0 := by
  ext l; exact map_zero (Finsupp.weight _)

theorem finsuppEqSingle (v : elimInr dep) (l : ι) :
    mapDomainEqDegree p (Finsupp.single v 1) l = if v.1.1 = l then p ^ v.1.2 else 0 := by
  rw [mapDomainEqDegree, Finsupp.weight_single, one_smul]

variable (p dep K) in
def depInProof_18 (l : ι) : MulCompatibleAddSubgroups (idealMvPowerSeries (idealMvPowerSeries K dep) dep) where
  F x :=
    { carrier := {G | ∀ I, ∀ a ∈ (G.coeff I).support, ((mapDomainEqDegree p a l + mapDomainEqDegree p I l : ℕ) : ℤ) = x}
      zero_mem' := fun I a ha => by simp at ha
      add_mem' := fun {G H} hG hH I a ha => by
        rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply] at ha
        rcases Finset.mem_union.mp (support_add ha) with h | h
        exacts [hG I a h, hH I a h]
      neg_mem' := fun {G} hG I a ha => hG I a (by simpa using ha) }
  one := by
    intro I a ha
    rw [coeff_one] at ha
    split_ifs at ha with h
    · subst h
      rw [← C_1] at ha
      rw [WeightedHomogeneousComponentEqZeroTheory.aEqZero_4 ha, depEqZero]
      simp
    · simp at ha
  mul := by
    intro x y G H hG hH I a ha
    rw [coeff_mul] at ha
    obtain ⟨⟨I₁, I₂⟩, hI, ha'⟩ := Finset.mem_biUnion.mp (support_sum ha)
    obtain ⟨a₁, h₁, a₂, h₂, rfl⟩ := Finset.mem_add.mp (support_mul _ _ ha')
    have hI' : I₁ + I₂ = I := by simpa using hI
    rw [← hG I₁ a₁ h₁, ← hH I₂ a₂ h₂, ← hI', addIdentity_15, addIdentity_15]
    simp only [Pi.add_apply]
    push_cast
    ring

theorem monomialMemDep_6 (l : ι) (I a : ProjectiveVarietiesCondition dep) (c : K) :
    (monomial I (monomial a c) : idealMvPowerSeries (idealMvPowerSeries K dep) dep) ∈
      (depInProof_18 p dep K l).F (mapDomainEqDegree p a l + mapDomainEqDegree p I l : ℕ) := by
  intro J b hb
  have hJImpl : I = J := by_contra fun hIJ => by simp [coeff_monomial, hIJ] at hb
  subst hJImpl
  rw [coeff_monomial, if_pos rfl] at hb
  rw [Finset.mem_singleton.1 (support_monomial_subset hb)]

private theorem monomialMemDep_7 {l : ι} {I a : ProjectiveVarietiesCondition dep} {c : K} {x : ℤ}
    (h : ((mapDomainEqDegree p a l + mapDomainEqDegree p I l : ℕ) : ℤ) = x) :
    (monomial I (monomial a c) : idealMvPowerSeries (idealMvPowerSeries K dep) dep) ∈ (depInProof_18 p dep K l).F x := by
  rw [← h]
  exact monomialMemDep_6 l I a c

variable [Fact p.Prime]

theorem depMembership_31 (l : ι) (v : elimInr dep) :
    isRelPrimeBind p dep K (X v) ∈ (depInProof_18 p dep K l).F ((if v.1.1 = l then p ^ v.1.2 else 0 : ℕ) : ℤ) := by
  have hdegImpl : ∀ i (hi : i < dep v.1.1), ((mapDomainEqDegree p (Finsupp.single (elimInrDep_4 _ i hi) 1) l : ℕ) : ℤ) =
      (if v.1.1 = l then 1 else 0) * (p : ℤ) ^ i := fun i hi => by
    rw [finsuppEqSingle]
    by_cases h : v.1.1 = l <;> simp [elimInrDep_4, h]
  have h₁ : AnalyticAtCondition (depInProof_18 p dep K l) (if v.1.1 = l then 1 else 0) v.1.2
      (WittVector.map (C : idealMvPowerSeries K dep →+* idealMvPowerSeries (idealMvPowerSeries K dep) dep) (aevalIdentity p dep K v.1.1)) := fun i hi => by
    have hi' := hi.trans_lt v.2
    rw [WittVector.map_coeff, aevalIdentityIdentity hi']
    exact monomialMemDep_7 (I := 0) (a := Finsupp.single (elimInrDep_4 _ i hi') 1) (c := (1 : K))
      (by rw [depEqZero, Pi.zero_apply, add_zero, hdegImpl])
  have h₂ : AnalyticAtCondition (depInProof_18 p dep K l) (if v.1.1 = l then 1 else 0) v.1.2
      (aevalIdentity p dep (idealMvPowerSeries K dep) v.1.1) := fun i hi => by
    have hi' := hi.trans_lt v.2
    rw [aevalIdentityIdentity hi']
    exact monomialMemDep_7 (I := Finsupp.single (elimInrDep_4 _ i hi') 1) (a := 0) (c := (1 : K))
      (by rw [depEqZero, Pi.zero_apply, zero_add, hdegImpl])
  rw [depEqWittVector]
  convert (h₁.add h₂) v.1.2 le_rfl using 2
  by_cases h : v.1.1 = l <;> simp [h]

theorem depMembership_29 (l : ι) (b : ProjectiveVarietiesCondition dep) (c : K) :
    isRelPrimeBind p dep K (monomial b c) ∈ (depInProof_18 p dep K l).F (mapDomainEqDegree p b l) := by
  have hK : ∀ k : K, algebraMap K (idealMvPowerSeries (idealMvPowerSeries K dep) dep) k ∈ (depInProof_18 p dep K l).F 0 := fun k =>
    monomialMemDep_7 (I := 0) (a := 0) (c := k) (by rw [depEqZero]; rfl)
  rw [aeval_unique (isRelPrimeBind p dep K)]
  refine MulCompatibleAddSubgroups.mvPolynomialEqAlgebraMap_2 _ hK (fun v => ((if v.1.1 = l then p ^ v.1.2 else 0 : ℕ) : ℤ)) _ _ _
    (fun v _ => depMembership_31 l v) fun a ha => ?_
  obtain rfl := Finset.mem_singleton.1 (support_monomial_subset ha)
  exact finsuppIdentity_2 a

theorem addIdentity_186 {I a : ProjectiveVarietiesCondition dep} {Q : idealMvPowerSeries K dep} (ha : a ∈ ((isRelPrimeBind p dep K Q).coeff I).support) :
    ∃ b ∈ Q.support, mapDomainEqDegree p b = mapDomainEqDegree p a + mapDomainEqDegree p I := by
  rw [mem_support_iff, Q.as_sum, map_sum, coeff_sum, coeff_sum] at ha
  obtain ⟨b, hb, hNeInProof⟩ := Finset.exists_ne_zero_of_sum_ne_zero ha
  refine ⟨b, hb, funext fun l => ?_⟩
  exact_mod_cast (depMembership_29 l b _ I a (mem_support_iff.2 hNeInProof)).symm

end ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials.DepWittVectorTheory
