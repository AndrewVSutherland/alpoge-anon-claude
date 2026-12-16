import P.AbcPolynomialMethod.AllDegreesAbc.ArithmeticCondition

noncomputable section
namespace Arithmetic.E.ConstantHAbcStatementCondition
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial WittVectorDegrees

section
variable {ι φ : Type} {s : ℕ} (p : ℕ) [Fact p.Prime] (K : Type) [CommRing K] (n k : ℕ) (τ : ι → ℝ)

def depAevalIff (N : ℤ) : Set (ProjectiveVarietiesCondition (fun _ : ArithmeticCarrier ι φ s => n)) :=
  {a | (depInProof_3 p n k τ a : ℤ) ≤ N ∧ ∀ v, a v ≠ 0 → v.1.1 = aevalIff_5 ∧ 0 < v.1.2}

def restrictSupportToAddSubgroup : MulCompatibleAddSubgroups (idealMvPowerSeries K (fun _ : ArithmeticCarrier ι φ s => n)) where
  F N := (restrictSupport K (depAevalIff (ι := ι) (φ := φ) (s := s) p n k τ N)).toAddSubgroup
  one := by
    classical
    rw [Submodule.mem_toAddSubgroup, mem_restrictSupport_iff]
    intro a ha
    have h0 : a = 0 := by
      by_contra h
      exact (mem_support_iff.1 ha) (by rw [coeff_one, if_neg (Ne.symm h)])
    subst h0
    refine ⟨by simp [depInProof_3], fun v hvImpl => absurd rfl hvImpl⟩
  mul := by
    intro x y a b ha hb
    rw [Submodule.mem_toAddSubgroup, mem_restrictSupport_iff] at ha hb ⊢
    intro c hc
    obtain ⟨d, hd, e, he, rfl⟩ := supportEqAdd hc
    obtain ⟨hd1Impl, hd2Impl⟩ := ha hd
    obtain ⟨he1, he2Impl⟩ := hb he
    refine ⟨?_, fun v hvImpl => ?_⟩
    · have : depInProof_3 p n k τ (d + e) = depInProof_3 p n k τ d + depInProof_3 p n k τ e := by
        unfold depInProof_3; exact map_add _ d e
      rw [this]; push_cast; exact add_le_add hd1Impl he1
    · rw [Finsupp.add_apply] at hvImpl
      by_cases h : d v = 0
      · exact he2Impl v (by rw [h, zero_add] at hvImpl; exact hvImpl)
      · exact hd2Impl v h

variable {p K n k τ}

theorem supportIff_6 {N : ℤ} {x : idealMvPowerSeries K (fun _ : ArithmeticCarrier ι φ s => n)} :
    x ∈ (restrictSupportToAddSubgroup p K n k τ).F N ↔ ∀ a ∈ x.support, a ∈ depAevalIff (ι := ι) (φ := φ) (s := s) p n k τ N := by
  show x ∈ (restrictSupport K _).toAddSubgroup ↔ _
  rw [Submodule.mem_toAddSubgroup, mem_restrictSupport_iff]
  exact ⟨fun h a ha => h ha, fun h a ha => h a ha⟩

theorem monotoneInProof_49 : Monotone (restrictSupportToAddSubgroup (ι := ι) (φ := φ) (s := s) p K n k τ).F := by
  intro x y hxy z hz
  rw [supportIff_6] at hz ⊢
  intro a ha
  exact ⟨(hz a ha).1.trans hxy, (hz a ha).2⟩

theorem wittVectorMapIntCast (m : ℕ) (c : ℤ) :
    AnalyticAtCondition (restrictSupportToAddSubgroup (ι := ι) (φ := φ) (s := s) p K n k τ) 0 m (c : WittVector p (idealMvPowerSeries K (fun _ : ArithmeticCarrier ι φ s => n))) := by
  have e : (c : WittVector p (idealMvPowerSeries K (fun _ : ArithmeticCarrier ι φ s => n))) = coeffEqSupport p ℤ _ (c : WittVector p ℤ) := by
    rw [WittVectorDegrees.coeffEqSupport, map_intCast]
  classical
  rw [e]
  refine AnalyticAtCondition.coeffEqSupport (fun d => ?_) _
  rw [supportIff_6]
  intro a ha
  have hC : algebraMap ℤ (idealMvPowerSeries K (fun _ : ArithmeticCarrier ι φ s => n)) d = C (d : K) := by
    rw [eq_intCast, ← map_intCast (C : K →+* idealMvPowerSeries K (fun _ : ArithmeticCarrier ι φ s => n)) d]
  rw [hC] at ha
  have h0 : a = 0 := by
    by_contra h
    exact (mem_support_iff.1 ha) (by rw [coeff_C, if_neg (Ne.symm h)])
  subst h0
  exact ⟨by simp [depInProof_3], fun v hvImpl => absurd rfl hvImpl⟩

theorem wittVectorWittVector_3 (m : ℕ) : AnalyticAtCondition (restrictSupportToAddSubgroup (ι := ι) (φ := φ) (s := s) p K n k τ) 1 m (wittVector_26 p K n) := by
  classical
  intro j _
  rw [wittVector_26, WittVector.coeff_mk]
  split_ifs with h
  · rw [supportIff_6]
    intro a ha
    have ha' : Finsupp.single (⟨(aevalIff_5, j), h.2⟩ : elimInr (fun _ : ArithmeticCarrier ι φ s => n)) 1 = a := by
      by_contra hNeInProof
      exact (mem_support_iff.1 ha) (by erw [coeff_X', if_neg hNeInProof])
    subst ha'
    refine ⟨?_, fun v hvImpl => ?_⟩
    · unfold depInProof_3
      erw [Finsupp.weight_apply, Finsupp.sum_single_index (by simp)]
      simp [inlInr_14, aevalIff_5]
    · erw [Finsupp.single_apply] at hvImpl
      split_ifs at hvImpl with hv'
      · subst hv'; exact ⟨rfl, h.1⟩
      · exact absurd rfl hvImpl
  · exact zero_mem _

theorem wittVectorUnfold_2 (m kkImpl : ℕ) :
    AnalyticAtCondition (restrictSupportToAddSubgroup (ι := ι) (φ := φ) (s := s) p K n k τ) ((n - 1 : ℕ) : ℤ) m (wittVector_5 p K n kkImpl) := by
  unfold wittVector_5
  refine AnalyticAtCondition.mprInProof fun i hi => ?_
  have hi' : (i : ℤ) ≤ ((n - 1 : ℕ) : ℤ) := by
    have := Finset.mem_range.1 hi; omega
  have hpowImpl := ((wittVectorWittVector_3 (ι := ι) (φ := φ) (s := s) (p := p) (K := K) (n := n) (k := k) (τ := τ) m).pow i).mono
    monotoneInProof_49 (δ := ((n - 1 : ℕ) : ℤ)) (by simpa using hi')
  exact ((wittVectorMapIntCast m _).mul hpowImpl).of_eqImpl (zero_add _)

end

theorem leRflSupportIff : PrimeWittVectorCondition_5 := by
  intro ι φ _ _ n s k τ p _ K _ kkImpl j hj
  have h := wittVectorUnfold_2 (ι := ι) (φ := φ) (s := s) (p := p) (K := K) (n := n) (k := k) (τ := τ) j kkImpl j le_rfl
  rw [supportIff_6] at h
  refine Submodule.mem_inf.2 ⟨?_, ?_⟩
  · unfold submoduleInProof_141
    rw [mem_restrictSupport_iff]
    intro a ha
    have h1 := (h a ha).1
    show depInProof_3 p n k τ a ≤ (n - 1) * p ^ j
    exact_mod_cast h1
  · rw [mem_restrictSupport_iff]
    intro a ha
    exact (h a ha).2

end Arithmetic.E.ConstantHAbcStatementCondition
