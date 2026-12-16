import P.AbcPolynomialMethod.AuxiliaryPolynomialWeights.InsertRange2
import P.AbcPolynomialMethod.AuxiliaryPolynomialWeights.ElimInr2
section

noncomputable section
namespace ExplicitBounds.SubspaceTheorem
open Arithmetic
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial Arithmetic

variable {p : ℕ} [Fact p.Prime]
section primeDefectAxioms
variable {K : Type} [Field K]

omit [Fact p.Prime] in
theorem valueEqZero_336 {ι : Type} [DecidableEq ι] {dep : ι → ℕ} {a : ProjectiveVarietiesCondition dep} {l : ι}
    (h : ∀ v ∈ a.support, v.1.1 ≠ l) : mapDomainEqDegree p a l = 0 := by
  rw [mapDomainEqDegree, Finsupp.weight_apply, Finsupp.sum]
  exact Finset.sum_eq_zero fun v hvImpl => by rw [if_neg (h v hvImpl), smul_zero]

theorem submoduleBound_41 {ι : Type} [Fintype ι] [DecidableEq ι] {n N : ℕ} {a : ProjectiveVarietiesCondition fun _ : ι => n}
    (u e : ι) (y : Fin N → ι) (maxInProof_112 : u ≠ e) (hy : ∀ k, y k ≠ u ∧ y k ≠ e) (hinj :
        Function.Injective y) {j : ℕ}
    (hs : ∀ v ∈ a.support, v.1.1 = u ∨ v.1.1 = e ∨ v.1.1 ∈ Set.range y) (h1 : mapDomainEqDegree p a u + mapDomainEqDegree p a e
        = p ^ j)
    (h2 : mapDomainEqDegree p a u + ∑ k, mapDomainEqDegree p a (y k) = p ^ j) (ω : ι → ℝ) (submoduleInProof_53 submoduleInProof_699 : ℝ) (eqZeroOrEqSucc : ∀ k, ω (y k) = submoduleInProof_699)
    (hu : ω u ≤ submoduleInProof_53) (he : ω e + submoduleInProof_699 ≤ submoduleInProof_53) : asIdealEqP p ω a ≤ submoduleInProof_53 * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n) := by
  classical
  rw [depIdentity]
  set S : Finset ι := insert u (insert e (Finset.univ.image y)) with hS
  have hsub : ∀ l ∉ S, mapDomainEqDegree p a l = 0 := fun l hl => valueEqZero_336 fun v hvImpl hvl => hl (by
    rcases hs v hvImpl with h | h | ⟨k, hk⟩
    · rw [← hvl, h]; exact Finset.mem_insert_self _ _
    · rw [← hvl, h]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
    · rw [← hvl, ← hk]; exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
        (Finset.mem_image_of_mem y (Finset.mem_univ k))))
  rw [← Finset.sum_subset (Finset.subset_univ S) (fun l _ hl => by rw [hsub l hl]; simp)]
  have hu' : u ∉ insert e (Finset.univ.image y) := by
    simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and, not_or]
    exact ⟨maxInProof_112, fun ⟨k, hk⟩ => (hy k).1 hk⟩
  have heImpl : e ∉ Finset.univ.image y := by
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    exact fun ⟨k, hk⟩ => (hy k).2 hk
  rw [Finset.sum_insert hu', Finset.sum_insert heImpl, Finset.sum_image (fun k _ k' _ h => hinj h)]
  simp only [eqZeroOrEqSucc]
  have hsum : (∑ k, (mapDomainEqDegree p a (y k) : ℝ)) = mapDomainEqDegree p a e := by
    have : ∑ k, mapDomainEqDegree p a (y k) = mapDomainEqDegree p a e := by omega
    exact_mod_cast this
  have hsum' : ∑ k, submoduleInProof_699 * ((mapDomainEqDegree p a (y k) : ℝ) * p / (p : ℝ) ^ n) = submoduleInProof_699 * ((mapDomainEqDegree p a e : ℝ) * p / (p :
      ℝ) ^ n) := by
    rw [← Finset.mul_sum, ← Finset.sum_div, ← Finset.sum_mul, hsum]
  rw [hsum']
  have hpj : (mapDomainEqDegree p a u : ℝ) + mapDomainEqDegree p a e = (p : ℝ) ^ j := by exact_mod_cast h1
  have hp : (0 : ℝ) < p / (p : ℝ) ^ n := by
    have : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
    positivity
  have hAevalEqPow : (p : ℝ) ^ (j + 1) / (p : ℝ) ^ n = ((mapDomainEqDegree p a u : ℝ) + mapDomainEqDegree p a e) * (p / (p : ℝ) ^ n) := by
    rw [hpj, pow_succ]; ring
  rw [hAevalEqPow]
  have hU : (0 : ℝ) ≤ mapDomainEqDegree p a u := Nat.cast_nonneg _
  have hE : (0 : ℝ) ≤ mapDomainEqDegree p a e := Nat.cast_nonneg _
  have k1Impl := mul_nonneg (mul_nonneg (sub_nonneg.2 hu) hU) hp.le
  have k2Impl := mul_nonneg (mul_nonneg (sub_nonneg.2 he) hE) hp.le
  have e1 : ω u * ((mapDomainEqDegree p a u : ℝ) * p / (p : ℝ) ^ n) = ω u * (mapDomainEqDegree p a u : ℝ) * (p / (p : ℝ) ^
      n) := by ring
  have e2 : ω e * ((mapDomainEqDegree p a e : ℝ) * p / (p : ℝ) ^ n) = ω e * (mapDomainEqDegree p a e : ℝ) * (p / (p : ℝ) ^
      n) := by ring
  have e3Impl : submoduleInProof_699 * ((mapDomainEqDegree p a e : ℝ) * p / (p : ℝ) ^ n) = submoduleInProof_699 * (mapDomainEqDegree p a e : ℝ) * (p / (p : ℝ) ^
      n) := by ring
  rw [e1, e2, e3Impl]
  nlinarith

theorem succIdentity_9 {m N : ℕ} (ω : Fin (N + 1) → ℝ) (k : Fin N) {j : ℕ} {a : ProjectiveVarietiesCondition fun _ : Fin (N
    + 1) => m + 1}
    (h0 : mapDomainEqDegree p a 0 = m * p ^ j) (hk : mapDomainEqDegree p a k.succ = p ^ j) (ho : ∀ k', k' ≠ k → mapDomainEqDegree p a k'.succ =
        0) :
    asIdealEqP p ω a = (m * ω 0 + ω k.succ) * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ (m + 1)) := by
  rw [depIdentity, Fin.sum_univ_succ, Finset.sum_eq_single k (fun k' _ hk' => by
      rw [ho k' hk']; simp) (by simp),
    h0, hk]
  push_cast
  rw [pow_succ]
  ring

theorem sumIdentity_63 {n N : ℕ} (ω : Fin N → ℝ) (b : ProjectiveVarietiesCondition fun _ : Fin N => n) :
    asIdealEqP p ω b = ∑ k, ω k * asIdealEqP p (valuationLtOne_2 {k}) b := by
  rw [depIdentity]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [depIdentity, Finset.sum_eq_single k (fun l _ hl => by simp [valuationLtOne_2, hl]) (by simp)]
  simp [valuationLtOne_2]

theorem depMembership_6 {ι : Type} {dep : ι → ℕ} (ω : ι → ℝ) (v : elimInr dep) :
    (X v : idealMvPowerSeries K dep) ∈ submoduleDep p dep K ω (ω v.1.1 * natDegreeBound p v) := by
  rw [X, depIffSupport]
  intro a ha
  rw [Finset.mem_singleton.1 (support_monomial_subset ha), asIdealEqP, Finsupp.weight_single, one_smul]

theorem succPosMemSubmoduleDep {ι : Type} (m : ℕ) (ω : ι → ℝ) (l : ι) (k : ℕ) :
    (X (⟨(l, 0), Nat.succ_pos m⟩ : elimInr fun _ : ι => m + 1) : idealMvPowerSeries K fun _ : ι => m + 1) ^ k ∈
      submoduleDep p (fun _ : ι => m + 1) K ω (k * (ω l / (p : ℝ) ^ m)) := by
  refine qMemSubmoduleDep_6 (le_of_eq ?_) (powMemDep (depMembership_6 ω _) k)
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  simp only [natDegreeBound]
  field_simp
  ring

theorem grpOverMemSubmoduleDep_6 {ι : Type} (m : ℕ) (ω : ι → ℝ) (l : ι) :
    grpOver p (fun _ : ι => m + 1) K (X l) ∈ submoduleDep p (fun _ : ι => m + 1) K ω (ω l) := by
  rw [grpOver, aeval_X, aevalIdentityEqSuccPos_2]
  refine qMemSubmoduleDep_6 (le_of_eq ?_) (succPosMemSubmoduleDep m ω l (p ^ m))
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  push_cast
  field_simp
end primeDefectAxioms

section normLeEval
variable (N q d t : ℕ) {R : Type} [CommRing R]

theorem subfieldCarrierCoeff (hL : PrimeWittVectorCondition_8) (i ρ : Fin d) (a : Fin (N - 1) → WittVector p
    (ResidueGeometry.PrimeFieldClosure p))
    (ω : InrCarrierCarrier N q d (kappa5 N t) × Fin d → ℝ) (finsuppStrictBound : ℝ) (wn : Fin N → ℝ) (h0 : ω (InrCarrierCarrier.epImpl ρ, i) = finsuppStrictBound)
    (hn : ∀ k b, ω (InrCarrierCarrier.n ρ k b, i) = wn k) :
    ∀ l : Fin (N + 1), ∀ j < kappa10 N q t + 1, (subfieldCarrier_3 p N q d t i ρ a l).coeff j ∈
      submoduleDep p _ (ResidueGeometry.PrimeFieldClosure p) ω ((Fin.cases finsuppStrictBound wn : Fin (N + 1) → ℝ) l *
        ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ (kappa10 N q t + 1))) := by
  intro l j hj
  rcases Fin.eq_zero_or_eq_succ l with rfl | ⟨k, rfl⟩
  · have hc : (aevalIdentity p (fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (ResidueGeometry.PrimeFieldClosure p)
      (InrCarrierCarrier.epImpl ρ, i)).coeff j =
        X ⟨((InrCarrierCarrier.epImpl ρ, i), j), hj⟩ := by
      simp only [aevalIdentity, WittVector.coeff_mk, dif_pos hj]
      try rfl
    simp only [subfieldCarrier_3, Fin.cases_zero]
    rw [hc]
    refine qMemSubmoduleDep_6 (le_of_eq ?_) (depMembership_6 ω _)
    simp only [natDegreeBound, h0]
  · simp only [subfieldCarrier_3, Fin.cases_succ]
    refine depIffSupport.2 fun a' ha' => ?_
    obtain ⟨hs, hd⟩ := hL p (ResidueGeometry.PrimeFieldClosure p) _ (kappa10 N q t + 1) (Fin (N - 1)) a (fun b => (InrCarrierCarrier.n ρ
        k b, i)) j hj a' ha'
    rw [mulIdentity_208 ω (wn k) a' (fun v hvImpl => by
        obtain ⟨b, hb⟩ := hs v hvImpl; rw [← hb, hn]), hd]

theorem subfieldCarrierCoeff_2 (hL : PrimeWittVectorCondition_8) (hR : PrimeWittVectorCondition_9)
    (σ : Fin d → (R →+* WittVector p (ResidueGeometry.PrimeFieldClosure p))) (B : Fin q → Matrix (Fin N) (Fin N) R) (finiteIndexInProof_15
        : Fin d → Fin q)
    (M M₀ : ℤ) (jjImpl : ℕ) (j₁ j₂ : Fin N) (i ρ : Fin d) (a : Fin (N - 1) → WittVector p
        (ResidueGeometry.PrimeFieldClosure p))
    (ω : InrCarrierCarrier N q d (kappa5 N t) × Fin d → ℝ) (submoduleInProof_53 submoduleInProof_699 : ℝ) (hy : ∀ b j, ω (InrCarrierCarrier.y b j, i) = submoduleInProof_699)
    (hu : ∀ k b, ω (InrCarrierCarrier.n ρ k b, i) ≤ submoduleInProof_53) (he : ω (InrCarrierCarrier.epImpl ρ, i) + submoduleInProof_699 ≤ submoduleInProof_53) :
    ∀ l : Fin (N + 1), ∀ j < kappa10 N q t + 1, (subfieldCarrier_2 p N q d t σ B finiteIndexInProof_15 M M₀ jjImpl j₁ j₂ i ρ a
        l).coeff j ∈
      submoduleDep p _ (ResidueGeometry.PrimeFieldClosure p) ω ((Fin.cases 0 (fun _ => submoduleInProof_53) : Fin (N + 1) → ℝ) l *
        ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ (kappa10 N q t + 1))) := by
  intro l j hj
  rcases Fin.eq_zero_or_eq_succ l with rfl | ⟨k, rfl⟩
  · simp only [subfieldCarrier_2, subfieldCarrier, Pt.map, Fin.cases_zero, map_zero, WittVector.zero_coeff]
    exact Submodule.zero_mem _
  simp only [subfieldCarrier_2, Pt.map, Fin.cases_succ, WittVector.map_coeff]
  refine depMemSubmoduleDep_9 ω (fun _ => submoduleInProof_53)
    {x | ∃ b, x = ((.inl (ρ, k, b) : InrCarrierCarrier_2 N q d (kappa5 N t)), i)} _ ?_ ?_ ?_
  · rintro _ ⟨b, rfl⟩ j' hj'
    rw [subfieldEqAevalIdentity_2]
    refine depIffSupport.2 fun a' ha' => ?_
    have maxInProof_112 : ((InrCarrierCarrier.n ρ k b : InrCarrierCarrier N q d (kappa5 N t)), i) ≠ (InrCarrierCarrier.epImpl ρ, i) := by simp
    have hy' : ∀ j : Fin N, ((InrCarrierCarrier.y b j : InrCarrierCarrier N q d (kappa5 N t)), i) ≠ (InrCarrierCarrier.n ρ k b, i) ∧
        ((InrCarrierCarrier.y b j : InrCarrierCarrier N q d (kappa5 N t)), i) ≠ (InrCarrierCarrier.epImpl ρ, i) := fun j => by simp
    have hinj : Function.Injective fun j : Fin N => ((InrCarrierCarrier.y b j : InrCarrierCarrier N q d (kappa5 N t)), i) :=
      fun j j' h => by simpa using h
    obtain ⟨hs, h1, h2⟩ := hR p (ResidueGeometry.PrimeFieldClosure p) _ (kappa10 N q t + 1) N (fun j => σ i (B (finiteIndexInProof_15 ρ) k j))
      (InrCarrierCarrier.n ρ k b, i) (InrCarrierCarrier.epImpl ρ, i) (fun j => (InrCarrierCarrier.y b j, i)) maxInProof_112 hy' hinj j' hj' a' ha'
    exact submoduleBound_41 _ _ _ maxInProof_112 hy' hinj hs h1 h2 ω submoduleInProof_53 submoduleInProof_699 (fun j => hy b j) (hu k b) he
  · refine depIffSupport.2 fun a' ha' => ?_
    obtain ⟨_, hd⟩ := hL p (ResidueGeometry.PrimeFieldClosure p) _ (kappa10 N q t + 1) (Fin (N - 1)) (fun b => -a b)
      (fun b => ((.inl (ρ, k, b) : InrCarrierCarrier_2 N q d (kappa5 N t)), i)) j hj a' ha'
    rw [mulIdentity_208 (fun _ => submoduleInProof_53) submoduleInProof_53 a' (fun _ _ => rfl), hd]
  · intro a' ha' v hvImpl
    obtain ⟨hs, _⟩ := hL p (ResidueGeometry.PrimeFieldClosure p) _ (kappa10 N q t + 1) (Fin (N - 1)) (fun b => -a b)
      (fun b => ((.inl (ρ, k, b) : InrCarrierCarrier_2 N q d (kappa5 N t)), i)) j hj a' ha'
    obtain ⟨b, hb⟩ := hs v hvImpl
    exact ⟨b, hb.symm⟩

theorem subfieldMemSubmoduleDep_4 (hL : PrimeWittVectorCondition_8) {m N : ℕ} (subringMvPolynomial_2 : Matrix (Fin N) (Fin N) (WittVector
    p (ResidueGeometry.PrimeFieldClosure p)))
    {P : idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) fun _ : Fin N => m + 1} {D : ℝ} (hP : P ∈ submoduleDep_2 p _ (ResidueGeometry.PrimeFieldClosure p) 1
        D) :
    ev (ResidueGeometry.PrimeFieldClosure p) (fun _ : Fin N => m + 1) (wittVectorAevalIdentity p (ResidueGeometry.PrimeFieldClosure p) m N subringMvPolynomial_2) P ∈
      submoduleDep_2 p _ (ResidueGeometry.PrimeFieldClosure p) 1 D := by
  have h := depMemSubmoduleDep_10 (fun _ : Fin N => m + 1) (fun _ : Fin N => m + 1)
    (wittVectorAevalIdentity p (ResidueGeometry.PrimeFieldClosure p) m N subringMvPolynomial_2) (c := 1) (fun l j hj => depIffSupport_2.2 fun a ha => by
      obtain ⟨_, hd⟩ := hL p (ResidueGeometry.PrimeFieldClosure p) (Fin N) (m + 1) (Fin N) (fun j => subringMvPolynomial_2 l j) id j hj a ha
      rw [hd, one_mul]) hP
  rwa [one_mul] at h

theorem subfieldMemSubmoduleDep_2 (hS : PrimeCharPCondition_32) {m N : ℕ} {P' : idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) fun _ : Fin N => m +
    1} {D : ℝ}
    (hP : P' ∈ submoduleDep_2 p _ (ResidueGeometry.PrimeFieldClosure p) 1 D) :
    ev (ResidueGeometry.PrimeFieldClosure p) (fun _ : Fin N => m + 1) (wittVectorAevalIdentity_3 p (ResidueGeometry.PrimeFieldClosure p) m N) P' ∈
      submoduleDep_2 p _ (ResidueGeometry.PrimeFieldClosure p) 1 ((m + 1) * D) :=
  depMemSubmoduleDep_10 (fun _ : Fin N => m + 1) (fun _ : Fin (N + 1) => m + 1) (wittVectorAevalIdentity_3 p
      (ResidueGeometry.PrimeFieldClosure p) m N)
    (c := (m + 1 : ℝ)) (fun k j hj => depIffSupport_2.2 fun a ha => by
      obtain ⟨h0, hk, ho⟩ := hS p (ResidueGeometry.PrimeFieldClosure p) m N k j hj a ha
      rw [succIdentity_9 1 k h0 hk ho]
      simp) hP

theorem subfieldMemSubmoduleDep_3 (hS : PrimeCharPCondition_32) {m N : ℕ} (ω' : Fin (N + 1) → ℝ)
    {P' : idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) fun _ : Fin N => m + 1} {constantZeroImpl : ℝ}
    (hP : P' ∈ submoduleDep p _ (ResidueGeometry.PrimeFieldClosure p) (fun k => (m : ℝ) * ω' 0 + ω' k.succ) constantZeroImpl) :
    ev (ResidueGeometry.PrimeFieldClosure p) (fun _ : Fin N => m + 1) (wittVectorAevalIdentity_3 p (ResidueGeometry.PrimeFieldClosure p) m N) P' ∈
      submoduleDep p _ (ResidueGeometry.PrimeFieldClosure p) ω' constantZeroImpl :=
  depMemSubmoduleDep_8 ω' _ (wittVectorAevalIdentity_3 p (ResidueGeometry.PrimeFieldClosure p) m N) (fun k j hj => depIffSupport.2 fun a ha => by
    obtain ⟨h0, hk, ho⟩ := hS p (ResidueGeometry.PrimeFieldClosure p) m N k j hj a ha
    exact le_of_eq (succIdentity_9 ω' k h0 hk ho)) hP
end normLeEval

section low
variable (N q d t : ℕ) {R : Type} [CommRing R]

theorem insertRangeMemSubmoduleDep (hL : PrimeWittVectorCondition_8) (hR : PrimeWittVectorCondition_9)
    (σ : Fin d → (R →+* WittVector p (ResidueGeometry.PrimeFieldClosure p))) (B : Fin q → Matrix (Fin N) (Fin N) R) (finiteIndexInProof_15
        : Fin d → Fin q)
    (M M₀ : ℤ) (jjImpl : ℕ) (j₁ j₂ : Fin N) (i ρ : Fin d) (a : Fin (N - 1) → WittVector p
        (ResidueGeometry.PrimeFieldClosure p))
    (P : idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) fun _ : Fin N => kappa10 N q t + 1)
    (ω : InrCarrierCarrier N q d (kappa5 N t) × Fin d → ℝ) (finsuppStrictBound : ℝ) (wn : Fin N → ℝ) (submoduleInProof_53 submoduleInProof_699 submoduleConstantZero constantZeroImpl : ℝ)
    (h0 : ω (InrCarrierCarrier.epImpl ρ, i) = finsuppStrictBound) (hn : ∀ k b, ω (InrCarrierCarrier.n ρ k b, i) = wn k) (hy : ∀ b j, ω (InrCarrierCarrier.y b
        j, i) = submoduleInProof_699)
    (hu : ∀ k, wn k ≤ submoduleInProof_53) (he : finsuppStrictBound + submoduleInProof_699 ≤ submoduleInProof_53) (hWr : 0 ≤ submoduleInProof_53)
    (hminImpl : ∀ l, submoduleConstantZero ≤ (Fin.cases finsuppStrictBound wn : Fin (N + 1) → ℝ) l) (hMatrixBound : submoduleConstantZero ≤ submoduleInProof_53)
    (hQ : subfieldInProof_28 p N q d t σ B i (finiteIndexInProof_15 ρ) P ∈ submoduleDep p _ (ResidueGeometry.PrimeFieldClosure p) (Fin.cases finsuppStrictBound wn : Fin (N +
        1) → ℝ) constantZeroImpl) :
    insertRange_2 p N q d t σ B finiteIndexInProof_15 M M₀ jjImpl j₁ j₂ i ρ a P ∈ submoduleDep p _ (ResidueGeometry.PrimeFieldClosure p) ω (constantZeroImpl + (submoduleInProof_53 -
        submoduleConstantZero)) := by
  classical
  refine Submodule.sum_mem _ fun I hI => ?_
  have hlt := (Finset.mem_filter.1 hI).2
  have h1 := depMemSubmoduleDep_8 ω _ (subfieldCarrier_3 p N q d t i ρ a)
    (subfieldCarrierCoeff N q d t hL i ρ a ω finsuppStrictBound wn h0 hn) (depMembership I hQ)
  have hm : (monomial I 1 : idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) fun _ : Fin (N + 1) => kappa10 N q t + 1) ∈
      submoduleDep p _ (ResidueGeometry.PrimeFieldClosure p) (Fin.cases 0 (fun _ => submoduleInProof_53) : Fin (N + 1) → ℝ)
        (asIdealEqP p (Fin.cases 0 (fun _ => submoduleInProof_53) : Fin (N + 1) → ℝ) I) :=
    depIffSupport.2 fun b hb => by rw [Finset.mem_singleton.1 (support_monomial_subset hb)]
  have h2 := depMemSubmoduleDep_8 ω _ (subfieldCarrier_2 p N q d t σ B finiteIndexInProof_15 M M₀ jjImpl j₁ j₂ i ρ a)
    (subfieldCarrierCoeff_2 N q d t hL hR σ B finiteIndexInProof_15 M M₀ jjImpl j₁ j₂ i ρ a ω submoduleInProof_53 submoduleInProof_699 hy
      (fun k b => (hn k b).trans_le (hu k)) (h0 ▸ he)) hm
  refine qMemSubmoduleDep_6 ?_ (mulMemDep h1 h2)
  have hI0 : 0 ≤ asIdealEqP p 1 I := degreeNonneg (fun _ => zero_le_one) I
  have hlo : submoduleConstantZero * asIdealEqP p 1 I ≤ asIdealEqP p (Fin.cases finsuppStrictBound wn : Fin (N + 1) → ℝ) I := by
    rw [← mulIdentity_208 (fun _ => submoduleConstantZero) submoduleConstantZero I (fun _ _ => rfl)]
    exact supportIdentitySumLeSumLe hminImpl I
  have hhi : asIdealEqP p (Fin.cases 0 (fun _ => submoduleInProof_53) : Fin (N + 1) → ℝ) I ≤ submoduleInProof_53 * asIdealEqP p 1 I := by
    rw [← mulIdentity_208 (fun _ => submoduleInProof_53) submoduleInProof_53 I (fun _ _ => rfl)]
    refine supportIdentitySumLeSumLe (fun l => ?_) I
    rcases Fin.eq_zero_or_eq_succ l with rfl | ⟨k, rfl⟩
    · simpa using hWr
    · simp
  nlinarith
end low

section term
variable (N q d t u : ℕ) {R : Type} [CommRing R]

variable (p) in
def subfieldCarrier_4 (σ : Fin d → (R →+* WittVector p (ResidueGeometry.PrimeFieldClosure p))) (B : Fin q → Matrix (Fin N) (Fin
    N) R)
    (finiteIndexInProof_15 : Fin d → Fin q) (M M₀ : ℤ) (jjImpl : ℕ) (j₁ j₂ : Fin N) (i ρ₀ : Fin d) (cn : Fin d → ℕ) (W : ℕ)
    (a : Fin (N - 1) → WittVector p (ResidueGeometry.PrimeFieldClosure p)) (P : idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) fun _ : Fin N => kappa10
        N q t + 1) :
    SubfieldCarrier_2 p N q d t :=
  (∏ ρ ∈ Finset.univ.erase ρ₀, grpOver p (fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1)
      (ResidueGeometry.PrimeFieldClosure p)
      (X (InrCarrierCarrier.epImpl ρ, i)) ^ cn ρ) *
    X (elimInr_20 N q d t (InrCarrierCarrier.epImpl ρ₀, i)) ^ (p ^ kappa10 N q t * (cn ρ₀ - kappa12 N q d t) - (kappa10 N q t + 1) *
        W) *
    grpOver p (fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (ResidueGeometry.PrimeFieldClosure p) (X (InrCarrierCarrier.n'
            ρ₀, i)) ^ kappa12 N q d t *
    insertRange_2 p N q d t σ B finiteIndexInProof_15 M M₀ jjImpl j₁ j₂ i ρ₀ a P

theorem powEqAdd_3 {m T W cn : ℕ} {γ : ℝ} (hW : (W : ℝ) = γ * (p : ℝ) ^ m) (hT : T ≤ cn)
    (hle : (m + 1) * W ≤ p ^ m * (cn - T)) :
    ((p ^ m * (cn - T) - (m + 1) * W : ℕ) : ℝ) / (p : ℝ) ^ m = cn - T - (m + 1) * γ := by
  have hp : (p : ℝ) ^ m ≠ 0 := pow_ne_zero _ (by exact_mod_cast (Fact.out : p.Prime).ne_zero)
  rw [Nat.cast_sub hle, Nat.cast_mul, Nat.cast_sub hT, Nat.cast_mul, hW]
  push_cast
  field_simp

theorem subfieldCarrierMemSubmoduleDep (σ : Fin d → (R →+* WittVector p (ResidueGeometry.PrimeFieldClosure p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (finiteIndexInProof_15 : Fin d → Fin q) (M M₀ : ℤ) (jjImpl : ℕ) (j₁ j₂ : Fin
        N) (i ρ₀ : Fin d)
    (cn : Fin d → ℕ) (W : ℕ) (a : Fin (N - 1) → WittVector p (ResidueGeometry.PrimeFieldClosure p))
    (P : idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) fun _ : Fin N => kappa10 N q t + 1) (ω : InrCarrierCarrier N q d (kappa5 N t) × Fin d → ℝ)
    (finsuppStrictBound wn Bl : ℝ) (h0 : ∀ ρ, ω (InrCarrierCarrier.epImpl ρ, i) = finsuppStrictBound) (hn : ω (InrCarrierCarrier.n' ρ₀, i) = wn)
    (hlowImpl : insertRange_2 p N q d t σ B finiteIndexInProof_15 M M₀ jjImpl j₁ j₂ i ρ₀ a P ∈ submoduleDep p _ (ResidueGeometry.PrimeFieldClosure p) ω Bl)
    (hsum : ∑ ρ, cn ρ = kappa13 N q d t * kappa12 N q d t) :
    subfieldCarrier_4 p N q d t σ B finiteIndexInProof_15 M M₀ jjImpl j₁ j₂ i ρ₀ cn W a P ∈ submoduleDep p _ (ResidueGeometry.PrimeFieldClosure p) ω
      (((kappa13 N q d t * kappa12 N q d t : ℕ) - cn ρ₀ : ℝ) * finsuppStrictBound +
        ((p ^ kappa10 N q t * (cn ρ₀ - kappa12 N q d t) - (kappa10 N q t + 1) * W : ℕ) : ℝ) * (finsuppStrictBound / (p : ℝ) ^
            kappa10 N q t) +
        kappa12 N q d t * wn + Bl) := by
  have h1 := prodMemSubmoduleDep_2 ω (Finset.univ.erase ρ₀)
    (fun ρ => grpOver p (fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (ResidueGeometry.PrimeFieldClosure p) (X
        (InrCarrierCarrier.epImpl ρ, i)))
    cn (fun ρ => ω (InrCarrierCarrier.epImpl ρ, i)) (fun ρ _ => grpOverMemSubmoduleDep_6 (kappa10 N q t) ω _)
  have h2 := succPosMemSubmoduleDep (p := p) (K := ResidueGeometry.PrimeFieldClosure p) (ι := InrCarrierCarrier N q d (kappa5 N t) × Fin
      d) (kappa10 N q t) ω (InrCarrierCarrier.epImpl ρ₀, i)
    (p ^ kappa10 N q t * (cn ρ₀ - kappa12 N q d t) - (kappa10 N q t + 1) * W)
  have h3 := powMemDep (grpOverMemSubmoduleDep_6 (p := p) (K := ResidueGeometry.PrimeFieldClosure p) (ι := InrCarrierCarrier N q d (kappa5 N
      t) × Fin d) (kappa10 N q t) ω (InrCarrierCarrier.n' ρ₀, i)) (kappa12 N q d t)
  refine qMemSubmoduleDep_6 (le_of_eq ?_) (mulMemDep (mulMemDep (mulMemDep h1 h2) h3) hlowImpl)
  have hs : (∑ ρ ∈ Finset.univ.erase ρ₀, (cn ρ : ℝ)) = ((kappa13 N q d t * kappa12 N q d t : ℕ) :
      ℝ) - cn ρ₀ := by
    have := Finset.sum_erase_add Finset.univ cn (Finset.mem_univ ρ₀)
    rw [hsum] at this
    have h' : ((∑ ρ ∈ Finset.univ.erase ρ₀, cn ρ : ℕ) : ℝ) + cn ρ₀ = ((kappa13 N q d t * kappa12 N q d t :
        ℕ) : ℝ) := by
      exact_mod_cast this
    push_cast at h' ⊢
    linarith
  simp only [h0, hn, ← Finset.sum_mul, hs]
  try push_cast
  try ring
end term

section eqZeroOrEqSucc_3
variable (N q d t u : ℕ) {R : Type} [CommRing R]

omit [Fact p.Prime] in
theorem grpOverEqSuccPos_2 {K ι : Type} [Field K] (m : ℕ) (l : ι) :
    grpOver p (fun _ : ι => m + 1) K (X l) = X (⟨(l, 0), Nat.succ_pos m⟩ : elimInr fun _ : ι => m +
            1) ^ p ^ m := by
  rw [grpOver, aeval_X, aevalIdentityEqSuccPos_2, Nat.add_sub_cancel]
  try rfl

theorem grpOverMemSubmodule_2 (σ : Fin d → (R →+* WittVector p (ResidueGeometry.PrimeFieldClosure p))) (B : Fin q → Matrix
    (Fin N) (Fin N) R)
    (finiteIndexInProof_15 : Fin d → Fin q) (M M₀ : ℤ) (jjImpl : ℕ) (j₁ j₂ : Fin N) (i : Fin d) :
    grpOver p (fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (ResidueGeometry.PrimeFieldClosure p) (X (InrCarrierCarrier.maxLeRange,
            i)) -
            (∑ ρ, grpOver p (fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (ResidueGeometry.PrimeFieldClosure p) (X
                (InrCarrierCarrier.epImpl ρ, i))) ^
              kappa13 N q d t * grpOver p (fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t +
                      1) (ResidueGeometry.PrimeFieldClosure p) (X (InrCarrierCarrier.polynomialMvPolynomial, i)) ∈
      submoduleInProof_15 p (ResidueGeometry.PrimeFieldClosure p) (kappa10 N q t + 1) (kappa22 N q d t u)
        (subfieldInProof_9 p N q d t σ B finiteIndexInProof_15 M M₀ jjImpl j₁ j₂ (kappa10 N q t + 1)) := by
  have h := elimInrHsupp N q d t u p R σ B finiteIndexInProof_15 M M₀ jjImpl j₁ j₂ (.inr (.inr (.inl
      0))) i (oneBound_88 N q d t u)
  simpa [mvPolynomialInProof_40, mvPolynomialInProof_65, map_sub, map_mul, map_pow, map_sum, rename_X, map_X] using h

theorem grpOverMemSubmodule (σ : Fin d → (R →+* WittVector p (ResidueGeometry.PrimeFieldClosure p))) (B : Fin q →
    Matrix (Fin N) (Fin N) R)
    (finiteIndexInProof_15 : Fin d → Fin q) (M M₀ : ℤ) (jjImpl : ℕ) (j₁ j₂ : Fin N) (i ρ : Fin d) :
    grpOver p (fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (ResidueGeometry.PrimeFieldClosure p) (X (InrCarrierCarrier.n' ρ,
            i)) -
            grpOver p (fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (ResidueGeometry.PrimeFieldClosure p) (X
                    (InrCarrierCarrier.epImpl ρ, i)) *
              grpOver p (fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (ResidueGeometry.PrimeFieldClosure p) (X
                      (InrCarrierCarrier.polynomialMvPolynomial, i)) ∈
      submoduleInProof_15 p (ResidueGeometry.PrimeFieldClosure p) (kappa10 N q t + 1) (kappa22 N q d t u)
        (subfieldInProof_9 p N q d t σ B finiteIndexInProof_15 M M₀ jjImpl j₁ j₂ (kappa10 N q t + 1)) := by
  have h := elimInrHsupp N q d t u p R σ B finiteIndexInProof_15 M M₀ jjImpl j₁ j₂ (.inr (.inl
      ρ)) i (oneBound_88 N q d t u)
  simpa [mvPolynomialInProof_40, mvPolynomialInProof_65, map_sub, map_mul, rename_X, map_X] using h
end eqZeroOrEqSucc_3

end ExplicitBounds.SubspaceTheorem
