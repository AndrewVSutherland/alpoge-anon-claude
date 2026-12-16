import P.AbcPolynomialMethod.BinaryFormAbc.ResidualByPow
import P.AbcPolynomialMethod.AllDegreesAbcConstants.MvPolynomial

section

noncomputable section
namespace Arithmetic.BinaryForms.WittVectorWeights
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial Arithmetic.modularFormCard Arithmetic.BinaryForms
open ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials.SupportMonomialSubsetWeightTheory (isHomogeneousEqPow)

namespace MvPolynomialIsHomogeneousCondition_16

variable {K : Type} [Field K] {d r : ℕ}

theorem totalDegreeLeN {σ : Type} {φ : MvPolynomial σ K} {n : ℕ}
    (hφ : φ.IsHomogeneous n) : φ.totalDegree ≤ n := by
  by_cases h0 : φ = 0
  · simp [h0]
  · exact (hφ.totalDegree h0).le

theorem totalDegreeLeB {σ ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ K) (n : ℕ)
    (hf : ∀ j ∈ s, (f j).totalDegree ≤ n) : (∑ j ∈ s, f j).totalDegree ≤ n :=
  (totalDegree_finsetSum _ _).trans (Finset.sup_le hf)

theorem mvPolynomialEqZero_9 {σ : Type} (n : ℕ) : ((n : MvPolynomial σ K)).totalDegree = 0 := by
  rw [← map_natCast (C : K →+* MvPolynomial σ K) n]
  exact totalDegree_C _

def totalDegreeMul (r : ℕ) (i : Fin d) : Fin 2 → IhCases r × Fin d :=
  ![(IhCases.valuationEqSubring, i), (IhCases.polynomialMvPolynomial_4, i)]

def mvPolynomialInProof_342 (h : MvPolynomial (Fin 2) K) : MvPolynomial (Fin 2) K :=
  rename (Equiv.swap (0 : Fin 2) 1) h

theorem mvPolynomialNeZero_34 {h : MvPolynomial (Fin 2) K} (h0 : h ≠ 0) : mvPolynomialInProof_342 h ≠ 0 := by
  intro e
  apply h0
  exact rename_injective _ (Equiv.swap (0 : Fin 2) 1).injective (by rw [map_zero]; exact e)

theorem mvPolynomialIsHomogeneous_34 {h : MvPolynomial (Fin 2) K} {δ : ℕ} (hh : h.IsHomogeneous δ) :
    (mvPolynomialInProof_342 h).IsHomogeneous δ :=
  hh.rename_isHomogeneous

theorem renameIdentity_16 (h : Fin d → MvPolynomial (Fin 2) K) (i : Fin d) :
    rename (totalDegreeMul r i) (mvPolynomialInProof_342 (h i)) = mvPolynomialInProof_63 K d r h i := by
  have e : (rename (totalDegreeMul r i) : MvPolynomial (Fin 2) K →ₐ[K] _).comp
      (rename (Equiv.swap (0 : Fin 2) 1)) = aeval ![X (IhCases.polynomialMvPolynomial_4, i), X (IhCases.valuationEqSubring, i)] :=
    algHom_ext fun j => by fin_cases j <;> simp [totalDegreeMul]
  exact DFunLike.congr_fun e (h i)

def mvPolynomialInProof_60 (r : ℕ) (i : Fin d) : MvPolynomial (IhCases r × Fin d) K :=
  X (IhCases.inlInr_9, i) * X (IhCases.polynomialMvPolynomial_4, i) + X (IhCases.inlInr_12, i) * X (IhCases.valuationEqSubring, i)

def mvPolynomialInProof_510 (r : ℕ) (i : Fin d) (G k : ℕ) : MvPolynomial (IhCases r × Fin d) K :=
  X (IhCases.inlInr_9, i) ^ k * X (IhCases.inlInr_12, i) ^ (G - k) *
      (G.choose k : MvPolynomial (IhCases r × Fin d) K)

def mvPolynomialInProof_542 (r : ℕ) (i : Fin d) (c : K) (G : ℕ) : MvPolynomial (IhCases r × Fin d) K :=
  ∑ j ∈ Finset.range G, mvPolynomialInProof_60 r i ^ j * C c ^ (G - 1 - j)

theorem mvPolynomialInProof_486 (i : Fin d) :
    (mvPolynomialInProof_60 (K := K) r i).totalDegree ≤ 2 := by
  unfold mvPolynomialInProof_60
  refine (totalDegree_add _ _).trans (max_le ?_ ?_) <;>
    refine (totalDegree_mul _ _).trans ?_ <;> simp

theorem mvPolynomialInProof_582 (i : Fin d) {G k : ℕ} (hk : k ≤ G) :
    (mvPolynomialInProof_510 (K := K) r i G k).totalDegree ≤ G := by
  unfold mvPolynomialInProof_510
  have h1 := totalDegree_mul (X (IhCases.inlInr_9, i) ^ k * X (IhCases.inlInr_12, i) ^ (G - k) :
    MvPolynomial (IhCases r × Fin d) K) (G.choose k : MvPolynomial (IhCases r × Fin d) K)
  have h2 := totalDegree_mul (X (IhCases.inlInr_9, i) ^ k : MvPolynomial (IhCases r × Fin d) K)
    (X (IhCases.inlInr_12, i) ^ (G - k))
  rw [mvPolynomialEqZero_9] at h1
  simp only [totalDegree_X_pow] at h2
  omega

theorem mvPolynomialLeMul_3 (i : Fin d) (c : K) (G : ℕ) :
    (mvPolynomialInProof_542 r i c G).totalDegree ≤ 2 * G := by
  refine totalDegreeLeB _ _ _ fun j hj => ?_
  have hj' := Finset.mem_range.mp hj
  have h1 := totalDegree_mul (mvPolynomialInProof_60 (K := K) r i ^ j) (C c ^ (G - 1 - j))
  have h2 := totalDegree_pow (mvPolynomialInProof_60 (K := K) r i) j
  have h3 := Nat.mul_le_mul_left j (mvPolynomialInProof_486 (K := K) (r := r) i)
  have h4 : (C c ^ (G - 1 - j) : MvPolynomial (IhCases r × Fin d) K).totalDegree = 0 := by
    rw [← map_pow, totalDegree_C]
  omega

theorem totalDegreeEqMvPolynomial (h : Fin d → MvPolynomial (Fin 2) K) (δ G : ℕ) (i : Fin d)
    (h0 : h i ≠ 0)
    (hh : (h i).IsHomogeneous δ) :
    ∃ Q₁ Q₂ : MvPolynomial (IhCases r × Fin d) K, Q₁.totalDegree ≤ 2 * G ∧ Q₂.totalDegree ≤ G + δ ∧
      mvPolynomialInProof_63 K d r h i * Q₁ + X (IhCases.polynomialMvPolynomial_4, i) ^ G * Q₂ =
        X (IhCases.polynomialMvPolynomial_4, i) ^ δ * mvPolynomialInProof_60 r i ^ G := by
  have key : ∀ k : ℕ, ∃ q₁ q₂ : MvPolynomial (Fin 2) K, q₁.IsHomogeneous G ∧ q₂.IsHomogeneous δ ∧
      (k ≤ G → X 1 ^ δ * (X 1 ^ k * X 0 ^ (G - k)) = mvPolynomialInProof_342 (h i) * q₁ + X 1 ^ G * q₂) := by
    intro k
    by_cases hk : k ≤ G
    · have hF : (X 1 ^ k * X 0 ^ (G - k) : MvPolynomial (Fin 2) K).IsHomogeneous G := by
        have := (isHomogeneous_X_pow (R := K) (1 : Fin 2) k).mul
            (isHomogeneous_X_pow (R := K) (0 : Fin 2) (G - k))
        convert this using 1
        omega
      obtain ⟨q₁, q₂, h₁, h₂, e⟩ := isHomogeneousEqPow (mvPolynomialNeZero_34 h0) (mvPolynomialIsHomogeneous_34 hh) hF
          (G := G) le_rfl
      exact ⟨q₁, q₂, h₁, by convert h₂ using 1; omega, fun _ => e⟩
    · exact ⟨0, 0, isHomogeneous_zero _ _ _, isHomogeneous_zero _ _ _, fun h' => absurd h' hk⟩
  choose q₁ q₂ h₁ h₂ e using key
  refine ⟨∑ k ∈ Finset.range (G + 1), mvPolynomialInProof_510 r i G k * rename (totalDegreeMul r i) (q₁ k),
    ∑ k ∈ Finset.range (G + 1), mvPolynomialInProof_510 r i G k * rename (totalDegreeMul r i) (q₂ k), ?_, ?_, ?_⟩
  · refine totalDegreeLeB _ _ _ fun k hk => ?_
    have hk' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    exact (totalDegree_mul _ _).trans ((add_le_add (mvPolynomialInProof_582 i hk')
      ((totalDegree_rename_le _ _).trans (totalDegreeLeN (h₁ k)))).trans
          (by omega))
  · refine totalDegreeLeB _ _ _ fun k hk => ?_
    have hk' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    exact (totalDegree_mul _ _).trans ((add_le_add (mvPolynomialInProof_582 i hk')
      ((totalDegree_rename_le _ _).trans (totalDegreeLeN (h₂ k)))).trans
          (by omega))
  · rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, mvPolynomialInProof_60, add_pow,
        Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    have algebraMapIdentity_6 := congrArg (rename (totalDegreeMul r i)) (e k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)))
    have pairIdentity : totalDegreeMul r i 0 = (IhCases.valuationEqSubring, i) := rfl
    have f1 : totalDegreeMul r i 1 = (IhCases.polynomialMvPolynomial_4, i) := rfl
    simp only [map_mul, map_add, map_pow, rename_X, renameIdentity_16, pairIdentity, f1] at algebraMapIdentity_6
    unfold mvPolynomialInProof_510
    simp only [mul_pow]
    linear_combination (-(X (IhCases.inlInr_9, i) ^ k * X (IhCases.inlInr_12, i) ^ (G - k) *
      (G.choose k : MvPolynomial (IhCases r × Fin d) K))) * algebraMapIdentity_6

end MvPolynomialIsHomogeneousCondition_16

open MvPolynomialIsHomogeneousCondition_16 in
theorem mvPolynomialTotalDegreeNeg : MvPolynomialIsHomogeneousCondition_16 := by
  intro K _ d r h δ G c i h0 hh _
  obtain ⟨Q₁, Q₂, hQ₁, hQ₂, hsum⟩ := totalDegreeEqMvPolynomial (r := r) h (δ i) G i h0 hh
  refine ⟨Q₁, Q₂, -(X (IhCases.polynomialMvPolynomial_4, i) ^ δ i * mvPolynomialInProof_542 r i c G), hQ₁, hQ₂, ?_, ?_⟩
  · rw [totalDegree_neg]
    have := totalDegree_mul (X (IhCases.polynomialMvPolynomial_4, i) ^ δ i : MvPolynomial (IhCases r × Fin d) K)
      (mvPolynomialInProof_542 r i c G)
    have := mvPolynomialLeMul_3 (r := r) i c G
    simp only [totalDegree_X_pow] at *
    omega
  · have hg : mvPolynomialInProof_542 r i c G * (mvPolynomialInProof_60 r i - C c) = mvPolynomialInProof_60 r i ^ G - C c ^ G :=
      geom_sum₂_mul _ _ _
    have hb : mvPolynomialInProof_157 K d r c i = mvPolynomialInProof_60 r i - C c := rfl
    rw [hb]
    linear_combination (-1 : MvPolynomial (IhCases r × Fin d) K) * hsum + X
        (IhCases.polynomialMvPolynomial_4, i) ^ δ i * hg

end Arithmetic.BinaryForms.WittVectorWeights

end

end

section

noncomputable section
namespace Arithmetic.BinaryForms.WittVectorWeights
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial Arithmetic.modularFormCard Arithmetic.BinaryForms

namespace PrimeWittVectorCondition_2

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {m : ℕ}

variable (p m) in
private def depInProof_41 (v : elimInr (depInProof 3 (m + 1))) : ℤ := if v.1.1 = 1 then 0 else (p : ℤ) ^ v.1.2

omit [Fact p.Prime] in
private theorem univGt (σ : ℤ) (t : Fin 3) :
    WittVectorDegrees.AnalyticAtCondition (WittVectorDegrees.mvPolynomialInProof_14 K fun v => σ * depInProof_41 p m v) (if t = 1 then 0 else σ) m
        (aevalIdentity p (depInProof 3 (m + 1)) K t) := by
  intro j hj
  have hj' : j < depInProof 3 (m + 1) t := Nat.lt_succ_of_le hj
  let w : elimInr (depInProof 3 (m + 1)) := ⟨(t, j), hj'⟩
  have hc : (aevalIdentity p (depInProof 3 (m + 1)) K t).coeff j = X w := by
    rw [aevalIdentity, WittVector.coeff_mk, dite_eq_left hj']
  have hw : (if t = 1 then 0 else σ) * (p : ℤ) ^ j = σ * depInProof_41 p m w := by
    by_cases ht : t = 1 <;> simp [depInProof_41, w, ht]
  rw [hc, hw]
  exact WittVectorDegrees.mvPolynomialMembership_2 (R := K) (fun v => σ * depInProof_41 p m v) w

private theorem wittVectorGt_3 (σ : ℤ) (θ : WittVector p K) :
    WittVectorDegrees.AnalyticAtCondition (WittVectorDegrees.mvPolynomialInProof_14 K fun v => σ * depInProof_41 p m v) 0 m
        (WittVector.map (C : K →+* idealMvPowerSeries K (depInProof 3 (m + 1))) θ) := by
  intro j _
  rw [WittVector.map_coeff, zero_mul]
  exact WittVectorDegrees.mvPolynomialMembership _ _

private theorem mulGt_18 (σ : ℤ) (θ : WittVector p K) (e : ℕ) (i : Fin 2) :
    WittVectorDegrees.AnalyticAtCondition (WittVectorDegrees.mvPolynomialInProof_14 K fun v => σ * depInProof_41 p m v) σ m (finrankIdentityDep p K m θ e i) := by
  have h0 := univGt (p := p) (K := K) (m := m) σ 0
  have h1 := univGt (p := p) (K := K) (m := m) σ 1
  have h2 := univGt (p := p) (K := K) (m := m) σ 2
  rw [ite_eq_right (by decide)] at h0 h2
  rw [ite_eq_left rfl] at h1
  have hθ := ((wittVectorGt_3 σ θ).mul h0).of_eqImpl (zero_add σ)
  have hl := ((h1.pow e).mul h2).of_eqImpl (δ := σ) (by ring)
  fin_cases i
  · exact h0
  · exact hθ.add hl

private theorem finsuppEqSum_8 {θ : WittVector p K} {e : ℕ} {a : ProjectiveVarietiesCondition (depInProof 2 (m + 1))} {c : K}
    {b : ProjectiveVarietiesCondition (depInProof 3 (m + 1))} (hb : b ∈ (ev K _ (finrankIdentityDep p K m θ e) (monomial a c)).support) :
    Finsupp.weight (depInProof_41 p m) b = ∑ i, (mapDomainEqDegree p a i : ℤ) := by
  have key : ∀ σ : ℤ, σ * Finsupp.weight (depInProof_41 p m) b ≤ σ * ∑ i, (mapDomainEqDegree p a i : ℤ) := by
    intro σ
    have logHeightLeFinrank : ev K _ (finrankIdentityDep p K m θ e) (monomial a c) ∈
        (WittVectorDegrees.mvPolynomialInProof_14 K fun v => σ * depInProof_41 p m v).F (σ * ∑ i, (mapDomainEqDegree p a i : ℤ)) := by
      refine depMembership_7 (K := K) (dep := depInProof 2 (m + 1)) (WittVectorDegrees.mvPolynomialInProof_14 K fun v => σ * depInProof_41 p m v)
          (WittVectorDegrees.monotoneMvPolynomial _)
        (fun c => ?_) (z := finrankIdentityDep p K m θ e) (g := fun _ => σ)
            (fun i j hj => ?_) fun a' ha' => ?_
      · rw [algebraMap_eq]; exact WittVectorDegrees.mvPolynomialMembership _ c
      · exact mulGt_18 σ θ e i j (Nat.le_of_lt_succ hj)
      · rw [Finset.mem_singleton.1 (support_monomial_subset ha'), Finset.mul_sum]
    have hle := WittVectorDegrees.mvPolynomialIffSupport.1 logHeightLeFinrank b hb
    have hσ : Finsupp.weight (fun v => σ * depInProof_41 p m v) b = σ * Finsupp.weight (depInProof_41 p m) b := by
      simp only [Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum, mul_smul_comm]
    rwa [hσ] at hle
  have h1 := key 1
  have h2 := key (-1)
  linarith

omit [Fact p.Prime] in
private theorem finsuppEqSum_15 (a : ProjectiveVarietiesCondition (depInProof 2 (m + 1))) :
    Finsupp.weight (depInProof_2 p (depInProof 2 (m + 1))) a = ∑ i, mapDomainEqDegree p a i := by
  induction a using Finsupp.induction_linear with
  | zero => simp [mapDomainEqDegree]
  | add a b ha hb =>
    rw [map_add, ha, hb, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by simp [mapDomainEqDegree]
  | single v k =>
    rw [Finsupp.weight_single, Finset.sum_eq_single v.1.1]
    · simp [mapDomainEqDegree, depInProof_2, Finsupp.weight_single]
    · intro i _ hi
      simp [mapDomainEqDegree, Finsupp.weight_single, Ne.symm hi]
    · simp

private theorem finsuppIdentity_73 {θ : WittVector p K} {e : ℕ} {I : ProjectiveVarietiesCondition (depInProof 2 (m + 1))}
    {P : idealMvPowerSeries K (depInProof 2 (m + 1))} {b : ProjectiveVarietiesCondition (depInProof 3 (m + 1))}
    (hb : b ∈ (ev K _ (finrankIdentityDep p K m θ e) (D p K I P)).support) :
    ∃ a ∈ P.support, (Finsupp.weight (depInProof_2 p (depInProof 2 (m + 1))) a : ℤ) =
      Finsupp.weight (depInProof_41 p m) b + Finsupp.weight (depInProof_2 p (depInProof 2 (m + 1))) I := by
  classical
  rw [(D p K I P).as_sum, map_sum] at hb
  obtain ⟨a', ha', hb'⟩ := Finset.mem_biUnion.1 (support_sum hb)
  obtain ⟨a, ha, htwImpl⟩ := addIdentity_12 ha'
  refine ⟨a, ha, ?_⟩
  rw [finsuppEqSum_8 hb', finsuppEqSum_15, finsuppEqSum_15, htwImpl]
  simp [Finset.sum_add_distrib]

private theorem pMembership_7 {θ : WittVector p K} {e : ℕ} {g : ℝ}
    {P P' : idealMvPowerSeries K (depInProof 2 (m + 1))} {N : ℕ}
    (h : P + P' ∈ submoduleInProof_85 p K m θ e g)
    (hP : ∀ a ∈ P.support, Finsupp.weight (depInProof_2 p (depInProof 2 (m + 1))) a = N)
    (hP' : ∀ a ∈ P'.support, Finsupp.weight (depInProof_2 p (depInProof 2 (m + 1))) a ≠ N) :
    P ∈ submoduleInProof_85 p K m θ e g := by
  simp only [submoduleInProof_85, Submodule.mem_iInf, Submodule.mem_comap, LinearMap.coe_comp,
      Function.comp_apply,
    AlgHom.toLinearMap_apply] at h ⊢
  intro I
  have hI : ∀ b ∈ (ev K _ (finrankIdentityDep p K m θ e) (D p K I (P + P'))).support,
      g - ((e : ℝ) + m + 1) * asIdealEqP p 1 I ≤ (b (succPos m) : ℝ) / (p : ℝ) ^ m := h I
  show ∀ b ∈ (ev K _ (finrankIdentityDep p K m θ e) (D p K I P)).support,
    g - ((e : ℝ) + m + 1) * asIdealEqP p 1 I ≤ (b (succPos m) : ℝ) / (p : ℝ) ^ m
  intro b hb
  refine hI b ?_
  have hb' : b ∉ (ev K _ (finrankIdentityDep p K m θ e) (D p K I P')).support := fun hb' => by
    obtain ⟨a, ha, hd⟩ := finsuppIdentity_73 hb
    obtain ⟨a', ha', hd'⟩ := finsuppIdentity_73 hb'
    refine hP' a' ha' ?_
    have := hP a ha
    omega
  rw [map_add, map_add, mem_support_iff, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
    notMem_support_iff.1 hb', add_zero]
  exact mem_support_iff.1 hb

end PrimeWittVectorCondition_2

open PrimeWittVectorCondition_2 in
theorem supportNonemptyWeightedHomogeneous : PrimeWittVectorCondition_2 := by
  intro p _ K _ m q θ R l T s P N h
  classical
  set P₁ := weightedHomogeneousComponent (depInProof_2 p (depInProof 2 (m + 1))) N P
  have hc : ∀ a, P₁.coeff a =
      if Finsupp.weight (depInProof_2 p (depInProof 2 (m + 1))) a = N then P.coeff a else 0 := fun a =>
    coeff_weightedHomogeneousComponent _ _ _
  have hsupp : ∀ a ∈ P₁.support, Finsupp.weight (depInProof_2 p (depInProof 2 (m + 1))) a = N ∧
      a ∈ P.support :=
    fun a ha => by
      rw [mem_support_iff, hc] at ha
      simpa using ha
  have hrestImpl : ∀ a ∈ (P - P₁).support, Finsupp.weight (depInProof_2 p (depInProof 2 (m + 1))) a ≠ N :=
      fun a ha hw => by
    rw [mem_support_iff, coeff_sub, hc, ite_eq_left hw, sub_self] at ha
    exact ha rfl
  simp only [submoduleInProof_78, Submodule.mem_inf, Submodule.mem_iInf] at h ⊢
  refine ⟨depIffSupport.2 fun a ha => depIffSupport.1 h.1 a (hsupp a ha).2, fun v e he torsionPoints_2 => ?_⟩
  refine pMembership_7 (P' := P - P₁) ?_ (fun a ha => (hsupp a ha).1) hrestImpl
  rw [add_sub_cancel]
  exact h.2 v e he torsionPoints_2

end Arithmetic.BinaryForms.WittVectorWeights

end

end
