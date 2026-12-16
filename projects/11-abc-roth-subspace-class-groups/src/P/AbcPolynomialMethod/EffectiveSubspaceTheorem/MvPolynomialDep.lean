import P.AbcPolynomialMethod.EffectiveSubspaceTheorem.PrimeSupportCondition
section

noncomputable section
namespace ExplicitBounds.SubspaceTheorem
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial

section Universal
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {ι : Type} (m : ℕ)

def wittVectorMvPolynomial_10 {N : ℕ} (b : Fin (N - 1)) :
    WittVector p (MvPolynomial (Fin (N - 1) × ℕ) (idealMvPowerSeries K fun _ : ι => m + 1)) :=
  WittVector.mk p fun k => X (b, k)

theorem wittVectorIdentity_88 {N : ℕ} (y : Fin (N - 1) → Fin N → ι) {S : Type} [CommRing S]
    (ψ : MvPolynomial (Fin (N - 1) × ℕ) (idealMvPowerSeries K fun _ : ι => m + 1) →+* S) (e : idealMvPowerSeries K (fun _ : ι => m +
        1) →+* S)
    (f : Fin (N - 1) × ℕ → S) (hX : ∀ v, ψ (X v) = f v) (hC : ∀ u, ψ (C u) = e u) (i : Fin N) :
    WittVector.map ψ (mvPolynomialInProof_229 p K (Fin (N - 1) × ℕ) m N y (wittVectorMvPolynomial_10 p K m) i) =
      ∑ b, WittVector.mk p (fun k => f (b, k)) * WittVector.map e (aevalIdentity p (fun _ : ι => m + 1) K (y
          b i)) := by
  simp only [mvPolynomialInProof_229, map_sum, map_mul]
  refine Finset.sum_congr rfl fun b _ => ?_
  congr 1
  · ext k
    simp [wittVectorMvPolynomial_10, WittVector.map_coeff, hX]
  · ext k
    simp [WittVector.map_coeff, hC]

theorem mvPolynomialMembership_28 [Infinite K] {N : ℕ} (y : Fin (N - 1) → Fin N → ι) (Q : idealMvPowerSeries K fun _ : Fin N
    => m + 1)
    (nonUnitalSubalgebra : Submodule K (idealMvPowerSeries K fun _ : ι => m + 1))
    (hNN : ∀ a : Fin (N - 1) → WittVector p K, ev K (fun _ : Fin N => m + 1) (wittVectorAevalIdentity_4 p K m N y a)
        Q ∈ nonUnitalSubalgebra)
    (α : Fin (N - 1) × ℕ →₀ ℕ) :
    (ev K (fun _ : Fin N => m + 1) (mvPolynomialInProof_229 p K (Fin (N - 1) × ℕ) m N y (wittVectorMvPolynomial_10 p K m))
        Q).coeff α ∈ nonUnitalSubalgebra := by
  set G := ev K (fun _ : Fin N => m + 1) (mvPolynomialInProof_229 p K (Fin (N - 1) × ℕ) m N y (wittVectorMvPolynomial_10 p K
      m)) Q with hG
  have hspec : ∀ x : Fin (N - 1) × ℕ → K,
      aeval (R := idealMvPowerSeries K fun _ : ι => m + 1) (fun v => C (x v)) G =
        ev K (fun _ : Fin N => m + 1) (wittVectorAevalIdentity_4 p K m N y fun b => WittVector.mk p fun k => x (b,
            k)) Q := by
    intro x
    have h := subfieldIdentity (K := K)
      ((aeval (R := idealMvPowerSeries K fun _ : ι => m + 1) fun v => (C (x v) : idealMvPowerSeries K fun _ : ι => m +
          1)).restrictScalars K)
      (mvPolynomialInProof_229 p K (Fin (N - 1) × ℕ) m N y (wittVectorMvPolynomial_10 p K m)) Q
    rw [AlgHom.restrictScalars_apply] at h
    have hptImpl : Pt.map (((aeval (R := idealMvPowerSeries K fun _ : ι => m + 1) fun v => (C (x v) : idealMvPowerSeries K fun _ : ι =>
        m + 1)).restrictScalars
        K : MvPolynomial (Fin (N - 1) × ℕ) (idealMvPowerSeries K fun _ : ι => m + 1) →ₐ[K] idealMvPowerSeries K fun _ : ι => m + 1) :
          MvPolynomial (Fin (N - 1) × ℕ) (idealMvPowerSeries K fun _ : ι => m + 1) →+* idealMvPowerSeries K fun _ : ι => m + 1)
        (mvPolynomialInProof_229 p K (Fin (N - 1) × ℕ) m N y (wittVectorMvPolynomial_10 p K m)) =
          wittVectorAevalIdentity_4 p K m N y fun b => WittVector.mk p fun k => x (b, k) := by
      funext i
      rw [Pt.map, wittVectorIdentity_88 p K m y _ (RingHom.id _) (fun v => C (x v)) (fun v =>
          by simp)
        (fun u => by simp)]
      simp only [wittVectorAevalIdentity_4]
      refine Finset.sum_congr rfl fun b _ => ?_
      congr 1 <;> ext k <;> simp [WittVector.map_coeff]
    rw [hG, h, hptImpl]
  refine (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff nonUnitalSubalgebra (G.coeff α)).1 fun φ hφ => ?_
  rw [Submodule.mem_dualAnnihilator] at hφ
  set H : MvPolynomial (Fin (N - 1) × ℕ) K := ∑ d ∈ G.support, monomial d (φ (G.coeff d)) with hH
  have logHeightLeFinrank : ∀ x, eval x H = φ (aeval (R := idealMvPowerSeries K fun _ : ι => m + 1) (fun v => C (x v)) G) := by
    intro x
    rw [hH, map_sum, aeval_def, eval₂_eq, map_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    have hprodImpl : (∏ i ∈ d.support, (C (x i) : idealMvPowerSeries K fun _ : ι => m + 1) ^ d i) = C (∏ i ∈ d.support,
        x i ^ d i) := by
      simp [map_prod, map_pow]
    rw [eval_monomial, hprodImpl, Algebra.algebraMap_self, RingHom.id_apply, mul_comm (G.coeff d), ←
        smul_eq_C_mul, map_smul,
      smul_eq_mul, mul_comm]
    rfl
  have hH0 : H = 0 := MvPolynomial.funext fun x => by
    rw [logHeightLeFinrank, hspec, map_zero, hφ _ (hNN _)]
  have hcoeff : H.coeff α = φ (G.coeff α) := by
    rw [hH, coeff_sum]
    simp only [coeff_monomial, Finset.sum_ite_eq']
    split_ifs with h
    · rfl
    · rw [notMem_support_iff.1 h, map_zero]
  rw [← hcoeff, hH0]
  simp

theorem finsuppLePow_2 {N : ℕ} (y : Fin (N - 1) → Fin N → ι) (Q : idealMvPowerSeries K fun _ : Fin N => m + 1) (γ :
    ℝ)
    (hQ : Q ∈ submoduleDep p (fun _ : Fin N => m + 1) K 1 γ) (α : Fin (N - 1) × ℕ →₀ ℕ)
    (hα : α ∈ (ev K (fun _ : Fin N => m + 1) (mvPolynomialInProof_229 p K (Fin (N - 1) × ℕ) m N y (wittVectorMvPolynomial_10 p
        K m)) Q).support) :
    (Finsupp.weight (fun v : Fin (N - 1) × ℕ => p ^ v.2) α : ℝ) ≤ γ * (p : ℝ) ^ m := by
  have hz : ∀ i, WittVectorDegrees.AnalyticAtCondition (WittVectorDegrees.mvPolynomialInProof_14 (idealMvPowerSeries K fun _ : ι => m + 1) fun v : Fin (N - 1) × ℕ => ((p ^ v.2
      : ℕ) : ℤ)) 1 m
      (mvPolynomialInProof_229 p K (Fin (N - 1) × ℕ) m N y (wittVectorMvPolynomial_10 p K m) i) := by
    intro i
    unfold mvPolynomialInProof_229
    refine WittVectorDegrees.AnalyticAtCondition.mprInProof fun b _ => (WittVectorDegrees.AnalyticAtCondition.mul (δ := 0) ?_ ?_).of_eqImpl (add_zero 1)
    · intro j _
      simp only [wittVectorMvPolynomial_10, WittVector.coeff_mk]
      convert WittVectorDegrees.mvPolynomialMembership_2 (R := idealMvPowerSeries K fun _ : ι => m + 1)
        (fun v : Fin (N - 1) × ℕ => ((p ^ v.2 : ℕ) : ℤ)) (b, j) using 2
      push_cast
      ring
    · intro j _
      rw [WittVector.map_coeff, zero_mul]
      exact WittVectorDegrees.mvPolynomialMembership _ _
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  have hmem := depMembership_7 (Q := Q) (K := K) (dep := fun _ : Fin N => m + 1)
    (WittVectorDegrees.mvPolynomialInProof_14 (idealMvPowerSeries K fun _ : ι => m + 1) fun v : Fin (N - 1) × ℕ => ((p ^ v.2 : ℕ) :
        ℤ)) (WittVectorDegrees.monotoneMvPolynomial _)
    (fun c => by rw [MvPolynomial.algebraMap_apply]; exact WittVectorDegrees.mvPolynomialMembership _ _) (g := fun _ => 1)
    (fun l j hj => hz l j (Nat.lt_succ_iff.1 hj)) (x := ⌊γ * (p : ℝ) ^ m⌋) (fun a ha => by
      have h := (depIffSupport.1 hQ) a ha
      rw [depIdentity] at h
      simp only [one_mul]
      rw [Int.le_floor]
      push_cast
      calc (∑ l, (mapDomainEqDegree p a l : ℝ))
          = (∑ l, (1 : Fin N → ℝ) l * ((mapDomainEqDegree p a l : ℝ) * p / (p : ℝ) ^ (m + 1))) * (p : ℝ) ^ m := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun l _ => ?_
            simp only [Pi.one_apply, one_mul]
            field_simp
            ring
        _ ≤ γ * (p : ℝ) ^ m := mul_le_mul_of_nonneg_right h (by positivity))
  have h := (WittVectorDegrees.mvPolynomialIffSupport.1 hmem) α hα
  rw [WittVectorDegrees.finsuppIdentity_2] at h
  exact_mod_cast Int.le_floor.1 h
end Universal

section IsOpenValuationConditionCondition
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (ι : Type) [Fintype ι] [DecidableEq ι] (m : ℕ)

def mvPolynomialDep (σ : Type) : WittVectorDegrees.MulCompatibleAddSubgroups (MvPolynomial σ (idealMvPowerSeries K fun _ : ι => m + 1)) where
  F x :=
    { carrier := {P | ∀ β, P.coeff β ∈ (depInProof_4 p (fun _ : ι => m + 1) K (m + 1) Finset.univ).F x}
      zero_mem' := fun β => by rw [MvPolynomial.coeff_zero]; exact zero_mem _
      add_mem' := fun hP hR β => by rw [MvPolynomial.coeff_add]; exact add_mem (hP β) (hR β)
      neg_mem' := fun hP β => by rw [MvPolynomial.coeff_neg]; exact neg_mem (hP β) }
  one := by
    classical
    show ∀ β, _
    intro β
    rw [coeff_one]
    split_ifs
    · exact (depInProof_4 p (fun _ : ι => m + 1) K (m + 1) Finset.univ).one
    · exact zero_mem _
  mul := by
    classical
    intro x y P R hP hR
    show ∀ β, _
    intro β
    rw [coeff_mul]
    exact sum_mem fun d _ => (depInProof_4 p (fun _ : ι => m + 1) K (m + 1) Finset.univ).mul (hP _) (hR _)

theorem monotoneInProof_48 (σ : Type) : Monotone (mvPolynomialDep p K ι m σ).F :=
  fun _ _ hxy _ hP β => WittVectorDegrees.monotoneMvPolynomial (R := K) _ hxy (hP β)

theorem prodMemFinsupp_3 {N : ℕ} (σ : Type) (c : ℕ)
    (f : Fin (N - 1) × ℕ → MvPolynomial σ (idealMvPowerSeries K fun _ : ι => m + 1))
    (hf : ∀ v, f v ∈ (mvPolynomialDep p K ι m σ).F ((c : ℤ) * (p : ℤ) ^ v.2)) (α : Fin (N - 1) × ℕ →₀
        ℕ) :
    (α.prod fun v e => f v ^ e) ∈
      (mvPolynomialDep p K ι m σ).F ((c : ℤ) * (Finsupp.weight (fun v : Fin (N - 1) × ℕ => p ^ v.2) α
          : ℕ)) := by
  have hK : ∀ r : K, algebraMap K (MvPolynomial σ (idealMvPowerSeries K fun _ : ι => m + 1)) r ∈ (mvPolynomialDep p K ι
      m σ).F 0 := by
    classical
    intro r β
    rw [MvPolynomial.algebraMap_apply, coeff_C]
    split_ifs
    · exact WittVectorDegrees.mvPolynomialMembership _ _
    · exact zero_mem _
  have h := WittVectorDegrees.MulCompatibleAddSubgroups.mvPolynomialLeSupport (R := K) (mvPolynomialDep p K ι m σ) (monotoneInProof_48 p K ι m σ) hK
    (fun v => (c : ℤ) * (p : ℤ) ^ v.2) f ((c : ℤ) * (Finsupp.weight (fun v : Fin (N - 1) × ℕ => p
        ^ v.2) α : ℕ))
    (monomial α (1 : K)) (fun v _ => hf v) (fun a ha => by
      rw [Finset.mem_singleton.1 (support_monomial_subset ha), Finsupp.weight_apply,
          Finsupp.weight_apply,
        Finsupp.sum, Finsupp.sum, Nat.cast_sum, Finset.mul_sum]
      refine le_of_eq (Finset.sum_congr rfl fun v _ => ?_)
      simp only [nsmul_eq_mul, smul_eq_mul]
      push_cast
      ring)
  rwa [aeval_monomial, map_one, one_mul] at h

theorem pMemSubmoduleDep_6 {P : idealMvPowerSeries K fun _ : ι => m + 1} {x : ℤ} {γ : ℝ}
    (hP : P ∈ (depInProof_4 p (fun _ : ι => m + 1) K (m + 1) Finset.univ).F x) (hx : (x : ℝ) ≤ γ * (p :
        ℝ) ^ m) :
    P ∈ submoduleDep p (fun _ : ι => m + 1) K 1 γ := by
  refine depIffSupport.2 fun μ hμ => ?_
  have h1 := (WittVectorDegrees.mvPolynomialIffSupport.1 hP) μ hμ
  rw [WittVectorDegrees.finsuppIdentity_2] at h1
  have h2 := finsuppEqPow (p := p) (dep := fun _ : ι => m + 1) (n := m + 1) (fun _ =>
      le_rfl) Finset.univ μ
  have hind : (valuationLtOne_2 (Finset.univ : Finset ι) : ι → ℝ) = 1 := funext fun l => by simp [valuationLtOne_2]
  rw [hind] at h2
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  have h3 : (Finsupp.weight (depInProof_3 p (m + 1) Finset.univ) μ : ℝ) ≤ γ * (p : ℝ) ^ m :=
    le_trans (by exact_mod_cast h1) hx
  have h4 : asIdealEqP p 1 μ * (p : ℝ) ^ (m + 1) ≤ γ * (p : ℝ) ^ (m + 1) := by
    rw [← h2, pow_succ, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right h3 hp.le
  exact le_of_mul_le_mul_right h4 (by positivity)
end IsOpenValuationConditionCondition

theorem mvPolynomialCoeff_11 : PrimeInfiniteCondition_5 := by
  intro p _ K _ _ ι _ _ N m y Q γ nonUnitalSubalgebra hQ hNN σ c a ha β
  set f : Fin (N - 1) × ℕ → MvPolynomial σ (idealMvPowerSeries K fun _ : ι => m + 1) :=
    fun v => if v.2 ≤ m then (a v.1).coeff v.2 else 0 with hf
  have htrImpl : ev K (fun _ : Fin N => m + 1) (mvPolynomialInProof_229 p K σ m N y a) Q =
      ev K (fun _ : Fin N => m + 1) (mvPolynomialInProof_229 p K σ m N y fun b => WittVector.mk p fun k => f
          (b, k)) Q := by
    refine DFunLike.congr_fun (evalIdentity_5 fun i => ?_) Q
    simp only [mvPolynomialInProof_229, map_sum, map_mul]
    refine Finset.sum_congr rfl fun b _ => ?_
    congr 1
    refine TruncatedWittVector.ext fun k => ?_
    rw [WittVector.coeff_truncate, WittVector.coeff_truncate, WittVector.coeff_mk]
    simp only [hf, if_pos (Nat.lt_succ_iff.1 k.2)]
  have hφ : ev K (fun _ : Fin N => m + 1) (mvPolynomialInProof_229 p K σ m N y fun b => WittVector.mk p fun k
      => f (b, k)) Q =
      aeval (R := idealMvPowerSeries K fun _ : ι => m + 1) f
        (ev K (fun _ : Fin N => m + 1) (mvPolynomialInProof_229 p K (Fin (N - 1) × ℕ) m N y (wittVectorMvPolynomial_10 p K m))
            Q) := by
    have h := subfieldIdentity (K := K) ((aeval (R := idealMvPowerSeries K fun _ : ι => m + 1) f).restrictScalars K)
      (mvPolynomialInProof_229 p K (Fin (N - 1) × ℕ) m N y (wittVectorMvPolynomial_10 p K m)) Q
    rw [AlgHom.restrictScalars_apply] at h
    have hptImpl : Pt.map (((aeval (R := idealMvPowerSeries K fun _ : ι => m + 1) f).restrictScalars K :
        MvPolynomial (Fin (N - 1) × ℕ) (idealMvPowerSeries K fun _ : ι => m + 1) →ₐ[K] MvPolynomial σ (idealMvPowerSeries K fun _ :
            ι => m + 1)) :
          MvPolynomial (Fin (N - 1) × ℕ) (idealMvPowerSeries K fun _ : ι => m + 1) →+* MvPolynomial σ (idealMvPowerSeries K fun _ :
              ι => m + 1))
        (mvPolynomialInProof_229 p K (Fin (N - 1) × ℕ) m N y (wittVectorMvPolynomial_10 p K m)) =
          mvPolynomialInProof_229 p K σ m N y fun b => WittVector.mk p fun k => f (b, k) := by
      funext i
      rw [Pt.map, wittVectorIdentity_88 p K m y _ C f (fun v => by simp) (fun u => by simp)]
      rfl
    rw [h, hptImpl]
  have hFMemIntermediateField : ∀ v, f v ∈ (mvPolynomialDep p K ι m σ).F ((c : ℤ) * (p : ℤ) ^ v.2) := by
    intro v β
    simp only [hf]
    split_ifs with hvImpl
    · exact ha v.1 v.2 hvImpl β
    · rw [MvPolynomial.coeff_zero]; exact zero_mem _
  rw [htrImpl, hφ, aeval_def, eval₂_eq, coeff_sum]
  refine Submodule.sum_mem _ fun α hα => ?_
  rw [MvPolynomial.algebraMap_eq, coeff_C_mul]
  refine Submodule.mul_mem_mul (mvPolynomialMembership_28 p K m y Q nonUnitalSubalgebra hNN α) ?_
  refine pMemSubmoduleDep_6 p K ι m (prodMemFinsupp_3 p K ι m σ c f hFMemIntermediateField α β) ?_
  have hw := finsuppLePow_2 p K m y Q γ hQ α hα
  push_cast
  calc (c : ℝ) * (Finsupp.weight (fun v : Fin (N - 1) × ℕ => p ^ v.2) α : ℝ)
      ≤ c * (γ * (p : ℝ) ^ m) := mul_le_mul_of_nonneg_left hw (Nat.cast_nonneg c)
    _ = c * γ * (p : ℝ) ^ m := by ring

end ExplicitBounds.SubspaceTheorem
