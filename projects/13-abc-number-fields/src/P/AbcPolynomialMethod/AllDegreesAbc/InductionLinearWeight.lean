import P.AbcPolynomialMethod.AllDegreesAbc.ArithmeticCondition
import Q.WittVectorsAndTensors.WittAuxiliaryPolynomial.ArithmeticAction

section

open scoped BigOperators
noncomputable section
namespace Arithmetic.E.ConstantHAbcStatementCondition
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial

section
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ}

theorem powEqFinsupp_2 {σ : Type} (c : σ → ℕ) (a : ProjectiveVarietiesCondition (fun _ : σ => n)) :
    asIdealEqP p (fun l => (c l : ℝ)) a * (p : ℝ) ^ n =
      (Finsupp.weight (fun v : elimInr (fun _ : σ => n) => c v.1.1 * p ^ v.1.2) a : ℝ) * p := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  induction a using Finsupp.induction_linear with
  | zero => simp [asIdealEqP]
  | add a b ha hb =>
    simp only [asIdealEqP, map_add, Nat.cast_add] at ha hb ⊢
    linear_combination ha + hb
  | single v k =>
    simp only [asIdealEqP, Finsupp.weight_single, natDegreeBound, nsmul_eq_mul, smul_eq_mul]
    push_cast
    field_simp
    ring

theorem qMemSubmoduleDep_14 {σ : Type} (c : σ → ℕ) {x : ℤ} {Q : idealMvPowerSeries K (fun _ : σ => n)}
    (h : Q ∈ (WittVectorDegrees.mvPolynomialInProof_14 K fun v : elimInr (fun _ : σ => n) => ((c v.1.1 * p ^ v.1.2 : ℕ) : ℤ)).F x) :
    Q ∈ submoduleDep p _ K (fun l => (c l : ℝ)) (x * p / (p : ℝ) ^ n) := by
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  refine depIffSupport.2 fun a ha => ?_
  have h1 := WittVectorDegrees.mvPolynomialIffSupport.1 h a ha
  rw [WittVectorDegrees.finsuppIdentity_2] at h1
  have h2 : ((Finsupp.weight (fun v : elimInr (fun _ : σ => n) => c v.1.1 * p ^ v.1.2) a : ℕ) :
      ℝ) ≤ x := by
    exact_mod_cast h1
  rw [le_div_iff₀ (pow_pos hp n), powEqFinsupp_2]
  exact mul_le_mul_of_nonneg_right h2 hp.le

theorem finsuppIdentity_44 {σ : Type} (f g : σ → ℤ) (c : ℤ) (a : σ →₀ ℕ) :
    Finsupp.weight (fun v => f v + c * g v) a = Finsupp.weight f a + c * Finsupp.weight g a := by
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]; ring
  | single v k => simp only [Finsupp.weight_single, nsmul_eq_mul, smul_eq_mul]; ring

theorem finsuppEqZero_4 {σ : Type} (a : σ →₀ ℕ) :
    Finsupp.weight (fun _ : σ => (0 : ℤ)) a = 0 := by
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add, ha, hb, add_zero]
  | single v k => simp [Finsupp.weight_single]

theorem finsuppIdentity_61 {σ : Type} [DecidableEq σ] (w : σ) (a : σ →₀ ℕ) :
    Finsupp.weight (fun v => if v = w then (1 : ℤ) else 0) a = a w := by
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add, ha, hb, Finsupp.add_apply, Nat.cast_add]
  | single v k =>
    rw [Finsupp.weight_single, Finsupp.single_apply]
    split_ifs <;> simp

variable {ι φ : Type} {s : ℕ}

def inrInProof_21 : ArithmeticCarrier ι φ s → ℕ
  | Sum.inr (Sum.inr _) => 1
  | _ => 0

theorem wittVectorCastRingHom (u : elimInr (fun _ : ArithmeticCarrier ι φ s => n) → ℤ) (m : ℕ) (c : ℤ) :
    WittVectorDegrees.AnalyticAtCondition (p := p) (WittVectorDegrees.mvPolynomialInProof_14 K u) 0 m (c : WittVector p (idealMvPowerSeries K (fun _ : ArithmeticCarrier ι φ s => n))) :=
        fun j _ => by
  have e : (c : WittVector p (idealMvPowerSeries K (fun _ : ArithmeticCarrier ι φ s => n))) =
      WittVector.map (Int.castRingHom _) (c : WittVector p ℤ) := (map_intCast _ c).symm
  rw [e, WittVector.map_coeff, zero_mul, eq_intCast,
      ← map_intCast (C : K →+* idealMvPowerSeries K (fun _ : ArithmeticCarrier ι φ s => n))]
  exact WittVectorDegrees.mvPolynomialMembership u _

theorem aevalIdentityGtInl (u : elimInr (fun _ : ArithmeticCarrier ι φ s => n) → ℤ) (γ : ℤ) (l : ι)
    (h : ∀ j (hj : j < n), u ⟨(Sum.inl l, j), hj⟩ ≤ γ * (p : ℤ) ^ j) (m : ℕ) :
    WittVectorDegrees.AnalyticAtCondition (WittVectorDegrees.mvPolynomialInProof_14 K u) γ m (aevalIdentity p (fun _ : ArithmeticCarrier ι φ s => n) K (Sum.inl l)) := fun j _ => by
  simp only [aevalIdentity, WittVector.coeff_mk]
  split_ifs with hj
  · exact WittVectorDegrees.monotoneMvPolynomial u (h j hj) (WittVectorDegrees.mvPolynomialMembership_2 u _)
  · exact zero_mem _

theorem wittVector_89 (u : elimInr (fun _ : ArithmeticCarrier ι φ s => n) → ℤ) (γ : ℤ)
    (h : ∀ j (hj : 0 < j ∧ j < n), u ⟨(aevalIff_5, j), hj.2⟩ ≤ γ * (p : ℤ) ^ j) (m : ℕ) :
    WittVectorDegrees.AnalyticAtCondition (WittVectorDegrees.mvPolynomialInProof_14 K u) γ m (wittVector_26 (ι := ι) (φ := φ) (s := s) p K n) := fun j _ => by
  simp only [wittVector_26, WittVector.coeff_mk]
  split_ifs with hj
  · exact WittVectorDegrees.monotoneMvPolynomial u (h j hj) (WittVectorDegrees.mvPolynomialMembership_2 u _)
  · exact zero_mem _

theorem wittVectorUnfold (u : elimInr (fun _ : ArithmeticCarrier ι φ s => n) → ℤ) {γ : ℤ} (hγ : 0 ≤ γ) (kkImpl m : ℕ)
    (hν : WittVectorDegrees.AnalyticAtCondition (WittVectorDegrees.mvPolynomialInProof_14 K u) γ m (wittVector_26 (ι := ι) (φ := φ) (s := s) p K n)) :
    WittVectorDegrees.AnalyticAtCondition (WittVectorDegrees.mvPolynomialInProof_14 K u) (((n : ℤ) - 1) * γ) m (wittVector_5 (ι := ι) (φ := φ) (s := s) p K n kkImpl) := by
  unfold wittVector_5
  refine WittVectorDegrees.AnalyticAtCondition.mprInProof fun i hi => ?_
  have hi' : (i : ℤ) ≤ (n : ℤ) - 1 := by have := Finset.mem_range.1 hi; omega
  exact (((wittVectorCastRingHom u m _).mul (hν.pow i)).of_eqImpl (zero_add _)).mono (WittVectorDegrees.monotoneMvPolynomial u)
    (mul_le_mul_of_nonneg_right hi' hγ)

theorem aevalIdentityInl_8 (u : elimInr (fun _ : ArithmeticCarrier ι φ s => n) → ℤ) (integerInProof_31 : ℤ) {γ : ℤ}
    (hγ : 0 ≤ γ) (l : ι)
    (kkImpl j : ℕ) (hx : WittVectorDegrees.AnalyticAtCondition (WittVectorDegrees.mvPolynomialInProof_14 K u) integerInProof_31 j (aevalIdentity p (fun _ : ArithmeticCarrier ι φ s => n) K (Sum.inl l)))
    (hν : WittVectorDegrees.AnalyticAtCondition (WittVectorDegrees.mvPolynomialInProof_14 K u) γ j (wittVector_26 (ι := ι) (φ := φ) (s := s) p K n)) :
    (aevalIdentity p (fun _ : ArithmeticCarrier ι φ s => n) K (Sum.inl l) * wittVector_5 p K n kkImpl).coeff j ∈
      (WittVectorDegrees.mvPolynomialInProof_14 K u).F ((integerInProof_31 + ((n : ℤ) - 1) * γ) * (p : ℤ) ^ j) :=
  (hx.mul (wittVectorUnfold u hγ kkImpl j hν)) j le_rfl

theorem aevalElimInr_2 (k : ℕ) (τ : ι → ℝ) :
    aevalIdentityInl_3 (s := s) (φ := φ) p K n k τ = aeval fun v : elimInr (fun _ : ι => n) =>
      (aevalIdentity p (fun _ : ArithmeticCarrier ι φ s => n) K (Sum.inl v.1.1) * wittVector_5 p K n (zilberPinkHeightsIdentity n k τ v.1.1)).coeff
          v.1.2 := rfl

theorem elimInrAevalIdentity (k : ℕ) (τ : ι → ℝ) (l : ι) (j : ℕ) (hj : j < n) :
    aevalIdentityInl_3 (s := s) (φ := φ) p K n k τ (X (⟨(l, j), hj⟩ : elimInr (fun _ : ι => n))) =
      (aevalIdentity p (fun _ : ArithmeticCarrier ι φ s => n) K (Sum.inl l) * wittVector_5 p K n (zilberPinkHeightsIdentity n k τ l)).coeff j :=
  aeval_X _ _

theorem monomialFinsupp (k : ℕ) (τ : ι → ℝ) (u : elimInr (fun _ : ArithmeticCarrier ι φ s => n) → ℤ)
    (G : elimInr (fun _ : ι => n) → ℤ)
    (hG : ∀ v : elimInr (fun _ : ι => n), (aevalIdentity p (fun _ : ArithmeticCarrier ι φ s => n) K (Sum.inl v.1.1) *
      wittVector_5 p K n (zilberPinkHeightsIdentity n k τ v.1.1)).coeff v.1.2 ∈ (WittVectorDegrees.mvPolynomialInProof_14 K u).F (G v))
    (a : ProjectiveVarietiesCondition (fun _ : ι => n)) (c : K) :
    aevalIdentityInl_3 (s := s) (φ := φ) p K n k τ (monomial a c) ∈ (WittVectorDegrees.mvPolynomialInProof_14 K u).F (Finsupp.weight G a) := by
  rw [aevalElimInr_2]
  have hC : ∀ c : K, algebraMap K (idealMvPowerSeries K (fun _ : ArithmeticCarrier ι φ s => n)) c ∈ (WittVectorDegrees.mvPolynomialInProof_14 K u).F 0 :=
      fun c => by
    rw [MvPolynomial.algebraMap_eq]
    exact WittVectorDegrees.mvPolynomialMembership u c
  exact WittVectorDegrees.MulCompatibleAddSubgroups.mvPolynomialLeSupport (WittVectorDegrees.mvPolynomialInProof_14 K u) (WittVectorDegrees.monotoneMvPolynomial u) hC G _ _ _ (fun v _ => hG v)
    fun b hb => le_of_eq (by rw [Finset.mem_singleton.1 (support_monomial_subset hb)])

theorem asSumMapSum_2 (k : ℕ) (τ : ι → ℝ) (u : elimInr (fun _ : ArithmeticCarrier ι φ s => n) → ℤ)
    (hx : ∀ l j (hj : j < n), u ⟨(Sum.inl l, j), hj⟩ ≤ 0)
    (hν : ∀ j (hj : 0 < j ∧ j < n), u ⟨(aevalIff_5, j), hj.2⟩ ≤ 0) (P : idealMvPowerSeries K (fun _ : ι => n)) :
    aevalIdentityInl_3 (s := s) (φ := φ) p K n k τ P ∈ (WittVectorDegrees.mvPolynomialInProof_14 K u).F 0 := by
  rw [P.as_sum, map_sum]
  refine sum_mem fun a _ => ?_
  have hG : ∀ v : elimInr (fun _ : ι => n), (aevalIdentity p (fun _ : ArithmeticCarrier ι φ s => n) K (Sum.inl v.1.1) *
      wittVector_5 p K n (zilberPinkHeightsIdentity n k τ v.1.1)).coeff v.1.2 ∈ (WittVectorDegrees.mvPolynomialInProof_14 K u).F ((fun _ => 0) v) := fun v =>
    WittVectorDegrees.monotoneMvPolynomial u (le_of_eq (by simp))
      (aevalIdentityInl_8 u 0 le_rfl v.1.1 _ v.1.2
        (aevalIdentityGtInl u 0 v.1.1 (fun j hj => (hx _ j hj).trans (by simp)) _)
        (wittVector_89 u 0 (fun j hj => (hν j hj).trans (by simp)) _))
  have h := monomialFinsupp k τ u _ hG a (P.coeff a)
  rwa [finsuppEqZero_4] at h

theorem monomialSubmoduleDep (k : ℕ) (τ : ι → ℝ) (padicIntDistinct : ArithmeticCarrier ι φ s → ℕ) (c : ι → ℕ) (g : ℕ)
    (hc : ∀ l, padicIntDistinct (Sum.inl l) ≤ c l) (hg : padicIntDistinct aevalIff_5 ≤ g) (a : ProjectiveVarietiesCondition (fun _ : ι => n)) (c₀ : K) :
    aevalIdentityInl_3 (s := s) (φ := φ) p K n k τ (monomial a c₀) ∈ submoduleDep p _ K (fun l => (padicIntDistinct l : ℝ))
      (asIdealEqP p (fun l => (c l : ℝ)) a + ((n : ℝ) - 1) * asIdealEqP p (fun _ => (g : ℝ)) a) := by
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  set u : elimInr (fun _ : ArithmeticCarrier ι φ s => n) → ℤ := fun v => ((padicIntDistinct v.1.1 * p ^ v.1.2 : ℕ) : ℤ) with hu
  have hG : ∀ v : elimInr (fun _ : ι => n), (aevalIdentity p (fun _ : ArithmeticCarrier ι φ s => n) K (Sum.inl v.1.1) *
      wittVector_5 p K n (zilberPinkHeightsIdentity n k τ v.1.1)).coeff v.1.2 ∈ (WittVectorDegrees.mvPolynomialInProof_14 K u).F
        ((fun v : elimInr (fun _ : ι => n) => ((c v.1.1 * p ^ v.1.2 : ℕ) : ℤ) +
          ((n : ℤ) - 1) * ((g * p ^ v.1.2 : ℕ) : ℤ)) v) := fun v =>
    WittVectorDegrees.monotoneMvPolynomial u (le_of_eq (by push_cast; ring))
      (aevalIdentityInl_8 u (c v.1.1) (Nat.cast_nonneg g) v.1.1 _ v.1.2
        (aevalIdentityGtInl u _ v.1.1 (fun j hj => by
          simp only [hu]; push_cast
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc v.1.1) (by positivity)) _)
        (wittVector_89 u _ (fun j hj => by
          simp only [hu]; push_cast
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hg) (by positivity)) _))
  have h := qMemSubmoduleDep_14 padicIntDistinct (monomialFinsupp k τ u _ hG a c₀)
  rw [finsuppIdentity_44, WittVectorDegrees.finsuppIdentity_2, WittVectorDegrees.finsuppIdentity_2] at h
  refine depIffSupport.2 fun b hb => (depIffSupport.1 h b hb).trans (le_of_eq ?_)
  have subalgebraInProof_29 := powEqFinsupp_2 (p := p) c a
  have AevalCondition_6 := powEqFinsupp_2 (p := p) (fun _ : ι => g) a
  rw [div_eq_iff (pow_pos hp n).ne']
  push_cast
  linear_combination -subalgebraInProof_29 - ((n : ℝ) - 1) * AevalCondition_6

theorem wittVector_79 (hn : 0 < n) (kkImpl : ℕ) :
    (wittVector_5 (ι := ι) (φ := φ) (s := s) p K n kkImpl).coeff 0 = 1 := by
  let c₀ : WittVector p (idealMvPowerSeries K (fun _ : ArithmeticCarrier ι φ s => n)) →+* idealMvPowerSeries K (fun _ : ArithmeticCarrier ι φ s => n) :=
    { toFun := fun x => x.coeff 0
      map_one' := by simp
      map_mul' := fun x y => WittVector.mul_coeff_zero x y
      map_zero' := by simp
      map_add' := fun x y => WittVector.add_coeff_zero x y }
  have hν : c₀ (wittVector_26 p K n) = 0 := by simp [c₀, wittVector_26]
  have e : (wittVector_5 (ι := ι) (φ := φ) (s := s) p K n kkImpl).coeff 0 = c₀ (wittVector_5 p K n kkImpl) := rfl
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [e, wittVector_5, map_sum, Finset.sum_range_succ']
  simp [hν]

theorem aevalIdentityEqElimInr_6 {σ : Type} (hn : 0 < n) (l : σ) :
    (aevalIdentity p (fun _ : σ => n) K l).coeff 0 = X (⟨(l, 0), hn⟩ : elimInr (fun _ : σ => n)) := by
  simp only [aevalIdentity, WittVector.coeff_mk]
  exact dif_pos hn

theorem grpOverRename_2 (hn : 0 < n) (k : ℕ) (τ : ι → ℝ) :
    (aevalIdentityInl_3 (s := s) (φ := φ) p K n k τ).comp (grpOver p (fun _ : ι => n) K) =
      (grpOver p (fun _ : ArithmeticCarrier ι φ s => n) K).comp (rename Sum.inl) := by
  refine MvPolynomial.algHom_ext fun l => ?_
  have e : aevalIdentityInl_3 (s := s) (φ := φ) p K n k τ ((aevalIdentity p (fun _ : ι => n) K l).coeff 0) =
      (aevalIdentity p (fun _ : ArithmeticCarrier ι φ s => n) K (Sum.inl l)).coeff 0 :=
    ((congrArg _ (aevalIdentityEqElimInr_6 hn l)).trans (elimInrAevalIdentity k τ l 0 hn)).trans
      (by rw [WittVector.mul_coeff_zero, wittVector_79 hn, mul_one])
  rw [AlgHom.comp_apply, AlgHom.comp_apply, rename_X, grpOver, grpOver, aeval_X, aeval_X, map_pow, e]

end

open Classical in
theorem castPosOut : PrimeRestrictSupportCondition := by
  intro ι φ _ _ n s k hn τ p _ K _ P
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  refine ⟨?_, ?_, fun d e hd he => ⟨?_, ?_⟩, fun U => ?_⟩
  ·
    have h := asSumMapSum_2 (s := s) (φ := φ) (p := p) (K := K) k τ
      (fun v => if v = tendstoAtTop n hn then (1 : ℤ) else 0)
      (fun l j hj => (if_neg fun e => Sum.inl_ne_inr (congrArg (fun v => v.1.1) e)).le)
      (fun j hj => (if_neg fun e => hj.1.ne' (congrArg (fun v => v.1.2) e)).le) P
    rw [mem_restrictSupport_iff]
    intro b hb
    have h1 := WittVectorDegrees.mvPolynomialIffSupport.1 h b hb
    rw [finsuppIdentity_61] at h1
    show b (tendstoAtTop n hn) = 0
    omega
  ·
    have h := asSumMapSum_2 (s := s) (φ := φ) (p := p) (K := K) k τ
      (fun v => ((inrInProof_21 (ι := ι) (φ := φ) (s := s) v.1.1 * p ^ v.1.2 : ℕ) : ℤ))
          (fun l j hj => by simp [inrInProof_21])
      (fun j hj => by simp [inrInProof_21, aevalIff_5]) P
    have h' := qMemSubmoduleDep_14 inrInProof_21 h
    have hω : ∀ l, algebraicIndependent_2 (ι := ι) (φ := φ) (s := s) l ≤ (inrInProof_21 l : ℝ) := by
      intro l; rcases l with l | _ | _ <;> simp [algebraicIndependent_2, inrInProof_21]
    refine depIffSupport.2 fun b hb => (supportIdentitySumLeSumLe hω b).trans
        ((depIffSupport.1 h' b hb).trans (le_of_eq (by simp)))
  ·
    have hω : ∀ l, inlInr_3 (ι := ι) (φ := φ) (s := s) n k τ l ≤ (inlInr_14 n k τ l : ℝ) := by
      intro l; rcases l with l | _ | _ <;> simp [inlInr_3, inlInr_14]
    have hn1 : (0 : ℝ) ≤ (n : ℝ) - 1 := by
      have : (1 : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    rw [P.as_sum, map_sum]
    refine sum_mem fun a ha => ?_
    have h : aevalIdentityInl_3 (s := s) (φ := φ) p K n k τ (monomial a (P.coeff a)) ∈ submoduleDep p _ K
        (fun l => (inlInr_14 n k τ l : ℝ))
        (asIdealEqP p (fun l => (zilberPinkHeightsIdentity n k τ l : ℝ)) a + ((n : ℝ) - 1) * asIdealEqP p 1 a) := by
      have := monomialSubmoduleDep (s := s) (φ := φ) (p := p) (K := K) k τ (inlInr_14 n k τ)
          (zilberPinkHeightsIdentity n k τ) 1
        (fun l => le_rfl) (by simp [inlInr_14, aevalIff_5]) a (P.coeff a)
      rw [Nat.cast_one] at this
      exact this
    refine depIffSupport.2 fun b hb => (supportIdentitySumLeSumLe hω b).trans ((depIffSupport.1 h b hb).trans ?_)
    exact add_le_add (depIffSupport.1 he a ha) (mul_le_mul_of_nonneg_left (depIffSupport.1 hd a ha) hn1)
  ·
    rw [P.as_sum, map_sum]
    refine sum_mem fun a ha => ?_
    have h : aevalIdentityInl_3 (s := s) (φ := φ) p K n k τ (monomial a (P.coeff a)) ∈ submoduleDep p _ K 1
        (asIdealEqP p 1 a + ((n : ℝ) - 1) * asIdealEqP p 1 a) := by
      have := monomialSubmoduleDep (s := s) (φ := φ) (p := p) (K := K) k τ (fun _ => 1)
          (fun _ => 1) 1
        (fun l => le_rfl) le_rfl a (P.coeff a)
      simp only [Nat.cast_one] at this
      exact this
    refine depIffSupport.2 fun b hb => (depIffSupport.1 h b hb).trans ?_
    calc asIdealEqP p 1 a + ((n : ℝ) - 1) * asIdealEqP p 1 a = n * asIdealEqP p 1 a := by ring
      _ ≤ n * d := mul_le_mul_of_nonneg_left (depIffSupport.1 hd a ha) (Nat.cast_nonneg n)
  ·
    rw [map_rename]
    exact AlgHom.congr_fun (grpOverRename_2 hn k τ) _

end Arithmetic.E.ConstantHAbcStatementCondition

end

end

section

open scoped BigOperators
noncomputable section
namespace Arithmetic.E.ConstantHAbcStatementCondition
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial

namespace IsWeightedHomogeneousOneWeightedTheory

section
variable {ι φ : Type} {s : ℕ} (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (n k : ℕ) (τ : ι → ℝ)

def inlInr_46 (v : elimInr (fun _ : ArithmeticCarrier ι φ s => n)) : ℤ := ((inlInr_14 n k τ v.1.1 * p ^ v.1.2 : ℕ) : ℤ)

def depInProof_18 : WittVectorDegrees.MulCompatibleAddSubgroups (idealMvPowerSeries K (fun _ : ArithmeticCarrier ι φ s => n)) where
  F x := (weightedHomogeneousSubmodule K
      (inlInr_46 (ι := ι) (φ := φ) (s := s) p n k τ) x).toAddSubgroup
  one := by
    change (1 : idealMvPowerSeries K _) ∈ weightedHomogeneousSubmodule K _ _
    rw [mem_weightedHomogeneousSubmodule]
    exact isWeightedHomogeneous_one _ _
  mul := by
    intro x y a b ha hb
    change _ ∈ weightedHomogeneousSubmodule K _ _ at ha hb ⊢
    rw [mem_weightedHomogeneousSubmodule] at ha hb ⊢
    exact ha.mul hb

theorem finsuppEqDep_3 (a : ProjectiveVarietiesCondition (fun _ : ArithmeticCarrier ι φ s => n)) :
    Finsupp.weight (inlInr_46 p n k τ) a = (depInProof_3 p n k τ a : ℤ) := by
  rw [depInProof_3, Finsupp.weight_apply, Finsupp.weight_apply, Finsupp.sum, Finsupp.sum, Nat.cast_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp [inlInr_46]

theorem fMemSubmodule {F : idealMvPowerSeries K (fun _ : ArithmeticCarrier ι φ s => n)} {N : ℕ}
    (h : F ∈ (depInProof_18 p K n k τ).F N) : F ∈ submoduleInProof_111 p K n k τ N := by
  change F ∈ weightedHomogeneousSubmodule K _ _ at h
  rw [mem_weightedHomogeneousSubmodule] at h
  rw [submoduleInProof_111, mem_restrictSupport_iff]
  intro a ha
  have h' := h (mem_support_iff.1 ha)
  rw [finsuppEqDep_3] at h'
  exact_mod_cast h'

theorem depAevalIdentity (l : ArithmeticCarrier ι φ s) (m : ℕ) :
    WittVectorDegrees.AnalyticAtCondition (depInProof_18 p K n k τ) (inlInr_14 n k τ l) m (aevalIdentity p (fun _ : ArithmeticCarrier ι φ s => n) K l) := by
  intro j _
  simp only [aevalIdentity, WittVector.coeff_mk]
  split_ifs with h
  · change _ ∈ weightedHomogeneousSubmodule K _ _
    rw [mem_weightedHomogeneousSubmodule]
    convert isWeightedHomogeneous_X K (inlInr_46 p n k τ) (⟨(l, j), h⟩ : elimInr (fun _ : ArithmeticCarrier ι φ s =>
      n)) using 1
    simp [inlInr_46]
  · exact zero_mem _

theorem finsuppWeight_9 (E : ℕ) (a : ι →₀ ℕ) (h : Finsupp.weight (zilberPinkHeightsIdentity n k τ) a ≤ E) :
    Finsupp.weight (inlInr_14 (φ := φ) (s := s) n k τ)
      (Finsupp.mapDomain Sum.inl a + Finsupp.single (aevalIff_5 : ArithmeticCarrier ι φ s)
          (E - Finsupp.weight (zilberPinkHeightsIdentity n k τ) a)) = E := by
  rw [map_add, Finsupp.weight_apply, Finsupp.weight_apply,
    Finsupp.sum_mapDomain_index (by simp) (by intros; simp [add_mul]),
        Finsupp.sum_single_index (by simp)]
  change (a.sum fun l c => c • zilberPinkHeightsIdentity n k τ l) + (E - Finsupp.weight (zilberPinkHeightsIdentity n k τ) a) • 1 = E
  rw [← Finsupp.weight_apply, smul_eq_mul, mul_one]
  omega

theorem supportEqFinsupp_2 (S : ArithmeticCarrier ι φ s →₀ ℕ) :
    ∑ v ∈ S.support, (S v : ℤ) * (inlInr_14 n k τ v : ℤ) = (Finsupp.weight (inlInr_14 n k τ) S : ℤ) := by
  rw [Finsupp.weight_apply, Finsupp.sum, Nat.cast_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp
end

section
variable {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S] {Φ : WittVectorDegrees.MulCompatibleAddSubgroups S} {m : ℕ}

theorem finsuppGtPow {σ : Type} (t : Finset σ) (f : σ → WittVector p S) (e : σ → ℕ) (γ : σ → ℤ)
    (h : ∀ v ∈ t, WittVectorDegrees.AnalyticAtCondition Φ (γ v) m (f v)) :
    WittVectorDegrees.AnalyticAtCondition Φ (∑ v ∈ t, (e v : ℤ) * γ v) m (∏ v ∈ t, f v ^ e v) := by
  classical
  induction t using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.sum_empty]; exact WittVectorDegrees.AnalyticAtCondition.ackMembership
  | insert v t hvImpl ih =>
    rw [Finset.prod_insert hvImpl, Finset.sum_insert hvImpl]
    exact ((h v (Finset.mem_insert_self _ _)).pow (e v)).mul
      (ih fun w hw => h w (Finset.mem_insert_of_mem hw))
end

end IsWeightedHomogeneousOneWeightedTheory

end Arithmetic.E.ConstantHAbcStatementCondition

end

end
