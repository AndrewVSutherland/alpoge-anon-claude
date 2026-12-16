module
public import P.NumberFieldHouses.WeightedWittVectors.PrimeDepCondition

@[expose] public section

noncomputable section
namespace Arithmetic.BinaryForms.WittVectorWeights
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial Arithmetic.modularFormCard Arithmetic.BinaryForms

namespace PrimeMvPolynomialCondition_4

section depInProof_18
variable {σ K : Type} [CommRing K]

def mvPolynomialInProof_473 (w : σ → ℕ) : WittVectorDegrees.MulCompatibleAddSubgroups (MvPolynomial σ K) where
  F γ :=
    { carrier := {b | ∀ d ∈ b.support, (Finsupp.weight w d : ℤ) = γ}
      zero_mem' := by simp
      add_mem' := fun {a b} ha hb d hd => by
        classical
        exact (Finset.mem_union.1 (support_add hd)).elim (ha d) (hb d)
      neg_mem' := fun {a} ha d hd => ha d (by rwa [support_neg] at hd) }
  one := by
    intro d hd
    rw [← C_1, C_apply] at hd
    rw [Finset.mem_singleton.1 (support_monomial_subset hd)]; simp
  mul := by
    classical
    intro x y a b ha hb d hd
    obtain ⟨d₁, hd₁, d₂, hd₂, rfl⟩ := Finset.mem_add.1 (support_mul a b hd)
    rw [map_add, Nat.cast_add, ha d₁ hd₁, hb d₂ hd₂]

end depInProof_18

theorem powMembership_4 {S : Type} [CommRing S] (Φ : WittVectorDegrees.MulCompatibleAddSubgroups S) {a : S} {γ : ℤ} (ha : a ∈ Φ.F γ) (n : ℕ) :
    a ^ n ∈ Φ.F (n * γ) := by
  induction n with
  | zero => simpa using Φ.one
  | succ n ih =>
    have h : ((n + 1 : ℕ) : ℤ) * γ = n * γ + γ := by push_cast; ring
    rw [pow_succ, h]; exact Φ.mul ih ha


theorem prodMembership_5 {S τ : Type} [CommRing S] (Φ : WittVectorDegrees.MulCompatibleAddSubgroups S) (s : Finset τ) (f : τ → S) (g : τ → ℤ)
    (h : ∀ t ∈ s, f t ∈ Φ.F (g t)) : ∏ t ∈ s, f t ∈ Φ.F (∑ t ∈ s, g t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Φ.one
  | insert t s ht ih =>
    rw [Finset.prod_insert ht, Finset.sum_insert ht]
    exact Φ.mul (h t (Finset.mem_insert_self t s)) (ih fun u hu => h u (Finset.mem_insert_of_mem hu))

section degrees
variable {p : ℕ} {ι κ : Type} {dep : ι → ℕ} {naturalInProof_37 : κ → ℕ} {K : Type} [CommRing K]

theorem depMembership_2 (ω : ι → ℝ) : (1 : idealMvPowerSeries K dep) ∈ submoduleDep p dep K ω 0 := by
  intro _ ha
  rw [← C_1, C_apply] at ha
  rw [Finset.mem_singleton.1 (support_monomial_subset ha)]
  show Finsupp.weight _ 0 ≤ 0
  simp

theorem depBound {ω : ι → ℝ} {γ γ' : ℝ} (hγ : γ ≤ γ') {Q : idealMvPowerSeries K dep} (h : Q ∈ submoduleDep p dep K ω γ) :
    Q ∈ submoduleDep p dep K ω γ' :=
  fun _ ha => le_trans (h ha) hγ

variable [Fact p.Prime]

theorem prodMemSubmoduleDep_6 {τ : Type} {ω : ι → ℝ} (s : Finset τ) (f : τ → idealMvPowerSeries K dep) (γ : τ → ℝ)
    (h : ∀ t ∈ s, f t ∈ submoduleDep p dep K ω (γ t)) : ∏ t ∈ s, f t ∈ submoduleDep p dep K ω (∑ t ∈ s, γ t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using depMembership_2 ω
  | insert t s ht ih =>
    rw [Finset.prod_insert ht, Finset.sum_insert ht]
    exact mulMemDep (h t (Finset.mem_insert_self t s)) (ih fun u hu => h u (Finset.mem_insert_of_mem hu))

theorem supportIdentity_6 {m : ℕ} (hDepPos_3 : ∀ l, dep l = m + 1) (a : ProjectiveVarietiesCondition dep) :
    asIdealEqP p 1 a = ∑ v ∈ a.support, (a v : ℝ) * ((p : ℝ) ^ v.1.2 / (p : ℝ) ^ m) := by
  simp only [asIdealEqP, Finsupp.weight_apply, Finsupp.sum, nsmul_eq_mul, Pi.one_apply, one_mul]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [natDegreeBound, hDepPos_3, pow_succ, pow_succ]
  rw [mul_div_mul_right _ _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)]


theorem depMemSubmoduleDep_13 {m : ℕ} (hDepPos_3 : ∀ l, dep l = m + 1) {ω' : κ → ℝ} {Λ : ℝ} (x : Pt p ι (idealMvPowerSeries K naturalInProof_37))
    (hx : ∀ v : elimInr dep, (x v.1.1).coeff v.1.2 ∈ submoduleDep p naturalInProof_37 K ω' (Λ * (p : ℝ) ^ v.1.2 / (p : ℝ) ^ m))
    (a : ProjectiveVarietiesCondition dep) : ev K dep x (monomial a 1) ∈ submoduleDep p naturalInProof_37 K ω' (Λ * asIdealEqP p 1 a) := by
  have h : ev K dep x (monomial a 1) = ∏ v ∈ a.support, (x v.1.1).coeff v.1.2 ^ a v := by
    rw [ev, aeval_monomial, map_one, one_mul, Finsupp.prod]
  rw [h, supportIdentity_6 hDepPos_3, Finset.mul_sum]
  refine prodMemSubmoduleDep_6 _ _ _ fun v _ => ?_
  convert powMemDep (hx v) (a v) using 2
  ring

theorem depMemSubmoduleDep {m : ℕ} (hDepPos_3 : ∀ l, dep l = m + 1) {ω' : κ → ℝ} {Λ γ : ℝ} (hΛ : 0 ≤ Λ) (x : Pt p ι (idealMvPowerSeries K naturalInProof_37))
    (hx : ∀ v : elimInr dep, (x v.1.1).coeff v.1.2 ∈ submoduleDep p naturalInProof_37 K ω' (Λ * (p : ℝ) ^ v.1.2 / (p : ℝ) ^ m))
    {Q : idealMvPowerSeries K dep} (hQ : Q ∈ submoduleDep p dep K 1 γ) : ev K dep x Q ∈ submoduleDep p naturalInProof_37 K ω' (Λ * γ) := by
  rw [Q.as_sum, map_sum]
  refine Submodule.sum_mem _ fun a ha => ?_
  have hm : monomial a (Q.coeff a) = Q.coeff a • monomial a (1 : K) := by
    rw [smul_monomial, smul_eq_mul, mul_one]
  rw [hm, map_smul]
  exact Submodule.smul_mem _ _ (depBound (mul_le_mul_of_nonneg_left (hQ ha) hΛ) (depMemSubmoduleDep_13 hDepPos_3 x hx a))

end degrees

section existsMvPolynomialAeval_3
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (m : ℕ)

abbrev ElimInrCarrier : Type := elimInr (fun _ : Fin 5 => m + 1) ⊕ Fin (m + 1)

def supportSup_2 : ElimInrCarrier m → ℕ := Sum.elim (fun v => p ^ v.1.2) fun _ => 0

def elimInProof_53 : ElimInrCarrier m → ℕ := Sum.elim (fun _ => 0) fun j => p ^ (j : ℕ)

def wittVectorMvPolynomial (j₀ : Fin 5) : WittVector p (MvPolynomial (ElimInrCarrier m) K) :=
  WittVector.mk p fun j => if h : j < m + 1 then X (Sum.inl ⟨(j₀, j), h⟩) else 0

def wittVectorMvPolynomial_2 : WittVector p (MvPolynomial (ElimInrCarrier m) K) :=
  WittVector.mk p fun j => if h : j < m + 1 then X (Sum.inr ⟨j, h⟩) else 0

def mvPolynomialInProof_244 (c' : WittVector p K) (j₀ : Fin 5) : Pt p (Fin 2) (MvPolynomial (ElimInrCarrier m) K) :=
  ![0, WittVector.map C c' * wittVectorMvPolynomial p K m j₀ * wittVectorMvPolynomial_2 p K m]

def formallySmoothIsLocalRing (r : ℕ) (ρ : Fin 5 → MvPolynomial (IhCases r) (WittVector p K)) (w : WittVector p (idealMvPowerSeries K (arithmeticInProof_2 r m))) :
    MvPolynomial (ElimInrCarrier m) K →ₐ[K] idealMvPowerSeries K (arithmeticInProof_2 r m) :=
  aeval (Sum.elim (fun v => (aevalAevalIdentity p K r m ρ v.1.1).coeff v.1.2) fun j => w.coeff j)

variable {p K m}

theorem mvPolynomialMembership_52 {σ : Type} (w : σ → ℕ) (c : K) : C c ∈ (mvPolynomialInProof_473 (K := K) w).F 0 := by
  intro d hd
  rw [C_apply] at hd
  rw [Finset.mem_singleton.1 (support_monomial_subset hd)]
  simp

theorem mvPolynomialMembership_39 {σ : Type} (w : σ → ℕ) (s : σ) : X s ∈ (mvPolynomialInProof_473 (K := K) w).F (w s) := by
  intro d hd
  have hd' : d ∈ (monomial (Finsupp.single s 1) (1 : K)).support := hd
  rw [Finset.mem_singleton.1 (support_monomial_subset hd'), Finsupp.weight_single, smul_eq_mul, one_mul]

theorem mvPolynomialInProof_255 {w : ElimInrCarrier m → ℕ} (a b : ℤ) (hab : a + b = 1)
    (hrel : ∀ (j₀ : Fin 5) (j : ℕ) (h : j < m + 1), (w (Sum.inl ⟨(j₀, j), h⟩) : ℤ) = a * (p : ℤ) ^ j)
    (hValuedStrictBound : ∀ (j : ℕ) (h : j < m + 1), (w (Sum.inr ⟨j, h⟩) : ℤ) = b * (p : ℤ) ^ j)
    (c' : WittVector p K) (j₀ : Fin 5) (l : Fin 2) : WittVectorDegrees.AnalyticAtCondition (mvPolynomialInProof_473 w) 1 m (mvPolynomialInProof_244 p K m c' j₀ l) := by
  have hc : WittVectorDegrees.AnalyticAtCondition (mvPolynomialInProof_473 (K := K) w) 0 m (WittVector.map C c') := fun j _ => by
    rw [WittVector.map_coeff, zero_mul]; exact mvPolynomialMembership_52 w _
  have hr : WittVectorDegrees.AnalyticAtCondition (mvPolynomialInProof_473 (K := K) w) a m (wittVectorMvPolynomial p K m j₀) := fun j hj => by
    simp only [wittVectorMvPolynomial, WittVector.coeff_mk, Nat.lt_succ_of_le hj, ↓reduceDIte]
    rw [← hrel j₀ j]
    exact mvPolynomialMembership_39 w _
  have hw : WittVectorDegrees.AnalyticAtCondition (mvPolynomialInProof_473 (K := K) w) b m (wittVectorMvPolynomial_2 p K m) := fun j hj => by
    simp only [wittVectorMvPolynomial_2, WittVector.coeff_mk, Nat.lt_succ_of_le hj, ↓reduceDIte]
    rw [← hValuedStrictBound j]
    exact mvPolynomialMembership_39 w _
  fin_cases l
  · exact WittVectorDegrees.AnalyticAtCondition.aevalIff
  · exact ((hc.mul hr).mul hw).of_eqImpl (by rw [zero_add, hab])

end existsMvPolynomialAeval_3

section special
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {r m : ℕ} {ρ : Fin 5 → MvPolynomial (IhCases r) (WittVector p K)}
  {w : WittVector p (idealMvPowerSeries K (arithmeticInProof_2 r m))} {c' : WittVector p K} {j₀ : Fin 5}

theorem wittVectorIdentity_54 (l : Fin 2) :
    WittVector.truncate (m + 1)
        (Pt.map (formallySmoothIsLocalRing p K m r ρ w : MvPolynomial (ElimInrCarrier m) K →+* idealMvPowerSeries K (arithmeticInProof_2 r m)) (mvPolynomialInProof_244 p K m c' j₀) l) =
      WittVector.truncate (m + 1)
        ((![0, WittVector.map C c' * aevalAevalIdentity p K r m ρ j₀ * w] : Pt p (Fin 2) (idealMvPowerSeries K (arithmeticInProof_2 r m))) l) := by
  fin_cases l
  · simp [Pt.map, mvPolynomialInProof_244]
  · show WittVector.truncate (m + 1) (WittVector.map _ (WittVector.map C c' * wittVectorMvPolynomial p K m j₀ * wittVectorMvPolynomial_2 p K m)) =
      WittVector.truncate (m + 1) (WittVector.map C c' * aevalAevalIdentity p K r m ρ j₀ * w)
    rw [map_mul, map_mul, map_mul, map_mul, map_mul, map_mul]
    refine congrArg₂ (· * ·) (congrArg₂ (· * ·) ?_ ?_) ?_ <;> refine WittVectorDegrees.wittVectorIffCoeff.2 fun j hj => ?_
    · simp [formallySmoothIsLocalRing]
    · simp only [wittVectorMvPolynomial, formallySmoothIsLocalRing, WittVector.map_coeff, WittVector.coeff_mk, Nat.lt_succ_of_le hj, ↓reduceDIte]
      exact (aeval_X _ _).trans rfl
    · simp [wittVectorMvPolynomial_2, formallySmoothIsLocalRing, hj]

theorem wittVectorEqMonomial (I : ProjectiveVarietiesCondition (depInProof 2 (m + 1))) :
    ev K (depInProof 2 (m + 1)) (![0, WittVector.map C c' * aevalAevalIdentity p K r m ρ j₀ * w] : Pt p (Fin 2) (idealMvPowerSeries K (arithmeticInProof_2 r m)))
        (monomial I 1) =
      formallySmoothIsLocalRing p K m r ρ w (ev K (depInProof 2 (m + 1)) (mvPolynomialInProof_244 p K m c' j₀) (monomial I 1)) := by
  rw [subfieldIdentity, evalIdentity_5 (fun l => (wittVectorIdentity_54 l).symm)]

theorem mvPolynomialMonomial_4 {w' : ElimInrCarrier m → ℕ} (hMvPolynomialEqK : ∀ l, WittVectorDegrees.AnalyticAtCondition (mvPolynomialInProof_473 (K := K) w') 1 m (mvPolynomialInProof_244 p K m c' j₀ l))
    (I : ProjectiveVarietiesCondition (depInProof 2 (m + 1))) :
    ev K (depInProof 2 (m + 1)) (mvPolynomialInProof_244 p K m c' j₀) (monomial I 1) ∈
      (mvPolynomialInProof_473 w').F (∑ v ∈ I.support, (I v : ℤ) * (1 * (p : ℤ) ^ v.1.2)) := by
  rw [ev, aeval_monomial, map_one, one_mul, Finsupp.prod]
  exact prodMembership_5 _ _ _ _ fun v _ => powMembership_4 _ (hMvPolynomialEqK v.1.1 v.1.2 (Nat.lt_succ_iff.1 v.2)) (I v)

theorem weightEqPow {w' : ElimInrCarrier m → ℕ} (hMvPolynomialEqK : ∀ l, WittVectorDegrees.AnalyticAtCondition (mvPolynomialInProof_473 (K := K) w') 1 m (mvPolynomialInProof_244 p K m c' j₀ l))
    (I : ProjectiveVarietiesCondition (depInProof 2 (m + 1))) {d : ElimInrCarrier m →₀ ℕ}
    (hd : d ∈ (ev K (depInProof 2 (m + 1)) (mvPolynomialInProof_244 p K m c' j₀) (monomial I 1)).support) :
    (Finsupp.weight w' d : ℝ) / (p : ℝ) ^ m = asIdealEqP p 1 I := by
  have h := congrArg (Int.cast : ℤ → ℝ) (mvPolynomialMonomial_4 hMvPolynomialEqK I d hd)
  push_cast at h
  rw [h, supportIdentity_6 (fun _ => rfl), Finset.sum_div]
  refine Finset.sum_congr rfl fun v _ => ?_
  ring

end special

section algebraMapIff
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {r m : ℕ} {ρ : Fin 5 → MvPolynomial (IhCases r) (WittVector p K)}
  {w : WittVector p (idealMvPowerSeries K (arithmeticInProof_2 r m))} {c' : WittVector p K} {j₀ : Fin 5}

def finsuppEquivFunOnFinite_3 (d : ElimInrCarrier m →₀ ℕ) : ProjectiveVarietiesCondition (fun _ : Fin 5 => m + 1) := Finsupp.equivFunOnFinite.symm fun v => d (Sum.inl v)

theorem monomialIdentity_7 (d : ElimInrCarrier m →₀ ℕ) :
    formallySmoothIsLocalRing p K m r ρ w (monomial d 1) =
      ev K (fun _ : Fin 5 => m + 1) (aevalAevalIdentity p K r m ρ) (monomial (finsuppEquivFunOnFinite_3 d) 1) *
        ∏ j : Fin (m + 1), w.coeff j ^ d (Sum.inr j) := by
  rw [formallySmoothIsLocalRing, aeval_monomial, map_one, one_mul, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
    Fintype.prod_sum_type, ev, aeval_monomial, map_one, one_mul, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  simp [finsuppEquivFunOnFinite_3]

theorem finsuppIdentity_29 (d : ElimInrCarrier m →₀ ℕ) :
    asIdealEqP p 1 (finsuppEquivFunOnFinite_3 d) = (Finsupp.weight (supportSup_2 p m) d : ℝ) / (p : ℝ) ^ m := by
  rw [supportIdentity_6 (fun _ => rfl), Finset.sum_subset (Finset.subset_univ _)
    (fun v _ hvImpl => by rw [Finsupp.notMem_support_iff.1 hvImpl, Nat.cast_zero, zero_mul]),
    Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp), Fintype.sum_sum_type]
  simp [finsuppEquivFunOnFinite_3, supportSup_2, Finset.sum_div, mul_div_assoc]

theorem coeffMemFinsupp {Γ : ℝ} (hw : ∀ j ≤ m, w.coeff j ∈ submoduleDep p (arithmeticInProof_2 r m) K 1 (Γ * p ^ j / p ^ m))
    (d : ElimInrCarrier m →₀ ℕ) :
    ∏ j : Fin (m + 1), w.coeff j ^ d (Sum.inr j) ∈
      submoduleDep p (arithmeticInProof_2 r m) K 1 (Γ * ((Finsupp.weight (elimInProof_53 p m) d : ℝ) / (p : ℝ) ^ m)) := by
  refine depBound (le_of_eq ?_)
    (prodMemSubmoduleDep_6 Finset.univ _ _ fun j _ => powMemDep (hw j (Nat.lt_succ_iff.1 j.2)) (d (Sum.inr j)))
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp), Fintype.sum_sum_type]
  simp [elimInProof_53, Finset.sum_div, Finset.mul_sum, mul_div_assoc]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

end algebraMapIff

section sumNeClosedBall
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {r m k : ℕ}
  {ρ : Fin 5 → MvPolynomial (IhCases r) (WittVector p K)} {w : WittVector p (idealMvPowerSeries K (arithmeticInProof_2 r m))} {c' : WittVector p K}
  {j₀ : Fin 5}

theorem monomialMembership {d : ElimInrCarrier m →₀ ℕ} (h1 : 1 ≤ asIdealEqP p 1 (finsuppEquivFunOnFinite_3 d)) (hk : asIdealEqP p 1 (finsuppEquivFunOnFinite_3 d) ≤ k) :
    ev K (fun _ : Fin 5 => m + 1) (aevalAevalIdentity p K r m ρ) (monomial (finsuppEquivFunOnFinite_3 d) 1) ∈ submoduleInProof_76 p K r m k ρ := by
  refine Submodule.mem_map_of_mem (Submodule.mem_inf.2 ⟨fun a ha => ?_, fun a ha => ?_⟩)
  · rw [Finset.mem_singleton.1 (support_monomial_subset ha)]; exact h1
  · rw [Finset.mem_singleton.1 (support_monomial_subset ha)]; exact hk

theorem wittVectorMemAdd {Λ Γ D' : ℝ} (hΛ : 0 ≤ Λ) (hΓ : 0 ≤ Γ)
    (hw : ∀ j ≤ m, w.coeff j ∈ submoduleDep p (arithmeticInProof_2 r m) K 1 (Γ * p ^ j / p ^ m)) (I : ProjectiveVarietiesCondition (depInProof 2 (m + 1)))
    (h1 : 1 ≤ asIdealEqP p 1 I) (hID : asIdealEqP p 1 I ≤ D') (hD' : D' ≤ k) {Q : idealMvPowerSeries K (arithmeticInProof_2 r m)}
    (hQ : Q ∈ submoduleDep p (arithmeticInProof_2 r m) K 1 (Λ * (D' - asIdealEqP p 1 I))) :
    Q * ev K (depInProof 2 (m + 1))
        (![0, WittVector.map C c' * aevalAevalIdentity p K r m ρ j₀ * w] : Pt p (Fin 2) (idealMvPowerSeries K (arithmeticInProof_2 r m))) (monomial I 1) ∈
      submoduleInProof_76 p K r m k ρ * submoduleDep p (arithmeticInProof_2 r m) K 1 ((Λ + Γ) * D') := by
  have hrel := mvPolynomialInProof_255 (K := K) (w := supportSup_2 p m) 1 0 (add_zero 1)
    (fun _ j _ => by rw [one_mul]; exact Nat.cast_pow p j) (fun _ _ => by rw [zero_mul]; exact Nat.cast_zero) c' j₀
  have hValuedStrictBound := mvPolynomialInProof_255 (K := K) (w := elimInProof_53 p m) 0 1 (zero_add 1)
    (fun _ _ _ => by rw [zero_mul]; exact Nat.cast_zero) (fun j _ => by rw [one_mul]; exact Nat.cast_pow p j) c' j₀
  rw [wittVectorEqMonomial, (ev K (depInProof 2 (m + 1)) (mvPolynomialInProof_244 p K m c' j₀) (monomial I 1)).as_sum, map_sum, Finset.mul_sum]
  refine Submodule.sum_mem _ fun d hd => ?_
  have hm : monomial d ((ev K (depInProof 2 (m + 1)) (mvPolynomialInProof_244 p K m c' j₀) (monomial I 1)).coeff d) =
      (ev K (depInProof 2 (m + 1)) (mvPolynomialInProof_244 p K m c' j₀) (monomial I 1)).coeff d • monomial d (1 : K) := by
    rw [smul_monomial, smul_eq_mul, mul_one]
  have hdegImpl : asIdealEqP p 1 (finsuppEquivFunOnFinite_3 d) = asIdealEqP p 1 I := by rw [finsuppIdentity_29, weightEqPow hrel I hd]
  have hWittVector_5 := coeffMemFinsupp hw d
  rw [weightEqPow hValuedStrictBound I hd] at hWittVector_5
  rw [hm, map_smul, monomialIdentity_7, mul_smul_comm,
    show Q * (ev K (fun _ : Fin 5 => m + 1) (aevalAevalIdentity p K r m ρ) (monomial (finsuppEquivFunOnFinite_3 d) 1) *
        ∏ j : Fin (m + 1), w.coeff j ^ d (Sum.inr j)) =
      ev K (fun _ : Fin 5 => m + 1) (aevalAevalIdentity p K r m ρ) (monomial (finsuppEquivFunOnFinite_3 d) 1) *
        ((∏ j : Fin (m + 1), w.coeff j ^ d (Sum.inr j)) * Q) by ring]
  refine Submodule.smul_mem _ _ (Submodule.mul_mem_mul (monomialMembership (hdegImpl ▸ h1) (hdegImpl ▸ hID.trans hD'))
    (depBound ?_ (mulMemDep hWittVector_5 hQ)))
  nlinarith [degreeNonneg (p := p) (ω := (1 : Fin 2 → ℝ)) (fun _ => zero_le_one) I]

end sumNeClosedBall

end PrimeMvPolynomialCondition_4

open PrimeMvPolynomialCondition_4 in
theorem wittVector_29 : PrimeMvPolynomialCondition_4 := by
  intro p _ K _ r m k ρ j₀ c' P x w D' Λ Γ hP hD' hΛ hΓ hx hw
  rw [aevalIdentity_10 x _ P (subset_refl _), supportFilter,
    ← Finset.sum_filter_add_sum_filter_not _ (fun I => asIdealEqP p 1 I < 1), add_sub_cancel_left]
  refine Submodule.sum_mem _ fun I hI => ?_
  have h1 : 1 ≤ asIdealEqP p 1 I := not_lt.1 (Finset.mem_filter.1 hI).2
  by_cases hID : asIdealEqP p 1 I ≤ D'
  · exact wittVectorMemAdd hΛ hΓ hw I h1 hID hD'
      (depMemSubmoduleDep (fun _ => rfl) hΛ x (fun v => hx v.1.1 v.1.2 (Nat.lt_succ_iff.1 v.2)) (depMembership I hP))
  · have hzeroImpl : D p K I P = 0 := by
      refine MvPolynomial.support_eq_empty.1 (Finset.eq_empty_of_forall_notMem fun a ha => ?_)
      have h : asIdealEqP p 1 a ≤ D' - asIdealEqP p 1 I := depMembership I hP ha
      rw [not_le] at hID
      linarith [degreeNonneg (p := p) (ω := (1 : Fin 2 → ℝ)) (fun _ => zero_le_one) a]
    rw [hzeroImpl, map_zero, zero_mul]
    exact zero_mem _

end Arithmetic.BinaryForms.WittVectorWeights
