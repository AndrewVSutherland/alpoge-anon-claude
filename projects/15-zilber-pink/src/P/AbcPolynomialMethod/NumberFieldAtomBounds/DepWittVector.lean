module
public import P.AbcPolynomialMethod.NumberFieldAtomBounds.PolynomialMvPolynomial

@[expose] public section

noncomputable section
namespace ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials.ArithmeticAllDegreesFormCondition
open MvPolynomial WittVectorDegrees

variable {p : ℕ} [Fact p.Prime] {d n : ℕ}

section surjectiveEqCoeff
variable {S S' : Type} [CommRing S] [CommRing S'] {Φ : MulCompatibleAddSubgroups S} {m : ℕ} {σ : Type}

theorem wittVector_34 (c : ℤ) : AnalyticAtCondition Φ 0 m (c : WittVector p S) := by
  induction c using Int.induction_on with
  | zero => simpa using AnalyticAtCondition.aevalIff
  | succ k ih => simpa using ih.add AnalyticAtCondition.ackMembership
  | pred k ih => simpa [sub_eq_add_neg] using ih.add AnalyticAtCondition.ackMembership.existsCharZeroIsAlgClosed

theorem totalDegreeAeval (hm : Monotone Φ.F) {u : σ → WittVector p S} {γ : ℤ} (hγ : 0 ≤ γ)
    (hu : ∀ i, AnalyticAtCondition Φ γ m (u i)) {P : MvPolynomial σ ℤ} {e₀ : ℕ} (hP : P.totalDegree ≤ e₀) :
    AnalyticAtCondition Φ (e₀ * γ) m (aeval u P) := by
  classical
  rw [P.as_sum, map_sum]
  refine AnalyticAtCondition.mprInProof fun a ha => ?_
  have key (s : Finset σ) : AnalyticAtCondition Φ ((∑ i ∈ s, a i : ℕ) * γ) m (∏ i ∈ s, u i ^ a i) := by
    refine Finset.induction_on s (by simpa using AnalyticAtCondition.ackMembership) fun i s hi ih => ?_
    rw [Finset.prod_insert hi, Finset.sum_insert hi, Nat.cast_add, add_mul]
    exact ((hu i).pow _).mul ih
  rw [aeval_monomial, algebraMap_int_eq, eq_intCast, Finsupp.prod]
  exact ((wittVector_34 _).mul (key _)).mono hm <| (zero_add _).trans_le <|
    mul_le_mul_of_nonneg_right (by exact_mod_cast (le_totalDegree ha).trans hP) hγ

theorem aevalInProof_10 (hm : Monotone Φ.F) {u c : σ → WittVector p S} {γ : ℤ} (hγ : γ ≤ 0)
    (hc : ∀ i, AnalyticAtCondition Φ 0 m (c i)) (hu : ∀ i, AnalyticAtCondition Φ γ m (u i - c i)) (P : MvPolynomial σ ℤ) :
    AnalyticAtCondition Φ γ m (aeval u P - aeval c P) := by
  have hu0 (i : σ) : AnalyticAtCondition Φ 0 m (u i) := by simpa using ((hu i).mono hm hγ).add (hc i)
  induction P using MvPolynomial.induction_on with
  | C a => simpa using AnalyticAtCondition.aevalIff
  | add P Q hP hQ => simpa only [map_add, add_sub_add_comm] using hP.add hQ
  | mul_X P i hP =>
    have hcP := (totalDegreeAeval hm le_rfl hc (le_refl P.totalDegree)).of_eqImpl (mul_zero _)
    have h := ((hP.mul (hu0 i)).of_eqImpl (add_zero γ)).add ((hcP.mul (hu i)).of_eqImpl (zero_add γ))
    convert h using 1
    simp only [map_mul, aeval_X]; ring

theorem mvPolynomialIdentity_7 {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (u : σ → A)
    (P : MvPolynomial σ ℤ) :
    f (aeval u P) = aeval (fun i => f (u i)) P := by
  rw [aeval_def, aeval_def, eval₂_comp_left,
    Subsingleton.elim (f.comp (algebraMap ℤ A)) (algebraMap ℤ B)]
  rfl

theorem aevalEqEval_6 (z : σ → ℤ) (P : MvPolynomial σ ℤ) :
    aeval (wittVector_2 p S z) P = ((eval z P : ℤ) : WittVector p S) := by
  rw [← eq_intCast (Int.castRingHom (WittVector p S)), ← aeval_eq_eval, mvPolynomialIdentity_7]
  rfl

theorem iterateFixedMapIntCastEq {ι : Type} (k : ι → ℕ) (z : ι → ℤ) : Pt.valuationBound_3 k (wittVector_2 p S z) = wittVector_2 p S z :=
  funext fun l => Function.iterate_fixed (map_intCast _ (z l)) (k l)

theorem subIdentity_75 {ι : Type} (k : ι → ℕ) (x y : Pt p ι S) :
    Pt.valuationBound_3 k (x - y) = Pt.valuationBound_3 k x - Pt.valuationBound_3 k y :=
  funext fun l => iterate_map_sub _ (k l) (x l) (y l)

theorem coeffIdentity_22 [CharP S p] {ι : Type} (k : ι → ℕ) (x : Pt p ι S) (l : ι) (j : ℕ) :
    (Pt.valuationBound_3 k x l).coeff j = (x l).coeff j ^ p ^ k l :=
  WittVector.iterate_frobenius_coeff (x l) (k l) j

theorem coeffMemPow [CharP S p] {ι : Type} (k : ι → ℕ) (x : Pt p ι S) (l : ι) {γ : ℤ}
    (h : AnalyticAtCondition Φ γ m (x l)) {j : ℕ} (hj : j ≤ m) :
    (Pt.valuationBound_3 k x l).coeff j ∈ Φ.F (γ * (p : ℤ) ^ k l * (p : ℤ) ^ j) := by
  rw [coeffIdentity_22, show γ * (p : ℤ) ^ k l * (p : ℤ) ^ j = ((p ^ k l : ℕ) : ℤ) * (γ * (p : ℤ) ^ j) by
    push_cast; ring]
  exact Φ.pow (h j hj) _
end surjectiveEqCoeff

variable {K : Type} [CommRing K] {ι : Type} {dep : ι → ℕ}

variable (p n K dep) in
def xiImpl (Ξ : ι → MvPolynomial (Fin d) ℤ) : Pt p ι (idealMvPowerSeries K fun _ : Fin d => n) :=
  Pt.valuationBound_3 (fun l => n - dep l) fun l => aeval (aevalIdentity p (fun _ : Fin d => n) K) (Ξ l)

variable [CharP K p] {Ξ : ι → MvPolynomial (Fin d) ℤ}

theorem evalIdentity_45 (hn : ∀ l, dep l ≤ n) (z : Fin d → ℤ) (R : idealMvPowerSeries K dep) :
    ev K _ (wittVector_2 p K z) (ev K dep (xiImpl p n K dep Ξ) R) =
      ev K dep (wittVector_2 p K fun l => eval z (Ξ l)) R := by
  have powerSeriesCoeff_13 (l : ι) : WittVector.truncate n
      (WittVector.map (ev K (fun _ : Fin d => n) (wittVector_2 p K z) : _ →+* K)
        (aeval (aevalIdentity p (fun _ : Fin d => n) K) (Ξ l))) =
      WittVector.truncate n ((eval z (Ξ l) : ℤ) : WittVector p K) := by
    rw [mvPolynomialIdentity_7, mvPolynomialIdentity_7, ← aevalEqEval_6, mvPolynomialIdentity_7]
    congr 2
    funext i
    exact wittVectorIdentity_2 (K := K) (dep := fun _ : Fin d => n) (wittVector_2 p K z) i
  rw [subfieldIdentity, ← iterateFixedMapIntCastEq fun l => n - dep l]
  refine DFunLike.congr_fun (evalIdentity_5 fun l => TruncatedWittVector.ext fun j => ?_) R
  have hj := congrArg (TruncatedWittVector.coeff ⟨j, j.2.trans_le (hn l)⟩) (powerSeriesCoeff_13 l)
  simp only [WittVector.coeff_truncate, WittVector.map_coeff, wittVector_2] at hj
  simp only [WittVector.coeff_truncate, xiImpl, Pt.map, WittVector.map_coeff, coeffIdentity_22, map_pow,
    wittVector_2, hj]

variable [Fintype ι] [DecidableEq ι]

omit [CharP K p] in
theorem sumEqFinsupp (hn : ∀ l, dep l ≤ n) (a : ProjectiveVarietiesCondition dep) :
    ((∑ l, (p : ℤ) ^ (n - dep l) * (mapDomainEqDegree p a l : ℤ) : ℤ) : ℝ) * p = asIdealEqP p 1 a * (p : ℝ) ^ n := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  rw [depIdentity]
  push_cast
  simp only [Finset.sum_mul, Pi.one_apply, one_mul]
  exact Finset.sum_congr rfl fun l _ => by rw [pow_sub₀ _ hp (hn l)]; field_simp

theorem finsuppEqPow_3 (a : ProjectiveVarietiesCondition fun _ : Fin d => n) :
    ((Finsupp.weight (depInProof_3 p n Finset.univ) a : ℕ) : ℝ) * p = asIdealEqP p 1 a * (p : ℝ) ^ n := by
  simpa [univEqOne] using
    finsuppEqPow (p := p) (dep := fun _ : Fin d => n) (fun _ => le_rfl) Finset.univ a

theorem depMemMul (hn : ∀ l, dep l ≤ n) {e₀ : ℕ} (powerSeriesCoeff_13 : ∀ l, (Ξ l).totalDegree ≤ e₀) {N : ℝ}
    {R : idealMvPowerSeries K dep} (hR : R ∈ submoduleDep p dep K 1 N) :
    ev K dep (xiImpl p n K dep Ξ) R ∈ submoduleDep p _ K 1 (e₀ * N) := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hm : Monotone (depInProof_4 p (fun _ : Fin d => n) K n Finset.univ).F := monotoneMvPolynomial _
  have hw (j : ℕ) (i : Fin d) : AnalyticAtCondition (depInProof_4 p (fun _ : Fin d => n) K n Finset.univ) 1 j
      (aevalIdentity p (fun _ : Fin d => n) K i) := by
    simpa using depMembership_3 (p := p) (K := K) (dep := fun _ : Fin d => n) (n := n) Finset.univ i j
  have hΦ : ev K dep (xiImpl p n K dep Ξ) R ∈
      (depInProof_4 p (fun _ : Fin d => n) K n Finset.univ).F ⌊e₀ * N * (p : ℝ) ^ n / p⌋ := by
    refine depMembership_7 _ hm (fun c => mvPolynomialMembership _ c)
      (g := fun l => e₀ * 1 * (p : ℤ) ^ (n - dep l))
      (fun l j _ => coeffMemPow (fun l => n - dep l) (fun l => aeval (aevalIdentity p _ K) (Ξ l)) l
        (totalDegreeAeval hm zero_le_one (hw j) (powerSeriesCoeff_13 l)) le_rfl) fun a ha => ?_
    have e : ((∑ l, (e₀ : ℤ) * 1 * (p : ℤ) ^ (n - dep l) * (mapDomainEqDegree p a l : ℤ) : ℤ) : ℝ) * p =
        e₀ * (asIdealEqP p 1 a * (p : ℝ) ^ n) := by
      rw [← sumEqFinsupp hn a]; push_cast
      simp only [Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [Int.le_floor, le_div_iff₀ hp, e, mul_assoc]
    gcongr
    exact depIffSupport.1 hR a ha
  refine depIffSupport.2 fun a ha => ?_
  have h1 := mvPolynomialIffSupport.1 hΦ a ha
  rw [finsuppIdentity_2, Int.le_floor, le_div_iff₀ hp, Int.cast_natCast, finsuppEqPow_3] at h1
  exact le_of_mul_le_mul_right h1 (by positivity)

theorem depMembership_17 (hn : ∀ l, dep l ≤ n) (ω : Fin d → ℤ) {θ : ℝ} {R : idealMvPowerSeries K dep}
    (hR : R ∈ submoduleDep_4 dep K (wittVector_2 p K fun l => eval ω (Ξ l)) 1 θ) :
    ev K dep (xiImpl p n K dep Ξ) R ∈ submoduleDep_4 _ K (wittVector_2 p K ω) 1 θ := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  set Φ := depInProof_10 (fun _ : Fin d => n) K n Finset.univ (wittVector_2 p K ω) with hΦ
  have hm : Monotone Φ.F := fun x y hxy Q hQ => monotoneMvPolynomial _ hxy hQ
  have hK (c : K) : algebraMap K _ c ∈ Φ.F 0 := by
    change algebraicIndependentEqZero _ K (wittVector_2 p K ω) (algebraMap K _ c) ∈ (mvPolynomialInProof_14 K _).F 0
    rw [AlgHom.commutes]; exact mvPolynomialMembership _ c
  set η : Pt p ι (idealMvPowerSeries K fun _ : Fin d => n) := Pt.valuationBound_3 (fun l => n - dep l)
    ((fun l => aeval (aevalIdentity p (fun _ : Fin d => n) K) (Ξ l)) - wittVector_2 p _ fun l => eval ω (Ξ l))
    with hη
  have e : xiImpl p n K dep Ξ = Pt.map (algebraMap K _) (wittVector_2 p K fun l => eval ω (Ξ l)) + η := by
    rw [xiImpl, hη, subIdentity_75, iterateFixedMapIntCastEq, Pt.wittVectorIdentity_4, add_sub_cancel]
  have h : ev K dep η (algebraicIndependentEqZero dep K (wittVector_2 p K fun l => eval ω (Ξ l)) R) ∈
      Φ.F (-(⌊θ * (p : ℝ) ^ n / p⌋ + 1)) := by
    refine depMembership_7 Φ hm hK (g := fun l => -1 * (p : ℤ) ^ (n - dep l)) (fun l j hj => ?_)
      fun a ha => ?_
    · rw [hη]
      refine coeffMemPow (fun l => n - dep l) _ l ?_ le_rfl
      rw [Pi.sub_apply, wittVector_2, ← aevalEqEval_6]
      refine aevalInProof_10 hm (by norm_num) (fun i => wittVector_34 _) (fun i => ?_) _
      have hi := depMembership_9 (p := p) (K := K) (dep := fun _ : Fin d => n) (n := n)
        Finset.univ (wittVector_2 p K ω) i (hj.trans_le (hn l))
      rwa [Pt.wittVectorIdentity_4, ite_eq_left (Finset.mem_univ i), Nat.sub_self, pow_zero] at hi
    · simp only [neg_mul, one_mul, Finset.sum_neg_distrib, neg_le_neg_iff]
      rw [Int.add_one_le_iff, Int.floor_lt, div_lt_iff₀ hp, sumEqFinsupp hn]
      gcongr
      exact depIffSupport_5.1 hR a ha
  rw [depIdentity_13, ← e] at h
  refine depIffSupport_5.2 fun a ha => ?_
  have h1 := mvPolynomialIffSupport.1 h a ha
  have h2 : Finsupp.weight (fun v => -(depInProof_3 p n Finset.univ v : ℤ)) a =
      -((Finsupp.weight (depInProof_3 p n Finset.univ) a : ℕ) : ℤ) := by
    rw [← finsuppIdentity_2]; simp [Finsupp.weight_apply, Finsupp.sum]
  rw [h2, neg_le_neg_iff, Int.add_one_le_iff, Int.floor_lt, div_lt_iff₀ hp, Int.cast_natCast,
    finsuppEqPow_3] at h1
  exact lt_of_mul_lt_mul_right h1 (by positivity)

end ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials.ArithmeticAllDegreesFormCondition
