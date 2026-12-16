import P.AbcPolynomialMethod.NullSpaceVanishing.PrimeCharPCondition
import P.AbcPolynomialMethod.NumberFieldAtomBounds.DepWittVector

noncomputable section
namespace Arithmetic.AllDegreesForm.MvPolynomialEvalCondition_2.DepMapCoeffTheory
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials.ArithmeticAllDegreesFormCondition MvPolynomial WittVectorDegrees

namespace CardCarrier

section surjectiveEqCoeff
variable {p : ℕ} [Fact p.Prime] {S A : Type} [CommRing S] [CommRing A] {Φ : MulCompatibleAddSubgroups S} {m : ℕ} {σ : Type}

theorem mvPolynomialEval_10 {f : A →+* S} (hf : ∀ c : A, f c ∈ Φ.F 0) {c : σ → WittVector p S}
    (hc : ∀ i, AnalyticAtCondition Φ 0 m (c i)) (P : MvPolynomial σ (WittVector p A)) :
    AnalyticAtCondition Φ 0 m (eval₂ (WittVector.map f) c P) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    rw [eval₂_C]
    intro j _
    rw [WittVector.map_coeff, zero_mul]
    exact hf _
  | add P Q hP hQ => rw [eval₂_add]; exact hP.add hQ
  | mul_X P i hP => rw [eval₂_mul, eval₂_X]; exact (hP.mul (hc i)).of_eqImpl (add_zero 0)

theorem mvPolynomialSubmodule (hm : Monotone Φ.F) {f : A →+* S} (hf : ∀ c : A, f c ∈ Φ.F 0) {u c : σ → WittVector p S}
    {γ : ℤ} (hγ : γ ≤ 0) (hc : ∀ i, AnalyticAtCondition Φ 0 m (c i)) (hu : ∀ i, AnalyticAtCondition Φ γ m (u i - c i))
    (P : MvPolynomial σ (WittVector p A)) :
    AnalyticAtCondition Φ γ m (eval₂ (WittVector.map f) u P - eval₂ (WittVector.map f) c P) := by
  have hu0 : ∀ i, AnalyticAtCondition Φ 0 m (u i) := fun i => by
    simpa using ((hu i).mono hm hγ).add (hc i)
  induction P using MvPolynomial.induction_on with
  | C a => simpa using AnalyticAtCondition.aevalIff
  | add P Q hP hQ =>
    have e : eval₂ (WittVector.map f) u (P + Q) - eval₂ (WittVector.map f) c (P + Q) =
        (eval₂ (WittVector.map f) u P - eval₂ (WittVector.map f) c P) +
          (eval₂ (WittVector.map f) u Q - eval₂ (WittVector.map f) c Q) := by
      rw [eval₂_add, eval₂_add]; ring
    rw [e]
    exact hP.add hQ
  | mul_X P i hP =>
    have e : eval₂ (WittVector.map f) u (P * X i) - eval₂ (WittVector.map f) c (P * X i) =
        (eval₂ (WittVector.map f) u P - eval₂ (WittVector.map f) c P) * u i +
          eval₂ (WittVector.map f) c P * (u i - c i) := by
      rw [eval₂_mul, eval₂_mul, eval₂_X, eval₂_X]; ring
    rw [e]
    exact ((hP.mul (hu0 i)).of_eqImpl (add_zero γ)).add (((mvPolynomialEval_10 hf hc P).mul (hu i)).of_eqImpl (zero_add γ))
end surjectiveEqCoeff

theorem valuationBoundIdentity_42 {p : ℕ} [Fact p.Prime] {ι S S' : Type} [CommRing S] [CommRing S'] [CharP S p] [CharP S' p]
    (f : S →+* S') (k : ι → ℕ) (z : Pt p ι S) : Pt.valuationBound_3 k (Pt.map f z) = Pt.map f (Pt.valuationBound_3 k z) := by
  funext l
  ext j
  simp only [coeffIdentity_22, Pt.map, WittVector.map_coeff, map_pow]

theorem evalEqWittVector {p : ℕ} [Fact p.Prime] {K S : Type} [CommRing K] [CommRing S] (f : K →+* S) {d : ℕ}
    (y : Fin d → WittVector p K) (P : MvPolynomial (Fin d) (WittVector p K)) :
    eval₂ (WittVector.map f) (Pt.map f y) P = WittVector.map f (eval y P) := by
  rw [MvPolynomial.eval, coe_eval₂Hom, hom_eval₂, RingHom.comp_id]
  rfl

end CardCarrier

open CardCarrier in
theorem depOut : PrimeCharPCondition_90 := by
  intro p _ K _ _ ι _ _ dep d n Ξ y θ R hn hR
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  set Φ := depInProof_10 (fun _ : Fin d => n) K n Finset.univ y with hΦ
  have hm : Monotone Φ.F := fun x y hxy Q hQ => monotoneMvPolynomial _ hxy hQ
  have hK : ∀ c : K, algebraMap K (idealMvPowerSeries K fun _ : Fin d => n) c ∈ Φ.F 0 := fun c => by
    change algebraicIndependentEqZero _ K y (algebraMap K _ c) ∈ (mvPolynomialInProof_14 K _).F 0
    rw [AlgHom.commutes]
    exact mvPolynomialMembership _ c
  have hC : ∀ c : K, (C c : idealMvPowerSeries K fun _ : Fin d => n) ∈ Φ.F 0 := hK
  set η : Pt p ι (idealMvPowerSeries K fun _ : Fin d => n) := Pt.valuationBound_3 (fun l => n - dep l)
    ((fun l => eval₂ (WittVector.map C) (aevalIdentity p (fun _ : Fin d => n) K) (Ξ l)) -
      fun l => eval₂ (WittVector.map C) (Pt.map C y) (Ξ l)) with hη
  have e1 : (fun l => eval₂ (WittVector.map C) (Pt.map C y) (Ξ l)) =
      Pt.map (algebraMap K (idealMvPowerSeries K fun _ : Fin d => n)) fun l => eval y (Ξ l) := by
    funext l
    rw [evalEqWittVector]
    rfl
  have e : valuationBoundDep p n K dep Ξ =
      Pt.map (algebraMap K _) (Pt.valuationBound_3 (fun l => n - dep l) fun l => eval y (Ξ l)) + η := by
    rw [hη, subIdentity_75, e1, valuationBoundIdentity_42, add_sub_cancel]
    rfl
  have h : ev K dep η (algebraicIndependentEqZero dep K (Pt.valuationBound_3 (fun l => n - dep l) fun l => eval y (Ξ l)) R) ∈
      Φ.F (-(⌊θ * (p : ℝ) ^ n / p⌋ + 1)) := by
    refine depMembership_7 Φ hm hK (g := fun l => -1 * (p : ℤ) ^ (n - dep l))
      (fun l j hj => ?_) fun a ha => ?_
    · rw [hη]
      refine coeffMemPow (fun l => n - dep l) _ l ?_ (le_refl j)
      rw [Pi.sub_apply]
      refine mvPolynomialSubmodule hm hC (by norm_num) (fun i k _ => ?_) (fun i => ?_) _
      · rw [Pt.map, WittVector.map_coeff, zero_mul]
        exact hC _
      · have := depMembership_9 (p := p) (K := K) (dep := fun _ : Fin d => n) (n := n) Finset.univ y i
          (hj.trans_le (hn l))
        rwa [ite_eq_left (Finset.mem_univ i), Nat.sub_self, pow_zero] at this
    · simp only [neg_mul, one_mul, Finset.sum_neg_distrib, neg_le_neg_iff]
      rw [Int.add_one_le_iff, Int.floor_lt, div_lt_iff₀ hp, sumEqFinsupp hn]
      exact mul_lt_mul_of_pos_right (depIffSupport_5.1 hR a ha) (by positivity)
  rw [depIdentity_13, ← e] at h
  refine depIffSupport_5.2 fun a ha => ?_
  have h1 := mvPolynomialIffSupport.1 h a ha
  have h2 : Finsupp.weight (fun v => -(depInProof_3 p n Finset.univ v : ℤ)) a =
      -((Finsupp.weight (depInProof_3 p n Finset.univ) a : ℕ) : ℤ) := by
    rw [← finsuppIdentity_2]
    simp [Finsupp.weight_apply, Finsupp.sum]
  rw [h2, neg_le_neg_iff, Int.add_one_le_iff, Int.floor_lt, div_lt_iff₀ hp, Int.cast_natCast, finsuppEqPow_3] at h1
  exact lt_of_mul_lt_mul_right h1 (by positivity)

end Arithmetic.AllDegreesForm.MvPolynomialEvalCondition_2.DepMapCoeffTheory
