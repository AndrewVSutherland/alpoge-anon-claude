import P.AbcPolynomialMethod.NumberFieldAtomBounds.NumberFieldPrimeCondition
import P.AbcPolynomialMethod.NumberFieldAtomBounds.DepWittVector
import P.AbcPolynomialMethod.NullSpaceVanishing.CoeffIdentity
import P.AbcPolynomialMethod.DerivativeIdealElimination.Elim

section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.MvPolynomialEvalCondition_2.DepMapCoeffTheory
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial

def valuationBoundDep (p : ℕ) [Fact p.Prime] (n : ℕ) (K : Type) [CommRing K] {ι : Type}
    (dep : ι → ℕ) {d : ℕ}
    (Ξ : ι → MvPolynomial (Fin d) (WittVector p K)) : Pt p ι (idealMvPowerSeries K fun _ : Fin d => n) :=
  Pt.valuationBound_3 (fun l => n - dep l) fun l => eval₂ (WittVector.map C)
      (aevalIdentity p (fun _ : Fin d => n) K) (Ξ l)

def PrimeCharPCondition_89 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [CommRing K] [CharP K p] (ι : Type) (dep : ι → ℕ) (d n : ℕ)
    (Ξ : ι → MvPolynomial (Fin d) (WittVector p K)) (z : Fin d → WittVector p K) (R : idealMvPowerSeries K dep),
        (∀ l, dep l ≤ n) →
    ev K (fun _ : Fin d => n) z (ev K dep (valuationBoundDep p n K dep Ξ) R) =
      ev K dep (Pt.valuationBound_3 (fun l => n - dep l) fun l => eval z (Ξ l)) R

def PrimeCharPCondition_111 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [CommRing K] [CharP K p] (ι : Type) [Fintype ι]
      [DecidableEq ι] (dep : ι → ℕ)
    (d n e₀ : ℕ) (Ξ : ι → MvPolynomial (Fin d) (WittVector p K)) (N : ℝ) (R : idealMvPowerSeries K dep),
        (∀ l, dep l ≤ n) →
    (∀ l, (Ξ l).totalDegree ≤ e₀) → R ∈ submoduleDep p dep K 1 N →
    ev K dep (valuationBoundDep p n K dep Ξ) R ∈ submoduleDep p (fun _ : Fin d => n) K 1 (e₀ * N)

def PrimeCharPCondition_90 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [CommRing K] [CharP K p] (ι : Type) [Fintype ι]
      [DecidableEq ι] (dep : ι → ℕ)
    (d n : ℕ) (Ξ : ι → MvPolynomial (Fin d) (WittVector p K)) (y : Fin d → WittVector p K) (θ : ℝ)
    (R : idealMvPowerSeries K dep),
    (∀ l, dep l ≤ n) → R ∈ submoduleDep_4 dep K (Pt.valuationBound_3 (fun l => n - dep l) fun l => eval y (Ξ l)) 1 θ →
    ev K dep (valuationBoundDep p n K dep Ξ) R ∈ submoduleDep_4 (fun _ : Fin d => n) K y 1 θ

end Arithmetic.AllDegreesForm.MvPolynomialEvalCondition_2.DepMapCoeffTheory

end

end

noncomputable section
namespace Arithmetic.AllDegreesForm.MvPolynomialEvalCondition_2.DepMapCoeffTheory
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial

namespace EndImageCondition

variable {p : ℕ} [Fact p.Prime] {K : Type} [CommRing K]

theorem wittVectorEqEval_4 {d n : ℕ} (z : Fin d → WittVector p K)
    (P : MvPolynomial (Fin d) (WittVector p K)) :
    WittVector.map (ev K (fun _ : Fin d => n) z : idealMvPowerSeries K (fun _ : Fin d => n) →+* K)
        (eval₂ (WittVector.map C) (aevalIdentity p (fun _ : Fin d => n) K) P) =
      eval (fun i => WittVector.map (ev K (fun _ : Fin d => n) z : idealMvPowerSeries K (fun _ : Fin d => n) →+* K)
        (aevalIdentity p (fun _ : Fin d => n) K i)) P := by
  rw [MvPolynomial.hom_eval₂]
  congr 1
  refine RingHom.ext fun a => WittVector.ext fun j => ?_
  simp [WittVector.map_coeff]

theorem wittVectorIdentity_112 {d n : ℕ} {x y : Fin d → WittVector p K}
    (h : ∀ i, WittVector.truncate n (x i) =
    WittVector.truncate n (y i)) (P : MvPolynomial (Fin d) (WittVector p K)) :
    WittVector.truncate n (eval x P) = WittVector.truncate n (eval y P) := by
  rw [eval, eval, coe_eval₂Hom, coe_eval₂Hom, MvPolynomial.hom_eval₂, MvPolynomial.hom_eval₂]
  congr 1
  funext i
  exact h i

end EndImageCondition

open EndImageCondition in
theorem depSubfieldIdentity : PrimeCharPCondition_89 := by
  intro p _ K _ _ ι dep d n Ξ z R hn
  rw [subfieldIdentity]
  refine DFunLike.congr_fun (evalIdentity_5 fun l => TruncatedWittVector.ext fun j => ?_) R
  have key : WittVector.truncate n (WittVector.map (ev K (fun _ : Fin d => n) z : _ →+* K)
      (eval₂ (WittVector.map C) (aevalIdentity p (fun _ : Fin d => n) K) (Ξ l))) =
          WittVector.truncate n (eval z (Ξ l)) := by
    rw [wittVectorEqEval_4]
    exact wittVectorIdentity_112 (fun i => wittVectorIdentity_2 (K := K) (dep := fun _ : Fin d => n) z i) _
  have hj := congrArg (TruncatedWittVector.coeff ⟨j, j.2.trans_le (hn l)⟩) key
  simp only [WittVector.coeff_truncate, WittVector.map_coeff] at hj
  rw [WittVector.coeff_truncate, WittVector.coeff_truncate, Pt.valuationBound_3,
      WittVector.iterate_frobenius_coeff, Pt.map,
    WittVector.map_coeff, valuationBoundDep, Pt.valuationBound_3, WittVector.iterate_frobenius_coeff, map_pow, hj]

end Arithmetic.AllDegreesForm.MvPolynomialEvalCondition_2.DepMapCoeffTheory

end

section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.MvPolynomialEvalCondition_2.DepMapCoeffTheory
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial

namespace DegSubSummableDegData
open ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials.ArithmeticAllDegreesFormCondition

variable {p : ℕ} [Fact p.Prime] {S k : Type} [CommRing S] [CommRing k] {Φ : WittVectorDegrees.MulCompatibleAddSubgroups S} {m : ℕ}
  {σ : Type}

theorem mvPolynomialEval_10 (hm : Monotone Φ.F) {f : k →+* S} (hf : ∀ c, f c ∈ Φ.F 0)
    {u : σ → WittVector p S} {γ : ℤ}
    (hγ : 0 ≤ γ) (hu : ∀ i, WittVectorDegrees.AnalyticAtCondition Φ γ m (u i)) {P : MvPolynomial σ (WittVector p k)} {e₀ : ℕ}
    (hP : P.totalDegree ≤ e₀) : WittVectorDegrees.AnalyticAtCondition Φ (e₀ * γ) m (eval₂ (WittVector.map f) u P) := by
  rw [eval₂_eq]
  refine WittVectorDegrees.AnalyticAtCondition.mprInProof fun a ha => ?_
  have hprodImpl : ∀ s : Finset σ, WittVectorDegrees.AnalyticAtCondition Φ (((∑ i ∈ s, a i : ℕ) : ℤ) * γ) m (∏ i ∈ s, u i ^ a i) := by
    classical
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using WittVectorDegrees.AnalyticAtCondition.ackMembership
    | insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.prod_insert hi]
      exact (((hu i).pow (a i)).mul ih).of_eqImpl (by push_cast; ring)
  have hc : WittVectorDegrees.AnalyticAtCondition Φ 0 m (WittVector.map f (P.coeff a)) := fun j _ => by
    rw [WittVector.map_coeff, zero_mul]
    exact hf _
  refine (hc.mul (hprodImpl a.support)).mono hm ?_
  rw [zero_add]
  have h : ∑ i ∈ a.support, a i ≤ e₀ := (le_totalDegree ha).trans hP
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast h) hγ

omit [Fact p.Prime] in
theorem finsuppIdentity_72 {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} (n : ℕ) (T : Finset ι)
    (a : ProjectiveVarietiesCondition dep) :
    Finsupp.weight (fun v => (depInProof_3 p n T v : ℤ)) a = (Finsupp.weight (depInProof_3 p n T) a : ℕ) := by
  simp [Finsupp.weight_apply, Finsupp.sum, Nat.cast_sum]

end DegSubSummableDegData

open DegSubSummableDegData ArakelovDegree ArithmeticAllDegreesFormCondition in
theorem depOut_2 : PrimeCharPCondition_111 := by
  intro p _ K _ _ ι _ _ dep d n e₀ Ξ N R hn powerSeriesCoeff_13 hR
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hm : Monotone (depInProof_4 p (fun _ : Fin d => n) K n Finset.univ).F := WittVectorDegrees.monotoneMvPolynomial _
  have h : ev K dep (valuationBoundDep p n K dep Ξ) R ∈
      (depInProof_4 p (fun _ : Fin d => n) K n Finset.univ).F ⌊e₀ * N * (p : ℝ) ^ n / p⌋ := by
    refine depMembership_7 _ hm (fun c => WittVectorDegrees.mvPolynomialMembership _ c)
        (g := fun l => e₀ * 1 * (p : ℤ) ^ (n - dep l))
      (fun l j _ => ?_) fun a ha => ?_
    · refine coeffMemPow (fun l => n - dep l)
        (fun l => eval₂ (WittVector.map C) (aevalIdentity p (fun _ : Fin d => n) K) (Ξ l)) l
        (mvPolynomialEval_10 hm (fun c => WittVectorDegrees.mvPolynomialMembership _ c) zero_le_one (fun i => ?_) (powerSeriesCoeff_13 l)) (le_refl j)
      simpa using depMembership_3 (p := p) (K := K) (dep := fun _ : Fin d => n) (n := n) Finset.univ i j
    · rw [Int.le_floor, le_div_iff₀ hp]
      simp only [mul_one, mul_assoc]
      rw [← Finset.mul_sum, Int.cast_mul, mul_assoc, sumEqFinsupp hn, Int.cast_natCast]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (depIffSupport.1 hR a ha)
          (by positivity))
        (Nat.cast_nonneg _)
  refine depIffSupport.2 fun a ha => ?_
  have h1 := WittVectorDegrees.mvPolynomialIffSupport.1 h a ha
  rw [finsuppIdentity_72, Int.le_floor, le_div_iff₀ hp, Int.cast_natCast, finsuppEqPow_3] at h1
  exact le_of_mul_le_mul_right h1 (by positivity)

end Arithmetic.AllDegreesForm.MvPolynomialEvalCondition_2.DepMapCoeffTheory

end

end

noncomputable section
namespace Arithmetic.AllDegreesForm.MvPolynomialEvalCondition_2.DepMapCoeffTheory
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials.ArithmeticAllDegreesFormCondition MvPolynomial WittVectorDegrees

namespace CardCarrier

section surjectiveEqCoeff
variable {p : ℕ} [Fact p.Prime] {S A : Type} [CommRing S] [CommRing A] {Φ : MulCompatibleAddSubgroups S} {m : ℕ}
  {σ : Type}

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

theorem mvPolynomialSubmodule (hm : Monotone Φ.F) {f : A →+* S} (hf : ∀ c : A, f c ∈ Φ.F 0)
    {u c : σ → WittVector p S}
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
    exact ((hP.mul (hu0 i)).of_eqImpl (add_zero γ)).add
        (((mvPolynomialEval_10 hf hc P).mul (hu i)).of_eqImpl (zero_add γ))
end surjectiveEqCoeff

theorem valuationBoundIdentity_42 {p : ℕ} [Fact p.Prime] {ι S S' : Type} [CommRing S] [CommRing S'] [CharP S p]
    [CharP S' p]
    (f : S →+* S') (k : ι → ℕ) (z : Pt p ι S) : Pt.valuationBound_3 k (Pt.map f z) =
        Pt.map f (Pt.valuationBound_3 k z) := by
  funext l
  ext j
  simp only [coeffIdentity_22, Pt.map, WittVector.map_coeff, map_pow]

theorem evalEqWittVector {p : ℕ} [Fact p.Prime] {K S : Type} [CommRing K] [CommRing S]
    (f : K →+* S) {d : ℕ}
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
      · have := depMembership_9 (p := p) (K := K) (dep := fun _ : Fin d => n)
            (n := n) Finset.univ y i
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
  rw [h2, neg_le_neg_iff, Int.add_one_le_iff, Int.floor_lt, div_lt_iff₀ hp, Int.cast_natCast,
      finsuppEqPow_3] at h1
  exact lt_of_mul_lt_mul_right h1 (by positivity)

end Arithmetic.AllDegreesForm.MvPolynomialEvalCondition_2.DepMapCoeffTheory

end

section

open MvPolynomial
noncomputable section
namespace Arithmetic.AllDegreesForm.MvPolynomialEvalCondition_2
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials ConstantTuple

theorem depSubfield_3 (h₁ : DepMapCoeffTheory.PrimeCharPCondition_89) (h₂ : DepMapCoeffTheory.PrimeCharPCondition_111) (h₃ : DepMapCoeffTheory.PrimeCharPCondition_90)
    {B : ℕ → ℕ → ℕ → ℕ}
    (normLePow : ∀ (d n M p : ℕ) [Fact p.Prime], B d n M < p →
        ∀ (N θ : ℝ) (Q : idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) fun _ : Fin d => n),
      0 < θ → N ≤ M * θ → Q ∈ submoduleDep p _ _ 1 N →
      (∀ ω : Fin d → ℤ, (∀ i, 0 ≤ ω i ∧ ω i ≤ B d n M) → Q ∈ submoduleDep_4 _ _ (wittVector_2 p _ ω) 1 θ) → Q = 0) :
    PrimeDepCondition_8 B := by
  intro d n M p _ hp ι _ _ dep Ξ e₀ T N θ θ' Q hn powerSeriesCoeff_13 hθ hN hQ hω z
  refine depEqZero_2.2 fun I _ => ?_
  have hdegImpl : D p (ResidueGeometry.PrimeFieldClosure p) I Q ∈ submoduleDep p dep (ResidueGeometry.PrimeFieldClosure p) 1 N := depIffSupport.2 fun a ha =>
    (depIffSupport.1 (depMembership I hQ) a ha).trans (sub_le_self _ (degreeNonneg (fun _ => zero_le_one) I))
  have hind : ∀ ω : Fin d → ℤ, (∀ i, 0 ≤ ω i ∧ ω i ≤ B d n M) →
      D p (ResidueGeometry.PrimeFieldClosure p) I Q ∈ submoduleDep_4 dep (ResidueGeometry.PrimeFieldClosure p)
        (Pt.valuationBound_3 (fun l => n - dep l) fun l => eval (wittVector_2 p (ResidueGeometry.PrimeFieldClosure p) ω) (Ξ l)) 1 θ :=
    fun ω h => depIffSupport_5.2 fun a ha => by
      have h1 := depIffSupport_5.1 (depMembership_14 I (hω ω h)) a ha
      have h2 : asIdealEqP p (valuationLtOne_2 T) a ≤ asIdealEqP p 1 a :=
          supportIdentitySumLeSumLe (fun l => by unfold valuationLtOne_2; split_ifs <;> simp) a
      linarith
  have h0 := normLePow d n M p hp _ θ _ hθ hN (h₂ p _ ι dep d n e₀ Ξ N _ hn powerSeriesCoeff_13 hdegImpl)
    fun ω h => h₃ p _ ι dep d n Ξ (wittVector_2 p (ResidueGeometry.PrimeFieldClosure p) ω) θ _ hn (hind ω h)
  rw [← h₁ p _ ι dep d n Ξ z _ hn, h0, map_zero]

end Arithmetic.AllDegreesForm.MvPolynomialEvalCondition_2

end

end

namespace Arithmetic.AllDegreesForm.MvPolynomialEvalCondition_2

open ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials in
theorem minGt_2 : PrimeDepCondition_8 fun d n M =>
    min (WittCoordinateVanishing.arithmeticExplicitInequalities d n M) (ConstantTuple.arithmeticConstantTuple_2 d n M) := by
  refine depSubfield_3 DepMapCoeffTheory.depSubfieldIdentity DepMapCoeffTheory.depOut_2 DepMapCoeffTheory.depOut fun d n M p _ => ?_
  rcases le_total (WittCoordinateVanishing.arithmeticExplicitInequalities d n M) (ConstantTuple.arithmeticConstantTuple_2 d n M) with h | h
  · rw [min_eq_left h]
    exact fun hp N θ Q hθ hN hQ => WittCoordinateVanishing.arithmeticInProof_132 d n M p hp _ θ Q hθ
      (depIffSupport.2 fun a ha => (depIffSupport.1 hQ a ha).trans hN)
  · rw [min_eq_right h]
    exact fun hp => ConstantTuple.qEqZero_4 d n M p hp _

end Arithmetic.AllDegreesForm.MvPolynomialEvalCondition_2
