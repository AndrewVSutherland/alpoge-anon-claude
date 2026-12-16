import P.NumberFieldAbc.HasseDerivatives.Tower
import P.AbcPolynomialMethod.WittCoordinatePolynomials.AvoidsCenters
import P.AbcPolynomialMethod.DerivativeIdealElimination.NumberFieldEqOne
import P.AbcPolynomialMethod.WittCoordinatePolynomials.PderivEqZero
import Q.WittVectorsAndTensors.WittAuxiliaryPolynomial.ArithmeticAction

section

noncomputable section
namespace Arithmetic.V.WittTaylorExpansion
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial Arithmetic.V.FinitePlaceCoreTheory
open Arithmetic.WittVectorMethod.Core (ModelInProof rowInProof)
open Arithmetic.WittVectorMethod.RationalPointInProof (MatrixCoeffCarrier BallEtaleSizedIteratesData)

def IsPointInProof {γ Φ B S : Type} {s : ℕ} [CommRing S] (𝓜 : ModelInProof γ s Φ B) (c : γ → S) (T : Fin s → S)
    (Θ : S) (v : Φ → S) :
    Prop := IsUnit (derivationInProof_2 c T 𝓜.dl) ∧ evalDerivation c T Θ 𝓜.W = 0 ∧ ∀ f, derivationInProof_2 c T 𝓜.dl * v f =
        evalDerivation c T Θ (𝓜.el f)

def PrimeMvPolynomialCondition : Prop := ∀ (p : ℕ) [Fact p.Prime] (S ν κ : Type) [CommRing S] [Fintype ν]
    [Fintype κ] [DecidableEq κ]
  (Φ : WittVectorDegrees.MulCompatibleAddSubgroups S) (m c t : ℕ) (N : ν → MvPolynomial (ν ⊕ κ) (WittVector p S)), Monotone Φ.F →
  (∀ i a, WittVectorDegrees.AnalyticAtCondition Φ c m ((N i).coeff a)) →
  (∀ i, ∀ a ∈ (N i).support, (∃ k, a (.inr k) ≠ 0) ∨ 2 ≤ ∑ l, a (.inl l)) →
    ∃ η : Pt p ν (idealMvPowerSeries S fun _ : κ => m + 1), ∀ i, ∀ j ≤ m,
      (η i).coeff j ∈ submoduleDep_3 p _ S 1 ((p : ℝ) ^ j / p ^ m) ∧
      (∀ J, ((η i).coeff j).coeff J ∈ Φ.F (2 * c * ∑ k, (mapDomainEqDegree p J k : ℤ))) ∧
      (η i - eval₂ (WittVector.map C) (Sum.elim η (aevalIdentity p _ S)) (N i)).coeff j ∈ submoduleDep_3 p _ S 1 t

def PolynomialMonicCondition_2 : Prop := ∀ (p : ℕ) [Fact p.Prime] (A : Type) [CommRing A] [CharP A p] (n : ℕ)
  (g : Polynomial (WittVector p A)) (θ : WittVector p A), 0 < n → rowInProof n (g.eval θ) 0 →
  IsUnit (((Polynomial.derivative g).eval θ).coeff 0) → ∃ θ', g.eval θ' = 0 ∧ rowInProof n θ' θ

def PrimeCharPCondition_8 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K ζ : Type) [Field K] [CharP K p] [Fintype ζ]
    (n k : ℕ)
  (R : MatrixCoeffCarrier K n ζ), 0 < n → R ∈ submoduleDep p _ K 1 k → ∃ R' : MatrixCoeffCarrier K n (Option ζ),
      R' ∈ submoduleDep_2 p _ K 1 (n * k : ℕ) ∧
    ∀ (S : Type) [CommRing S] [Algebra K S] (x : WittVector p S) (y : Pt p ζ S),
      ev K _ (fun o : Option ζ => o.elim 1 y * x) R' =
          (x.coeff 0 ^ p ^ (n - 1)) ^ (n * k) * ev K _ y R

def ArithmeticTaylorExpansionCondition : Prop := BallEtaleSizedIteratesData → PrimeCharPCondition_8

end Arithmetic.V.WittTaylorExpansion

end

end

section

noncomputable section
namespace Arithmetic.V.WittTaylorExpansion.ToAlgHomApplyCoeToAlgHomTheory
open ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial
open Arithmetic.WittVectorMethod.RationalPointInProof (MatrixCoeffCarrier)

section weights

def depInProof_2 (p : ℕ) {ι : Type} {dep : ι → ℕ} (v : elimInr dep) : ℤ := (p : ℤ) ^ v.1.2

theorem finsuppIdentity_19 {σ : Type} (γ : ℤ) (w : σ → ℤ) (a : σ →₀ ℕ) :
    Finsupp.weight (fun v => γ * w v) a = γ * Finsupp.weight w a := by
  simp only [Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum, nsmul_eq_mul]
  exact Finset.sum_congr rfl fun _ _ => by ring

variable {p : ℕ} [Fact p.Prime]

theorem finsuppNonneg {ι : Type} {dep : ι → ℕ} (a : ProjectiveVarietiesCondition dep) :
    0 ≤ Finsupp.weight (depInProof_2 p) a := by
  rw [Finsupp.weight_apply, Finsupp.sum]
  exact Finset.sum_nonneg fun v _ => by simp only [depInProof_2, nsmul_eq_mul]; positivity

theorem oneLeFinsupp {ι : Type} {dep : ι → ℕ} {a : ProjectiveVarietiesCondition dep} (ha : a ≠ 0) :
    1 ≤ Finsupp.weight (depInProof_2 p) a := by
  obtain ⟨v, hmem⟩ := Finsupp.support_nonempty_iff.2 ha
  have hvImpl := Finsupp.mem_support_iff.1 hmem
  rw [Finsupp.weight_apply, Finsupp.sum]
  have hnn : ∀ w ∈ a.support, 0 ≤ a w • depInProof_2 p w := fun w _ => by
    simp only [depInProof_2, nsmul_eq_mul]; positivity
  refine le_trans ?_ (Finset.single_le_sum hnn hmem)
  simp only [depInProof_2, nsmul_eq_mul]
  have h1 : (1 : ℤ) ≤ a v := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hvImpl
  have h2 : (1 : ℤ) ≤ (p : ℤ) ^ v.1.2 :=
      one_le_pow₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt.le)
  nlinarith

theorem powEqFinsupp {ι : Type} {n : ℕ} (hn : 0 < n) (a : ProjectiveVarietiesCondition fun _ : ι => n) :
    asIdealEqP p 1 a * (p : ℝ) ^ (n - 1) = (Finsupp.weight (depInProof_2 p) a : ℝ) := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have hpn : (p : ℝ) ^ n = p * p ^ (n - 1) := by rw [← pow_succ']; congr 1; omega
  induction a using Finsupp.induction_linear with
  | zero => simp [asIdealEqP]
  | add a b ha hb => rw [mLeAdd, add_mul, ha, hb, map_add, Int.cast_add]
  | single v k =>
    rw [asIdealEqP, Finsupp.weight_single, Finsupp.weight_single]
    simp only [Pi.one_apply, one_mul, natDegreeBound, depInProof_2, nsmul_eq_mul]
    push_cast
    rw [hpn, pow_succ]
    field_simp

theorem finsuppLePow {ι : Type} {n : ℕ} (hn : 0 < n) {a : ProjectiveVarietiesCondition fun _ : ι => n} {c : ℕ}
    (h : asIdealEqP p 1 a ≤ c) : Finsupp.weight (depInProof_2 p) a ≤ c * (p : ℤ) ^ (n - 1) := by
  have h1 := powEqFinsupp (p := p) hn a
  have hp : (0 : ℝ) ≤ (p : ℝ) ^ (n - 1) := by positivity
  have h2 : (Finsupp.weight (depInProof_2 p) a : ℝ) ≤ (c : ℝ) * (p : ℝ) ^ (n - 1) := by
    rw [← h1]; exact mul_le_mul_of_nonneg_right h hp
  exact_mod_cast h2

theorem cBound_3 {ι : Type} {n : ℕ} (hn : 0 < n) {a : ProjectiveVarietiesCondition fun _ : ι => n} {c : ℕ}
    (h : Finsupp.weight (depInProof_2 p) a ≤ c * (p : ℤ) ^ (n - 1)) : asIdealEqP p 1 a ≤ c := by
  have h1 := powEqFinsupp (p := p) hn a
  have hp : (0 : ℝ) < (p : ℝ) ^ (n - 1) := by have := (Fact.out : p.Prime).pos; positivity
  have h2 : (Finsupp.weight (depInProof_2 p) a : ℝ) ≤ (c : ℝ) * (p : ℝ) ^ (n - 1) := by
    exact_mod_cast h
  rw [← h1] at h2
  exact le_of_mul_le_mul_right h2 hp

theorem fMemSubmoduleDep {K : Type} [Field K] {ι : Type} {n : ℕ} (hn : 0 < n)
    {f : MatrixCoeffCarrier K n ι} {x : ℤ}
    {c : ℕ} (hf : f ∈ (WittVectorDegrees.mvPolynomialInProof_14 K (depInProof_2 p)).F x) (hx : x ≤ c * (p : ℤ) ^ (n - 1)) :
    f ∈ submoduleDep p _ K 1 c :=
  depIffSupport.2 fun a ha => cBound_3 hn ((WittVectorDegrees.mvPolynomialIffSupport.1 hf a ha).trans hx)

end weights

section mvPolynomialInProof_29
variable {σ τ : Type} (K : Type) [CommRing K] (wz : τ → ℤ) (ws : σ → ℤ)

def mvPolynomialInProof_29 : WittVectorDegrees.MulCompatibleAddSubgroups (MvPolynomial σ (MvPolynomial τ K)) where
  F x :=
    { carrier := {f | ∀ b, f.coeff b ∈ (WittVectorDegrees.mvPolynomialInProof_14 K wz).F (x - Finsupp.weight ws b)}
      zero_mem' := by
        intro b
        have h0 : (0 : MvPolynomial σ (MvPolynomial τ K)).coeff b = 0 := rfl
        rw [h0]
        exact zero_mem _
      add_mem' := by
        intro f g hf hg b
        rw [MvPolynomial.coeff_add]
        exact add_mem (hf b) (hg b)
      neg_mem' := by
        intro f hf b
        rw [coeff_neg]
        exact neg_mem (hf b) }
  one := by
    intro b
    classical
    rw [coeff_one]
    split_ifs with h
    · rw [← h, map_zero, sub_zero]
      exact (WittVectorDegrees.mvPolynomialInProof_14 K wz).one
    · exact zero_mem _
  mul := by
    intro x y f g hf hg b
    classical
    rw [coeff_mul]
    refine sum_mem fun c hc => ?_
    have e : x + y - Finsupp.weight ws b =
        (x - Finsupp.weight ws c.1) + (y - Finsupp.weight ws c.2) := by
      have hb : c.1 + c.2 = b := Finset.HasAntidiagonal.mem_antidiagonal.1 hc
      rw [← hb, map_add]
      ring
    rw [e]
    exact (WittVectorDegrees.mvPolynomialInProof_14 K wz).mul (hf c.1) (hg c.2)

variable {K wz ws}

theorem monotoneMvPolynomial_2 : Monotone (mvPolynomialInProof_29 K wz ws).F := by
  intro x y hxy f hf b
  exact WittVectorDegrees.monotoneMvPolynomial wz (sub_le_sub_right hxy _) (hf b)

theorem mvPolynomialMembership_4 {x : ℤ} {a : MvPolynomial τ K} (ha : a ∈ (WittVectorDegrees.mvPolynomialInProof_14 K wz).F x) :
    (C a : MvPolynomial σ (MvPolynomial τ K)) ∈ (mvPolynomialInProof_29 K wz ws).F x := by
  intro b
  classical
  rw [coeff_C]
  split_ifs with h
  · rw [← h, map_zero, sub_zero]
    exact ha
  · exact zero_mem _

theorem mvPolynomialMembership_3 (v : σ) : (X v : MvPolynomial σ (MvPolynomial τ K)) ∈ (mvPolynomialInProof_29 K wz ws).F
    (ws v) := by
  intro b
  classical
  rw [coeff_X']
  split_ifs with h
  · rw [← h, Finsupp.weight_single, one_smul, sub_self]
    exact (WittVectorDegrees.mvPolynomialInProof_14 K wz).one
  · exact zero_mem _

end mvPolynomialInProof_29

section taylor
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

theorem depIdentity_5 {ι σ : Type} {dep : ι → ℕ} {B : Type} [CommRing B] [Algebra K B] (x : Pt p ι B)
    (R : idealMvPowerSeries K dep) : ev K dep (Pt.map (C : B →+* MvPolynomial σ B) x) R = C (ev K dep x R) := by
  have h := subfieldIdentity (IsScalarTower.toAlgHom K B (MvPolynomial σ B)) x R
  rw [IsScalarTower.coe_toAlgHom, algebraMap_eq, IsScalarTower.toAlgHom_apply, algebraMap_eq] at h
  exact h.symm

theorem depEqMonomial {ι : Type} {dep : ι → ℕ} {B : Type} [CommRing B] [Algebra K B]
    (I : ProjectiveVarietiesCondition dep) :
    ev K dep (aevalIdentity p dep B) (monomial I (1 : K)) = monomial I 1 := by
  have h := depEqQ (p := p) (K := B) (dep := dep) (monomial I (1 : B))
  simp only [ev, aeval_monomial, map_one, one_mul] at h ⊢
  exact h

theorem depIdentity_17 {ι : Type} {dep : ι → ℕ} {B : Type} [CommRing B] [Algebra K B]
    (x : Pt p ι B)
    (R : idealMvPowerSeries K dep) (I : ProjectiveVarietiesCondition dep) :
    (ev K dep (Pt.map (C : B →+* idealMvPowerSeries B dep) x + aevalIdentity p dep B) R).coeff I = ev K dep x (D p K I R) := by
  classical
  rw [aevalIdentity_10 (Pt.map C x) (aevalIdentity p dep B) R (s := insert I (isRelPrimeBind p dep K R).support)
      (Finset.subset_insert _ _),
    coeff_sum, Finset.sum_eq_single I]
  · rw [depIdentity_5, depEqMonomial, coeff_C_mul, coeff_monomial, if_pos rfl, mul_one]
  · intro J _ hJImpl
    rw [depIdentity_5, depEqMonomial, coeff_C_mul, coeff_monomial, if_neg hJImpl, mul_zero]
  · intro h
    exact absurd (Finset.mem_insert_self _ _) h

theorem univGt {ι : Type} {dep : ι → ℕ} {R : Type} [CommRing R] (Φ : WittVectorDegrees.MulCompatibleAddSubgroups (idealMvPowerSeries R dep))
    {γ : ℤ} (l : ι)
    (m : ℕ) (h : ∀ v : elimInr dep, v.1.1 = l → X v ∈ Φ.F (γ * (p : ℤ) ^ v.1.2)) :
    WittVectorDegrees.AnalyticAtCondition Φ γ m (aevalIdentity p dep R l) := by
  intro j _
  by_cases hj : j < dep l
  · have hc : (aevalIdentity p dep R l).coeff j = X ⟨(l, j), hj⟩ := by simp [aevalIdentity, hj]
    rw [hc]
    exact h ⟨(l, j), hj⟩ rfl
  · have hc : (aevalIdentity p dep R l).coeff j = 0 := by simp [aevalIdentity, hj]
    rw [hc]
    exact zero_mem _

theorem depMemFinsupp {ι S : Type} {n : ℕ} [CommRing S] [Algebra K S] (Φ : WittVectorDegrees.MulCompatibleAddSubgroups S)
    (hm : Monotone Φ.F)
    (hK : ∀ c : K, algebraMap K S c ∈ Φ.F 0) {z : Pt p ι S} {γ : ℤ}
    (hz : ∀ l, WittVectorDegrees.AnalyticAtCondition Φ γ (n - 1) (z l))
    (a : ProjectiveVarietiesCondition fun _ : ι => n) :
    ev K _ z (monomial a (1 : K)) ∈ Φ.F (γ * Finsupp.weight (depInProof_2 p) a) := by
  unfold ev
  refine Φ.mvPolynomialLeSupport hm hK (fun v => γ * depInProof_2 p v) _ _ _
    (fun v _ => hz v.1.1 v.1.2 (Nat.le_sub_one_of_lt v.2)) ?_
  intro b hb
  rw [Finset.mem_singleton.1 (support_monomial_subset hb), finsuppIdentity_19]

end taylor

end Arithmetic.V.WittTaylorExpansion.ToAlgHomApplyCoeToAlgHomTheory

end

end

section

noncomputable section
namespace Arithmetic.V.WittTaylorExpansion
namespace PolynomialMonicCondition_2

open Arithmetic.WittVectorMethod.Core (rowInProof)

variable {p : ℕ} [Fact p.Prime] {A : Type} [CommRing A]

theorem addIffWittVector {n : ℕ} {a b : WittVector p A} :
    rowInProof n a b ↔ WittVector.truncate n a = WittVector.truncate n b := by
  constructor
  · intro h
    exact TruncatedWittVector.ext fun i => by
      rw [WittVector.coeff_truncate, WittVector.coeff_truncate]; exact h i i.isLt
  · intro h i hi
    have := congrArg (fun x => TruncatedWittVector.coeff ⟨i, hi⟩ x) h
    simpa only [WittVector.coeff_truncate] using this

theorem evalInProof_17 (f : Polynomial (WittVector p A)) {m : ℕ} {a b : WittVector p A} (h : rowInProof m a b) :
    rowInProof m (f.eval a) (f.eval b) := by
  rw [addIffWittVector] at h ⊢
  rw [← Polynomial.eval₂_hom, ← Polynomial.eval₂_hom, h]

theorem wittVectorIdentity_16 (j : ℕ) (u w : WittVector p A) :
    (⇑(WittVector.verschiebung (p := p) (R := A)))^[j] (u + w) =
      (⇑(WittVector.verschiebung (p := p) (R := A)))^[j] u +
        (⇑(WittVector.verschiebung (p := p) (R := A)))^[j] w := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_succ_apply',
        ih, map_add]

theorem wittVectorEqCoeff_14 [CharP A p] (j : ℕ) (d : WittVector p A) :
    ((⇑(WittVector.frobenius (p := p) (R := A)))^[j] d).coeff 0 = d.coeff 0 ^ p ^ j := by
  induction j with
  | zero => simp
  | succ j ih => rw [Function.iterate_succ_apply', WittVector.coeff_frobenius_charP, ih, ← pow_mul,
                   pow_succ]

theorem existsWittVectorEval (g : Polynomial (WittVector p A)) (j : ℕ)
    (θ t : WittVector p A)
    (h0 : ∀ i < j, (g.eval θ).coeff i = 0) : ∃ k : WittVector p A,
    g.eval (θ + (⇑(WittVector.verschiebung (p := p) (R := A)))^[j] t) =
      (⇑(WittVector.verschiebung (p := p) (R := A)))^[j] ((g.eval θ).shift j +
        t * (⇑(WittVector.frobenius (p := p) (R := A)))^[j] ((Polynomial.derivative g).eval θ) +
        t * (⇑(WittVector.frobenius (p := p) (R := A)))^[j]
          ((⇑(WittVector.verschiebung (p := p) (R := A)))^[j] t) *
          (⇑(WittVector.frobenius (p := p) (R := A)))^[j] k) := by
  obtain ⟨k, hk⟩ := Polynomial.binomExpansion g θ
      ((⇑(WittVector.verschiebung (p := p) (R := A)))^[j] t)
  refine ⟨k, ?_⟩
  rw [hk, wittVectorIdentity_16, wittVectorIdentity_16,
      ← WittVector.eq_iterate_verschiebung h0,
    ← WittVector.iterate_verschiebung_mul_left, ← WittVector.iterate_verschiebung_mul_left,
    ← WittVector.iterate_verschiebung_mul_left]
  ring

def polynomialIdentity_2 (g : Polynomial (WittVector p A)) (j : ℕ) (θ : WittVector p A) : WittVector p A :=
  θ + (⇑(WittVector.verschiebung (p := p) (R := A)))^[j] (WittVector.teichmuller p
    (-(g.eval θ).coeff j * Ring.inverse (((Polynomial.derivative g).eval θ).coeff 0) ^ p ^ j))

theorem evalPolynomialIdentity [CharP A p] (g : Polynomial (WittVector p A)) {j : ℕ} (hj : 0 < j)
    {θ : WittVector p A}
    (h0 : rowInProof j (g.eval θ) 0) (hu : IsUnit (((Polynomial.derivative g).eval θ).coeff 0)) :
    rowInProof (j + 1) (g.eval (polynomialIdentity_2 g j θ)) 0 ∧ rowInProof j (polynomialIdentity_2 g j θ) θ := by
  have h0Impl : ∀ i < j, (g.eval θ).coeff i = 0 := fun i hi => (h0 i hi).trans (by simp)
  obtain ⟨k, hk⟩ := existsWittVectorEval g j θ (WittVector.teichmuller p
    (-(g.eval θ).coeff j * Ring.inverse (((Polynomial.derivative g).eval θ).coeff 0) ^ p ^ j)) h0Impl
  refine ⟨fun i hi => ?_, ?_⟩
  · rw [polynomialIdentity_2, hk, WittVector.zero_coeff]
    rcases Nat.lt_or_ge i j with hij | hij
    · exact WittVector.iterate_verschiebung_coeff_eq_zero _ hij
    · obtain rfl : i = j := by omega
      have hc := WittVector.iterate_verschiebung_coeff (p := p) (R := A) ((g.eval θ).shift i +
        WittVector.teichmuller p (-(g.eval θ).coeff i *
          Ring.inverse (((Polynomial.derivative g).eval θ).coeff 0) ^ p ^ i) *
          (⇑(WittVector.frobenius (p := p) (R := A)))^[i] ((Polynomial.derivative g).eval θ) +
        WittVector.teichmuller p (-(g.eval θ).coeff i *
          Ring.inverse (((Polynomial.derivative g).eval θ).coeff 0) ^ p ^ i) *
          (⇑(WittVector.frobenius (p := p) (R := A)))^[i]
            ((⇑(WittVector.verschiebung (p := p) (R := A)))^[i] (WittVector.teichmuller p
              (-(g.eval θ).coeff i * Ring.inverse
                  (((Polynomial.derivative g).eval θ).coeff 0) ^ p ^ i))) *
          (⇑(WittVector.frobenius (p := p) (R := A)))^[i] k) i 0
      rw [zero_add] at hc
      rw [hc, WittVector.add_coeff_zero, WittVector.add_coeff_zero, WittVector.mul_coeff_zero,
        WittVector.mul_coeff_zero, WittVector.mul_coeff_zero, WittVector.shift_coeff, add_zero,
        WittVector.teichmuller_coeff_zero, wittVectorEqCoeff_14,
            wittVectorEqCoeff_14,
        WittVector.iterate_verschiebung_coeff_eq_zero _ hj,
            zero_pow (pow_ne_zero _ (Fact.out : p.Prime).ne_zero),
        mul_zero, zero_mul, add_zero, mul_assoc, ← mul_pow, Ring.inverse_mul_cancel _ hu, one_pow]
      ring
  · have hz : rowInProof j ((⇑(WittVector.verschiebung (p := p) (R := A)))^[j] (WittVector.teichmuller p
        (-(g.eval θ).coeff j * Ring.inverse
            (((Polynomial.derivative g).eval θ).coeff 0) ^ p ^ j))) 0 :=
      fun i hi => by rw [WittVector.iterate_verschiebung_coeff_eq_zero _ hi, WittVector.zero_coeff]
    rw [addIffWittVector] at hz ⊢
    rw [polynomialIdentity_2, map_add, hz, map_zero, add_zero]

def isHomogeneousEqMatrix (g : Polynomial (WittVector p A)) (n : ℕ) (θ : WittVector p A) : ℕ → WittVector p A
  | 0 => θ
  | k + 1 => polynomialIdentity_2 g (n + k) (isHomogeneousEqMatrix g n θ k)

theorem evalEqPolynomial_2 [CharP A p] (g : Polynomial (WittVector p A)) {n : ℕ} (hn : 0 < n)
    {θ : WittVector p A}
    (h0 : rowInProof n (g.eval θ) 0) (hu : IsUnit (((Polynomial.derivative g).eval θ).coeff 0)) (k : ℕ) :
    rowInProof (n + k) (g.eval (isHomogeneousEqMatrix g n θ k)) 0 ∧ rowInProof n (isHomogeneousEqMatrix g n θ k) θ ∧
      ((Polynomial.derivative g).eval (isHomogeneousEqMatrix g n θ k)).coeff 0 =
          ((Polynomial.derivative g).eval θ).coeff 0 := by
  induction k with
  | zero => exact ⟨h0, fun _ _ => rfl, rfl⟩
  | succ k ih =>
    obtain ⟨ih1, ih2, ih3⟩ := ih
    obtain ⟨s1, s2⟩ := evalPolynomialIdentity g (j := n + k) (by omega) ih1 (ih3 ▸ hu)
    refine ⟨by rw [← add_assoc]; exact s1, fun i hi => (s2 i (by omega)).trans (ih2 i hi), ?_⟩
    rw [← ih3]
    exact evalInProof_17 (Polynomial.derivative g) (fun i hi => s2 i (by omega)) 0 Nat.one_pos

theorem leInductionBase [CharP A p] (g : Polynomial (WittVector p A)) {n : ℕ} (hn : 0 < n)
    {θ : WittVector p A}
    (h0 : rowInProof n (g.eval θ) 0) (hu : IsUnit (((Polynomial.derivative g).eval θ).coeff 0)) {k l : ℕ}
    (existsDenCast : k ≤ l) : rowInProof (n + k) (isHomogeneousEqMatrix g n θ l) (isHomogeneousEqMatrix g n θ k) := by
  induction l, existsDenCast using Nat.le_induction with
  | base => exact fun _ _ => rfl
  | succ l existsDenCast ih =>
    have s := (evalPolynomialIdentity g (j := n + l) (by omega) (evalEqPolynomial_2 g hn h0 hu l).1
      ((evalEqPolynomial_2 g hn h0 hu l).2.2 ▸ hu)).2
    exact fun i hi => (s i (by omega)).trans (ih i hi)

theorem natDegreeInProof : Arithmetic.V.WittTaylorExpansion.PolynomialMonicCondition_2 := by
  intro p _ A _ _ n g θ hn h0 hu
  refine ⟨WittVector.mk p fun i => (isHomogeneousEqMatrix g n θ (i + 1)).coeff i, ?_, fun i hi => ?_⟩
  · have hθ : ∀ m, rowInProof (m + 1) (WittVector.mk p fun i => (isHomogeneousEqMatrix g n θ (i + 1)).coeff i)
        (isHomogeneousEqMatrix g n θ (m + 1)) :=
      fun m i hi => ((leInductionBase g hn h0 hu (k := i + 1) (l := m + 1) (by omega)) i
          (by omega)).symm
    refine WittVector.ext fun i => ?_
    rw [evalInProof_17 g (hθ i) i (Nat.lt_succ_self i), (evalEqPolynomial_2 g hn h0 hu (i + 1)).1 i (by omega)]
  · exact (evalEqPolynomial_2 g hn h0 hu (i + 1)).2.1 i hi

end PolynomialMonicCondition_2
end Arithmetic.V.WittTaylorExpansion

end

end

section

noncomputable section
namespace Arithmetic.V.WittTaylorExpansion
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial
open Arithmetic.WittVectorMethod.RationalPointInProof (MatrixCoeffCarrier BallEtaleSizedIteratesData AvoidsCenters)

theorem aevalIdentity_54 : ArithmeticTaylorExpansionCondition := by
  intro hGGIndepHspanHsize p _ K ζ _ _ _ n k R hn hR
  obtain ⟨R', hdegImpl, -, logHeightLeFinrank⟩ := (hGGIndepHspanHsize p K n).2.2.2.2 k R hn hR
  refine ⟨R', hdegImpl, ?_⟩
  let u : Pt p (Option ζ) (MatrixCoeffCarrier K n (Option ζ)) := aevalIdentity p (fun _ : Option ζ => n) K
  let Y : Pt p ζ (MatrixCoeffCarrier K n (Option ζ)) := fun w => u (some w)
  let x' : Pt p (Option ζ) (MatrixCoeffCarrier K n (Option ζ)) := fun o => o.elim 1 Y * u none
  have hxn : x' none = u none := one_mul _
  have hu0 : (u none).coeff 0 = X (⟨(none, 0), hn⟩ : elimInr fun _ : Option ζ => n) := by
    simp [u, aevalIdentity, WittVector.coeff_mk, hn]
    rfl
  have key : ev K _ x' R' = ((u none).coeff 0 ^ p ^ (n - 1)) ^ (n * k) * ev K _ Y R := by
    letI : Algebra K (FractionRing (MatrixCoeffCarrier K n (Option ζ))) :=
      ((algebraMap (MatrixCoeffCarrier K n (Option ζ)) (FractionRing (MatrixCoeffCarrier K n (Option ζ)))).comp
        (algebraMap K (MatrixCoeffCarrier K n (Option ζ)))).toAlgebra
    let φ : MatrixCoeffCarrier K n (Option ζ) →ₐ[K] FractionRing (MatrixCoeffCarrier K n (Option ζ)) :=
      { algebraMap (MatrixCoeffCarrier K n (Option ζ)) (FractionRing (MatrixCoeffCarrier K n (Option ζ))) with commutes' :=
          fun _ => rfl }
    have hφ : Function.Injective φ := fun a b h =>
      IsFractionRing.injective (MatrixCoeffCarrier K n (Option ζ)) (FractionRing (MatrixCoeffCarrier K n (Option ζ))) h
    have e0 :
        (Pt.map (φ : MatrixCoeffCarrier K n (Option ζ) →+* FractionRing (MatrixCoeffCarrier K n (Option ζ))) x' none).coeff 0 =
          φ ((u none).coeff 0) := by
      show (WittVector.map (φ : MatrixCoeffCarrier K n (Option ζ) →+* FractionRing (MatrixCoeffCarrier K n (Option ζ)))
          (x' none)).coeff 0 = _
      rw [WittVector.map_coeff, hxn]
      rfl
    have h0 : (Pt.map (φ : MatrixCoeffCarrier K n (Option ζ) →+* FractionRing (MatrixCoeffCarrier K n (Option ζ))) x' none).coeff
        0 ≠ 0 := by
      rw [e0, hu0]
      exact fun h => X_ne_zero _ (hφ (h.trans (map_zero φ).symm))
    have hx : ∀ w, Pt.map (φ : MatrixCoeffCarrier K n (Option ζ) →+* FractionRing (MatrixCoeffCarrier K n (Option ζ))) x'
        (some w) =
        Pt.map (φ : MatrixCoeffCarrier K n (Option ζ) →+* FractionRing (MatrixCoeffCarrier K n (Option ζ))) x' none *
          Pt.map (φ : MatrixCoeffCarrier K n (Option ζ) →+* FractionRing (MatrixCoeffCarrier K n (Option ζ))) Y w := by
      intro w
      show WittVector.map (φ : MatrixCoeffCarrier K n (Option ζ) →+* FractionRing (MatrixCoeffCarrier K n (Option ζ)))
          (Y w * u none) =
        WittVector.map (φ : MatrixCoeffCarrier K n (Option ζ) →+* FractionRing (MatrixCoeffCarrier K n (Option ζ))) (x' none) *
          WittVector.map (φ : MatrixCoeffCarrier K n (Option ζ) →+* FractionRing (MatrixCoeffCarrier K n (Option ζ))) (Y w)
      rw [hxn, map_mul, mul_comm]
    apply hφ
    rw [subfieldIdentity, logHeightLeFinrank _ _ _ h0 hx, e0, map_mul, map_pow, map_pow, subfieldIdentity]
  intro S _ _ x y
  let z : Pt p (Option ζ) S := fun o => o.elim x y
  let ψ := ev K (fun _ : Option ζ => n) z
  have hu : ∀ o, WittVector.truncate n (WittVector.map (ψ : MatrixCoeffCarrier K n (Option ζ) →+* S) (u o)) =
      WittVector.truncate n (z o) :=
    fun o => by exact wittVectorIdentity_2 (K := K) (S := S) (dep := fun _ : Option ζ => n) z o
  have h1 := congrArg ψ key
  rw [subfieldIdentity, map_mul, map_pow, map_pow, subfieldIdentity] at h1
  have e1 : ev K _ (Pt.map (ψ : MatrixCoeffCarrier K n (Option ζ) →+* S) x') R' =
      ev K _ (fun o : Option ζ => o.elim 1 y * x) R' := by
    refine congrArg (fun f : MatrixCoeffCarrier K n (Option ζ) →ₐ[K] S => f R') (evalIdentity_5 fun o => ?_)
    cases o with
    | none =>
      show WittVector.truncate n (WittVector.map (ψ : MatrixCoeffCarrier K n (Option ζ) →+* S) (x' none)) =
        WittVector.truncate n (1 * x)
      rw [hxn, one_mul]
      exact hu none
    | some w =>
      show WittVector.truncate n (WittVector.map (ψ : MatrixCoeffCarrier K n (Option ζ) →+* S)
          (u (some w) * u none)) =
        WittVector.truncate n (y w * x)
      rw [map_mul, map_mul, map_mul, hu (some w), hu none]
      rfl
  have e2 : ev K _ (Pt.map (ψ : MatrixCoeffCarrier K n (Option ζ) →+* S) Y) R = ev K _ y R :=
    congrArg (fun f : MatrixCoeffCarrier K n ζ →ₐ[K] S => f R) (evalIdentity_5 fun w => hu (some w))
  have e3Impl : ψ ((u none).coeff 0) = x.coeff 0 := by
    rw [hu0]
    exact depEqCoeff z _
  rw [e1, e2, e3Impl] at h1
  exact h1

end Arithmetic.V.WittTaylorExpansion

end

end
