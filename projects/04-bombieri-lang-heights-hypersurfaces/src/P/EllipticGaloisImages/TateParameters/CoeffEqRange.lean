module
public import P.EllipticGaloisImages.TateParameters.PowerSeries
public import P.EllipticGaloisImages.FrickeFunctions.PrimeZModCondition
public import P.EllipticGaloisImages.TorsionQExpansions.PowerSeries2
import P.EllipticGaloisImages.TorsionQExpansions.PowerSeriesPeriodic
import P.EllipticGaloisImages.TorsionQExpansions.Isomorphic

@[expose] public section

namespace Corollaries

open UpperHalfPlane

section SymmCompCompSymmTheory

variable {ι R : Type} [Fintype ι] [DecidableEq ι] [CommRing R]

omit [DecidableEq ι] in
private lemma mvPolynomialIdentity_191 {S : Type} [CommRing S] (φ : R →+* S)
    (E : Finset (Equiv.Perm ι)) (y : ι → R) :
    MvPolynomial.map φ (mvPolynomialInProof_178 E y) = mvPolynomialInProof_178 E (φ ∘ y) := by
  simp [mvPolynomialInProof_178, map_prod, map_sub, map_sum, map_mul]

private lemma insertEqMvPolynomial {E : Finset (Equiv.Perm ι)} {e : Equiv.Perm ι} (he : e ∉ E)
    (y : ι → R) : mvPolynomialInProof_178 (insert e E) y =
      (MvPolynomial.X none - ∑ a, MvPolynomial.X (some a) * MvPolynomial.C (y (e a))) *
        mvPolynomialInProof_178 E y := by
  unfold mvPolynomialInProof_178
  rw [Finset.prod_insert he]

private lemma mvPolynomialEqSupport_8 (y : ι → R) (e : Equiv.Perm ι)
    (Q : MvPolynomial (Option ι) R) (m : Option ι →₀ ℕ) :
    ((MvPolynomial.X none - ∑ a, MvPolynomial.X (some a) * MvPolynomial.C (y (e a))) * Q).coeff m =
      (if none ∈ m.support then Q.coeff (m - Finsupp.single none 1) else 0) -
        ∑ a, y (e a) * (if some a ∈ m.support then Q.coeff (m - Finsupp.single (some a) 1)
          else 0) := by
  rw [sub_mul, MvPolynomial.coeff_sub, MvPolynomial.coeff_X_mul', Finset.sum_mul,
    MvPolynomial.coeff_sum]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [mul_comm (MvPolynomial.X _) (MvPolynomial.C _), mul_assoc, MvPolynomial.coeff_C_mul,
    MvPolynomial.coeff_X_mul']

private lemma coeffEqZero_47 (E : Finset (Equiv.Perm ι)) (y : ι → R)
    (m : Option ι →₀ ℕ) (hm : E.card < m none) : (mvPolynomialInProof_178 E y).coeff m = 0 := by
  induction E using Finset.induction_on generalizing m with
  | empty =>
    have hm0 : m ≠ 0 := fun h => by simp [h] at hm
    simp [mvPolynomialInProof_178, MvPolynomial.coeff_one, Ne.symm hm0]
  | insert e s he ih =>
    rw [Finset.card_insert_of_notMem he] at hm
    rw [insertEqMvPolynomial he, mvPolynomialEqSupport_8]
    have h1 : (if none ∈ m.support then (mvPolynomialInProof_178 s y).coeff (m - Finsupp.single none 1)
        else 0) = 0 := by
      split_ifs
      · exact ih _ (by simp; omega)
      · rfl
    rw [h1, zero_sub, neg_eq_zero]
    refine Finset.sum_eq_zero fun a _ => ?_
    split_ifs
    · rw [ih _ (by simp; omega), mul_zero]
    · rw [mul_zero]

private lemma coeffEqCard (E : Finset (Equiv.Perm ι)) (t : R) (y : ι → R)
    (m : Option ι →₀ ℕ) :
    (mvPolynomialInProof_178 E fun i => t * y i).coeff m =
      t ^ (E.card - m none) * (mvPolynomialInProof_178 E y).coeff m := by
  induction E using Finset.induction_on generalizing m with
  | empty => simp [mvPolynomialInProof_178]
  | insert e s he ih =>
    rw [Finset.card_insert_of_notMem he]
    have hL := mvPolynomialEqSupport_8 (fun i => t * y i) e (mvPolynomialInProof_178 s fun i => t * y i) m
    rw [insertEqMvPolynomial he, insertEqMvPolynomial he, hL, mvPolynomialEqSupport_8]
    have hA : (if none ∈ m.support then
          (mvPolynomialInProof_178 s fun i => t * y i).coeff (m - Finsupp.single none 1) else 0) =
        t ^ (s.card + 1 - m none) * (if none ∈ m.support then
          (mvPolynomialInProof_178 s y).coeff (m - Finsupp.single none 1) else 0) := by
      split_ifs with h
      · rw [ih]
        have hn : m none ≠ 0 := Finsupp.mem_support_iff.1 h
        have hδ : (m - Finsupp.single none 1 : Option ι →₀ ℕ) none = m none - 1 := by simp
        rw [hδ]
        by_cases hle : m none - 1 ≤ s.card
        · rw [show s.card - (m none - 1) = s.card + 1 - m none by omega]
        · rw [coeffEqZero_47 s y _ (by rw [hδ]; omega), mul_zero, mul_zero]
      · rw [mul_zero]
    have hB : ∀ a, t * y (e a) * (if some a ∈ m.support then
          (mvPolynomialInProof_178 s fun i => t * y i).coeff (m - Finsupp.single (some a) 1) else 0) =
        t ^ (s.card + 1 - m none) * (y (e a) * (if some a ∈ m.support then
          (mvPolynomialInProof_178 s y).coeff (m - Finsupp.single (some a) 1) else 0)) := by
      intro a
      split_ifs
      · rw [ih]
        have hδ : (m - Finsupp.single (some a) 1 : Option ι →₀ ℕ) none = m none := by simp
        rw [hδ]
        by_cases hle : m none ≤ s.card
        · rw [show s.card + 1 - m none = s.card - m none + 1 by omega, pow_succ]
          ring
        · rw [coeffEqZero_47 s y _ (by rw [hδ]; omega)]
          ring
      · ring
    rw [hA, Finset.sum_congr rfl fun a _ => hB a, ← Finset.mul_sum, ← mul_sub]

end SymmCompCompSymmTheory

section Series

private lemma sumGt_32 {p A : ℕ} {α : Type} (s : Finset α) {f : α → ℍ → ℂ}
    {φ : α → PowerSeries ℂ} (h : ∀ i ∈ s, HasSumPowerSeriesCondition p A (f i) (φ i)) :
    HasSumPowerSeriesCondition p A (fun τ => ∑ i ∈ s, f i τ) (∑ i ∈ s, φ i) := by
  intro τ
  simp only [map_sum, Finset.sum_mul, Finset.mul_sum]
  exact hasSum_sum fun i hi => h i hi τ

private lemma powZeroMulOneGt (p : ℕ) : HasSumPowerSeriesCondition p 0 (fun _ => 1) 1 := by
  intro τ
  simp only [pow_zero, mul_one, PowerSeries.coeff_one]
  convert hasSum_ite_eq 0 (1 : ℂ) using 1
  funext n
  split_ifs <;> simp_all

private lemma HasSumPowerSeriesCondition.fEqG_23 {p : ℕ} {f g : ℍ → ℂ} {φ : PowerSeries ℂ}
    (hf : HasSumPowerSeriesCondition p 0 f φ) (hg : HasSumPowerSeriesCondition p 0 g φ) : f = g := by
  funext τ
  have h1 := hf τ
  have h2 := hg τ
  simp only [pow_zero, one_mul] at h1 h2
  exact h1.unique h2

private def subringPowerSeries (p : ℕ) (hp : 0 < p) : Subring (PowerSeries ℂ) where
  carrier := {φ | ∃ f : ℍ → ℂ, HasSumPowerSeriesCondition p 0 f φ}
  mul_mem' := by
    rintro φ ψ ⟨f, hf⟩ ⟨g, hg⟩
    exact ⟨_, hf.mul hp hg⟩
  one_mem' := ⟨_, powZeroMulOneGt p⟩
  add_mem' := by
    rintro φ ψ ⟨f, hf⟩ ⟨g, hg⟩
    exact ⟨_, hf.add hg⟩
  zero_mem' := ⟨fun _ => 0, fun τ => by simp⟩
  neg_mem' := by
    rintro φ ⟨f, hf⟩
    have e : PowerSeries.C (-1 : ℂ) * φ = -φ := by simp
    exact ⟨_, e ▸ hf.algebraMapInProof_6 (-1)⟩

private lemma iffIff_7 {p : ℕ} {hp : 0 < p} {φ : PowerSeries ℂ} :
    φ ∈ subringPowerSeries p hp ↔ ∃ f : ℍ → ℂ, HasSumPowerSeriesCondition p 0 f φ := Iff.rfl

private noncomputable def iffIff_8 {p : ℕ} {hp : 0 < p} (φ : subringPowerSeries p hp) : ℍ → ℂ :=
  (iffIff_7.1 φ.2).choose

private lemma iffIff_10 {p : ℕ} {hp : 0 < p} (φ : subringPowerSeries p hp) : HasSumPowerSeriesCondition p 0 (iffIff_8 φ) φ :=
  (iffIff_7.1 φ.2).choose_spec

private noncomputable def toFunIffIff (p : ℕ) (hp : 0 < p) : subringPowerSeries p hp →+* (ℍ → ℂ) where
  toFun := iffIff_8
  map_one' := (iffIff_10 1).fEqG_23 (powZeroMulOneGt p)
  map_mul' φ ψ := (iffIff_10 (φ * ψ)).fEqG_23 ((iffIff_10 φ).mul hp (iffIff_10 ψ))
  map_zero' := (iffIff_10 0).fEqG_23 fun τ => by simp
  map_add' φ ψ := (iffIff_10 (φ + ψ)).fEqG_23 ((iffIff_10 φ).add (iffIff_10 ψ))

private lemma periodicQParam_4 {p : ℕ} (hp : 0 < p) {c : ℕ → ℤ}
    (hc : MDiffHasSumCondition 1 1 modularFormDiscriminant fun n => (c n : ℂ)) :
    HasSumPowerSeriesCondition p p modularFormDiscriminant (powerSeries_24 ℂ p c) := by
  intro τ
  set T := Function.Periodic.qParam p (τ : ℂ)
  have hq : Function.Periodic.qParam ((1 : ℕ) : ℝ) (τ : ℂ) = T ^ p := by
    have hp' : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
    simp only [T, Function.Periodic.qParam, ← Complex.exp_nat_mul]
    congr 1
    push_cast
    field_simp
  have h := hc.2 τ
  rw [hq, pow_one] at h
  have hinj : Function.Injective fun n : ℕ => p * n := fun a b hab =>
    Nat.eq_of_mul_eq_mul_left hp hab
  refine (hinj.hasSum_iff fun r hr => ?_).1 ?_
  · have hd : ¬ p ∣ r := fun ⟨k, hk⟩ => hr ⟨k, hk.symm⟩
    simp [powerSeries_24, PowerSeries.coeff_mk, hd]
  · convert h using 2 with n
    simp [powerSeries_24, PowerSeries.coeff_mk, pow_mul, Nat.mul_div_cancel_left n hp]

end Series

theorem coeffEqRange_4 {p : ℕ} (hp : 0 < p) {A : Subring ℂ} {ι : Type}
    [Fintype ι] (E : Finset (Equiv.Perm ι)) (f : ι → ℍ → ℂ) (S : ι → PowerSeries A)
    (hS : ∀ i, HasSumPowerSeriesCondition p p (f i) ((S i).map A.subtype))
    (H : MvPolynomial (Option ι) (Polynomial A))
    (hH : ∀ τ : ℍ, mvPolynomialInProof_178 E (fun i => f i τ) =
      MvPolynomial.map (Polynomial.eval₂RingHom A.subtype (modularFormDiscriminant τ)) H)
    (c : ℕ → ℤ) (hc0 : c 0 = 1) (hc : MDiffHasSumCondition 1 1 modularFormDiscriminant fun n => (c n : ℂ))
    (m : Option ι →₀ ℕ) :
    (H.coeff m).natDegree ≤ E.card - m none ∧
      (mvPolynomialInProof_178 E S).coeff m = ∑ i ∈ Finset.range ((H.coeff m).natDegree + 1),
        PowerSeries.C ((H.coeff m).coeff i) * PowerSeries.X ^ (p * (E.card - m none - i)) *
          powerSeries_24 A p c ^ i := by
  classical
  set h := H.coeff m with hh
  set N := h.natDegree with hN
  set d := E.card - m none with hd
  set Φ := (mvPolynomialInProof_178 E S).coeff m with hΦ
  set J := powerSeries_24 ℂ p c with hJdef
  let g : ι → ℍ → ℂ := fun i τ => Function.Periodic.qParam p (τ : ℂ) ^ p * f i τ
  have hg : ∀ i, HasSumPowerSeriesCondition p 0 (g i) ((S i).map A.subtype) := fun i τ => by
    simpa only [g, pow_zero, one_mul] using hS i τ
  let S₀ : ι → subringPowerSeries p hp := fun i => ⟨(S i).map A.subtype, g i, hg i⟩
  have hqS : ∀ i, toFunIffIff p hp (S₀ i) = g i := fun i => (iffIff_10 (S₀ i)).fEqG_23 (hg i)
  set P := mvPolynomialInProof_178 E S₀ with hP
  have hCoeffEqSubtype : ((P.coeff m : subringPowerSeries p hp) : PowerSeries ℂ) = Φ.map A.subtype := by
    have e := congrArg (fun Q : MvPolynomial (Option ι) (PowerSeries ℂ) => Q.coeff m)
      ((mvPolynomialIdentity_191 (subringPowerSeries p hp).subtype E S₀).trans
        (mvPolynomialIdentity_191 (PowerSeries.map A.subtype) E S).symm)
    rw [MvPolynomial.coeff_map, MvPolynomial.coeff_map] at e
    exact e
  have hvalImpl : ∀ τ, (mvPolynomialInProof_178 E fun i => g i τ).coeff m = toFunIffIff p hp (P.coeff m) τ := by
    intro τ
    have e : mvPolynomialInProof_178 E (fun i => g i τ) =
        MvPolynomial.map ((Pi.evalRingHom (fun _ : ℍ => ℂ) τ).comp (toFunIffIff p hp)) P := by
      rw [hP, mvPolynomialIdentity_191]
      congr 1
      funext i
      show g i τ = toFunIffIff p hp (S₀ i) τ
      rw [hqS]
    rw [e, MvPolynomial.coeff_map]
    rfl
  have hkeyImpl : HasSumPowerSeriesCondition p 0 (fun τ => (mvPolynomialInProof_178 E fun i => g i τ).coeff m)
      (Φ.map A.subtype) := by
    have e := iffIff_10 (P.coeff m)
    rw [hCoeffEqSubtype] at e
    convert e using 1
    funext τ
    exact hvalImpl τ
  let F : ℍ → ℂ := fun τ => Polynomial.eval₂ A.subtype (modularFormDiscriminant τ) h
  have hF : HasSumPowerSeriesCondition p (p * d) F (Φ.map A.subtype) := by
    intro τ
    have e2 : (mvPolynomialInProof_178 E fun i => g i τ).coeff m =
        (Function.Periodic.qParam p (τ : ℂ) ^ p) ^ d * F τ := by
      rw [show (fun i => g i τ) = fun i => Function.Periodic.qParam p (τ : ℂ) ^ p * f i τ
        from rfl, coeffEqCard, hH τ, MvPolynomial.coeff_map]
      rfl
    rw [pow_mul, ← e2]
    simpa only [pow_zero, one_mul] using hkeyImpl τ
  have hDBound_7 : ∀ K, d ≤ K →
      HasSumPowerSeriesCondition p (p * K) F (PowerSeries.X ^ (p * (K - d)) * Φ.map A.subtype) := by
    intro K hK
    have e := hF.powerSeries_6 (p * (K - d))
    rwa [← mul_add, Nat.add_sub_cancel' hK] at e
  have hJImpl := periodicQParam_4 hp hc
  have hji : ∀ K i, i ≤ K →
      HasSumPowerSeriesCondition p (p * K) (fun τ => modularFormDiscriminant τ ^ i) (PowerSeries.X ^ (p * (K - i)) * J ^ i) := by
    intro K i hi
    have e := (hJImpl.pow hp i).powerSeries_6 (p * (K - i))
    rwa [mul_comm i p, ← mul_add, Nat.add_sub_cancel' hi] at e
  have hLogBound_57 : ∀ K, N ≤ K → HasSumPowerSeriesCondition p (p * K) F (∑ i ∈ Finset.range (N + 1),
      PowerSeries.C (A.subtype (h.coeff i)) * (PowerSeries.X ^ (p * (K - i)) * J ^ i)) := by
    intro K hK
    have e := sumGt_32 (Finset.range (N + 1)) fun i hi =>
      (hji K i (by rw [Finset.mem_range] at hi; omega)).algebraMapInProof_6 (A.subtype (h.coeff i))
    convert e using 1
    funext τ
    exact Polynomial.eval₂_eq_sum_range _ _
  have hJ0Impl : PowerSeries.constantCoeff J = 1 := by
    simp [hJdef, powerSeries_24, PowerSeries.constantCoeff_mk, hc0]
  have hNdImpl : N ≤ d := by
    by_contra hlt'
    have hlt : d < N := not_le.1 hlt'
    have e := congrArg PowerSeries.constantCoeff
      (HasSumPowerSeriesCondition.isomorphicImpl hp (hDBound_7 N hlt.le) (hLogBound_57 N le_rfl))
    have hpos : p * (N - d) ≠ 0 := Nat.mul_ne_zero hp.ne' (by omega)
    have htermImpl : ∀ i ∈ Finset.range N, PowerSeries.constantCoeff
        (PowerSeries.C (A.subtype (h.coeff i)) * (PowerSeries.X ^ (p * (N - i)) * J ^ i)) = 0 := by
      intro i hi
      rw [Finset.mem_range] at hi
      have hi' : p * (N - i) ≠ 0 := Nat.mul_ne_zero hp.ne' (by omega)
      simp [hi']
    rw [map_sum, Finset.sum_range_succ, Finset.sum_eq_zero htermImpl] at e
    simp [hpos, hJ0Impl] at e
    have e' : h.coeff N = 0 := by exact_mod_cast e.symm
    have listHeightLog : h = 0 := Polynomial.leadingCoeff_eq_zero.1 e'
    have : N = 0 := by rw [hN, listHeightLog, Polynomial.natDegree_zero]
    omega
  refine ⟨hNdImpl, ?_⟩
  have hEqImpl := HasSumPowerSeriesCondition.isomorphicImpl hp (hDBound_7 d le_rfl) (hLogBound_57 d hNdImpl)
  rw [Nat.sub_self, mul_zero, pow_zero, one_mul] at hEqImpl
  have hAlgebraMapIdentity_76 : PowerSeries.map A.subtype (powerSeries_24 A p c) = J := by
    ext r
    simp only [hJdef, powerSeries_24, PowerSeries.coeff_map, PowerSeries.coeff_mk]
    split_ifs <;> simp
  apply PowerSeries.map_injective A.subtype Subtype.val_injective
  rw [hEqImpl]
  simp only [map_sum, map_mul, map_pow, PowerSeries.map_C, PowerSeries.map_X, hAlgebraMapIdentity_76, mul_assoc]

end Corollaries
