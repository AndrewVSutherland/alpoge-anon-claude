import P.NumberFieldAbc.FixedDegreeInequality.Chart
import P.NumberFieldAbc.FixedDegreeInequality.WittVectorHJ
import P.NumberFieldAbc.FixedDegreeInequality.MulLeMax

noncomputable section
namespace Arithmetic.FixedDegree
open MvPolynomial ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials Arithmetic.V Arithmetic.V.GrowthSteps
open Arithmetic.WittVectorMethod.RationalPointInProof (MatrixCoeffCarrier mvPolynomialWittVector maximalIdealIdentity)
open Arithmetic.V.UniformlyEncardCondition (submoduleInProof_17 OfEquivEquivCondition)
open Fintype (card)

namespace ArithmeticFixedDegreeCondition_17

private def submoduleInProof_461 (p : ℕ) (m : ℕ) (K : Type) [Field K] {S η : Type} [CommRing S]
    [Algebra K S] (w : η → WittVector p S) (n : ℤ) : Submodule K S :=
  submoduleInProof_17 p K (m + 1) w ((n : ℝ) / p ^ m)

private def natCastNonneg (p m D : ℕ) {κ : Type} (v : elimInr fun _ : κ => m + 1) : ℤ :=
  (p : ℤ) ^ v.1.2 * (D - 2 * v.1.2)

private theorem monotoneLeSubmodule_2 (hSLImpl : UniformlyEncardCondition.PrimeCharPCondition_2) {p : ℕ} [Fact p.Prime] {m : ℕ} {K S η : Type}
    [Field K] [CharP K p] [CommRing S] [Algebra K S] (w : η → WittVector p S) :
    Monotone (submoduleInProof_461 p m K w) ∧ (1 : S) ∈ submoduleInProof_461 p m K w 0 ∧
      ∀ a b, submoduleInProof_461 p m K w a * submoduleInProof_461 p m K w b ≤ submoduleInProof_461 p m K w (a + b) := by
  obtain ⟨hmono, h1, hmul, -⟩ := hSLImpl p K (m + 1) η S w
  have hp : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) m
  refine ⟨fun a b hab => hmono ?_, by simpa [submoduleInProof_461] using h1, fun a b => ?_⟩
  · exact div_le_div_of_nonneg_right (by exact_mod_cast hab) hp.le
  · refine Submodule.mul_le.2 fun y hy z hz => ?_
    have := hmul _ _ y z hy hz
    simp only [submoduleInProof_461, Int.cast_add] at this ⊢
    rwa [add_div]

private def IsLocalRingIdealCondition (p : ℕ) (m D : ℕ) (K : Type) [Field K] {S η κ : Type}
    [CommRing S] [Algebra K S] (w : η → WittVector p S) (γ : ℤ)
    (a : WittVector p (idealMvPowerSeries S fun _ : κ => m + 1)) : Prop :=
  ∀ j ≤ m, ∀ I, (a.coeff j).coeff I ∈
    submoduleInProof_461 p m K w (Finsupp.weight (natCastNonneg p m D) I - p ^ j * (γ - 2 * j))

section Graded
variable {p : ℕ} [Fact p.Prime] {m D : ℕ} {K S η κ : Type} [Field K] [CharP K p] [CommRing S]
  [Algebra K S] {w : η → WittVector p S}

private theorem IsLocalRingIdealCondition.mono (hSLImpl : UniformlyEncardCondition.PrimeCharPCondition_2) {γ γ' : ℤ} (h : γ' ≤ γ)
    {a : WittVector p (idealMvPowerSeries S fun _ : κ => m + 1)} (ha : IsLocalRingIdealCondition p m D K w γ a) :
    IsLocalRingIdealCondition p m D K w γ' a := by
  intro j hj I
  refine (monotoneLeSubmodule_2 hSLImpl w).1 ?_ (ha j hj I)
  have : (0 : ℤ) ≤ (p : ℤ) ^ j := pow_nonneg (Int.natCast_nonneg p) j
  nlinarith

omit [CharP K p] in
private theorem wittVectorGtAdd_2 (γ : ℤ) :
    IsLocalRingIdealCondition p m D K w γ (0 : WittVector p (idealMvPowerSeries S fun _ : κ => m + 1)) := by
  intro j _ I
  simp

private theorem depInProof_34 (hSLImpl : UniformlyEncardCondition.PrimeCharPCondition_2) :
    IsLocalRingIdealCondition p m D K w 0 (1 : WittVector p (idealMvPowerSeries S fun _ : κ => m + 1)) := by
  classical
  intro j _ I
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · rw [WittVector.one_coeff_zero, coeff_one]
    split_ifs with hI
    · subst hI
      simpa [submoduleInProof_461] using (hSLImpl p K (m + 1) η S w).2.1
    · exact Submodule.zero_mem _
  · simp [WittVector.one_coeff_eq_of_pos _ _ j hj]

private theorem wittVectorGtAdd (hSLImpl : UniformlyEncardCondition.PrimeCharPCondition_2) {e : ℕ} {s : WittVector p S}
    (hs : OfEquivEquivCondition p K (m + 1) w (e : ℝ) s) :
    IsLocalRingIdealCondition p m D K w (-(e : ℤ)) (WittVector.map (C : S →+* idealMvPowerSeries S fun _ : κ => m + 1) s) := by
  classical
  intro j hj I
  rw [WittVector.map_coeff, coeff_C]
  split_ifs with hI
  · subst hI
    refine (SetLike.le_def.1 ((hSLImpl p K (m + 1) η S w).1 ?_)) (hs j (Nat.lt_succ_of_le hj))
    have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
    have hpmImpl : (0 : ℝ) < (p : ℝ) ^ m := pow_pos hp m
    simp only [map_zero, zero_sub, Int.cast_neg, Int.cast_mul, Int.cast_pow, Int.cast_natCast,
      Int.cast_sub, Int.cast_ofNat]
    have e1 : (e : ℝ) * p ^ (j + 1) / p ^ (m + 1) = e * p ^ j / p ^ m := by
      rw [pow_succ, pow_succ]
      field_simp
    rw [e1]
    refine div_le_div_of_nonneg_right ?_ hpmImpl.le
    have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    have : (0 : ℝ) ≤ (p : ℝ) ^ j := pow_nonneg hp.le j
    nlinarith
  · exact Submodule.zero_mem _

private theorem aevalIdentityGtAdd (hSLImpl : UniformlyEncardCondition.PrimeCharPCondition_2) (a : κ) :
    IsLocalRingIdealCondition p m D K w (D : ℤ) (aevalIdentity p (fun _ : κ => m + 1) S a) := by
  classical
  intro j hj I
  simp only [aevalIdentity, WittVector.coeff_mk, Nat.lt_succ_of_le hj, dite_true, X, coeff_monomial]
  split_ifs with hI
  · subst hI
    have hw : ∀ v : elimInr fun _ : κ => m + 1,
        Finsupp.weight (natCastNonneg p m D) (Finsupp.single v 1) = natCastNonneg p m D v := fun v => by
      simp [Finsupp.weight_apply]
    erw [hw]
    simp only [natCastNonneg, sub_self]
    simpa [submoduleInProof_461] using (hSLImpl p K (m + 1) η S w).2.1
  · exact Submodule.zero_mem _
end Graded

section EtaleCoordinates
variable (hSLImpl : UniformlyEncardCondition.PrimeCharPCondition_2) (hSub : PhaseSurjectiveSurjectivePhaseData) {p : ℕ} [Fact p.Prime] {m D : ℕ}
  {K S η κ : Type} [Field K] [CharP K p] [CommRing S] [Algebra K S] {w : η → WittVector p S}
include hSLImpl hSub

private theorem wittVector_84 :
    (∀ γ (a b : WittVector p (idealMvPowerSeries S fun _ : κ => m + 1)), IsLocalRingIdealCondition p m D K w γ a →
      IsLocalRingIdealCondition p m D K w γ b → IsLocalRingIdealCondition p m D K w γ (a + b)) ∧
    ∀ γ γ' (a b : WittVector p (idealMvPowerSeries S fun _ : κ => m + 1)), IsLocalRingIdealCondition p m D K w γ a →
      IsLocalRingIdealCondition p m D K w γ' b → IsLocalRingIdealCondition p m D K w (γ + γ') (a * b) := by
  obtain ⟨hmono, h1, hmul⟩ := monotoneLeSubmodule_2 (p := p) (m := m) (K := K) hSLImpl w
  obtain ⟨haddImpl, hprodImpl, -⟩ := hSub p m K S κ (submoduleInProof_461 p m K w) (natCastNonneg p m D) hmono h1 hmul
  exact ⟨fun γ a b ha hb => (haddImpl γ a b ha hb).1, hprodImpl⟩

private theorem sumMembership_11 {α : Type} (γ : ℤ) (f : α → WittVector p (idealMvPowerSeries S fun _ : κ => m + 1))
    (s : Finset α) (hf : ∀ i ∈ s, IsLocalRingIdealCondition p m D K w γ (f i)) :
    IsLocalRingIdealCondition p m D K w γ (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using wittVectorGtAdd_2 (p := p) (m := m) (D := D) (K := K) (w := w) (κ := κ) γ
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (wittVector_84 hSLImpl hSub).1 _ _ _ (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private theorem aevalIdentityGtPow (a : κ) (n : ℕ) :
    IsLocalRingIdealCondition p m D K w ((D : ℤ) * n) (aevalIdentity p (fun _ : κ => m + 1) S a ^ n) := by
  induction n with
  | zero => simpa using depInProof_34 (p := p) (m := m) (D := D) (K := K) (w := w) (κ := κ) hSLImpl
  | succ n ih =>
    rw [pow_succ]
    refine IsLocalRingIdealCondition.mono hSLImpl (le_of_eq ?_)
      ((wittVector_84 hSLImpl hSub).2 _ _ _ _ ih (aevalIdentityGtAdd (D := D) (K := K) (w := w) hSLImpl a))
    push_cast
    ring

private theorem sumMemAevalIdentity (e : κ →₀ ℕ) (s : Finset κ) :
    IsLocalRingIdealCondition p m D K w ((D : ℤ) * ((∑ i ∈ s, e i : ℕ) : ℤ))
      (∏ i ∈ s, aevalIdentity p (fun _ : κ => m + 1) S i ^ e i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using depInProof_34 (p := p) (m := m) (D := D) (K := K) (w := w) (κ := κ) hSLImpl
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    refine IsLocalRingIdealCondition.mono hSLImpl (le_of_eq ?_)
      ((wittVector_84 hSLImpl hSub).2 _ _ _ _ (aevalIdentityGtPow hSLImpl hSub a (e a)) ih)
    rw [Finset.sum_insert ha]
    push_cast
    ring

private theorem evalGtAdd [Finite κ] (f : MvPolynomial κ (WittVector p S))
    (hf : ∀ a, OfEquivEquivCondition p K (m + 1) w ((D * a.degree : ℕ) : ℝ) (f.coeff a)) :
    IsLocalRingIdealCondition p m D K w 0 (eval₂Hom (WittVector.map C) (aevalIdentity p (fun _ : κ => m + 1) S) f) := by
  classical
  cases nonempty_fintype κ
  rw [coe_eval₂Hom, eval₂_eq']
  refine sumMembership_11 hSLImpl hSub _ _ _ fun a _ => ?_
  refine IsLocalRingIdealCondition.mono hSLImpl (le_of_eq ?_)
    ((wittVector_84 hSLImpl hSub).2 _ _ _ _ (wittVectorGtAdd hSLImpl (hf a))
      (sumMemAevalIdentity hSLImpl hSub a Finset.univ))
  rw [Finsupp.degree_eq_sum]
  push_cast
  ring
end EtaleCoordinates

private theorem wittVectorGtAdd_3 (hSLImpl : UniformlyEncardCondition.PrimeCharPCondition_2) (hSub : PhaseSurjectiveSurjectivePhaseData) {p : ℕ}
    [Fact p.Prime] {m c D : ℕ} {K S σ ν η : Type} [Field K] [CharP K p] [CommRing S] [Algebra K S]
    [Finite σ] [Finite ν] {w : η → WittVector p S} (x : Pt p (σ ⊕ ν) S)
    (g : σ ⊕ ν → MvPolynomial (σ ⊕ ν) (WittVector p S)) (hx : ∀ l, OfEquivEquivCondition p K (m + 1) w c (x l))
    (hg : ∀ l a, OfEquivEquivCondition p K (m + 1) w ((D * a.degree : ℕ) : ℝ) ((g l).coeff a)) (l : σ ⊕ ν) :
    IsLocalRingIdealCondition p m D K w (-(c : ℤ)) (wittVectorEval p m x g l) := by
  have h := (wittVector_84 hSLImpl hSub).1 _ _ _ (wittVectorGtAdd (D := D) hSLImpl (hx l))
    (IsLocalRingIdealCondition.mono hSLImpl (by omega) (evalGtAdd hSLImpl hSub (g l) (hg l)))
  exact h

private theorem finsuppBound_12 {p m D : ℕ} {κ : Type} (I : ProjectiveVarietiesCondition fun _ : κ => m + 1) :
    Finsupp.weight (natCastNonneg p m D) I ≤
      (D : ℤ) * ((Finsupp.weight (fun v : elimInr fun _ : κ => m + 1 => p ^ v.1.2) I : ℕ) : ℤ) := by
  simp only [Finsupp.weight_apply, Finsupp.sum, Nat.cast_sum, Finset.mul_sum, smul_eq_mul,
    nsmul_eq_mul, Nat.cast_mul, Nat.cast_pow, natCastNonneg]
  refine Finset.sum_le_sum fun v _ => ?_
  have h0 : (0 : ℤ) ≤ (p : ℤ) ^ v.1.2 := pow_nonneg (Int.natCast_nonneg p) _
  have h1 : (0 : ℤ) ≤ (I v : ℤ) := Int.natCast_nonneg _
  have h2 : (0 : ℤ) ≤ (v.1.2 : ℤ) := Int.natCast_nonneg _
  nlinarith [mul_nonneg h0 h1, mul_nonneg (mul_nonneg h0 h1) h2]

private theorem finsuppBound_7 {p m : ℕ} {ι : Type} (c : ℕ) (I : ProjectiveVarietiesCondition fun _ : ι => m + 1) :
    -((c + 2 * m : ℕ) : ℤ) * Finsupp.weight (fun v : elimInr fun _ : ι => m + 1 => (p : ℤ) ^ v.1.2) I ≤
      Finsupp.weight (fun v : elimInr fun _ : ι => m + 1 =>
        (p : ℤ) ^ v.1.2 * ((fun _ : ι => -(c : ℤ)) v.1.1 - 2 * v.1.2)) I := by
  simp only [Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum, nsmul_eq_mul]
  refine Finset.sum_le_sum fun v _ => ?_
  have hj : v.1.2 < m + 1 := v.2
  have h0 : (0 : ℤ) ≤ (p : ℤ) ^ v.1.2 := pow_nonneg (Int.natCast_nonneg p) _
  have h1 : (0 : ℤ) ≤ (I v : ℤ) := Int.natCast_nonneg _
  have h2 : ((v.1.2 : ℕ) : ℤ) ≤ m := by exact_mod_cast Nat.lt_succ_iff.mp hj
  push_cast
  nlinarith [mul_nonneg h0 h1, mul_le_mul_of_nonneg_left h2 (mul_nonneg h0 h1)]

private theorem finsuppLeMul {p : ℕ} [Fact p.Prime] {m k : ℕ} {ι : Type}
    (I : ProjectiveVarietiesCondition fun _ : ι => m + 1) (h : asIdealEqP p 1 I ≤ k) :
    Finsupp.weight (fun v : elimInr fun _ : ι => m + 1 => (p : ℤ) ^ v.1.2) I ≤ k * p ^ m := by
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  have hpmImpl : (0 : ℝ) < (p : ℝ) ^ m := pow_pos hp m
  have e : (Finsupp.weight (fun v : elimInr fun _ : ι => m + 1 => (p : ℤ) ^ v.1.2) I : ℝ) =
      asIdealEqP p 1 I * p ^ m := by
    simp only [asIdealEqP, natDegreeBound, Finsupp.weight_apply, Finsupp.sum, Int.cast_sum, Finset.sum_mul,
      Int.cast_mul, Int.cast_natCast, Int.cast_pow, nsmul_eq_mul, Pi.one_apply, one_mul]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [pow_succ, pow_succ]
    field_simp
  have : (Finsupp.weight (fun v : elimInr fun _ : ι => m + 1 => (p : ℤ) ^ v.1.2) I : ℝ) ≤
      (k : ℝ) * p ^ m := by
    rw [e]
    exact mul_le_mul_of_nonneg_right h hpmImpl.le
  exact_mod_cast this

private theorem finsuppLeIndex_3 {p : ℕ} {m Γ : ℕ} {κ : Type} (hΓ : 2 * m + 2 ≤ Γ)
    (I : ProjectiveVarietiesCondition fun _ : κ => m + 1) :
    2 * Finsupp.weight (fun v : elimInr fun _ : κ => m + 1 => p ^ v.1.2) I ≤ index p m Γ I := by
  rw [index, Finsupp.weight_apply, Finsupp.weight_apply, Finsupp.sum, Finsupp.sum,
    Finset.mul_sum]
  refine Finset.sum_le_sum fun v _ => ?_
  have hj : v.1.2 < m + 1 := v.2
  simp only [smul_eq_mul]
  have : 2 ≤ Γ - 2 * v.1.2 := by omega
  calc 2 * (I v * p ^ v.1.2) = I v * (p ^ v.1.2 * 2) := by ring
    _ ≤ I v * (p ^ v.1.2 * (Γ - 2 * v.1.2)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ this)

private theorem powBoundInProof_170 {c k m : ℕ} (hm : 2 * m ≤ k) :
    ((c + k + 2) ^ 4 + (c + 2 * m)) * k ≤ (c + k + 2) ^ 5 := by
  set s := c + k + 2 with hs
  have h1 : c + 2 * m ≤ s := by omega
  have h2 : k + 2 ≤ s := by omega
  have h3 : 1 ≤ s := by omega
  have h4 : s ^ 2 ≤ s ^ 4 := Nat.pow_le_pow_right h3 (by norm_num)
  calc (s ^ 4 + (c + 2 * m)) * k ≤ s ^ 4 * k + s * s := by
        rw [add_mul]
        exact Nat.add_le_add_left (Nat.mul_le_mul h1 (by omega)) _
    _ ≤ s ^ 4 * k + 2 * s ^ 4 := by nlinarith
    _ = s ^ 4 * (k + 2) := by ring
    _ ≤ s ^ 4 * s := Nat.mul_le_mul_left _ h2
    _ = s ^ 5 := by ring

end ArithmeticFixedDegreeCondition_17

open ArithmeticFixedDegreeCondition_17 in
theorem hmonoSubmodule : ArithmeticFixedDegreeCondition_17 := by
  intro hSLImpl hSub p _ m Γ c k T K S σ ν η _ _ _ _ _ _ _ _ ρ x g w B I hΓ hk hT hx hg hB hI
  classical
  obtain ⟨hmono, h1, hmul⟩ := monotoneLeSubmodule_2 (p := p) (m := m) (K := K) hSLImpl w
  obtain ⟨-, -, hmonImpl⟩ := hSub p m K S (σ ⊕ ν) (submoduleInProof_461 p m K w)
    (natCastNonneg p m ((c + k + 2) ^ 4)) hmono h1 hmul
  have hptImpl := fun l => wittVectorGtAdd_3 hSLImpl hSub x g hx (fun l a => (hg l).2.1 a) l
  have hm := hmonImpl (σ ⊕ ν) (fun _ => -(c : ℤ)) _ hptImpl
  have dependsOnInProof_14 : Finsupp.weight (fun v : elimInr fun _ : σ ⊕ ν => m + 1 => p ^ v.1.2) I ≤ k * p ^ m := by
    have := (finsuppLeIndex_3 (p := p) hΓ I).trans (hI.trans hT)
    rw [mul_assoc] at this
    omega
  have hFinsuppEqIndex : Finsupp.weight (natCastNonneg p m ((c + k + 2) ^ 4)) I ≤
      (((c + k + 2) ^ 4 : ℕ) : ℤ) * ((k * p ^ m : ℕ) : ℤ) :=
    (finsuppBound_12 I).trans (mul_le_mul_of_nonneg_left (by exact_mod_cast dependsOnInProof_14) (by positivity))
  have injRingHom : 2 * m ≤ k := by omega
  have hbound : ((((c + k + 2) ^ 4 + (c + 2 * m)) * k * p ^ m : ℕ) : ℤ) ≤
      (((c + k + 2) ^ 5 * p ^ m : ℕ) : ℤ) := by
    exact_mod_cast Nat.mul_le_mul_right _ (powBoundInProof_170 injRingHom)
  have hfin : submoduleInProof_461 p m K w (((c + k + 2) ^ 5 * p ^ m : ℕ) : ℤ) =
      submoduleInProof_17 p K (m + 1) w (((c + k + 2) ^ 5 : ℕ) : ℝ) := by
    have hp : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) m
    simp only [submoduleInProof_461]
    congr 1
    push_cast
    field_simp
  rw [B.as_sum, map_sum, coeff_sum]
  refine Submodule.sum_mem _ fun I' hI' => ?_
  rw [show monomial I' (B.coeff I') = B.coeff I' • monomial I' (1 : K) by
    rw [smul_monomial, smul_eq_mul, mul_one], map_smul, coeff_smul]
  refine Submodule.smul_mem _ _ ?_
  rw [← hfin]
  refine hmono ?_ (hm I' I)
  have hHIIdentity := finsuppLeMul (p := p) (m := m) (k := k) I' (hB hI')
  have hn := finsuppBound_7 (p := p) c I'
  have hA : (0 : ℤ) ≤ ((c + 2 * m : ℕ) : ℤ) := Int.natCast_nonneg _
  have hB' := mul_le_mul_of_nonneg_left hHIIdentity hA
  push_cast at hbound hFinsuppEqIndex hB' hn ⊢
  nlinarith

end Arithmetic.FixedDegree

end

noncomputable section
namespace Arithmetic.FixedDegree
open MvPolynomial ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials Arithmetic.V Arithmetic.V.GrowthSteps
open Arithmetic.V.UniformlyEncardCondition (submoduleInProof_17 OfEquivEquivCondition)

namespace PrimeConditionCondition_9

private theorem gcongrInProof {p : ℕ} [Fact p.Prime] {K S η : Type} [Field K] [CommRing S]
    [Algebra K S] {n : ℕ}
    {w : η → WittVector p S} (hm : Monotone (submoduleInProof_17 p K n w)) {c c' : ℝ} {a : WittVector p S}
    (h : OfEquivEquivCondition p K n w c a) (hc : c ≤ c') : OfEquivEquivCondition p K n w c' a := by
  intro j hj
  refine hm ?_ (h j hj)
  have : (0 : ℝ) ≤ (p : ℝ) ^ (j + 1) / (p : ℝ) ^ n := by positivity
  calc c * (p : ℝ) ^ (j + 1) / (p : ℝ) ^ n = c * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n) := by ring
    _ ≤ c' * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n) := mul_le_mul_of_nonneg_right hc this
    _ = c' * (p : ℝ) ^ (j + 1) / (p : ℝ) ^ n := by ring

private theorem sumIdentity_287 {n j : ℕ} (hj : j < n) (f : Fin n → ℕ) :
    ∑ k : Fin n with j ≤ k.val, f k = f ⟨j, hj⟩ + ∑ k : Fin n with j + 1 ≤ k.val, f k := by
  rw [Finset.sum_filter, Finset.sum_filter]
  have h : f ⟨j, hj⟩ = ∑ k : Fin n, if k = ⟨j, hj⟩ then f k else 0 := by simp
  rw [h, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rcases k with ⟨k, hk⟩
  by_cases h1 : k = j
  · subst h1; simp
  · have h2 : (⟨k, hk⟩ : Fin n) ≠ ⟨j, hj⟩ := fun h => h1 (Fin.mk.inj h)
    by_cases h3 : j ≤ k
    · have h4 : j + 1 ≤ k := by omega
      simp [h2, h3, h4]
    · have h4 : ¬ j + 1 ≤ k := by omega
      simp [h2, h3, h4]

end PrimeConditionCondition_9

open PrimeConditionCondition_9 in
theorem hclosureHkill : PrimeConditionCondition_9 := by
  intro hSLImpl locInProof_62 hclosureImpl hFI p _ m D W T θ B e t g Γ θ' k K S η _ _ _ _ s r φ P ρ Q z w 𝔅 j hC hΓ hk hj₁
      hjs hkill
  have hAddIdentity_185 : j < s + r := by omega
  obtain ⟨hmono, -, -, -, hint, haddImpl, hmul, -⟩ := hSLImpl p K (m + 1) η S w
  obtain ⟨M, hM1, hM2, hMs⟩ := hFI p m D W T θ B e t g K S η s r φ P ρ Q z w ⟨j + 1, by omega⟩ hC
  set ν := P.matrixInProof_75 z (j + 1) with hν
  change M * ν = 1 at hM1
  change ν * M = 1 at hM2
  set a := M * P.matrixInProof_75 z j with mvPowerSeriesSlice
  have hcol : ν * a = P.matrixInProof_75 z j := by rw [mvPowerSeriesSlice, ← Matrix.mul_assoc, hM2, Matrix.one_mul]
  have hzeroImpl : ∀ c : ℕ, OfEquivEquivCondition p K (m + 1) w c (0 : WittVector p S) := fun c => by
    have h0 := hint 0
    rw [Int.cast_zero] at h0
    exact gcongrInProof hmono h0 (Nat.cast_nonneg _)
  have hsum : ∀ (c : ℕ) (f : Fin s ⊕ Fin r → WittVector p S), (∀ l, OfEquivEquivCondition p K (m + 1) w c (f l)) →
      OfEquivEquivCondition p K (m + 1) w c (∑ l, f l) := fun c f hf =>
    Finset.sum_induction f (OfEquivEquivCondition p K (m + 1) w c) (fun x y hx hy => (haddImpl c x y hx hy).1)
        (hzeroImpl c)
      fun l _ => hf l
  have hx := hC.elements.1
  have hNormLeX : ∀ l i, OfEquivEquivCondition p K (m + 1) w (g + g : ℕ) (P.matrixInProof_75 z j l i) := by
    intro l i
    have hfr : OfEquivEquivCondition p K (m + 1) w g (P.fieldIdentity z j l i) := by
      unfold ShapeKindData.fieldIdentity
      split_ifs
      · exact (hx l).2 _
      · have h1 := hint 1
        rw [Int.cast_one] at h1
        exact gcongrInProof hmono h1 (Nat.cast_nonneg _)
      · exact hzeroImpl g
    exact hmul g g _ _ (hx l).1 hfr
  have ha : ∀ i k, OfEquivEquivCondition p K (m + 1) w ((g + 2) ^ 3 + (g + g) : ℕ) (a i k) := by
    intro i l
    rw [mvPowerSeriesSlice, Matrix.mul_apply]
    exact hsum _ _ fun l' => hmul _ _ _ _ (hMs i l') (hNormLeX l' l)
  set A : Finset (Fin (s + r)) := (Finset.univ.filter fun i : Fin (s + r) => j ≤ i.val)ᶜ with hA
  have hpat : ∀ i k, i ∉ A → k ∈ A → a i k = 0 := by
    intro i k hi hk
    simp only [hA, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hi hk
    have hMatrixIdentity_114 : ∀ l, P.matrixInProof_75 z j l k = ν l k := by
      intro l
      have c1 : (k : ℕ) < j ∧ (k : ℕ) < s := ⟨hk, by omega⟩
      have c2 : (k : ℕ) < j + 1 ∧ (k : ℕ) < s := ⟨by omega, by omega⟩
      simp only [hν, ShapeKindData.matrixInProof_75, ShapeKindData.fieldIdentity, c1, c2, and_self, dite_true]
    have h : a i k = (M * ν) i k := by simp only [mvPowerSeriesSlice, Matrix.mul_apply, hMatrixIdentity_114]
    rw [h, hM1, Matrix.one_apply_ne]
    intro hik
    subst hik
    omega
  have hDerivationLam : ∀ I : ProjectiveVarietiesCondition fun _ : Fin (s + r) => m + 1,
      ∑ i : Fin (s + r) with j ≤ i.val, mapDomainEqDegree p I i + P.y j * p ^ m < (s + r - j) * T * p ^ m →
      P.UnivSupCondition_2 p m T (j + 1) I := by
    intro I hd
    by_cases hConeEqBy : ∃ k, T * p ^ m ≤ mapDomainEqDegree p I k
    · exact Or.inl hConeEqBy
    push Not at hConeEqBy
    by_cases hb : ∑ k : Fin (s + r) with j + 1 ≤ k.val, mapDomainEqDegree p I k + P.y (j + 1) * p ^ m <
        (s + r - (j + 1)) * T * p ^ m
    · exact Or.inr (Or.inl hb)
    refine Or.inr (Or.inr ?_)
    push Not at hb
    rw [sumIdentity_287 hAddIdentity_185] at hd
    have hN : (s + r - j) * T * p ^ m = (s + r - (j + 1)) * T * p ^ m + T * p ^ m := by
      rw [show s + r - j = (s + r - (j + 1)) + 1 by omega]
      ring
    rw [hN] at hd
    have hd' : mapDomainEqDegree p I ⟨j, hAddIdentity_185⟩ + P.y j * p ^ m ≤ T * p ^ m + P.y (j + 1) * p ^ m := by omega
    have hnum := hC.addLtCard.2.2.2.2.2.1 ⟨j, hAddIdentity_185⟩ hj₁ hjs
    simp only at hnum
    set σ := P.σ (j + 1)
    have hmem : (⟨j, hAddIdentity_185⟩ : Fin (s + r)) ∈ Finset.univ := Finset.mem_univ _
    have hE : ∑ k ∈ Finset.univ.erase ⟨j, hAddIdentity_185⟩, σ k * mapDomainEqDegree p I k ≤
        ∑ k ∈ Finset.univ.erase ⟨j, hAddIdentity_185⟩, σ k * (T * p ^ m) :=
      Finset.sum_le_sum fun k _ => Nat.mul_le_mul_left _ (hConeEqBy k).le
    have hS1 := (Finset.add_sum_erase Finset.univ (fun k => σ k * mapDomainEqDegree p I k) hmem).symm
    have hS2 : (∑ k, σ k) * (T * p ^ m) = σ ⟨j, hAddIdentity_185⟩ * (T * p ^ m) +
        ∑ k ∈ Finset.univ.erase ⟨j, hAddIdentity_185⟩, σ k * (T * p ^ m) := by
      rw [Finset.sum_mul]
      exact (Finset.add_sum_erase _ (fun k => σ k * (T * p ^ m)) hmem).symm
    have hmjImpl := Nat.mul_le_mul_left (σ ⟨j, hAddIdentity_185⟩) hd'
    have hnPImpl := Nat.mul_le_mul_right (p ^ m) hnum
    rw [hS1]
    nlinarith
  have hhyp : ∀ I : ProjectiveVarietiesCondition fun _ : Fin (s + r) => m + 1, index p m Γ I < (θ' + 1) * p ^ m →
      ∑ i ∈ Aᶜ, mapDomainEqDegree p I i < (s + r - j) * T * p ^ m - P.y j * p ^ m →
          (filterInProof_3 p m z.x ν Q).coeff I ∈ 𝔅 := by
    intro I hI hd
    rw [hA, compl_compl] at hd
    exact hkill ⟨I, hI, hDerivationLam I (by omega), rfl⟩
  intro I hI hsmImpl
  have h := hclosureImpl hSLImpl locInProof_62 p m Γ (θ' + 1) ((g + 2) ^ 3 + (g + g))
      ((s + r - j) * T * p ^ m - P.y j * p ^ m) K S
    (Fin s ⊕ Fin r) (Fin (s + r)) η Q z.x ν a A w 𝔅 hΓ ha hpat hhyp I hI
        (by rw [hA, compl_compl]; omega)
  rw [hcol] at h
  refine mul_le_mul' le_rfl (hmono ?_) h
  have hθ : θ' + 1 ≤ g + k + 2 := by omega
  have hn : 2 ≤ g + k + 2 := by omega
  have h3 : (g + 2) ^ 3 ≤ (g + k + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
  have h4 : g + g ≤ (g + k + 2) ^ 3 := by
    have e : (g + k + 2) ^ 3 = (g + k + 2) * (g + k + 2) * (g + k + 2) := by ring
    have h5 : 2 * (g + k + 2) ≤ (g + k + 2) * (g + k + 2) := Nat.mul_le_mul_right _ hn
    have h6Impl : (g + k + 2) * (g + k + 2) ≤ (g + k + 2) * (g + k + 2) * (g + k + 2) :=
      Nat.le_mul_of_pos_right _ (by omega)
    omega
  have hc : (g + 2) ^ 3 + (g + g) ≤ (g + k + 2) ^ 4 := by
    have : (g + k + 2) ^ 4 = (g + k + 2) * (g + k + 2) ^ 3 := by ring
    nlinarith
  have hb : ((g + 2) ^ 3 + (g + g)) * (θ' + 1) ≤ (g + k + 2) ^ 5 := by
    calc ((g + 2) ^ 3 + (g + g)) * (θ' + 1) ≤ (g + k + 2) ^ 4 * (g + k + 2) := Nat.mul_le_mul hc hθ
      _ = (g + k + 2) ^ 5 := by ring
  exact_mod_cast hb

end Arithmetic.FixedDegree

end
