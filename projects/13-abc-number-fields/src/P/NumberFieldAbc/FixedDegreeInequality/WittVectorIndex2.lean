import P.NumberFieldAbc.FixedDegreeInequality.ArithmeticFixedDegreeCondition2
import P.NumberFieldAbc.FixedDegreeInequality.Chart
import P.NumberFieldHouses.WeightedWittVectors.WittPolynomialVerschiebung

noncomputable section
namespace Arithmetic.FixedDegree
open MvPolynomial ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials Arithmetic.V Arithmetic.V.GrowthSteps
open Arithmetic.WittVectorMethod.RationalPointInProof (MatrixCoeffCarrier)
open Arithmetic.V.UniformlyEncardCondition (submoduleInProof_17 OfEquivEquivCondition)

private lemma sumEqFinsupp_2 {p : ℕ} {n : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ]
    (I : ProjectiveVarietiesCondition fun _ : κ => n) :
    ∑ k, mapDomainEqDegree p I k = Finsupp.weight (fun v : elimInr fun _ : κ => n => p ^ v.1.2) I := by
  simp only [mapDomainEqDegree, Finsupp.weight_apply, Finsupp.sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp [smul_eq_mul, Finset.sum_ite_eq]

private lemma powEqFinsupp_3 {p m : ℕ} [Fact p.Prime] {ζ : Type} (b : ProjectiveVarietiesCondition fun _ : ζ => m + 1) :
    asIdealEqP p 1 b * (p : ℝ) ^ m = (Finsupp.weight (fun v : elimInr fun _ : ζ => m + 1 => p ^ v.1.2) b :
            ℕ) := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  simp only [asIdealEqP, Finsupp.weight_apply, Finsupp.sum, Finset.sum_mul, Nat.cast_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only [natDegreeBound, Pi.one_apply, one_mul, smul_eq_mul, nsmul_eq_mul, Nat.cast_mul, Nat.cast_pow]
  field_simp
  ring

private lemma finsuppLeIndex {p m Γ : ℕ} {κ : Type} (hΓ : 2 * m + 2 ≤ Γ)
    (I : ProjectiveVarietiesCondition fun _ : κ => m + 1) :
    2 * Finsupp.weight (fun v : elimInr fun _ : κ => m + 1 => p ^ v.1.2) I ≤ index p m Γ I := by
  simp only [index, Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun v _ => ?_
  have hvImpl : v.1.2 < m + 1 := v.2
  have : 2 ≤ Γ - 2 * v.1.2 := by omega
  simp only [smul_eq_mul]
  calc 2 * (I v * p ^ v.1.2) = I v * (p ^ v.1.2 * 2) := by ring
    _ ≤ I v * (p ^ v.1.2 * (Γ - 2 * v.1.2)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ this)

private lemma finsuppMembership_3 (hS : UniformlyEncardCondition.PrimeCharPCondition_2) {p : ℕ} [Fact p.Prime] {m : ℕ}
    {K S ι κ η : Type}
    [Field K] [CharP K p] [CommRing S] [Algebra K S] [Fintype ι] [Fintype κ] [DecidableEq ι]
    [DecidableEq κ] {w : η → WittVector p S} {C : ℕ} (v : Matrix ι κ (WittVector p S))
    (hvImpl : ∀ l a, OfEquivEquivCondition p K (m + 1) w (C : ℕ) (v l a)) (I : ProjectiveVarietiesCondition fun _ : κ => m + 1)
    (M : MatrixCoeffCarrier K (m + 1) (ι × κ)) (hM : ∀ b ∈ M.support, ∀ k, ∑ i, mapDomainEqDegree p b (i, k) = mapDomainEqDegree p I k) :
    ev K _ (fun q => v q.1 q.2) M ∈ submoduleInProof_17 p K (m + 1) w
      (C * ((Finsupp.weight (fun z : elimInr fun _ : κ => m + 1 => p ^ z.1.2) I : ℕ) /
          (p : ℝ) ^ m)) := by
  have hpmImpl : (0 : ℝ) < (p : ℝ) ^ m := by
    have := (Fact.out : p.Prime).pos; positivity
  have hdegImpl : M ∈ submoduleDep p (fun _ : ι × κ => m + 1) K 1
      ((Finsupp.weight (fun z : elimInr fun _ : κ => m + 1 => p ^ z.1.2) I : ℕ) / (p : ℝ) ^ m) := by
    rw [submoduleDep, mem_restrictSupport_iff]
    intro b hb
    have h1 := powEqFinsupp_3 (p := p) (m := m) b
    have h2 : Finsupp.weight (fun z : elimInr fun _ : ι × κ => m + 1 => p ^ z.1.2) b =
        Finsupp.weight (fun z : elimInr fun _ : κ => m + 1 => p ^ z.1.2) I := by
      rw [← sumEqFinsupp_2, ← sumEqFinsupp_2, Fintype.sum_prod_type, Finset.sum_comm]
      exact Finset.sum_congr rfl fun k _ => hM b hb k
    change asIdealEqP p 1 b ≤ _
    rw [le_div_iff₀ hpmImpl, h1, h2]
  have hmem : ev K _ (fun q => v q.1 q.2) M ∈ submoduleInProof_17 p K (m + 1) (fun q : ι × κ => v q.1 q.2)
      ((Finsupp.weight (fun z : elimInr fun _ : κ => m + 1 => p ^ z.1.2) I : ℕ) / (p : ℝ) ^ m) :=
    Submodule.mem_map_of_mem hdegImpl
  exact (hS p K (m + 1) η S w).2.2.2.2.2.2.2 (ι × κ) _ C _ (fun q => hvImpl q.1 q.2) hmem

private lemma powMemMul (hS : UniformlyEncardCondition.PrimeCharPCondition_2) {p : ℕ} [Fact p.Prime] {K : Type} [Field K]
    [CharP K p] {n : ℕ} {η S : Type} [CommRing S] [Algebra K S] {w : η → WittVector p S} {a : ℝ}
    {z : S} (hz : z ∈ submoduleInProof_17 p K n w a) (r : ℕ) : z ^ r ∈ submoduleInProof_17 p K n w (r * a) := by
  induction r with
  | zero => simpa using (hS p K n η S w).2.1
  | succ r ih =>
    rw [pow_succ]
    have := (hS p K n η S w).2.2.1 _ _ _ _ ih hz
    convert this using 2
    push_cast
    ring

private lemma coeffMemAdd_5 (hS : UniformlyEncardCondition.PrimeCharPCondition_2) {p : ℕ} [Fact p.Prime] {m : ℕ} {K : Type}
    [Field K]
    [CharP K p] {η S : Type} [CommRing S] [Algebra K S] {w : η → WittVector p S} {c : ℕ}
    {a : WittVector p S} (h : OfEquivEquivCondition p K (m + 1) w (c : ℕ) a) (r : ℕ) :
    a.coeff 0 ^ (r * p ^ m) ∈ submoduleInProof_17 p K (m + 1) w ((r * c : ℕ) : ℝ) := by
  have h0 := powMemMul hS (h 0 (Nat.succ_pos m)) (r * p ^ m)
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  convert h0 using 2
  push_cast
  field_simp
  ring

theorem powPosOut_3 : ArithmeticFixedDegreeCondition_43 := by
  intro hS hL hId argumentInProof_10 p _ m Γ θ D k c ε N δ K S ι κ η _ _ _ _ _ _ Q e x u' t u u₁ y v w hsetImpl hu₁
  classical
  obtain ⟨hΓ, hk, -, -, hδ, -, -, hvImpl, hu, -, hy⟩ := hsetImpl
  have hδ1 : δ ≤ 1 := by rcases hδ with h | h <;> omega
  have hpmImpl : 0 < p ^ m := pow_pos (Fact.out : p.Prime).pos m
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hPowIdentity_61 : (0 : ℝ) < (p : ℝ) ^ m := by exact_mod_cast hpmImpl
  have hn2 : 2 ≤ (θ + 1) * p ^ m + 1 := by
    have : 1 * p ^ m ≤ (θ + 1) * p ^ m := Nat.mul_le_mul_right _ (by omega)
    omega
  obtain ⟨Y, hY⟩ : ∃ Y : Matrix (Option ι) κ (WittVector p S), ∀ o a, Y o a = y (o, a) :=
    ⟨fun o a => y (o, a), fun _ _ => rfl⟩
  have hSmulMemIdentity : v = matrixWittVector_4 p x u₁ e δ * Y := by
    ext l a
    rw [Matrix.mul_apply, Fintype.sum_option]
    simp only [matrixWittVector_4, Option.elim_none, Option.elim_some, hY, ite_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, if_true]
    have key : v l a = x l * y (some l, a) * (u * u₁) + u₁ * (e l : WittVector p S) * x l * y
        (none, a) := by
      have h1 : v l a = u₁ * (u * v l a) := by rw [← mul_assoc, mul_comm u₁ u, hu₁, one_mul]
      rw [h1, hvImpl l a]
      ring
    rw [key, hu₁, mul_one]
    rcases hδ with ⟨rfl, -⟩ | ⟨rfl, h0⟩
    · push_cast
      ring
    · rw [h0]
      push_cast
      ring
  obtain ⟨ExpSpanBoundCondition, hIndex_5, hIndex_4⟩ := hL p m Γ K (Option ι) κ (by omega)
  have hIndexEqBy : ∀ J' I, ev K _ (fun q => Y q.1 q.2) (ExpSpanBoundCondition J' I) ≠ 0 → index p m Γ J' ≤
      index p m Γ I := by
    intro J' I h
    have hNeInProof : ExpSpanBoundCondition J' I ≠ 0 := fun h0 => h (by rw [h0, map_zero])
    obtain ⟨b, hb⟩ : (ExpSpanBoundCondition J' I).support.Nonempty :=
      Finset.nonempty_iff_ne_empty.mpr (by rwa [Ne, MvPolynomial.support_eq_empty])
    have := (hIndex_5 J' I b hb).2.2
    omega
  have hMonomialDistinct : ∀ J J', (ev K _ (aevalIdentityWittVector p m u₁ e δ ((θ + 1) * p ^ m + 1)) (monomial J 1)).coeff
      J' ≠ 0 →
      index p m Γ J ≤ index p m Γ J' := by
    intro J J' h
    obtain ⟨h1, -⟩ := argumentInProof_10 p m Γ δ ((θ + 1) * p ^ m + 1) K S ι e u u₁ J J' hΓ hδ1 hn2 hu₁
    exact h1 h
  have hWr : ∀ I : ProjectiveVarietiesCondition fun _ : κ => m + 1, index p m Γ I < (θ + 1) * p ^ m →
      ((Finsupp.weight (fun z : elimInr fun _ : κ => m + 1 => p ^ z.1.2) I : ℕ) : ℝ) / (p : ℝ) ^ m ≤
          θ + 1 := by
    intro I hI
    have := finsuppLeIndex (p := p) hΓ I
    rw [div_le_iff₀ hPowIdentity_61]
    have hle : Finsupp.weight (fun z : elimInr fun _ : κ => m + 1 => p ^ z.1.2) I ≤
        (θ + 1) * p ^ m := by omega
    exact_mod_cast hle
  refine ⟨fun J I => if index p m Γ I < (θ + 1) * p ^ m then
    ∑ J' ∈ (filterInProof_3 p m x (matrixWittVector_4 p x u₁ e δ) Q).support,
      (ev K _ (aevalIdentityWittVector p m u₁ e δ ((θ + 1) * p ^ m + 1)) (monomial J 1)).coeff J' *
        ev K _ (fun q => Y q.1 q.2) (ExpSpanBoundCondition J' I) else 0, ?_, ?_, ?_, ?_⟩
  · intro I hI
    rw [hSmulMemIdentity, (hIndex_4 S Y I).1 ι x _ Q]
    simp only [if_pos hI, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun J' _ => ?_
    by_cases h2 : ev K _ (fun q => Y q.1 q.2) (ExpSpanBoundCondition J' I) = 0
    · simp [h2]
    · have hle := hIndexEqBy J' I h2
      rw [hId p m Γ δ ((θ + 1) * p ^ m + 1) K S ι Q e x u₁ J' hΓ (by omega), Finset.sum_mul]
      exact Finset.sum_congr rfl fun J _ => by ring
  · intro J I h
    simp only at h
    split_ifs at h with hI
    · obtain ⟨J', -, hNeInProof⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
      obtain ⟨h1, h2⟩ := mul_ne_zero_iff.mp hNeInProof
      exact (hMonomialDistinct _ _ h1).trans (hIndexEqBy _ _ h2)
    · exact absurd rfl h
  · intro J I a ha
    simp only
    split_ifs with hI
    swap
    · rw [mul_zero]; exact Submodule.zero_mem _
    rw [Finset.mul_sum]
    refine Submodule.sum_mem _ fun J' _ => ?_
    by_cases h2 : ev K _ (fun q => Y q.1 q.2) (ExpSpanBoundCondition J' I) = 0
    · rw [h2, mul_zero, mul_zero]; exact Submodule.zero_mem _
    have hle := hIndexEqBy J' I h2
    obtain ⟨-, hP⟩ := argumentInProof_10 p m Γ δ ((θ + 1) * p ^ m + 1) K S ι e u u₁ J J' hΓ hδ1 hn2 hu₁
    have hP1 := hP ((θ + 1) * p ^ m) (by omega)
    have hdivImpl : ((((θ + 1) * p ^ m : ℕ) : ℝ) / (p : ℝ) ^ m) = θ + 1 := by
      push_cast
      field_simp
    rw [hdivImpl, show δ * ((θ + 1) * p ^ m) = δ * (θ + 1) * p ^ m by ring] at hP1
    have hMvPolynomialEqZero_2 := (hS p K (m + 1) η S w).2.2.2.2.2.2.2 Unit (fun _ => u) c _ (fun _ => hu.1) hP1
    obtain ⟨u₁', hRingHomNotMem, hIndex_7⟩ := hu.2
    have hIndex : u₁ = u₁' := by
      calc u₁ = u₁ * (u * u₁') := by rw [hRingHomNotMem, mul_one]
        _ = (u * u₁) * u₁' := by ring
        _ = u₁' := by rw [hu₁, one_mul]
    have hAddIdentity_150 : OfEquivEquivCondition p K (m + 1) w (c : ℕ) u₁ := by rw [hIndex]; exact hIndex_7
    have hb := coeffMemAdd_5 hS hAddIdentity_150 (δ * (θ + 1))
    have hb0Impl : u.coeff 0 * u₁.coeff 0 = 1 := by
      rw [← WittVector.mul_coeff_zero, hu₁, WittVector.one_coeff_zero]
    have hM₁ : (ev K _ (aevalIdentityWittVector p m u₁ e δ ((θ + 1) * p ^ m + 1)) (monomial J 1)).coeff J' =
        u₁.coeff 0 ^ (δ * (θ + 1) * p ^ m) * (u.coeff 0 ^ (δ * (θ + 1) * p ^ m) *
          (ev K _ (aevalIdentityWittVector p m u₁ e δ ((θ + 1) * p ^ m + 1)) (monomial J 1)).coeff J') := by
      rw [← mul_assoc, ← mul_pow, mul_comm (u₁.coeff 0), hb0Impl, one_pow, one_mul]
    have hAddIdentity_99 := (hS p K (m + 1) η S w).2.2.1 _ _ _ _ hb hMvPolynomialEqZero_2
    rw [← hM₁] at hAddIdentity_99
    have hFinsuppMembershipIdentity_2 := finsuppMembership_3 (m := m) (w := w) (C := c) hS Y
      (fun o a => by rw [hY]; exact hy _) I (ExpSpanBoundCondition J' I) fun b hb k => (hIndex_5 J' I b hb).2.1 k
    have hua := coeffMemAdd_5 hS hu.1 a
    have hallImpl := (hS p K (m + 1) η S w).2.2.1 _ _ _ _ hua
      ((hS p K (m + 1) η S w).2.2.1 _ _ _ _ hAddIdentity_99 hFinsuppMembershipIdentity_2)
    refine (hS p K (m + 1) η S w).1 ?_ hallImpl
    have hW := hWr I hI
    have hX : 2 ≤ c + k + 2 := by omega
    have hnatImpl : a * c + δ * (θ + 1) * c + c * (θ + 1) + c * (θ + 1) ≤ (c + k + 2) ^ 5 := by
      have hAddEqBy_34 : δ * (θ + 1) ≤ θ + 1 := by
        calc δ * (θ + 1) ≤ 1 * (θ + 1) := Nat.mul_le_mul_right _ hδ1
          _ = θ + 1 := one_mul _
      have h1 : a * c ≤ (c + k + 2) * (c + k + 2) := Nat.mul_le_mul (by omega) (by omega)
      have h2 : δ * (θ + 1) * c ≤ (c + k + 2) * (c + k + 2) := Nat.mul_le_mul (by omega) (by omega)
      have h3 : c * (θ + 1) ≤ (c + k + 2) * (c + k + 2) := Nat.mul_le_mul (by omega) (by omega)
      have h4 : 4 ≤ (c + k + 2) ^ 3 :=
        calc 4 ≤ 2 ^ 3 := by norm_num
          _ ≤ (c + k + 2) ^ 3 := Nat.pow_le_pow_left hX 3
      calc a * c + δ * (θ + 1) * c + c * (θ + 1) + c * (θ + 1)
          ≤ 4 * ((c + k + 2) * (c + k + 2)) := by omega
        _ ≤ (c + k + 2) ^ 3 * ((c + k + 2) * (c + k + 2)) := Nat.mul_le_mul_right _ h4
        _ = (c + k + 2) ^ 5 := by ring
    have hcWImpl : (c : ℝ) * (((Finsupp.weight (fun z : elimInr fun _ : κ => m + 1 => p ^ z.1.2) I :
        ℕ) : ℝ) /
        (p : ℝ) ^ m) ≤ (c : ℝ) * (θ + 1) := mul_le_mul_of_nonneg_left hW (by positivity)
    have hPowIdentity_27 : ((a * c + δ * (θ + 1) * c + c * (θ + 1) + c * (θ + 1) : ℕ) : ℝ) ≤
        (((c + k + 2) ^ 5 : ℕ) : ℝ) := by exact_mod_cast hnatImpl
    push_cast at hPowIdentity_27 hcWImpl ⊢
    linarith
  · intro J I hJI
    simp only
    split_ifs with hI
    swap
    · rw [mul_zero]; exact Submodule.zero_mem _
    rw [Finset.mul_sum]
    refine Submodule.sum_mem _ fun J' _ => ?_
    by_cases h2 : ev K _ (fun q => Y q.1 q.2) (ExpSpanBoundCondition J' I) = 0
    · rw [h2, mul_zero, mul_zero]; exact Submodule.zero_mem _
    have hle := hIndexEqBy J' I h2
    obtain ⟨-, hP⟩ := argumentInProof_10 p m Γ δ ((θ + 1) * p ^ m + 1) K S ι e u u₁ J J' hΓ hδ1 hn2 hu₁
    have hP1 := hP (p ^ m) (by omega)
    have hdivImpl : (((p ^ m : ℕ) : ℝ) / (p : ℝ) ^ m) = 1 := by
      push_cast
      exact div_self (ne_of_gt hPowIdentity_61)
    rw [hdivImpl] at hP1
    set F := Sum.elim (Sum.elim (fun o : Option ι => o.elim u u') t) y with hF
    have hgen := (hS p K (m + 1) _ S F).2.2.2.1
    have huF : OfEquivEquivCondition p K (m + 1) F ((1 : ℕ) : ℝ) u := by
      simpa [hF] using hgen (Sum.inl (Sum.inl none))
    have overInProof_24 := (hS p K (m + 1) _ S F).2.2.2.2.2.2.2 Unit (fun _ => u) 1 _ (fun _ => huF) hP1
    have hFinsuppMembershipIdentity := finsuppMembership_3 (m := m) (w := F) (C := 1) hS Y
      (fun o a => by rw [hY]; simpa [hF] using hgen (Sum.inr (o, a))) I (ExpSpanBoundCondition J' I)
      fun b hb k => (hIndex_5 J' I b hb).2.1 k
    have hallImpl := (hS p K (m + 1) _ S F).2.2.1 _ _ _ _ overInProof_24 hFinsuppMembershipIdentity
    rw [← mul_assoc]
    refine (hS p K (m + 1) _ S F).1 ?_ hallImpl
    have hW := hWr I hI
    have hnatImpl : θ + 2 ≤ (k + 2) ^ 5 := le_trans (by omega) (Nat.le_self_pow (by norm_num) (k + 2))
    have hPowIdentity_27 : ((θ + 2 : ℕ) : ℝ) ≤ (((k + 2) ^ 5 : ℕ) : ℝ) := by exact_mod_cast hnatImpl
    push_cast at hPowIdentity_27 ⊢
    linarith

end Arithmetic.FixedDegree

end

noncomputable section
namespace Arithmetic.FixedDegree
open MvPolynomial ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials Arithmetic.V Arithmetic.V.GrowthSteps
open Arithmetic.V.UniformlyEncardCondition (submoduleInProof_17 OfEquivEquivCondition)

namespace PrimeCharPCondition_71

variable {p : ℕ} [Fact p.Prime] {K S η : Type} [Field K] [CommRing S] [Algebra K S] {n : ℕ}
  {w : η → WittVector p S}

theorem monotoneInProof_3 {r r' : ℝ} (h : r ≤ r') : submoduleInProof_17 p K n w r ≤ submoduleInProof_17 p K n w r' :=
  Submodule.map_mono fun _ hQ => depIffSupport.2 fun a ha => (depIffSupport.1 hQ a ha).trans h

theorem submoduleZeroMemMem : (1 : S) ∈ submoduleInProof_17 p K n w 0 := by
  have h := powMemDep (Submodule.zero_mem (submoduleDep p (fun _ : η => n) K 1 0)) 0
  rw [pow_zero, Nat.cast_zero, zero_mul] at h
  exact ⟨1, h, map_one (ev K _ w)⟩

theorem mulMemAdd {r r' : ℝ} {y z : S} (hy : y ∈ submoduleInProof_17 p K n w r)
    (hz : z ∈ submoduleInProof_17 p K n w r') :
    y * z ∈ submoduleInProof_17 p K n w (r + r') := by
  obtain ⟨Q, hQ, rfl⟩ := hy
  obtain ⟨R, hR, rfl⟩ := hz
  exact ⟨Q * R, mulMemDep hQ hR, map_mul (ev K _ w) Q R⟩

variable (p K n w)

def submoduleMvPolynomial_13 (σ : Type) (r : ℝ) : Submodule K (MvPolynomial σ S) where
  carrier := {g | ∀ I, g.coeff I ∈ submoduleInProof_17 p K n w r}
  add_mem' := fun hg hh I => by
    simpa [AddMonoidAlgebra.coeff_add] using Submodule.add_mem _ (hg I) (hh I)
  zero_mem' := fun I => by simp [AddMonoidAlgebra.coeff_zero]
  smul_mem' := fun a g hg I => by rw [coeff_smul]; exact Submodule.smul_mem _ a (hg I)

variable {p K n w} {σ : Type}

theorem monotoneLe_3 {r r' : ℝ} (h : r ≤ r') : submoduleMvPolynomial_13 p K n w σ r ≤ submoduleMvPolynomial_13 p K n w σ r' :=
  fun _ hg I => monotoneInProof_3 h (hg I)

theorem mvPolynomialMembership_50 : (1 : MvPolynomial σ S) ∈ submoduleMvPolynomial_13 p K n w σ 0 := fun I => by
  classical
  rw [coeff_one]
  split_ifs
  · exact submoduleZeroMemMem
  · exact Submodule.zero_mem _

omit [Fact p.Prime] in
theorem mvPolynomialMembership_37 {r : ℝ} {s : S} (hs : s ∈ submoduleInProof_17 p K n w r) :
    (C s : MvPolynomial σ S) ∈ submoduleMvPolynomial_13 p K n w σ r :=
  fun I => by
    classical
    rw [coeff_C]
    split_ifs
    · exact hs
    · exact Submodule.zero_mem _

theorem mvPolynomialMembership_38 (v : σ) : (X v : MvPolynomial σ S) ∈ submoduleMvPolynomial_13 p K n w σ 0 := fun I => by
  classical
  rw [coeff_X]
  split_ifs
  · exact submoduleZeroMemMem
  · exact Submodule.zero_mem _

theorem mulMemAdd_21 {r r' : ℝ} {g h : MvPolynomial σ S} (hg : g ∈ submoduleMvPolynomial_13 p K n w σ r)
    (hh : h ∈ submoduleMvPolynomial_13 p K n w σ r') : g * h ∈ submoduleMvPolynomial_13 p K n w σ (r + r') := fun I => by
  classical
  rw [coeff_mul]
  exact Submodule.sum_mem _ fun x _ => mulMemAdd (hg x.1) (hh x.2)

theorem powMemMul_10 {r : ℝ} {g : MvPolynomial σ S} (hg : g ∈ submoduleMvPolynomial_13 p K n w σ r) (k : ℕ) :
    g ^ k ∈ submoduleMvPolynomial_13 p K n w σ (k * r) := by
  induction k with
  | zero => simpa using mvPolynomialMembership_50
  | succ k ih =>
    rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
    exact mulMemAdd_21 ih hg

theorem prodMemSum_6 {ι : Type} (s : Finset ι) (g : ι → MvPolynomial σ S) (r : ι → ℝ)
    (hg : ∀ i ∈ s, g i ∈ submoduleMvPolynomial_13 p K n w σ (r i)) : ∏ i ∈ s,
        g i ∈ submoduleMvPolynomial_13 p K n w σ (∑ i ∈ s, r i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using mvPolynomialMembership_50
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact mulMemAdd_21 (hg i (Finset.mem_insert_self i s))
      (ih fun i' hi' => hg i' (Finset.mem_insert_of_mem hi'))

theorem aevalMemMul {τ : Type} (F : MvPolynomial τ ℤ) (f : τ → MvPolynomial σ S)
    (wt : τ → ℕ) {D : ℕ}
    (t : ℝ) (hF : IsWeightedHomogeneous wt F D)
    (hf : ∀ v ∈ F.vars, f v ∈ submoduleMvPolynomial_13 p K n w σ (wt v * t)) :
    aeval f F ∈ submoduleMvPolynomial_13 p K n w σ (D * t) := by
  rw [aeval_def, eval₂_eq]
  refine Submodule.sum_mem _ fun a ha => ?_
  rw [eq_intCast, ← zsmul_eq_mul]
  refine zsmul_mem ?_ _
  have hprodImpl := prodMemSum_6 a.support (fun i => f i ^ a i) (fun i => a i * (wt i * t))
    fun i hi => powMemMul_10 (hf i ((mem_vars_iff_mem_support i).2 ⟨a, ha, hi⟩)) (a i)
  refine monotoneLe_3 (le_of_eq ?_) hprodImpl
  rw [← hF (mem_support_iff.mp ha), Finsupp.weight_apply, Finsupp.sum, Nat.cast_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [smul_eq_mul, Nat.cast_mul]
  ring

variable (p K n w σ)

def CoeffCondition (N c : ℕ) (t : ℝ) (A : WittVector p (MvPolynomial σ S)) : Prop :=
  ∀ j < N, A.coeff j ∈ submoduleMvPolynomial_13 p K n w σ ((c * p ^ j : ℕ) * t)

variable {p K n w σ}

theorem CoeffCondition.add {N c : ℕ} {t : ℝ} {A B : WittVector p (MvPolynomial σ S)}
    (hA : CoeffCondition p K n w σ N c t A)
    (hB : CoeffCondition p K n w σ N c t B) : CoeffCondition p K n w σ N c t (A + B) := fun j hj => by
  rw [WittVector.add_coeff]
  refine aevalMemMul _ _ _ t (Arithmetic.WittVectorMethod.ExplicitInequalitiesImpl.Loc.isWeightedHomogeneousWittVector_2 p c j) ?_
  rintro ⟨b, i⟩ hvImpl
  have hi : i < N := lt_of_lt_of_le (Finset.mem_range.1
      (Finset.mem_product.1 (WittVector.wittAdd_vars p j hvImpl)).2)
    (Nat.succ_le_of_lt hj)
  fin_cases b
  · simpa [Arithmetic.WittVectorMethod.ExplicitInequalitiesImpl.Loc.arithmeticAllDegreesForm_10] using hA i hi
  · simpa [Arithmetic.WittVectorMethod.ExplicitInequalitiesImpl.Loc.arithmeticAllDegreesForm_10] using hB i hi

theorem CoeffCondition.mul {N c : ℕ} {t : ℝ} {A B : WittVector p (MvPolynomial σ S)}
    (hA : CoeffCondition p K n w σ N c t A)
    (hB : CoeffCondition p K n w σ N 0 t B) : CoeffCondition p K n w σ N c t (A * B) := fun j hj => by
  rw [WittVector.mul_coeff]
  have h := Arithmetic.WittVectorMethod.ExplicitInequalitiesImpl.Loc.isWeightedHomogeneousWittVector p c 0 j
  rw [add_zero] at h
  refine aevalMemMul _ _ _ t h ?_
  rintro ⟨b, i⟩ hvImpl
  have hi : i < N := lt_of_lt_of_le (Finset.mem_range.1
      (Finset.mem_product.1 (WittVector.wittMul_vars p j hvImpl)).2)
    (Nat.succ_le_of_lt hj)
  fin_cases b
  · simpa [Arithmetic.WittVectorMethod.ExplicitInequalitiesImpl.Loc.arithmeticAllDegreesForm_10] using hA i hi
  · simpa [Arithmetic.WittVectorMethod.ExplicitInequalitiesImpl.Loc.arithmeticAllDegreesForm_10] using hB i hi

theorem CoeffCondition.mprInProof {N c : ℕ} {t : ℝ} {ι : Type} (s : Finset ι)
    (A : ι → WittVector p (MvPolynomial σ S))
    (hA : ∀ i ∈ s, CoeffCondition p K n w σ N c t (A i)) : CoeffCondition p K n w σ N c t (∑ i ∈ s, A i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro j _
    rw [Finset.sum_empty, WittVector.zero_coeff]
    exact Submodule.zero_mem _
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (hA i (Finset.mem_insert_self i s)).add
        (ih fun i' hi' => hA i' (Finset.mem_insert_of_mem hi'))

end PrimeCharPCondition_71

open PrimeCharPCondition_71 in
theorem wittVectorCoeffCondition : PrimeCharPCondition_71 := by
  intro p _ m c d K S ι κ η _ _ _ _ _ x ν w Q I hQ hx hν
  classical
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = p / p ^ (m + 1) := ⟨_, rfl⟩
  have hmapImpl : ∀ (a : WittVector p S) (c' : ℕ), OfEquivEquivCondition p K (m + 1) w c' a →
      CoeffCondition p K (m + 1) w (elimInr fun _ : κ => m + 1) (m + 1) c' t (WittVector.map C a) := by
    intro a c' ha j hj
    have e : ((c' * p ^ j : ℕ) : ℝ) * t = c' * p ^ (j + 1) / p ^ (m + 1) := by
      rw [ht]; push_cast; ring
    rw [WittVector.map_coeff, e]
    exact mvPolynomialMembership_37 (ha j hj)
  have huni : ∀ k, CoeffCondition p K (m + 1) w (elimInr fun _ : κ => m + 1) (m + 1) 0 t
      (aevalIdentity p (fun _ : κ => m + 1) S k) := by
    intro k j hj
    simp only [aevalIdentity, WittVector.coeff_mk, hj, ↓reduceDIte]
    simpa using mvPolynomialMembership_38 (p := p) (K := K) (n := m + 1) (w := w) _
  have hX : ∀ l, CoeffCondition p K (m + 1) w (elimInr fun _ : κ => m + 1) (m + 1) c t
      (WittVector.map C (x l) + ∑ k, WittVector.map C (ν l k) * aevalIdentity p (fun _ : κ => m + 1) S k) :=
          fun l =>
    (hmapImpl _ _ (hx l)).add (CoeffCondition.mprInProof _ _ fun k _ => (hmapImpl _ _ (hν l k)).mul (huni k))
  suffices h : filterInProof_3 p m x ν Q ∈ submoduleMvPolynomial_13 p K (m + 1) w (elimInr fun _ : κ => m + 1)
      ((c * d : ℕ) : ℝ) from h I
  unfold filterInProof_3 ev
  rw [aeval_def, eval₂_eq]
  refine Submodule.sum_mem _ fun a ha => ?_
  rw [← Algebra.smul_def]
  refine Submodule.smul_mem _ _ ?_
  have hprodImpl := prodMemSum_6 a.support _ (fun v => a v * ((c * p ^ v.1.2 : ℕ) * t))
    fun v _ => powMemMul_10 (hX v.1.1 v.1.2 v.2) (a v)
  refine monotoneLe_3 ?_ hprodImpl
  have hdegImpl := depIffSupport.1 hQ a ha
  calc ∑ v ∈ a.support, (a v : ℝ) * ((c * p ^ v.1.2 : ℕ) * t) = c * asIdealEqP p 1 a := by
        rw [asIdealEqP, Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [ht]
        simp only [natDegreeBound, Pi.one_apply, Nat.cast_mul, Nat.cast_pow]
        ring
    _ ≤ c * d := mul_le_mul_of_nonneg_left hdegImpl (Nat.cast_nonneg c)
    _ = ((c * d : ℕ) : ℝ) := by push_cast; ring

end Arithmetic.FixedDegree

end
