module
public import P.EllipticGaloisImages.KroneckerCongruences.CorollariesCondition10Mul
public import P.EllipticGaloisImages.KroneckerCongruences.PowMemSubring
public import P.EllipticGaloisImages.KroneckerCongruences.OfComplexGt

@[expose] public section
namespace Corollaries

open UpperHalfPlane PowerSeries

private theorem MDiffHasSumCondition.addGtCoeff {p A B : ℕ} [Fact p.Prime] {f g : ℍ → ℂ} {φ ψ : ℂ⟦X⟧}
    (hf : MDiffHasSumCondition p A f fun n => coeff n φ) (hg : MDiffHasSumCondition p B g fun n => coeff n ψ) :
    MDiffHasSumCondition p (A + B) (fun τ => f τ * g τ) fun n => coeff n (φ * ψ) := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  refine ⟨hf.1.mul hg.1, fun τ => ?_⟩
  have h1 := hf.summableGtCoeff hp τ
  have h2 := hg.summableGtCoeff hp τ
  have H := (summable_norm_sum_mul_antidiagonal_of_summable_norm h1 h2).of_norm.hasSum
  rw [← tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm h1 h2, (hf.2 τ).tsum_eq,
    (hg.2 τ).tsum_eq] at H
  convert H using 1
  · funext n
    beta_reduce
    rw [coeff_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun kl existsDenCast => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at existsDenCast
    rw [← existsDenCast, pow_add]
    ring
  · rw [pow_add]
    ring

private theorem MDiffHasSumCondition.powGtCoeff {p A : ℕ} [Fact p.Prime] {f : ℍ → ℂ} {β : ℕ → ℂ}
    (hf : MDiffHasSumCondition p A f β) (k : ℕ) :
    MDiffHasSumCondition p (k * A) (fun τ => f τ ^ k) fun n => coeff n (mk β ^ k) := by
  have hf' : MDiffHasSumCondition p A f fun n => coeff n (mk β) := by simpa only [coeff_mk] using hf
  induction k with
  | zero =>
    refine ⟨hf.1.pow 0, fun τ => ?_⟩
    simp only [pow_zero, zero_mul, mul_one, coeff_one]
    convert hasSum_ite_eq 0 (1 : ℂ) using 1
    funext n
    split_ifs <;> simp_all
  | succ k ih =>
    have := ih.addGtCoeff hf'
    simpa only [← pow_succ, ← add_one_mul] using this

private theorem coeffMemIdeal_5 {R : Type*} [CommRing R] {l : ℕ} (hl : l.Prime)
    (φ : R⟦X⟧) (n : ℕ) :
    coeff n (φ ^ l) - (if l ∣ n then coeff (n / l) φ ^ l else 0) ∈ Ideal.span {(l : R)} := by
  by_cases hu : IsUnit (l : R)
  · rw [Ideal.span_singleton_eq_top.2 hu]
    exact Submodule.mem_top
  have := Fact.mk hl
  have := CharP.quotient R l hu
  set I := Ideal.span {(l : R)}
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, sub_eq_zero]
  set ψ := map (Ideal.Quotient.mk I) φ
  set g := trunc n.succ ψ
  have h1 : Ideal.Quotient.mk I (coeff n (φ ^ l)) = (g ^ l).coeff n := by
    rw [← coeff_map, map_pow, ← coeff_coe_trunc_of_lt n.lt_succ_self, ← trunc_trunc_pow,
      coeff_coe_trunc_of_lt n.lt_succ_self, ← Polynomial.coe_pow, Polynomial.coeff_coe]
  rw [h1, ← Polynomial.map_frobenius_expand l g, Polynomial.coeff_map,
    Polynomial.coeff_expand hl.pos]
  split_ifs with h
  · rw [frobenius_def, map_pow, ← Polynomial.coeff_coe,
      coeff_coe_trunc_of_lt (Nat.lt_succ_of_le (Nat.div_le_self n l)), coeff_map]
  · rw [map_zero, map_zero]

private theorem addSubgroupMembership_11 {S : Subring ℂ} {l : ℕ} {r : S}
    (h : r ∈ Ideal.span {(l : S)}) : (r : ℂ) ∈ addSubgroupInProof_11 S l := by
  obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 h
  exact ⟨c, c.2, by push_cast; ring⟩

theorem CorollariesCondition_10.addSubgroupGtOfComplex (p l : ℕ) [Fact p.Prime] (hl : l.Prime)
    {σ : ℂ ≃+* ℂ} (hσ : σ (zModStdAddChar p) = zModStdAddChar p ^ l) {A : ℕ} {f f' : ℍ → ℂ}
    {β : ℕ → ℂ} (hβ : ∀ n, β n ∈ subringInProof_6 p) (hf : MDiffHasSumCondition p A f β)
    (hf' : MDiffHasSumCondition p A f' fun n => σ (β n)) :
    CorollariesCondition_10 p (addSubgroupInProof_11 (subringInProof_6 p) l) fun τ => f τ ^ l - f' (ofComplexInProof l none τ) := by
  set S := subringInProof_6 p
  have hg := hf.powGtCoeff l
  have hg' := hf'.ofComplexGt hl.pos
  refine ⟨l * A, fun n => coeff n (mk β ^ l) - if l ∣ n then σ (β (n / l)) else 0, fun n => ?_,
    hg.1.sub hg'.1, fun τ => ?_⟩
  · set β' : ℕ → S := fun m => ⟨β m, hβ m⟩
    have hmkImpl : mk β = map S.subtype (mk β') := by
      ext m
      simp [β']
    have hc : coeff n (mk β ^ l) = ((coeff n (mk β' ^ l) : S) : ℂ) := by
      rw [hmkImpl, ← map_pow, coeff_map]
      rfl
    have hmem := addSubgroupMembership_11 (coeffMemIdeal_5 hl (mk β') n)
    beta_reduce
    rw [hc]
    split_ifs with h
    · obtain ⟨d, hd, hde⟩ := powMemSubring hl hσ (hβ (n / l))
      simp only [h, ite_true, coeff_mk] at hmem
      obtain ⟨e, he, hee⟩ := hmem
      push_cast at hee
      refine ⟨e - d, S.sub_mem he hd, ?_⟩
      linear_combination hee - hde
    · simpa [h] using hmem
  · convert (hg.2 τ).sub (hg'.2 τ) using 1
    · funext n
      ring
    · ring

end Corollaries
