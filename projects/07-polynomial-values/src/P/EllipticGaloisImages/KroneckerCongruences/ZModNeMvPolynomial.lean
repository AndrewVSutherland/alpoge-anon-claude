module
public import P.EllipticGaloisImages.KroneckerCongruences.SubringGtMvPolynomial
public import P.EllipticGaloisImages.KroneckerCongruences.ZModEqPeriodPair
public import P.EllipticGaloisImages.KroneckerCongruences.PowIdentity
public import P.EllipticGaloisImages.KroneckerCongruences.AddGtSub

@[expose] public section
namespace Corollaries

open UpperHalfPlane

private lemma powEqZMod_2 (p : ℕ) [NeZero p] (n : ℕ) :
    zModStdAddChar p ^ n = ZMod.stdAddChar (n : ZMod p) := by
  rw [zModStdAddChar, ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_one]

private lemma zModNeZero_18 {p l : ℕ} [Fact p.Prime] (hl : l.Prime) (hlpImpl : l ≠ p) :
    (l : ZMod p) ≠ 0 := by
  rw [Ne, ZMod.natCast_eq_zero_iff]
  exact fun h => hlpImpl ((Nat.prime_dvd_prime_iff_eq Fact.out hl).mp h).symm

private lemma mulNeZero_6 {p : ℕ} [Fact p.Prime] {u : ZMod p} (hu : u ≠ 0)
    {a : Fin 2 → ZMod p} (ha : a ≠ 0) : ![a 0, u * a 1] ≠ 0 := by
  intro h
  apply ha
  have h0 : a 0 = 0 := by simpa using congrFun h 0
  have h1 : a 1 = 0 := by simpa [hu] using congrFun h 1
  funext i
  fin_cases i <;> simp [h0, h1]

theorem zModNeMvPolynomial (hW : PrimeZModCondition_2) (hE : PrimeZModCondition)
    (hG : PrimeZModCondition_5) (k : Fin 3) (p l : ℕ) [Fact p.Prime] (hl : l.Prime) (hlpImpl : l ≠ p) :
    CoeffCondition_8 p (addSubgroupInProof_11 (subringInProof_6 p) l) fun τ =>
      ∏ b : Fin l, (MvPolynomial.X none -
        ∑ a ∈ Finset.univ.filter (fun a : Fin 2 → ZMod p => a ≠ 0),
          MvPolynomial.X (some a) * MvPolynomial.C (periodPair_16 k p
            (((matrixInProof_134 l (some b)).map ((↑) : ℤ → ZMod p)).mulVec a) (ofComplexInProof l (some b) τ))) -
        (MvPolynomial.X none ^ l - ∑ a ∈ Finset.univ.filter (fun a : Fin 2 → ZMod p => a ≠ 0),
          MvPolynomial.X (some a) ^ l * MvPolynomial.C (periodPair_16 k p ((l : ZMod p) • a) τ)) := by
  classical
  have hu : (l : ZMod p) ≠ 0 := zModNeZero_18 hl hlpImpl
  obtain ⟨e, he⟩ := zModEqPeriodPair_2 hW k p l hl hlpImpl
  obtain ⟨σ, hσ⟩ := powIdentity_71 p l
    ((Nat.coprime_primes hl Fact.out).mpr hlpImpl)
  have hσ' : σ (zModStdAddChar p) = zModStdAddChar p ^ (l : ZMod p).val := by
    rw [hσ, powEqZMod_2, powEqZMod_2, ZMod.natCast_zmod_val]
  have hex : ∀ a : Fin 2 → ZMod p, ∃ β : ℕ → ℂ, a ≠ 0 → (∀ n, β n ∈ subringInProof_6 p) ∧
      SummableExpCondition p p (periodPair_16 k p ![a 0, (l : ZMod p) * a 1]) β := by
    intro a
    by_cases ha : a = 0
    · exact ⟨0, fun h => (h ha).elim⟩
    · obtain ⟨β, hβ, effectiveForm_25⟩ := hE k p _ (mulNeZero_6 hu ha)
      exact ⟨β, fun _ => ⟨hβ, effectiveForm_25⟩⟩
  choose c hc using hex
  have hl1Impl : 1 ≤ l := hl.one_lt.le
  have hA : p + (l - 1) * p = l * p := by
    have hl' : l = l - 1 + 1 := by omega
    conv_rhs => rw [hl']
    ring
  let c' : (Fin 2 → ZMod p) → ℕ → ℂ := fun a n =>
    if (l - 1) * p ≤ n then c a (n - (l - 1) * p) else 0
  have hc' : ∀ a ∈ (Finset.univ.filter (fun a : Fin 2 → ZMod p => a ≠ 0)),
      ∀ n, c' a n ∈ subringInProof_6 p := by
    intro a ha n
    have ha' : a ≠ 0 := (Finset.mem_filter.mp ha).2
    simp only [c']
    split_ifs
    · exact (hc a ha').1 _
    · exact (subringInProof_6 p).zero_mem
  have hF : ∀ a ∈ (Finset.univ.filter (fun a : Fin 2 → ZMod p => a ≠ 0)),
      SummableExpCondition p (l * p) (periodPair_16 k p ![a 0, (l : ZMod p) * a 1]) (c' a) := by
    intro a ha
    have h := ((hc a (Finset.mem_filter.mp ha).2).2).addGtSub ((l - 1) * p)
    rwa [hA] at h
  have hH : ∀ a ∈ (Finset.univ.filter (fun a : Fin 2 → ZMod p => a ≠ 0)),
      SummableExpCondition p (l * p) (periodPair_16 k p ((l : ZMod p) • a))
      fun n => σ (c' a n) := by
    intro a ha
    have ha' : a ≠ 0 := (Finset.mem_filter.mp ha).2
    obtain ⟨β, -, effectiveForm_25⟩ := hE k p ((l : ZMod p) • a) (smul_ne_zero hu ha')
    have periodPair : ![(l : ZMod p) * ![a 0, (l : ZMod p) * a 1] 0, ![a 0, (l : ZMod p) * a 1] 1] =
        (l : ZMod p) • a := by
      funext i
      fin_cases i <;> simp
    have hMem_20 := hG k p ![a 0, (l : ZMod p) * a 1] (l : ZMod p) σ (c a) β
      (mulNeZero_6 hu ha') hu hσ' (hc a ha').2 (by rw [periodPair]; exact effectiveForm_25)
    have h0 : SummableExpCondition p p (periodPair_16 k p ((l : ZMod p) • a)) fun n => σ (c a n) := by
      simp only [hMem_20]
      exact effectiveForm_25
    have h := h0.addGtSub ((l - 1) * p)
    rw [hA] at h
    convert h using 2 with n
    simp only [c']
    split_ifs <;> simp
  have key := subringGtMvPolynomial_2 p l hl hσ _ hc' hF hH
  convert key using 3 with τ
  refine Fintype.prod_equiv e _ _ fun b => ?_
  refine congrArg (HSub.hSub _) (Finset.sum_congr rfl fun a _ => ?_)
  simp only [periodPair_16, he]

end Corollaries
