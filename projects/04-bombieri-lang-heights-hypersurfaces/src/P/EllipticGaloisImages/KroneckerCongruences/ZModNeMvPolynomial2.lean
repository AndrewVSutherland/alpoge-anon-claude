module
public import P.EllipticGaloisImages.KroneckerCongruences.AddSubgroupGtOfComplex
public import P.EllipticGaloisImages.KroneckerCongruences.CoeffCondition8Mul
public import P.EllipticGaloisImages.KroneckerCongruences.PowIdentity

@[expose] public section
namespace Corollaries

open UpperHalfPlane

theorem zModNeMvPolynomial_2 (hE : PrimeZModCondition) (hG : PrimeZModCondition_5) (k : Fin 3)
    (p l : ℕ) [Fact p.Prime] (hl : l.Prime) (hlpImpl : l ≠ p) :
    CoeffCondition_8 p (addSubgroupInProof_11 (subringInProof_6 p) l) fun τ =>
      (MvPolynomial.X none - ∑ a ∈ Finset.univ.filter (fun a : Fin 2 → ZMod p => a ≠ 0),
          MvPolynomial.X (some a) * MvPolynomial.C (periodPair_16 k p
            (((matrixInProof_134 l none).map ((↑) : ℤ → ZMod p)).mulVec a) (ofComplexInProof l none τ))) -
        (MvPolynomial.X none - ∑ a ∈ Finset.univ.filter (fun a : Fin 2 → ZMod p => a ≠ 0),
          MvPolynomial.X (some a) * MvPolynomial.C (periodPair_16 k p a τ ^ l)) := by
  have hOutIdentity_5 : 0 < p := (Fact.out : p.Prime).pos
  have hLogEqLogLeSubOneOfPos_2 : ((l : ℕ) : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    intro h
    exact hlpImpl ((Nat.prime_dvd_prime_iff_eq Fact.out hl).mp h).symm
  obtain ⟨σ, hσ⟩ := powIdentity_71 p l ((Nat.coprime_primes hl Fact.out).mpr hlpImpl)
  have hσ' : σ (zModStdAddChar p) = zModStdAddChar p ^ ((l : ZMod p)).val := by
    rw [hσ, ZMod.val_natCast]
    refine pow_eq_pow_mod l ?_
    rw [zModStdAddChar, ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_one, ZMod.natCast_self,
      AddChar.map_zero_eq_one]
  have hmul : ∀ a : Fin 2 → ZMod p,
      ((matrixInProof_134 l none).map ((↑) : ℤ → ZMod p)).mulVec a = ![(l : ZMod p) * a 0, a 1] := by
    intro a
    funext i
    fin_cases i <;> simp [matrixInProof_134, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have key : ∀ a ∈ Finset.univ.filter (fun a : Fin 2 → ZMod p => a ≠ 0),
      CorollariesCondition_10 p (addSubgroupInProof_11 (subringInProof_6 p) l) fun τ =>
        periodPair_16 k p a τ ^ l -
          periodPair_16 k p ![(l : ZMod p) * a 0, a 1] (ofComplexInProof l none τ) := by
    intro a ha
    have ha : a ≠ 0 := (Finset.mem_filter.mp ha).2
    have ha' : ![(l : ZMod p) * a 0, a 1] ≠ 0 := by
      intro h
      apply ha
      funext i
      have h0 := congrFun h 0
      have h1 := congrFun h 1
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Pi.zero_apply] at h0 h1
      fin_cases i
      · exact (mul_eq_zero.mp h0).resolve_left hLogEqLogLeSubOneOfPos_2
      · exact h1
    obtain ⟨β, hβ, hf⟩ := hE k p a ha
    obtain ⟨β', -, hf'⟩ := hE k p _ ha'
    have hββ' : (fun n => σ (β n)) = β' :=
      funext (hG k p a (l : ZMod p) σ β β' ha hLogEqLogLeSubOneOfPos_2 hσ' hf hf')
    exact CorollariesCondition_10.addSubgroupGtOfComplex p l hl hσ hβ hf (hββ' ▸ hf')
  have H : CoeffCondition_8 p (addSubgroupInProof_11 (subringInProof_6 p) l) fun τ =>
      ∑ a ∈ Finset.univ.filter (fun a : Fin 2 → ZMod p => a ≠ 0),
        MvPolynomial.X (some a) * MvPolynomial.C (periodPair_16 k p a τ ^ l -
          periodPair_16 k p ![(l : ZMod p) * a 0, a 1] (ofComplexInProof l none τ)) :=
    CoeffCondition_8.mprInProof _ fun a ha => CoeffCondition_8.mul hOutIdentity_5
      (fun _ hx _ hy => mulMembership_12 hx hy) (toAddSubgroupGtMvPolynomial _)
      (mvPolynomialGt_6 (key a ha))
  convert H using 1
  funext τ
  simp only [hmul, map_sub, mul_sub, Finset.sum_sub_distrib]
  ring

end Corollaries
