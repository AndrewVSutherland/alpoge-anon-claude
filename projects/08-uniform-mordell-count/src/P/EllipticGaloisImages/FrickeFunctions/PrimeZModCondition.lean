module
public import P.EllipticGaloisImages.AuxiliaryFunctionBounds.RealCondition

@[expose] public section

namespace Corollaries

open UpperHalfPlane Matrix Real
open scoped MatrixGroups NNReal

noncomputable def periodPair_3 (τ : ℍ) : PeriodPair where
  ω₁ := 1
  ω₂ := τ
  indep := by
    refine LinearIndependent.pair_iff.2 fun s t h => ?_
    have h2 := congrArg Complex.im h
    have h1 := congrArg Complex.re h
    simp only [Complex.real_smul, mul_one, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
      coe_re, Complex.ofReal_im, coe_im, zero_mul, sub_zero, Complex.zero_re, Complex.add_im,
      Complex.mul_im, add_zero, zero_add, Complex.zero_im, mul_eq_zero] at h1 h2
    have ht : t = 0 := by
      rcases h2 with h2 | h2
      · exact h2
      · exact absurd h2 τ.im_pos.ne'
    subst ht
    simpa using h1

noncomputable def elimCexp (p : ℕ) (v : Fin 2 → ZMod p) (τ : ℍ) : ℂ :=
  (((v 0).val : ℂ) - ((v 1).val : ℂ) * τ) / p

noncomputable def periodPair_6 (τ : ℍ) : ℂ := 12 * (periodPair_3 τ).g₂

noncomputable def periodPair_8 (τ : ℍ) : ℂ := 216 * (periodPair_3 τ).g₃

noncomputable def periodPair_5 (τ : ℍ) : ℂ := (periodPair_6 τ ^ 3 - periodPair_8 τ ^ 2) / 1728

noncomputable def periodPair_7 (τ : ℍ) : ℂ := periodPair_6 τ ^ 3 / periodPair_5 τ

noncomputable def periodPairWeierstrassP (p : ℕ) (v : Fin 2 → ZMod p) (τ : ℍ) : ℂ :=
  (periodPair_3 τ).weierstrassP (elimCexp p v τ)

noncomputable def periodPair_2 (k : Fin 3) (p : ℕ) (v : Fin 2 → ZMod p) (τ : ℍ) : ℂ :=
  match k with
  | 0 => periodPair_6 τ * periodPair_8 τ * periodPairWeierstrassP p v τ / periodPair_5 τ
  | 1 => periodPair_6 τ ^ 2 * periodPairWeierstrassP p v τ ^ 2 / periodPair_5 τ
  | 2 => periodPair_8 τ * periodPairWeierstrassP p v τ ^ 3 / periodPair_5 τ

def corollariesInProof_2 (k : Fin 3) (p : ℕ) : ℕ := (12 * p) ^ (k.val + 1)

noncomputable def zModStdAddChar (p : ℕ) [NeZero p] : ℂ := ZMod.stdAddChar (1 : ZMod p)

noncomputable def periodPair_9 (p : ℕ) (a b : Fin 2 → ZMod p) (τ : ℍ) : ℂ :=
  (periodPairWeierstrassP p a τ - periodPairWeierstrassP p b τ) ^ 12 / periodPair_5 τ ^ 2

def CorollariesCondition : Prop :=
  (∀ z : ℂ, ∃ τ : ℍ, modularFormDiscriminant τ = z) ∧ ∀ τ₁ τ₂ : ℍ, modularFormDiscriminant τ₁ = modularFormDiscriminant τ₂ ↔ ∃ g : SL(2, ℤ), g • τ₁ = τ₂

def AnalyticOrderAtOfComplexCondition : Prop :=
  ∀ τ₀ : ℍ, analyticOrderAt (fun z : ℂ => modularFormDiscriminant (ofComplex z) - modularFormDiscriminant τ₀) (τ₀ : ℂ) =
    if modularFormDiscriminant τ₀ = 0 then 3 else if modularFormDiscriminant τ₀ = 1728 then 2 else 1

def ModularGroupLogCondition : Prop :=
  ∀ τ ∈ ModularGroup.fd, |log⁺ ‖modularFormDiscriminant τ‖ - 2 * π * τ.im| ≤ 100

def PeriodPairCondition : Prop := ∀ τ : ℍ, periodPair_7 τ = modularFormDiscriminant τ

def PrimeZModCondition_2 : Prop :=
  ∀ (k : Fin 3) (p : ℕ) [Fact p.Prime] (g : SL(2, ℤ)) (v : Fin 2 → ZMod p) (τ : ℍ),
    periodPair_2 k p ((g.1.map ((↑) : ℤ → ZMod p)).mulVec v) (g • τ) = periodPair_2 k p v τ

def PrimeZModCondition : Prop :=
  ∀ (k : Fin 3) (p : ℕ) [Fact p.Prime] (v : Fin 2 → ZMod p), v ≠ 0 → ∃ β : ℕ → ℂ,
    (∀ n, β n ∈ subringInProof_6 p) ∧
      SummableExpCondition p p (fun τ => corollariesInProof_2 k p * periodPair_2 k p v τ) β

def PrimeZModCondition_5 : Prop :=
  ∀ (k : Fin 3) (p : ℕ) [Fact p.Prime] (v : Fin 2 → ZMod p) (s : ZMod p) (σ : ℂ ≃+* ℂ)
    (β β' : ℕ → ℂ), v ≠ 0 → s ≠ 0 → σ (zModStdAddChar p) = zModStdAddChar p ^ s.val →
    SummableExpCondition p p (fun τ => corollariesInProof_2 k p * periodPair_2 k p v τ) β →
    SummableExpCondition p p (fun τ => corollariesInProof_2 k p * periodPair_2 k p ![s * v 0, v 1] τ) β' →
      ∀ n, σ (β n) = β' n

def PrimeZModCondition_4 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (v : Fin 2 → ZMod p) (τ : ℍ),
    periodPair_2 0 p v τ ^ 2 = (modularFormDiscriminant τ - 1728) * periodPair_2 1 p v τ ∧
      periodPair_2 0 p v τ ^ 3 = modularFormDiscriminant τ * (modularFormDiscriminant τ - 1728) * periodPair_2 2 p v τ

def PrimeZModCondition_3 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (a b : Fin 2 → ZMod p), a ≠ 0 → b ≠ 0 → a ≠ b → a ≠ -b →
    (∀ τ, periodPairWeierstrassP p a τ ≠ periodPairWeierstrassP p b τ) ∧ ∃ (m A : ℕ) (β β' : ℕ → ℂ),
      (∀ n, β n ∈ subringInProof_6 p ∧ β' n ∈ subringInProof_6 p) ∧
      SummableExpCondition p A (fun τ => p ^ m * periodPair_9 p a b τ) β ∧
      SummableExpCondition p A (fun τ => p ^ m / periodPair_9 p a b τ) β'

open Classical in
def SubringMulActionCondition : Prop :=
  ∀ (A : Subring ℂ) (ι : Type) [Fintype ι] [MulAction SL(2, ℤ) ι] (n N : ℕ) (f : ι → ℍ → ℂ), 0 < n →
    (∀ a, ∃ β : ℕ → ℂ, (∀ k, β k ∈ A) ∧ SummableExpCondition n N (f a) β) →
    (∀ (g : SL(2, ℤ)) a τ, f (g • a) (g • τ) = f a τ) →
    ∃ H : MvPolynomial (Option ι) (Polynomial A), ∀ τ : ℍ,
      ∏ e ∈ Finset.univ.filter (fun e : Equiv.Perm ι => ∃ g : SL(2, ℤ), ∀ a, g • a = e a),
        (MvPolynomial.X none - ∑ a, MvPolynomial.X (some a) * MvPolynomial.C (f (e a) τ)) =
      MvPolynomial.map (Polynomial.eval₂RingHom A.subtype (modularFormDiscriminant τ)) H

def PrimeMatrixCondition_2 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (μ : Finset (Matrix (Fin 2) (Fin 2) (ZMod p)))
    (M M' : Matrix (Fin 2) (Fin 2) (ZMod p)), 7 ≤ p → μ.card ≤ 6 →
    (∀ a, ∃ U ∈ μ, M.mulVec a = U.mulVec (M'.mulVec a)) → ∃ U ∈ μ, M = U * M'

def ValuationPolynomialCondition : Prop :=
  ∀ (K : Type) [Field K] (v : Valuation K ℝ≥0) (μ₀ : ℕ) (e : Fin 2 → ℕ) (x₀ x : Fin 2 → K)
    (Q : Polynomial (MvPolynomial (Fin 2) K)) (y : K), (∀ k, 0 < e k) → Q.Monic →
    (∀ k, v (x₀ k) ≤ 1 ∧ v (x k) ≤ 1) →
    (∀ i (m : Fin 2 →₀ ℕ), v ((MvPolynomial.aeval (fun k => MvPolynomial.X k +
      MvPolynomial.C (x₀ k)) (Q.coeff i)).coeff m) ≤ 1) →
    (∀ i (m : Fin 2 →₀ ℕ), (MvPolynomial.aeval (fun k => MvPolynomial.X k +
      MvPolynomial.C (x₀ k)) (Q.coeff i)).coeff m ≠ 0 →
        (Q.natDegree - i) * μ₀ ≤ e 0 * m 0 + e 1 * m 1) →
    (Q.map (MvPolynomial.eval x)).eval y = 0 →
      v y ≤ (⨆ k, (v (x k - x₀ k) : ℝ≥0) ^ ((1 : ℝ) / e k)) ^ μ₀

def matrixInProof_134 (l : ℕ) : Option (Fin l) → Matrix (Fin 2) (Fin 2) ℤ
  | none => !![(l : ℤ), 0; 0, 1]
  | some k => !![1, (k.val : ℤ); 0, (l : ℤ)]

noncomputable def ofComplexInProof (l : ℕ) (k : Option (Fin l)) (τ : ℍ) : ℍ :=
  ofComplex (match k with
    | none => (l : ℂ) * τ
    | some k => ((τ : ℂ) + k.val) / l)

noncomputable def mvPolynomialZMod_2 (k : Fin 3) (p l : ℕ) [NeZero p] (τ : ℍ) :
    MvPolynomial (Option (Fin 2 → ZMod p)) ℂ :=
  let Ξ : (Fin 2 → ZMod p) → ℍ → ℂ := fun a σ => corollariesInProof_2 k p * periodPair_2 k p a σ
  let s := Finset.univ.filter fun a : Fin 2 → ZMod p => a ≠ 0
  (∏ B : Option (Fin l), (MvPolynomial.X none - ∑ a ∈ s, MvPolynomial.X (some a) *
    MvPolynomial.C (Ξ (((matrixInProof_134 l B).map ((↑) : ℤ → ZMod p)).mulVec a) (ofComplexInProof l B τ)))) -
  (MvPolynomial.X none - ∑ a ∈ s, MvPolynomial.X (some a) * MvPolynomial.C (Ξ a τ ^ l)) *
  (MvPolynomial.X none ^ l - ∑ a ∈ s, MvPolynomial.X (some a) ^ l *
    MvPolynomial.C (Ξ ((l : ZMod p) • a) τ))

def PrimeMvPolynomialCondition_6 : Prop :=
  ∀ (k : Fin 3) (p l : ℕ) [Fact p.Prime], l.Prime → ¬ l ∣ 6 * p →
    (∀ (g : SL(2, ℤ)) (τ : ℍ), mvPolynomialZMod_2 k p l (g • τ) =
      MvPolynomial.rename (Option.map ((g.1.map ((↑) : ℤ → ZMod p)).mulVec ·))
        (mvPolynomialZMod_2 k p l τ)) ∧
    ∀ (m : Option (Fin 2 → ZMod p) →₀ ℕ) (g : SL(2, ℤ)), ∃ (A : ℕ) (β : ℕ → ℂ),
      (∀ n, ∃ c ∈ subringInProof_6 p, β n = l * c) ∧
      SummableExpCondition p A (fun τ => (mvPolynomialZMod_2 k p l (g • τ)).coeff m) β

def CorollariesCondition_7 : Prop :=
  ∃ c : ℕ → ℤ, c 0 = 1 ∧ SummableExpCondition 1 1 modularFormDiscriminant fun n => (c n : ℂ)

def PrimeZModCondition_13 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (g : SL(2, ℤ)) (v : Fin 2 → ZMod p) (τ : ℍ),
    periodPairWeierstrassP p ((g.1.map ((↑) : ℤ → ZMod p)).mulVec v) (g • τ) =
      ((g.1 1 0 : ℂ) * τ + g.1 1 1) ^ 2 * periodPairWeierstrassP p v τ

def CardCondition_13 : Prop :=
  ∀ τ : ℍ, Nat.card {g : SL(2, ℤ) // g • τ = τ} =
    2 * (if modularFormDiscriminant τ = 0 then 3 else if modularFormDiscriminant τ = 1728 then 2 else 1)

def PrimeZModCondition_7 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], 3 ≤ p → ∃ c : ℤ, c ≠ 0 ∧ c ∣ 12 * p ∧
    ∀ (s s' : ZMod p) (β β' : ℕ → ℂ),
      SummableExpCondition p p (fun τ => corollariesInProof_2 0 p * periodPair_2 0 p ![s, -1] τ) β →
      SummableExpCondition p p (fun τ => corollariesInProof_2 0 p * periodPair_2 0 p ![s', -1] τ) β' →
      β 0 = β' 0 ∧ β 1 - β' 1 = c * (zModStdAddChar p ^ s.val - zModStdAddChar p ^ s'.val)

end Corollaries
