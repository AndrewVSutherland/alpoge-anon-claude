module
public import P.SmallPlaneModels.DifferentialsAndResidues.ValuationSubring3
public import P.SmallPlaneModels.DifferentialsAndResidues.WithZeroBound
public import P.SmallPlaneModels.DifferentialsAndResidues.FEqPow
public import P.SmallPlaneModels.DifferentialsAndResidues.FinrankEqGenus

@[expose] public section

noncomputable section

open AlgebraicFunctionFields.V FunctionFieldDifferentials Polynomial IntermediateField
open scoped WithZero Polynomial.Bivariate

namespace Arithmetic.CurveReduction

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [submoduleInProof_4 k F]

variable (k) in
def ValuationSubringWithZeroCondition_3 (p : ℕ) (x : F) (ε : valuationSubringInProof k F → F) : Prop :=
  ε ∈ submoduleValuationSubring k F ∧ ∀ P : valuationSubringInProof k F,
    P.1 (x ^ (p - 1) + derivationRatFunc k x (ε P)) ≤ WithZero.exp ((1 - (p : ℤ)) * supportValuationSubring k x P)

theorem addIdentity_322 {n p : ℕ} (hn : 1 ≤ n) (hp : n + 2 ≤ p) :
    ∃ m j : ℕ, n * (m + 1) + 2 ≤ p ∧ n * m + j = p + 1 ∧ n + 3 ≤ j ∧ j ≤ 2 * n + 2 := by
  have hdm := Nat.div_add_mod (p - 2) n
  have hr := Nat.mod_lt (p - 2) (by omega : 0 < n)
  have hq : 0 < (p - 2) / n := Nat.div_pos (by omega) (by omega)
  obtain ⟨m, hm⟩ : ∃ m, (p - 2) / n = m + 1 := ⟨(p - 2) / n - 1, by omega⟩
  rw [hm] at hdm
  have h1 : n * (m + 1) = n * m + n := by ring
  refine ⟨m, p + 1 - n * m, ?_, ?_, ?_, ?_⟩ <;> omega

variable {p : ℕ} [Fact p.Prime] [CharP F p] {x : F}

theorem ValuationSubringWithZeroCondition_3.powNeZero_27 (hx : CoeffSubfieldCondition k x) (hg : 2 ≤ genusImpl k F)
    {ε : valuationSubringInProof k F → F} (hε : ValuationSubringWithZeroCondition_3 k p x ε) {n m j : ℕ} (hp : n * (m + 1) + 2 ≤ p)
    (hj : n * m + j = p + 1) {e : F} (he : e ∈ submoduleInProof_62 k x n) (he0 : e ≠ 0) :
    ∃ η ∈ submoduleInProof_62 k x j, valuationSubringInProof_13 k x ((e ^ m * η) • ε) ≠ 0 := by
  by_contra hcon
  push Not at hcon
  set W := supportValuationSubring k x with hW
  set Z : Dv k F := natDegreeBound k e + (n : ℤ) • W with hZImpl
  have hZ0 : 0 ≤ Z := (addIff_4 he0).1 he
  have hNatDegreeIdentity : W.degree = 2 * (genusImpl k F : ℤ) - 2 := (degreeEqGenus hx).1
  have hα : e ^ m • ε ∈ submoduleValuationSubring k F := (submoduleValuationSubring k F).smul_mem _ hε.1
  have hsub : W - (1 - (j : ℤ)) • W = (j : ℤ) • W := by rw [sub_smul, one_smul]; abel
  obtain ⟨f, hf⟩ := subMembership_19 hx ((1 - (j : ℤ)) • W) hα (by
    intro h hh
    rw [hsub] at hh
    rw [smul_smul, mul_comm]
    exact hcon h hh)
  have hEmNeZero : e ^ m ≠ 0 := pow_ne_zero _ he0
  set hh := f / e ^ m with permInProof_12
  have hMatrixMembership : ∀ P : valuationSubringInProof k F, P.1 e = WithZero.exp ((n : ℤ) * W P - Z P) := by
    intro P
    rw [valuationSubringInProof.subtypeIdentity P he0, hZImpl, Finsupp.add_apply, Finsupp.smul_apply, valuationIdentityIdentity_3, smul_eq_mul]
    congr 1
    ring
  have aevalInProof_80 : ∀ P : valuationSubringInProof k F,
      P.1 (ε P - hh) ≤ WithZero.exp (-(p : ℤ) * W P + (m : ℤ) * Z P) := by
    intro P
    have h1 : e ^ m * (ε P - hh) = e ^ m * ε P - f := by
      rw [permInProof_12, mul_sub, mul_div_cancel₀ _ hEmNeZero]
    have h2 := hf P
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finsupp.smul_apply] at h2
    rw [← h1, map_mul, map_pow, hMatrixMembership P, ← WithZero.exp_nsmul] at h2
    have h3 : P.1 (ε P - hh) * WithZero.exp (m • ((n : ℤ) * W P - Z P)) *
        WithZero.exp (-(m • ((n : ℤ) * W P - Z P))) ≤
        WithZero.exp ((1 - (j : ℤ)) * W P) * WithZero.exp (-(m • ((n : ℤ) * W P - Z P))) := by
      gcongr
      rwa [mul_comm]
    rw [mul_assoc, ← WithZero.exp_add, add_neg_cancel, WithZero.exp_zero, mul_one,
      ← WithZero.exp_add] at h3
    refine h3.trans (WithZero.exp_le_exp.2 (le_of_eq ?_))
    have hj' : (j : ℤ) = p + 1 - n * m := by omega
    rw [hj', nsmul_eq_mul]
    ring
  have hderImpl : ∀ P : valuationSubringInProof k F, P.1 (derivationRatFunc k x (ε P - hh)) ≤
      WithZero.exp ((1 - (p : ℤ)) * W P + ((m : ℤ) + 1) * Z P) := by
    intro P
    have hZP : 0 ≤ Z P := hZ0 P
    rcases hZP.eq_or_lt with h0 | h0
    · have h1 : P.1 (ε P - hh) ≤ WithZero.exp ((p : ℤ) * (-W P)) := by
        refine (aevalInProof_80 P).trans (WithZero.exp_le_exp.2 (le_of_eq ?_))
        rw [← h0]
        ring
      refine (withZeroBound_5 hx P p h1).trans (WithZero.exp_le_exp.2 (le_of_eq ?_))
      rw [← hW, ← h0]
      ring
    · refine (withZeroBound_7 hx P (aevalInProof_80 P)).trans (WithZero.exp_le_exp.2 ?_)
      rw [← hW]
      nlinarith
  set θ := x ^ (p - 1) + derivationRatFunc k x hh with hθ
  have hRingKrullDim : θ ∈ pImpl (((m : ℤ) + 1) • Z + (1 - (p : ℤ)) • W) := by
    intro P
    have hsplit : θ = (x ^ (p - 1) + derivationRatFunc k x (ε P)) - derivationRatFunc k x (ε P - hh) := by
      rw [hθ, map_sub]
      ring
    simp only [LinearMap.pi_apply, LinearMap.id_apply, Finsupp.add_apply, Finsupp.smul_apply,
      smul_eq_mul]
    rw [hsplit]
    refine (Valuation.map_sub _ _ _).trans (max_le ?_ ?_)
    · refine (hε.2 P).trans (WithZero.exp_le_exp.2 ?_)
      have : (0 : ℤ) ≤ ((m : ℤ) + 1) * Z P := mul_nonneg (by positivity) (hZ0 P)
      rw [← hW]
      linarith
    · refine (hderImpl P).trans (WithZero.exp_le_exp.2 (le_of_eq ?_))
      ring
  have hdegImpl : (((m : ℤ) + 1) • Z + (1 - (p : ℤ)) • W).degree < 0 := by
    have hDegreeIdentity_3 : Z.degree = (n : ℤ) * W.degree := by
      rw [hZImpl, map_add, pderivLeTotalDegree, zero_add, map_zsmul, smul_eq_mul]
    rw [map_add, map_zsmul, map_zsmul, hDegreeIdentity_3, hNatDegreeIdentity, smul_eq_mul, smul_eq_mul]
    have hg' : (2 : ℤ) ≤ genusImpl k F := by exact_mod_cast hg
    have hp' : (n : ℤ) * (m + 1) + 2 ≤ p := by exact_mod_cast hp
    nlinarith
  rw [botIdentity_4 hdegImpl, Submodule.mem_bot] at hRingKrullDim
  exact powNeZero_16 p hx hh hRingKrullDim

theorem ValuationSubringWithZeroCondition_3.powNeZero_15 (hx : CoeffSubfieldCondition k x) (hg : 2 ≤ genusImpl k F)
    {ε : valuationSubringInProof k F → F} (hε : ValuationSubringWithZeroCondition_3 k p x ε) {n m j : ℕ} (hp : n * (m + 1) + 2 ≤ p)
    (hj : n * m + j = p + 1) {e : F} (he : e ∈ submoduleInProof_62 k x n) (he0 : e ≠ 0) {κ : Type} {η : κ → F}
    (hη : submoduleInProof_62 k x j ≤ Submodule.span k (Set.range η)) :
    ∃ i, valuationSubringInProof_13 k x ((e ^ m * η i) • ε) ≠ 0 := by
  by_contra hcon
  push Not at hcon
  obtain ⟨φ, hφ⟩ := valuationSubringIdentity_13 hx ((submoduleValuationSubring k F).smul_mem (e ^ m) hε.1)
  have hswap : ∀ h : F, (e ^ m * h) • ε = h • e ^ m • ε := fun h => by rw [smul_smul, mul_comm]
  have hkerImpl : Submodule.span k (Set.range η) ≤ LinearMap.ker φ := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, hφ, ← hswap]
    exact hcon i
  obtain ⟨h, hh, hNeInProof⟩ := hε.powNeZero_27 hx hg hp hj he he0
  exact hNeInProof (by rw [hswap, ← hφ]; exact hkerImpl (hη hh))

end Arithmetic.CurveReduction
