import Mathlib
import P.SiegelModularVarieties.EtaleCoordinates.Hscalar
set_option autoImplicit false

noncomputable section
namespace SiegelModularVarieties.SequenceOfBlowupsCondition
open MvPolynomial

private lemma mvPolynomialIdentity_5 {σ : Type*} {P : MvPolynomial σ ℂ} {k : ℕ}
    (hP : P.IsHomogeneous k) (r : ℂ) (x : σ → ℂ) : eval (r • x) P = r ^ k * eval x P := by
  rw [eval_eq, eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
    ← hP.degree_eq_sum_deg_support hd]
  ring

variable {g M : ℕ}

private def mvPolynomialInProof_692 (T : Finset (toLexInProof g M)) : MvPolynomial (toLexInProof g M) ℂ := ∏ i ∈ T, X i

private lemma mvPolynomialIsHomogeneous_67 (T : Finset (toLexInProof g M)) :
    (mvPolynomialInProof_692 T).IsHomogeneous T.card := by
  have h := IsHomogeneous.prod T (fun i => (X i : MvPolynomial (toLexInProof g M) ℂ)) (fun _ => 1)
    (fun i _ => isHomogeneous_X ℂ i)
  simpa [mvPolynomialInProof_692] using h

private lemma evalEqAevalIdentity (T : Finset (toLexInProof g M)) (τ : Pt g) :
    eval (spanBound M τ) (mvPolynomialInProof_692 T) = aevalIdentity_3 M T τ := by
  simp [mvPolynomialInProof_692, aevalIdentity_3, map_prod]

private def mvPolynomialInProof_403 (c₀ : toLexInProof g M) (T : Finset (toLexInProof g M)) (K : ℕ) (d : Option (toLexInProof g M) →₀ ℕ) :
    MvPolynomial (toLexInProof g M) ℂ :=
  X c₀ ^ (K + 4 ^ g * d none - ∑ c, d (some c)) * mvPolynomialInProof_692 T ^ (K - d none) *
    ∏ c, X c ^ d (some c)

private lemma mvPolynomialIsHomogeneous_72 (c₀ : toLexInProof g M) {T : Finset (toLexInProof g M)} (hT : T.card = 4 ^ g)
    {K : ℕ} {d : Option (toLexInProof g M) →₀ ℕ} (ha : d none ≤ K) (hb : ∑ c, d (some c) ≤ K) :
    (mvPolynomialInProof_403 c₀ T K d).IsHomogeneous ((4 ^ g + 1) * K) := by
  have h := (((isHomogeneous_X_pow c₀ (K + 4 ^ g * d none - ∑ c, d (some c))).mul
    ((mvPolynomialIsHomogeneous_67 T).pow (K - d none))).mul
    (IsHomogeneous.prod Finset.univ (fun c => (X c : MvPolynomial (toLexInProof g M) ℂ) ^ d (some c))
      (fun c => d (some c)) (fun c _ => isHomogeneous_X_pow c _)))
  rw [mvPolynomialInProof_403]
  convert h using 1
  rw [hT, Nat.mul_sub]
  have h1 : 4 ^ g * d none ≤ 4 ^ g * K := Nat.mul_le_mul_left _ ha
  generalize 4 ^ g * d none = u at h1 ⊢
  generalize ∑ c, d (some c) = b at hb ⊢
  generalize 4 ^ g = N at h1 ⊢
  rw [Nat.add_mul, one_mul]
  omega

private lemma evalEqSpanBound_2 (c₀ : toLexInProof g M) (T : Finset (toLexInProof g M)) {K : ℕ}
    {d : Option (toLexInProof g M) →₀ ℕ} (ha : d none ≤ K) (hb : ∑ c, d (some c) ≤ K) {v : submoduleInProof_9 g}
    (h₀ : spanBound M (sym v) c₀ ≠ 0) (hχ : aevalIdentity_3 M T (sym v) ≠ 0) :
    eval (spanBound M (sym v)) (mvPolynomialInProof_403 c₀ T K d) =
      (spanBound M (sym v) c₀ * aevalIdentity_3 M T (sym v)) ^ K * ∏ j, elimSpanBound M c₀ T v j ^ d j := by
  have hb' : ∑ c, d (some c) ≤ K + 4 ^ g * d none := le_add_right hb
  simp only [mvPolynomialInProof_403, map_mul, map_pow, map_prod, eval_X, evalEqAevalIdentity,
    Fintype.prod_option, elimSpanBound, Option.elim, matrixIdentity_3, div_pow, Finset.prod_div_distrib,
    Finset.prod_pow_eq_pow_sum]
  rw [pow_sub₀ _ h₀ hb', pow_sub₀ _ hχ ha]
  rw [pow_add, pow_mul]
  field_simp
  ring

private def mvPolynomialInProof_528 (c₀ : toLexInProof g M) (T : Finset (toLexInProof g M)) (f : MvPolynomial (Option (toLexInProof g M)) ℂ) :
    MvPolynomial (toLexInProof g M) ℂ :=
  ∑ d ∈ f.support, C (f.coeff d) * mvPolynomialInProof_403 c₀ T f.totalDegree d

private lemma totalDegreeBound_59 {f : MvPolynomial (Option (toLexInProof g M)) ℂ} {d : Option (toLexInProof g M) →₀ ℕ}
    (hd : d ∈ f.support) : d none ≤ f.totalDegree ∧ ∑ c, d (some c) ≤ f.totalDegree := by
  have h := le_totalDegree hd
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fintype.sum_option] at h
  omega

private lemma mvPolynomialIsHomogeneous_83 (c₀ : toLexInProof g M) {T : Finset (toLexInProof g M)} (hT : T.card = 4 ^ g)
    (f : MvPolynomial (Option (toLexInProof g M)) ℂ) :
    (mvPolynomialInProof_528 c₀ T f).IsHomogeneous ((4 ^ g + 1) * f.totalDegree) :=
  IsHomogeneous.sum _ _ _ fun _ hd =>
    (mvPolynomialIsHomogeneous_72 c₀ hT (totalDegreeBound_59 hd).1 (totalDegreeBound_59 hd).2).C_mul _

private lemma evalEqSpanBound (c₀ : toLexInProof g M) (T : Finset (toLexInProof g M))
    (f : MvPolynomial (Option (toLexInProof g M)) ℂ) {v : submoduleInProof_9 g}
    (h₀ : spanBound M (sym v) c₀ ≠ 0) (hχ : aevalIdentity_3 M T (sym v) ≠ 0) :
    eval (spanBound M (sym v)) (mvPolynomialInProof_528 c₀ T f) =
      (spanBound M (sym v) c₀ * aevalIdentity_3 M T (sym v)) ^ f.totalDegree * eval (elimSpanBound M c₀ T v) f := by
  rw [mvPolynomialInProof_528, map_sum, eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  rw [map_mul, eval_C, evalEqSpanBound_2 c₀ T (totalDegreeBound_59 hd).1 (totalDegreeBound_59 hd).2 h₀ hχ]
  ring

theorem evalSpanBound : CardMvPolynomialCondition_2 := by
  intro g M c₀ T hT
  refine ⟨fun f => ?_, fun F hF => ?_⟩
  · refine ⟨fun τ => eval (spanBound M τ) (X c₀ * mvPolynomialInProof_692 T * mvPolynomialInProof_528 c₀ T f),
      ⟨_, _, (((isHomogeneous_X ℂ c₀).mul (mvPolynomialIsHomogeneous_67 T)).mul
        (mvPolynomialIsHomogeneous_83 c₀ hT f)), fun _ => Set.mem_univ _, rfl⟩, fun v hvImpl => ?_⟩
    simp only [map_mul, eval_X, evalEqAevalIdentity]
    by_cases h : spanBound M (sym v) c₀ ≠ 0 ∧ aevalIdentity_3 M T (sym v) ≠ 0
    · have hv' : v ∈ submoduleInProof M c₀ T := ⟨hvImpl, h⟩
      rw [evalEqSpanBound c₀ T f h.1 h.2]
      simp [hv', h.1, h.2]
    · have hv' : v ∉ submoduleInProof M c₀ T := fun hO => h hO.2
      rw [not_and_or, not_not, not_not] at h
      rcases h with h | h <;> simp [h, hv']
  · obtain ⟨k, P, hP, -, rfl⟩ := hF
    refine ⟨rename some P, fun v hvImpl => ?_⟩
    have h₀ : spanBound M (sym v) c₀ ≠ 0 := hvImpl.2.1
    have hx : elimSpanBound M c₀ T v ∘ some = (spanBound M (sym v) c₀)⁻¹ • spanBound M (sym v) := by
      funext c
      simp [elimSpanBound, matrixIdentity_3, div_eq_inv_mul]
    rw [eval_rename, hx, mvPolynomialIdentity_5 hP]
    simp [h₀]

end SiegelModularVarieties.SequenceOfBlowupsCondition
