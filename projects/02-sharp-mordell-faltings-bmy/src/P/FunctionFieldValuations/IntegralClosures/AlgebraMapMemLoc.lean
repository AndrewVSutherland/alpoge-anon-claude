import P.FunctionFieldValuations.IntegralClosures.IsAlgClosedInjOn

noncomputable section
namespace Arithmetic.FunctionFieldValuations.DegreeSingleSingleLeftInjectiveTheory
open AlgebraicFunctionFields.V Module IsLocalRing EqOfHeqPropertyTheory Filter
open scoped Classical

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [submoduleInProof_4 k F]

theorem maxIdentity_20 (φ : F) (P : valuationSubringInProof k F) : (natDegreeBound k φ)⁻ P = max (-P.valuationIdentity φ) 0 := by
  rw [← valuationIdentityIdentity_3]; rfl

theorem valueEqZero_678 {φ : F} {P : valuationSubringInProof k F} (h : P.1 φ ≤ 1) : (natDegreeBound k φ)⁻ P = 0 := by
  have := (P.vAddIffValuation φ).2 h
  rw [maxIdentity_20]; omega

theorem oneBound_138 {φ : F} {P : valuationSubringInProof k F} (h : ¬ P.1 φ ≤ 1) : 1 ≤ (natDegreeBound k φ)⁻ P := by
  have := mt (P.vAddIffValuation φ).1 h
  rw [maxIdentity_20]; omega

theorem yMembership_5 {φ y : F} (h : ∀ P : valuationSubringInProof k F, P.1 φ ≤ 1 → P.1 y ≤ 1) :
    ∀ᶠ n : ℤ in atTop, y ∈ pImpl (n • (natDegreeBound k φ)⁻) := by
  obtain ⟨E, subalgebraInProof_4, hE⟩ := valueNonneg_168 (k := k) y
  have : ∀ᶠ n : ℤ in atTop, ∀ P ∈ E.support, E P ≤ n :=
    (eventually_all_finset _).2 fun P _ => eventually_ge_atTop _
  filter_upwards [this, eventually_ge_atTop 0] with n hn n0 P
  change P.1 y ≤ WithZero.exp (n * (natDegreeBound k φ)⁻ P)
  by_cases s : P.1 φ ≤ 1
  · simpa [valueEqZero_678 s] using h P s
  · refine (hE P).trans (WithZero.exp_le_exp.2 (le_trans ?_ (le_mul_of_one_le_right n0 (oneBound_138 s))))
    by_cases z : P ∈ E.support
    · exact hn P z
    · rwa [Finsupp.notMem_support_iff.1 z]

theorem aLeDegree {φ : F} (h : Transcendental k φ) (a : ℤ) :
    ∀ᶠ n : ℤ in atTop, a ≤ ((natDegreeBound k φ)⁻ + n • (natDegreeBound k φ)⁻).degree := by
  have := finiteDimensionalInProof h
  have : (1 : ℤ) ≤ (natDegreeBound k φ)⁻.degree := by
    rw [degreeEqFinrank h]; exact_mod_cast finrank_pos
  filter_upwards [eventually_ge_atTop a, eventually_ge_atTop 0] with n hn n0
  have := le_mul_of_one_le_right n0 this
  rw [map_add, map_zsmul, smul_eq_mul]
  omega

theorem withZeroIdentity_6 [CharZero k] (hJImpl : ExpSymSubmoduleValuationSubringData) (D : Dv k F) (A : Finset (valuationSubringInProof k F)) {P : valuationSubringInProof k F} (hP : P ∉ A)
    (hd : 2 * (genusImpl k F : ℤ) + 1 + A.card ≤ D.degree) :
    ∃ y ∈ pImpl D, P.1 y = WithZero.exp (D P - 1) ∧ ∀ R ∈ A, R.1 y ≤ WithZero.exp (D R - 1) := by
  have d1 : (D - ∑ R ∈ insert P A, mvPolynomialEqAeval R).degree = D.degree - (A.card + 1) := by
    rw [map_sub, degreeEqCard_3, Finset.card_insert_of_notMem hP]; rfl
  have d2 : (D - ∑ R ∈ insert P A, mvPolynomialEqAeval R - mvPolynomialEqAeval P).degree = D.degree - (A.card + 1) - 1 := by
    rw [map_sub, d1, Finsupp.degree_single]
  have e1 := (hJImpl k F).1 _ (le_of_le_of_eq (by omega) d1.symm)
  have e2 := (hJImpl k F).1 _ (le_of_le_of_eq (by omega) d2.symm)
  obtain ⟨y, h1, h2⟩ := SetLike.not_le_iff_exists.1 fun le : pImpl (D - ∑ R ∈ insert P A, mvPolynomialEqAeval R) ≤
      pImpl (D - ∑ R ∈ insert P A, mvPolynomialEqAeval R - mvPolynomialEqAeval P) => by
    have := Submodule.finrank_mono le
    unfold canonicalHeights_2 at e1 e2
    omega
  refine ⟨y, withZeroExpLeExpLe (fun R => ?_) h1, ?_, fun R hR => ?_⟩
  · rw [Finsupp.sub_apply, sumIdentity_347]; split_ifs <;> omega
  · rw [withZeroIdentity_2 h1 h2, Finsupp.sub_apply, sumIdentity_347, ite_eq_left (Finset.mem_insert_self _ _)]
  · have := withZeroIff.1 h1 R
    rwa [Finsupp.sub_apply, sumIdentity_347, ite_eq_left (Finset.mem_insert_of_mem hR)] at this

variable {K L : Type} [Field K] [Field L] [Algebra K L] {W : ValuationSubring K} {f : L} {U : ValuationSubring L}

theorem genLeDetLog_2 {φ x : L} (h : φ ∈ ({f, f⁻¹} : Set L)) (hU : φ ∈ U) (hx : x ∈ gen W.toSubring {φ}) :
    x ∈ detLog W f U := Subring.subset_closure ⟨φ, h, hU, 1, one_mem _, map_one _, by
  rw [one_mul]; exact isIntegral_algebraMap (x := (⟨x, hx⟩ : gen W.toSubring {φ}))⟩

theorem algebraMapMemLoc {a : K} (h : a ∈ W) : algebraMap K L a ∈ detLog W f U :=
  (U.mem_or_inv_mem f).elim (fun e => genLeDetLog_2 (.inl rfl) e (algebraMapMemGen h))
    fun e => genLeDetLog_2 (.inr rfl) e (algebraMapMemGen h)

end Arithmetic.FunctionFieldValuations.DegreeSingleSingleLeftInjectiveTheory
