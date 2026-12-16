module
public import P.DiophantineApplications.CurveFunctionFields.Smooth
public import P.DiophantineApplications.CurveFunctionFields.AdjoinEqRingClosureMemIntegral
public import Mathlib.RingTheory.Polynomial.Content

@[expose] public section

noncomputable section
namespace Corollaries.Curves
open Module Polynomial IntermediateField

namespace ArithmeticCondition_198
variable {k K : Type} [Field k] [Field K] [Algebra k K]

theorem aevalMemAdjoin (t : K) (p : k[X]) : aeval t p ∈ k⟮t⟯ :=
  algebra_adjoin_le_adjoin k {t} (aeval_mem_adjoin_singleton k t)

theorem intermediateFieldIdentity_8 (t : K) : k⟮t⁻¹⟯ = k⟮t⟯ := by
  apply le_antisymm
  · rw [adjoin_simple_le_iff]; exact inv_mem (mem_adjoin_simple_self k t)
  · rw [adjoin_simple_le_iff]; simpa using inv_mem (mem_adjoin_simple_self k t⁻¹)

theorem aevalMembership_34 (t : K) (p : k[X]) : aeval t⁻¹ p ∈ k⟮t⟯ := by
  rw [← intermediateFieldIdentity_8]; exact aevalMemAdjoin _ _

theorem transcendentalInProof_2 {t : K} (ht : Transcendental k t) : Transcendental k t⁻¹ := fun h =>
  ht (by simpa using h.inv)

theorem valueNeZero_28 {t : K} (ht : Transcendental k t) : t ≠ 0 := fun h =>
  ht (h ▸ isAlgebraic_zero)

theorem aevalIdentity_81 {t : K} (ht : t ≠ 0) {p : k[X]} {N : ℕ} (h : p.natDegree ≤ N) :
    aeval t⁻¹ (reflect N p) * t ^ N = aeval t p := by
  let _ := invertibleOfNonzero ht
  rw [aeval_def, aeval_def, ← invOf_eq_inv]
  exact eval₂_reflect_mul_pow _ _ _ _ h

theorem traceEqMul_3 (𝓑 : MatrixIsSymmHermiteHermiteData k K) (r : k⟮𝓑.t⟯) (a : Fin (𝓑.m + 1) → k⟮𝓑.t⟯) (l : Fin (𝓑.m + 1)) :
    Algebra.trace k⟮𝓑.t⟯ K
      (algebraMap k⟮𝓑.t⟯ K r * 𝓑.dual l * ∑ b, algebraMap k⟮𝓑.t⟯ K (a b) * 𝓑.ω b) = r * a l := by
  have h : ∀ b, algebraMap k⟮𝓑.t⟯ K r * 𝓑.dual l * (algebraMap k⟮𝓑.t⟯ K (a b) * 𝓑.ω b) =
      (r * a b) • (𝓑.ω b * 𝓑.dual l) := fun b => by rw [Algebra.smul_def, map_mul]; ring
  simp_rw [Finset.mul_sum, h, map_sum, LinearMap.map_smul, 𝓑.traceEqRepr, smul_eq_mul, mul_ite, mul_one,
    mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

theorem coordEqAlgebraMap (𝓑 : MatrixIsSymmHermiteHermiteData k K) {c c' : Fin (𝓑.m + 1) → K} (hc : ∀ b, c b ∈ k⟮𝓑.t⟯)
    (hc' : ∀ b, c' b ∈ k⟮𝓑.t⟯) (h : ∑ b, c b * 𝓑.ω b = ∑ b, c' b * 𝓑.ω b) (l : Fin (𝓑.m + 1)) : c l = c' l := by
  have h1 := traceEqMul_3 𝓑 1 (fun b => ⟨c b, hc b⟩) l
  have h2 := traceEqMul_3 𝓑 1 (fun b => ⟨c' b, hc' b⟩) l
  simp only [map_one, one_mul, IntermediateField.algebraMap_apply] at h1 h2
  rw [h] at h1
  exact congrArg Subtype.val (h1.symm.trans h2)


theorem algebraMapLocalization [CharZero k] (conjInProof_3 : NumberFieldIsIntegralCondition) (𝓑 : MatrixIsSymmHermiteHermiteData k K)
    (hfin : ∀ f : K, IsIntegral (Algebra.adjoin k {𝓑.t}) f →
      ∃ c : Fin (𝓑.m + 1) → k[X], f = ∑ l, aeval 𝓑.t (c l) * 𝓑.ω l)
    (hinf : ∀ f : K, IsIntegral (Algebra.adjoin k {𝓑.t⁻¹}) f →
      ∃ c : Fin (𝓑.m + 1) → k[X], f = ∑ l, aeval 𝓑.t⁻¹ (c l) * (𝓑.ω l / 𝓑.t ^ 𝓑.d l)) : 𝓑.SmoothImpl := by
  have : FiniteDimensional k⟮𝓑.t⟯ K := Module.Finite.of_basis 𝓑.ω
  have ht0Impl := valueNeZero_28 𝓑.transcendental
  rintro ⟨l, j⟩
  have hj : (j : ℕ) + 2 ≤ 𝓑.d l := by have := j.2; omega
  unfold RelIndexCondition regularDifferentials
  simp only [Submodule.mem_iInf]
  intro O hO
  rcases O.mem_or_inv_mem 𝓑.t with ht | ht
  · refine (conjInProof_3 k K 𝓑.t _ 𝓑.transcendental inferInstance).2 ?_ O hO ht
    intro f hf
    obtain ⟨c, rfl⟩ := hfin f hf
    have key := traceEqMul_3 𝓑 ⟨𝓑.t ^ (j : ℕ), pow_mem (mem_adjoin_simple_self k _) _⟩
      (fun b => ⟨aeval 𝓑.t (c b), aevalMemAdjoin _ _⟩) l
    simp only [IntermediateField.algebraMap_apply] at key
    rw [MatrixIsSymmHermiteHermiteData.s, key]
    simp only [MulMemClass.coe_mul]
    rw [← aeval_X_pow (R := k), ← map_mul]
    exact aeval_mem_adjoin_singleton k _
  · have key0Impl := conjInProof_3 k K 𝓑.t⁻¹ (-𝓑.t ^ 2 * 𝓑.s ⟨l, j⟩) (transcendentalInProof_2 𝓑.transcendental)
    rw [intermediateFieldIdentity_8] at key0Impl
    have hform : (-𝓑.t ^ 2 * 𝓑.s ⟨l, j⟩) • KaehlerDifferential.D k K 𝓑.t⁻¹ =
        𝓑.s ⟨l, j⟩ • KaehlerDifferential.D k K 𝓑.t := by
      rw [Derivation.leibniz_inv, smul_smul]
      congr 1
      field_simp
    rw [← hform]
    refine (key0Impl inferInstance).2 ?_ O hO ht
    intro f hf
    obtain ⟨c, rfl⟩ := hinf f hf
    have key := traceEqMul_3 𝓑 ⟨-𝓑.t ^ ((j : ℕ) + 2), neg_mem (pow_mem (mem_adjoin_simple_self k _) _)⟩
      (fun b => ⟨aeval 𝓑.t⁻¹ (c b) / 𝓑.t ^ 𝓑.d b,
        div_mem (aevalMembership_34 _ _) (pow_mem (mem_adjoin_simple_self k _) _)⟩) l
    simp only [IntermediateField.algebraMap_apply] at key
    have hsum : ∑ b, aeval 𝓑.t⁻¹ (c b) * (𝓑.ω b / 𝓑.t ^ 𝓑.d b) =
        ∑ b, aeval 𝓑.t⁻¹ (c b) / 𝓑.t ^ 𝓑.d b * 𝓑.ω b :=
      Finset.sum_congr rfl fun b _ => by ring
    have hs : -𝓑.t ^ 2 * 𝓑.s ⟨l, j⟩ = -𝓑.t ^ ((j : ℕ) + 2) * 𝓑.dual l := by
      rw [MatrixIsSymmHermiteHermiteData.s]; ring
    rw [hsum, hs, key]
    obtain ⟨e, he⟩ : ∃ e, 𝓑.d l = e + ((j : ℕ) + 2) := ⟨_, (Nat.sub_add_cancel hj).symm⟩
    have hvalImpl : ((⟨-𝓑.t ^ ((j : ℕ) + 2), neg_mem (pow_mem (mem_adjoin_simple_self k _) _)⟩ : k⟮𝓑.t⟯) *
        ⟨aeval 𝓑.t⁻¹ (c l) / 𝓑.t ^ 𝓑.d l,
          div_mem (aevalMembership_34 _ _) (pow_mem (mem_adjoin_simple_self k _) _)⟩ : k⟮𝓑.t⟯) =
        (aeval 𝓑.t⁻¹ (-c l * X ^ e) : K) := by
      simp only [MulMemClass.coe_mul, map_mul, map_neg, aeval_X_pow, he, pow_add, inv_pow]
      field_simp
    rw [hvalImpl]
    exact aeval_mem_adjoin_singleton k _

theorem genusIdentity [CharZero k] (conjInProof_3 : NumberFieldIsIntegralCondition) (flatAlgebraMap : CharZeroLinearIndependentCondition) (𝓑 : MatrixIsSymmHermiteHermiteData k K)
    (hfin : ∀ f : K, IsIntegral (Algebra.adjoin k {𝓑.t}) f →
      ∃ c : Fin (𝓑.m + 1) → k[X], f = ∑ l, aeval 𝓑.t (c l) * 𝓑.ω l)
    (hinf : ∀ f : K, IsIntegral (Algebra.adjoin k {𝓑.t⁻¹}) f →
      ∃ c : Fin (𝓑.m + 1) → k[X], f = ∑ l, aeval 𝓑.t⁻¹ (c l) * (𝓑.ω l / 𝓑.t ^ 𝓑.d l)) :
    functionFieldGenus k K = ∑ l, (𝓑.d l - 1) := by
  rw [(flatAlgebraMap k K 𝓑).2.2.2.1 (algebraMapLocalization conjInProof_3 𝓑 hfin hinf)]
  simp [MatrixIsSymmHermiteHermiteData.CardCarrier, Fintype.card_sigma]

theorem isIntegralAdjoin_44 (u : K) {m : ℕ} (b : Fin (m + 1) → K) (h0 : b 0 = 1)
    (hmul : ∀ l l', ∃ c : Fin (m + 1) → k[X], b l * b l' = ∑ a, aeval u (c a) * b a) (c : Fin (m + 1) → k[X]) :
    IsIntegral (Algebra.adjoin k {u}) (∑ l, aeval u (c l) * b l) := by
  let N : Submodule (Algebra.adjoin k {u}) K := Submodule.span _ (Set.range b)
  have hmem : ∀ c : Fin (m + 1) → k[X], ∑ l, aeval u (c l) * b l ∈ N := fun c =>
    Submodule.sum_mem _ fun l _ => by
      have := N.smul_mem (⟨aeval u (c l), aeval_mem_adjoin_singleton k u⟩ : Algebra.adjoin k {u})
        (Submodule.subset_span ⟨l, rfl⟩)
      simpa [Subalgebra.smul_def] using this
  have hle : N * N ≤ N := by
    rw [Submodule.span_mul_span, Submodule.span_le]
    rintro _ ⟨_, ⟨l, rfl⟩, _, ⟨l', rfl⟩, rfl⟩
    obtain ⟨c, hc⟩ := hmul l l'
    show b l * b l' ∈ N
    rw [hc]
    exact hmem c
  have h1 : (1 : K) ∈ N := h0 ▸ Submodule.subset_span ⟨0, rfl⟩
  exact IsIntegral.of_mem_of_fg (N.toSubalgebra h1 fun x y hx hy => hle (Submodule.mul_mem_mul hx hy))
    (by rw [Submodule.toSubalgebra_toSubmodule]; exact Submodule.fg_span (Set.finite_range b)) _ (hmem c)

theorem powEqAeval_10 (𝓑 : MatrixIsSymmHermiteHermiteData k K) (l l' : Fin (𝓑.m + 1)) : ∃ c : Fin (𝓑.m + 1) → k[X],
    𝓑.ω l / 𝓑.t ^ 𝓑.d l * (𝓑.ω l' / 𝓑.t ^ 𝓑.d l') = ∑ a, aeval 𝓑.t⁻¹ (c a) * (𝓑.ω a / 𝓑.t ^ 𝓑.d a) := by
  have ht0Impl := valueNeZero_28 𝓑.transcendental
  refine ⟨fun a => reflect (𝓑.d l + 𝓑.d l' - 𝓑.d a) (𝓑.table l l' a), ?_⟩
  rw [div_mul_div_comm, 𝓑.mul_eq, Finset.sum_div]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases h : 𝓑.table l l' a = 0
  · simp [h]
  have hle := 𝓑.hTableLeAdd l l' a h
  dsimp only
  rw [← aevalIdentity_81 ht0Impl (N := 𝓑.d l + 𝓑.d l' - 𝓑.d a) (by omega)]
  have hpowImpl : 𝓑.t ^ 𝓑.d l * 𝓑.t ^ 𝓑.d l' = 𝓑.t ^ (𝓑.d l + 𝓑.d l' - 𝓑.d a) * 𝓑.t ^ 𝓑.d a := by
    rw [← pow_add, ← pow_add, Nat.sub_add_cancel (by omega)]
  rw [hpowImpl]
  field_simp

theorem valuationSubringIffIntegralClosure (𝓑 : MatrixIsSymmHermiteHermiteData k K)
    (hfin : ∀ f : K, IsIntegral (Algebra.adjoin k {𝓑.t}) f →
      ∃ c : Fin (𝓑.m + 1) → k[X], f = ∑ l, aeval 𝓑.t (c l) * 𝓑.ω l) (x : K) :
    x ∈ Arithmetic.CurveFunctionFields.valuationSubringInProof_23 k K 𝓑.t ↔ ∃ c : Fin (𝓑.m + 1) → k[X], x = ∑ l, aeval 𝓑.t (c l) * 𝓑.ω l := by
  rw [Arithmetic.CurveFunctionFields.adjoinEqRingClosureMemIntegral k K]
  refine ⟨hfin x, ?_⟩
  rintro ⟨c, rfl⟩
  exact isIntegralAdjoin_44 _ _ 𝓑.hOneIdentity_2 (fun l l' => ⟨𝓑.table l l', 𝓑.mul_eq l l'⟩) c

theorem aevalIdentity_613 (𝓑 : MatrixIsSymmHermiteHermiteData k K)
    (hinf : ∀ f : K, IsIntegral (Algebra.adjoin k {𝓑.t⁻¹}) f →
      ∃ c : Fin (𝓑.m + 1) → k[X], f = ∑ l, aeval 𝓑.t⁻¹ (c l) * (𝓑.ω l / 𝓑.t ^ 𝓑.d l)) (x : K) :
    x ∈ Arithmetic.CurveFunctionFields.valuationSubringInProof_23 k K 𝓑.t⁻¹ ↔
      ∃ c : Fin (𝓑.m + 1) → k[X], x = ∑ l, aeval 𝓑.t⁻¹ (c l) * (𝓑.ω l / 𝓑.t ^ 𝓑.d l) := by
  rw [Arithmetic.CurveFunctionFields.adjoinEqRingClosureMemIntegral k K]
  refine ⟨hinf x, ?_⟩
  rintro ⟨c, rfl⟩
  exact isIntegralAdjoin_44 _ _ (by simp [𝓑.hOneIdentity_2, 𝓑.d_zero]) (powEqAeval_10 𝓑) c

theorem natDegreeLeSub {t : K} (ht : Transcendental k t) {p q : k[X]} {n d : ℕ}
    (h : aeval t p = t ^ n * aeval t⁻¹ q / t ^ d) : p.natDegree ≤ n - d := by
  have ht0Impl := valueNeZero_28 ht
  have hE : (reflect q.natDegree q).natDegree ≤ q.natDegree := natDegree_reflect_le.trans (by simp)
  have hq : aeval t⁻¹ q * t ^ q.natDegree = aeval t (reflect q.natDegree q) := by
    have := aevalIdentity_81 ht0Impl hE
    rwa [reflect_reflect] at this
  have aevalEqEvalEval : p * X ^ (d + q.natDegree) = reflect q.natDegree q * X ^ n := by
    apply transcendental_iff_injective.1 ht
    simp only [map_mul, map_pow, aeval_X, ← hq, h, pow_add]
    field_simp
  by_cases hp : p = 0
  · simp [hp]
  have h1 := congrArg natDegree aevalEqEvalEval
  have h2 := natDegree_mul_le (p := reflect q.natDegree q) (q := X ^ n)
  rw [natDegree_mul_X_pow _ hp] at h1
  simp only [natDegree_X_pow] at h2
  omega

theorem transcendentalSingleLeSum (hRE : CharZeroTranscendentalCondition) (conjInProof_3 : NumberFieldIsIntegralCondition) (flatAlgebraMap : CharZeroLinearIndependentCondition) : CharZeroTranscendentalCondition_3 := by
  intro k K _ _ _ _ hC t ht
  obtain ⟨𝓑, rfl, hfin, hinf⟩ := hRE k K hC t ht
  have ht0Impl := valueNeZero_28 𝓑.transcendental
  refine ⟨∑ l, 𝓑.d l, fun n hn V hV => ?_⟩
  have hdn : ∀ l, 𝓑.d l ≤ n := fun l =>
    (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ l)).trans hn
  have hV' : ∀ f, f ∈ V ↔ (∃ c : Fin (𝓑.m + 1) → k[X], f = ∑ l, aeval 𝓑.t (c l) * 𝓑.ω l) ∧
      ∃ c : Fin (𝓑.m + 1) → k[X], f / 𝓑.t ^ n = ∑ l, aeval 𝓑.t⁻¹ (c l) * (𝓑.ω l / 𝓑.t ^ 𝓑.d l) := by
    intro f
    rw [hV, ← valuationSubringIffIntegralClosure 𝓑 hfin, ← aevalIdentity_613 𝓑 hinf]
    constructor
    · intro h
      refine ⟨fun O hO ht => (h O hO).resolve_right fun h' => h'.1 ht, fun O hO ht => ?_⟩
      rcases h O hO with h' | h'
      · rw [div_eq_mul_inv, ← inv_pow]; exact mul_mem h' (pow_mem ht _)
      · exact h'.2
    · rintro ⟨h1, h2⟩ O hO
      by_cases ht : 𝓑.t ∈ O
      · exact Or.inl (h1 O hO ht)
      · exact Or.inr ⟨ht, h2 O hO ((O.mem_or_inv_mem _).resolve_left ht)⟩
  have hfd : ∀ N, FiniteDimensional k (degreeLT k N) := fun N =>
    LinearEquiv.finiteDimensional (degreeLTEquiv k N).symm
  let Φ : (∀ l : Fin (𝓑.m + 1), degreeLT k (n + 1 - 𝓑.d l)) →ₗ[k] K :=
    { toFun := fun c => ∑ l, aeval 𝓑.t (c l : k[X]) * 𝓑.ω l
      map_add' := fun c c' => by simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun r c => by simp [Finset.smul_sum] }
  have hinj : Function.Injective Φ := by
    rw [injective_iff_map_eq_zero]
    intro c hc
    funext l
    have := coordEqAlgebraMap 𝓑 (c := fun b => aeval 𝓑.t (c b : k[X])) (c' := fun _ => 0) (fun b => aevalMemAdjoin _ _)
      (fun _ => zero_mem _) (by simp only [zero_mul, Finset.sum_const_zero]; exact hc) l
    apply Subtype.ext
    exact transcendental_iff_injective.1 𝓑.transcendental (by simpa using this)
  have hrange : V = LinearMap.range Φ := by
    ext f
    rw [hV', LinearMap.mem_range]
    constructor
    · rintro ⟨⟨c, rfl⟩, e, he⟩
      refine ⟨fun l => ⟨c l, ?_⟩, rfl⟩
      have hcoImpl := coordEqAlgebraMap 𝓑 (c := fun b => aeval 𝓑.t (c b))
        (c' := fun b => 𝓑.t ^ n * aeval 𝓑.t⁻¹ (e b) / 𝓑.t ^ 𝓑.d b) (fun b => aevalMemAdjoin _ _)
        (fun b => div_mem (mul_mem (pow_mem (mem_adjoin_simple_self k _) _) (aevalMembership_34 _ _))
          (pow_mem (mem_adjoin_simple_self k _) _)) ?_ l
      · have hdegImpl := natDegreeLeSub 𝓑.transcendental hcoImpl
        have := hdn l
        rw [mem_degreeLT]
        exact degree_le_natDegree.trans_lt (by exact_mod_cast (by omega : (c l).natDegree < n + 1 - 𝓑.d l))
      · have : ∑ b, aeval 𝓑.t (c b) * 𝓑.ω b = 𝓑.t ^ n * ((∑ b, aeval 𝓑.t (c b) * 𝓑.ω b) / 𝓑.t ^ n) := by
          field_simp
        rw [this, he, Finset.mul_sum]
        exact Finset.sum_congr rfl fun b _ => by ring
    · rintro ⟨c, rfl⟩
      refine ⟨⟨fun l => c l, rfl⟩, fun l => reflect (n - 𝓑.d l) (c l), ?_⟩
      show (∑ l, aeval 𝓑.t (c l : k[X]) * 𝓑.ω l) / 𝓑.t ^ n = _
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun l _ => ?_
      have hc := (c l).2
      rw [mem_degreeLT] at hc
      have hdegImpl : (c l : k[X]).natDegree ≤ n - 𝓑.d l := by
        by_cases h0 : (c l : k[X]) = 0
        · simp [h0]
        · rw [degree_eq_natDegree h0] at hc
          have : (c l : k[X]).natDegree < n + 1 - 𝓑.d l := by exact_mod_cast hc
          omega
      rw [← aevalIdentity_81 ht0Impl hdegImpl]
      have hp : 𝓑.t ^ n = 𝓑.t ^ (n - 𝓑.d l) * 𝓑.t ^ 𝓑.d l := by rw [← pow_add, Nat.sub_add_cancel (hdn l)]
      rw [hp]
      field_simp
  have hdim : ∀ N, finrank k (degreeLT k N) = N := fun N => by
    rw [(degreeLTEquiv k N).finrank_eq, Module.finrank_fin_fun]
  have hm : finrank k⟮𝓑.t⟯ K = 𝓑.m + 1 := by rw [finrank_eq_card_basis 𝓑.ω, Fintype.card_fin]
  rw [genusIdentity conjInProof_3 flatAlgebraMap 𝓑 hfin hinf, hm, hrange, LinearMap.finrank_range_of_inj hinj, Module.finrank_pi_fintype]
  simp only [hdim]
  rw [← Finset.sum_add_distrib, Fin.sum_univ_succ, 𝓑.d_zero]
  have h1 : ∀ i : Fin 𝓑.m, n + 1 - 𝓑.d i.succ + (𝓑.d i.succ - 1) = n := fun i => by
    have := 𝓑.d_pos i.succ (Fin.succ_ne_zero _)
    have := hdn i.succ
    omega
  simp only [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, tsub_zero]
  ring

theorem affineMembership {t z : K} (ht : Transcendental k t) (hz : z ∈ k⟮t⟯) (ha : IsAlgebraic k z) :
    ∃ c : k, algebraMap k K c = z := by
  obtain ⟨P, Q, rfl⟩ := (mem_adjoin_simple_iff k _).1 hz
  by_cases hQ : aeval t Q = 0
  · exact ⟨0, by simp [hQ]⟩
  have hAevalGtElim : Q ≠ 0 := by rintro rfl; simp at hQ
  have : FiniteDimensional k k⟮aeval t P / aeval t Q⟯ := adjoin.finiteDimensional ha.isIntegral
  let H : (k⟮aeval t P / aeval t Q⟯)[X] := P.map (algebraMap k _) -
    C (AdjoinSimple.gen k (aeval t P / aeval t Q)) * Q.map (algebraMap k _)
  have hH : aeval t H = 0 := by
    simp only [H, map_sub, map_mul, aeval_map_algebraMap, aeval_C, AdjoinSimple.algebraMap_gen]
    field_simp
    ring
  by_cases hH0 : H = 0
  · obtain ⟨i, hi⟩ : ∃ i, Q.coeff i ≠ 0 := by
      by_contra! h
      exact hAevalGtElim (Polynomial.ext fun i => by simp [h i])
    have := congrArg (fun p => algebraMap _ K (p.coeff i)) hH0
    simp only [H, coeff_sub, coeff_C_mul, coeff_map, map_sub, map_mul, AdjoinSimple.algebraMap_gen,
      coeff_zero, map_zero] at this
    refine ⟨P.coeff i / Q.coeff i, ?_⟩
    rw [← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply] at this
    have hi' : algebraMap k K (Q.coeff i) ≠ 0 := by simpa using hi
    rw [map_div₀, sub_eq_zero.1 this, mul_div_cancel_right₀ _ hi']
  · exact absurd (IsAlgebraic.restrictScalars k (⟨H, hH0, hH⟩ : IsAlgebraic _ t)) ht

theorem pEqZero_34 {f P Q : k[X]} {γ : k} (hf : Squarefree f) (hdegImpl : 0 < f.natDegree)
    (h : P ^ 2 * f = C γ * Q ^ 2) : P = 0 := by
  classical
  by_contra hP
  have rEqZero : f ≠ 0 := by rintro rfl; simp at hdegImpl
  have hQ : Q ≠ 0 := by rintro rfl; simp [hP, rEqZero] at h
  have hg : gcd P Q ≠ 0 := fun h0 => hQ ((gcd_eq_zero_iff P Q).1 h0).2
  have hcop := isCoprime_div_gcd_div_gcd (p := P) hQ
  have boundedDegree_141 := EuclideanDomain.mul_div_cancel' hg (gcd_dvd_left P Q)
  have hEuclideanDomainIdentity_2 := EuclideanDomain.mul_div_cancel' hg (gcd_dvd_right P Q)
  set P' := P / gcd P Q
  set Q' := Q / gcd P Q
  have h' : P' ^ 2 * f = C γ * Q' ^ 2 := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hg)
    have h2 : (gcd P Q * P') ^ 2 * f = C γ * (gcd P Q * Q') ^ 2 := by rw [boundedDegree_141, hEuclideanDomainIdentity_2]; exact h
    linear_combination h2
  have hdvd : Q' ^ 2 ∣ f * P' ^ 2 := ⟨C γ, by rw [mul_comm f, h']; ring⟩
  have hunit := hf Q' (by rw [← sq]; exact hcop.symm.pow.dvd_of_dvd_mul_right hdvd)
  have hP' : P' ≠ 0 := by rintro hz; rw [hz, mul_zero] at boundedDegree_141; exact hP boundedDegree_141.symm
  have h1 := congrArg natDegree h'
  rw [natDegree_mul (pow_ne_zero 2 hP') rEqZero, natDegree_pow] at h1
  have h2 : (C γ * Q' ^ 2).natDegree = 0 :=
    natDegree_eq_zero_of_isUnit ((isUnit_C.2 (Ne.isUnit fun hγ => by simp [hγ, hP', rEqZero] at h')).mul (hunit.pow 2))
  omega

theorem transcendentalAlgebraMap_4 (hRE : CharZeroTranscendentalCondition) (conjInProof_3 : NumberFieldIsIntegralCondition) (flatAlgebraMap : CharZeroLinearIndependentCondition) : CharZeroSquarefreeCondition := by
  intro k K _ _ _ _ f t y hsfImpl hdegImpl hM
  have ht := hM.transcendental
  have ht0Impl := valueNeZero_28 ht
  have rEqZero : f ≠ 0 := by rintro rfl; simp at hdegImpl
  have h2K : (2 : K) ≠ 0 := by
    have := (algebraMap k K).injective.ne (two_ne_zero (α := k))
    rwa [map_ofNat, map_zero] at this
  have oneLeExpExp : y ^ 2 = aeval t f := by
    have := hM.root
    simp only [eval₂_sub, eval₂_X_pow, eval₂_C] at this
    exact sub_eq_zero.1 this
  have h2 : finrank k⟮t⟯ K = 2 := by rw [← hM.natDegree_eq, natDegree_X_pow_sub_C]
  have : FiniteDimensional k⟮t⟯ K := Module.finite_of_finrank_pos (by omega)
  have hy : y ∉ k⟮t⟯ := by
    intro hyL
    have hle : k⟮t, y⟯ ≤ k⟮t⟯ := by
      rw [adjoin_le_iff]
      rintro z (rfl | rfl)
      · exact mem_adjoin_simple_self k z
      · exact hyL
    rw [hM.adjoin_eq, top_le_iff] at hle
    have := IntermediateField.finrank_eq_one_iff_eq_top.2 hle
    omega
  have hind : ∀ a b : K, a ∈ k⟮t⟯ → b ∈ k⟮t⟯ → a + b * y = 0 → a = 0 ∧ b = 0 := by
    intro a b ha hb h
    by_cases hb0Impl : b = 0
    · subst hb0Impl
      simpa using h
    refine absurd ?_ hy
    rw [show y = -a / b by field_simp; linear_combination h]
    exact div_mem (neg_mem ha) hb
  let discriminantDerivDeriv : Basis (Fin 2) k⟮t⟯ K := basisOfLinearIndependentOfCardEqFinrank (b := ![1, y])
    (LinearIndependent.pair_iff.2 fun s u h => by
      have := hind s u s.2 u.2 (by simpa [Algebra.smul_def] using h)
      exact ⟨by exact_mod_cast this.1, by exact_mod_cast this.2⟩) (by simp [h2])
  have hb0Impl : discriminantDerivDeriv 0 = 1 := by simp [discriminantDerivDeriv]
  have hb1 : discriminantDerivDeriv 1 = y := by simp [discriminantDerivDeriv]
  have hdecompImpl : ∀ x : K, ∃ a ∈ k⟮t⟯, ∃ b ∈ k⟮t⟯, x = a + b * y := by
    intro x
    refine ⟨_, (discriminantDerivDeriv.repr x 0).2, _, (discriminantDerivDeriv.repr x 1).2, ?_⟩
    conv_lhs => rw [← discriminantDerivDeriv.sum_repr x]
    simp [Fin.sum_univ_two, hb0Impl, hb1, Algebra.smul_def]
  have hTraceIdentity_17 : Algebra.trace k⟮t⟯ K y = 0 := by
    rw [Algebra.trace_eq_matrix_trace discriminantDerivDeriv, Matrix.trace, Fin.sum_univ_two]
    simp only [Matrix.diag, Algebra.leftMulMatrix_eq_repr_mul, hb0Impl, hb1, mul_one]
    have e1 : y * y = (⟨aeval t f, aevalMemAdjoin t f⟩ : k⟮t⟯) • discriminantDerivDeriv 0 := by
      rw [hb0Impl, ← sq, oneLeExpExp, Algebra.smul_def, mul_one]
      rfl
    rw [e1, ← hb1, discriminantDerivDeriv.repr_self, LinearEquiv.map_smul, discriminantDerivDeriv.repr_self]
    simp
  have htrace : ∀ a b : K, a ∈ k⟮t⟯ → b ∈ k⟮t⟯ → (Algebra.trace k⟮t⟯ K (a + b * y) : K) = 2 * a := by
    intro a b ha hb
    have e : a + b * y = algebraMap k⟮t⟯ K ⟨a, ha⟩ + (⟨b, hb⟩ : k⟮t⟯) • y := by
      rw [Algebra.smul_def]
      rfl
    rw [e, map_add, LinearMap.map_smul, hTraceIdentity_17, smul_zero, add_zero, Algebra.trace_algebraMap, h2]
    simp
  have hclosed : ∀ x : K, IsAlgebraic k x → ∃ c : k, algebraMap k K c = x := by
    intro x hx
    obtain ⟨a, ha, b, hb, rfl⟩ := hdecompImpl x
    have htrImpl : IsIntegral k (2 * a) := by
      rw [← htrace a b ha hb]
      exact (Algebra.isIntegral_trace (L := k⟮t⟯) hx.isIntegral).algebraMap
    have ha' : IsIntegral k a := by
      have := htrImpl.mul (isIntegral_algebraMap (x := (2⁻¹ : k)) (A := K))
      rwa [map_inv₀, map_ofNat, mul_comm, ← mul_assoc, inv_mul_cancel₀ h2K, one_mul] at this
    obtain ⟨α, rfl⟩ := affineMembership ht ha ha'.isAlgebraic
    have hby : IsIntegral k (b * y) := by
      have := hx.isIntegral.sub (isIntegral_algebraMap (x := α) (A := K))
      rwa [add_sub_cancel_left] at this
    have hsq : IsIntegral k (b ^ 2 * aeval t f) := by
      have := hby.pow 2
      rwa [mul_pow, oneLeExpExp] at this
    obtain ⟨γ, hγ⟩ := affineMembership ht (mul_mem (pow_mem hb 2) (aevalMemAdjoin t f)) hsq.isAlgebraic
    obtain ⟨P, Q, rfl⟩ := (mem_adjoin_simple_iff k _).1 hb
    by_cases hQ : aeval t Q = 0
    · exact ⟨α, by simp [hQ]⟩
    have hP : P = 0 := by
      refine pEqZero_34 hsfImpl hdegImpl (γ := γ) (Q := Q) (transcendental_iff_injective.1 ht ?_)
      simp only [map_mul, map_pow, aeval_C]
      rw [hγ]
      field_simp
    exact ⟨α, by simp [hP]⟩
  have hC : IsCurveFunctionField k K := ⟨⟨t, ht, inferInstance⟩, hclosed⟩
  refine ⟨hC, ?_⟩
  obtain ⟨𝓑, memUnivPi, hfin, hinf⟩ := hRE k K hC t ht
  subst memUnivPi
  rw [genusIdentity conjInProof_3 flatAlgebraMap 𝓑 hfin hinf]
  have hm : 𝓑.m + 1 = 2 := by rw [← h2, finrank_eq_card_basis 𝓑.ω, Fintype.card_fin]
  let i1Impl : Fin (𝓑.m + 1) := ⟨1, by omega⟩
  have hi1 : i1Impl ≠ 0 := by simp [i1Impl, Fin.ext_iff]
  have hallImpl : ∀ l : Fin (𝓑.m + 1), l ≠ 0 ∧ l ≠ i1Impl → False := fun l ⟨h0, h1⟩ => by
    simp only [ne_eq, Fin.ext_iff, Fin.val_zero, i1Impl] at h0 h1
    omega
  have hsum : ∀ F : Fin (𝓑.m + 1) → K, ∑ l, F l = F 0 + F i1Impl := fun F =>
    Fintype.sum_eq_add 0 i1Impl hi1.symm fun l hl => (hallImpl l hl).elim
  rw [Fintype.sum_eq_add 0 i1Impl hi1.symm fun l hl => (hallImpl l hl).elim, 𝓑.d_zero]
  obtain ⟨α, hα, c, hc, hω⟩ := hdecompImpl (𝓑.ω i1Impl)
  have hα0 : α = 0 := by
    have := htrace α c hα hc
    rw [← hω, 𝓑.algebraMapEqAeval_2 i1Impl hi1] at this
    simp at this
    exact this.resolve_left h2K
  rw [hα0, zero_add] at hω
  have hIsIntegralIdentity_2 : IsIntegral (Algebra.adjoin k {𝓑.t}) y := IsIntegral.of_pow two_pos (by
    rw [oneLeExpExp]
    exact isIntegral_algebraMap (x := (⟨aeval 𝓑.t f, aeval_mem_adjoin_singleton k _⟩ : Algebra.adjoin k {𝓑.t})))
  obtain ⟨p, hp⟩ := hfin y hIsIntegralIdentity_2
  rw [hsum, 𝓑.hOneIdentity_2, hω] at hp
  have hAevalEqSubEqZero : aeval 𝓑.t (p i1Impl) * c = 1 := sub_eq_zero.1 (hind (aeval 𝓑.t (p 0)) (aeval 𝓑.t (p i1Impl) * c - 1)
    (aevalMemAdjoin _ _) (sub_mem (mul_mem (aevalMemAdjoin _ _) hc) (one_mem _)) (by linear_combination -hp)).2
  have finiteIndexInProof_17 := 𝓑.mul_eq i1Impl i1Impl
  rw [hsum, 𝓑.hOneIdentity_2, hω] at finiteIndexInProof_17
  have hT0Impl : aeval 𝓑.t (𝓑.table i1Impl i1Impl 0) = c ^ 2 * aeval 𝓑.t f := (sub_eq_zero.1 (hind
    (aeval 𝓑.t (𝓑.table i1Impl i1Impl 0) - c ^ 2 * aeval 𝓑.t f) (aeval 𝓑.t (𝓑.table i1Impl i1Impl i1Impl) * c)
    (sub_mem (aevalMemAdjoin _ _) (mul_mem (pow_mem hc 2) (aevalMemAdjoin _ _))) (mul_mem (aevalMemAdjoin _ _) hc)
    (by linear_combination -finiteIndexInProof_17 + c ^ 2 * oneLeExpExp)).1)
  have aevalEqEvalEval : 𝓑.table i1Impl i1Impl 0 * p i1Impl ^ 2 = f := by
    apply transcendental_iff_injective.1 𝓑.transcendental
    simp only [map_mul, map_pow]
    rw [hT0Impl]
    linear_combination aeval 𝓑.t f * (aeval 𝓑.t (p i1Impl) * c + 1) * hAevalEqSubEqZero
  have hunit : IsUnit (p i1Impl) := hsfImpl _ ⟨𝓑.table i1Impl i1Impl 0, by rw [← aevalEqEvalEval]; ring⟩
  have hNatDegreeEqNatDegreeEqZeroOfIsUnit : (p i1Impl).natDegree = 0 := natDegree_eq_zero_of_isUnit hunit
  have hTableDistinct : 𝓑.table i1Impl i1Impl 0 ≠ 0 := by
    rintro h
    rw [h, zero_mul] at aevalEqEvalEval
    exact rEqZero aevalEqEvalEval.symm
  have hTableEqNatDegree : (𝓑.table i1Impl i1Impl 0).natDegree = f.natDegree := by
    rw [← aevalEqEvalEval, natDegree_mul hTableDistinct (pow_ne_zero _ hunit.ne_zero), natDegree_pow, hNatDegreeEqNatDegreeEqZeroOfIsUnit]
    simp
  have hlowImpl : f.natDegree ≤ 𝓑.d i1Impl + 𝓑.d i1Impl := by
    have := 𝓑.hTableLeAdd i1Impl i1Impl 0 hTableDistinct
    rw [𝓑.d_zero] at this
    omega
  obtain ⟨κ, hκ⟩ : ∃ κ, p i1Impl = C κ := ⟨_, eq_C_of_natDegree_eq_zero hNatDegreeEqNatDegreeEqZeroOfIsUnit⟩
  rw [hκ, aeval_C] at hAevalEqSubEqZero
  have hValueNonneg_22 : κ ≠ 0 := by rintro rfl; simp [hκ] at hunit
  set e := (f.natDegree + 1) / 2 with he
  have hz : (y / 𝓑.t ^ e) ^ 2 = aeval 𝓑.t⁻¹ (reflect (2 * e) f) := by
    rw [div_pow, oneLeExpExp, ← aevalIdentity_81 ht0Impl (show f.natDegree ≤ 2 * e by omega), ← pow_mul, mul_comm e 2,
      mul_div_cancel_right₀ _ (pow_ne_zero _ ht0Impl)]
  have hzint : IsIntegral (Algebra.adjoin k {𝓑.t⁻¹}) (y / 𝓑.t ^ e) := IsIntegral.of_pow two_pos (by
    rw [hz]
    exact isIntegral_algebraMap
      (x := (⟨aeval 𝓑.t⁻¹ (reflect (2 * e) f), aeval_mem_adjoin_singleton k _⟩ : Algebra.adjoin k {𝓑.t⁻¹})))
  obtain ⟨q, hq⟩ := hinf _ hzint
  rw [hsum, 𝓑.hOneIdentity_2, 𝓑.d_zero, hω] at hq
  have hrel := sub_eq_zero.1 (hind (-aeval 𝓑.t⁻¹ (q 0))
    ((𝓑.t ^ e)⁻¹ - aeval 𝓑.t⁻¹ (q i1Impl) * c / 𝓑.t ^ 𝓑.d i1Impl)
    (neg_mem (aevalMembership_34 _ _)) (sub_mem (inv_mem (pow_mem (mem_adjoin_simple_self k _) _))
      (div_mem (mul_mem (aevalMembership_34 _ _) hc) (pow_mem (mem_adjoin_simple_self k _) _)))
    (by linear_combination hq)).2
  rw [eq_div_iff (pow_ne_zero _ ht0Impl), inv_mul_eq_iff_eq_mul₀ (pow_ne_zero _ ht0Impl)] at hrel
  have hupImpl := natDegreeLeSub (p := C κ * X ^ 𝓑.d i1Impl) (q := q i1Impl) (n := e) (d := 0) 𝓑.transcendental (by
    simp only [map_mul, aeval_C, map_pow, aeval_X, pow_zero, div_one]
    linear_combination algebraMap k K κ * hrel + 𝓑.t ^ e * aeval 𝓑.t⁻¹ (q i1Impl) * hAevalEqSubEqZero)
  rw [natDegree_C_mul_X_pow _ _ hValueNonneg_22] at hupImpl
  omega

end ArithmeticCondition_198

open ArithmeticCondition_198 in
theorem corollariesCurves_3 : ArithmeticCondition_198 := fun hRE conjInProof_3 flatAlgebraMap =>
  ⟨transcendentalAlgebraMap_4 hRE conjInProof_3 flatAlgebraMap, transcendentalSingleLeSum hRE conjInProof_3 flatAlgebraMap⟩
end Corollaries.Curves
