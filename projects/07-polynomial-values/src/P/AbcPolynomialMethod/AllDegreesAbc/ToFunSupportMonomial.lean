import P.AbcPolynomialMethod.AllDegreesAbc.ArithmeticCondition

open scoped BigOperators
noncomputable section
namespace Arithmetic.E.ConstantHAbcStatementCondition
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial

section
variable {ι φ : Type} {s : ℕ} (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (n k : ℕ) (hn : 0 < n)
  (τ : ι → ℝ) (N : ℕ)

theorem depInProof_84 (m : ℕ) :
    depInProof_3 (φ := φ) (s := s) p n k τ (Finsupp.single (tendstoAtTop n hn) m) = m := by
  unfold depInProof_3
  rw [Finsupp.weight_apply, Finsupp.sum_single_index (by simp)]
  simp [tendstoAtTop, aevalIff_5, inlInr_14]

theorem depIdentity_64 (a b : ProjectiveVarietiesCondition (fun _ : ArithmeticCarrier ι φ s => n)) :
    depInProof_3 p n k τ (a + b) = depInProof_3 p n k τ a + depInProof_3 p n k τ b := by
  unfold depInProof_3
  exact map_add _ a b

theorem supportMonomialEqMonomial (F : idealMvPowerSeries K (fun _ : ArithmeticCarrier ι φ s => n)) (S : Finset (ProjectiveVarietiesCondition (fun _ : ArithmeticCarrier ι φ s => n)))
    (hS : F.support ⊆ S) :
    supportMonomial p K n k hn τ N F = ∑ a ∈ S, monomial (a + Finsupp.single (tendstoAtTop n hn) (N - depInProof_3 p n k τ a)) (F.coeff a) := by
  unfold supportMonomial
  refine Finset.sum_subset hS fun a _ ha => ?_
  rw [notMem_support_iff.mp ha, monomial_zero]

theorem supportMonomialIdentity_2 (F G : idealMvPowerSeries K (fun _ : ArithmeticCarrier ι φ s => n)) :
    supportMonomial p K n k hn τ N (F + G) = supportMonomial p K n k hn τ N F + supportMonomial p K n k hn τ N G := by
  classical
  have hS : (F + G).support ⊆ F.support ∪ G.support := by
    intro a ha
    rw [Finset.mem_union]
    by_contra h
    push_neg at h
    rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_add, notMem_support_iff.mp h.1, notMem_support_iff.mp h.2, add_zero] at ha
    exact ha rfl
  rw [supportMonomialEqMonomial p K n k hn τ N (F + G) (F.support ∪ G.support) hS,
    supportMonomialEqMonomial p K n k hn τ N F (F.support ∪ G.support) Finset.subset_union_left,
    supportMonomialEqMonomial p K n k hn τ N G (F.support ∪ G.support) Finset.subset_union_right,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [MvPolynomial.coeff_add, map_add]

theorem supportMonomialIdentity_10 (c : K) (F : idealMvPowerSeries K (fun _ : ArithmeticCarrier ι φ s => n)) :
    supportMonomial p K n k hn τ N (c • F) = c • supportMonomial p K n k hn τ N F := by
  rw [supportMonomialEqMonomial p K n k hn τ N (c • F) F.support support_smul, supportMonomial, Finset.smul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [MvPolynomial.coeff_smul, smul_monomial]

def supportMonomial.toFunSupportMonomial : idealMvPowerSeries K (fun _ : ArithmeticCarrier ι φ s => n) →ₗ[K] idealMvPowerSeries K (fun _ : ArithmeticCarrier ι φ s => n) where
  toFun := supportMonomial p K n k hn τ N
  map_add' := supportMonomialIdentity_2 p K n k hn τ N
  map_smul' := supportMonomialIdentity_10 p K n k hn τ N

theorem sumIdentity_147 {α : Type*} (S : Finset α) (f : α → idealMvPowerSeries K (fun _ : ArithmeticCarrier ι φ s => n)) :
    supportMonomial p K n k hn τ N (∑ i ∈ S, f i) = ∑ i ∈ S, supportMonomial p K n k hn τ N (f i) :=
  map_sum (supportMonomial.toFunSupportMonomial p K n k hn τ N) f S

theorem monomialIdentity_3 (b : ProjectiveVarietiesCondition (fun _ : ArithmeticCarrier ι φ s => n)) (c : K) :
    supportMonomial p K n k hn τ N (monomial b c) = monomial (b + Finsupp.single (tendstoAtTop n hn) (N - depInProof_3 p n k τ b)) c := by
  classical
  rw [supportMonomialEqMonomial p K n k hn τ N _ {b} support_monomial_subset, Finset.sum_singleton, MvPolynomial.coeff_monomial,
    if_pos rfl]

theorem supportMonomialMemRestrictSupport (F : idealMvPowerSeries K (fun _ : ArithmeticCarrier ι φ s => n)) (S : Set (ProjectiveVarietiesCondition (fun _ : ArithmeticCarrier ι φ s => n)))
    (h : ∀ a ∈ F.support, a + Finsupp.single (tendstoAtTop n hn) (N - depInProof_3 p n k τ a) ∈ S) :
    supportMonomial p K n k hn τ N F ∈ restrictSupport K S := by
  unfold supportMonomial
  refine Submodule.sum_mem _ fun a ha => ?_
  rw [mem_restrictSupport_iff]
  intro x hx
  have hx' := support_monomial_subset (Finset.mem_coe.mp hx)
  rw [Finset.mem_singleton] at hx'
  rw [hx']
  exact h a ha

theorem depLeN {F : idealMvPowerSeries K (fun _ : ArithmeticCarrier ι φ s => n)} (hF : F ∈ submoduleInProof_141 p K n k τ N)
    {a : ProjectiveVarietiesCondition (fun _ : ArithmeticCarrier ι φ s => n)} (ha : a ∈ F.support) : depInProof_3 p n k τ a ≤ N := by
  unfold submoduleInProof_141 at hF
  exact ((mem_restrictSupport_iff K).mp hF) (Finset.mem_coe.mpr ha)

theorem supportMonomialIdentity_4 (N' : ℕ) {F G : idealMvPowerSeries K (fun _ : ArithmeticCarrier ι φ s => n)} (hF : F ∈ submoduleInProof_141 p K n k τ N)
    (hG : G ∈ submoduleInProof_141 p K n k τ N') :
    supportMonomial p K n k hn τ (N + N') (F * G) = supportMonomial p K n k hn τ N F * supportMonomial p K n k hn τ N' G := by
  have hFG : F * G = ∑ a ∈ F.support, ∑ b ∈ G.support, monomial (a + b) (F.coeff a * G.coeff b) := by
    conv_lhs => rw [as_sum F, as_sum G]
    rw [Finset.sum_mul_sum]
    simp only [monomial_mul]
  rw [hFG, supportMonomialEqMonomial p K n k hn τ N F F.support subset_rfl,
    supportMonomialEqMonomial p K n k hn τ N' G G.support subset_rfl, Finset.sum_mul_sum]
  simp only [sumIdentity_147, monomialIdentity_3]
  refine Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b hb => ?_
  have h1 := depLeN p K n k τ N hF ha
  have h2 := depLeN p K n k τ N' hG hb
  rw [monomial_mul, depIdentity_64,
    show N + N' - (depInProof_3 p n k τ a + depInProof_3 p n k τ b) = (N - depInProof_3 p n k τ a) + (N' - depInProof_3 p n k τ b) by omega,
    Finsupp.single_add]
  congr 1
  abel

theorem supportMonomial_21 : supportMonomial (ι := ι) (φ := φ) (s := s) p K n k hn τ N 1 = X (tendstoAtTop n hn) ^ N := by
  rw [← C_1, C_apply, monomialIdentity_3, X_pow_eq_monomial]
  congr 1
  simp [depInProof_3]

theorem subfieldMembership_2 {F : idealMvPowerSeries K (fun _ : ArithmeticCarrier ι φ s => n)} (hF : F ∈ submoduleInProof_141 p K n k τ N) :
    supportMonomial p K n k hn τ N F ∈ submoduleInProof_111 p K n k τ N := by
  unfold submoduleInProof_111
  refine supportMonomialMemRestrictSupport p K n k hn τ N F _ fun a ha => ?_
  show depInProof_3 p n k τ (a + Finsupp.single (tendstoAtTop n hn) (N - depInProof_3 p n k τ a)) = N
  rw [depIdentity_64, depInProof_84]
  have := depLeN p K n k τ N hF ha
  omega

theorem finsuppEqAevalIff (ω : ArithmeticCarrier ι φ s → ℝ) (a : ProjectiveVarietiesCondition (fun _ : ArithmeticCarrier ι φ s => n)) (m : ℕ) :
    asIdealEqP p ω (a + Finsupp.single (tendstoAtTop n hn) m) = asIdealEqP p ω a + m * (ω aevalIff_5 * natDegreeBound p (tendstoAtTop (ι := ι) (φ := φ) (s := s) n hn)) := by
  unfold asIdealEqP
  rw [map_add]
  congr 1
  rw [Finsupp.weight_apply, Finsupp.sum_single_index (by simp), nsmul_eq_mul]
  rfl

theorem outPrime_32 : natDegreeBound p (tendstoAtTop (ι := ι) (φ := φ) (s := s) n hn) = 1 / (p : ℝ) ^ (n - 1) := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hpn : (p : ℝ) ^ n = (p : ℝ) ^ (n - 1) * p := by rw [← pow_succ, Nat.sub_add_cancel hn]
  simp only [natDegreeBound, tendstoAtTop, zero_add, pow_one]
  rw [hpn]
  field_simp

theorem supportMonomialMemSubmoduleDep {F : idealMvPowerSeries K (fun _ : ArithmeticCarrier ι φ s => n)} (d : ℝ) (hF : F ∈ submoduleDep p _ K 1 d) :
    supportMonomial p K n k hn τ N F ∈ submoduleDep p _ K 1 (d + N / (p : ℝ) ^ (n - 1)) := by
  unfold submoduleDep at hF ⊢
  refine supportMonomialMemRestrictSupport p K n k hn τ N F _ fun a ha => ?_
  have h1 : asIdealEqP p 1 a ≤ d := ((mem_restrictSupport_iff K).mp hF) (Finset.mem_coe.mpr ha)
  show asIdealEqP p 1 (a + Finsupp.single (tendstoAtTop n hn) (N - depInProof_3 p n k τ a)) ≤ d + N / (p : ℝ) ^ (n - 1)
  rw [finsuppEqAevalIff, outPrime_32 p n hn, Pi.one_apply, one_mul, mul_one_div]
  have h2 : ((N - depInProof_3 p n k τ a : ℕ) : ℝ) ≤ N := by exact_mod_cast Nat.sub_le _ _
  have h3 : ((N - depInProof_3 p n k τ a : ℕ) : ℝ) / (p : ℝ) ^ (n - 1) ≤ N / (p : ℝ) ^ (n - 1) := by gcongr
  linarith

theorem supportMonomialSubmoduleDep {F : idealMvPowerSeries K (fun _ : ArithmeticCarrier ι φ s => n)} (d : ℝ)
    (hF : F ∈ submoduleDep p _ K (algebraicIndependent_2 (ι := ι) (φ := φ) (s := s)) d) :
    supportMonomial p K n k hn τ N F ∈ submoduleDep p _ K (algebraicIndependent_2 (ι := ι) (φ := φ) (s := s)) d := by
  unfold submoduleDep at hF ⊢
  refine supportMonomialMemRestrictSupport p K n k hn τ N F _ fun a ha => ?_
  have h1 : asIdealEqP p algebraicIndependent_2 a ≤ d := ((mem_restrictSupport_iff K).mp hF) (Finset.mem_coe.mpr ha)
  show asIdealEqP p algebraicIndependent_2 (a + Finsupp.single (tendstoAtTop n hn) (N - depInProof_3 p n k τ a)) ≤ d
  have h0 : algebraicIndependent_2 (ι := ι) (φ := φ) (s := s) aevalIff_5 = 0 := rfl
  rw [finsuppEqAevalIff, h0, zero_mul, mul_zero, add_zero]
  exact h1

include hn in
theorem inlInrEqDep (a : ProjectiveVarietiesCondition (fun _ : ArithmeticCarrier ι φ s => n)) :
    asIdealEqP p (inlInr_3 n k τ) a = (depInProof_3 p n k τ a : ℝ) / (p : ℝ) ^ (n - 1) := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hpn : (p : ℝ) ^ n = (p : ℝ) ^ (n - 1) * p := by rw [← pow_succ, Nat.sub_add_cancel hn]
  simp only [asIdealEqP, depInProof_3, Finsupp.weight_apply, Finsupp.sum, Nat.cast_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun v _ => ?_
  obtain ⟨⟨l, j⟩, hj⟩ := v
  have hom : inlInr_3 n k τ l = (inlInr_14 n k τ l : ℝ) := by rcases l with l | u | q <;> simp [inlInr_3, inlInr_14]
  simp only [natDegreeBound, nsmul_eq_mul, smul_eq_mul, Nat.cast_mul, Nat.cast_pow, hom]
  rw [hpn, pow_succ]
  field_simp

include hn in
theorem submoduleDepIffSubmodule (F : idealMvPowerSeries K (fun _ : ArithmeticCarrier ι φ s => n)) (E : ℕ) :
    F ∈ submoduleDep p _ K (inlInr_3 n k τ) E ↔ F ∈ submoduleInProof_141 p K n k τ (p ^ (n - 1) * E) := by
  have hp : (0 : ℝ) < (p : ℝ) ^ (n - 1) :=
    pow_pos (Nat.cast_pos.mpr (Fact.out : p.Prime).pos) _
  have hsetImpl : {a : ProjectiveVarietiesCondition (fun _ : ArithmeticCarrier ι φ s => n) | asIdealEqP p (inlInr_3 n k τ) a ≤ (E : ℝ)} =
      {a | depInProof_3 p n k τ a ≤ p ^ (n - 1) * E} := by
    ext a
    simp only [Set.mem_setOf_eq, inlInrEqDep p n k hn τ a]
    rw [div_le_iff₀ hp, ← Nat.cast_pow, ← Nat.cast_mul, Nat.cast_le, mul_comm]
  unfold submoduleDep submoduleInProof_141
  rw [hsetImpl]

theorem monomialIdentity_19 (e : ProjectiveVarietiesCondition (fun _ : ArithmeticCarrier ι φ s => n)) (he : e (tendstoAtTop n hn) = 0) (m : ℕ) (c : K) :
    pNeTotalDegree K n hn (monomial (e + Finsupp.single (tendstoAtTop n hn) m) c) = monomial e c := by
  have h1 : pNeTotalDegree K n hn (X (tendstoAtTop (ι := ι) (φ := φ) (s := s) n hn)) = 1 := by simp [pNeTotalDegree]
  rw [monomial_add_single, map_mul, map_pow, h1, one_pow, mul_one]
  unfold pNeTotalDegree
  rw [aeval_monomial, monomial_eq, algebraMap_eq]
  congr 1
  refine Finsupp.prod_congr fun v hvImpl => ?_
  have hv' : v ≠ tendstoAtTop n hn := by
    rintro rfl
    exact (Finsupp.mem_support_iff.mp hvImpl) he
  simp [hv']

theorem supportMonomialEqG {G : idealMvPowerSeries K (fun _ : ArithmeticCarrier ι φ s => n)} (hG : G ∈ submoduleInProof_111 p K n k τ N) :
    supportMonomial p K n k hn τ N (pNeTotalDegree K n hn G) = G := by
  classical
  have hw : ∀ b ∈ G.support, depInProof_3 p n k τ b = N := fun b hb => by
    unfold submoduleInProof_111 at hG
    exact ((mem_restrictSupport_iff K).mp hG) (Finset.mem_coe.mpr hb)
  conv_lhs => rw [as_sum G]
  conv_rhs => rw [as_sum G]
  rw [map_sum, sumIdentity_147]
  refine Finset.sum_congr rfl fun b hb => ?_
  have hwb := depIdentity_64 p n k τ (b.erase (tendstoAtTop n hn)) (Finsupp.single (tendstoAtTop n hn) (b (tendstoAtTop n hn)))
  rw [Finsupp.erase_add_single, depInProof_84, hw b hb] at hwb
  rw [show monomial b (G.coeff b) =
      monomial (b.erase (tendstoAtTop n hn) + Finsupp.single (tendstoAtTop n hn) (b (tendstoAtTop n hn))) (G.coeff b) by
    rw [Finsupp.erase_add_single]]
  rw [monomialIdentity_19 K n hn _ Finsupp.erase_same, monomialIdentity_3,
    show N - depInProof_3 p n k τ (b.erase (tendstoAtTop n hn)) = b (tendstoAtTop n hn) by omega]

end

theorem exa : PrimeSubmoduleCondition := by
  intro ι φ _ _ n s k hn τ p _ K _ N N' F G
  refine ⟨fun hF hG => ?_, ?_, ?_, fun c => ?_, fun hF => ?_, fun d hF => ?_, fun d hF => ?_, fun E => ?_,
    fun hG => ?_⟩
  · exact supportMonomialIdentity_4 p K n k hn τ N N' hF hG
  · exact supportMonomial_21 p K n k hn τ N'
  · exact supportMonomialIdentity_2 p K n k hn τ N F G
  · exact supportMonomialIdentity_10 p K n k hn τ N c F
  · exact subfieldMembership_2 p K n k hn τ N hF
  · exact supportMonomialMemSubmoduleDep p K n k hn τ N d hF
  · exact supportMonomialSubmoduleDep p K n k hn τ N d hF
  · exact submoduleDepIffSubmodule p K n k hn τ F E
  · exact supportMonomialEqG p K n k hn τ N hG

end Arithmetic.E.ConstantHAbcStatementCondition
