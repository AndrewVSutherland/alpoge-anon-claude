import P.IntegralShimuraModels.HeckeFrobenius.InrGtEqMatrix

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace PureShimura.HeckeFrobenius.P
open MvPowerSeries PureShimura.GradedRingModels PureShimura.GradedRingModels.subgroupInProof PureShimura.GradedRingModels.subgroupInProof.AlgebraicNumbersMatrixIntermediate PureShimura.IntegralExpansions PureShimura.IntegralExpansions.P PureShimura.distLeAdd.T
variable {T : subgroupInProof} {m : T.AlgebraicNumbersMatrixIntermediate} {V : ValuationSubring ℂ} {p : ℕ} {A : Subgroup T.G} {x : T.X} {I : toLexInProof m} {τ : matrixInProof_7 T}
variable {s : ℂˣ} {g : T.G} {Φ : valuationSubringArithmeticAction T}

theorem valuationLtOne_40 (G : TwoFamGenSymData m V p) : V.valuation p < 1 := let ⟨_, _, _, _, _, h⟩ := G; h.existsMvPolynomialTotalDegree.1
theorem mulIdentity_114 (b : PbImpl s g Φ) (γ : T.G) (f : T.R) : T.ρ γ (Φ f) = Φ (T.ρ (g * γ * g⁻¹) f) := fIdentity_2 fun y => by
  rw [smulInvSmulMulIdentityEq, b, b, smulInvSmulMulIdentityEq, T.mvPolynomialNeAeval]; simp [mul_smul]
theorem subEqZeroMatrixMembershipEq (b : PbImpl s g Φ) {f : T.R} (h : f ∈ T.aevalEqU A) : Φ f ∈ T.aevalEqU (cjImpl g A) := fun γ r => (mulIdentity_114 b γ f).trans (congrArg Φ (h _ r))
theorem matrixInProof_237 (b : PbImpl s g Φ) {j : ℕ} {f : T.R} (h : T.matrixInProof_16 j f) : T.matrixInProof_16 j (Φ f) := fun t y => by
  simp only [b _ f, T.mvPolynomialNeAeval, smul_smul, mul_comm s t]; simpa only [smul_smul] using h t (s • g • y)
theorem mulAssocSubgroupMem (o : A ∈ T.Op) (g : T.G) : cjImpl g A ∈ T.Op := (T.up _ ((T.up A o).2.2 g⁻¹)).1 _ (by
  rintro _ ⟨a, r, rfl⟩; simpa [mul_assoc] using r)
theorem gMemA (x : T.X) (o : A ∈ T.Op) (le : A ≤ m.Γ) (a : g ∈ m.Γ) (h : ∀ f ∈ T.aevalEqU A, T.ρ g f = f) : g ∈ A :=
  m.valuationBoundTransEq (x := x) o le a fun f r => by rw [← T.algebraicNumbersIdentity g f x, h f r]
theorem affineHeightLeAdd {H : Subgroup T.G} (le : H ≤ m.Γ) (o : A ∈ T.Op) : ∃ (ι : Type) (_ : Fintype ι) (γ : ι → T.G), (∀ i, γ i ∈ H) ∧
    (∃ i, γ i ∈ A) ∧ ∀ f ∈ T.aevalEqU A, (∀ h ∈ H, ∃ i, T.ρ h f = T.ρ (γ i) f) ∧ ∑ i, T.ρ (γ i) f ∈ T.aevalEqU H ∧
      ∏ i, T.ρ (γ i) f ∈ T.aevalEqU H := by
  haveI : (A.subgroupOf H).FiniteIndex := ⟨mt (Subgroup.relIndex_eq_zero_of_le_right le) (m.op.2 A o)⟩
  haveI := Fintype.ofFinite (H ⧸ A.subgroupOf H)
  refine ⟨H ⧸ A.subgroupOf H, inferInstance, fun q => q.out, fun q => q.out.2, ⟨(1 : H), ?_⟩, fun f r => ?_⟩
  · obtain ⟨t, e⟩ := QuotientGroup.mk_out_eq_mul (A.subgroupOf H) 1
    simp only [e, one_mul]; exact t.2
  have k : ∀ h : H, T.ρ (h : H ⧸ A.subgroupOf H).out f = T.ρ h f := fun h => by
    obtain ⟨t, e⟩ := QuotientGroup.mk_out_eq_mul (A.subgroupOf H) h
    rw [e]; exact (mulIdentity_26 _ _ _).trans (congrArg _ (r _ t.2))
  have k' : ∀ (h : H) (q : H ⧸ A.subgroupOf H), T.ρ h (T.ρ q.out f) = T.ρ (MulAction.toPerm h q).out f := fun h q => by
    rw [MulAction.toPerm_apply, ← MulAction.Quotient.coe_smul_out, k]; exact (mulIdentity_26 _ _ f).symm
  exact ⟨fun h a => ⟨_, (k ⟨h, a⟩).symm⟩, fun h a => (map_sum _ _ _).trans (Fintype.sum_equiv _ _ _ (k' ⟨h, a⟩)),
    fun h a => (map_prod _ _ _).trans (Fintype.prod_equiv _ _ _ (k' ⟨h, a⟩))⟩
theorem aevalEqSubring : ValuationSubringCondition_5 := by
  rintro T m V p ⟨-, _, _, _, -, h⟩ w u A o y t
  obtain ⟨B, i, l⟩ := m.subringInProof_39 o
  obtain ⟨ι, _, a, a1, ⟨i₀, a2⟩, a3⟩ := affineHeightLeAdd (m := m) le_rfl l.op
  obtain ⟨q, _, e⟩ := u.cenImpl B
  choose R R1Impl R2Impl using fun j => isPrimeIffValuation (A := B) (t.smul (inv_mem (a1 j))).1
  obtain ⟨j, -, r⟩ := (Ideal.subset_union_prime (s := Finset.univ) (f := R) i₀ i₀ (fun i _ _ _ => R1Impl i) (I := q)).1 fun b hb => by
    have n := (e (∏ i, ⟨_, l.adjoinLeSubmodule V (a1 i) b.2⟩)).1 (q.mem_of_dvd (Finset.dvd_prod_of_mem _ (Finset.mem_univ i₀))
      ((Subtype.ext ((m.valuationBound_12.1 b.2).1 _ a2) : ⟨_, l.adjoinLeSubmodule V (a1 i₀) b.2⟩ = b).symm ▸ hb))
    rw [SubmonoidClass.coe_finset_prod] at n
    by_contra z
    refine (aevalIdentityEqMvPolynomial t.1 ((u ⟨_, h.fderivIdentity (a3 _ (m.valuationBound_12.1 b.2).1).2.2 (m.valuationBound_12.1 (prod_mem fun i _ => l.adjoinLeSubmodule V (a1 i) b.2)).2⟩).2.1 n)).ne ?_
    rw [map_prod, map_prod]
    exact Finset.prod_eq_one fun i k => (valuationIffCoeff V (vMembership_2 t.1 (l.adjoinLeSubmodule V (a1 i) b.2))).2 fun v =>
      z (Set.mem_biUnion k ((R2Impl i b).2 (smulInvSmulMulIdentityEq (a i) y b.1 ▸ v)))
  exact ⟨_, inv_mem (a1 j), t.smul (inv_mem (a1 j)), fun f k b => (R2Impl j _).1 (r ((e ⟨f, cardLePow_5 i k⟩).2 b))⟩
def mvPolynomialInProof_2 (m : T.AlgebraicNumbersMatrixIntermediate) (E : Set T.R) : Subgroup T.G where
  carrier := {γ | γ ∈ m.Γ ∧ ∀ e ∈ E, T.ρ γ e = e}
  mul_mem' a b := ⟨mul_mem a.1 b.1, fun e r => by rw [mulIdentity_26, b.2 e r, a.2 e r]⟩
  one_mem' := ⟨one_mem _, fun e _ => by simp⟩
  inv_mem' {γ} a := ⟨inv_mem a.1, fun e r => (T.ρ γ).injective (by rw [fIdentity_3, a.2 e r])⟩
theorem valuationIdentity_32 (G : TwoFamGenSymData m V p) (c : OverValuationCondition m V x I τ) :
    V.valuation (T.ev x (m.z (I 0) * m.J I)) = 1 ∧ V.valuation (T.ev x (m.z (I 0))) = 1 := by
  obtain ⟨d, -, u⟩ := c.2.1
  have l := fun a h => (V.valuation_le_one_iff _).2 (m.vMembership (K := ⊤) c.1.1 a h)
  rw [prodMemF, map_mul, map_mul] at u
  have a := eq_one_of_one_le_mul_right (l _ (m.aevalMemDegree V d)) (l _ (mul_mem (m.lamMembership V _) (topMembership G I))) u.ge
  exact ⟨a, eq_one_of_one_le_mul_left (l _ (m.lamMembership V _)) (l _ (topMembership G I)) (by rw [← map_mul, ← map_mul, a])⟩
variable (inj : ValuationSubringAevalCondition) (G : TwoFamGenSymData m V p) (c : OverValuationCondition m V x I τ)
include inj G c
theorem subringInProof_116 {a : T.R} (h : a ∈ m.A V ⊤) : subringInProof_21 V (τ a) := ((inj T m V p G x).2 I τ c ⟨a, h⟩).1
theorem fEqZero_4 {f : T.R} (h : τ f = 0) : f = 0 := by
  obtain ⟨w, u, k⟩ := matrixMemSubgroup inj T m V p G x I τ c
  obtain ⟨-, _, _, _, -, valuationLtOne⟩ := G
  obtain ⟨a, e⟩ := valuationLtOne.val u (T.ι f)
  obtain rfl | a0 := eq_or_ne a 0
  · exact (map_eq_zero_iff _ injectiveInProof_4).1 (by simpa using e)
  have z : τ (algebraMap AlgebraicNumbersImpl _ a⁻¹ * f) = 0 := by rw [map_mul, h, mul_zero]
  have := (k _ (by rw [z]; exact fun _ => zero_mem _)).2.2 (by rw [z]; exact fun _ => by simp)
  rw [map_mul, map_mul, e, ← map_mul, ← map_mul, ← map_mul, inv_mul_cancel₀ a0, map_one, map_one, map_one] at this
  exact absurd this (lt_irrefl _)
theorem subringInProof_282 (r : m.RationalPointInProof AlgebraicNumbersImpl x) {E : Set T.R} (fin : E.Finite) (hE : ∀ e ∈ E, subringInProof_21 V (τ e)) {f : T.R} (h : f ∈ T.aevalEqU (mvPolynomialInProof_2 m E))
    (i : IsIntegral (m.A V ⊤) f) : subringInProof_21 V (τ f) := by
  let S := (subringMvPowerSeries_8 V _).comap (τ : T.R →+* matrixInProof_9 T ℂ)
  have pS : ∀ n : ℕ, (p : T.R) ^ n ∈ S := fun n => pow_mem (natCast_mem S p) n
  have k : ∀ y ∈ Subring.closure (T.ι '' ((T.coeffEqSupport ⊤ ⊤ : Set T.R) ∪ (.range m.z ∪ E))), ∃ (n : ℕ) (a : T.R), p ^ n * a ∈ S ∧ T.ι a = y :=
    fun y t => Subring.closure_induction (by
      rintro _ ⟨_, ⟨a, -, rfl⟩ | ⟨j, rfl⟩ | t, rfl⟩
      · obtain ⟨n, q⟩ := powMemW V G.1 (valuationLtOne_40 G) (mem_algebraicClosure_iff.1 a.2)
        exact ⟨n, _, subringIff_11.2 (subringInProof_116 inj G c (by simpa using m.supportedMembership (c := p ^ n * a) (by simpa using q))), rfl⟩
      · exact ⟨0, _, mul_mem (pS 0) (subringIff_11.2 (subringInProof_116 inj G c (m.lamMembership V j))), rfl⟩
      · exact ⟨0, _, mul_mem (pS 0) (subringIff_11.2 (hE _ t)), rfl⟩) ⟨0, 0, by simp, map_zero _⟩ ⟨0, 1, by simp, map_one _⟩ (by
      rintro _ _ - - ⟨n, a, u, rfl⟩ ⟨n', a', u', rfl⟩
      exact ⟨n + n', a + a', by convert add_mem (mul_mem (pS n') u) (mul_mem (pS n) u') using 1; ring, map_add _ _ _⟩) (by
      rintro _ - ⟨n, a, u, rfl⟩
      exact ⟨n, -a, by simpa using u, map_neg _ _⟩) (by
      rintro _ _ - - ⟨n, a, u, rfl⟩ ⟨n', a', u', rfl⟩
      exact ⟨n + n', a * a', by convert mul_mem u u' using 1; ring, map_mul _ _ _⟩) t
  obtain ⟨y, hy, y', hy', e⟩ := Subfield.mem_closure_iff.1 (gMemH T m E f fin fun γ a b => h γ ⟨a, b⟩)
  obtain ⟨n, a, u, rfl⟩ := k y hy
  obtain ⟨n', b, u', rfl⟩ := k y' hy'
  obtain rfl | b0Impl := eq_or_ne b 0
  · rw [map_zero, div_zero] at e
    rw [(map_eq_zero_iff _ injectiveInProof_4).1 e.symm, map_zero]; exact fun _ => zero_mem _
  obtain rfl : a = f * b := injectiveInProof_4 (by rw [map_mul, ← e, div_mul_cancel₀ _ ((map_ne_zero_iff _ injectiveInProof_4).2 b0Impl)])
  obtain ⟨Q, LatticeSubmoduleCondition, IsNoetherianRingIsAlgebraicCondition, valuationSubringInProof_4⟩ : ∃ Q, Q ≠ 0 ∧ Q ∈ S ∧ Q * f ∈ S := ⟨p ^ n * (p ^ n' * b), by simp [G.1.ne_zero, b0Impl], mul_mem (pS n) u',
    by convert mul_mem (pS n') u using 1; ring⟩
  obtain ⟨P, colIdentityMemValuationSubring, BinaryPolynomialImpl⟩ := i
  refine mvPowerSeriesCoeff_3 V _ _ (τ (Q ^ P.natDegree)) (fun z => pow_ne_zero _ LatticeSubmoduleCondition (fEqZero_4 inj G c z)) (fun a => ⟨coeffMemAlgebraicNumbers G c r _ a, coeffMemAlgebraicNumbers G c r _ a⟩)
    fun n => subringIff_11.1 ?_
  rw [← map_pow, ← map_mul]
  change _ * _ ∈ S
  rw [← Polynomial.aeval_X_pow (R := m.A V ⊤) (x := f), ← Polynomial.aeval_modByMonic_eq_self_of_root (q := P) BinaryPolynomialImpl,
    Polynomial.aeval_eq_sum_range' (Nat.lt_succ_of_le (Polynomial.natDegree_modByMonic_le _ colIdentityMemValuationSubring)), Finset.mul_sum]
  refine sum_mem fun j t => ?_
  obtain ⟨d, e⟩ := Nat.exists_eq_add_of_le' (Nat.le_of_lt_succ (Finset.mem_range.1 t))
  rw [Algebra.smul_def, mul_left_comm, e, pow_add, mul_assoc, ← mul_pow]
  exact mul_mem (subringIff_11.2 (subringInProof_116 inj G c (Subtype.property _))) (mul_mem (pow_mem IsNoetherianRingIsAlgebraicCondition _) (pow_mem valuationSubringInProof_4 _))
omit inj G c
def submoduleGtCoeff (n : ℕ) : Fin (n + 1) → MvPowerSeries (Fin n) ℂ := Fin.cons 0 MvPowerSeries.X
theorem constantCoeffEqZero_7 (n : ℕ) : ∀ b, constantCoeff (submoduleGtCoeff n b) = 0 := Fin.cases (map_zero _) fun _ => constantCoeff_X _
theorem rangeMembership_23 (n : ℕ) : ∀ b, submoduleGtCoeff n b ∈ (map (jW V)).range := Fin.cases (zero_mem _) fun b => ⟨.X b, map_X _ _⟩
def constantCoeffEqAdd {σ σ' : Type} [Finite σ] {a : σ → MvPowerSeries σ' ℂ} (z : ∀ b, constantCoeff (a b) = 0) (τ : T.R →ₐ[AlgebraicNumbersImpl] MvPowerSeries σ ℂ) :
    T.R →ₐ[AlgebraicNumbersImpl] MvPowerSeries σ' ℂ := ((substAlgHom (hasSubst_of_constantCoeff_zero z)).restrictScalars AlgebraicNumbersImpl).comp τ
section
variable {σ σ' : Type} [Finite σ] {a : σ → MvPowerSeries σ' ℂ} (z : ∀ b, constantCoeff (a b) = 0) (τ : T.R →ₐ[AlgebraicNumbersImpl] MvPowerSeries σ ℂ)
theorem uIdentity_8 (f : T.R) : constantCoeffEqAdd z τ f = subst a (τ f) := substAlgHom_apply (hasSubst_of_constantCoeff_zero z) (τ f)
theorem addIdentity_785 {f : T.R} {y : ℂ} {F} (h : τ f = C y + F) : constantCoeffEqAdd z τ f = C y + subst a F := by
  rw [← substAlgHom_apply (hasSubst_of_constantCoeff_zero z)]
  exact (congrArg (substAlgHom (R := ℂ) (hasSubst_of_constantCoeff_zero z)) h).trans ((map_add _ _ _).trans (congrArg (· + _)
    ((substAlgHom (R := ℂ) (hasSubst_of_constantCoeff_zero z)).commutes y)))
theorem constantCoeffIdentity_10 (f : T.R) : constantCoeff (constantCoeffEqAdd z τ f) = constantCoeff (τ f) := by
  rw [addIdentity_785 z τ (add_sub_cancel (C (constantCoeff (τ f))) _).symm, map_add, constantCoeff_C,
    constantCoeff_subst_eq_zero (hasSubst_of_constantCoeff_zero z) z (by simp), add_zero]
theorem addIdentity_455 {f : T.R} {y : ℂ} {b} (h : τ f = C y + .X b) : constantCoeffEqAdd z τ f = C y + a b := by
  rw [addIdentity_785 z τ h, subst_X (hasSubst_of_constantCoeff_zero z)]
end
abbrev idealInProof (τ : matrixInProof_7 T) := constantCoeffEqAdd (constantCoeffEqZero_7 T.n) τ
theorem succGt_4 (t : inrInl m x I τ) : T.SubringDerivationMvPowerSeriesData x (m.z (I 0)) (fun b => m.z (I b.succ)) (idealInProof τ) :=
  ⟨fun f => (constantCoeffIdentity_10 _ _ f).trans (t.1 f), (addIdentity_455 _ _ (t.2 0)).trans (add_zero _), fun b => addIdentity_455 _ _ (t.2 b.succ)⟩
theorem idealMemRange (G : TwoFamGenSymData m V p) (c : OverValuationCondition m V x I τ) (r : m.RationalPointInProof AlgebraicNumbersImpl x) {f : T.R} (h : subringInProof_21 V (τ f)) : idealInProof τ f ∈ (map (jW V)).range :=
  uIdentity_8 _ τ f ▸ rangeMembership_11 injectiveInProof_93 (constantCoeffEqZero_7 _) (rangeMembership_23 _) (genMembership_2.2 ⟨h, coeffMemAlgebraicNumbers G c r f⟩)
theorem coeffMemAlgebraicNumbers_2 (G : TwoFamGenSymData m V p) (c : OverValuationCondition m V x I τ) (r : m.RationalPointInProof AlgebraicNumbersImpl x) (f : T.R) (a) : coeff a (idealInProof τ f) ∈ AlgebraicNumbersImpl := by
  have k : ∀ {σ : Type} {F : MvPowerSeries σ ℂ}, F ∈ (map (algebraMap AlgebraicNumbersImpl ℂ)).range ↔ ∀ a, coeff a F ∈ AlgebraicNumbersImpl :=
    rangeIffCoeff.trans (forall_congr' fun _ => ⟨fun ⟨y, e⟩ => e ▸ y.2, fun h => ⟨⟨_, h⟩, rfl⟩⟩)
  exact k.1 (uIdentity_8 _ τ f ▸ rangeMembership_11 Subtype.val_injective (constantCoeffEqZero_7 _) (fun b => k.2 (genMembership_2.1 (rangeMembership_23 (V := V) _ b)).2)
    (k.2 (coeffMemAlgebraicNumbers G c r f))) a
theorem isAlgebraicFieldCoeffMembership (pu : SubgroupPrimeCondition) (G : TwoFamGenSymData m V p) (c : OverValuationCondition m V x I τ) (r : m.RationalPointInProof AlgebraicNumbersImpl x) (l : subringInProof m A) (h : ∀ f ∈ m.B V A, subringInProof_21 V (idealInProof τ f)) :
    m.Et V A := let ⟨hp, K, π, s, d, valuationLtOne⟩ := G
  pu T m V K π s p hp d valuationLtOne A l.1 l.2.1 l.2.2 (.inr ⟨x, I, idealInProof τ, c.1, r, (valuationIdentity_32 ⟨hp, K, π, s, d, valuationLtOne⟩ c).1, succGt_4 c.2.2, h⟩)
theorem leRflSubring (pu : SubgroupPrimeCondition) (inj : ValuationSubringAevalCondition) : RationalPointAlgebraicNumbers_3 := by
  intro T m V p G x I τ c r E h
  obtain ⟨A, l, k⟩ := m.intCard fun e : E => e.1
  obtain ⟨ι, _, γ, -, -, q⟩ := affineHeightLeAdd (m := m) le_rfl l.op
  let E' := {y | ∃ f ∈ E, ∃ g ∈ m.Γ, y = T.ρ g f}
  have L : subringInProof m (mvPolynomialInProof_2 m E') := ⟨(T.up A l.op).1 _ fun a t => ⟨l.le t, by
      rintro _ ⟨f, u, g, v, rfl⟩; exact (m.valuationBound_12.1 (l.adjoinLeSubmodule ⊤ v (fMemTop_3 (k ⟨f, u⟩)))).1 a t⟩, fun _ a => a.1, ⟨fun a t b => ⟨(b * a * b⁻¹).2, by
      rintro _ ⟨f, u, g, v, rfl⟩
      change T.ρ (b.1 * a.1 * b.1⁻¹) _ = _
      rw [mulIdentity_26, mulIdentity_26, show T.ρ a.1 (T.ρ b.1⁻¹ (T.ρ g f)) = _ from t.2 _ ⟨f, u, _, mul_mem (inv_mem b.2) v, (mulIdentity_26 _ _ _).symm⟩, fIdentity_3]⟩⟩⟩
  refine ⟨_, L, isAlgebraicFieldCoeffMembership pu G c r L fun f t => (genMembership_2.1 (idealMemRange G c r (subringInProof_282 inj G c r ((Set.finite_range fun i : ι × E =>
    T.ρ (γ i.1) i.2.1).subset ?_) ?_ (m.valuationBound_12.1 t).1 (m.valuationBound_12.1 t).2))).1, fun f u a t => t.2 f ⟨f, u, 1, one_mem _, by simp⟩⟩ <;>
    rintro _ ⟨f, u, g, v, rfl⟩
  exacts [let ⟨i, e⟩ := (q f (k ⟨f, u⟩)).1 g v; ⟨(i, ⟨f, u⟩), e.symm⟩, h f u g v]
theorem idealIdentity_6 (G : TwoFamGenSymData m V p) (c : OverValuationCondition m V x I τ) (r : m.RationalPointInProof AlgebraicNumbersImpl x) (fx : ∀ f, T.ev x (Φ f) = T.ev x f) (h : ∀ i, subringInProof_21 V (τ (Φ (m.z i)))) :
    ∃ (φ : Fin T.n → MvPowerSeries (Fin T.n) ℂ) (u u' : MvPowerSeries (Fin T.n) ℂ), (∀ b, constantCoeff (φ b) = 0 ∧ φ b ∈ (map (jW V)).range) ∧
      u ∈ (map (jW V)).range ∧ u' ∈ (map (jW V)).range ∧ u * u' = 1 ∧ constantCoeff u = 1 ∧
      (∀ j f, T.matrixInProof_16 j f → idealInProof τ (Φ f) * u ^ j = subst φ (idealInProof τ f)) ∧ idealInProof τ (Φ (m.z (I 0))) * u = C (T.ev x (m.z (I 0))) ∧
      ∀ b, idealInProof τ (Φ (m.z (I b.succ))) * u = C (T.ev x (m.z (I b.succ))) + φ b := by
  obtain ⟨t1, t2, t3Impl⟩ := succGt_4 c.2.2
  have isAdicCompleteSpan : ∀ i, (C (T.ev x (m.z i)) : MvPowerSeries (Fin T.n) ℂ) ∈ (map (jW V)).range := fun i => ⟨C ⟨⟨_, r i⟩, c.1.1 i⟩, map_C _ _⟩
  obtain ⟨h', a1, a2⟩ := mulEqOne_53 (idealMemRange G c r (h (I 0))) (by rw [t1, fx, (valuationIdentity_32 G c).2])
  obtain ⟨u, euImpl⟩ : ∃ u, u = C (T.ev x (m.z (I 0))) * h' := ⟨_, rfl⟩
  have valuationSubringInProof_7 : u ∈ (map (jW V)).range := euImpl ▸ mul_mem (isAdicCompleteSpan _) a1
  have u1 : constantCoeff u = 1 := by rw [euImpl, map_mul, constantCoeff_C, ← fx, ← t1, ← map_mul, a2, map_one]
  obtain ⟨u', b1Impl, b2Impl⟩ := mulEqOne_53 valuationSubringInProof_7 (by rw [u1, map_one])
  let σ := (Polynomial.eval₂AlgHom ((idealInProof τ).comp (Φ : T.R →ₐ[AlgebraicNumbersImpl] T.R)) u fun _ => Commute.all _ _).comp T.gam
  have s1 : ∀ j f, T.matrixInProof_16 j f → σ f = idealInProof τ (Φ f) * u ^ j := fun j f d =>
    (congrArg (Polynomial.eval₂ _ u) (gamEqMonomial d)).trans (Polynomial.eval₂_monomial _ _)
  have s2 : ∀ f, constantCoeff (σ f) = T.ev x f := fun f => by
    rw [fEqRange f, map_sum, map_sum, map_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [s1 j _ (matrixGam f j), map_mul, map_pow, u1, one_pow, mul_one, t1, fx]
  have z : ∀ b : Fin T.n, constantCoeff (σ (m.z (I b.succ)) - C (T.ev x (m.z (I b.succ)))) = 0 := fun b => by simp [s2]
  have e0 : idealInProof τ (Φ (m.z (I 0))) * u = C (T.ev x (m.z (I 0))) := by rw [euImpl, mul_left_comm, a2, mul_one]
  obtain ⟨d, k, n⟩ := valueNeZero_89 c
  refine ⟨_, u, u', fun b => ⟨z b, sub_mem (s1 1 _ (m.z1Impl _) ▸ mul_mem (idealMemRange G c r (h _)) (pow_mem valuationSubringInProof_7 1)) (isAdicCompleteSpan _)⟩, valuationSubringInProof_7, b1Impl, b2Impl, u1,
    fun j f t => (s1 j f t).symm.trans ((zModIdentity_9 G k n σ (constantCoeffEqAdd z (idealInProof τ)) s2 (fun f => (constantCoeffIdentity_10 _ _ f).trans (t1 f)) (Fin.cases ?_ fun b => ?_) f).trans
      (uIdentity_8 _ _ f)), e0, fun b => by rw [add_sub_cancel, s1 1 _ (m.z1Impl _), pow_one]⟩
  · rw [s1 1 _ (m.z1Impl _), pow_one, e0, addIdentity_785 z _ (t2.trans (add_zero _).symm), ← substAlgHom_apply (hasSubst_of_constantCoeff_zero z),
      map_zero, add_zero]
  · rw [addIdentity_455 z _ (t3Impl b), add_sub_cancel]

end PureShimura.HeckeFrobenius.P
