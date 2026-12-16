import P.IntegralShimuraModels.IntegralExpansions.GroupLe
import P.IntegralShimuraModels.IntegralExpansions.IdealMvPowerSeries
import P.IntegralShimuraModels.IntegralExpansions.MvPowerSeriesA

set_option autoImplicit false
noncomputable section
namespace PureShimura.NumberFieldValuationCondition_2
open PureShimura.GradedRingModels PureShimura.GradedRingModels.subgroupInProof PureShimura.IntegralExpansions PureShimura.IntegralExpansions.P PureShimura.HeckeFrobenius MvPowerSeries IsLocalRing
open scoped Classical
variable {T : subgroupInProof} {m : T.AlgebraicNumbersMatrixIntermediate} {V : ValuationSubring ℂ} {A : Subgroup T.G} {x y : T.X} {g : T.G} {p : ℕ} {f : T.R} {a b : ℂ}
  {I : toLexInProof m} {τ : matrixInProof_7 T} {σ : Type} {F : MvPowerSeries σ ℂ} {v : T.R →+ ℂ}

theorem supIdentity {A κ L : Type} [CommRing A] [Field κ] [Field L] (r : A →+* κ) (h : ∀ b, ∃ a a', b = r a / r a') (t : A →+* L)
    (z : ∀ a, r a = 0 ↔ t a = 0) : ∃ θ : κ →+* L, ∀ a, θ (r a) = t a := by
  let _ := r.kerLift.toAlgebra
  have := (faithfulSMul_iff_algebraMap_injective _ κ).2 r.kerLift_injective
  have := IsFractionRing.of_field (A ⧸ RingHom.ker r) κ fun b => (h b).elim fun a ⟨a', e⟩ => ⟨Ideal.Quotient.mk _ a, Ideal.Quotient.mk _ a', e⟩
  exact ⟨_, fun a => IsFractionRing.lift_algebraMap (K := κ) (RingHom.lift_injective_of_ker_le_ideal (RingHom.ker r)
    (fun a => (z a).1) fun a => (z a).2) (Ideal.Quotient.mk _ a)⟩
theorem isAlgClosedResidueField_5 {K : Type} [Field K] [IsAlgClosed K] (O : ValuationSubring K) : IsAlgClosed (ResidueField O) := .of_exists_root _ fun f u i => by
  obtain ⟨g, rfl, d, q⟩ := Polynomial.lifts_and_degree_eq_and_monic (Polynomial.mem_lifts_of_surjective residue_surjective f) u
  obtain ⟨x, e⟩ := IsAlgClosed.exists_aeval_eq_zero K g (d.trans_ne (Polynomial.degree_pos_of_irreducible i).ne')
  obtain ⟨y, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.1 (show IsIntegral O x from ⟨g, q, e⟩)
  rw [Polynomial.aeval_algebraMap_apply_eq_algebraMap_eval, map_eq_zero_iff _ (IsFractionRing.injective O K)] at e
  exact ⟨_, (Polynomial.eval_map_apply _ y).trans ((congrArg _ e).trans (map_zero _))⟩
variable (V)
abbrev matrixSubmodule := V.comap (algebraMap AlgebraicNumbersImpl ℂ)
abbrev matrixInProof_58 := ResidueField (matrixSubmodule V)
def matrixSubmodule_3 : matrixSubmodule V →+* ℂ := (algebraMap AlgebraicNumbersImpl ℂ).comp (matrixSubmodule V).subtype
def polynomialIdentity (a : ℂ) : matrixInProof_58 V := if h : a ∈ V ∧ a ∈ AlgebraicNumbersImpl then residue _ ⟨⟨a, h.2⟩, h.1⟩ else 0
def subringMvPowerSeries_9 (σ : Type) : Subring (MvPowerSeries σ ℂ) := (map (matrixSubmodule_3 V)).range
instance : IsAlgClosed (matrixInProof_58 V) := have := IsAlgClosure.isAlgClosed ℚ (K := AlgebraicNumbersImpl); isAlgClosedResidueField_5 _
variable {V}
theorem polynomialIdentityEqResidue_5 (w : matrixSubmodule V) : polynomialIdentity V (matrixSubmodule_3 V w) = residue _ w := dif_pos ⟨w.2, w.1.2⟩
theorem matrixSubmoduleIffAlgebraicNumbers : a ∈ (matrixSubmodule_3 V).range ↔ a ∈ V ∧ a ∈ AlgebraicNumbersImpl := ⟨fun ⟨w, e⟩ => e ▸ ⟨w.2, w.1.2⟩, fun h => ⟨⟨⟨a, h.2⟩, h.1⟩, rfl⟩⟩
theorem isLocalRingIffValuation (w : matrixSubmodule V) : residue _ w = 0 ↔ V.valuation (matrixSubmodule_3 V w) < 1 :=
  (residue_eq_zero_iff w).trans (((matrixSubmodule V).valuation_lt_one_iff w).trans (by rw [distLeAdd.T.comapIffValuation_8]; rfl))
theorem locallyOfFiniteTypePullback (h : a ∈ (matrixSubmodule_3 V).range) : polynomialIdentity V a = 0 ↔ V.valuation a < 1 := by obtain ⟨w, rfl⟩ := h; rw [polynomialIdentityEqResidue_5, isLocalRingIffValuation]
theorem polynomialIdentityIffValuation (h : a ∈ (matrixSubmodule_3 V).range) (k : b ∈ (matrixSubmodule_3 V).range) : polynomialIdentity V a = polynomialIdentity V b ↔ V.valuation (a - b) < 1 := by
  obtain ⟨w, rfl⟩ := h
  obtain ⟨w', rfl⟩ := k
  rw [polynomialIdentityEqResidue_5, polynomialIdentityEqResidue_5, ← map_sub, ← isLocalRingIffValuation, map_sub, sub_eq_zero]
theorem existsZModMatrix [Fact p.Prime] (l : V.valuation p < 1) : ∃ _ : Algebra (ZMod p) (matrixInProof_58 V), Algebra.IsAlgebraic (ZMod p) (matrixInProof_58 V) := by
  have := (CharP.charP_iff_prime_eq_zero Fact.out).2 ((map_natCast (residue (matrixSubmodule V)) p).symm.trans ((isLocalRingIffValuation _).2 (by rwa [map_natCast])))
  let _ := ZMod.algebra (matrixInProof_58 V) p
  refine ⟨_, ⟨fun b => ?_⟩⟩
  obtain ⟨w, rfl⟩ := residue_surjective b
  obtain ⟨f, z, e⟩ := (IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).2 (mem_algebraicClosure_iff.1 w.1.2)
  refine ⟨f.primPart.map (algebraMap ℤ _), fun o => (Nat.prime_iff_prime_int.1 (Fact.out : p.Prime)).not_unit (f.isPrimitive_primPart _
    ((Polynomial.C_dvd_iff_dvd_coeff _ _).2 fun i => (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).1
      ((Polynomial.coeff_map (algebraMap ℤ (ZMod p)) i).symm.trans (by rw [o]; rfl)))), ?_⟩
  have := IsScalarTower.of_algebraMap_eq' (R := ℤ) (S := ZMod p) (A := matrixInProof_58 V) (RingHom.ext_int _ _)
  rw [Polynomial.aeval_map_algebraMap]
  refine (Polynomial.aeval_algHom_apply (residue (matrixSubmodule V)).toIntAlgHom w _).trans ((isLocalRingIffValuation _).2 ?_)
  exact (congrArg _ ((Polynomial.aeval_algHom_apply (matrixSubmodule_3 V).toIntAlgHom w _).symm.trans
    (Polynomial.aeval_primPart_eq_zero z e))).trans_lt ((map_zero _).trans_lt zero_lt_one)
theorem comapInProof_2 {R : Type} [CommRing R] (φ : R →+* ℂ) (h : ∀ a, φ a ∈ (matrixSubmodule_3 V).range) : ∃ t : R →+* matrixInProof_58 V, ∀ a, t a = polynomialIdentity V (φ a) :=
  (cardEqAlgebraMap (matrixSubmodule_3 V) (Subtype.val_injective.comp Subtype.val_injective) φ).elim fun e q => ⟨(residue _).comp (e.comp ((RingHom.id R).codRestrict _ h)),
    fun a => (polynomialIdentityEqResidue_5 _).symm.trans (congrArg _ (q ⟨a, h a⟩))⟩
theorem coeffIff_18 : F ∈ subringMvPowerSeries_9 V σ ↔ ∀ μ, coeff μ F ∈ (matrixSubmodule_3 V).range :=
  ⟨fun ⟨G, e⟩ μ => ⟨coeff μ G, congrArg (coeff μ) e⟩, fun h => ⟨fun μ => (h μ).choose, MvPowerSeries.ext fun μ => (h μ).choose_spec⟩⟩
theorem coeffEqPolynomialIdentity_2 : ∃ t : subringMvPowerSeries_9 V σ →+* MvPowerSeries σ (matrixInProof_58 V), ∀ F μ, coeff μ (t F) = polynomialIdentity V (coeff μ F.1) :=
  (cardEqAlgebraMap (map (σ := σ) (matrixSubmodule_3 V)) (fun _ _ e => MvPowerSeries.ext fun μ => Subtype.ext (Subtype.ext (congrArg (coeff μ) e))) (.id _)).elim
    fun e q => ⟨(map (residue _)).comp e, fun F μ => (polynomialIdentityEqResidue_5 _).symm.trans (congrArg (polynomialIdentity V <| coeff μ ·) (q F))⟩
def submoduleInProof_2 : subringMvPowerSeries_9 V σ →+* MvPowerSeries σ (matrixInProof_58 V) := coeffEqPolynomialIdentity_2.choose
theorem coeffEqPolynomialIdentity (F : subringMvPowerSeries_9 V σ) (μ : σ →₀ ℕ) : coeff μ (submoduleInProof_2 F) = polynomialIdentity V (coeff μ F.1) := coeffEqPolynomialIdentity_2.choose_spec F μ
theorem submoduleEqZero_3 (F : subringMvPowerSeries_9 V σ) : submoduleInProof_2 F = 0 ↔ subringInProof_5 V F.1 := MvPowerSeries.ext_iff.trans (forall_congr' fun μ => by
  rw [coeffEqPolynomialIdentity, map_zero, locallyOfFiniteTypePullback (coeffIff_18.1 F.2 μ)])
theorem rationalPointAlgebraicNumbersMem (existsSubalgebraIsAlgebraic : RationalPointAlgebraicNumbers) (G : TwoFamGenSymData m V p) (c : OverValuationCondition m V y I τ) (r : m.RationalPointInProof AlgebraicNumbersImpl y) (h : subringInProof_21 V (τ f)) : τ f ∈ subringMvPowerSeries_9 V _ :=
  coeffIff_18.2 fun μ => matrixSubmoduleIffAlgebraicNumbers.2 ⟨h μ, (existsSubalgebraIsAlgebraic T m V p G y I τ c).1 r f μ⟩
theorem matrixSubmoduleMembership (r : m.RationalPointInProof AlgebraicNumbersImpl y) (h : T.ev y f ∈ V) : T.ev y f ∈ (matrixSubmodule_3 V).range := matrixSubmoduleIffAlgebraicNumbers.2 ⟨h, mem_algebraicClosure_iff.2 (AlgebraicNumbersMatrixIntermediate.isAlgebraicInProof_3 r f)⟩
theorem depIdentityEq {t : ℂˣ} (u : V.valuation t.1 = 1) (h : m.Pt V y) : m.Pt V (t • y) :=
  ⟨fun i => (show T.ev (t • y) (m.z i) = t.1 ^ 1 * T.ev y (m.z i) from m.z1Impl i t y).symm ▸
    mul_mem (pow_mem ((V.valuation_le_one_iff _).1 u.le) 1) (h.1 i), h.2.imp fun c q => ⟨q.1, by
    rw [show T.ev (t • y) _ = _ from m.matrixDegree c t y, map_mul, map_pow, u, one_pow, one_mul, q.2]⟩⟩
theorem valuationLtOne_16 (h : V.valuation a < 1) (k : b ∈ V) : V.valuation (a * b) < 1 :=
  (map_mul _ _ _).trans_lt ((mul_le_of_le_one_right' ((V.valuation_le_one_iff _).2 k)).trans_lt h)
theorem mulIdentity_114 {s : ℂˣ} {Φ : valuationSubringArithmeticAction T} (h : PbImpl s g Φ) (a : T.G) (f : T.R) : Φ (T.ρ a f) = T.ρ (g⁻¹ * a * g) (Φ f) := fIdentity_2 fun x => by
  rw [h, smulInvSmulMulIdentityEq, smulInvSmulMulIdentityEq, h, T.mvPolynomialNeAeval, ← mul_smul, ← mul_smul g, show g * (g⁻¹ * a * g)⁻¹ = a⁻¹ * g by group]
theorem valuationEqOne_29 {κ : Type} [Field κ] {r : m.A V ⊤ →+* κ} {s Φ φ} (h : filterInProof p s g Φ r r φ) (c : OverValuationCondition m V y I τ) (q : m.Pt V (s • g • y)) :
    SubringMapsCondition Φ r r φ τ := h.reg 1 (one_mem _) 1 (one_mem _) Φ y I τ (by simpa using h.pb) c (by simpa using q)

theorem matrixAckMembership (h : f ∈ T.aevalEqU A) (γ : m.Γ) : T.ρ (QuotientGroup.mk γ : m.SubringAlgebraMapCondition A).out.1 f = T.ρ γ.1 f := by
  obtain ⟨a, e⟩ := QuotientGroup.mk_out_eq_mul (A.subgroupOf m.Γ) γ
  rw [e, Subgroup.coe_mul, mulIdentity_26, h a.1.1 a.2]
theorem pullIdentity [Fintype (m.SubringAlgebraMapCondition A)] (h : f ∈ T.aevalEqU A) : ∑ q : m.SubringAlgebraMapCondition A, T.ρ q.out.1 f ∈ T.aevalEqU m.Γ ∧ ∏ q : m.SubringAlgebraMapCondition A, T.ρ q.out.1 f ∈ T.aevalEqU m.Γ := by
  have k : ∀ (γ : m.Γ) (q : m.SubringAlgebraMapCondition A), T.ρ γ.1 (T.ρ q.out.1 f) = T.ρ (γ • q).out.1 f := fun γ q => by
    rw [← MulAction.Quotient.mk_smul_out, matrixAckMembership h, ← mulIdentity_26]; rfl
  exact ⟨fun γ a => (map_sum _ _ _).trans (Fintype.sum_equiv (MulAction.toPerm (⟨γ, a⟩ : m.Γ)) _ _ (k ⟨γ, a⟩)),
    fun γ a => (map_prod _ _ _).trans (Fintype.prod_equiv (MulAction.toPerm (⟨γ, a⟩ : m.Γ)) _ _ (k ⟨γ, a⟩))⟩
theorem valuationLtOne_51 (G : TwoFamGenSymData m V p) (l : subringInProof m A) (e : m.Et V A) (h : m.Pt V y) (r : m.RationalPointInProof AlgebraicNumbersImpl y) : ∃ u ∈ m.B V A, V.valuation (T.ev y u) = 1 ∧
    ∀ γ ∈ m.Γ, γ ∉ A → V.valuation (T.ev y (T.ρ γ u)) < 1 := by
  obtain ⟨_, _, _, -, valuationLtOne⟩ := G.2
  have := m.haveISubgroupOf l.1
  have := Fintype.ofFinite (m.SubringAlgebraMapCondition A)
  choose u u1 primrecGtUnpair wittVector using fun q : m.SubringAlgebraMapCondition A => show ∃ u ∈ m.B V A, V.valuation (T.ev y u) = 1 ∧ (q.out.1 ∉ A → T.ev y (T.ρ q.out.1 u) = 0) from
    (em (q.out.1 ∈ A)).elim (fun a => ⟨1, one_mem _, by simp, absurd a⟩) fun a => by
      have s := h.smul (inv_mem q.out.2)
      obtain ⟨f, b⟩ := not_forall.1 fun c => a (inv_mem_iff.1 (valuationLtOne.vEqAlgebraicIndependent G.1 l.1 l.2.1 e (inv_mem q.out.2) (isSymmInProof ⟨h, s, c⟩)))
      obtain ⟨b, c⟩ := Classical.not_imp.1 b
      obtain ⟨w, d⟩ := matrixSubmoduleMembership (rationalPointSmul r _) (AlgebraicNumbersMatrixIntermediate.vMembership_2 s.1 b)
      have k : ∀ x, T.ev x (f - algebraMap AlgebraicNumbersImpl T.R w.1) = T.ev x f - T.ev (q.out.1⁻¹ • y) f := fun x => by
        rw [map_sub, AlgHom.commutes, ← d]; rfl
      exact ⟨_, sub_mem b (m.topBound l.2.1 (m.supportedMembership w.2)), (k y).symm ▸ ((V.valuation_le_one_iff _).2
        (sub_mem (AlgebraicNumbersMatrixIntermediate.vMembership_2 h.1 b) (AlgebraicNumbersMatrixIntermediate.vMembership_2 s.1 b))).eq_of_not_lt c, fun _ => by rw [smulInvSmulMulIdentityEq, k, sub_self]⟩
  refine ⟨∏ q, u q, prod_mem fun q _ => u1 q, by simp only [map_prod, primrecGtUnpair, Finset.prod_const_one], fun γ a b => ?_⟩
  rw [map_prod, map_prod, Finset.prod_eq_zero (Finset.mem_univ (QuotientGroup.mk ⟨γ, a⟩)) ((congrArg _ (matrixAckMembership (m.valuationBound_12.1 (u1 _)).1
    ⟨γ, a⟩).symm).trans (wittVector _ fun c => b ((A.mul_mem_cancel_left (inv_mem c)).1 
      ((QuotientGroup.eq (s := A.subgroupOf m.Γ) (b := ⟨γ, a⟩)).1 (QuotientGroup.out_eq' _))))), map_zero]
  exact zero_lt_one
theorem canonicalHeightsCardCondition (G : TwoFamGenSymData m V p) (o : A ∈ T.Op) {ι : Type} [Fintype ι] (u : ι → T.R) (h : ∀ i, u i ∈ T.aevalEqU A)
    (l : A.relIndex m.Γ < Fintype.card ι) : ∃ c : ι → m.A V ⊤, ∑ i, (c i).1 * u i = 0 ∧ ∃ i, c i ∉ m.aevalIdentity_2 V ⊤ := by
  obtain ⟨_, _, _, -, valuationLtOne⟩ := G.2
  have := m.haveISubgroupOf o
  have := Fintype.ofFinite (m.SubringAlgebraMapCondition A)
  obtain ⟨c, e, i, z⟩ := Fintype.not_linearIndependent_iff.1 fun q : LinearIndependent T.R fun i (q : m.SubringAlgebraMapCondition A) => T.ρ q.out.1 (u i) =>
    l.not_ge (q.fintype_card_le_finrank.trans_eq ((Module.finrank_fintype_fun_eq_card _).trans Nat.card_eq_fintype_card.symm))
  obtain ⟨B, b1Impl, b2Impl⟩ := m.intCard c
  have := m.haveISubgroupOf b1Impl.op
  have := Fintype.ofFinite (m.SubringAlgebraMapCondition B)
  obtain ⟨n, q⟩ := Finset.dvd_prod_of_mem (fun q : m.SubringAlgebraMapCondition B => T.ρ q.out.1 (c i)) (Finset.mem_univ (QuotientGroup.mk 1))
  have n1 := (pullIdentity (m := m) (b2Impl i)).2
  have n0 : c i * n ≠ 0 := by
    simpa [matrixAckMembership (b2Impl i)] using q.symm.trans_ne (Finset.prod_ne_zero_iff.2 fun q _ => (map_ne_zero_iff _ (T.ρ _).injective).2 z)
  rw [q, matrixAckMembership (b2Impl i), OneMemClass.coe_one, map_one, AlgEquiv.one_apply] at n1
  have n2Impl : n ∈ T.aevalEqU B := fun γ a => mul_left_cancel₀ z (by rw [← n1 γ (b1Impl.le a), map_mul, b2Impl i γ a])
  choose s t t1 t2 using fun j => valuationLtOne.mvPolynomialEqSubtype (pullIdentity (m := m) ((subgroupRingAut B).mul_mem (b2Impl j) n2Impl)).1
  have : Nonempty ι := ⟨i⟩
  obtain ⟨j, k⟩ := Finite.exists_max fun j => V.valuation (s j).1
  have s0 : (s j).1 ≠ 0 := fun o => by
    have := t2 i
    rw [show s i = 0 from Subtype.ext (V.valuation.zero_iff.1 (le_zero_iff.1 ((k i).trans_eq (by rw [o, map_zero])))), zero_smul,
      Finset.sum_congr rfl fun q _ => n1 _ q.out.2, Finset.sum_const, nsmul_eq_mul] at this
    exact mul_ne_zero (Nat.cast_ne_zero.2 Fintype.card_ne_zero) n0 this
  have s1 : s j ≠ 0 := fun o => s0 (congrArg Subtype.val o)
  refine ⟨fun i => ⟨_, m.supportedMembership (c := s i / s j) ((V.valuation_le_one_iff _).1 ((map_div₀ V.valuation (s i).1 (s j).1).trans_le
    (div_le_one_of_le₀ (k i) zero_le')))⟩ * t i, ?_, j, fun o => t1 j (Set.mem_of_eq_of_mem (Subtype.ext (by simp [div_self s1])) o)⟩
  simp only [Subring.coe_mul, ← Algebra.smul_def, div_eq_inv_mul, mul_smul, ← t2, smul_mul_assoc, ← Finset.smul_sum, Finset.sum_mul]
  rw [Finset.sum_comm, Finset.sum_eq_zero fun q _ => ?_, smul_zero]
  have := congrArg (T.ρ q.out.1 <| n * · (QuotientGroup.mk q.out⁻¹)) e
  simp only [Finset.sum_apply, Pi.smul_apply, matrixAckMembership (h _), smul_eq_mul, Finset.mul_sum, map_sum, map_mul, Subgroup.coe_inv, fIdentity_3,
    Pi.zero_apply, mul_zero, map_zero] at this
  exact (Finset.sum_congr rfl fun i _ => by rw [map_mul]; ring).trans this

theorem coeffEqConstantCoeff {R : Type} [CommRing R] (i : σ) (F G : MvPowerSeries σ R) : coeff (.single i 1) (F * G) =
    constantCoeff F * coeff (.single i 1) G + constantCoeff G * coeff (.single i 1) F := by
  simpa [← coeff_zero_eq_constantCoeff_apply (pderiv i _), coeff_pderiv, -Derivation.leibniz] using
    congrArg constantCoeff ((pderiv i).leibniz F G)
theorem coeffIdentity_3 {R : Type} [CommRing R] (i j : σ) (a : R) : coeff (.single i 1) (C a + X j) = if i = j then 1 else 0 := by
  simp [coeff_C, coeff_X, Finsupp.single_left_inj]
variable (y v) in
def RangeIsAlgClosedCondition : Prop := (∀ f g, v (f * g) = T.ev y f * v g + T.ev y g * v f) ∧ ∀ a, v (algebraMap AlgebraicNumbersImpl T.R a) = 0
variable (τ) in
def fderivEqAdd (ξ : Fin (T.n + 1) → ℂ) : T.R →+ ℂ := .mk' (fun f => ∑ b, ξ b * coeff (.single b 1) (τ f)) fun f g => by
  simp only [map_add, mul_add, Finset.sum_add_distrib]
theorem coeffIdentity_163 (ξ : Fin (T.n + 1) → ℂ) (f : T.R) : fderivEqAdd τ ξ f = ∑ b, ξ b * coeff (.single b 1) (τ f) := rfl
theorem coeffIdentitySumEqZeroEq (h : inrInl m y I τ) (ξ : Fin (T.n + 1) → ℂ) : RangeIsAlgClosedCondition y (fderivEqAdd τ ξ) ∧ ∀ b, fderivEqAdd τ ξ (m.z (I b)) = ξ b := by
  refine ⟨⟨fun f g => ?_, fun a => (coeffIdentity_163 ξ _).trans (Finset.sum_eq_zero fun b _ => by
    rw [AlgHom.commutes, algebraMapIdentity_45, coeff_C, if_neg (by simp), mul_zero])⟩, fun b => ?_⟩
  · simp only [coeffIdentity_163, map_mul, coeffEqConstantCoeff, h.1, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun b _ => by ring
  · simp only [coeffIdentity_163, h.2, coeffIdentity_3]
    simp
theorem RangeIsAlgClosedCondition.comp (h : RangeIsAlgClosedCondition y v) (Φ : valuationSubringArithmeticAction T) (e : ∀ f, T.ev y (Φ f) = T.ev x f) : RangeIsAlgClosedCondition x (v.comp Φ) :=
  ⟨fun f g => (congrArg v (map_mul Φ f g)).trans (by rw [h.1, e, e]; rfl), fun a => (congrArg v (Φ.commutes a)).trans (h.2 a)⟩
theorem aevalEqPolynomial (G : TwoFamGenSymData m V p) (c : OverValuationCondition m V y I τ) (h : RangeIsAlgClosedCondition y v) (f : T.R) : v f = ∑ b, v (m.z (I b)) * coeff (.single b 1) (τ f) := by
  obtain ⟨d, e, u⟩ := c.2.1
  obtain ⟨k, k'⟩ := coeffIdentitySumEqZeroEq c.2.2 fun b => v (m.z (I b))
  let _ := Module.compHom ℂ (T.ev y : T.R →+* ℂ)
  obtain ⟨N, q⟩ := (succPos T m V p G d e I ℂ).1 (v - fderivEqAdd τ fun b => v (m.z (I b))) (fun f g => by
    simp only [AddMonoidHom.sub_apply]
    change _ = T.ev y f * _ + T.ev y g * _
    rw [h.1, k.1]; ring) (fun a => sub_eq_zero.2 ((h.2 a).trans (k.2 a).symm)) (fun b => sub_eq_zero.2 (k' b).symm) f
  exact (sub_eq_zero.1 ((mul_eq_zero.1 (show T.ev y (prodMemF m d I ^ N) * (v f - fderivEqAdd τ _ f) = 0 from q)).resolve_left
    ((map_pow _ _ _).trans_ne (pow_ne_zero N (hNeInProof u).1)))).trans (coeffIdentity_163 _ f)
theorem valuationStrictBound_6 (G : TwoFamGenSymData m V p) (c : OverValuationCondition m V y I τ) (h : RangeIsAlgClosedCondition y v) (i : subringInProof_21 V (τ f)) : ((∀ b, v (m.z (I b)) ∈ V) → v f ∈ V) ∧
    ((∀ b, V.valuation (v (m.z (I b))) < 1) → V.valuation (v f) < 1) := by
  rw [aevalEqPolynomial G c h f]
  exact ⟨fun q => sum_mem fun b _ => mul_mem (q b) (i _), fun q => V.valuation.map_sum_lt one_ne_zero fun b _ => valuationLtOne_16 (q b) (i _)⟩

end PureShimura.NumberFieldValuationCondition_2
