import P.IntegralShimuraModels.FrobeniusCongruences.Ideal

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace PureShimura.HeckeFrobenius.P
open MvPowerSeries PureShimura.GradedRingModels PureShimura.GradedRingModels.subgroupInProof PureShimura.GradedRingModels.subgroupInProof.AlgebraicNumbersMatrixIntermediate PureShimura.IntegralExpansions PureShimura.IntegralExpansions.P PureShimura.distLeAdd.T
variable {T : subgroupInProof} {m : T.AlgebraicNumbersMatrixIntermediate} {V : ValuationSubring ℂ} {p : ℕ} {A : Subgroup T.G} {x : T.X} {I : toLexInProof m} {τ : matrixInProof_7 T}
open scoped Classical
variable {s : ℂˣ} {g : T.G} {Φ : valuationSubringArithmeticAction T} {q : ℕ}

theorem adjoinLeAlgHomMem {S : Type} [CommRing S] [Algebra AlgebraicNumbersImpl S] (a b : T.R →ₐ[AlgebraicNumbersImpl] S) (h : ∀ i, a (m.z i) = b (m.z i)) : ∀ f ∈ T.aevalEqU m.Γ, a f = b f :=
  fun f s => Algebra.adjoin_le (S := AlgHom.equalizer a b) (Set.range_subset_iff.2 h) ((m.full f).1 s)
theorem totalDegreeEqTrace (x : T.X) (b : PbImpl s g Φ) (l : m.subringInProof A) (hy : ∀ γ ∈ m.Γ, (∀ f ∈ T.aevalEqU A, T.ρ (g * γ * g⁻¹) f = f) → γ ∈ A) {k : ℕ}
    {a a' : Fin k → T.R} {μ : T.R} (hb : ∀ i, a' i ∈ T.aevalEqU A) (e : ∀ γ ∈ m.Γ, ∑ i, a i * T.ρ γ (a' i) = if γ ∈ A then μ else 0)
    {f : T.R} (hf : f ∈ T.aevalEqU A) : ∃ t : Fin k → T.R, (∀ i, t i ∈ T.aevalEqU (mvPolynomialInProof_2 m (zzImpl m Φ))) ∧ Φ μ * f = ∑ i, t i * Φ (a i) := by
  obtain ⟨ι, _, γ, h1, ⟨i₀, h2⟩, h3⟩ := affineHeightLeAdd (m := m) (H := mvPolynomialInProof_2 m (zzImpl m Φ)) (fun _ a => a.1) ((T.up A l.op).2.1 _ (mulAssocSubgroupMem l.op g))
  choose γ' r q using fun i => (subringSubtype T m A l.op).1 T.R (T.ρ (g * γ i * g⁻¹) : T.R →+* T.R) (.id _) _ le_rfl
    (adjoinLeAlgHomMem (T.ρ (g * γ i * g⁻¹) : T.R →ₐ[AlgebraicNumbersImpl] T.R) (.id _ _) fun j => Φ.injective ((mulIdentity_114 b _ _).symm.trans ((h1 i).2 _ ⟨j, rfl⟩)))
  replace q : ∀ i, ∀ f ∈ T.aevalEqU A, T.ρ (g * γ i * g⁻¹) f = T.ρ (γ' i) f := q
  have key : ∀ i, ∑ j, T.ρ (γ i) (f * Φ (a' j)) * Φ (a j) = if γ' i ∈ A then Φ μ * f else 0 := fun i => by
    have : ∑ j, T.ρ (γ i) (f * Φ (a' j)) * Φ (a j) = T.ρ (γ i) f * Φ (∑ j, a j * T.ρ (γ' i) (a' j)) := by
      rw [map_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by rw [map_mul, mulIdentity_114 b, q i _ (hb j), map_mul]; ring
    rw [this, e _ (r i)]
    split_ifs with c
    · rw [hf _ (hy _ (h1 i).1 fun y t => (q i y t).trans (t _ c)), mul_comm]
    · rw [map_zero, mul_zero]
  have n0 : ((Finset.univ.filter fun i => γ' i ∈ A).card : AlgebraicNumbersImpl) ≠ 0 := Nat.cast_ne_zero.2 (Finset.card_ne_zero.2
    ⟨i₀, Finset.mem_filter.2 ⟨Finset.mem_univ _, gMemA x l.op l.le (r i₀) fun y t => (q i₀ y t).symm.trans (t _ h2.2)⟩⟩)
  refine ⟨fun j => ((Finset.univ.filter fun i => γ' i ∈ A).card : AlgebraicNumbersImpl)⁻¹ • ∑ i, T.ρ (γ i) (f * Φ (a' j)), fun j => (subgroupRingAut _).smul_mem
    (h3 _ ((subgroupRingAut _).mul_mem (wMemSubmodule inf_le_left hf) (wMemSubmodule inf_le_right (subEqZeroMatrixMembershipEq b (hb j))))).2.1 _, ?_⟩
  simp only [smul_mul_assoc, Finset.sum_mul]
  rw [← Finset.smul_sum, Finset.sum_comm, Finset.sum_congr rfl fun i _ => key i, ← Finset.sum_filter, Finset.sum_const,
    ← Nat.cast_smul_eq_nsmul AlgebraicNumbersImpl, inv_smul_smul₀ n0]
theorem subringMvPowerSeries_7 {σ : Type} {c : ℂ} (h : c ∈ V) : subringInProof_21 V (C c : MvPowerSeries σ ℂ) := subringIff_11.1 ⟨C ⟨c, h⟩, map_C _ _⟩
theorem subringConstantCoeffEq (B : endInProof m V q s g Φ x I τ) (f : T.R) : T.ev x (Φ f) = T.ev x f := by rw [B.pb.1, B.pb.2]
theorem subringInProof_331 (G : TwoFamGenSymData m V p) (B : endInProof m V q s g Φ x I τ) {f : T.R} (h : subringInProof_21 V (τ f)) : subringInProof_21 V (τ (Φ f)) := by
  obtain ⟨d, k, n⟩ := valueNeZero_89 B.isMaximalIffAlgebraMap.1
  have t := B.isMaximalIffAlgebraMap.1.2.2
  have a : ∀ f, constantCoeff (τ (Φ f)) = T.ev x f := fun f => (t.1 _).trans (subringConstantCoeffEq B f)
  exact subringIff_11.1 ((intermediateFieldGt T m V p G d k x I τ n t _ (τ.comp (Φ : T.R →ₐ[AlgebraicNumbersImpl] T.R)) a f).symm.subst (motive := (· ∈ subringMvPowerSeries_8 V _))
    (rangeMembership_11 Subtype.val_injective (fun b => by simp [a]) (fun b => sub_mem (subringIff_11.2 (B.fr _).1) (subringIff_11.2 (subringMvPowerSeries_7 (B.isMaximalIffAlgebraMap.1.1.1 _))))
      (subringIff_11.2 h)))
theorem aevalMemSubmodule (pu : SubgroupPrimeCondition) (inj : ValuationSubringAevalCondition) : StarCastGtCondition := by
  intro T m V p G s g Φ x I τ A B l hy
  obtain ⟨c, r⟩ := B.isMaximalIffAlgebraMap
  obtain ⟨φ, u, u', h1, h2, h3, h4, -, h5, h6Impl, h7⟩ := idealIdentity_6 G c r (subringConstantCoeffEq B) fun i => (B.fr i).1
  obtain ⟨d, k, un⟩ := c.1.2
  obtain ⟨N, n, dg, a, b, differentiableOnIdentity, e⟩ := finiteDimensionalLeToSubfield T m A l d k
  obtain ⟨t1, t2, -⟩ := succGt_4 c.2.2
  refine isAlgebraicFieldCoeffMembership pu G c r l fun f hf => ?_
  choose t u1 primrecGtUnpair using fun o : Option (Fin n) => totalDegreeEqTrace x B.pb.1 (mvPolynomialInProof_3 l) hy (fun i => (differentiableOnIdentity i).2.1) e (f := o.elim f a)
    (by cases o; exacts [(m.valuationBound_12.1 hf).1, (differentiableOnIdentity _).1])
  obtain ⟨μ, v1, v2⟩ := mulEqOne_53 (idealMemRange G c r (subringInProof_331 G B (subringInProof_116 inj G c (pow_mem (m.aevalMemDegree V d) N))))
    (by rw [t1, subringConstantCoeffEq B, map_pow, map_pow, un, one_pow])
  choose j hj using fun i : Option (Fin n) × Fin n => G.2.elim fun _ ⟨_, _, _, valuationLtOne⟩ => valuationLtOne.den G.1 (t i.1 i.2)
  obtain ⟨M, hM⟩ := Finite.bddAbove_range j
  have key : ∀ F : MvPowerSeries (Fin T.n) ℂ, p ^ M * F ∈ (map (jW V)).range → ∀ J, coeff J F ∈ AlgebraicNumbersImpl ∧ p ^ M * coeff J F ∈ V := fun F h J => by
    rw [← map_natCast C, ← map_pow] at h
    have w1Impl := (genMembership_2.1 h).1 J
    have w2Impl := mul_mem (inv_mem (pow_mem (natCast_mem AlgebraicNumbersImpl p) M)) ((genMembership_2.1 h).2 J)
    rw [coeff_C_mul] at w1Impl w2Impl
    exact ⟨by rwa [inv_mul_cancel_left₀ (pow_ne_zero _ (Nat.cast_ne_zero.2 G.1.ne_zero))] at w2Impl, w1Impl⟩
  obtain ⟨P, colIdentityMemValuationSubring, BinaryPolynomialImpl⟩ := (m.valuationBound_12.1 hf).2
  refine algebraMapAlgebraicNumbers_4 G.1 (valuationLtOne_40 G) (fun b => (h1 b).1) (fun b => ⟨(h1 b).2, fun J submoduleExpIdentity_5 => ?_⟩) (f := fun o : Option (Fin n) => idealInProof τ (o.elim f a))
    (A := fun o o' => o'.elim 0 fun i => μ * idealInProof τ (t o i) * u' ^ dg i) (fun _ => coeffMemAlgebraicNumbers_2 G c r _) (fun o o' => key _ ?_) (fun o => ?_) none
    ((idealInProof τ).toRingHom.comp (m.A V ⊤).subtype) (fun y => idealMemRange G c r (subringInProof_116 inj G c y.2))
    ⟨P, colIdentityMemValuationSubring, (Polynomial.hom_eval₂ P _ (idealInProof τ).toRingHom f).symm.trans ((congrArg _ BinaryPolynomialImpl).trans (map_zero _))⟩
  · have := mulMemNonunits (subringInProof_67 (constantCoeffEqZero_7 _) (fun b => (genMembership_2.1 (rangeMembership_23 _ b)).1) ((B.fr (I b.succ)).2 (I 0))) (genMembership_2.1 h2).1
    rw [← uIdentity_8 (constantCoeffEqZero_7 _), map_sub, map_mul, map_mul, map_pow, map_pow, sub_mul, mul_right_comm, h7, mul_right_comm, h6Impl, t2,
      ← map_pow C] at this
    replace this := this J
    rw [map_sub, coeff_mul_C, coeff_C_mul, map_add, coeff_C, if_neg (by rintro rfl; simp at submoduleExpIdentity_5), zero_add] at this
    have w := V.valuation.map_add_lt this (show V.valuation (T.ev x (m.z (I 0)) * coeff J (idealInProof τ (m.z (I b.succ)) ^ p)) < 1 by
      rw [map_mul, (valuationIdentity_32 G c).2, one_mul]; exact valuationLtOne_57 G.1 (valuationLtOne_40 G) (genMembership_2.1 (idealMemRange G c r (subringInProof_116 inj G c (m.lamMembership V _)))).1 submoduleExpIdentity_5)
    rwa [sub_add_cancel, map_mul, map_pow, (valuationIdentity_32 G c).2, one_pow, mul_one] at w
  · cases o' with
    | none => exact mul_mem (pow_mem (natCast_mem _ p) M) (zero_mem _)
    | some i =>
      obtain ⟨D, rfl⟩ := Nat.exists_eq_add_of_le (hM ⟨(o, i), rfl⟩)
      have := idealMemRange G c r (subringInProof_282 inj G c r (Set.finite_range _) (Set.forall_mem_range.2 fun i => (B.fr i).1)
        ((subgroupRingAut _).mul_mem (pow_mem (natCast_mem _ p) _) (u1 o i)) (hj (o, i)))
      rw [map_mul, map_pow, map_natCast] at this
      convert mul_mem (mul_mem (mul_mem (pow_mem (natCast_mem _ p) D) v1) this) (pow_mem h3 (dg i)) using 1
      simp only [Option.elim]; ring
  · simp only [Fintype.sum_option, Option.elim_none, Option.elim_some, zero_mul, zero_add]
    rw [← one_mul (idealInProof τ _), ← v2, mul_comm _ μ, mul_assoc, ← map_mul, primrecGtUnpair, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← h5 _ _ (differentiableOnIdentity i).2.2, map_mul, ← mul_one (μ * _), ← one_pow (dg i), ← h4]; ring
theorem linearIndependentGtSubmodule {S : Type} [CommRing S] [Algebra AlgebraicNumbersImpl S] (a : T.R →ₐ[AlgebraicNumbersImpl] S) (u : S) :
    ∃ σ : T.R →ₐ[AlgebraicNumbersImpl] S, ∀ j f, T.matrixInProof_16 j f → σ f = a f * u ^ j :=
  ⟨(Polynomial.eval₂AlgHom a u fun _ => Commute.all _ _).comp T.gam, fun _ _ d =>
    (congrArg (Polynomial.eval₂ _ u) (gamEqMonomial d)).trans (Polynomial.eval₂_monomial _ _)⟩
theorem aMemO_9 {L : Type} [Field L] {O : ValuationSubring L} {a b : L} (h : O.valuation (a - b) < 1) (k : b ∈ O) : a ∈ O :=
  sub_add_cancel a b ▸ add_mem ((O.valuation_le_one_iff _).1 h.le) k
theorem valuationEqOne_75 {L : Type} [Field L] {O : ValuationSubring L} {a b : L} (h : O.valuation (a - b) < 1) (k : O.valuation b = 1) :
    O.valuation a = 1 := (Valuation.map_eq_of_sub_lt _ (h.trans_eq k.symm)).trans k
theorem iffComapIsIntegral {σ Ψ} (q0 : q ≠ 0) (F : IsAlgebraicCoeffCondition V q σ) (S : toRingHomInProof m σ Ψ A x) (f : T.R) : Ψ f ∈ m.B V A ↔ f ∈ m.B V A := by
  have i : ∀ Θ : T.R →+* T.R, m.A V ⊤ ≤ (m.A V ⊤).comap Θ → ∀ f, IsIntegral (m.A V ⊤) f → IsIntegral (m.A V ⊤) (Θ f) :=
    fun Θ h f => m.isIntegralElemInProof Θ fun a r => isIntegral_algebraMap (x := (⟨_, h r⟩ : m.A V ⊤))
  rw [m.valuationBound_12, m.valuationBound_12, S.2.2.1]
  refine and_congr_right fun _ => ⟨fun h => Ψ.symm_apply_apply f ▸ i Ψ.symm.toRingHom (m.powBoundInProof_5 (fun c r => ?_) fun j => ?_) _ h,
    i Ψ.toRingHom (m.powBoundInProof_5 (fun c r => ?_) fun j => ?_) f⟩
  · have al := (mem_algebraicClosure_iff.1 c.2).algHom (σ.symm : ℂ →+* ℂ).toRatAlgHom
    obtain ⟨b, e, e'⟩ := algebraMapIdentity_126 S.1.1 ⟨σ.symm c, mem_algebraicClosure_iff.2 al⟩
    obtain rfl : b = c := Subtype.ext (e.trans (σ.apply_symm_apply _))
    refine (Ψ.symm_apply_eq.2 e'.symm).symm.subst (motive := (· ∈ m.A V ⊤)) (m.supportedMembership (by_contra fun n => ?_))
    have l : V.valuation (σ.symm b)⁻¹ < 1 := (maximalIdealIff V).2 (.inr (by rwa [inv_inv]))
    have := V.valuation.map_add_lt (F _ ((V.valuation_le_one_iff _).1 l.le) al.inv) (show V.valuation ((σ.symm b)⁻¹ ^ q) < 1 by
      rw [map_pow]; exact pow_lt_one₀ zero_le l q0)
    rw [sub_add_cancel, map_inv₀ σ, σ.apply_symm_apply, maximalIdealIff, inv_inv, inv_eq_zero] at this
    exact this.elim (fun z => n (by simp [z])) fun z => z r
  · exact (Ψ.symm_apply_eq.2 (S.2.1 j).symm).symm.subst (motive := (· ∈ m.A V ⊤)) (m.lamMembership V j)
  · obtain ⟨b, e, e'⟩ := algebraMapIdentity_126 S.1.1 c
    exact e'.symm.subst (motive := (· ∈ m.A V ⊤)) (m.supportedMembership (e ▸ aMemO_9 (F _ r (mem_algebraicClosure_iff.1 c.2)) (pow_mem r q)))
  · exact (S.2.1 j).symm.subst (motive := (· ∈ m.A V ⊤)) (m.lamMembership V j)
theorem subringMvPowerSeries_10 {σ : Type} {c : ℂ} (h : V.valuation c < 1) : subringInProof_5 V (C c : MvPowerSeries σ ℂ) := fun a => by
  rw [coeff_C]; split_ifs; exacts [h, by simp]
theorem mulStrictBound_2 (inj : ValuationSubringAevalCondition) : MatrixSubringCondition_6 := by
  intro T m V p G e s g Φ x I τ σ Ψ A B F S l etaleLam
  have constantCoeffEqAdd := iffComapIsIntegral (pow_ne_zero e G.1.ne_zero) F S
  obtain ⟨c, r⟩ := B.isMaximalIffAlgebraMap
  obtain ⟨e1, e2⟩ := injSubringIdentity inj T m V p G A l.1 l.2.1 etaleLam
  have i1Impl : ∀ f ∈ m.B V A, subringInProof_21 V (τ (Φ (Ψ f))) := fun f h => subringInProof_331 G B (e1 x I τ c _ ((constantCoeffEqAdd f).2 h))
  have isIntegralInProof := fun i => subringIff_11.2 (subringInProof_116 inj G c (m.lamMembership V i))
  have z1Impl := (valuationIdentity_32 G c).2
  have z0 : T.ev x (m.z (I 0)) ^ p ^ e ≠ 0 := pow_ne_zero _ fun z => by simp [z] at z1Impl
  have mv : ∀ f ∈ m.B V A, V.valuation (T.ev x (Ψ f) - T.ev x f ^ p ^ e) < 1 := fun f h => by
    rw [S.2.2.2 f (m.valuationBound_12.1 h).1]; exact F _ (vMembership_2 c.1.1 h) (isAlgebraicInProof_3 r f)
  obtain ⟨u, u0, u1, primrecGtUnpair⟩ : ∃ u ∈ subringMvPowerSeries_8 V _, constantCoeff u = 1 ∧ ∀ i, subringInProof_5 V (τ (Φ (m.z i)) * u - τ (m.z i) ^ p ^ e) := by
    obtain ⟨h, a1, a2⟩ := mulEqOne_53 (genMembership_2.2 ⟨(B.fr (I 0)).1, coeffMemAlgebraicNumbers G c r _⟩) (by rw [c.2.2.1, subringConstantCoeffEq B, z1Impl])
    have k : V.valuation (T.ev x (m.z (I 0)) / T.ev x (m.z (I 0)) ^ p ^ e - 1) < 1 := by
      have := mv _ (m.topBound l.2.1 (m.lamMembership V (I 0)))
      rwa [div_sub_one z0, map_div₀, map_pow, z1Impl, one_pow, div_one, ← congrArg (T.ev x · - _) (S.2.1 _)]
    have k' := subringMvPowerSeries_7 (σ := Fin (T.n + 1)) (aMemO_9 k (one_mem V))
    refine ⟨_, mul_mem (mul_mem (pow_mem (isIntegralInProof (I 0)) (p ^ e)) (subringIff_11.2 k')) (subringIff_11.2 (genMembership_2.1 a1).1), by
      rw [map_mul, map_mul, map_pow, c.2.2.1, constantCoeff_C, mul_div_cancel₀ _ z0, ← subringConstantCoeffEq B, ← c.2.2.1, ← map_mul, a2, map_one],
      fun i a => ?_⟩
    have := V.valuation.map_add_lt (mulMemNonunits (mulMemNonunits ((B.fr i).2 (I 0)) (genMembership_2.1 a1).1) k' a)
      (mulMemNonunits (subringMvPowerSeries_10 k) (subringIff_11.1 (pow_mem (isIntegralInProof i) (p ^ e))) a)
    rw [← map_add] at this
    convert this using 3
    simp only [map_sub, map_mul, map_pow, map_one]
    linear_combination τ (m.z i) ^ p ^ e * C (T.ev x (m.z (I 0)) / T.ev x (m.z (I 0)) ^ p ^ e) * a2
  obtain ⟨θ, t1⟩ := linearIndependentGtSubmodule (τ.comp (Φ : T.R →ₐ[AlgebraicNumbersImpl] T.R)) u
  replace t1 : ∀ j f, T.matrixInProof_16 j f → θ f = τ (Φ f) * u ^ j := t1
  have m1 : ∀ f : m.B V A, θ (Ψ f) ∈ subringMvPowerSeries_8 V _ := fun f => by
    rw [fEqRange f.1, map_sum, map_sum]
    exact sum_mem fun j _ => t1 j _ (S.1.2.1 j _ (matrixGam _ j)) ▸ mul_mem (subringIff_11.2 (i1Impl _ (gamMembership f.2 j))) (pow_mem u0 j)
  have prodEqMul : ∀ f : m.B V A, τ f ∈ subringMvPowerSeries_8 V _ := fun f => subringIff_11.2 (e1 x I τ c _ f.2)
  have t2 : ∀ f, constantCoeff (θ f) = T.ev x f := fun f => by
    rw [fEqRange f, map_sum, map_sum, map_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [t1 j _ (matrixGam f j), map_mul, map_pow, u1, one_pow, mul_one, c.2.2.1, subringConstantCoeffEq B]
  haveI := charPIsLocalRing_3 G.1 (valuationLtOne_40 G)
  haveI := Fact.mk G.1
  haveI := charP_of_injective_ringHom (C_injective (σ := Fin (T.n + 1)) (R := IsLocalRing.ResidueField V)) p
  haveI := NoZeroDivisors.to_isDomain (matrixInProof_9 T (IsLocalRing.ResidueField V))
  let a₁ := (polynomialIdentity V _).comp (((θ).toRingHom.comp (Ψ.toRingHom.comp (m.B V A).subtype)).codRestrict _ m1)
  let τ' := ((τ).toRingHom.comp (m.B V A).subtype).codRestrict _ prodEqMul
  let a₂ := (iterateFrobenius _ p e).comp ((polynomialIdentity V _).comp τ')
  have differentiableOnGtEval : ∀ f, a₁ f - a₂ f = polynomialIdentity V _ ((⟨_, m1 f⟩ : subringMvPowerSeries_8 V _) - (⟨_, prodEqMul f⟩ : subringMvPowerSeries_8 V _) ^ p ^ e) := fun f => by rw [map_sub, map_pow]; rfl
  have eqv : ∀ f, a₂ f = a₁ f ↔ subringInProof_5 V (θ (Ψ f) - τ f ^ p ^ e) := fun f => by rw [eq_comm, ← sub_eq_zero, differentiableOnGtEval, locallyOfFiniteTypePullback]; rfl
  have := e2 _ (RingHom.ker (constantCoeff (σ := Fin (T.n + 1)) (R := IsLocalRing.ResidueField V))) a₂ a₁ (RingHom.ker_ne_top _) (fun f h => by
      obtain ⟨y, k, q⟩ := m.powBoundInProof_5 (S := (a₂.eqLocus a₁).map (m.B V A).subtype) (fun a t => ⟨⟨_, m.topBound l.2.1 (m.supportedMembership t)⟩, (eqv _).2 (by
        obtain ⟨b, e, e'⟩ := algebraMapIdentity_126 S.1.1 a
        change subringInProof_5 V (θ (Ψ (algebraMap AlgebraicNumbersImpl _ a)) - τ (algebraMap AlgebraicNumbersImpl _ a) ^ _)
        rw [e', AlgHom.commutes, AlgHom.commutes, algebraMapIdentity_68, algebraMapIdentity_68, ← map_pow, ← map_sub, e]
        exact subringMvPowerSeries_10 (F _ t (mem_algebraicClosure_iff.1 a.2))), rfl⟩) (fun i => ⟨⟨_, m.topBound l.2.1 (m.lamMembership V i)⟩, (eqv _).2 (by
        change subringInProof_5 V (θ (Ψ (m.z i)) - _)
        rw [S.2.1, t1 1 _ (m.z1Impl i), pow_one]; exact primrecGtUnpair i), rfl⟩) h
      exact (Subtype.ext q : y = f) ▸ k)
    (c.1.2.imp fun d k => ⟨k.1, fun f q => by
      obtain ⟨h, a1, a2⟩ := mulEqOne_53 (genMembership_2.2 ⟨subringIff_11.1 (prodEqMul f), coeffMemAlgebraicNumbers G c r _⟩) (by rw [c.2.2.1, q, k.2])
      exact ((IsUnit.of_mul_eq_one (a := τ' f) ⟨h, subringIff_11.2 (genMembership_2.1 a1).1⟩ (Subtype.ext a2)).map (polynomialIdentity V _)).map (iterateFrobenius _ p e)⟩) fun f => by
      rw [← neg_mem_iff, neg_sub, differentiableOnGtEval, RingHom.mem_ker, ← coeff_zero_eq_constantCoeff_apply, coeffEqIsLocalRing_2, isLocalRingIffValuation]
      change V.valuation (constantCoeff (θ (Ψ f) - τ f ^ p ^ e)) < 1
      rw [map_sub, map_pow, t2, c.2.2.1]; exact mv _ f.2
  refine ⟨constantCoeffEqAdd, fun j f h d => ⟨i1Impl f h, fun i => ?_⟩⟩
  have w := (eqv ⟨f, h⟩).1 (RingHom.congr_fun this _)
  rw [t1 j _ (S.1.2.1 j f d)] at w
  have w1Impl := (locallyOfFiniteTypePullback (.mk _ (subringIff_11.2 (i1Impl f h)) * Subtype.mk u u0 ^ j - Subtype.mk _ (prodEqMul ⟨f, h⟩) ^ p ^ e)).2 w
  have w2Impl := (locallyOfFiniteTypePullback (.mk _ (subringIff_11.2 (B.fr i).1) * Subtype.mk u u0 - Subtype.mk _ (isIntegralInProof i) ^ p ^ e)).2 (primrecGtUnpair i)
  rw [map_sub, map_mul, map_mul, map_pow, map_pow, map_pow]
  refine (locallyOfFiniteTypePullback (Subtype.mk _ (isIntegralInProof i) ^ (p ^ e * j) * Subtype.mk _ (subringIff_11.2 (i1Impl f h)) -
    Subtype.mk _ (subringIff_11.2 (B.fr i).1) ^ j * Subtype.mk _ (prodEqMul ⟨f, h⟩) ^ p ^ e)).1 ?_
  simp only [map_sub, map_mul, map_pow, sub_eq_zero] at w1Impl w2Impl ⊢
  rw [pow_mul, ← w2Impl, ← w1Impl]; ring

end PureShimura.HeckeFrobenius.P
