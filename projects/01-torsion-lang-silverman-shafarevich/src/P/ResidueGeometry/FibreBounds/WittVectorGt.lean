import P.ResidueGeometry.FibreBounds.ArithmeticAllDegreesFormCondition4
import P.ResidueGeometry.FibreBounds.RelIndexIdentity

open Filter
open scoped NNReal BigOperators OnePoint
noncomputable section
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction ArithmeticProofFramework.PrimePowerModules ArithmeticProofFramework.ResidueGeometry

namespace Arithmetic.AllDegreesForm.ModFibreTransportBotData.InnerProductAndFibreBounds.OmegaMulInvOfUnitTheory

section Omega
variable {p m : ℕ} [Fact p.Prime] {Ω : FiniteMassSubmoduleSystem.{0} (PrimeFieldClosure p)} {κ : ℝ} (X : SubfieldActSubgroupZModModulesData m Ω κ)

private theorem torEqY_4 {n : MatrixZModCondition Ω} {y : Ω.F} (h : n.DifferentiableOnIccCondition y) (D : ℕ) (t : (PrimeFieldClosure p)ˣ) : subgroupSub (n.tor p D t) • y = y :=
  subgroupSubEqX fun a => MatrixZModCondition.stabInProof (h a) _

theorem isHomogeneousIdentity_4 {M : FiniteMassSubmoduleSystem.{0} (PrimeFieldClosure p)} {φ : Ω.toSubmoduleSystem.Hom M.toSubmoduleSystem} (h : FiniteMassSubmoduleSystem.SubAppCondition φ) (D : ℕ) (x : WittVectorSubfieldCarrier p) (y : Ω.F) :
    isHomogeneousInProof h (subgroupSub (ofFnTorUnits X.finsuppEqAdd D x) • y) = subgroupSub (ofFnTorUnits (fun z => (X.finsuppEqAdd z).map h) D x) • isHomogeneousInProof h y := by
  rw [isHomogeneousEqSubgroupSub]
  congr 2
  rw [ofFnTorUnits, ofFnTorUnits, map_list_prod, List.map_ofFn]
  exact congrArg (fun f => (List.ofFn f).prod) (funext fun j => unitsEqTorUnits X.finsuppEqAdd D h _ _)

private theorem wittVectorIdentity_136 (hp : p ≠ 2) : WittVector.teichmuller p (-1 : PrimeFieldClosure p) = -1 := by
  have sq : WittVector.teichmuller p (-1 : PrimeFieldClosure p) * WittVector.teichmuller p (-1 : PrimeFieldClosure p) = 1 := by
    rw [← map_mul, neg_one_mul, neg_neg, map_one]
  have h2 : (WittVector.teichmuller p (-1 : PrimeFieldClosure p) - 1) * (WittVector.teichmuller p (-1 : PrimeFieldClosure p) + 1) = 0 := by
    rw [mul_add, sub_mul, sub_mul, sq]; ring
  rcases mul_eq_zero.1 h2 with h | h
  · exfalso
    have c := congrArg (fun x : WittVectorSubfieldCarrier p => x.coeff 0) (sub_eq_zero.1 h)
    simp only [WittVector.teichmuller_coeff_zero, WittVector.one_coeff_zero] at c
    have two : (2 : PrimeFieldClosure p) = 0 := by linear_combination -c
    have vIdentity_2 : ((2 : ℕ) : PrimeFieldClosure p) = 0 := by exact_mod_cast two
    rw [CharP.cast_eq_zero_iff (PrimeFieldClosure p) p] at vIdentity_2
    exact hp ((Nat.prime_dvd_prime_iff_eq (Fact.out) Nat.prime_two).1 vIdentity_2)
  · exact eq_neg_of_add_eq_zero_left h

theorem wittVectorIdentity_126 (hp : p ≠ 2) (t : PrimeFieldClosure p) :
    WittVector.teichmuller p (-t) = -WittVector.teichmuller p t := by
  rw [← neg_one_mul, map_mul, wittVectorIdentity_136 hp, neg_one_mul]

theorem powIdentity_214 (D k : ℕ) (t : PrimeFieldClosure p) : subfieldInProof_7 (D + k) t ^ p ^ k = subfieldInProof_7 D t := by
  apply (iterateFrobeniusEquiv (PrimeFieldClosure p) p D).injective
  rw [subfieldInProof_7, subfieldInProof_7, RingEquiv.apply_symm_apply, iterateFrobeniusEquiv_apply, iterateFrobenius_def,
    ← pow_mul, ← pow_add, add_comm k D, ← iterateFrobenius_def, ← iterateFrobeniusEquiv_apply,
    RingEquiv.apply_symm_apply]

theorem powEqT (D : ℕ) (t : PrimeFieldClosure p) : subfieldInProof_7 D t ^ p ^ D = t := by
  rw [subfieldInProof_7, ← iterateFrobenius_def, ← iterateFrobeniusEquiv_apply, RingEquiv.apply_symm_apply]

theorem wittVectorIdentity_114 (D : ℕ) (t : PrimeFieldClosure p) :
    ofFnTorUnits X.finsuppEqAdd D (WittVector.teichmuller p (subfieldInProof_7 (D + m) t)) = torUnits X.finsuppEqAdd D 1 (subfieldInProof_7 D t) := by
  rw [ofFnTorUnits, List.ofFn_succ, List.prod_cons, List.prod_eq_one, mul_one]
  · simp only [Fin.val_zero, pow_zero, WittVector.teichmuller_coeff_zero, Nat.add_sub_cancel, Nat.sub_zero,
      powIdentity_214]
  · intro x hx
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hx
    rw [Fin.val_succ, WittVector.teichmuller_coeff_pos _ _ _ (Nat.succ_pos _),
      zero_pow (pow_ne_zero _ (Fact.out : p.Prime).ne_zero), torUnitsEqOne]

theorem zModEqAevalIdentity (D : ℕ) (τ : PrimeFieldClosure p) :
    X.finrankEqSubmodule D [((2⁻¹ : ZMod (p ^ (m + 1))) • basisVec 1, τ), (-((2⁻¹ : ZMod (p ^ (m + 1))) • basisVec 1), -τ)] =
      subgroupSub (torUnits X.finsuppEqAdd D 1 τ) • X.ζ (aevalIdentity_2 (basisVec 0)) := by
  rw [SubfieldActSubgroupZModModulesData.torUnitsEqTor, one_mul, SubfieldActSubgroupZModModulesData.finrankEqSubmodule, SubfieldActSubgroupZModModulesData.subInProof_6]
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]

theorem subfieldEqTor (D : ℕ) (t : (PrimeFieldClosure p)ˣ) :
    X.finrankEqSubmodule D [(basisVec 1, (t : PrimeFieldClosure p))] = subgroupSub ((X.nlImpl 0).tor p D t)⁻¹ • X.ζ (aevalIdentity_2 (basisVec 0 + basisVec 1)) := by
  have hk : (X.nlImpl 0).DifferentiableOnIccCondition (X.nlImpl 0).up := (X.powBoundInProof_86 _ _).1
  rw [SubfieldActSubgroupZModModulesData.finrankEqSubmodule, SubfieldActSubgroupZModModulesData.subInProof_6]
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
  rw [SubfieldActSubgroupZModModulesData.gam, dite_eq_right t.ne_zero]
  simp only [Units.mk0_val, mul_smul]
  rw [← X.aevalIdentityIdentity_2, torEqY_4 hk, X.aevalIdentityIdentity_2, X.zModSubfieldEq _ (.inl (Submodule.fg_span_singleton _)), aevalIdentityIdentity_3, submoduleEqErase]
  congr 3
  simp

private theorem powDvdZMod {k : ℕ} {x y z : ZMod (p ^ k)} (h : x - y - z = 0) :
    (p : WittVectorSubfieldCarrier p) ^ k ∣ (x.val : WittVectorSubfieldCarrier p) - y.val - z.val := by
  have hz : (((x.val : ℤ) - y.val - z.val : ℤ) : ZMod (p ^ k)) = 0 := by
    push_cast
    simpa only [ZMod.natCast_val, ZMod.cast_id', id] using h
  obtain ⟨c, hc⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ (p ^ k)).1 hz
  refine ⟨(c : WittVectorSubfieldCarrier p), ?_⟩
  have e := congrArg (Int.cast : ℤ → WittVectorSubfieldCarrier p) hc
  push_cast at e
  exact e

theorem zModRealZMODCondition (hp : p ≠ 2) (t : PrimeFieldClosure p) :
    (wittVectorTeichmuller [((2⁻¹ : ZMod (p ^ (m + 1))) • (basisVec 1 : VectorModPow p m), t), (-((2⁻¹ : ZMod (p ^ (m + 1))) • basisVec 1), -t)]).RealZMODCondition
      (m + 1) (wittVectorTeichmuller [((basisVec 1 : VectorModPow p m), t)]) := by
  have two : (2 : ZMod (p ^ (m + 1))) * 2⁻¹ = 1 := by
    have isRelPrimeBind : Nat.Coprime 2 (p ^ (m + 1)) :=
      Nat.Coprime.pow_right _ ((Nat.coprime_primes Nat.prime_two Fact.out).2 (Ne.symm hp))
    exact ZMod.mul_inv_of_unit _ (ZMod.unitOfCoprime 2 isRelPrimeBind).isUnit
  intro l
  simp only [wittVectorTeichmuller, mvPolynomialInProof_30, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, Finsupp.mapRange_apply, smul_eq_mul,
    wittVectorIdentity_126 hp, neg_mul]
  have d := powDvdZMod (p := p) (x := ((2⁻¹ : ZMod (p ^ (m + 1))) • basisVec 1 : VectorModPow p m) l)
    (y := (-((2⁻¹ : ZMod (p ^ (m + 1))) • basisVec 1) : VectorModPow p m) l) (z := (basisVec 1 : VectorModPow p m) l) (by
      simp only [Finsupp.smul_apply, Finsupp.coe_neg, Pi.neg_apply, smul_eq_mul, sub_neg_eq_add]
      linear_combination (basisVec 1 : VectorModPow p m) l * two)
  convert dvd_mul_of_dvd_right d (WittVector.teichmuller p t) using 1
  simp only [Finsupp.smul_apply, smul_eq_mul]
  ring

omit [Fact p.Prime] in
private theorem aevalIdentityEqBot_2 {u v : VectorModPow p m} {i : ℕ} (hu : u i = 1) (hvImpl : v i = 0) : aevalIdentity_2 u ⊓ aevalIdentity_2 v = ⊥ := by
  rw [Submodule.eq_bot_iff]
  rintro x ⟨hx, hx'⟩
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hx
  obtain ⟨d, hd⟩ := Submodule.mem_span_singleton.1 hx'
  have e := congrArg (· i) hd
  simp only [Finsupp.smul_apply, hu, hvImpl, smul_eq_mul, mul_zero, mul_one] at e
  rw [← e, zero_smul]

private theorem aevalIdentityIdentity_11 {u v : VectorModPow p m} {i : ℕ} (hu : u i = 1) (hvImpl : v i = 0) :
    X.ζ (aevalIdentity_2 u ⊔ aevalIdentity_2 v) = X.ζ (aevalIdentity_2 u) ⊞₂ X.ζ (aevalIdentity_2 v) := by
  rw [X.bGt.mod _ _ (.inl (Submodule.fg_span_singleton _)) (.inl (Submodule.fg_span_singleton _)),
    aevalIdentityEqBot_2 hu hvImpl, X.bGt.bot, boxEqTop]

theorem distIdentity_55 {a b : ℕ} (h : a ≠ b) (s : ZMod (p ^ (m + 1))) :
    ValNegFgSpanSingletonTheory.polynomialInProof_2 X a b s = X.ζ (aevalIdentity_2 (basisVec a + s • basisVec b)) ⊞₂ X.ζ (aevalIdentity_2 ((p : ZMod (p ^ (m + 1))) • basisVec b)) := by
  rw [ValNegFgSpanSingletonTheory.polynomialInProof_2, primrecGtUnpair_2, pow_zero, one_smul, zero_add, pow_one, ← Nat.cast_smul_eq_nsmul (ZMod (p ^ (m + 1)))]
  exact aevalIdentityIdentity_11 X (i := a) (by simp [h.symm]) (by simp [h.symm])

private theorem subfieldEqPolynomial {a b : ℕ} (h : a ≠ b) : ValNegFgSpanSingletonTheory.relIndexIdentity X a b ((0 : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p)) =
    ValNegFgSpanSingletonTheory.polynomialInProof_2 X a b 0 ⊞₂ (ValNegFgSpanSingletonTheory.matrixInProof_152 X a b).up := by
  obtain ⟨g, h₀, h₁⟩ := finrankIdentityIdentity_6 (p := p) (m := m) h
  have fib := X.bGt.zMod_43 g 0
  rw [ValNegFgSpanSingletonTheory.subringIdentity_7 h₀ h₁, ValNegFgSpanSingletonTheory.subringIdentity_7 h₀ h₁, h₀, h₁, ZMod.val_zero, Nat.cast_zero, boxMidIdentityEq,
    ← ValNegFgSpanSingletonTheory.matrixEqSpan_2 X h] at fib
  have zero : onePointEmbedding (K := PrimeFieldClosure p) p ((0 : ZMod p) : OnePoint (ZMod p)) = (0 : PrimeFieldClosure p) :=
    congrArg OnePoint.some (map_zero (algebraMap (ZMod p) (PrimeFieldClosure p)))
  rwa [zero] at fib

theorem subfieldEqAevalIdentity : ValNegFgSpanSingletonTheory.wfDvdMonoidComap X 0 1 ((0 : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p)) =
    X.ζ (aevalIdentity_2 (basisVec 0)) ⊞₂ X.ζ (aevalIdentity_2 ((p : ZMod (p ^ (m + 1))) • basisVec 1)) := by
  have e := (ValNegFgSpanSingletonTheory.matrixInProof_152 X 0 1).topInProof.equivEqZero (ValNegFgSpanSingletonTheory.matrixInProof_415 X zero_ne_one _)
    (ValNegFgSpanSingletonTheory.matrixPolynomial_2 X zero_ne_one 0) ((ValNegFgSpanSingletonTheory.matrixIdentity_215 X zero_ne_one _).symm.trans (subfieldEqPolynomial X zero_ne_one))
  rw [e, distIdentity_55 X zero_ne_one, zero_smul, add_zero]

omit [Fact p.Prime] in
private theorem subringIdentity_17 : (primrecGtUnpair_2 0 0 1 1 : subringInProof_5 p m) = primrecGtUnpair_2 0 1 0 1 := by
  have key : ∀ a b : ℕ, (primrecGtUnpair_2 0 a b 1 : subringInProof_5 p m) ≤ primrecGtUnpair_2 0 b a 1 := fun a b => by
    simp only [primrecGtUnpair_2, pow_zero, one_smul, zero_add, pow_one]
    have e : (basisVec a + basisVec b : VectorModPow p m) = basisVec b + basisVec a := add_comm _ _
    have hm : (p • basisVec b : VectorModPow p m) = p • (basisVec b + basisVec a) + -(p • basisVec a) := by rw [smul_add]; abel
    refine sup_le ((Submodule.span_singleton_le_iff_mem _ _).2 (Submodule.mem_sup_left
      (e ▸ Submodule.mem_span_singleton_self _)))
      ((Submodule.span_singleton_le_iff_mem _ _).2 (hm ▸ Submodule.add_mem _
        (Submodule.mem_sup_left (nsmul_mem (Submodule.mem_span_singleton_self _) p))
        (Submodule.mem_sup_right (neg_mem (Submodule.mem_span_singleton_self _)))))
  exact le_antisymm (key 0 1) (key 1 0)

private theorem equivIdentity_9 : ValNegFgSpanSingletonTheory.polynomialInProof_2 X 0 1 1 = ValNegFgSpanSingletonTheory.polynomialInProof_2 X 1 0 1 := by
  rw [ValNegFgSpanSingletonTheory.polynomialInProof_2, ValNegFgSpanSingletonTheory.polynomialInProof_2, subringIdentity_17]

private theorem subfieldIdentity_23 : ValNegFgSpanSingletonTheory.relIndexIdentity X 0 1 ∞ = ValNegFgSpanSingletonTheory.relIndexIdentity X 1 0 ((0 : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p)) := by
  classical
  let γ : GL (Fin 2) (PrimeFieldClosure p) := Matrix.GeneralLinearGroup.mkOfDetNeZero !![0, 1; 1, 0] (by simp)
  have e₀ : γ • ((0 : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p)) = ∞ := by simp [γ, OnePoint.smul_some_eq_ite]
  have e₁ : γ • ((1 : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p)) = (1 : PrimeFieldClosure p) := by simp [γ, OnePoint.smul_some_eq_ite]
  have e : γ • (∞ : OnePoint (PrimeFieldClosure p)) = (0 : PrimeFieldClosure p) := by simp [γ, OnePoint.smul_infty_eq_ite]
  have nodes : (onePointZMod_3 p).image (γ • ·) = onePointZMod_3 p := by
    simp only [onePointZMod_3, Finset.image_insert, Finset.image_singleton, e₀, e₁, e]
    ext v; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
  rw [ValNegFgSpanSingletonTheory.relIndexIdentity, ValNegFgSpanSingletonTheory.relIndexIdentity, ValNegFgSpanSingletonTheory.elimBoundMembership, ValNegFgSpanSingletonTheory.elimBoundMembership,
    ← imageIdentity p _ (onePointZMod_8 _ _ _) ∞ γ, nodes, e]
  refine rangeConditionOnePointEq p _ _ _ _ (ValNegFgSpanSingletonTheory.subfieldIff_4.2 ⟨?_, ?_, ?_⟩)
  · rw [inv_smul_eq_iff.2 e.symm, ValNegFgSpanSingletonTheory.onePointEqC, ValNegFgSpanSingletonTheory.subfieldEqA]
  · rw [inv_smul_eq_iff.2 e₁.symm, ValNegFgSpanSingletonTheory.subfieldEqB, ValNegFgSpanSingletonTheory.subfieldEqB, equivIdentity_9]
  · rw [inv_smul_eq_iff.2 e₀.symm, ValNegFgSpanSingletonTheory.subfieldEqA, ValNegFgSpanSingletonTheory.onePointEqC]

theorem aevalIdentityIdentity_35 : ValNegFgSpanSingletonTheory.wfDvdMonoidComap X 0 1 ∞ = X.ζ (aevalIdentity_2 (basisVec 1)) ⊞₂ X.ζ (aevalIdentity_2 ((p : ZMod (p ^ (m + 1))) • basisVec 0)) := by
  have hvImpl : ValNegFgSpanSingletonTheory.matrixInProof_152 X 1 0 = ValNegFgSpanSingletonTheory.matrixInProof_152 X 0 1 := by
    simp only [ValNegFgSpanSingletonTheory.matrixInProof_152, ValNegFgSpanSingletonTheory.submatrixEqMul, add_comm]
  have keep := ValNegFgSpanSingletonTheory.matrixPolynomial_2 X one_ne_zero 0
  have equivPerm := subfieldEqPolynomial X one_ne_zero
  rw [hvImpl] at keep equivPerm
  have e := (ValNegFgSpanSingletonTheory.matrixInProof_152 X 0 1).topInProof.equivEqZero (ValNegFgSpanSingletonTheory.matrixInProof_415 X zero_ne_one _) keep
    ((ValNegFgSpanSingletonTheory.matrixIdentity_215 X zero_ne_one _).symm.trans ((subfieldIdentity_23 X).trans equivPerm))
  rw [e, distIdentity_55 X one_ne_zero, zero_smul, add_zero]

private theorem torEqY_3 {n : MatrixZModCondition Ω} {y : Ω.F} (h : n.DifferentiableOnIccCondition y) (D : ℕ) (t : (PrimeFieldClosure p)ˣ) :
    subgroupSub (n.tor p D t)⁻¹ • y = y := by
  rw [map_inv, inv_smul_eq_iff, torEqY_4 h]

theorem wittVectorGt_4 (hp : p ≠ 2) (hX : SubmoduleSubfieldSubfieldCondition_2 X) (t : (PrimeFieldClosure p)ˣ) :
    AtTopCondition_2 p (fun D => subgroupSub (ofFnTorUnits X.finsuppEqAdd D (WittVector.teichmuller p (subfieldInProof_7 (D + m) (t : PrimeFieldClosure p)))) •
        X.ζ (aevalIdentity_2 (basisVec 0)) ⊞₂ X.ζ (aevalIdentity_2 ((p : ZMod (p ^ (m + 1))) • basisVec 1))) (ValNegFgSpanSingletonTheory.wfDvdMonoidComap X 0 1 (t : PrimeFieldClosure p)) := by
  have hKLePow : (X.nlImpl 0).DifferentiableOnIccCondition (X.ζ (aevalIdentity_2 ((p : ZMod (p ^ (m + 1))) • basisVec 1))) := by
    rw [← X.mvPolynomialIdentity_33]
    exact X.mvPolynomialInProof_196 0 (.inl (Submodule.fg_span_singleton _))
      ((Submodule.span_singleton_le_iff_mem _ _).2 (subgroupZModIff.2 (by simp)))
  obtain ⟨c, hc⟩ := hX [((2⁻¹ : ZMod (p ^ (m + 1))) • (basisVec 1 : VectorModPow p m), (t : PrimeFieldClosure p)),
    (-((2⁻¹ : ZMod (p ^ (m + 1))) • basisVec 1), -(t : PrimeFieldClosure p))] [((basisVec 1 : VectorModPow p m), (t : PrimeFieldClosure p))] (by simp) (by simp)
    (zModRealZMODCondition hp t)
  refine ⟨c + 3, hc.mono fun D hD => ?_⟩
  have isOpenMemTarget := subfieldTor (ValNegFgSpanSingletonTheory.valueEqZero_306 X 0) (ValNegFgSpanSingletonTheory.polynomialIdentity_27 X zero_ne_one) D (adjoinRoot D t)
  have e : ((adjoinRoot D t : (PrimeFieldClosure p)ˣ) : PrimeFieldClosure p) = subfieldInProof_7 D t := rfl
  have hR : subgroupSub ((X.nlImpl 0).tor p D (adjoinRoot D t))⁻¹ • ValNegFgSpanSingletonTheory.polynomialInProof_2 X 0 1 1 =
      X.finrankEqSubmodule D [((basisVec 1 : VectorModPow p m), ((adjoinRoot D t : (PrimeFieldClosure p)ˣ) : PrimeFieldClosure p))] ⊞₂ X.ζ (aevalIdentity_2 ((p : ZMod (p ^ (m + 1))) • basisVec 1)) := by
    rw [distIdentity_55 X zero_ne_one, one_smul, subgroupInProof_17.boxIdentity, torEqY_3 hKLePow, subfieldEqTor]
  rw [e, powEqT, hR] at isOpenMemTarget
  have hw : X.finrankEqSubmodule D (submoduleSubfieldSubfield D [((2⁻¹ : ZMod (p ^ (m + 1))) • (basisVec 1 : VectorModPow p m), (t : PrimeFieldClosure p)),
      (-((2⁻¹ : ZMod (p ^ (m + 1))) • basisVec 1), -(t : PrimeFieldClosure p))]) =
      subgroupSub (ofFnTorUnits X.finsuppEqAdd D (WittVector.teichmuller p (subfieldInProof_7 (D + m) (t : PrimeFieldClosure p)))) • X.ζ (aevalIdentity_2 (basisVec 0)) := by
    rw [wittVectorIdentity_114, ← zModEqAevalIdentity]
    simp [submoduleSubfieldSubfield, subfieldInProof_7]
  rw [hw] at hD
  have key := (hD.box (CondSuccCondition.reflImpl (X.ζ (aevalIdentity_2 ((p : ZMod (p ^ (m + 1))) • basisVec 1))) le_rfl)).trans isOpenMemTarget.symm
  refine key.mono (le_of_eq ?_)
  simp only [add_zero, add_div]

end Omega
end Arithmetic.AllDegreesForm.ModFibreTransportBotData.InnerProductAndFibreBounds.OmegaMulInvOfUnitTheory
