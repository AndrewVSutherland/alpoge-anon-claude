import P.ResidueGeometry.ModuleRealizations.SubmoduleZModCondition3
import P.ResidueGeometry.FibreBounds.RelIndexIdentity

section

open Filter
open scoped NNReal BigOperators OnePoint
noncomputable section
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction ArithmeticProofFramework.PrimePowerModules ArithmeticProofFramework.ResidueGeometry

namespace Arithmetic.AllDegreesForm.ModFibreTransportBotData.InnerProductAndFibreBounds.OmegaMulInvOfUnitTheory

section Omega
variable {p m : ℕ} [Fact p.Prime] {Ω : FiniteMassSubmoduleSystem.{0} (PrimeFieldClosure p)} {κ : ℝ} (X : SubfieldActSubgroupZModModulesData m Ω κ)

private theorem torEqY_4 {n : MatrixZModCondition Ω} {y : Ω.F} (h : n.DifferentiableOnIccCondition y) (D : ℕ) (t : (PrimeFieldClosure p)ˣ) :
    subgroupSub (n.tor p D t) • y = y :=
  subgroupSubEqX fun a => MatrixZModCondition.stabInProof (h a) _

theorem isHomogeneousIdentity_4 {M : FiniteMassSubmoduleSystem.{0} (PrimeFieldClosure p)} {φ : Ω.toSubmoduleSystem.Hom M.toSubmoduleSystem} (h : FiniteMassSubmoduleSystem.SubAppCondition φ) (D : ℕ)
    (x : WittVectorSubfieldCarrier p) (y : Ω.F) :
    isHomogeneousInProof h (subgroupSub (ofFnTorUnits X.finsuppEqAdd D x) • y) =
        subgroupSub (ofFnTorUnits (fun z => (X.finsuppEqAdd z).map h) D x) • isHomogeneousInProof h y := by
  rw [isHomogeneousEqSubgroupSub]
  congr 2
  rw [ofFnTorUnits, ofFnTorUnits, map_list_prod, List.map_ofFn]
  exact congrArg (fun f => (List.ofFn f).prod) (funext fun j => unitsEqTorUnits X.finsuppEqAdd D h _ _)

private theorem wittVectorIdentity_136 (hp : p ≠ 2) : WittVector.teichmuller p (-1 : PrimeFieldClosure p) = -1 := by
  have sq : WittVector.teichmuller p (-1 : PrimeFieldClosure p) * WittVector.teichmuller p (-1 : PrimeFieldClosure p) = 1 := by
    rw [← map_mul, neg_one_mul, neg_neg, map_one]
  have h2 : (WittVector.teichmuller p (-1 : PrimeFieldClosure p) - 1) *
      (WittVector.teichmuller p (-1 : PrimeFieldClosure p) + 1) = 0 := by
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
  rw [subfieldInProof_7, subfieldInProof_7, RingEquiv.apply_symm_apply, iterateFrobeniusEquiv_apply,
      iterateFrobenius_def,
    ← pow_mul, ← pow_add, add_comm k D, ← iterateFrobenius_def, ← iterateFrobeniusEquiv_apply,
    RingEquiv.apply_symm_apply]

theorem powEqT (D : ℕ) (t : PrimeFieldClosure p) : subfieldInProof_7 D t ^ p ^ D = t := by
  rw [subfieldInProof_7, ← iterateFrobenius_def, ← iterateFrobeniusEquiv_apply, RingEquiv.apply_symm_apply]

theorem wittVectorIdentity_114 (D : ℕ) (t : PrimeFieldClosure p) :
    ofFnTorUnits X.finsuppEqAdd D (WittVector.teichmuller p (subfieldInProof_7 (D + m) t)) =
            torUnits X.finsuppEqAdd D 1 (subfieldInProof_7 D t) := by
  rw [ofFnTorUnits, List.ofFn_succ, List.prod_cons, List.prod_eq_one, mul_one]
  · simp only [Fin.val_zero, pow_zero, WittVector.teichmuller_coeff_zero, Nat.add_sub_cancel,
        Nat.sub_zero,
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
  rw [← X.aevalIdentityIdentity_2, torEqY_4 hk, X.aevalIdentityIdentity_2, X.zModSubfieldEq _ (.inl (Submodule.fg_span_singleton _)), aevalIdentityIdentity_3,
      submoduleEqErase]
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
    (wittVectorTeichmuller [((2⁻¹ : ZMod (p ^ (m + 1))) • (basisVec 1 : VectorModPow p m), t),
        (-((2⁻¹ : ZMod (p ^ (m + 1))) • basisVec 1), -t)]).RealZMODCondition
      (m + 1) (wittVectorTeichmuller [((basisVec 1 : VectorModPow p m), t)]) := by
  have two : (2 : ZMod (p ^ (m + 1))) * 2⁻¹ = 1 := by
    have isRelPrimeBind : Nat.Coprime 2 (p ^ (m + 1)) :=
      Nat.Coprime.pow_right _ ((Nat.coprime_primes Nat.prime_two Fact.out).2 (Ne.symm hp))
    exact ZMod.mul_inv_of_unit _ (ZMod.unitOfCoprime 2 isRelPrimeBind).isUnit
  intro l
  simp only [wittVectorTeichmuller, mvPolynomialInProof_30, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, Finsupp.mapRange_apply,
        smul_eq_mul,
    wittVectorIdentity_126 hp, neg_mul]
  have d := powDvdZMod (p := p) (x := ((2⁻¹ : ZMod (p ^ (m + 1))) • basisVec 1 : VectorModPow p m) l)
    (y := (-((2⁻¹ : ZMod (p ^ (m + 1))) • basisVec 1) : VectorModPow p m) l) (z := (basisVec 1 : VectorModPow p m) l) (by
      simp only [Finsupp.smul_apply, Finsupp.coe_neg, Pi.neg_apply, smul_eq_mul, sub_neg_eq_add]
      linear_combination (basisVec 1 : VectorModPow p m) l * two)
  convert dvd_mul_of_dvd_right d (WittVector.teichmuller p t) using 1
  simp only [Finsupp.smul_apply, smul_eq_mul]
  ring

omit [Fact p.Prime] in
private theorem aevalIdentityEqBot_2 {u v : VectorModPow p m} {i : ℕ} (hu : u i = 1) (hvImpl : v i = 0) :
    aevalIdentity_2 u ⊓ aevalIdentity_2 v = ⊥ := by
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
    ValNegFgSpanSingletonTheory.polynomialInProof_2 X a b s = X.ζ (aevalIdentity_2 (basisVec a + s • basisVec b)) ⊞₂ X.ζ
        (aevalIdentity_2 ((p : ZMod (p ^ (m + 1))) • basisVec b)) := by
  rw [ValNegFgSpanSingletonTheory.polynomialInProof_2, primrecGtUnpair_2, pow_zero, one_smul, zero_add, pow_one,
      ← Nat.cast_smul_eq_nsmul (ZMod (p ^ (m + 1)))]
  exact aevalIdentityIdentity_11 X (i := a) (by simp [h.symm]) (by simp [h.symm])

private theorem subfieldEqPolynomial {a b : ℕ} (h : a ≠ b) :
    ValNegFgSpanSingletonTheory.relIndexIdentity X a b ((0 : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p)) =
    ValNegFgSpanSingletonTheory.polynomialInProof_2 X a b 0 ⊞₂ (ValNegFgSpanSingletonTheory.matrixInProof_152 X a b).up := by
  obtain ⟨g, h₀, h₁⟩ := finrankIdentityIdentity_6 (p := p) (m := m) h
  have fib := X.bGt.zMod_43 g 0
  rw [ValNegFgSpanSingletonTheory.subringIdentity_7 h₀ h₁, ValNegFgSpanSingletonTheory.subringIdentity_7 h₀ h₁, h₀, h₁, ZMod.val_zero,
      Nat.cast_zero, boxMidIdentityEq,
    ← ValNegFgSpanSingletonTheory.matrixEqSpan_2 X h] at fib
  have zero : onePointEmbedding (K := PrimeFieldClosure p) p ((0 : ZMod p) : OnePoint (ZMod p)) = (0 : PrimeFieldClosure p) :=
    congrArg OnePoint.some (map_zero (algebraMap (ZMod p) (PrimeFieldClosure p)))
  rwa [zero] at fib

theorem subfieldEqAevalIdentity : ValNegFgSpanSingletonTheory.wfDvdMonoidComap X 0 1 ((0 : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p)) =
    X.ζ (aevalIdentity_2 (basisVec 0)) ⊞₂ X.ζ (aevalIdentity_2 ((p : ZMod (p ^ (m + 1))) • basisVec 1)) := by
  have e := (ValNegFgSpanSingletonTheory.matrixInProof_152 X 0 1).topInProof.equivEqZero (ValNegFgSpanSingletonTheory.matrixInProof_415 X zero_ne_one _)
    (ValNegFgSpanSingletonTheory.matrixPolynomial_2 X zero_ne_one 0)
        ((ValNegFgSpanSingletonTheory.matrixIdentity_215 X zero_ne_one _).symm.trans (subfieldEqPolynomial X zero_ne_one))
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

private theorem subfieldIdentity_23 : ValNegFgSpanSingletonTheory.relIndexIdentity X 0 1 ∞ =
    ValNegFgSpanSingletonTheory.relIndexIdentity X 1 0 ((0 : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p)) := by
  classical
  let γ : GL (Fin 2) (PrimeFieldClosure p) := Matrix.GeneralLinearGroup.mkOfDetNeZero !![0, 1; 1, 0] (by simp)
  have e₀ : γ • ((0 : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p)) = ∞ := by simp [γ, OnePoint.smul_some_eq_ite]
  have e₁ : γ • ((1 : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p)) = (1 : PrimeFieldClosure p) := by
    simp [γ, OnePoint.smul_some_eq_ite]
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

theorem aevalIdentityIdentity_35 : ValNegFgSpanSingletonTheory.wfDvdMonoidComap X 0 1 ∞ =
    X.ζ (aevalIdentity_2 (basisVec 1)) ⊞₂ X.ζ (aevalIdentity_2 ((p : ZMod (p ^ (m + 1))) • basisVec 0)) := by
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
    AtTopCondition_2 p (fun D => subgroupSub (ofFnTorUnits X.finsuppEqAdd D
        (WittVector.teichmuller p (subfieldInProof_7 (D + m) (t : PrimeFieldClosure p)))) •
        X.ζ (aevalIdentity_2 (basisVec 0)) ⊞₂ X.ζ (aevalIdentity_2 ((p : ZMod (p ^ (m + 1))) • basisVec 1)))
            (ValNegFgSpanSingletonTheory.wfDvdMonoidComap X 0 1 (t : PrimeFieldClosure p)) := by
  have hKLePow : (X.nlImpl 0).DifferentiableOnIccCondition (X.ζ (aevalIdentity_2 ((p : ZMod (p ^ (m + 1))) • basisVec 1))) := by
    rw [← X.mvPolynomialIdentity_33]
    exact X.mvPolynomialInProof_196 0 (.inl (Submodule.fg_span_singleton _))
      ((Submodule.span_singleton_le_iff_mem _ _).2 (subgroupZModIff.2 (by simp)))
  obtain ⟨c, hc⟩ := hX [((2⁻¹ : ZMod (p ^ (m + 1))) • (basisVec 1 : VectorModPow p m), (t : PrimeFieldClosure p)),
    (-((2⁻¹ : ZMod (p ^ (m + 1))) • basisVec 1), -(t : PrimeFieldClosure p))] [((basisVec 1 : VectorModPow p m), (t : PrimeFieldClosure p))] (by simp)
        (by simp)
    (zModRealZMODCondition hp t)
  refine ⟨c + 3, hc.mono fun D hD => ?_⟩
  have isOpenMemTarget := subfieldTor (ValNegFgSpanSingletonTheory.valueEqZero_306 X 0) (ValNegFgSpanSingletonTheory.polynomialIdentity_27 X zero_ne_one) D
      (adjoinRoot D t)
  have e : ((adjoinRoot D t : (PrimeFieldClosure p)ˣ) : PrimeFieldClosure p) = subfieldInProof_7 D t := rfl
  have hR : subgroupSub ((X.nlImpl 0).tor p D (adjoinRoot D t))⁻¹ • ValNegFgSpanSingletonTheory.polynomialInProof_2 X 0 1 1 =
      X.finrankEqSubmodule D [((basisVec 1 : VectorModPow p m), ((adjoinRoot D t : (PrimeFieldClosure p)ˣ) : PrimeFieldClosure p))] ⊞₂ X.ζ
          (aevalIdentity_2 ((p : ZMod (p ^ (m + 1))) • basisVec 1)) := by
    rw [distIdentity_55 X zero_ne_one, one_smul, subgroupInProof_17.boxIdentity, torEqY_3 hKLePow, subfieldEqTor]
  rw [e, powEqT, hR] at isOpenMemTarget
  have hw : X.finrankEqSubmodule D (submoduleSubfieldSubfield D [((2⁻¹ : ZMod (p ^ (m + 1))) • (basisVec 1 : VectorModPow p m), (t : PrimeFieldClosure p)),
      (-((2⁻¹ : ZMod (p ^ (m + 1))) • basisVec 1), -(t : PrimeFieldClosure p))]) =
      subgroupSub (ofFnTorUnits X.finsuppEqAdd D (WittVector.teichmuller p (subfieldInProof_7 (D + m) (t : PrimeFieldClosure p)))) • X.ζ
          (aevalIdentity_2 (basisVec 0)) := by
    rw [wittVectorIdentity_114, ← zModEqAevalIdentity]
    simp [submoduleSubfieldSubfield, subfieldInProof_7]
  rw [hw] at hD
  have key := (hD.box (CondSuccCondition.reflImpl (X.ζ (aevalIdentity_2 ((p : ZMod (p ^ (m + 1))) • basisVec 1))) le_rfl)).trans
      isOpenMemTarget.symm
  refine key.mono (le_of_eq ?_)
  simp only [add_zero, add_div]

end Omega
end Arithmetic.AllDegreesForm.ModFibreTransportBotData.InnerProductAndFibreBounds.OmegaMulInvOfUnitTheory

end

end

section

open Filter
open scoped NNReal BigOperators OnePoint
noncomputable section
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction ArithmeticProofFramework.PrimePowerModules ArithmeticProofFramework.ResidueGeometry

namespace Arithmetic.AllDegreesForm.ModFibreTransportBotData.InnerProductAndFibreBounds.OmegaSpanSingletonSmulEqTheory

section Omega
variable {p m : ℕ} [Fact p.Prime] {Ω : FiniteMassSubmoduleSystem.{0} (PrimeFieldClosure p)} {κ : ℝ} (X : SubfieldActSubgroupZModModulesData m Ω κ)

abbrev aevalEqAlgebraMap : ResidueGeometry.MonotoneCharZeroCondition p Ω :=
  submoduleInProof_34 p (onePointZMod_3 p) (onePointZMod_8 (X.nlImpl 0).up (ValNegFgSpanSingletonTheory.polynomialInProof_2 X 0 1 1) (X.nlImpl 0).totalDegreeIffEval)

theorem starIdentity_7 (s : OnePoint (PrimeFieldClosure p)) : (aevalEqAlgebraMap X).ringHomBound s = ValNegFgSpanSingletonTheory.wfDvdMonoidComap X 0 1 s := submoduleIdentity_2 p _ _ s

private theorem cardIdentity_85 : (onePointZMod_3 p).card = 3 := by
  classical
  simp [onePointZMod_3]

private theorem sumEqIdealInclusion (f : OnePoint (PrimeFieldClosure p) → ℝ) :
    ∑ v ∈ onePointZMod_3 p, f v = f ((0 : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p)) + f
        ((1 : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p)) + f ∞ := by
  classical
  simp [onePointZMod_3, Finset.sum_insert, add_assoc]

theorem powLeSubfield (t : PrimeFieldClosure p) (ht0Impl : t ≠ 0) (ht1Impl : t ≠ 1) :
    radius (aevalEqAlgebraMap X) ^ 2 ≤ (aevalEqAlgebraMap X).isIntegralToSubring (t : PrimeFieldClosure p) ((aevalEqAlgebraMap X).ringHomBound (t : PrimeFieldClosure p)) := by
  have hs : ((t : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p)) ∉ onePointZMod_3 p := by simp [onePointZMod_3, ht0Impl, ht1Impl]
  have := matrixBound_19 p (onePointZMod_3 p) (onePointZMod_8 (X.nlImpl 0).up (ValNegFgSpanSingletonTheory.polynomialInProof_2 X 0 1 1) (X.nlImpl 0).totalDegreeIffEval)
      (by rw [cardIdentity_85]; norm_num)
    hs 1 (by rw [cardIdentity_85]; norm_num) one_ne_zero (aevalEqAlgebraMap X)
  rw [matrixEqPow, NNReal.coe_one, div_one, inv_one, one_smul, ← submoduleIdentity_2] at this
  exact this

private theorem subfieldEqPow :
    (aevalEqAlgebraMap X).isIntegralToSubring ((0 : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p)) (X.nlImpl 0).up + (aevalEqAlgebraMap X).isIntegralToSubring
        ((1 : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p))
        (ValNegFgSpanSingletonTheory.polynomialInProof_2 X 0 1 1) + (aevalEqAlgebraMap X).isIntegralToSubring ∞ (X.nlImpl 0).totalDegreeIffEval - (aevalEqAlgebraMap X).ringHomEqSupport =
            radius (aevalEqAlgebraMap X) ^ 2 := by
  have H := (submoduleInProof_52 p (onePointZMod_3 p) (onePointZMod_8 (X.nlImpl 0).up (ValNegFgSpanSingletonTheory.polynomialInProof_2 X 0 1 1) (X.nlImpl 0).totalDegreeIffEval)).eq
  rw [BinaryForms.submonoidEnd.TotalDegreeTopCondition, sumEqIdealInclusion, ValNegFgSpanSingletonTheory.subfieldEqA, ValNegFgSpanSingletonTheory.subfieldEqB,
      ValNegFgSpanSingletonTheory.onePointEqC] at H
  exact H

private theorem subfieldLePow :
    (aevalEqAlgebraMap X).isIntegralToSubring ((1 : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p)) (ValNegFgSpanSingletonTheory.polynomialInProof_2 X 0 1 1) ≤ radius (aevalEqAlgebraMap X) ^ 2 := by
  have h := BinaryForms.submonoidEnd.matrixBound_3 (aevalEqAlgebraMap X) ((1 : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p)) (ValNegFgSpanSingletonTheory.polynomialInProof_2 X 0 1 1)
  have fib : (aevalEqAlgebraMap X).ringHomBound ((1 : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p)) = ValNegFgSpanSingletonTheory.polynomialInProof_2 X 0 1 1 := by
    rw [starIdentity_7]; exact ValNegFgSpanSingletonTheory.polynomialIdentity_27 X zero_ne_one
  have n := BinaryForms.submonoidEnd.matrixIdentityMatrixEq (aevalEqAlgebraMap X) ((1 : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p))
  rw [fib] at h n
  rwa [matrixEqPow, n] at h

theorem supportMonomialMatrixBoundLe (hsum : conePairing (X.nlImpl 0).up (ValNegFgSpanSingletonTheory.wfDvdMonoidComap X 0 1 ((0 : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p))) +
      conePairing (X.nlImpl 0).totalDegreeIffEval (ValNegFgSpanSingletonTheory.wfDvdMonoidComap X 0 1 ∞) ≤ κ) : (aevalEqAlgebraMap X).ringHomEqSupport ≤ κ := by
  have e := subfieldEqPow X
  have h0 := BinaryForms.submonoidEnd.matrixBound_3 (aevalEqAlgebraMap X) ((0 : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p)) (X.nlImpl 0).up
  have hinf := BinaryForms.submonoidEnd.matrixBound_3 (aevalEqAlgebraMap X) ∞ (X.nlImpl 0).totalDegreeIffEval
  rw [starIdentity_7] at h0 hinf
  linarith [subfieldLePow X]

theorem finPolynomialLe (hgen : ∃ a b : PrimeFieldClosure p, a ≠ b ∧ a ≠ 0 ∧ a ≠ 1 ∧ b ≠ 0 ∧ b ≠ 1 ∧
      κ ≤ radius (aevalEqAlgebraMap X) ^ 2 - conePairing (ValNegFgSpanSingletonTheory.wfDvdMonoidComap X 0 1 (a : PrimeFieldClosure p))
          (ValNegFgSpanSingletonTheory.wfDvdMonoidComap X 0 1 (b : PrimeFieldClosure p))) :
    κ ≤ (aevalEqAlgebraMap X).ringHomEqSupport := by
  obtain ⟨a, b, hab, ha0, ha1Impl, hb0Impl, hb1, hk⟩ := hgen
  have fin : (aevalEqAlgebraMap X).MatrixSubmonoidEndCondition :=
    (submoduleInProof_52 p (onePointZMod_3 p) (onePointZMod_8 (X.nlImpl 0).up (ValNegFgSpanSingletonTheory.polynomialInProof_2 X 0 1 1) (X.nlImpl 0).totalDegreeIffEval)).fin
  rw [← starIdentity_7, ← starIdentity_7] at hk
  have matrixInProof_26 := addLeMatrix p (a := ((a : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p))) (b := ((b : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p)))
    (by simpa using hab) ((aevalEqAlgebraMap X).ringHomBound (a : PrimeFieldClosure p)) ((aevalEqAlgebraMap X).ringHomBound (b : PrimeFieldClosure p)) fin
  have caImpl := powLeSubfield X a ha0 ha1Impl
  have cbImpl := powLeSubfield X b hb0Impl hb1
  have box := BinaryForms.submonoidEnd.addBound_8 (aevalEqAlgebraMap X) ((a : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p)) 0
    ((aevalEqAlgebraMap X).ringHomBound (a : PrimeFieldClosure p) ⊞₂ (aevalEqAlgebraMap X).ringHomBound (b : PrimeFieldClosure p))
  rw [BinaryForms.submonoidEnd.valueEqZero_29, zero_add, boxMidIdentityEq 0, boxEqTop] at box
  have hSupportMonomialIdentity_12 := BinaryForms.submonoidEnd.matrixBound_3 (aevalEqAlgebraMap X) ((a : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p))
    ((aevalEqAlgebraMap X).ringHomBound (a : PrimeFieldClosure p) ⊞₂ (aevalEqAlgebraMap X).ringHomBound (b : PrimeFieldClosure p))
  have self := ZeroSmulMetricSpaceTheory.matrixIdentity_31 ((aevalEqAlgebraMap X).ringHomBound (a : PrimeFieldClosure p)) ((aevalEqAlgebraMap X).ringHomBound (b : PrimeFieldClosure p))
  have casesZero : radius ((aevalEqAlgebraMap X).ringHomBound (a : PrimeFieldClosure p)) = radius (aevalEqAlgebraMap X) := BinaryForms.submonoidEnd.matrixIdentityMatrixEq _ _
  have c1 := matrixIdentity (aevalEqAlgebraMap X) (BinaryForms.submonoidEnd.coeffEqSupport (BinaryForms.Frobenius.ofPerfectRing (PrimeFieldClosure p) p)
    ((aevalEqAlgebraMap X).ringHomBound (a : PrimeFieldClosure p) ⊞₂ (aevalEqAlgebraMap X).ringHomBound (b : PrimeFieldClosure p)))
  have c2 := matrixIdentity ((aevalEqAlgebraMap X).ringHomBound (a : PrimeFieldClosure p) ⊞₂ (aevalEqAlgebraMap X).ringHomBound (b : PrimeFieldClosure p))
      ((aevalEqAlgebraMap X).ringHomBound (a : PrimeFieldClosure p))
  have hDivNeZeroDistinct_4 : radius ((aevalEqAlgebraMap X).ringHomBound (a : PrimeFieldClosure p)) ^ 2 = radius (aevalEqAlgebraMap X) ^ 2 := by rw [casesZero]
  linarith

theorem powLeSubfield_2 (hsum : conePairing (X.nlImpl 0).up (ValNegFgSpanSingletonTheory.wfDvdMonoidComap X 0 1 ((0 : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p))) +
      conePairing (X.nlImpl 0).totalDegreeIffEval (ValNegFgSpanSingletonTheory.wfDvdMonoidComap X 0 1 ∞) ≤ κ) (torsionPoints : κ ≤ (aevalEqAlgebraMap X).ringHomEqSupport) :
    radius (aevalEqAlgebraMap X) ^ 2 ≤
      (aevalEqAlgebraMap X).isIntegralToSubring ((1 : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p))
          ((aevalEqAlgebraMap X).ringHomBound ((1 : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p))) := by
  have e := subfieldEqPow X
  have h0 := BinaryForms.submonoidEnd.matrixBound_3 (aevalEqAlgebraMap X) ((0 : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p)) (X.nlImpl 0).up
  have hinf := BinaryForms.submonoidEnd.matrixBound_3 (aevalEqAlgebraMap X) ∞ (X.nlImpl 0).totalDegreeIffEval
  rw [starIdentity_7] at h0 hinf
  rw [starIdentity_7, ValNegFgSpanSingletonTheory.polynomialIdentity_27 X zero_ne_one]
  linarith

open Classical in
private def matrixGeneralLinearGroup : GL (Fin 2) (PrimeFieldClosure p) := Matrix.GeneralLinearGroup.mkOfDetNeZero !![-1, 1; 0, 1]
    (by simp)

open Classical in
private theorem onePointEqZMod_2 (t : PrimeFieldClosure p) : (matrixGeneralLinearGroup : GL (Fin 2) (PrimeFieldClosure p)) • ((t : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p)) =
    ((1 - t : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p)) := by
  simp [matrixGeneralLinearGroup, OnePoint.smul_some_eq_ite, neg_add_eq_sub]

open Classical in
private theorem onePointEqZMod : (matrixGeneralLinearGroup : GL (Fin 2) (PrimeFieldClosure p)) • (∞ : OnePoint (PrimeFieldClosure p)) = ∞ := by
  simp [matrixGeneralLinearGroup, OnePoint.smul_infty_eq_ite]

open Classical in
private theorem algebraMapEqAct
    (hinf : X.a (ValNegFgSpanSingletonTheory.subgroupZMod_26 p m 0 1) • ValNegFgSpanSingletonTheory.wfDvdMonoidComap X 0 1 ∞ = ValNegFgSpanSingletonTheory.wfDvdMonoidComap X 0 1 ∞) :
    (aevalEqAlgebraMap X).algebraMapInProof_7 matrixGeneralLinearGroup =
      (aevalEqAlgebraMap X).hom (X.act.hom (ValNegFgSpanSingletonTheory.subgroupZMod_26 p m 0 1))
          (X.act.logLeNatAbs (ValNegFgSpanSingletonTheory.subgroupZMod_26 p m 0 1) Unit) := by
  refine BinaryForms.submonoidEnd.submonoidEndStepEq _ _ fun s => ?_
  induction s using OnePoint.rec with
  | infty => rw [BinaryForms.submonoidEnd.algebraMapEqAdd, onePointEqZMod, BinaryForms.submonoidEnd.appIdentity_5, starIdentity_7]; exact hinf.symm
  | coe t =>
    rw [BinaryForms.submonoidEnd.algebraMapEqAdd, onePointEqZMod_2, BinaryForms.submonoidEnd.appIdentity_5, starIdentity_7, starIdentity_7]
    exact (ValNegFgSpanSingletonTheory.subIdentity_77 X zero_ne_one t).symm

open Classical in
private theorem subfieldIdentity_33
    (hinf : X.a (ValNegFgSpanSingletonTheory.subgroupZMod_26 p m 0 1) • ValNegFgSpanSingletonTheory.wfDvdMonoidComap X 0 1 ∞ = ValNegFgSpanSingletonTheory.wfDvdMonoidComap X 0 1 ∞) :
    (aevalEqAlgebraMap X).isIntegralToSubring ((0 : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p)) ((aevalEqAlgebraMap X).ringHomBound ((0 : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p))) =
      (aevalEqAlgebraMap X).isIntegralToSubring ((1 : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p))
          ((aevalEqAlgebraMap X).ringHomBound ((1 : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p))) := by
  have e := algebraMapEqAct X hinf
  have pairIdentity : (matrixGeneralLinearGroup (p := p)) • ((0 : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p)) = ((1 : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p)) := by
    rw [onePointEqZMod_2, sub_zero]
  have ms := (BinaryForms.submonoidEnd.matrixIdentity_137 (aevalEqAlgebraMap X) (aevalEqAlgebraMap X) ((0 : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p))
    ((aevalEqAlgebraMap X).ringHomBound ((1 : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p))) (matrixGeneralLinearGroup (p := p))).2.2
  have fib : (aevalEqAlgebraMap X).ringHomBound ((1 : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p)) =
      FiniteMassSubmoduleSystem.mapFiltration (X.act.hom (ValNegFgSpanSingletonTheory.subgroupZMod_26 p m 0 1)) (X.act.logLeNatAbs (ValNegFgSpanSingletonTheory.subgroupZMod_26 p m 0 1) Unit)
        ((aevalEqAlgebraMap X).ringHomBound ((0 : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p))) := by
    rw [← BinaryForms.submonoidEnd.appIdentity_5, ← e, BinaryForms.submonoidEnd.algebraMapEqAdd, pairIdentity]
  rw [pairIdentity, e] at ms
  have key : BinaryForms.submonoidEnd.isIntegralToSubring ((0 : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p))
      (FiniteMassSubmoduleSystem.mapFiltration (X.act.hom (ValNegFgSpanSingletonTheory.subgroupZMod_26 p m 0 1)) (X.act.logLeNatAbs (ValNegFgSpanSingletonTheory.subgroupZMod_26 p m 0 1) Unit)
        ((aevalEqAlgebraMap X).ringHomBound ((0 : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p))))
      ((aevalEqAlgebraMap X).hom (X.act.hom (ValNegFgSpanSingletonTheory.subgroupZMod_26 p m 0 1))
          (X.act.logLeNatAbs (ValNegFgSpanSingletonTheory.subgroupZMod_26 p m 0 1) Unit)) =
      (aevalEqAlgebraMap X).isIntegralToSubring ((0 : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p)) ((aevalEqAlgebraMap X).ringHomBound ((0 : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p))) :=
    BinaryForms.submonoidEnd.monotoneZeroLeOneEq _ _ _ _ _
  rw [← fib] at key
  exact key.symm.trans ms

omit [Fact p.Prime] in
private theorem aevalIdentityEqBot_3 : aevalIdentity_2 (basisVec 1 : VectorModPow p m) ⊓ aevalIdentity_2 ((p : ZMod (p ^ (m + 1))) • basisVec 0) = ⊥ := by
  refine (Submodule.eq_bot_iff _).2 fun x hx => ?_
  obtain ⟨⟨c, rfl⟩, ⟨d, hd⟩⟩ := And.intro
      (Submodule.mem_span_singleton.1 (Submodule.mem_inf.1 hx).1)
    (Submodule.mem_span_singleton.1 (Submodule.mem_inf.1 hx).2)
  have h1 := congrArg (fun v : VectorModPow p m => v 1) hd
  simp at h1
  simp [← h1]

omit [Fact p.Prime] in
private theorem aevalIdentityEqBot_4 : aevalIdentity_2 (basisVec 1 : VectorModPow p m) ⊓ aevalIdentity_2
    ((p : ZMod (p ^ (m + 1))) • (basisVec 0 + basisVec 1)) = ⊥ := by
  refine (Submodule.eq_bot_iff _).2 fun x hx => ?_
  obtain ⟨⟨c, rfl⟩, ⟨d, hd⟩⟩ := And.intro
      (Submodule.mem_span_singleton.1 (Submodule.mem_inf.1 hx).1)
    (Submodule.mem_span_singleton.1 (Submodule.mem_inf.1 hx).2)
  have h0 := congrArg (fun v : VectorModPow p m => v 0) hd
  simp at h0
  rw [← hd, smul_smul, h0, zero_smul]

omit [Fact p.Prime] in
private theorem aevalIdentityIdentity_72 : aevalIdentity_2 (basisVec 1 : VectorModPow p m) ⊔ aevalIdentity_2 ((p : ZMod (p ^ (m + 1))) • (basisVec 0 + basisVec 1)) =
    aevalIdentity_2 (basisVec 1 : VectorModPow p m) ⊔ aevalIdentity_2 ((p : ZMod (p ^ (m + 1))) • basisVec 0) := by
  refine le_antisymm (sup_le le_sup_left ?_) (sup_le le_sup_left ?_) <;>
    refine (Submodule.span_singleton_le_iff_mem _ _).2 (Submodule.mem_sup.2 ?_)
  · exact ⟨(p : ZMod (p ^ (m + 1))) • basisVec 1,
        Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _),
      (p : ZMod (p ^ (m + 1))) • basisVec 0, Submodule.mem_span_singleton_self _, by
        rw [smul_add, add_comm]⟩
  · exact ⟨-((p : ZMod (p ^ (m + 1))) • basisVec 1), Submodule.neg_mem _ (Submodule.smul_mem _ _
      (Submodule.mem_span_singleton_self _)), (p : ZMod (p ^ (m + 1))) • (basisVec 0 + basisVec 1),
      Submodule.mem_span_singleton_self _, by rw [smul_add]; abel⟩

theorem submoduleSubfieldInlEq
    (hinf : ValNegFgSpanSingletonTheory.wfDvdMonoidComap X 0 1 ∞ = X.ζ (aevalIdentity_2 (basisVec 1)) ⊞₂ X.ζ
        (aevalIdentity_2 ((p : ZMod (p ^ (m + 1))) • basisVec 0))) :
    X.a (ValNegFgSpanSingletonTheory.subgroupZMod_26 p m 0 1) • ValNegFgSpanSingletonTheory.wfDvdMonoidComap X 0 1 ∞ = ValNegFgSpanSingletonTheory.wfDvdMonoidComap X 0 1 ∞ := by
  have fg := fun v : VectorModPow p m => (Or.inl (Submodule.fg_span_singleton v) : ModulesCondition (aevalIdentity_2 v))
  rw [hinf, subgroupInProof_17.boxIdentity, X.zModSubfieldEq _ (fg _), X.zModSubfieldEq _ (fg _), aevalIdentityIdentity_3, aevalIdentityIdentity_3, map_smul,
    ValNegFgSpanSingletonTheory.subgroupZModEqSubmoduleSubfield_2 zero_ne_one, ValNegFgSpanSingletonTheory.subgroupZModEqSubmoduleSubfield zero_ne_one]
  have neg : aevalIdentity_2 (-basisVec 1 : VectorModPow p m) = aevalIdentity_2 (basisVec 1) := by
    rw [← neg_one_smul (ZMod (p ^ (m + 1))) (basisVec 1 : VectorModPow p m)]
    exact Submodule.span_singleton_smul_eq isUnit_one.neg _
  rw [neg, X.bGt.mod _ _ (fg _) (fg _), X.bGt.mod _ _ (fg _) (fg _), aevalIdentityEqBot_3, aevalIdentityEqBot_4,
      aevalIdentityIdentity_72]

theorem subfieldBound
    (hinf : ValNegFgSpanSingletonTheory.wfDvdMonoidComap X 0 1 ∞ = X.ζ (aevalIdentity_2 (basisVec 1)) ⊞₂ X.ζ (aevalIdentity_2 ((p : ZMod (p ^ (m + 1))) • basisVec 0)))
    (hsum : conePairing (X.nlImpl 0).up (ValNegFgSpanSingletonTheory.wfDvdMonoidComap X 0 1 ((0 : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p))) +
      conePairing (X.nlImpl 0).totalDegreeIffEval (ValNegFgSpanSingletonTheory.wfDvdMonoidComap X 0 1 ∞) ≤ κ)
    (hgen : ∃ a b : PrimeFieldClosure p, a ≠ b ∧ a ≠ 0 ∧ a ≠ 1 ∧ b ≠ 0 ∧ b ≠ 1 ∧
      κ ≤ radius (aevalEqAlgebraMap X) ^ 2 - conePairing (ValNegFgSpanSingletonTheory.wfDvdMonoidComap X 0 1 (a : PrimeFieldClosure p))
          (ValNegFgSpanSingletonTheory.wfDvdMonoidComap X 0 1 (b : PrimeFieldClosure p))) :
    (aevalEqAlgebraMap X).MatrixSubmonoidEndCondition ∧ (aevalEqAlgebraMap X).ringHomEqSupport ≤ κ ∧
      ∀ t : PrimeFieldClosure p, radius (aevalEqAlgebraMap X) ^ 2 ≤ (aevalEqAlgebraMap X).isIntegralToSubring (t : PrimeFieldClosure p) ((aevalEqAlgebraMap X).ringHomBound (t : PrimeFieldClosure p)) := by
  have torsionPoints := finPolynomialLe X hgen
  refine ⟨(submoduleInProof_52 p (onePointZMod_3 p) (onePointZMod_8 (X.nlImpl 0).up (ValNegFgSpanSingletonTheory.polynomialInProof_2 X 0 1 1) (X.nlImpl 0).totalDegreeIffEval)).fin,
    supportMonomialMatrixBoundLe X hsum, fun t => ?_⟩
  by_cases h0 : t = 0
  · subst h0
    rw [subfieldIdentity_33 X (submoduleSubfieldInlEq X hinf)]
    exact powLeSubfield_2 X hsum torsionPoints
  by_cases h1 : t = 1
  · subst h1
    exact powLeSubfield_2 X hsum torsionPoints
  exact powLeSubfield X t h0 h1

end Omega
end Arithmetic.AllDegreesForm.ModFibreTransportBotData.InnerProductAndFibreBounds.OmegaSpanSingletonSmulEqTheory

end

end
