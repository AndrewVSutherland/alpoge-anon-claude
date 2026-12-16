import P.SiegelThetaBounds.ThetaCharacteristics.IsLeftIsTranscendenceBasis
import P.SiegelThetaBounds.ThetaCharacteristics.Clear

set_option autoImplicit false
noncomputable section
namespace SiegelModularVarieties.GaloisOrbitLemmas.hcoordEach
open SiegelModularVarieties.IntegralClosureBounds MvPolynomial Filter Topology

theorem submoduleMemCard {σ ι : Type} (s : Finset ι) {f : ι → MvPolynomial σ ℤ} {D : ℕ} {B : ℝ} (h : ∀ i, submoduleInProof_10 (f i) D B) :
    submoduleInProof_10 (∏ i ∈ s, f i) (s.card * D) (B ^ s.card) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using submoduleInProof_10.ackMembership
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, add_mul, one_mul, add_comm, pow_succ']
    exact (h a).mul ih

def mvPolynomialInProof_117 (n : ℕ) : MvPolynomial (Fin (n + 1)) ℤ →+* MvPolynomial (Option (Fin n)) ℂ :=
  (MvPolynomial.map (Int.castRingHom ℂ)).comp (rename (finSuccEquiv n)).toRingHom
theorem injectiveMvPolynomial_5 (n : ℕ) : Function.Injective (mvPolynomialInProof_117 n) :=
  (map_injective _ Int.cast_injective).comp (rename_injective _ (finSuccEquiv n).injective)
theorem evalIdentity_247 {n : ℕ} (t : Fin (n + 1) → ℂ) : (eval (padicIntDistinct t)).comp (mvPolynomialInProof_117 n) = mvPolynomialInProof_8 t :=
  ringHom_ext' (RingHom.ext_int _ _) fun i => by simp [mvPolynomialInProof_117, padicIntDistinct]

theorem aevalNeEval (p3Impl : IntegralClosureBounds.subIff) (h3 : IntegralClosureBounds.H3Impl) (metricStrictBound : IntegralClosureBounds.SubsemiringDepCondition) : CharZeroIsAlgClosedCondition_11 := by
  intro n q
  refine ⟨q + 4, ?_⟩
  intro L _ _ _ T hT κ _ b N e Y hq hY h
  classical
  have := hT.isAlgebraic_field
  have one : (1 : ℝ) ≤ 2 ^ Y := one_le_pow₀ one_le_two
  let s : κ → MvPolynomial (Fin (n + 1)) ℤ := fun k => (N k : MvPolynomial (Fin (n + 1)) ℤ) * X 0 ^ e k
  have maxNonnegative : ∀ {F : Type} [Field F] (t : Fin (n + 1) → F) k, mvPolynomialInProof_8 t (s k) = N k * t 0 ^ e k := fun t k => by simp [s]
  have s0 : ∀ k, s k ≠ 0 := fun k => mul_ne_zero (Nat.cast_ne_zero.2 (h k).1.ne') (pow_ne_zero _ (X_ne_zero _))
  have submoduleMatrix_6 : ∀ k, (N k * T 0 ^ e k : L) ∈ submoduleMatrix_5 T := fun k => mul_mem (natCast_mem _ _) (pow_mem (intermediateFieldSubsetAdjoinMem T 0) _)
  set u : κ → L := fun k => N k * T 0 ^ e k * b k with hu
  have du : ∀ k, IntegralClosureBounds.asIdealEqP T (u k) ≤ Y := fun k => by
    refine le_trans ?_ (h k).2.2
    unfold IntegralClosureBounds.asIdealEqP
    have := IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral (R := submoduleMatrix_5 T) (b k))
    rw [← IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral _),
      ← IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral _)]
    exact IntermediateField.finrank_le_of_le_right (IntermediateField.adjoin_simple_le_iff.2
      (mul_mem ((IntermediateField.adjoin (submoduleMatrix_5 T) {b k}).algebraMap_mem ⟨_, submoduleMatrix_6 k⟩)
         (IntermediateField.mem_adjoin_simple_self _ _)))
  choose p pm pd valuationLtOne_3 _ using fun k => h3 _ L T hT (u k) (h k).2.1.1
  choose Δ hAevalGt withReducibleInProof_11 withReducibleInProof_10 withReducibleInProof_12 using fun k => (metricStrictBound _ L T hT (u k) Y _ one (h k).2.1).2
  obtain ⟨a₀, J, finiteIndexInProof_19, hJImpl⟩ := (p3Impl _ (∏ k, Δ k) 0 0 0).2.2 (Finset.prod_ne_zero_iff.2 fun k _ => hAevalGt k)
  have J0Impl : J ≠ 0 := fun h => hJImpl (h ▸ dvd_zero _)
  have hPowEqDvdProdOfMem : ∀ k, Δ k ∣ X 0 ^ a₀ * J := fun k => finiteIndexInProof_19 ▸ Finset.dvd_prod_of_mem _ (Finset.mem_univ k)
  let a := a₀ + ∑ k, e k * (Y + 1)
  have singleIdentity : ∀ k, e k * (Y + 1) + a₀ ≤ a := fun k => by
    have := Finset.single_le_sum (f := fun k => e k * (Y + 1)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)
    omega
  have sd : ∀ k, mvPolynomialInProof_117 n (s k) ∣ mvPolynomialInProof_117 n (X 0) ^ e k := fun k => by
    have : IsUnit (mvPolynomialInProof_117 n (N k)) := by
      rw [map_natCast, ← map_natCast (C : ℂ →+* _)]
      exact (IsUnit.mk0 _ (Nat.cast_ne_zero.2 (h k).1.ne')).map _
    simp only [s]
    rw [map_mul, map_pow, this.mul_left_dvd]
  have factorialBound : ∀ k i, i ≤ Y + 1 → mvPolynomialInProof_117 n (s k) ^ i * mvPolynomialInProof_117 n (Δ k) ∣ mvPolynomialInProof_117 n (X 0 * J) ^ (a + 1) := fun k i hi => by
    refine (mul_dvd_mul (pow_dvd_pow_of_dvd (sd k) i) (map_dvd _ (hPowEqDvdProdOfMem k))).trans ?_
    rw [map_mul, map_mul, map_pow, ← pow_mul, ← mul_assoc, ← pow_add, mul_pow]
    refine mul_dvd_mul (pow_dvd_pow _ ?_) (dvd_pow_self _ (by omega))
    have := Nat.mul_le_mul_left (e k) hi
    have := singleIdentity k
    omega
  have fs : ∀ k, mvPolynomialInProof_117 n (s k) ≠ 0 := fun k => (map_ne_zero_iff _ (injectiveMvPolynomial_5 n)).2 (s0 k)
  have nd : ∀ k, (Polynomial.C (mvPolynomialInProof_117 n (s k)) * Polynomial.X).natDegree = 1 := fun k =>
    Polynomial.natDegree_C_mul_X _ (fs k)
  let mvPolynomialInProof_56 : MvPolynomial (Fin (n + 1)) ℤ →+* subringInProof_12 T := (mvPolynomialInProof_8 T).codRestrict _ (aevalMemAdjoin _ (aMembershipSubringMembershipMem T))
  have ev : ∀ k (x : subringInProof_12 T), ((((p k).map mvPolynomialInProof_56).eval x : subringInProof_12 T) : L) = Polynomial.aeval (x : L) (minpoly (submoduleMatrix_5 T) (u k)) ∧
      (((Polynomial.derivative ((p k).map mvPolynomialInProof_56)).eval x : subringInProof_12 T) : L) =
        Polynomial.aeval (x : L) (Polynomial.derivative (minpoly (submoduleMatrix_5 T) (u k))) := fun k x => by
    rw [← Polynomial.eval_map_algebraMap, ← Polynomial.eval_map_algebraMap, ← Polynomial.derivative_map, ← valuationLtOne_3,
      Polynomial.derivative_map, Polynomial.derivative_map]
    simp only [Polynomial.eval_map]
    exact ⟨Polynomial.hom_eval₂ _ mvPolynomialInProof_56 (subringInProof_12 T).subtype x, Polynomial.hom_eval₂ _ mvPolynomialInProof_56 (subringInProof_12 T).subtype x⟩
  have rtImpl : ∀ k, ((p k).map mvPolynomialInProof_56).eval ⟨u k, (h k).2.1.aMembership⟩ = 0 := fun k =>
    Subtype.ext ((ev k _).1.trans (minpoly.aeval _ _))
  refine ⟨J, a, ⟨fun k => ((p k).map (mvPolynomialInProof_117 n)).comp (Polynomial.C (mvPolynomialInProof_117 n (s k)) * Polynomial.X),
    mvPolynomialInProof_117 n (X 0 * J) ^ (a + 1), pow_ne_zero _ ((map_ne_zero_iff _ (injectiveMvPolynomial_5 n)).2 (mul_ne_zero (X_ne_zero _) J0Impl)),
    fun k => ?_, fun k => ?_⟩, hJImpl, ?_, rfl, fun k => ?_, fun φ k y hy => ?_, fun g k hg => ?_⟩
  · rw [Polynomial.leadingCoeff_comp (by rw [nd]; exact one_ne_zero), ((pm k).map _).leadingCoeff, one_mul,
      Polynomial.leadingCoeff_C_mul_X, (pm k).natDegree_map, pd]
    exact (Dvd.intro _ rfl).trans (factorialBound k _ ((du k).trans (Nat.le_succ _)))
  · obtain ⟨A, B, hAB⟩ := withReducibleInProof_12 k (p k) (valuationLtOne_3 k)
    obtain ⟨c, hc⟩ := factorialBound k 1 (by omega)
    have := congrArg (fun r => (r.map (mvPolynomialInProof_117 n)).comp (Polynomial.C (mvPolynomialInProof_117 n (s k)) * Polynomial.X)) hAB
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Polynomial.add_comp, Polynomial.mul_comp,
      Polynomial.C_comp] at this
    refine ⟨Polynomial.C c * Polynomial.C (mvPolynomialInProof_117 n (s k)) * (A.map (mvPolynomialInProof_117 n)).comp (Polynomial.C (mvPolynomialInProof_117 n (s k)) * Polynomial.X),
      Polynomial.C c * (B.map (mvPolynomialInProof_117 n)).comp (Polynomial.C (mvPolynomialInProof_117 n (s k)) * Polynomial.X), ?_⟩
    rw [Polynomial.derivative_comp, Polynomial.derivative_C_mul_X, Polynomial.derivative_map, hc, pow_one,
      Polynomial.C_mul, Polynomial.C_mul, ← this]
    ring
  · have b1Impl : ∀ k, submoduleInProof_10 (Δ k) (Y ^ 4) (2 ^ Y ^ 4) := fun k => by
      have d2 : IntegralClosureBounds.asIdealEqP T (u k) ^ 2 ≤ Y ^ 2 := Nat.pow_le_pow_left (du k) 2
      have y2 : Y + 1 ≤ Y ^ 2 := by nlinarith
      have := Nat.mul_le_mul y2 d2
      refine (withReducibleInProof_11 k).mono (by nlinarith) ?_
      rw [← pow_succ', ← pow_mul]
      exact pow_le_pow_right₀ one_le_two (by nlinarith)
    have b2Impl : Fintype.card κ * Y ^ 4 ≤ Y ^ (q + 4) := by
      rw [pow_add]
      exact Nat.mul_le_mul_right _ (hq.trans (Nat.lt_pow_self (by omega)).le)
    refine (p3Impl _ J _ _ 0).2.1 a₀ (finiteIndexInProof_19 ▸ (submoduleMemCard Finset.univ b1Impl).mono b2Impl ?_)
    rw [← pow_mul, mul_comm]
    exact pow_le_pow_right₀ one_le_two b2Impl
  · simp only []
    rw [Polynomial.natDegree_comp, nd, mul_one, (pm k).natDegree_map, pd]; exact du k
  · have e1 : φ.comp mvPolynomialInProof_56 = mvPolynomialInProof_8 fun i => val φ (T i) := ringHom_ext' (RingHom.ext_int _ _) fun i => by
      rw [aevalIdentity_32, aeval_X, valInProof φ (aMembershipSubringMembershipMem T i)]; exact congrArg φ (Subtype.ext (aeval_X (R := ℤ) T i))
    have e2 := congrArg φ (rtImpl k)
    rw [Polynomial.eval_map, Polynomial.hom_eval₂, e1, ← valInProof φ (h k).2.1.aMembership, ← hy, map_zero] at e2
    have e3Impl : eval (padicIntDistinct fun i => val φ (T i)) (mvPolynomialInProof_117 n (s k)) = N k * val φ (T 0) ^ e k :=
      (RingHom.congr_fun (evalIdentity_247 _) _).trans (maxNonnegative _ k)
    simp only [SequenceOfBlowupsCondition.subInProof_4, Polynomial.map_comp, Polynomial.eval_comp, Polynomial.map_map, evalIdentity_247, Polynomial.map_mul,
      Polynomial.map_C, Polynomial.map_X, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, e3Impl]
    rwa [Polynomial.eval_map]
  · have gAImpl : g (u k) ∈ subringInProof_12 T := valuationSubringMemComapMem (g : L →+* L) (commutesSubgroupEquivEq g) (h k).2.1.aMembership
    have isUnitDet_2 : g (u k) - u k = (g (b k) - b k) * (N k * T 0 ^ e k) := by
      simp only [hu, map_mul, map_natCast, map_pow, commutesSubgroupEquivEq]; ring
    have g0Impl : g (u k) - u k ≠ 0 := by
      rw [isUnitDet_2, ← maxNonnegative]; exact mul_ne_zero (sub_ne_zero.2 hg) ((subfieldClosureSubfield hT.1).evalIffFilter (s0 k))
    obtain ⟨c, hc⟩ := ((p k).map mvPolynomialInProof_56).binomExpansion ⟨u k, (h k).2.1.aMembership⟩ (⟨_, gAImpl⟩ - ⟨u k, (h k).2.1.aMembership⟩)
    rw [add_sub_cancel, rtImpl] at hc
    have hc' := congrArg Subtype.val hc
    push_cast at hc'
    rw [(ev k _).1, (ev k _).2, Polynomial.aeval_algHom_apply, minpoly.aeval, map_zero] at hc'
    have differentiableOnGtEval : IntegralClosureBounds.aevalDistinct T (u k) = -(c * (g (u k) - u k)) :=
      mul_right_cancel₀ g0Impl (by unfold IntegralClosureBounds.aevalDistinct; linear_combination -hc')
    obtain ⟨b', hb', evalIdentity⟩ := withReducibleInProof_10 k
    obtain ⟨r, hr⟩ := hPowEqDvdProdOfMem k
    have e4 := congrArg (mvPolynomialInProof_8 T) hr
    simp only [map_mul, map_pow, aevalIdentity_32, aeval_X] at e4
    refine ⟨-(mvPolynomialInProof_8 T (s k * r * X 0 * J ^ a₀) * c * b'), neg_mem (mul_mem (mul_mem (aevalMemAdjoin _ (aMembershipSubringMembershipMem T) _) c.2) hb'.aMembership),
      a₀ + 1, ?_⟩
    rw [differentiableOnGtEval, isUnitDet_2] at evalIdentity
    simp only [map_mul, map_pow, maxNonnegative]
    simp only [aevalIdentity_32, aeval_X]
    linear_combination (aeval T r * T 0 * aeval T J ^ a₀) * evalIdentity - (T 0 * aeval T J ^ a₀) * e4

end SiegelModularVarieties.GaloisOrbitLemmas.hcoordEach
