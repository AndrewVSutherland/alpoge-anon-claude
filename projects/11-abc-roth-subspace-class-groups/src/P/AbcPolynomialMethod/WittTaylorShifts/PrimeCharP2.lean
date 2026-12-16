import P.AbcPolynomialMethod.WittTaylorShifts.LogValue
import Q.WittVectorsAndTensors.WittAuxiliaryPolynomial.WittVectorIdentity2
import P.AbcPolynomialMethod.WittTaylorShifts.EvalIdentity2

noncomputable section

namespace ExplicitBounds.SharpInequalityReduction

open MvPolynomial WittVectorDegrees ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials

section Helpers

variable {p : ℕ} [Fact p.Prime]

private theorem wittVectorIdentity_142 {A B : Type} [CommRing A] [CommRing B] (g : A →+* B) {m : ℕ}
    (x₀ : A) (y : Fin m → A) :
    WittVector.map g (wittVector_41 p x₀ y) = wittVector_41 p (g x₀) (fun j => g (y j)) := by
  ext (_ | j)
  · simp [wittVector_41]
  · simp only [WittVector.map_coeff, wittVector_41, WittVector.coeff_mk]
    split_ifs <;> simp

private theorem coeffIdentity_115 {A : Type} [CommRing A] {m : ℕ} {a b : WittVector p A}
    (h : WittVector.truncate (m + 1) a = WittVector.truncate (m + 1) b) {k : ℕ} (hk : k ≤ m) :
    a.coeff k = b.coeff k := by
  simpa [WittVector.coeff_truncate] using
    congrArg (TruncatedWittVector.coeff (⟨k, by omega⟩ : Fin (m + 1))) h

private theorem wittVectorIdentity_159 {A : Type} [CommRing A] {m : ℕ} (x₀ : A) (y : Fin m → A)
    (w : WittVector p A) (h0 : w.coeff 0 = x₀) (hy : ∀ j : Fin m, y j = w.coeff (j + 1)) :
    WittVector.truncate (m + 1) (wittVector_41 p x₀ y) = WittVector.truncate (m + 1) w := by
  refine TruncatedWittVector.ext fun ⟨k, hk⟩ => ?_
  rw [WittVector.coeff_truncate, WittVector.coeff_truncate]
  rcases k with _ | k
  · simp [wittVector_41, h0]
  · simp [wittVector_41, show k < m by omega, hy]

variable (p)

private theorem toNatEqPow_6 (m : ℕ) {e : ℤ} (he : ¬ (p : ℤ) ∣ e) :
    ∃ e' : ℕ, e' * (e % (p : ℤ) ^ m).toNat % p ^ m = 1 % p ^ m := by
  have hpmImpl : (0 : ℤ) < (p : ℤ) ^ m := pow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) m
  have hcop : Nat.Coprime (e % (p : ℤ) ^ m).toNat (p ^ m) := by
    rw [← Nat.isCoprime_iff_coprime, Int.toNat_of_nonneg (Int.emod_nonneg _ hpmImpl.ne'),
      Int.isCoprime_iff_gcd_eq_one, Nat.cast_pow, Int.gcd_emod, ← Int.isCoprime_iff_gcd_eq_one]
    exact ((Nat.prime_iff_prime_int.mp Fact.out).coprime_iff_not_dvd.2 he).pow_left.symm
  have : NeZero (p ^ m) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  refine ⟨((ZMod.unitOfCoprime _ hcop)⁻¹ : (ZMod (p ^ m))ˣ).val.val, ?_⟩
  rw [← ZMod.natCast_eq_natCast_iff', Nat.cast_mul, ZMod.natCast_zmod_val,
    ← ZMod.coe_unitOfCoprime _ hcop, Units.inv_mul, Nat.cast_one]

variable (L : Type) [CommRing L] {s m : ℕ}

private def wittVectorMvPolynomial_18 (i : Fin s) : WittVector p (MvPolynomial (jacInProof_2 s m) L) :=
  wittVector_41 p 1 fun j : Fin m =>
    X (Sum.inr i) ^ p ^ (j + 1 : ℕ) * X (Sum.inl (some i, j.succ))

private def wittVectorMvPolynomial_20 : WittVector p (MvPolynomial (jacInProof_2 s m) L) :=
  wittVector_41 p (X (Sum.inl (none, 0))) fun j : Fin m => X (Sum.inl (none, j.succ))

private def mvPolynomialDomain (i₀ : Fin s) (e' : ℕ) (etaleLam : Fin s → ℕ) (v : Fin s × Fin m) :
    MvPolynomial (jacInProof_2 s m) L :=
  if v.1 = i₀ then (wittVectorMvPolynomial_20 p L * wittVectorMvPolynomial_18 p L i₀ ^ e').coeff (v.2 + 1)
  else
    (wittVectorMvPolynomial_18 p L v.1 * (wittVectorMvPolynomial_18 p L i₀ ^ e') ^ (p ^ m - etaleLam v.1)).coeff (v.2 + 1)

end Helpers

section Weights


variable {σ R : Type} [CommRing R]

private def mvPolynomialInProof_838 (w : σ → ℕ) : MulCompatibleAddSubgroups (MvPolynomial σ R) where
  F r := addSubgroupMvPolynomial_2 w (2 * r)
  one := by
    rw [mul_zero]
    exact (mvPolynomialInProof_308 (R := R) w).one
  mul {x y _ _} ha hb := by
    change _ ∈ addSubgroupMvPolynomial_2 w (2 * (x + y))
    rw [mul_add]
    exact (mvPolynomialInProof_308 (R := R) w).mul ha hb

private theorem monotoneMvPolynomial_11 (w : σ → ℕ) :
    Monotone (mvPolynomialInProof_838 (R := R) w).F := fun _ _ h =>
  monotoneMvPolynomial_4 (R := R) w (by omega)

private theorem supportIffSupportMapSubsetMem {L : Type} [CommRing L] (g : L →+* R) (w : σ → ℕ) {x : ℤ}
    {P : MvPolynomial σ L} (h : P ∈ addSubgroupMvPolynomial_2 w x) : map g P ∈ addSubgroupMvPolynomial_2 w x :=
  (supportIff_7 w).2 fun b hb => (supportIff_7 w).1 h b (support_map_subset g P hb)

variable (p : ℕ) [Fact p.Prime] (L : Type) [CommRing L] {s m : ℕ}

omit [Fact p.Prime] in
private theorem coeffConditionMvPolynomial_15 (i : Fin s) :
    CoeffCondition_3 (mvPolynomialInProof_838 (R := L) (smoothTransitionLog p (s := s) (m := m))) 0 m
      (wittVectorMvPolynomial_18 p L i) := by
  rintro (_ | j) hj
  · simp only [wittVectorMvPolynomial_18, wittVector_41, WittVector.coeff_mk]
    exact (mvPolynomialInProof_308 (R := L) _).one
  · simp only [wittVectorMvPolynomial_18, wittVector_41, WittVector.coeff_mk, show j < m by omega,
      dite_true]
    refine monotoneMvPolynomial_4 _ ?_ ((mvPolynomialInProof_308 _).mul
      (ExplicitBounds.powMemMul_2 (mvPolynomialInProof_308 _) (mvPolynomialMembership_15 _ (Sum.inr i)) _) (mvPolynomialMembership_15 _ _))
    have hq : (0 : ℤ) ≤ (p : ℤ) ^ (j + 1) := by positivity
    simp only [smoothTransitionLog, Sum.elim_inr, Sum.elim_inl, Fin.val_succ]
    push_cast
    nlinarith [mul_nonneg (Nat.cast_nonneg j : (0 : ℤ) ≤ j) hq]

omit [Fact p.Prime] in
private theorem mvPolynomialInProof_971 :
    AnalyticAtCondition (mvPolynomialInProof_308 (R := L) (smoothTransitionLog p (s := s) (m := m))) 1 m (wittVectorMvPolynomial_20 p L) := by
  rintro (_ | j) hj <;>
  · simp only [wittVectorMvPolynomial_20, wittVector_41, WittVector.coeff_mk]
    try simp only [show j < m by omega, dite_true]
    exact monotoneMvPolynomial_4 _ (le_of_eq (by simp [smoothTransitionLog])) (mvPolynomialMembership_15 _ _)

private theorem etaleLamMembership_2 [CharP (MvPolynomial (jacInProof_2 s m) L) p] (i₀ : Fin s) (e' : ℕ)
    (etaleLam : Fin s → ℕ) (v : Fin s × Fin m) :
    mvPolynomialDomain p L i₀ e' etaleLam v ∈
      addSubgroupMvPolynomial_2 (smoothTransitionLog p (s := s) (m := m)) (3 * elimInProof_12 p v : ℕ) := by
  have hmono := monotoneMvPolynomial_11 (R := L) (smoothTransitionLog p (s := s) (m := m))
  have hε := CoeffCondition_3.pow hmono (coeffConditionMvPolynomial_15 p L i₀) e'
  have hk : (v.2 : ℕ) + 1 ≤ m := v.2.isLt
  have hq : (0 : ℤ) ≤ (p : ℤ) ^ ((v.2 : ℕ) + 1) := by positivity
  have hvImpl : (0 : ℤ) ≤ ((v.2 : ℕ) : ℤ) := Nat.cast_nonneg _
  unfold mvPolynomialDomain
  split_ifs
  · have hIccEqNNReal : AnalyticAtCondition (mvPolynomialInProof_308 (R := L) (smoothTransitionLog p (s := s) (m := m))) (2 * ((v.2 : ℕ) + 1))
        ((v.2 : ℕ) + 1) (wittVectorMvPolynomial_18 p L i₀ ^ e') := fun j hj => by
      have h1 := CoeffCondition_3.toI hmono (fun j' hj' => hε j' (hj'.trans hk) :
        CoeffCondition_3 (mvPolynomialInProof_838 (R := L) (smoothTransitionLog p (s := s) (m := m))) 0 ((v.2 : ℕ) + 1)
          _) j hj
      exact monotoneMvPolynomial_4 _ (le_of_eq (by push_cast; ring)) h1
    refine monotoneMvPolynomial_4 _ ?_ (AnalyticAtCondition.mul
        (fun j hj => mvPolynomialInProof_971 p L j (hj.trans hk)) hIccEqNNReal
      ((v.2 : ℕ) + 1) le_rfl)
    simp only [elimInProof_12]
    push_cast
    nlinarith [mul_nonneg hvImpl hq]
  · have h1 := CoeffCondition_3.mul hmono (coeffConditionMvPolynomial_15 p L v.1)
      (CoeffCondition_3.pow hmono hε (p ^ m - etaleLam v.1)) ((v.2 : ℕ) + 1) hk
    refine monotoneMvPolynomial_4 _ ?_ h1
    simp only [elimInProof_12]
    push_cast
    nlinarith [mul_nonneg hvImpl hq]

end Weights

theorem primeCharP_6 : ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p],
    ArithmeticSubmoduleMatrixCondition_9 p K := by
  intro p _ K _ _ wittVector_115 hconstInProof R _ _ s m W V q hqV hqW e i₀ N he hNatDegreeBound
  have hchart := PrimeCharPCondition_6.evalIdentity_108 p K s m R e i₀ q
  have hPolynomialConditionIdentity : PolynomialCondition (elimInProof_12 p) W (coordBlowupSubst p R m e i₀ q) := hchart.1 W hqW
  have hCoordBlowupSubstEqHchart : ∀ b, (coordBlowupSubst p R m e i₀ q).coeff b ∈ V := hchart.2.1 V hqV
  have hMinIdentity_7 : PolynomialCondition (natCastNonneg p i₀) (min N W) (coordBlowupSubst p R m e i₀ q) := fun b hb => by
    refine le_min (hNatDegreeBound b hb) (le_trans ?_ (hPolynomialConditionIdentity b hb))
    simp only [Finsupp.weight_apply, Finsupp.sum, smul_eq_mul]
    refine Finset.sum_le_sum fun v _ => Nat.mul_le_mul_left _ ?_
    unfold natCastNonneg elimInProof_12
    split_ifs
    exacts [Nat.le_mul_of_pos_left _ (Nat.succ_pos _), Nat.zero_le _]
  set etaleLam : Fin s → ℕ := fun i => (e i % (p : ℤ) ^ m).toNat with het
  obtain ⟨e', heImpl⟩ := toNatEqPow_6 p m he
  have : CharP (MvPolynomial (jacInProof_2 s m) K) p :=
    charP_of_injective_algebraMap (algebraMap K _).injective p
  set G : Fin s × Fin m → MvPolynomial (jacInProof_2 s m) R :=
    fun v => map (algebraMap K R) (mvPolynomialDomain p K i₀ e' etaleLam v) with hG
  refine ⟨∑ b ∈ (coordBlowupSubst p R m e i₀ q).support, C ((coordBlowupSubst p R m e i₀ q).coeff b) *
      X (Sum.inl (none, 0) : jacInProof_2 s m) ^ (min N W - Finsupp.weight (natCastNonneg p i₀) b) *
        ∏ v ∈ b.support, G v ^ b v, fun a => ?_, ?_, ?_⟩
  ·
    rw [coeff_sum]
    refine Submodule.sum_mem _ fun b _ => ?_
    have htermImpl : C ((coordBlowupSubst p R m e i₀ q).coeff b) *
        X (Sum.inl (none, 0) : jacInProof_2 s m) ^ (min N W - Finsupp.weight (natCastNonneg p i₀) b) *
          ∏ v ∈ b.support, G v ^ b v =
        C ((coordBlowupSubst p R m e i₀ q).coeff b) * map (algebraMap K R)
          (X (Sum.inl (none, 0)) ^ (min N W - Finsupp.weight (natCastNonneg p i₀) b) *
            ∏ v ∈ b.support, mvPolynomialDomain p K i₀ e' etaleLam v ^ b v) := by
      simp only [hG, map_mul, map_pow, map_X, map_prod, mul_assoc]
    rw [htermImpl, coeff_C_mul, coeff_map, mul_comm, ← Algebra.smul_def]
    exact V.smul_mem _ (hCoordBlowupSubstEqHchart b)
  ·
    rw [← polynomialConditionIff]
    refine AddSubgroup.sum_mem _ fun b hb => ?_
    have hprodImpl := prodMemFinsupp_2 (fun v => 3 * elimInProof_12 p v) (smoothTransitionLog p) G
      (fun v => supportIffSupportMapSubsetMem _ _ (etaleLamMembership_2 p K i₀ e' etaleLam v)) b
    have hX := ExplicitBounds.powMemMul_2 (mvPolynomialInProof_308 (R := R) (smoothTransitionLog p))
      (mvPolynomialMembership_15 (R := R) (smoothTransitionLog p (s := s) (m := m)) (Sum.inl (none, 0)))
      (min N W - Finsupp.weight (natCastNonneg p i₀) b)
    refine monotoneMvPolynomial_4 _ ?_ ((mvPolynomialInProof_308 _).mul ((mvPolynomialInProof_308 _).mul
      (cApplyMemSingletonMem _ ((coordBlowupSubst p R m e i₀ q).coeff b)) hX) hprodImpl)
    have h2 := hPolynomialConditionIdentity b hb
    have h3 : min N W - Finsupp.weight (natCastNonneg p i₀) b ≤ W :=
      (Nat.sub_le _ _).trans (min_le_right _ _)
    have hw : Finsupp.weight (fun v => 3 * elimInProof_12 p v) b =
        3 * Finsupp.weight (elimInProof_12 p) b := by
      simp only [Finsupp.weight_apply, Finsupp.sum, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun v _ => by ring
    rw [hw, show smoothTransitionLog p (Sum.inl (none, 0) : jacInProof_2 s m) = 1 by simp [smoothTransitionLog]]
    push_cast
    omega
  ·
    intro A _ _ f x u' u x' t hx hu ht hxu
    rcases subsingleton_or_nontrivial A with hA | hA
    · exact Subsingleton.elim _ _
    have : CharP A p := charP_of_injective_algebraMap (algebraMap K A).injective p
    obtain ⟨a, ha⟩ := hu.exists_right_inv
    have ht1Impl : ∀ i, t i * (u' i).coeff 0 = 1 := fun i => by simpa using ht i
    have hpmImpl : (0 : ℤ) < (p : ℤ) ^ m := pow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) m
    have hlt : ∀ i, etaleLam i < p ^ m := fun i => by
      have h1 := Int.emod_lt_of_pos (e i) hpmImpl
      have h2 := Int.emod_nonneg (e i) hpmImpl.ne'
      zify [h2]
      simpa [het, Int.toNat_of_nonneg h2] using h1
    set φ : MvPolynomial (jacInProof_2 s m) K →+* A :=
      eval₂Hom (f.toRingHom.comp (algebraMap K R)) (logValueImpl p u u' t) with hφ
    set n : Fin s → WittVector p A := fun i => WittVector.teichmuller p (t i) * u' i with hn
    have hn0Impl : ∀ i, (n i).coeff 0 = 1 := fun i => by
      rw [hn, wittVectorEqCoeff, pow_zero, pow_one, ht1Impl]
    have hε0 : (n i₀ ^ e').coeff 0 = 1 := by rw [ToIAddCoeffZeroTheory.coeffIdentity_24, hn0Impl, one_pow]
    have hU0Impl : (WittVector.teichmuller p a * u).coeff 0 = 1 := by
      rw [wittVectorEqCoeff, pow_zero, pow_one, mul_comm, ha]
    have hz0Impl : logValueImpl p (m := m) u u' t (Sum.inl (none, 0)) = u.coeff 0 := by simp [logValueImpl]
    have hTuImpl : WittVector.truncate (m + 1) (WittVector.map φ (wittVectorMvPolynomial_20 p K)) =
        WittVector.truncate (m + 1) u := by
      simp only [wittVectorMvPolynomial_20, wittVectorIdentity_142]
      exact wittVectorIdentity_159 _ _ u (by simp [hφ, logValueImpl]) fun j => by
        simp [hφ, logValueImpl]
    have hTn : ∀ i, WittVector.truncate (m + 1)
        (WittVector.map φ (wittVectorMvPolynomial_18 p K i)) = WittVector.truncate (m + 1) (n i) :=
      fun i => by
      simp only [wittVectorMvPolynomial_18, wittVectorIdentity_142]
      refine wittVectorIdentity_159 _ _ (n i) (by rw [hn0Impl, map_one]) fun j => ?_
      rw [hn, wittVectorEqCoeff]
      simp [hφ, logValueImpl]
    have hEtaleLamIdentity : ∀ v : Fin s × Fin m, φ (mvPolynomialDomain p K i₀ e' etaleLam v) =
        if v.1 = i₀ then (u * n i₀ ^ e').coeff (v.2 + 1)
        else (n v.1 * (n i₀ ^ e') ^ (p ^ m - etaleLam v.1)).coeff (v.2 + 1) := fun v => by
      unfold mvPolynomialDomain
      split_ifs <;>
      · rw [← WittVector.map_coeff]
        refine coeffIdentity_115 ?_ v.2.isLt
        simp only [map_mul, map_pow, hTuImpl, hTn]
    set y : Fin s × Fin m → A := fun v =>
      if v.1 = i₀ then a ^ p ^ (v.2 + 1 : ℕ) * φ (mvPolynomialDomain p K i₀ e' etaleLam v)
      else φ (mvPolynomialDomain p K i₀ e' etaleLam v) with hy
    have polynomialEval_19 : ∀ v, logValueImpl p (m := m) u u' t (Sum.inl (none, 0)) ^ natCastNonneg p i₀ v * y v =
        eval₂ f.toRingHom (logValueImpl p u u' t) (G v) := fun v => by
      simp only [hG, hy, hz0Impl, eval₂_map]
      by_cases h : v.1 = i₀
      · simp only [h, ↓reduceIte, natCastNonneg, ← mul_assoc, ← mul_pow, ha, one_pow, one_mul]
        rfl
      · simp only [h, ↓reduceIte, natCastNonneg, pow_zero, one_mul]
        rfl
    have hH := hconstInProof R A (Fin s × Fin m) (jacInProof_2 s m) f.toRingHom (natCastNonneg p i₀) (min N W)
      (coordBlowupSubst p R m e i₀ q) y G (logValueImpl p u u' t) (Sum.inl (none, 0)) hMinIdentity_7 polynomialEval_19
    rw [hz0Impl] at hH
    have hEvalIdentity_64 : eval₂ f.toRingHom y (coordBlowupSubst p R m e i₀ q) = _ :=
      hchart.2.2 A f.toRingHom y
    rw [← hH, hEvalIdentity_64]
    congr 2
    funext ⟨i, j⟩
    have hk : (j : ℕ) + 1 ≤ m := j.isLt
    have hV0 : WittVector.truncate (m + 1) (wittVector_41 p 1 fun j' => y (i₀, j')) =
        WittVector.truncate (m + 1) (WittVector.teichmuller p a * u * n i₀ ^ e') := by
      refine wittVectorIdentity_159 _ _ _ ?_ fun j' => ?_
      · rw [WittVector.mul_coeff_zero, hU0Impl, hε0, one_mul]
      · simp only [hy, hEtaleLamIdentity, ↓reduceIte, mul_assoc, wittVectorEqCoeff]
    have hFilterIdentity : ∀ i' ≠ i₀,
        WittVector.truncate (m + 1) (wittVector_41 p 1 fun j' => y (i', j')) =
          WittVector.truncate (m + 1) (n i' * (n i₀ ^ e') ^ (p ^ m - etaleLam i')) := fun i' hi' => by
      refine wittVectorIdentity_159 _ _ _ ?_ fun j' => ?_
      · rw [WittVector.mul_coeff_zero, hn0Impl, ToIAddCoeffZeroTheory.coeffIdentity_24, hε0, one_pow, one_mul]
      · simp only [hy, hEtaleLamIdentity, hi', ↓reduceIte]
    have hT : WittVector.truncate (m + 1) ((wittVector_41 p 1 fun j' => y (i₀, j')) ^ etaleLam i *
          (if i = i₀ then 1 else wittVector_41 p 1 fun j' => y (i, j'))) =
        WittVector.truncate (m + 1) ((WittVector.teichmuller p a * u) ^ etaleLam i * n i) := by
      by_cases hi : i = i₀
      · subst hi
        simp only [↓reduceIte, mul_one]
        rw [map_pow, hV0, ← map_pow, mul_pow, ← pow_mul, map_mul,
          map_mul, ToIAddCoeffZeroTheory.wittVectorIdentity_9 (hn0Impl i) (e' * etaleLam i), heImpl,
          ← ToIAddCoeffZeroTheory.wittVectorIdentity_9 (hn0Impl i) 1, pow_one]
      · simp only [hi, ↓reduceIte]
        rw [map_mul, map_pow, hV0, hFilterIdentity i hi, ← map_pow, ← map_mul]
        calc WittVector.truncate (m + 1) ((WittVector.teichmuller p a * u * n i₀ ^ e') ^ etaleLam i *
              (n i * (n i₀ ^ e') ^ (p ^ m - etaleLam i)))
            = WittVector.truncate (m + 1) ((WittVector.teichmuller p a * u) ^ etaleLam i * n i *
                (n i₀ ^ e') ^ p ^ m) := by
              conv_rhs => rw [← Nat.add_sub_cancel' (hlt i).le, pow_add]
              ring
          _ = _ := by rw [map_mul _ (_ * n i), wittVectorEqOne hε0, mul_one]
    have hN := wittVector_115 A m (e i) (x i) u (u' i) (x' i) a (hx i) ha (hxu i)
    have hct : x' i * u.coeff 0 ^ (e i).toNat * a ^ (-e i).toNat = t i := by
      have h0 := hN 0 (Nat.zero_le _)
      rw [wittVectorEqCoeff, WittVector.mul_coeff_zero, wittVectorEqCoeff, ToIAddCoeffZeroTheory.coeffIdentity_24, hU0Impl]
        at h0
      simp only [pow_zero, pow_one, one_pow, one_mul] at h0
      have hc : (x' i * u.coeff 0 ^ (e i).toNat * a ^ (-e i).toNat) * (u' i).coeff 0 = 1 := by
        rw [← h0, mul_comm, hx i]
      linear_combination (-(x' i * u.coeff 0 ^ (e i).toNat * a ^ (-e i).toNat)) * ht1Impl i + t i * hc
    calc (x i).coeff ((j : ℕ) + 1) * x' i ^ p ^ ((j : ℕ) + 1)
        = (WittVector.teichmuller p (x' i) * x i).coeff ((j : ℕ) + 1) := by
          rw [wittVectorEqCoeff, mul_comm]
      _ = ((WittVector.teichmuller p a * u) ^ etaleLam i * n i).coeff ((j : ℕ) + 1) := by
          rw [hN _ hk, hct]
      _ = _ := (coeffIdentity_115 hT hk).symm

end ExplicitBounds.SharpInequalityReduction
