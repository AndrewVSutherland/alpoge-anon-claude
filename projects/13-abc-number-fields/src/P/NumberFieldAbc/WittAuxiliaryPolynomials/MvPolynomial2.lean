import P.NumberFieldAbc.WittAuxiliaryPolynomials.FinsuppSingle
import P.NumberFieldAbc.WittAuxiliaryPolynomials.CoordBlowupSubst
import Q.WittVectorsAndTensors.WittAuxiliaryPolynomial.WittVectorIdentity2

section

noncomputable section
namespace Arithmetic.WittVectorMethod.BlowupSubstitution.SubmoduleCoeffCondition_2
open MvPolynomial WittVectorDegrees Arithmetic.WittVectorMethod.CharPAuxiliary Arithmetic.WittVectorMethod.CharPAuxiliary.WeightSubsingletonOrNontrivialTheory

section Universal

variable (p : ℕ) [Fact p.Prime] (L : Type) [CommRing L] {s m : ℕ}

def wittVectorMvPolynomial_13 (i : Fin s) : WittVector p (MvPolynomial (jacInProof s m) L) :=
  inlIdentity p 1 fun j : Fin m => X (Sum.inr i) ^ p ^ ((j : ℕ) + 1) * X (Sum.inl (some i, j.succ))

def wittVectorMvPolynomial_12 : WittVector p (MvPolynomial (jacInProof s m) L) :=
  inlIdentity p (X (Sum.inl (none, 0))) fun j : Fin m => X (Sum.inl (none, j.succ))

def mvPolynomialWittVector_6 (i₀ : Fin s) (e' : ℕ) (etaleLam : Fin s → ℕ) (v : Fin s × Fin m) :
    MvPolynomial (jacInProof s m) L :=
  if v.1 = i₀ then (wittVectorMvPolynomial_12 p L * wittVectorMvPolynomial_13 p L i₀ ^ e').coeff ((v.2 : ℕ) + 1)
  else (wittVectorMvPolynomial_13 p L v.1 * (wittVectorMvPolynomial_13 p L i₀ ^ e') ^ (p ^ m - etaleLam v.1)).coeff ((v.2 : ℕ) + 1)

end Universal

section Weights

variable {σ R : Type} [CommRing R]

def mvPolynomialInProof_502 (w : σ → ℕ) : MulCompatibleAddSubgroups (MvPolynomial σ R) where
  F r := addSubgroupMvPolynomial w (2 * r)
  one := by
    show (1 : MvPolynomial σ R) ∈ addSubgroupMvPolynomial w (2 * 0)
    rw [mul_zero]
    exact (mvPolynomialInProof_97 (R := R) w).one
  mul := by
    intro x y a b ha hb
    show a * b ∈ addSubgroupMvPolynomial w (2 * (x + y))
    rw [mul_add]
    exact (mvPolynomialInProof_97 (R := R) w).mul ha hb

theorem pMemMvPolynomial_2 (w : σ → ℕ) {r : ℤ} {P : MvPolynomial σ R} :
    P ∈ (mvPolynomialInProof_502 (R := R) w).F r ↔ P ∈ addSubgroupMvPolynomial w (2 * r) := Iff.rfl

theorem monotoneMvPolynomial_7 (w : σ → ℕ) : Monotone (mvPolynomialInProof_502 (R := R) w).F := fun _ _ h =>
  monotoneMvPolynomial_3 (R := R) w (by omega)

variable (p : ℕ) [Fact p.Prime] (L : Type) [CommRing L] {s m : ℕ}

theorem mvPolynomialInProof_656 (i : Fin s) :
    CoeffCondition_3 (mvPolynomialInProof_502 (R := L) (smoothTransitionLog p (s := s) (m := m))) 0 m (wittVectorMvPolynomial_13 p L i) := by
  intro j hj
  rw [pMemMvPolynomial_2]
  rcases j with _ | j
  · simp only [wittVectorMvPolynomial_13, inlIdentity, WittVector.coeff_mk, Nat.cast_zero, zero_add, pow_zero, mul_one,
        mul_zero]
    exact (mvPolynomialInProof_97 (R := L) _).one
  · simp only [wittVectorMvPolynomial_13, inlIdentity, WittVector.coeff_mk]
    rw [dif_pos (show j < m by omega)]
    refine monotoneMvPolynomial_3 _ ?_ ((mvPolynomialInProof_97 _).mul
      (powMemMul_2 (mvPolynomialInProof_97 _) (mvPolynomialMembership_12 _ (Sum.inr i)) _) (mvPolynomialMembership_12 _ _))
    have hq : (0 : ℤ) ≤ (p : ℤ) ^ (j + 1) := by positivity
    simp only [smoothTransitionLog, Sum.elim_inr, Sum.elim_inl, Fin.val_succ]
    push_cast
    nlinarith [mul_nonneg (Nat.cast_nonneg j : (0 : ℤ) ≤ j) hq]

theorem mvPolynomialInProof_629 : AnalyticAtCondition (mvPolynomialInProof_97 (R := L) (smoothTransitionLog p (s := s) (m := m))) 1 m (wittVectorMvPolynomial_12 p L) := by
  intro j hj
  rcases j with _ | j
  · simp only [wittVectorMvPolynomial_12, inlIdentity, WittVector.coeff_mk]
    refine monotoneMvPolynomial_3 _ (le_of_eq ?_) (mvPolynomialMembership_12 _ _)
    simp [smoothTransitionLog]
  · simp only [wittVectorMvPolynomial_12, inlIdentity, WittVector.coeff_mk]
    rw [dif_pos (show j < m by omega)]
    refine monotoneMvPolynomial_3 _ (le_of_eq ?_) (mvPolynomialMembership_12 _ _)
    simp [smoothTransitionLog]

theorem etaleLamMembership [CharP (MvPolynomial (jacInProof s m) L) p] (i₀ : Fin s) (e' : ℕ) (etaleLam : Fin s → ℕ)
    (v : Fin s × Fin m) :
    mvPolynomialWittVector_6 p L i₀ e' etaleLam v ∈ addSubgroupMvPolynomial (smoothTransitionLog p (s := s) (m := m)) ((3 * analyticAtMatrix p v : ℕ) : ℤ) := by
  have hm2Impl := monotoneMvPolynomial_7 (R := L) (smoothTransitionLog p (s := s) (m := m))
  have hε : CoeffCondition_3 (mvPolynomialInProof_502 (R := L) (smoothTransitionLog p (s := s) (m := m))) 0 m (wittVectorMvPolynomial_13 p L i₀ ^ e') :=
    CoeffCondition_3.pow hm2Impl (mvPolynomialInProof_656 p L i₀) e'
  have hk : (v.2 : ℕ) + 1 ≤ m := v.2.isLt
  have hq : (0 : ℤ) ≤ (p : ℤ) ^ ((v.2 : ℕ) + 1) := by positivity
  have hvImpl : (0 : ℤ) ≤ ((v.2 : ℕ) : ℤ) := Nat.cast_nonneg _
  unfold mvPolynomialWittVector_6
  split_ifs with h
  · have hIccEqNNReal : AnalyticAtCondition (mvPolynomialInProof_97 (R := L) (smoothTransitionLog p (s := s) (m := m)))
        ((2 * ((v.2 : ℕ) + 1) : ℕ) : ℤ)
        ((v.2 : ℕ) + 1) (wittVectorMvPolynomial_13 p L i₀ ^ e') := by
      intro j hj
      have h1 := CoeffCondition_3.toI hm2Impl (fun j' hj' => hε j' (hj'.trans hk) :
        CoeffCondition_3 (mvPolynomialInProof_502 (R := L) (smoothTransitionLog p (s := s) (m := m))) 0 ((v.2 : ℕ) + 1) _) j hj
      rw [pMemMvPolynomial_2] at h1
      refine monotoneMvPolynomial_3 _ (le_of_eq ?_) h1
      push_cast
      ring
    have hu : AnalyticAtCondition (mvPolynomialInProof_97 (R := L) (smoothTransitionLog p (s := s) (m := m))) 1 ((v.2 : ℕ) + 1)
        (wittVectorMvPolynomial_12 p L) :=
      fun j hj => mvPolynomialInProof_629 p L j (hj.trans hk)
    refine monotoneMvPolynomial_3 _ ?_ (AnalyticAtCondition.mul hu hIccEqNNReal ((v.2 : ℕ) + 1) le_rfl)
    simp only [analyticAtMatrix]
    push_cast
    nlinarith [mul_nonneg hvImpl hq]
  · have h1 := CoeffCondition_3.mul hm2Impl (mvPolynomialInProof_656 p L v.1) (CoeffCondition_3.pow hm2Impl hε (p ^ m - etaleLam v.1))
        ((v.2 : ℕ) + 1) hk
    rw [pMemMvPolynomial_2] at h1
    refine monotoneMvPolynomial_3 _ ?_ h1
    simp only [analyticAtMatrix]
    push_cast
    nlinarith [mul_nonneg hvImpl hq]

end Weights

section Lemmas

variable (p : ℕ) [Fact p.Prime]

theorem toNatEqPow (m : ℕ) (e : ℤ) (he : ¬ (p : ℤ) ∣ e) :
    ∃ e' : ℕ, e' * (e % (p : ℤ) ^ m).toNat % p ^ m = 1 % p ^ m := by
  have hp := (Fact.out : p.Prime)
  have hpmImpl : (0 : ℤ) < (p : ℤ) ^ m := pow_pos (by exact_mod_cast hp.pos) m
  have het : (((e % (p : ℤ) ^ m).toNat : ℕ) : ℤ) = e % (p : ℤ) ^ m :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ hpmImpl.ne')
  have hcop : Nat.Coprime (e % (p : ℤ) ^ m).toNat (p ^ m) := by
    rcases m with _ | m
    · simp
    · apply Nat.Coprime.pow_right
      rw [Nat.coprime_comm, hp.coprime_iff_not_dvd]
      intro h
      apply he
      have h1 : (p : ℤ) ∣ e % (p : ℤ) ^ (m + 1) := by rw [← het]; exact_mod_cast h
      have h2 : (p : ℤ) ∣ (p : ℤ) ^ (m + 1) := dvd_pow_self _ (Nat.succ_ne_zero m)
      have h3 : e = e % (p : ℤ) ^ (m + 1) + (p : ℤ) ^ (m + 1) * (e / (p : ℤ) ^ (m + 1)) := by
        rw [Int.emod_def]; ring
      rw [h3]
      exact dvd_add h1 (dvd_mul_of_dvd_left h2 _)
  haveI : NeZero (p ^ m) := ⟨pow_ne_zero _ hp.ne_zero⟩
  refine ⟨((ZMod.unitOfCoprime _ hcop)⁻¹ : (ZMod (p ^ m))ˣ).val.val, ?_⟩
  rw [← ZMod.natCast_eq_natCast_iff']
  push_cast
  rw [ZMod.natCast_zmod_val, ← ZMod.coe_unitOfCoprime _ hcop, Units.inv_mul]

theorem finsuppBound_14 {s m : ℕ} (i₀ : Fin s) (b : Fin s × Fin m →₀ ℕ) :
    Finsupp.weight (mvPolynomialWittVector_3 p i₀) b ≤ Finsupp.weight (analyticAtMatrix p) b := by
  simp only [Finsupp.weight_apply, Finsupp.sum, smul_eq_mul]
  refine Finset.sum_le_sum fun v _ => Nat.mul_le_mul_left _ ?_
  unfold mvPolynomialWittVector_3 analyticAtMatrix
  split_ifs
  · exact Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  · exact Nat.zero_le _

theorem finsuppIdentity_65 {s m : ℕ} (b : Fin s × Fin m →₀ ℕ) :
    Finsupp.weight (fun v => 3 * analyticAtMatrix p v) b = 3 * Finsupp.weight (analyticAtMatrix p) b := by
  simp only [Finsupp.weight_apply, Finsupp.sum, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun v _ => by ring

theorem supportIffSupportMapSubsetMem {σ L R : Type} [CommRing L] [CommRing R] (g : L →+* R) (w : σ → ℕ) {x : ℤ}
    {P : MvPolynomial σ L} (h : P ∈ addSubgroupMvPolynomial w x) : map g P ∈ addSubgroupMvPolynomial w x :=
  (supportIff_4 w).2 fun b hb => (supportIff_4 w).1 h b (support_map_subset g P hb)

theorem coeffIdentity_178 {A : Type} [CommRing A] {m : ℕ} {a b : WittVector p A}
    (h : WittVector.truncate (m + 1) a = WittVector.truncate (m + 1) b) {k : ℕ} (hk : k ≤ m) :
    a.coeff k = b.coeff k := by
  have := congrArg (fun c => TruncatedWittVector.coeff (⟨k, by omega⟩ : Fin (m + 1)) c) h
  simpa [WittVector.coeff_truncate] using this

theorem wittVectorIdentity_99 {A : Type} [CommRing A] {m : ℕ} (x₀ : A) (y : Fin m → A) (w : WittVector p A)
    (h0 : w.coeff 0 = x₀) (hy : ∀ j : Fin m, y j = w.coeff ((j : ℕ) + 1)) :
    WittVector.truncate (m + 1) (inlIdentity p x₀ y) = WittVector.truncate (m + 1) w := by
  refine TruncatedWittVector.ext fun k => ?_
  rw [WittVector.coeff_truncate, WittVector.coeff_truncate]
  rcases k with ⟨_ | k, hk⟩
  · simp [inlIdentity, h0]
  · simp only [inlIdentity, WittVector.coeff_mk]
    rw [dif_pos (show k < m by omega), hy]

end Lemmas

end Arithmetic.WittVectorMethod.BlowupSubstitution.SubmoduleCoeffCondition_2

open MvPolynomial WittVectorDegrees Arithmetic.WittVectorMethod.CharPAuxiliary Arithmetic.WittVectorMethod.CharPAuxiliary.WeightSubsingletonOrNontrivialTheory Arithmetic.WittVectorMethod.BlowupSubstitution.SubmoduleCoeffCondition_2 in
theorem Arithmetic.WittVectorMethod.BlowupSubstitution.primeCharP_6 : ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p],
    Arithmetic.WittVectorMethod.BlowupSubstitution.ArithmeticSubmoduleMatrixCondition_9 p K := by
  intro p _ K _ _
  unfold Arithmetic.WittVectorMethod.BlowupSubstitution.ArithmeticSubmoduleMatrixCondition_9 Arithmetic.WittVectorMethod.BlowupSubstitution.SubmoduleCoeffCondition_2 Arithmetic.WittVectorMethod.BlowupSubstitution.SubalgebraEndMvPolynomialCondition
  intro wittVector_115 hconstInProof R _ _ s m W V q hqV hqW e i₀ N he hNatDegreeBound
  obtain ⟨hc1, hc2Impl, hc3⟩ := Arithmetic.WittVectorMethod.CharPAuxiliary.coordBlowupSubst p K s m R e i₀ q
  have hPolynomialConditionIdentity : PolynomialCondition (analyticAtMatrix p) W (aevalInlIdentity p R m e i₀ q) := hc1 W hqW
  have hMinIdentity_7 : PolynomialCondition (mvPolynomialWittVector_3 p i₀) (min N W) (aevalInlIdentity p R m e i₀ q) := fun b hb =>
    le_min (hNatDegreeBound b hb) ((finsuppBound_14 p i₀ b).trans (hPolynomialConditionIdentity b hb))
  obtain ⟨etaleLam, het⟩ : ∃ etaleLam : Fin s → ℕ, ∀ i, etaleLam i = (e i % (p : ℤ) ^ m).toNat := ⟨_, fun _ => rfl⟩
  obtain ⟨e', heImpl⟩ := toNatEqPow p m (e i₀) he
  rw [← het] at heImpl
  haveI : CharP (MvPolynomial (jacInProof s m) K) p :=
    charP_of_injective_algebraMap (algebraMap K _).injective p
  obtain ⟨G, hG⟩ : ∃ G : Fin s × Fin m → MvPolynomial (jacInProof s m) R,
      ∀ v, G v = map (algebraMap K R) (mvPolynomialWittVector_6 p K i₀ e' etaleLam v) := ⟨_, fun _ => rfl⟩
  refine ⟨∑ b ∈ (aevalInlIdentity p R m e i₀ q).support, C ((aevalInlIdentity p R m e i₀ q).coeff b) *
      X (Sum.inl (none, 0) : jacInProof s m) ^ (min N W - Finsupp.weight (mvPolynomialWittVector_3 p i₀) b) *
        ∏ v ∈ b.support, G v ^ b v, ?_, ?_, ?_⟩
  · intro a
    rw [coeff_sum]
    refine Submodule.sum_mem _ fun b _ => ?_
    have htermImpl : C ((aevalInlIdentity p R m e i₀ q).coeff b) *
        X (Sum.inl (none, 0) : jacInProof s m) ^ (min N W - Finsupp.weight (mvPolynomialWittVector_3 p i₀) b) *
          ∏ v ∈ b.support, G v ^ b v =
        C ((aevalInlIdentity p R m e i₀ q).coeff b) * map (algebraMap K R)
          (X (Sum.inl (none, 0) : jacInProof s m) ^ (min N W - Finsupp.weight (mvPolynomialWittVector_3 p i₀) b) *
            ∏ v ∈ b.support, mvPolynomialWittVector_6 p K i₀ e' etaleLam v ^ b v) := by
      simp only [hG, map_mul, map_pow, map_X, map_prod, mul_assoc]
    rw [htermImpl, coeff_C_mul, coeff_map, mul_comm ((aevalInlIdentity p R m e i₀ q).coeff b), ← Algebra.smul_def]
    exact V.smul_mem _ (hc2Impl V hqV b)
  · rw [← iffSupportIffCastLe]
    refine AddSubgroup.sum_mem _ fun b hb => ?_
    have monicInProof_33 : ∀ v, G v ∈ addSubgroupMvPolynomial (smoothTransitionLog p (s := s) (m := m)) ((3 * analyticAtMatrix p v : ℕ) : ℤ) :=
        fun v => by
      rw [hG]
      exact supportIffSupportMapSubsetMem (algebraMap K R) _ (etaleLamMembership p K i₀ e' etaleLam v)
    have hprodImpl := prodMemFinsupp (fun v => 3 * analyticAtMatrix p v) (smoothTransitionLog p (s := s) (m := m)) G monicInProof_33 b
    have hX := powMemMul_2 (mvPolynomialInProof_97 (R := R) (smoothTransitionLog p (s := s) (m := m)))
      (mvPolynomialMembership_12 (R := R) (smoothTransitionLog p (s := s) (m := m)) (Sum.inl (none, 0)))
      (min N W - Finsupp.weight (mvPolynomialWittVector_3 p i₀) b)
    have h := (mvPolynomialInProof_97 (R := R) _).mul ((mvPolynomialInProof_97 (R := R) _).mul
      (supportIffCApplyMem (smoothTransitionLog p (s := s) (m := m)) ((aevalInlIdentity p R m e i₀ q).coeff b)) hX) hprodImpl
    refine monotoneMvPolynomial_3 _ ?_ h
    have h2 := hPolynomialConditionIdentity b hb
    have h3 : min N W - Finsupp.weight (mvPolynomialWittVector_3 p i₀) b ≤ W := (Nat.sub_le _ _).trans (min_le_right _ _)
    have h4 : smoothTransitionLog p (s := s) (m := m) (Sum.inl (none, 0)) = 1 := by simp [smoothTransitionLog]
    rw [finsuppIdentity_65 p b, h4]
    push_cast
    omega
  · intro A _ _ f x u' u x' t hx hu ht hxu
    rcases subsingleton_or_nontrivial A with hA | hA
    · exact Subsingleton.elim _ _
    haveI : CharP A p := charP_of_injective_algebraMap (algebraMap K A).injective p
    obtain ⟨a, ha⟩ := hu.exists_right_inv
    have ht1Impl : ∀ i, t i * (u' i).coeff 0 = 1 := fun i => by simpa using ht i
    have hpmImpl : (0 : ℤ) < (p : ℤ) ^ m := pow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) m
    have hlt : ∀ i, etaleLam i < p ^ m := fun i => by
      have h1 := Int.emod_lt_of_pos (e i) hpmImpl
      have h2 := Int.emod_nonneg (e i) hpmImpl.ne'
      have h3 : ((etaleLam i : ℕ) : ℤ) < ((p ^ m : ℕ) : ℤ) := by
        rw [het i, Int.toNat_of_nonneg h2]
        push_cast
        exact h1
      exact_mod_cast h3
    obtain ⟨φ, hφ⟩ : ∃ φ : MvPolynomial (jacInProof s m) K →+* A,
        φ = eval₂Hom (f.toRingHom.comp (algebraMap K R)) (elimCoeff p u u' t) := ⟨_, rfl⟩
    obtain ⟨n, hn⟩ : ∃ n : Fin s → WittVector p A,
        ∀ i, n i = WittVector.teichmuller p (t i) * u' i := ⟨_, fun _ => rfl⟩
    have hn0Impl : ∀ i, (n i).coeff 0 = 1 := fun i => by
      rw [hn, wittVectorEqCoeff, pow_zero, pow_one, ht1Impl]
    have hε0 : (n i₀ ^ e').coeff 0 = 1 := by rw [ToIAddCoeffZeroTheory.coeffIdentity_24, hn0Impl, one_pow]
    have hU0Impl : (WittVector.teichmuller p a * u).coeff 0 = 1 := by
      rw [wittVectorEqCoeff, pow_zero, pow_one, mul_comm, ha]
    have hz0Impl : elimCoeff p (m := m) u u' t (Sum.inl (none, 0)) = u.coeff 0 := by simp [elimCoeff]
    have hTuImpl : WittVector.truncate (m + 1) (WittVector.map φ (wittVectorMvPolynomial_12 p K (s := s) (m := m))) =
        WittVector.truncate (m + 1) u := by
      simp only [wittVectorMvPolynomial_12, wittVectorIdentity_13]
      refine wittVectorIdentity_99 p _ _ u ?_ fun j => ?_
      · rw [hφ]; simp [elimCoeff]
      · rw [hφ]; simp [elimCoeff]
    have hTn : ∀ i, WittVector.truncate (m + 1) (WittVector.map φ (wittVectorMvPolynomial_13 p K (m := m) i)) =
        WittVector.truncate (m + 1) (n i) := fun i => by
      simp only [wittVectorMvPolynomial_13, wittVectorIdentity_13]
      refine wittVectorIdentity_99 p _ _ (n i) ?_ fun j => ?_
      · rw [hn0Impl, map_one]
      · rw [hn, wittVectorEqCoeff, hφ]; simp [elimCoeff]
    have hEtaleLamIdentity : ∀ v : Fin s × Fin m, φ (mvPolynomialWittVector_6 p K i₀ e' etaleLam v) =
        if v.1 = i₀ then (u * n i₀ ^ e').coeff ((v.2 : ℕ) + 1)
        else (n v.1 * (n i₀ ^ e') ^ (p ^ m - etaleLam v.1)).coeff ((v.2 : ℕ) + 1) := fun v => by
      have hk : (v.2 : ℕ) + 1 ≤ m := v.2.isLt
      unfold mvPolynomialWittVector_6
      split_ifs with h
      · rw [← WittVector.map_coeff]
        refine coeffIdentity_178 p ?_ hk
        simp only [map_mul, map_pow, hTuImpl, hTn]
      · rw [← WittVector.map_coeff]
        refine coeffIdentity_178 p ?_ hk
        simp only [map_mul, map_pow, hTn]
    obtain ⟨y, hy⟩ : ∃ y : Fin s × Fin m → A, ∀ v, y v =
        if v.1 = i₀ then a ^ p ^ ((v.2 : ℕ) + 1) * φ (mvPolynomialWittVector_6 p K i₀ e' etaleLam v)
        else φ (mvPolynomialWittVector_6 p K i₀ e' etaleLam v) := ⟨_, fun _ => rfl⟩
    have hEqInProof_36 : ∀ v, eval₂ f.toRingHom (elimCoeff p u u' t) (G v) = φ (mvPolynomialWittVector_6 p K i₀ e' etaleLam v) :=
        fun v => by
      rw [hG, hφ, eval₂_map, coe_eval₂Hom]
    have polynomialEval_19 : ∀ v, elimCoeff p (m := m) u u' t (Sum.inl (none, 0)) ^ mvPolynomialWittVector_3 p i₀ v * y v =
        eval₂ f.toRingHom (elimCoeff p u u' t) (G v) := fun v => by
      rw [hEqInProof_36, hz0Impl, hy]
      by_cases h : v.1 = i₀
      · rw [if_pos h, mvPolynomialWittVector_3, if_pos h, ← mul_assoc, ← mul_pow, ha, one_pow, one_mul]
      · rw [if_neg h, mvPolynomialWittVector_3, if_neg h, pow_zero, one_mul]
    have hH := hconstInProof R A (Fin s × Fin m) (jacInProof s m) f.toRingHom (mvPolynomialWittVector_3 p i₀) (min N W)
      (aevalInlIdentity p R m e i₀ q) y G (elimCoeff p u u' t) (Sum.inl (none, 0)) hMinIdentity_7 polynomialEval_19
    rw [hz0Impl] at hH
    rw [← hH, hc3 A f.toRingHom y]
    refine congrArg (fun c => u.coeff 0 ^ min N W * c)
        (congrArg (fun g => eval₂ f.toRingHom g q) (funext fun v => ?_))
    obtain ⟨i, j⟩ := v
    have hk : (j : ℕ) + 1 ≤ m := j.isLt
    have hV0 : WittVector.truncate (m + 1) (inlIdentity p 1 fun j' => y (i₀, j')) =
        WittVector.truncate (m + 1) (WittVector.teichmuller p a * u * n i₀ ^ e') := by
      refine wittVectorIdentity_99 p _ _ _ ?_ fun j' => ?_
      · rw [WittVector.mul_coeff_zero, hU0Impl, hε0, one_mul]
      · show y (i₀, j') = _
        rw [hy, if_pos rfl, hEtaleLamIdentity, if_pos rfl, mul_assoc, wittVectorEqCoeff]
    have hFilterIdentity : ∀ i', i' ≠ i₀ → WittVector.truncate (m + 1) (inlIdentity p 1 fun j' => y (i', j')) =
        WittVector.truncate (m + 1) (n i' * (n i₀ ^ e') ^ (p ^ m - etaleLam i')) := fun i' hi' => by
      refine wittVectorIdentity_99 p _ _ _ ?_ fun j' => ?_
      · rw [WittVector.mul_coeff_zero, hn0Impl, ToIAddCoeffZeroTheory.coeffIdentity_24, hε0, one_pow, one_mul]
      · show y (i', j') = _
        rw [hy, if_neg hi', hEtaleLamIdentity, if_neg hi']
    rw [← het i]
    have hT : WittVector.truncate (m + 1) ((inlIdentity p 1 fun j' => y (i₀, j')) ^ etaleLam i *
          (if i = i₀ then 1 else inlIdentity p 1 fun j' => y (i, j'))) =
        WittVector.truncate (m + 1) ((WittVector.teichmuller p a * u) ^ etaleLam i * n i) := by
      by_cases hi : i = i₀
      · rw [if_pos hi, hi, mul_one]
        calc WittVector.truncate (m + 1) ((inlIdentity p 1 fun j' => y (i₀, j')) ^ etaleLam i₀)
            = WittVector.truncate (m + 1) ((WittVector.teichmuller p a * u) ^ etaleLam i₀) *
                WittVector.truncate (m + 1) (n i₀ ^ (e' * etaleLam i₀)) := by
              rw [map_pow, hV0, ← map_pow, mul_pow (WittVector.teichmuller p a * u), ← pow_mul,
                  map_mul]
          _ = WittVector.truncate (m + 1) ((WittVector.teichmuller p a * u) ^ etaleLam i₀) *
                WittVector.truncate (m + 1) (n i₀) := by
              rw [ToIAddCoeffZeroTheory.wittVectorIdentity_9 (hn0Impl i₀) (e' * etaleLam i₀), heImpl,
                  ← ToIAddCoeffZeroTheory.wittVectorIdentity_9 (hn0Impl i₀) 1,
                pow_one]
          _ = _ := (map_mul _ _ _).symm
      · rw [if_neg hi]
        have hP : p ^ m = etaleLam i + (p ^ m - etaleLam i) := (Nat.add_sub_cancel' (hlt i).le).symm
        calc WittVector.truncate (m + 1)
              ((inlIdentity p 1 fun j' => y (i₀, j')) ^ etaleLam i * inlIdentity p 1 fun j' => y (i, j'))
            = WittVector.truncate (m + 1) ((WittVector.teichmuller p a * u * n i₀ ^ e') ^ etaleLam i *
                (n i * (n i₀ ^ e') ^ (p ^ m - etaleLam i))) := by
              simp only [map_mul, map_pow, hV0, hFilterIdentity i hi]
          _ = WittVector.truncate (m + 1) ((WittVector.teichmuller p a * u) ^ etaleLam i * n i *
                (n i₀ ^ e') ^ (etaleLam i + (p ^ m - etaleLam i))) := by
              congr 1
              ring
          _ = _ := by
              rw [← hP, map_mul (WittVector.truncate (m + 1))
                  ((WittVector.teichmuller p a * u) ^ etaleLam i * n i),
                wittVectorEqOne hε0, mul_one]
    have hN := wittVector_115 A m (e i) (x i) u (u' i) (x' i) a (hx i) ha (hxu i)
    rw [← het i] at hN
    have hc : (x' i * u.coeff 0 ^ (e i).toNat * a ^ (-e i).toNat) * (u' i).coeff 0 = 1 := by
      have h0 := hN 0 (Nat.zero_le _)
      rw [wittVectorEqCoeff, WittVector.mul_coeff_zero, wittVectorEqCoeff, ToIAddCoeffZeroTheory.coeffIdentity_24,
          hU0Impl] at h0
      simp only [pow_zero, pow_one, one_pow, one_mul] at h0
      rw [← h0, mul_comm, hx i]
    have hct : x' i * u.coeff 0 ^ (e i).toNat * a ^ (-e i).toNat = t i := by
      linear_combination (-(x' i * u.coeff 0 ^ (e i).toNat * a ^ (-e i).toNat)) * ht1Impl i + t i * hc
    calc (x i).coeff ((j : ℕ) + 1) * x' i ^ p ^ ((j : ℕ) + 1)
        = (WittVector.teichmuller p (x' i) * x i).coeff ((j : ℕ) + 1) := by
          rw [wittVectorEqCoeff, mul_comm]
      _ = ((WittVector.teichmuller p a * u) ^ etaleLam i * n i).coeff ((j : ℕ) + 1) := by
          rw [hN ((j : ℕ) + 1) hk, hct, ← hn]
      _ = _ := (coeffIdentity_178 p hT hk).symm
