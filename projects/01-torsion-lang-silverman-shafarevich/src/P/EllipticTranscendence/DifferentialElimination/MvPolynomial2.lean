import Mathlib
import P.EllipticTranscendence.DifferentialElimination.NumberFieldLamCondition

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.style.haveILetI false

namespace IsogenyEstimates.E.RelfinrankSelfToIsTorsionFreeTheory

open MvPolynomial

theorem algebraMapIdentity_325 {R S M : Type*} [CommRing R] [CommRing S] [IsDomain S] [Algebra R S]
    [Algebra.IsIntegral R S] [Field M] [IsAlgClosed M]
    (hinj : Function.Injective (algebraMap R S)) (φ : R →+* M) :
    ∃ ev : S →+* M, ∀ r, ev (algebraMap R S r) = φ r := by
  classical
  set p := RingHom.ker φ with hp
  haveI : p.IsPrime := RingHom.ker_isPrime φ
  obtain ⟨Q, -, hQ, hQp⟩ := Ideal.exists_ideal_over_prime_of_isIntegral p (⊥ : Ideal S) (by
    intro r hr
    rw [Ideal.mem_comap, Ideal.mem_bot, ← map_zero (algebraMap R S)] at hr
    rw [hinj hr]; exact p.zero_mem)
  haveI := hQ
  haveI : Q.LiesOver p := ⟨hQp.symm⟩
  letI : Algebra (R ⧸ p) M := (RingHom.kerLift φ).toAlgebra
  haveI : FaithfulSMul (R ⧸ p) M :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 (RingHom.kerLift_injective φ)
  haveI : Module.IsTorsionFree (R ⧸ p) M := FaithfulSMul.to_isTorsionFree _ _
  haveI : Module.IsTorsionFree (R ⧸ p) (S ⧸ Q) := FaithfulSMul.to_isTorsionFree _ _
  haveI : Algebra.IsAlgebraic (R ⧸ p) (S ⧸ Q) := Algebra.IsIntegral.isAlgebraic
  let f : (S ⧸ Q) →ₐ[R ⧸ p] M := IsAlgClosed.lift
  refine ⟨f.toRingHom.comp (Ideal.Quotient.mk Q), fun r => ?_⟩
  have h1 : Ideal.Quotient.mk Q (algebraMap R S r) =
      algebraMap (R ⧸ p) (S ⧸ Q) (Ideal.Quotient.mk p r) :=
    rfl
  rw [RingHom.comp_apply, h1]
  change f (algebraMap (R ⧸ p) (S ⧸ Q) _) = _
  rw [AlgHom.commutes]
  exact RingHom.kerLift_mk φ r

theorem evalIdentity_291 {R Ω M : Type*} [CommRing R] [Field Ω] [IsAlgClosed Ω] [Algebra R Ω]
    [Field M] (ev : integralClosure R Ω →+* M) (q : Polynomial (integralClosure R Ω))
    (hq : IsUnit q.leadingCoeff) (t : M) (ht : (q.map ev).eval t = 0) :
    ∃ r, q.eval r = 0 ∧ ev r = t := by
  classical
  set algebraMapIntegralClosure := q.map (algebraMap (integralClosure R Ω) Ω) with hQEqMul
  have splitsMinpoly : algebraMapIntegralClosure.Splits := IsAlgClosed.splits algebraMapIntegralClosure
  obtain ⟨u, hu⟩ := hq
  have hmonImpl : (Polynomial.C (↑u⁻¹ : integralClosure R Ω) * q).Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, ← hu]
    exact u.inv_mul
  have hmem : ∀ r ∈ algebraMapIntegralClosure.roots, r ∈ integralClosure R Ω := by
    intro r hr
    have hr0 : Polynomial.eval₂ (algebraMap (integralClosure R Ω) Ω) r (Polynomial.C (↑u⁻¹ : integralClosure R Ω) * q) = 0 := by
      rw [Polynomial.eval₂_mul, Polynomial.eval₂_C]
      have : Polynomial.eval₂ (algebraMap (integralClosure R Ω) Ω) r q = 0 := by
        rw [← Polynomial.eval_map]; exact (Polynomial.mem_roots'.1 hr).2
      rw [this, mul_zero]
    have hint : IsIntegral (integralClosure R Ω) r := ⟨_, hmonImpl, hr0⟩
    exact (mem_integralClosure_iff R Ω).2 (isIntegral_trans (R := R) r hint)
  let submoduleInProof_2 : Multiset (integralClosure R Ω) := algebraMapIntegralClosure.roots.attach.map fun r => ⟨r.1, hmem r.1 r.2⟩
  have hrs : submoduleInProof_2.map (algebraMap (integralClosure R Ω) Ω) = algebraMapIntegralClosure.roots := by
    simp only [submoduleInProof_2, Multiset.map_map]
    conv_rhs => rw [← Multiset.attach_map_val algebraMapIntegralClosure.roots]
    rfl
  have hfac : q = Polynomial.C q.leadingCoeff * (submoduleInProof_2.map fun s => Polynomial.X - Polynomial.C s).prod := by
    apply Polynomial.map_injective (algebraMap (integralClosure R Ω) Ω) Subtype.val_injective
    rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_multiset_prod, Multiset.map_map]
    have hlc : algebraMap (integralClosure R Ω) Ω q.leadingCoeff = algebraMapIntegralClosure.leadingCoeff := by
      rw [hQEqMul, Polynomial.leadingCoeff_map_of_injective Subtype.val_injective]
    rw [hlc]
    conv_lhs => rw [← hQEqMul, splitsMinpoly.eq_prod_roots]
    congr 2
    rw [← hrs, Multiset.map_map]
    congr 1
    funext s
    simp
  have logHeightLeFinrank : (q.map ev).eval t = ev q.leadingCoeff * (submoduleInProof_2.map fun s => t - ev s).prod := by
    conv_lhs => rw [hfac]
    rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_multiset_prod, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_multiset_prod, Multiset.map_map, Multiset.map_map]
    congr 2
    exact Multiset.map_congr rfl (fun s _ => by simp)
  rw [logHeightLeFinrank] at ht
  have hNeInProof : ev q.leadingCoeff ≠ 0 := by
    rw [← hu]; exact (u.isUnit.map ev).ne_zero
  have hprodImpl : (submoduleInProof_2.map fun s => t - ev s).prod = 0 := (mul_eq_zero.1 ht).resolve_left hNeInProof
  obtain ⟨y, hy, hy0⟩ := Multiset.mem_map.1 (Multiset.prod_eq_zero_iff.1 hprodImpl)
  refine ⟨y, ?_, (sub_eq_zero.1 hy0).symm⟩
  have hyr : algebraMap (integralClosure R Ω) Ω y ∈ algebraMapIntegralClosure.roots := by
    rw [← hrs]; exact Multiset.mem_map_of_mem _ hy
  have h2 := (Polynomial.mem_roots'.1 hyr).2
  rw [hQEqMul, Polynomial.IsRoot, Polynomial.eval_map, Polynomial.eval₂_hom] at h2
  exact Subtype.val_injective (by simpa using h2)

section submonoidInProof_5
variable {n : ℕ} {A : Type*} [CommRing A]

noncomputable def aevalIdentity (j : Fin n) (g : Fin n → A) (m : MvPolynomial (Fin n) ℤ) : Polynomial A :=
  aeval (fun i => if i = j then Polynomial.X else Polynomial.C (g i)) m

theorem aevalIdentityEqAeval_3 {B : Type*} [CommRing B] (j : Fin n) (g : Fin n → A)
    (m : MvPolynomial (Fin n) ℤ) (ψ : A →+* B) (t : B) :
    ((aevalIdentity j g m).map ψ).eval t = aeval (fun i => if i = j then t else ψ (g i)) m := by
  rw [Polynomial.eval_map, ← Polynomial.coe_eval₂RingHom]
  have key := DFunLike.congr_fun (MvPolynomial.comp_aeval
    (f := fun i => if i = j then Polynomial.X else Polynomial.C (g i))
    (Polynomial.eval₂RingHom ψ t).toIntAlgHom) m
  rw [AlgHom.comp_apply] at key
  change (Polynomial.eval₂RingHom ψ t).toIntAlgHom (aevalIdentity j g m) = _
  unfold aevalIdentity
  refine key.trans (congrArg (fun f => (aeval f) m) (funext fun i => ?_))
  split_ifs <;> simp

theorem aevalIdentityEqAeval_4 (j : Fin n) (g : Fin n → A) (m : MvPolynomial (Fin n) ℤ) (t : A) :
    (aevalIdentity j g m).eval t = aeval (Function.update g j t) m := by
  have h := aevalIdentityEqAeval_3 j g m (RingHom.id A) t
  rw [Polynomial.map_id] at h
  rw [h]
  refine congrArg (fun f => (aeval f) m) (funext fun i => ?_)
  by_cases hi : i = j <;> simp [hi]

theorem aevalEqPolynomial_19 (j : Fin n) (g : Fin n → A) (d : Fin n →₀ ℕ) :
    ∃ a : A, aeval (fun i => if i = j then Polynomial.X else Polynomial.C (g i))
      (monomial d (1 : ℤ)) = Polynomial.C a * Polynomial.X ^ (d j) := by
  refine Finsupp.induction d ⟨1, by simp⟩ ?_
  intro i k d _ _ ih
  obtain ⟨a, ha⟩ := ih
  rw [← one_mul (1 : ℤ), ← monomial_mul, map_mul, ha, aeval_monomial]
  by_cases hij : i = j
  · subst hij
    refine ⟨a, ?_⟩
    simp [pow_add]
    ring
  · refine ⟨g i ^ k * a, ?_⟩
    simp [hij, Finsupp.single_eq_of_ne, Ne.symm hij]
    ring

theorem dEqFinsupp_4 (j : Fin n) (D : ℕ) (d : Fin n →₀ ℕ) (hj : D ≤ d j)
    (hs : (d.sum fun _ e => e) ≤ D) : d = Finsupp.single j D := by
  classical
  have hsum : (d.sum fun _ e => e) = ∑ i, d i := by
    rw [← Finsupp.degree_eq_sum]; rfl
  rw [hsum, ← Finset.add_sum_erase _ _ (Finset.mem_univ j)] at hs
  have h0 : ∑ i ∈ Finset.univ.erase j, d i = 0 := by omega
  rw [Finset.sum_eq_zero_iff] at h0
  ext i
  by_cases hi : i = j
  · subst hi; simp; omega
  · simp only [Finsupp.single_apply, Ne.symm hi, if_false]
    exact h0 i (Finset.mem_erase.2 ⟨hi, Finset.mem_univ i⟩)

theorem totalDegreeBound_39 (j : Fin n) (m : MvPolynomial (Fin n) ℤ) (d : Fin n →₀ ℕ)
    (hd : d ∈ m.support) : d j ≤ m.totalDegree := by
  classical
  refine le_trans ?_ (le_totalDegree hd)
  have hsum : (d.sum fun _ e => e) = ∑ i, d i := by
    rw [← Finsupp.degree_eq_sum]; rfl
  rw [hsum]
  exact Finset.single_le_sum (fun i _ => Nat.zero_le _) (Finset.mem_univ j)

theorem aevalIdentityEqZero (j : Fin n) (g : Fin n → A) (m : MvPolynomial (Fin n) ℤ) :
    (aevalIdentity j g m).coeff m.totalDegree =
      ((m.coeff (Finsupp.single j m.totalDegree) : ℤ) : A) ∧
    ∀ k, m.totalDegree < k → (aevalIdentity j g m).coeff k = 0 := by
  classical
  choose a ha using aevalEqPolynomial_19 j g (A := A)
  have hsum : aevalIdentity j g m = ∑ d ∈ m.support,
      (m.coeff d) • (Polynomial.C (a d) * Polynomial.X ^ (d j)) := by
    unfold aevalIdentity
    conv_lhs => rw [m.as_sum]
    rw [map_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [← ha d, ← map_zsmul, smul_monomial, smul_eq_mul, mul_one]
  have honeImpl : a (Finsupp.single j m.totalDegree) = 1 := by
    have h := ha (Finsupp.single j m.totalDegree)
    rw [aeval_monomial, Finsupp.prod_single_index (by simp)] at h
    simp only [if_true, map_one, one_mul, Finsupp.single_eq_same] at h
    have h2 := congrArg (fun p => Polynomial.coeff p m.totalDegree) h
    simpa using h2.symm
  constructor
  · rw [hsum, Polynomial.finsetSum_coeff]
    rw [Finset.sum_eq_single (Finsupp.single j m.totalDegree)]
    · rw [Polynomial.coeff_smul, Polynomial.coeff_C_mul_X_pow, Finsupp.single_eq_same, if_pos rfl,
        honeImpl, zsmul_eq_mul, mul_one]
    · intro d hd hNeInProof
      rw [Polynomial.coeff_smul, Polynomial.coeff_C_mul_X_pow]
      split_ifs with h
      · exact absurd (dEqFinsupp_4 j _ d h.le (le_totalDegree hd)) hNeInProof
      · exact smul_zero _
    · intro h
      simp [MvPolynomial.notMem_support_iff.1 h]
  · intro k hk
    rw [hsum, Polynomial.finsetSum_coeff]
    refine Finset.sum_eq_zero fun d hd => ?_
    rw [Polynomial.coeff_smul, Polynomial.coeff_C_mul_X_pow, if_neg, smul_zero]
    have := totalDegreeBound_39 j m d hd
    omega

end submonoidInProof_5

section Integral

theorem aevalIdentity_890 {B : Type*} [CommRing B] (f g : Fin 10 → B) (p : MvPolynomial (Fin 10) ℤ)
    (h : ∀ i ∈ p.vars, f i = g i) : aeval f p = aeval g p := by
  rw [aeval_eq_eval₂Hom, aeval_eq_eval₂Hom]
  exact eval₂Hom_congr' rfl (fun i hi _ => h i hi) rfl

theorem mvPolynomialIdentity_7 {A B : Type*} [CommRing A] [CommRing B] (φ : A →+* B) (g : Fin 10 → A)
    (p : MvPolynomial (Fin 10) ℤ) : φ (aeval g p) = aeval (fun i => φ (g i)) p := by
  have key := DFunLike.congr_fun (MvPolynomial.comp_aeval (f := g) φ.toIntAlgHom) p
  rw [AlgHom.comp_apply] at key
  exact key

theorem memFilterMemUnivLt {j i : Fin 10} {p : MvPolynomial (Fin 10) ℤ} (hvImpl : p.vars ⊆ IsogenyEstimates.E.finitePlaceEqFinrank j)
    (hi : i ∈ p.vars) (hNeInProof : i ≠ j) : i.val < j.val := by
  have h := hvImpl hi
  simp only [IsogenyEstimates.E.finitePlaceEqFinrank, Finset.mem_filter, Finset.mem_univ, true_and] at h
  exact lt_of_le_of_ne (Fin.le_iff_val_le_val.1 h) (fun e => hNeInProof (Fin.ext e))

theorem isUnitInProof_78 {Q A : Type*} [CommRing Q] [Algebra ℚ Q] [CommRing A] [Algebra Q A]
    (c : ℤ) (hc : c ≠ 0) : IsUnit ((c : A)) := by
  have h : ((c : ℚ) : ℚ) ≠ 0 := Int.cast_ne_zero.2 hc
  have e : (c : A) = algebraMap Q A (algebraMap ℚ Q (c : ℚ)) := by
    rw [map_intCast, map_intCast]
  rw [e]
  exact ((isUnit_iff_ne_zero.2 h).map _).map _

theorem memFilterMemUnivLe_2 {j i : Fin 10} {p : MvPolynomial (Fin 10) ℤ} (hvImpl : p.vars ⊆ IsogenyEstimates.E.finitePlaceEqFinrank j)
    (hi : i ∈ p.vars) : i.val ≤ j.val := by
  have h := hvImpl hi
  simp only [IsogenyEstimates.E.finitePlaceEqFinrank, Finset.mem_filter, Finset.mem_univ, true_and] at h
  exact Fin.le_iff_val_le_val.1 h

theorem aevalIdentityEqTotalDegree_3 {A : Type*} [CommRing A] [Nontrivial A] (j : Fin 10) (g : Fin 10 → A)
    (m : MvPolynomial (Fin 10) ℤ) (hunit : ∀ c : ℤ, c ≠ 0 → IsUnit (c : A)) (hL : IsogenyEstimates.E.TotalDegreeCondition_2 j m) :
    (aevalIdentity j g m).natDegree = m.totalDegree ∧ IsUnit (aevalIdentity j g m).leadingCoeff := by
  obtain ⟨⟨-, hc⟩, -⟩ := hL
  obtain ⟨hComputableGt, hRelfinrank_9⟩ := aevalIdentityEqZero j g m
  have hu := hunit _ hc
  have hnatImpl : (aevalIdentity j g m).natDegree = m.totalDegree :=
    Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
      (Polynomial.natDegree_le_iff_coeff_eq_zero.2 hRelfinrank_9) (hComputableGt ▸ hu.ne_zero)
  refine ⟨hnatImpl, ?_⟩
  rw [Polynomial.leadingCoeff, hnatImpl, hComputableGt]
  exact hu

theorem aevalIdentityEqTotalDegree_2 {A : Type*} [CommRing A] [Nontrivial A] [Algebra ℚ A] (j : Fin 10) (g : Fin 10 → A)
    (m : MvPolynomial (Fin 10) ℤ) (hL : IsogenyEstimates.E.TotalDegreeCondition_2 j m) :
    (aevalIdentity j g m).natDegree = m.totalDegree ∧ IsUnit (aevalIdentity j g m).leadingCoeff := by
  obtain ⟨⟨-, hc⟩, -⟩ := hL
  obtain ⟨hComputableGt, hRelfinrank_9⟩ := aevalIdentityEqZero j g m
  have hu : IsUnit ((m.coeff (Finsupp.single j m.totalDegree) : ℤ) : A) :=
    isUnitInProof_78 (Q := ℚ) _ hc
  have hnatImpl : (aevalIdentity j g m).natDegree = m.totalDegree :=
    Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
      (Polynomial.natDegree_le_iff_coeff_eq_zero.2 hRelfinrank_9) (hComputableGt ▸ hu.ne_zero)
  refine ⟨hnatImpl, ?_⟩
  rw [Polynomial.leadingCoeff, hnatImpl, hComputableGt]
  exact hu

theorem isIntegralInProof_157 {B A : Type*} [CommRing B] [CommRing A] [Algebra B A] (q : Polynomial B)
    (hq : IsUnit q.leadingCoeff) (x : A) (hx : (q.map (algebraMap B A)).eval x = 0) :
    IsIntegral B x := by
  obtain ⟨u, hu⟩ := hq
  have hmonImpl : (Polynomial.C (↑u⁻¹ : B) * q).Monic :=
    Polynomial.monic_C_mul_of_mul_leadingCoeff_eq_one (by rw [← hu]; exact u.inv_mul)
  exact ⟨_, hmonImpl, by rw [Polynomial.eval₂_mul, Polynomial.eval₂_C, ← Polynomial.eval_map, hx, mul_zero]⟩

theorem isIntegralSubalgebra_2 {FractionRingMvPolynomialCarrier : Type*} [Field FractionRingMvPolynomialCarrier] [CharZero FractionRingMvPolynomialCarrier] (z : ℕ) (η : Fin 10 → FractionRingMvPolynomialCarrier)
    (m : Fin 10 → MvPolynomial (Fin 10) ℤ) (hL : ∀ j : Fin 10, z ≤ j.val → IsogenyEstimates.E.TotalDegreeCondition_2 j (m j))
    (h0 : ∀ j : Fin 10, z ≤ j.val → aeval η (m j) = 0) :
    ∀ i, IsIntegral (IsogenyEstimates.E.subalgebraInProof_75 z η) (η i) := by
  classical
  suffices H : ∀ k : ℕ, ∀ i : Fin 10, i.val < k → IsIntegral (IsogenyEstimates.E.subalgebraInProof_75 z η) (η i) from
    fun i => H _ i (Nat.lt_succ_self _)
  intro k
  induction k with
  | zero => intro i hi; exact absurd hi (Nat.not_lt_zero _)
  | succ k ih =>
    intro i hi
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h | h
    · exact ih i h
    by_cases hz : i.val < z
    · have hm : η i ∈ IsogenyEstimates.E.subalgebraInProof_75 z η := Algebra.subset_adjoin ⟨i, hz, rfl⟩
      exact isIntegral_algebraMap (x := (⟨η i, hm⟩ : IsogenyEstimates.E.subalgebraInProof_75 z η))
    · let A := integralClosure (IsogenyEstimates.E.subalgebraInProof_75 z η) FractionRingMvPolynomialCarrier
      let g : Fin 10 → A := fun i' => if h' : i'.val < k then
        ⟨η i', (mem_integralClosure_iff _ FractionRingMvPolynomialCarrier).2 (ih i' h')⟩ else 0
      have isIntegralInProof_182 := hL i (by omega)
      obtain ⟨-, hlc⟩ := aevalIdentityEqTotalDegree_2 i g (m i) isIntegralInProof_182
      have oneLeExpExp : ((aevalIdentity i g (m i)).map (algebraMap A FractionRingMvPolynomialCarrier)).eval (η i) = 0 := by
        rw [aevalIdentityEqAeval_3, ← h0 i (by omega)]
        apply aevalIdentity_890
        intro i' hi'
        by_cases e : i' = i
        · simp [e]
        · have hlt : i'.val < k := h ▸ memFilterMemUnivLt isIntegralInProof_182.1.1 hi' e
          simp [e, g, hlt]
      exact isIntegral_trans (R := IsogenyEstimates.E.subalgebraInProof_75 z η) _ (isIntegralInProof_157 _ hlc _ oneLeExpExp)

end Integral

section Degree

open IntermediateField in
theorem finiteDimensionalLePow_5 {FractionRingMvPolynomialCarrier : Type*} [Field FractionRingMvPolynomialCarrier] [CharZero FractionRingMvPolynomialCarrier] (z δ : ℕ) (hδ : 1 ≤ δ)
    (η : Fin 10 → FractionRingMvPolynomialCarrier) (m : Fin 10 → MvPolynomial (Fin 10) ℤ)
    (htop : IntermediateField.adjoin ℚ (Set.range η) = ⊤)
    (hL : ∀ j : Fin 10, z ≤ j.val → IsogenyEstimates.E.TotalDegreeCondition_2 j (m j))
    (hD : ∀ j : Fin 10, z ≤ j.val → (m j).totalDegree ≤ δ)
    (h0 : ∀ j : Fin 10, z ≤ j.val → aeval η (m j) = 0) :
    FiniteDimensional (IsogenyEstimates.E.intermediateFieldInProof_28 z η) FractionRingMvPolynomialCarrier ∧ Module.finrank (IsogenyEstimates.E.intermediateFieldInProof_28 z η) FractionRingMvPolynomialCarrier ≤ δ ^ 10 := by
  classical
  let F : ℕ → IntermediateField ℚ FractionRingMvPolynomialCarrier := fun k => adjoin ℚ (η '' {i : Fin 10 | i.val < k})
  have hmono : ∀ a b, a ≤ b → F a ≤ F b := fun a b hab =>
    adjoin.mono ℚ _ _ (Set.image_mono fun i (hi : i.val < a) => (lt_of_lt_of_le hi hab : i.val < b))
  have hz : IsogenyEstimates.E.intermediateFieldInProof_28 z η = F z := rfl
  have step : ∀ k, z ≤ k → (hk : k < 10) →
      0 < relfinrank (F k) (F (k + 1)) ∧ relfinrank (F k) (F (k + 1)) ≤ δ := by
    intro k hzkImpl hk
    let j : Fin 10 := ⟨k, hk⟩
    have hle : F k ≤ adjoin ℚ (η '' {i : Fin 10 | i.val < k + 1}) := hmono k (k + 1) (Nat.le_succ k)
    have fIdentity : extendScalars hle = adjoin (F k) {η j} := by
      rw [extendScalars_adjoin]
      refine le_antisymm ?_ (adjoin.mono _ _ _ (Set.singleton_subset_iff.2 ⟨j, Nat.lt_succ_self k, rfl⟩))
      rw [adjoin_le_iff]
      rintro _ ⟨i, hi, rfl⟩
      by_cases e : i = j
      · rw [e]; exact subset_adjoin _ _ (Set.mem_singleton _)
      · have hik : i.val < k := by
          have : i.val ≠ k := fun h => e (Fin.ext h)
          simp only [Set.mem_ofPred_eq] at hi
          omega
        have hm : η i ∈ F k := subset_adjoin ℚ _ ⟨i, hik, rfl⟩
        exact (adjoin (F k) {η j}).algebraMap_mem (⟨η i, hm⟩ : F k)
    let g : Fin 10 → F k := fun i => if h : i.val < k then ⟨η i, subset_adjoin ℚ _ ⟨i, h, rfl⟩⟩ else 0
    have hBInProof_3 := hL j hzkImpl
    obtain ⟨hnatImpl, hlc⟩ := aevalIdentityEqTotalDegree_2 j g (m j) hBInProof_3
    have oneLeExpExp : ((aevalIdentity j g (m j)).map (algebraMap (F k) FractionRingMvPolynomialCarrier)).eval (η j) = 0 := by
      rw [aevalIdentityEqAeval_3, ← h0 j hzkImpl]
      apply aevalIdentity_890
      intro i' hi' 
      by_cases e : i' = j
      · simp [e]
      · have hlt : i'.val < k := memFilterMemUnivLt hBInProof_3.1.1 hi' e
        simp [e, g, hlt]
    have hint : IsIntegral (F k) (η j) := isIntegralInProof_157 _ hlc _ oneLeExpExp
    have hpne : aevalIdentity j g (m j) ≠ 0 := fun h => by
      rw [h, Polynomial.leadingCoeff_zero] at hlc; exact not_isUnit_zero hlc
    have hfr : relfinrank (F k) (F (k + 1)) = (minpoly (F k) (η j)).natDegree := by
      rw [relfinrank_eq_finrank_of_le hle, fIdentity, adjoin.finrank hint]
    rw [hfr]
    refine ⟨minpoly.natDegree_pos hint, ?_⟩
    have hdegImpl := minpoly.degree_le_of_ne_zero (F k) (η j) hpne (by
      rw [Polynomial.aeval_def, ← Polynomial.eval_map]; exact oneLeExpExp)
    have := Polynomial.natDegree_le_natDegree hdegImpl
    rw [hnatImpl] at this
    exact this.trans (hD j hzkImpl)
  have hind : ∀ k, z ≤ k → k ≤ 10 →
      0 < relfinrank (F z) (F k) ∧ relfinrank (F z) (F k) ≤ δ ^ (k - z) := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => intro _; rw [relfinrank_self]; simp
    | succ k hzkImpl ih =>
      intro hPowEqLeSelfPow_5
      obtain ⟨h1, h2⟩ := ih (by omega)
      obtain ⟨h3, h4⟩ := step k hzkImpl (by omega)
      rw [← relfinrank_mul_relfinrank (hmono z k hzkImpl) (hmono k (k + 1) (Nat.le_succ k))]
      refine ⟨Nat.mul_pos h1 h3, ?_⟩
      rw [show k + 1 - z = (k - z) + 1 by omega, pow_succ]
      exact Nat.mul_le_mul h2 h4
  by_cases hZBound_6 : z ≤ 10
  · obtain ⟨h1, h2⟩ := hind 10 hZBound_6 le_rfl
    have hValueNeZero_50 : F 10 = ⊤ := by
      rw [← htop]
      show adjoin ℚ _ = adjoin ℚ _
      congr 1
      ext x
      simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_range]
      exact ⟨fun ⟨i, _, h⟩ => ⟨i, h⟩, fun ⟨i, h⟩ => ⟨i, i.isLt, h⟩⟩
    rw [hValueNeZero_50, relfinrank_top_right, ← hz] at h1 h2
    exact ⟨Module.finite_of_finrank_pos h1, h2.trans (Nat.pow_le_pow_right hδ (by omega))⟩
  · have heightLeFinrank : IsogenyEstimates.E.intermediateFieldInProof_28 z η = ⊤ := by
      rw [← htop]
      show adjoin ℚ _ = adjoin ℚ _
      congr 1
      ext x
      simp only [Set.mem_image, IsogenyEstimates.E.relInProof_2, Set.mem_ofPred_eq, Set.mem_range]
      exact ⟨fun ⟨i, _, h⟩ => ⟨i, h⟩, fun ⟨i, h⟩ => ⟨i, by omega, h⟩⟩
    rw [heightLeFinrank]
    have h1 : Module.finrank (⊤ : IntermediateField ℚ FractionRingMvPolynomialCarrier) FractionRingMvPolynomialCarrier = 1 := IntermediateField.finrank_top
    exact ⟨Module.finite_of_finrank_pos (by rw [h1]; norm_num), by rw [h1]; exact Nat.one_le_pow _ _ hδ⟩

end Degree

section Construction

theorem aevalIdentity_625 {R Ω M : Type*} [CommRing R] [Field Ω] [IsAlgClosed Ω] [Algebra R Ω] [Field M]
    (ev : integralClosure R Ω →+* M)
    (hunit : ∀ c : ℤ, c ≠ 0 → IsUnit ((c : integralClosure R Ω)))
    (z : ℕ) (base : Fin 10 → integralClosure R Ω) (finiteIndexInProof_30 : Fin 10 → M)
    (hbase : ∀ i : Fin 10, i.val < z → ev (base i) = finiteIndexInProof_30 i)
    (m : Fin 10 → MvPolynomial (Fin 10) ℤ) (hL : ∀ j : Fin 10, z ≤ j.val → IsogenyEstimates.E.TotalDegreeCondition_2 j (m j))
    (hzeroImpl : ∀ j : Fin 10, z ≤ j.val → aeval finiteIndexInProof_30 (m j) = 0) :
    ∃ η : Fin 10 → integralClosure R Ω, (∀ i : Fin 10, i.val < z → η i = base i) ∧
      (∀ i, ev (η i) = finiteIndexInProof_30 i) ∧ (∀ j : Fin 10, z ≤ j.val → aeval η (m j) = 0) := by
  classical
  suffices H : ∀ k, k ≤ 10 → ∃ η : Fin 10 → integralClosure R Ω,
      (∀ i : Fin 10, i.val < z → η i = base i) ∧ (∀ i : Fin 10, i.val < k → ev (η i) = finiteIndexInProof_30 i) ∧
      (∀ j : Fin 10, z ≤ j.val → j.val < k → aeval η (m j) = 0) by
    obtain ⟨η, h1, h2, h3⟩ := H 10 le_rfl
    exact ⟨η, h1, fun i => h2 i i.isLt, fun j hj => h3 j hj j.isLt⟩
  intro k
  induction k with
  | zero =>
    intro _
    exact ⟨base, fun _ _ => rfl, fun i hi => absurd hi (Nat.not_lt_zero _),
      fun j _ hj => absurd hj (Nat.not_lt_zero _)⟩
  | succ k ih =>
    intro hk
    obtain ⟨η, h1, h2, h3⟩ := ih (by omega)
    let j : Fin 10 := ⟨k, by omega⟩
    by_cases hLogLeZ_2 : k < z
    · refine ⟨η, h1, fun i hi => ?_, fun j' hz hj' => h3 j' hz (by omega)⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h | h
      · exact h2 i h
      · rw [h1 i (by omega)]; exact hbase i (by omega)
    · have hzkImpl : z ≤ k := by omega
      have hBInProof_3 := hL j hzkImpl
      obtain ⟨-, hlc⟩ := aevalIdentityEqTotalDegree_3  j η (m j) hunit hBInProof_3
      have ht : ((aevalIdentity j η (m j)).map ev).eval (finiteIndexInProof_30 j) = 0 := by
        rw [aevalIdentityEqAeval_3, ← hzeroImpl    j hzkImpl]
        apply aevalIdentity_890
        intro i hi
        by_cases e : i = j
        · simp [e]
        · have hlt : i.val < k    := memFilterMemUnivLt hBInProof_3.1.1 hi e
          simp [e, h2 i hlt]
      obtain ⟨r, hr, logHeightLeFinrank⟩ := evalIdentity_291 ev _ hlc _ ht
      refine ⟨Function.update     η j r, fun i hi => ?_, fun i hi => ?_, fun j' hz hj' => ?_⟩
      · have hNeInProof : i ≠ j := fun e => hLogLeZ_2 (by rw [e] at hi; exact hi)
        rw [Function.update_of_ne hNeInProof]; exact h1 i hi
      · by_cases e : i = j
        · rw [e, Function.update_self]; exact logHeightLeFinrank
        · rw [Function.update_of_ne e]
          have : i.val ≠ k :=     fun h => e (Fin.ext h)
          exact h2 i (by omega)
      · by_cases e : j' = j
        · rw [e, ← aevalIdentityEqAeval_4];      exact hr
        · have hByIdentity_713 : j'.val < k := by
            have : j'.val ≠ k     := fun h => e (Fin.ext h)
            omega
          rw [aevalIdentity_890             (Function.update η j r) η (m j') (fun i hi => Function.update_of_ne
            (fun e' => by
              have := memFilterMemUnivLe_2     (hL j' hz).1.1 hi
              rw [e'] at this
              exact absurd this   (by simp [j]; omega)) _ _)]
          exact h3 j' hz hByIdentity_713

end Construction

section MvPowerSeriesCondition

theorem intermediateFieldEqTop_33 {Ω : Type*} [Field Ω] [Algebra ℚ Ω] {ι : Type*} (f : ι → Ω) :
    IntermediateField.adjoin ℚ (Set.range (fun i => (⟨f i, IntermediateField.subset_adjoin ℚ _ ⟨i, rfl⟩⟩ :
      IntermediateField.adjoin ℚ (Set.range f)))) = ⊤ := by
  set E := IntermediateField.adjoin ℚ (Set.range f)
  set T := IntermediateField.adjoin ℚ (Set.range (fun i => (⟨f i, IntermediateField.subset_adjoin ℚ _ ⟨i, rfl⟩⟩ : E)))
  have hle : E ≤ T.map (algebraMap E Ω).toRatAlgHom := by
    rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    exact ⟨⟨f i, IntermediateField.subset_adjoin ℚ _ ⟨i, rfl⟩⟩,
      IntermediateField.subset_adjoin ℚ _ ⟨i, rfl⟩, rfl⟩
  rw [eq_top_iff]
  intro x _
  obtain ⟨y, hy, hyx⟩ := hle x.2
  have : y = x := Subtype.val_injective hyx
  rw [← this]; exact hy

theorem lamMvPolynomial_2 : IsogenyEstimates.E.CharZeroLamCondition_6 := by
  intro F _ _ x z δ ξ lam mu m hδ hS
  classical
  obtain ⟨-, -, -, hTypeInProof_8, hm0⟩ := hS
  let σ := {i : Fin 10 // i.val < z}
  let intermediateFieldFrame := MvPolynomial σ ℚ
  let Ω := AlgebraicClosure (FractionRing intermediateFieldFrame)
  let repEqZero := AlgebraicClosure F
  let S := integralClosure intermediateFieldFrame Ω
  have hinj0 : Function.Injective (algebraMap intermediateFieldFrame Ω) := by
    rw [IsScalarTower.algebraMap_eq intermediateFieldFrame (FractionRing intermediateFieldFrame) Ω]
    exact (algebraMap (FractionRing intermediateFieldFrame) Ω).injective.comp (IsFractionRing.injective intermediateFieldFrame (FractionRing intermediateFieldFrame))
  have hinj : Function.Injective (algebraMap intermediateFieldFrame S) := fun a b h => hinj0 (congrArg Subtype.val h)
  let toOverBaseChange : intermediateFieldFrame →+* repEqZero := (MvPolynomial.aeval (fun i : σ => algebraMap F repEqZero (ξ i.1))).toRingHom
  obtain ⟨ev, logHeightLeFinrank⟩ := algebraMapIdentity_325 hinj toOverBaseChange
  let base : Fin 10 → S := fun i => if h : i.val < z then algebraMap intermediateFieldFrame S (X ⟨i, h⟩) else 0
  have hunit : ∀ c : ℤ, c ≠ 0 → IsUnit (c : S) := fun c hc => by
    have := (isUnitInProof_78 (Q := ℚ) (A := intermediateFieldFrame) c hc).map (algebraMap intermediateFieldFrame S)
    rwa [map_intCast] at this
  have hbase : ∀ i : Fin 10, i.val < z → ev (base i) = algebraMap F repEqZero (ξ i) := by
    intro i hi
    simp only [base, dif_pos hi, logHeightLeFinrank, toOverBaseChange, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    exact MvPolynomial.aeval_X (R := ℚ) _ _
  have hzeroImpl : ∀ j : Fin 10, z ≤ j.val → aeval (fun i => algebraMap F repEqZero (ξ i)) (m j) = 0 := by
    intro j hj
    have h := mvPolynomialIdentity_7 (algebraMap F repEqZero) ξ (m j)
    rw [(hm0 j hj).1, map_zero] at h
    exact h.symm
  obtain ⟨η, hOneBound_22, hLe_52, hProtected⟩ := aevalIdentity_625 ev hunit z base _ hbase m (fun j hj => (hTypeInProof_8 j hj).1) hzeroImpl
  let finiteIndexInProof_66 : Fin 10 → Ω := fun i => (η i : Ω)
  let E := IntermediateField.adjoin ℚ (Set.range finiteIndexInProof_66)
  haveI : CharZero E := charZero_of_injective_algebraMap (algebraMap ℚ E).injective
  let η' : Fin 10 → E := fun i => ⟨finiteIndexInProof_66 i, IntermediateField.subset_adjoin ℚ _ ⟨i, rfl⟩⟩
  refine ⟨E, inferInstance, inferInstance, η', ?_⟩
  have hm' : ∀ j : Fin 10, z ≤ j.val → aeval η' (m j) = 0 := by
    intro j hj
    apply (algebraMap E Ω).injective
    rw [mvPolynomialIdentity_7, map_zero]
    have h2 := mvPolynomialIdentity_7 (algebraMap S Ω) η (m j)
    rw [hProtected j hj, map_zero] at h2
    exact h2.symm
  have htop : IntermediateField.adjoin ℚ (Set.range η') = ⊤ := intermediateFieldEqTop_33 finiteIndexInProof_66
  have hind : AlgebraicIndependent ℚ (fun i : {i : Fin 10 // i.val < z} => η' i.1) := by
    apply AlgebraicIndependent.of_comp (algebraMap E Ω).toRatAlgHom
    have e : ((algebraMap E Ω).toRatAlgHom ∘ fun i : σ => η' i.1) = (algebraMap intermediateFieldFrame Ω).toRatAlgHom ∘ MvPolynomial.X := by
      funext i
      simp only [Function.comp_apply, η', finiteIndexInProof_66, hOneBound_22 i.1 i.2, base, dif_pos i.2]
      rfl
    rw [e]
    exact (MvPolynomial.algebraicIndependent_X σ ℚ).map' hinj0
  obtain ⟨hfin, hrank⟩ := finiteDimensionalLePow_5 z δ (by omega) η' m htop (fun j hj => (hTypeInProof_8 j hj).1)
    (fun j hj => (hTypeInProof_8 j hj).2.1) hm'
  refine ⟨htop, hind, isIntegralSubalgebra_2 z η' m (fun j hj => (hTypeInProof_8 j hj).1) hm', hm', hfin, hrank, ?_⟩
  intro G hG
  let ψ : MvPolynomial (Fin 10) ℚ →+* S := eval₂Hom ((algebraMap intermediateFieldFrame S).comp MvPolynomial.C) η
  have h1 : (algebraMap S Ω).comp ψ = (algebraMap E Ω).comp (aeval η').toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro r
      exact RingHom.congr_fun (Subsingleton.elim (((algebraMap S Ω).comp ψ).comp C)
        (((algebraMap E Ω).comp (aeval η').toRingHom).comp C)) r
    · intro i
      simp [ψ, η', finiteIndexInProof_66]
  have h2 : ev.comp ψ = (algebraMap F repEqZero).comp (aeval ξ).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro r
      exact RingHom.congr_fun (Subsingleton.elim ((ev.comp ψ).comp C)
        (((algebraMap F repEqZero).comp (aeval ξ).toRingHom).comp C)) r
    · intro i
      simp [ψ, hLe_52]
  have hψ : ψ G = 0 := by
    apply (Subtype.val_injective : Function.Injective (algebraMap S Ω))
    have := RingHom.congr_fun h1 G
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at this
    change algebraMap S Ω (ψ G) = algebraMap S Ω 0
    rw [this, hG, map_zero, map_zero]
  have := RingHom.congr_fun h2 G
  simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, hψ, map_zero] at this
  exact (algebraMap F repEqZero).injective (by rw [← this, map_zero])

end MvPowerSeriesCondition

section ValuationFilterCondition

variable {FractionRingMvPolynomialCarrier : Type*} [Field FractionRingMvPolynomialCarrier] [CharZero FractionRingMvPolynomialCarrier]

omit [CharZero FractionRingMvPolynomialCarrier] in
theorem aevalEqMul_5 (η : Fin 10 → FractionRingMvPolynomialCarrier) (j : Fin 10) (c : Fin 10 → ℕ) (i : Fin 10) :
    aeval η (IsogenyEstimates.E.mvPolynomialInProof_72 j c i) = if i < j then η i - (c i : FractionRingMvPolynomialCarrier) * η j else η i := by
  unfold IsogenyEstimates.E.mvPolynomialInProof_72
  split_ifs <;> simp

omit [CharZero FractionRingMvPolynomialCarrier] in
theorem aevalIdentity_902 (η : Fin 10 → FractionRingMvPolynomialCarrier) (j : Fin 10) (c : Fin 10 → ℕ) (i : Fin 10) :
    aeval (fun k => aeval η (IsogenyEstimates.E.mvPolynomialInProof_72 j c k)) (IsogenyEstimates.E.mvPolynomialDvdAeval j c i) = η i := by
  unfold IsogenyEstimates.E.mvPolynomialDvdAeval
  split_ifs with h
  · simp only [map_add, map_mul, aeval_X, aeval_C, aevalEqMul_5, if_pos h, lt_irrefl, if_false]
    simp
  · simp [aevalEqMul_5, h]

theorem subalgebraIdentity_33 (z : ℕ) (η : Fin 10 → FractionRingMvPolynomialCarrier) (j : Fin 10) (c : Fin 10 → ℕ) (hj : j.val < z) :
    IsogenyEstimates.E.subalgebraInProof_75 z (fun i => aeval η (IsogenyEstimates.E.mvPolynomialInProof_72 j c i)) = IsogenyEstimates.E.subalgebraInProof_75 z η := by
  have hjm : η j ∈ IsogenyEstimates.E.subalgebraInProof_75 z η := Algebra.subset_adjoin ⟨j, hj, rfl⟩
  apply le_antisymm
  · rw [IsogenyEstimates.E.subalgebraInProof_75, Algebra.adjoin_le_iff]
    rintro _ ⟨i, hi, rfl⟩
    have himImpl : η i ∈ IsogenyEstimates.E.subalgebraInProof_75 z η := Algebra.subset_adjoin ⟨i, hi, rfl⟩
    simp only [aevalEqMul_5]
    split_ifs
    · exact sub_mem himImpl (mul_mem (natCast_mem _ _) hjm)
    · exact himImpl
  · rw [IsogenyEstimates.E.subalgebraInProof_75, Algebra.adjoin_le_iff]
    rintro _ ⟨i, hi, rfl⟩
    set η' := fun i => aeval η (IsogenyEstimates.E.mvPolynomialInProof_72 j c i)
    have h' : ∀ k : Fin 10, k.val < z → η' k ∈ IsogenyEstimates.E.subalgebraInProof_75 z η' := fun k hk =>
      Algebra.subset_adjoin ⟨k, hk, rfl⟩
    have e : η i = if i < j then η' i + (c i : FractionRingMvPolynomialCarrier) * η' j else η' i := by
      simp only [η', aevalEqMul_5, lt_irrefl, if_false]
      split_ifs <;> ring
    show η i ∈ IsogenyEstimates.E.subalgebraInProof_75 z η'
    rw [e]
    split_ifs
    · exact add_mem (h' i hi) (mul_mem (natCast_mem _ _) (h' j hj))
    · exact h' i hi

theorem intermediateFieldIdentity_59 (z : ℕ) (η : Fin 10 → FractionRingMvPolynomialCarrier) (j : Fin 10) (c : Fin 10 → ℕ) (hj : j.val < z) :
    IsogenyEstimates.E.intermediateFieldInProof_28 z (fun i => aeval η (IsogenyEstimates.E.mvPolynomialInProof_72 j c i)) = IsogenyEstimates.E.intermediateFieldInProof_28 z η := by
  have hjm : η j ∈ IsogenyEstimates.E.intermediateFieldInProof_28 z η := IntermediateField.subset_adjoin ℚ _ ⟨j, hj, rfl⟩
  apply le_antisymm
  · rw [IsogenyEstimates.E.intermediateFieldInProof_28, IntermediateField.adjoin_le_iff]
    rintro _ ⟨i, hi, rfl⟩
    have himImpl : η i ∈ IsogenyEstimates.E.intermediateFieldInProof_28 z η := IntermediateField.subset_adjoin ℚ _ ⟨i, hi, rfl⟩
    simp only [aevalEqMul_5]
    split_ifs
    · exact sub_mem himImpl (mul_mem (natCast_mem _ _) hjm)
    · exact himImpl
  · rw [IsogenyEstimates.E.intermediateFieldInProof_28, IntermediateField.adjoin_le_iff]
    rintro _ ⟨i, hi, rfl⟩
    set η' := fun i => aeval η (IsogenyEstimates.E.mvPolynomialInProof_72 j c i)
    have h' : ∀ k : Fin 10, k.val < z → η' k ∈ IsogenyEstimates.E.intermediateFieldInProof_28 z η' := fun k hk =>
      IntermediateField.subset_adjoin ℚ _ ⟨k, hk, rfl⟩
    have e : η i = if i < j then η' i + (c i : FractionRingMvPolynomialCarrier) * η' j else η' i := by
      simp only [η', aevalEqMul_5, lt_irrefl, if_false]
      split_ifs <;> ring
    show η i ∈ IsogenyEstimates.E.intermediateFieldInProof_28 z η'
    rw [e]
    split_ifs
    · exact add_mem (h' i hi) (mul_mem (natCast_mem _ _) (h' j hj))
    · exact h' i hi

noncomputable def mvPolynomialInProof_744 (j : Fin 10) (c : Fin 10 → ℕ) : Fin 10 → MvPolynomial (Fin 10) ℚ :=
  fun i => if i < j then X i - C (c i : ℚ) * X j else X i

theorem aevalIdentity_619 {F : Type*} [Field F] [CharZero F] (ξ : Fin 10 → F) (j : Fin 10)
    (c : Fin 10 → ℕ) (i : Fin 10) :
    aeval ξ (mvPolynomialInProof_744 j c i) = aeval ξ (IsogenyEstimates.E.mvPolynomialInProof_72 j c i) := by
  rw [aevalEqMul_5]
  unfold mvPolynomialInProof_744
  split_ifs <;> simp

end ValuationFilterCondition

section CharZeroMvPolynomialCondition_38

theorem aevalGt_22 (F : Type) [Field F] [CharZero F] (FractionRingMvPolynomialCarrier : Type) [Field FractionRingMvPolynomialCarrier] [CharZero FractionRingMvPolynomialCarrier] (z δ : ℕ)
    (ξ : Fin 10 → F) (m : Fin 10 → MvPolynomial (Fin 10) ℤ) (η : Fin 10 → FractionRingMvPolynomialCarrier)
    (j : Fin 10) (c : Fin 10 → ℕ) (hj : j.val < z) (hG : IsogenyEstimates.E.IntermediateFieldAdjoinCondition_8 z δ ξ m η) :
    IsogenyEstimates.E.IntermediateFieldAdjoinCondition_8 z δ (fun i => aeval ξ (IsogenyEstimates.E.mvPolynomialInProof_72 j c i)) (fun i => bind₁ (IsogenyEstimates.E.mvPolynomialDvdAeval j c) (m i))
      (fun i => aeval η (IsogenyEstimates.E.mvPolynomialInProof_72 j c i)) := by
  classical
  obtain ⟨htop, hind, hint, hm, hfin, hrank, hspec⟩ := hG
  set η' : Fin 10 → FractionRingMvPolynomialCarrier := fun i => aeval η (IsogenyEstimates.E.mvPolynomialInProof_72 j c i) with existsCongr
  have hback : ∀ i, aeval (fun k => η' k) (IsogenyEstimates.E.mvPolynomialDvdAeval j c i) = η i :=
    aevalIdentity_902 η j c
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  ·
    rw [eq_top_iff, ← htop, IntermediateField.adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    rw [← hback i]
    have hmem : ∀ k, η' k ∈ IntermediateField.adjoin ℚ (Set.range η') := fun k =>
      IntermediateField.subset_adjoin ℚ _ ⟨k, rfl⟩
    unfold IsogenyEstimates.E.mvPolynomialDvdAeval
    split_ifs
    · simp only [map_add, map_mul, aeval_X, aeval_C]
      exact add_mem (hmem i) (mul_mem (by simp) (hmem j))
    · simp only [aeval_X]; exact hmem i
  ·
    let σ := {i : Fin 10 // i.val < z}
    let hGt_17 : σ := ⟨j, hj⟩
    let τ : σ → MvPolynomial σ ℚ := fun i => if i.1 < j then X i + C (c i.1 : ℚ) * X hGt_17 else X i
    let τ' : σ → MvPolynomial σ ℚ := fun i => if i.1 < j then X i - C (c i.1 : ℚ) * X hGt_17 else X i
    have inlInProof_57 : (bind₁ τ).comp (bind₁ τ') = AlgHom.id ℚ _ := by
      apply MvPolynomial.algHom_ext
      intro i
      simp only [AlgHom.comp_apply, bind₁_X_right, AlgHom.id_apply, τ']
      split_ifs with h
      · simp [τ, hGt_17, h]
      · simp [τ, h]
    have hτ : ∀ p, bind₁ τ (bind₁ τ' p) = p := fun p => DFunLike.congr_fun inlInProof_57 p
    rw [algebraicIndependent_iff_injective_aeval] at hind ⊢
    intro p q hpq
    have e : ∀ r : MvPolynomial σ ℚ, aeval (fun i : σ => η' i.1) r = aeval (fun i : σ => η i.1) (bind₁ τ' r) := by
      intro r
      rw [aeval_bind₁]
      refine congrArg (fun f => aeval f r) (funext fun i => ?_)
      simp only [τ', η', aevalEqMul_5]
      split_ifs <;> simp [hGt_17]
    rw [e, e] at hpq
    have := hind hpq
    rw [← hτ p, ← hτ q, this]
  ·
    intro i
    rw [subalgebraIdentity_33 z η j c hj]
    simp only [η', aevalEqMul_5]
    split_ifs
    · have hc : IsIntegral (IsogenyEstimates.E.subalgebraInProof_75 z η) ((c i : ℕ) : FractionRingMvPolynomialCarrier) := by
        have := isIntegral_algebraMap (R := IsogenyEstimates.E.subalgebraInProof_75 z η) (A := FractionRingMvPolynomialCarrier) (x := ((c i : ℕ) : IsogenyEstimates.E.subalgebraInProof_75 z η))
        rwa [map_natCast] at this
      exact (hint i).sub (hc.mul (hint j))
    · exact hint i
  ·
    intro i hi
    rw [aeval_bind₁]
    have : (fun k => aeval η' (IsogenyEstimates.E.mvPolynomialDvdAeval j c k)) = η := funext hback
    rw [this]; exact hm i hi
  · rw [intermediateFieldIdentity_59 z η j c hj]; exact hfin
  · rw [intermediateFieldIdentity_59 z η j c hj]; exact hrank
  · intro G hG0Impl
    have e1 : aeval η' G = aeval η (bind₁ (mvPolynomialInProof_744 j c) G) := by
      rw [aeval_bind₁]
      exact congrArg (fun f => aeval f G) (funext fun i => (aevalIdentity_619 η j c i).symm)
    have e2 : aeval (fun i => aeval ξ (IsogenyEstimates.E.mvPolynomialInProof_72 j c i)) G = aeval ξ (bind₁ (mvPolynomialInProof_744 j c) G) := by
      rw [aeval_bind₁]
      exact congrArg (fun f => aeval f G) (funext fun i => (aevalIdentity_619 ξ j c i).symm)
    rw [e2]; rw [e1] at hG0Impl; exact hspec _ hG0Impl

end CharZeroMvPolynomialCondition_38

end IsogenyEstimates.E.RelfinrankSelfToIsTorsionFreeTheory

namespace IsogenyEstimates.E

theorem relfinrankInProof : IsogenyEstimates.E.CharZeroLamCondition_6 := IsogenyEstimates.E.RelfinrankSelfToIsTorsionFreeTheory.lamMvPolynomial_2

theorem aevalGt_11 : IsogenyEstimates.E.CharZeroMvPolynomialCondition_38 := by
  intro F _ _ FractionRingMvPolynomialCarrier _ _ z δ ξ m η j c hj hG
  exact IsogenyEstimates.E.RelfinrankSelfToIsTorsionFreeTheory.aevalGt_22 F FractionRingMvPolynomialCarrier z δ ξ m η j c hj hG

end IsogenyEstimates.E
