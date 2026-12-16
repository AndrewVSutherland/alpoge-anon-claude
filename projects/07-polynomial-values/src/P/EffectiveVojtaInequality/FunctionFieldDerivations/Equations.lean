module
public import P.EffectiveVojtaInequality.FunctionFieldDerivations.Sized

@[expose] public section

noncomputable section
namespace Arithmetic.V.EffectiveForm.Field
open MvPolynomial

namespace CharZeroMvPolynomialCondition_5

theorem powMemI {A : Type*} [CommRing A] {I q : Ideal A} (hq : q ∈ I.minimalPrimes) {a : A}
    (ha : a ∈ q) : ∃ s ∉ q, ∃ n : ℕ, s * a ^ n ∈ I := by
  by_contra h
  push Not at h
  have hq1Impl : (1 : A) ∉ q := (Ideal.ne_top_iff_one q).mp hq.1.1.ne_top
  let M : Submonoid A :=
    { carrier := {y | ∃ s ∉ q, ∃ n : ℕ, y = s * a ^ n}
      one_mem' := ⟨1, hq1Impl, 0, by simp⟩
      mul_mem' := by
        rintro _ _ ⟨s, hs, n, rfl⟩ ⟨s', hs', n', rfl⟩
        exact ⟨s * s', fun h' => (hq.1.1.mem_or_mem h').elim hs hs', n + n', by ring⟩ }
  have hdisj : Disjoint (I : Set A) M := by
    rw [Set.disjoint_left]
    rintro _ hy ⟨s, hs, n, rfl⟩
    exact h s hs n hy
  obtain ⟨p, hp, hIp, hPDvdM⟩ := Ideal.exists_le_prime_disjoint I M hdisj
  have hpq : p ≤ q := fun y hy => by
    by_contra hyqImpl
    exact Set.disjoint_left.mp hPDvdM hy ⟨y, hyqImpl, 0, by simp⟩
  have hqp : q ≤ p := hq.2 ⟨hp, hIp⟩ hpq
  exact Set.disjoint_left.mp hPDvdM (hqp ha) ⟨1, hq1Impl, 1, by simp⟩

theorem qMembership_5 {A : Type*} [CommRing A] [Algebra ℚ A] {I q : Ideal A} [q.IsPrime]
    (hIq : I ≤ q) (D : Derivation ℚ A A) (hD : ∀ b ∈ I, D b ∈ I) (a : A) :
    ∀ (n : ℕ) (s : A), s ∉ q → s * a ^ n ∈ I → D a ∈ q := by
  intro n
  induction n with
  | zero =>
    intro s hs h
    exact absurd (hIq (by simpa using h)) hs
  | succ n ih =>
    intro s hs h
    by_contra hDa
    have hs' : s ^ 2 * D a ∉ q := fun h' =>
      (Ideal.IsPrime.mem_or_mem inferInstance h').elim (fun h'' => hs (Ideal.IsPrime.mem_of_pow_mem
        inferInstance 2 h'')) hDa
    refine hDa (ih _ hs' ?_)
    have key : ((n + 1 : ℕ) : A) * (s ^ 2 * D a * a ^ n) ∈ I := by
      have h1 : s * D (s * a ^ (n + 1)) - D s * (s * a ^ (n + 1)) ∈ I :=
        sub_mem (I.mul_mem_left _ (hD _ h)) (I.mul_mem_left _ h)
      convert h1 using 1
      rw [Derivation.leibniz, Derivation.leibniz_pow]
      simp only [smul_eq_mul, nsmul_eq_mul, Nat.add_sub_cancel]
      push_cast
      ring
    have hn : (algebraMap ℚ A ((n + 1 : ℕ) : ℚ)⁻¹) * ((n + 1 : ℕ) : A) = 1 := by
      rw [← map_natCast (algebraMap ℚ A), ← map_mul, inv_mul_cancel₀ (by positivity), map_one]
    have := I.mul_mem_left (algebraMap ℚ A ((n + 1 : ℕ) : ℚ)⁻¹) key
    rwa [← mul_assoc, hn, one_mul] at this

theorem derivMemSubmodule {A : Type*} [CommRing A] [Algebra ℚ A] (D : Derivation ℚ A A) (S : Set A)
    (hS : ∀ b ∈ S, D b = 0) (b : A) (hb : b ∈ Ideal.span S) : D b ∈ Ideal.span S := by
  induction hb using Submodule.span_induction with
  | mem y hy => simp [hS y hy]
  | zero => simp
  | add y z _ _ hy hz => simpa using add_mem hy hz
  | smul r y hy h =>
    rw [smul_eq_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact add_mem (Ideal.mul_mem_left _ _ h) (Ideal.mul_mem_right _ _ hy)

theorem mvPolynomialLtTotalDegree {σ R : Type*} [CommRing R] {i : σ} {p : MvPolynomial σ R}
    (h : pderiv i p ≠ 0) : (pderiv i p).totalDegree < p.totalDegree := by
  classical
  have hm : ∀ m ∈ (pderiv i p).support, (m.sum fun _ e => e) + 1 ≤ p.totalDegree := by
    intro m hm
    rw [mem_support_iff, coeff_pderiv] at hm
    have : m + Finsupp.single i 1 ∈ p.support := by
      rw [mem_support_iff]; intro h0; simp [h0] at hm
    refine le_trans (le_of_eq ?_) (le_totalDegree this)
    rw [Finsupp.sum_add_index' (by simp) (by simp), Finsupp.sum_single_index rfl]
  obtain ⟨m, hm0⟩ := ne_zero_iff.mp h
  have hpos : 0 < p.totalDegree := lt_of_lt_of_le Nat.zero_lt_one
    (le_trans (Nat.le_add_left _ _) (hm m (mem_support_iff.mpr hm0)))
  rw [totalDegree, Finset.sup_lt_iff hpos]
  exact fun m hm' => Nat.lt_of_succ_le (hm m hm')

theorem fEqAlgebraMap {σ R : Type*} [CommRing R] [IsDomain R] [CharZero R] {p : MvPolynomial σ R}
    (h : ∀ i, pderiv i p = 0) : p = C (p.coeff 0) := by
  classical
  ext m
  by_cases hm : m = 0
  · simp [hm]
  obtain ⟨i, hi⟩ : ∃ i, m i ≠ 0 := by
    by_contra h'; push Not at h'; exact hm (Finsupp.ext h')
  have hc : p.coeff (m - Finsupp.single i 1 + Finsupp.single i 1) * (((m - Finsupp.single i 1 : σ →₀ ℕ) i : R) + 1) = 0 := by
    have := congrArg (fun q => q.coeff (m - Finsupp.single i 1)) (h i)
    simp only [coeff_pderiv] at this
    rw [this]; rfl
  have hmi : m - Finsupp.single i 1 + Finsupp.single i 1 = m := by
    ext j
    by_cases hj : j = i
    · subst hj; simp; omega
    · simp [Ne.symm hj]
  rw [hmi] at hc
  rw [coeff_C]
  simp only [Ne.symm hm, ↓reduceIte]
  exact (mul_eq_zero.mp hc).resolve_right (by norm_cast)

theorem aevalIdentity_69 {σ K : Type*} [CommRing K] [Algebra ℚ K] (x : σ → K) (f : MvPolynomial σ ℤ) :
    aeval x (map (Int.castRingHom ℚ) f) = aeval x f := by
  induction f using MvPolynomial.induction_on with
  | C n => simp
  | add f f' h h' => simp [h, h']
  | mul_X f i h => simp [h]

section Main

variable {ι : Type} [Fintype ι] [DecidableEq ι] (T : Finset ι) (ρ : ι → MvPolynomial ι ℤ)

def equations : Ideal (MvPolynomial ι ℚ) :=
  Ideal.span (Set.range fun i : {i // i ∉ T} => map (Int.castRingHom ℚ) (ρ i.1))

def matrixDependent : Matrix {i // i ∉ T} {i // i ∉ T} (MvPolynomial ι ℚ) :=
  Matrix.of fun i l => pderiv l.1 (map (Int.castRingHom ℚ) (ρ i.1))

def matrixIdentity_53 (t : ι) : Derivation ℚ (MvPolynomial ι ℚ) (MvPolynomial ι ℚ) :=
  (matrixDependent T ρ).det • pderiv t -
    ∑ l, Matrix.mulVec (matrixDependent T ρ).adjugate (fun k => pderiv t (map (Int.castRingHom ℚ) (ρ k.1))) l • pderiv l.1

theorem matrixIdentityEqMatrixDependent (t : ι) (p : MvPolynomial ι ℚ) : matrixIdentity_53 T ρ t p = (matrixDependent T ρ).det * pderiv t p -
    ∑ l, Matrix.mulVec (matrixDependent T ρ).adjugate (fun k => pderiv t (map (Int.castRingHom ℚ) (ρ k.1))) l * pderiv l.1 p := by
  have hs : ∀ (f : {i // i ∉ T} → Derivation ℚ (MvPolynomial ι ℚ) (MvPolynomial ι ℚ)),
      (∑ l, f l) p = ∑ l, f l p := fun f => by
    rw [← Derivation.coeFn_coe, Derivation.coe_sum_linearMap]
    simp
  rw [matrixIdentity_53, Derivation.sub_apply, Derivation.smul_apply, hs]
  simp only [Derivation.smul_apply, smul_eq_mul]

theorem matrixIdentityEqZero_7 (t : ι) (i : {i // i ∉ T}) : matrixIdentity_53 T ρ t (map (Int.castRingHom ℚ) (ρ i.1)) = 0 := by
  set c : {i // i ∉ T} → MvPolynomial ι ℚ := fun k => pderiv t (map (Int.castRingHom ℚ) (ρ k.1))
  have h : Matrix.mulVec (matrixDependent T ρ) (Matrix.mulVec (matrixDependent T ρ).adjugate c) = (matrixDependent T ρ).det • c := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_adjugate, Matrix.smul_mulVec, Matrix.one_mulVec]
  have hi := congrFun h i
  simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at hi
  rw [matrixIdentityEqMatrixDependent, sub_eq_zero]
  simp only [Matrix.mulVec, dotProduct] at hi ⊢
  rw [← hi]
  refine Finset.sum_congr rfl fun l _ => ?_
  simp [matrixDependent, c, mul_comm]

theorem matrixIdentityMemEquations (t : ι) (b : MvPolynomial ι ℚ) (hb : b ∈ equations T ρ) : matrixIdentity_53 T ρ t b ∈ equations T ρ :=
  derivMemSubmodule _ _ (by rintro _ ⟨i, rfl⟩; exact matrixIdentityEqZero_7 T ρ t i) b hb

theorem matrixIdentityEqMatrixDependent_2 (t : T) (q : MvPolynomial T ℚ) :
    matrixIdentity_53 T ρ t (rename Subtype.val q) = (matrixDependent T ρ).det * rename Subtype.val (pderiv t q) := by
  have h0 : ∀ l : {i // i ∉ T}, pderiv l.1 (rename Subtype.val q) = 0 := fun l => by
    apply pderiv_eq_zero_of_notMem_vars
    intro hl
    obtain ⟨s, -, hs⟩ := Finset.mem_image.mp (vars_rename _ _ hl)
    exact l.2 (hs ▸ s.2)
  rw [matrixIdentityEqMatrixDependent, pderiv_rename Subtype.val_injective]
  simp [h0]

theorem pEqZero_57 {q : Ideal (MvPolynomial ι ℚ)} (hq : q ∈ (equations T ρ).minimalPrimes)
    (hΔ : (matrixDependent T ρ).det ∉ q) (p : MvPolynomial T ℚ) (hp : rename Subtype.val p ∈ q) : p = 0 := by
  have := hq.1.1
  have hD : ∀ t a, a ∈ q → matrixIdentity_53 T ρ t a ∈ q := fun t a ha => by
    obtain ⟨s, hs, n, h⟩ := powMemI hq ha
    exact qMembership_5 hq.1.2 _ (matrixIdentityMemEquations T ρ t) a n s hs h
  have hpd : ∀ p : MvPolynomial T ℚ, rename Subtype.val p ∈ q → ∀ t, rename Subtype.val (pderiv t p) ∈ q :=
    fun p hp t => by
      have := hD t _ hp
      rw [matrixIdentityEqMatrixDependent_2] at this
      exact (Ideal.IsPrime.mem_or_mem inferInstance this).resolve_left hΔ
  have hind : ∀ n (p : MvPolynomial T ℚ), p.totalDegree < n → rename Subtype.val p ∈ q → p = 0 := by
    intro n
    induction n with
    | zero => intro p h; omega
    | succ n ih =>
      intro p hdegImpl hp
      have h0 : ∀ t, pderiv t p = 0 := fun t => by
        by_contra hNeInProof
        exact hNeInProof (ih _ (by have := mvPolynomialLtTotalDegree hNeInProof; omega) (hpd p hp t))
      have hc := fEqAlgebraMap h0
      have e : rename Subtype.val p = C (p.coeff 0) := by
        nth_rewrite 1 [hc]
        simp
      rw [e] at hp
      have hc0 : p.coeff 0 = 0 := by
        by_contra hNeInProof
        exact Ideal.IsPrime.ne_top inferInstance
          (Ideal.eq_top_of_isUnit_mem _ hp ((isUnit_iff_ne_zero.mpr hNeInProof).map C))
      rw [hc, hc0, C_0]
  exact hind _ p (Nat.lt_succ_self _) hp


theorem aevalNeZero_10 {F : Type} [Field F] [CharZero F] {x : ι → F} (hx : AevalPderivCondition T ρ x) : aeval x (matrixDependent T ρ).det ≠ 0 := by
  rw [AlgHom.map_det]
  intro h0
  obtain ⟨v, hvImpl, hZInProof⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
  let v' : ι → F := fun l => if h : l ∈ T then 0 else v ⟨l, h⟩
  have hv' := hx.2 v' (fun l hl => by simp [v', hl]) fun i hi => by
    rw [← Fintype.sum_subtype_add_sum_subtype (· ∈ T)]
    have h1 : ∑ l : {l // l ∈ T}, v' l * aeval x (pderiv l.1 (ρ i)) = 0 :=
      Finset.sum_eq_zero fun l _ => by simp [v', l.2]
    have h2 : ∑ l : {l // l ∉ T}, v' l * aeval x (pderiv l.1 (ρ i)) = 0 := by
      have := congrFun hZInProof ⟨i, hi⟩
      simp only [Matrix.mulVec, dotProduct, AlgHom.mapMatrix_apply, Matrix.map_apply, matrixDependent, Matrix.of_apply,
        pderiv_map, aevalIdentity_69, Pi.zero_apply] at this
      rw [← this]
      refine Finset.sum_congr rfl fun l _ => ?_
      simp [v', l.2, mul_comm]
    have h3 := congrArg₂ (fun a b : F => a + b) h1 h2
    simp only [add_zero] at h3
    convert h3
  apply hvImpl
  ext l
  simpa [v', l.2] using congrFun hv' l.1

end Main

theorem aevalIdentity_436 {σ K : Type*} [CommRing K] [Algebra ℚ K] (ψ : MvPolynomial σ ℚ →+* K)
    (p : MvPolynomial σ ℚ) : aeval (ψ ∘ X) p = ψ p := by
  have : (aeval (ψ ∘ X)).toRingHom = ψ := ringHom_ext (fun r =>
    RingHom.congr_fun (RingHom.ext_rat ((aeval (ψ ∘ X)).toRingHom.comp C) (ψ.comp C)) r) fun i => by simp
  exact RingHom.congr_fun this p

theorem aevalEqCastRingHom_2 {σ K : Type*} [CommRing K] [Algebra ℚ K] (ψ : MvPolynomial σ ℚ →+* K)
    (f : MvPolynomial σ ℤ) : aeval (ψ ∘ X) f = ψ (map (Int.castRingHom ℚ) f) := by
  rw [← aevalIdentity_69, aevalIdentity_436]

end CharZeroMvPolynomialCondition_5

open CharZeroMvPolynomialCondition_5 in
theorem ringHomKer : CharZeroMvPolynomialCondition_5 := by
  intro ι F _ _ _ T ρ x hx
  classical
  let P : Ideal (MvPolynomial ι ℚ) := RingHom.ker (aeval x : MvPolynomial ι ℚ →ₐ[ℚ] F)
  have : P.IsPrime := RingHom.ker_isPrime _
  have hIP : equations T ρ ≤ P := Ideal.span_le.mpr (by
    rintro _ ⟨i, rfl⟩
    simp [P, RingHom.mem_ker, aevalIdentity_69, hx.1 i.1 i.2])
  obtain ⟨q, hq, hqPImpl⟩ := Ideal.exists_minimalPrimes_le hIP
  have := hq.1.1
  have hΔ : (matrixDependent T ρ).det ∉ q := fun h => aevalNeZero_10 T ρ hx (hqPImpl h)
  let K := FractionRing (MvPolynomial ι ℚ ⧸ q)
  let ψ : MvPolynomial ι ℚ →+* K := (algebraMap (MvPolynomial ι ℚ ⧸ q) K).comp (Ideal.Quotient.mk q)
  have hψ : ∀ p, ψ p = 0 ↔ p ∈ q := fun p => by
    simp [ψ, Ideal.Quotient.eq_zero_iff_mem]
  have hK : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ K).injective
  refine ⟨K, inferInstance, hK, ψ ∘ X, ?_, ?_, ?_, ?_⟩
  · have hmem : ∀ p, ψ p ∈ gen (ψ ∘ X) := fun p => by
      rw [← aevalIdentity_436]
      induction p using MvPolynomial.induction_on with
      | C r => simp
      | add p p' h h' => simpa using add_mem h h'
      | mul_X p i h => simpa using mul_mem h (IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩)
    rw [eq_top_iff]
    intro z _
    obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := MvPolynomial ι ℚ ⧸ q) z
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
    exact div_mem (hmem a) (hmem b)
  · intro f hf
    rw [aevalEqCastRingHom_2, hψ] at hf
    have := hqPImpl hf
    rwa [RingHom.mem_ker, aevalIdentity_69] at this
  · intro i hi
    rw [aevalEqCastRingHom_2, hψ]
    exact hq.1.2 (Ideal.subset_span ⟨⟨i, hi⟩, rfl⟩)
  · rw [algebraicIndependent_iff]
    intro p hp
    refine pEqZero_57 T ρ hq hΔ p ?_
    rw [← hψ, ← aevalIdentity_436, aeval_rename]
    exact hp

end Arithmetic.V.EffectiveForm.Field
