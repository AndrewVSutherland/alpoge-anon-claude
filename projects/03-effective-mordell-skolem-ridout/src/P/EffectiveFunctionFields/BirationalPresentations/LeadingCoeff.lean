module
public import P.EffectiveFunctionFields.BirationalPresentations.HeightTransfer
public import P.EffectiveFunctionFields.DivisorialForms.BoundedDegree
public import P.EffectiveFunctionFields.DivisorialForms.IterateIterateSuccApply

@[expose] public section

noncomputable section

namespace Arithmetic.CurveReduction.EffectiveFormImpl
open MvPolynomial Arithmetic.V.EffectiveForm
open Fintype (card)

section Laws
variable {σ τ : Type} {g g' : ℕ} {P Q : MvPolynomial σ ℤ}

private theorem boundedDegree (h : g ≤ g') (hP : Bounded g P) : Bounded g' P :=
  (boundedDegree_2 σ σ g g' P P).1 h hP

private theorem boundedDegreeMvPolynomial_3 : Bounded g (0 : MvPolynomial σ ℤ) :=
  (boundedDegree_2 σ σ g g 0 0).2.1

private theorem boundedDegreeMvPolynomial_2 : Bounded g (1 : MvPolynomial σ ℤ) := by
  simpa using (boundedDegree_2 σ σ g g 0 0).2.2.2.1 1 Nat.one_le_two_pow

private theorem boundedDegreeMvPolynomial (hg : 1 ≤ g) (i : σ) : Bounded g (X i : MvPolynomial σ ℤ) :=
  boundedDegree hg ((boundedDegree_2 σ σ g g 0 0).2.2.1 i)

private theorem boundedDegree_5 (hP : Bounded g P) : Bounded g (-P) :=
  (boundedDegree_2 σ σ g g P P).2.2.2.2.1 hP

private theorem boundedDegree_3 (hP : Bounded g P) (hQ : Bounded g' Q) : Bounded (g + g') (P * Q) :=
  (boundedDegree_2 σ σ g g' P Q).2.2.2.2.2.2.1 hP hQ

private theorem boundedDegree_4 (hP : Bounded g P) (k : ℕ) : Bounded (k * g) (P ^ k) :=
  (boundedDegree_2 σ σ g g P P).2.2.2.2.2.2.2.1 hP k

private theorem boundedDegreeRename (f : σ → τ) (hP : Bounded g P) : Bounded g (rename f P) :=
  (boundedDegree_2 σ τ g g P P).2.2.2.2.2.2.2.2.2.1 hP f

private theorem aevalLeSupportCoeff (hP : Bounded g P) (f : σ → MvPolynomial τ ℤ)
    (hf : ∀ i, Bounded g' (f i)) : Bounded (g + g * g') (aeval f P) :=
  (boundedDegree_2 σ τ g g' P P).2.2.2.2.2.2.2.2.2.2.2.1 hP f hf

private theorem boundedDegreeMembership_2 (s : Finset τ) (f : τ → MvPolynomial σ ℤ)
    (hf : ∀ i ∈ s, Bounded g (f i)) : Bounded (g + s.card) (∑ i ∈ s, f i) :=
  ((boundedDegree_2 σ τ g g 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 s f hf).1

private theorem boundedDegreeMembership_3 (s : Finset τ) (f : τ → MvPolynomial σ ℤ)
    (hf : ∀ i ∈ s, Bounded g (f i)) : Bounded (s.card * g) (∏ i ∈ s, f i) :=
  ((boundedDegree_2 σ τ g g 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 s f hf).2

end Laws

section modelInProof_53
variable {σ τ : Type}

private theorem polynomialDerivative {b : ℕ} {ν : Polynomial (MvPolynomial σ ℤ)}
    (h : NatDegreeBoundedDegreeCondition b ν) : NatDegreeBoundedDegreeCondition (2 * b) (Polynomial.derivative ν) := by
  refine ⟨(Polynomial.natDegree_derivative_le ν).trans (by have := h.1; omega), fun k => ?_⟩
  rw [Polynomial.coeff_derivative]
  by_cases hk : k + 1 ≤ ν.natDegree
  · have hC : Bounded b (C ((k + 1 : ℕ) : ℤ) : MvPolynomial σ ℤ) :=
      (boundedDegree_2 σ σ b b 0 0).2.2.2.1 _ (by
        rw [Int.natAbs_natCast]; exact (hk.trans h.1).trans Nat.lt_two_pow_self.le)
    simpa [two_mul] using boundedDegree_3 (h.2 (k + 1)) hC
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), zero_mul]
    exact boundedDegreeMvPolynomial_3

private theorem polynomialMvPolynomial_37 {b : ℕ} {r : MvPolynomial σ ℤ} (hb : 1 ≤ b) (hr : Bounded b r) :
    NatDegreeBoundedDegreeCondition b (Polynomial.X - Polynomial.C r) := by
  refine ⟨(Polynomial.natDegree_X_sub_C_le r).trans hb, fun k => ?_⟩
  rcases k with _ | _ | k
  · simpa using boundedDegree_5 hr
  · simpa using (boundedDegreeMvPolynomial_2 : Bounded b (1 : MvPolynomial σ ℤ))
  · simpa [Polynomial.coeff_X, Polynomial.coeff_C] using
      (boundedDegreeMvPolynomial_3 : Bounded b (0 : MvPolynomial σ ℤ))

private theorem boundedDegreeGtMvPolynomial {ι : Type} {b : ℕ} {ν : Polynomial (MvPolynomial τ ℤ)}
    (hν : NatDegreeBoundedDegreeCondition b ν) {a : τ → MvPolynomial ι ℤ} (ha : ∀ i, Bounded b (a i))
    {y : MvPolynomial ι ℤ} (hy : Bounded b y) : Bounded ((b + 2) ^ 3) (evalAeval a y ν) := by
  unfold evalAeval
  rw [Polynomial.eval₂_eq_sum_range]
  refine boundedDegree ?_ (boundedDegreeMembership_2 _ _ fun k hk =>
    boundedDegree (g' := b + b * b + b * b) ?_ (boundedDegree_3 (aevalLeSupportCoeff (hν.2 k) a ha)
      (boundedDegree_4 hy k)))
  · have := hν.1
    simp only [Finset.card_range]
    nlinarith
  · have := (Finset.mem_range.1 hk).trans_le (Nat.succ_le_succ hν.1)
    have : k * b ≤ b * b := Nat.mul_le_mul_right b (by omega)
    omega

private theorem aevalIdentity_334 {ι R : Type} [CommRing R] (x : ι → R) (a : τ → MvPolynomial ι ℤ)
    (y : MvPolynomial ι ℤ) (ν : Polynomial (MvPolynomial τ ℤ)) :
    aeval x (evalAeval a y ν) = evalAeval (fun i => aeval x (a i)) (aeval x y) ν := by
  unfold evalAeval
  rw [← AlgHom.coe_toRingHom, Polynomial.hom_eval₂]
  congr 1
  ext <;> simp

private theorem polynomialEqPow_7 {R : Type} [CommRing R] (w : τ → R) (z : R) (r : ℕ)
    (χ : Polynomial (MvPolynomial τ ℤ)) :
    evalAeval w z (Polynomial.X ^ r * χ) = z ^ r * evalAeval w z χ := by
  simp [evalAeval]

private theorem pEqPolynomial {R : Type} [CommRing R] [IsDomain R] (p : Polynomial R)
    (hp : p ≠ 0) :
    ∃ p' : Polynomial R, p = Polynomial.X ^ p.natTrailingDegree * p' ∧ p'.coeff 0 ≠ 0 ∧
      p'.natDegree ≤ p.natDegree ∧ ∀ k, p'.coeff k = p.coeff (k + p.natTrailingDegree) := by
  set r := p.natTrailingDegree
  obtain ⟨p', hp'⟩ := Polynomial.X_pow_dvd_iff.2 fun d hd =>
    Polynomial.coeff_eq_zero_of_lt_natTrailingDegree (p := p) hd
  have hc : ∀ k, p'.coeff k = p.coeff (k + r) := fun k => by
    rw [hp', Polynomial.coeff_X_pow_mul]
  have h0 : p' ≠ 0 := by rintro rfl; exact hp (by simpa using hp')
  refine ⟨p', hp', ?_, ?_, hc⟩
  · rw [hc, zero_add]
    exact Polynomial.trailingCoeff_nonzero_iff_nonzero.2 hp
  · conv_rhs => rw [hp']
    rw [Polynomial.natDegree_mul (pow_ne_zero _ Polynomial.X_ne_zero) h0]
    omega

end modelInProof_53

theorem leadingCoeffInProof : WittVectorCondition_7 := by
  intro G G' hG skelInProof_2 valuationCondition_92 naturalInProof_44 ι F _ _ _ _ g S D t T hι hS hD hSt hDt oneLeExpExp
  classical
  set w : T → F := fun i => t i
  choose ν zMod_272 hSqrtIdentity_5 hLogEqBy_103 hMulEqNNReal natTrailingDegreeInProof_2 using fun l : {l // l ∉ T} => valuationCondition_92 T F g w (t l) (oneLeExpExp l.1 l.2)
  have hlc : ∀ l, (ν l).leadingCoeff ≠ 0 := fun l h => hLogEqBy_103 l (by rw [h, map_zero])
  obtain ⟨s, hs, hsS⟩ := naturalInProof_44 ι g hι
  set Q := s.filter (· ∈ S)
  have hAddLeS : ∀ q, q ∈ S → q ∈ Q := fun q h => Finset.mem_filter.2 ⟨hsS q (hS q h), h⟩
  let split : ι → {l // l ∉ T} ⊕ T := fun l => if h : l ∈ T then .inr ⟨l, h⟩ else .inl ⟨l, h⟩
  have hsplit : ∀ {R : Type} (x : ι → R),
      Sum.elim (fun l : {l // l ∉ T} => x l) (fun i : T => x i) ∘ split = x := by
    intro R x; funext l; simp only [Function.comp, split]; split_ifs <;> rfl
  have hDerivativeIdentity_2 : g ≤ G g := (hG.1.valuationStrictBound_2 g).le
  have hβ : card {l // l ∉ T} ≤ g := (Fintype.card_subtype_le _).trans hι
  choose χ e hSpanBoundEqBy hErase_3 hAdjoinRootEqCoeff using fun q : Q => skelInProof_2 T {l // l ∉ T} (G g) ν
    (Polynomial.X - Polynomial.C (rename split q.1)) (hβ.trans hDerivativeIdentity_2) (fun l => ⟨zMod_272 l, hSqrtIdentity_5 l⟩)
    (polynomialMvPolynomial_37 (by have := hG.1.valuationStrictBound_2 g; omega)
      (boundedDegree hDerivativeIdentity_2 (boundedDegreeRename split (hS q.1 (Finset.mem_filter.1 q.2).2))))
    (Polynomial.monic_X_sub_C _)
  have hValueEqZero_20 : ∀ q, χ q ≠ 0 := fun q h => by
    have := hErase_3 q
    rw [h, Polynomial.leadingCoeff_zero] at this
    exact pow_ne_zero _ (Finset.prod_ne_zero_iff.2 fun l _ => hlc l) this.symm
  choose χ' hNormEqCard hDerivEqBy natTrailingDegreeInProof_4 natTrailingDegreeInProof_5 using fun q => pEqPolynomial (χ q) (hValueEqZero_20 q)
  by_cases hex : ∃ q, aeval w ((χ' q).coeff 0) = 0
  · obtain ⟨q, hq⟩ := hex
    refine .inr ⟨_, hDerivEqBy q, boundedDegree (hG.le (i := 2) le_rfl (by norm_num)) ?_, hq⟩
    rw [natTrailingDegreeInProof_5]
    exact (hSpanBoundEqBy q).2 _
  simp only [not_exists] at hex
  have hrel : ∀ {R : Type} [CommRing R] (x : ι → R) (l : {l // l ∉ T}),
      aeval x (evalAeval (fun i : T => X i.1) (X l.1) (ν l)) =
        evalAeval (fun i : T => x i) (x l) (ν l) :=
    fun x l => by rw [aevalIdentity_334]; simp only [aeval_X]
  let f : Q → MvPolynomial ι ℤ := fun q => evalAeval (fun i : T => X i.1) q.1 (χ' q)
  let hEqInProof_69 : NormedAddCommGroupInnerProduct ι := ⟨T, ν, 0⟩
  refine .inl ⟨⟨T, ν, D * hEqInProof_69.lead * hEqInProof_69.arithmeticEqMvPolynomial * ∏ q, f q⟩, ?_, ?_⟩
  · have liftInProof_38 : G g ≤ G' g := hG.le (i := 1) le_rfl (by norm_num)
    refine ⟨hG.le (i := 0) hι (by norm_num), fun l => ⟨(zMod_272 l).1.trans liftInProof_38,
      fun k => boundedDegree liftInProof_38 ((zMod_272 l).2 k)⟩, hSqrtIdentity_5, ?_, (dvd_mul_left _ _).mul_right _,
      ((dvd_mul_left _ _).mul_right _).mul_right _⟩
    have h1 : 1 ≤ 2 * G g := by have := hG.1.valuationStrictBound_2 g; omega
    have h2 : g ≤ G (G g) := hDerivativeIdentity_2.trans (hG.1.valuationStrictBound_2 _).le
    have hlead : Bounded (card {l // l ∉ T} * G g) hEqInProof_69.lead := by
      have := boundedDegreeMembership_3 Finset.univ _ fun l _ =>
        boundedDegreeRename Subtype.val ((zMod_272 l).2 (ν l).natDegree)
      rwa [Finset.card_univ] at this
    have hjacImpl : Bounded (card {l // l ∉ T} * (2 * G g + 2) ^ 3) hEqInProof_69.arithmeticEqMvPolynomial := by
      have := boundedDegreeMembership_3 Finset.univ _ fun l _ =>
        boundedDegreeGtMvPolynomial (polynomialDerivative (zMod_272 l)) (fun i => boundedDegreeMvPolynomial (σ := ι) h1 i.1)
          (boundedDegreeMvPolynomial h1 l.1)
      rwa [Finset.card_univ] at this
    have hprodImpl : Bounded (Q.card * (G (G g) + 2) ^ 3) (∏ q, f q) := by
      have := boundedDegreeMembership_3 Finset.univ f fun q _ => boundedDegreeGtMvPolynomial
        ⟨(natTrailingDegreeInProof_4 q).trans (hSpanBoundEqBy q).1, fun k => by rw [natTrailingDegreeInProof_5]; exact (hSpanBoundEqBy q).2 _⟩
        (fun i => boundedDegreeMvPolynomial (σ := ι) (by have := hG.1.valuationStrictBound_2 (G g); omega) i.1)
        (boundedDegree h2 (hS q.1 (Finset.mem_filter.1 q.2).2))
      rwa [Finset.card_univ, Fintype.card_coe] at this
    refine boundedDegree (hG.le (i := 5) ?_ (by norm_num))
      (boundedDegree_3 (boundedDegree_3 (boundedDegree_3 hD hlead) hjacImpl) hprodImpl)
    set K := G^[3] g
    have hPowEqLeTrans_2 := hG.1.powBoundInProof_7 g
    have hA : (2 * G g + 2) ^ 3 ≤ K := hG.1.powBoundInProof_33 (i := 2)
      (by have : G g + G g ≤ G^[2] g := hG.1.add_memInProof (i := 1) le_rfl le_rfl; omega)
      (by omega)
    have hB : (G (G g) + 2) ^ 3 ≤ K := hG.1.powBoundInProof_33 (i := 2) le_rfl (by omega)
    have hToNatIdentity : g ≤ K := hG.1.bLePow 3 g
    have hGK : G g ≤ K := hG.1.powLeSize (i := 1) (by norm_num) le_rfl
    have hCoeffMembership : Q.card ≤ K := (Finset.card_filter_le _ _).trans (hs.trans hGK)
    have hKInclusion : 4 * (K * K) ≤ G^[5] g :=
      hG.1.mulLeMax (hG.1.up (le_trans (by norm_num) hPowEqLeTrans_2) (by norm_num)) (hG.1.mulLeMax le_rfl le_rfl)
    have := Nat.le_mul_self K
    have := Nat.mul_le_mul (hβ.trans hToNatIdentity) hGK
    have := Nat.mul_le_mul (hβ.trans hToNatIdentity) hA
    have := Nat.mul_le_mul hCoeffMembership hB
    omega
  · refine ⟨?_, ?_, ((dvd_mul_right D _).mul_right _).mul_right _, ?_⟩
    · rintro _ ⟨l, rfl⟩
      exact (hrel t l).trans (hMulEqNNReal l)
    · simp only [map_mul]
      refine mul_ne_zero (mul_ne_zero (mul_ne_zero hDt ?_) ?_) ?_
      · change aeval t (∏ l, rename Subtype.val (ν l).leadingCoeff) ≠ 0
        rw [map_prod]
        exact Finset.prod_ne_zero_iff.2 fun l _ => by rw [aeval_rename]; exact hLogEqBy_103 l
      · change aeval t (∏ l, evalAeval (fun i : T => X i.1) (X l.1)
          (Polynomial.derivative (ν l))) ≠ 0
        rw [map_prod]
        exact Finset.prod_ne_zero_iff.2 fun l _ => by
          rw [aevalIdentity_334]; simpa only [aeval_X] using natTrailingDegreeInProof_2 l
      · rw [map_prod]
        refine Finset.prod_ne_zero_iff.2 fun q _ => ?_
        change aeval t (evalAeval _ q.1 (χ' q)) ≠ 0
        rw [aevalIdentity_334, hSt q.1 (Finset.mem_filter.1 q.2).2]
        simp only [aeval_X]
        rw [evalAeval, Polynomial.eval₂_at_zero]
        exact hex q
    · intro R _ _ x hx hE q hq
      let q' : Q := ⟨q, hAddLeS q hq⟩
      rw [map_mul, map_prod] at hE
      have hf := Finset.prod_ne_zero_iff.1 (right_ne_zero_of_mul hE) q' (Finset.mem_univ _)
      have hz := hAdjoinRootEqCoeff q' R (fun i : T => x i) (fun l => x l) (aeval x q)
        (fun l => (hrel x l).symm.trans (hx _ ⟨l, rfl⟩)) (by
          simp only [evalAeval, AlgHom.toRingHom_eq_coe, Polynomial.eval₂_sub, Polynomial.eval₂_X,
            Polynomial.eval₂_C, RingHom.coe_coe, aeval_rename, hsplit]
          exact sub_self _)
      rw [hNormEqCard q', polynomialEqPow_7] at hz
      rw [aevalIdentity_334] at hf
      simp only [aeval_X] at hf
      exact eq_zero_of_pow_eq_zero ((mul_eq_zero.1 hz).resolve_right hf)

end Arithmetic.CurveReduction.EffectiveFormImpl
