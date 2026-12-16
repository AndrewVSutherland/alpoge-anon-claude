module
public import P.EffectiveFunctionFields.BirationalPresentations.HeightTransfer
import P.EffectiveFunctionFields.DivisorialForms.IterateIterateSuccApply
import P.EffectiveFunctionFields.DivisorialForms.BoundedDegree

@[expose] public section

namespace Arithmetic.CurveReduction.EffectiveFormImpl
open MvPolynomial Arithmetic.V.EffectiveForm

private theorem aevalEqEvalAeval {μ R : Type} [CommRing R] (x : Option μ → R)
    (q : MvPolynomial (Option μ) ℤ) :
    aeval x q = evalAeval (x ∘ some) (x none) (optionEquivLeft ℤ μ q) := by
  induction q using MvPolynomial.induction_on with
  | C a =>
    simp only [evalAeval, optionEquivLeft_C, Polynomial.eval₂_C, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe, aeval_C]
  | add p q hp hq => simp only [map_add, hp, hq, evalAeval, Polynomial.eval₂_add]
  | mul_X p o hp =>
    cases o <;> simp [hp, evalAeval, optionEquivLeft_X_none, optionEquivLeft_X_some]

private theorem aevalEqOptionEquivLeft_11 {μ R K : Type} [CommRing R] [CommRing K] (π : R →+* K)
    (x : Option μ → R) (q : MvPolynomial (Option μ) ℤ) :
    π (aeval x q) =
      ((optionEquivLeft ℤ μ q).map (π.comp (aeval (x ∘ some)).toRingHom)).eval (π (x none)) := by
  rw [aevalEqEvalAeval, evalAeval, Polynomial.hom_eval₂, Polynomial.eval_map]

private theorem evalAevalEqRange {τ R : Type} [CommRing R] (w : τ → R) (x : R)
    (ν : Polynomial (MvPolynomial τ ℤ)) :
    evalAeval w x ν = ∑ k ∈ Finset.range (ν.natDegree + 1), aeval w (ν.coeff k) * x ^ k :=
  Polynomial.eval₂_eq_sum_range _ _

private theorem aevalNeZero_43 {τ R : Type} [CommRing R] {w : τ → R} {x : R}
    {ν : Polynomial (MvPolynomial τ ℤ)} (h : evalAeval w x ν ≠ 0) :
    ∃ k, aeval w (ν.coeff k) ≠ 0 := by
  by_contra! h'
  exact h (by simp [evalAevalEqRange, h'])

open Polynomial in
private theorem evalIdentity_405 {K : Type} [Field K] [IsAlgClosed K] {ν P q r c : K[X]}
    (hν : ν ≠ 0) (hr : r ≠ 0) (hdegImpl : r.natDegree < ν.natDegree)
    (h : c * P ^ ν.natDegree = q * ν + r) : ∃ a, ν.eval a = 0 ∧ P.eval a ≠ 0 := by
  classical
  by_contra! hallImpl
  have hdvd : ν ∣ P ^ ν.natDegree := by
    rcases eq_or_ne P 0 with hP | hP
    · rw [hP, zero_pow (by omega)]
      exact dvd_zero _
    conv_lhs =>
      rw [← C_leadingCoeff_mul_prod_multiset_X_sub_C (p := ν) IsAlgClosed.card_roots_eq_natDegree]
    rw [(isUnit_C.mpr (leadingCoeff_ne_zero.mpr hν).isUnit).mul_left_dvd,
      Multiset.prod_X_sub_C_dvd_iff_le_roots (pow_ne_zero _ hP), roots_pow, Multiset.le_iff_count]
    intro a
    rcases Nat.eq_zero_or_pos (ν.roots.count a) with h0 | hpos
    · simp [h0]
    have oneLeExpExp : P.eval a = 0 := hallImpl a (Multiset.count_pos.mp hpos |> (mem_roots hν).mp)
    have : 1 ≤ P.roots.count a := Multiset.count_pos.mpr ((mem_roots hP).mpr oneLeExpExp)
    calc ν.roots.count a ≤ ν.roots.card := Multiset.count_le_card _ _
      _ = ν.natDegree := IsAlgClosed.card_roots_eq_natDegree
      _ ≤ (ν.natDegree • P.roots).count a := by rw [Multiset.count_nsmul]; nlinarith
  have argumentInProof_7 : ν ∣ r := by
    rw [show r = c * P ^ ν.natDegree - q * ν by rw [h]; ring]
    exact dvd_sub (dvd_mul_of_dvd_right hdvd c) (dvd_mul_left ν q)
  exact hr (eq_zero_of_dvd_of_natDegree_lt argumentInProof_7 hdegImpl)

section PairFilterLogUpdateCommData
variable {σ : Type}

private theorem boundedDegree {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g') (hP : Bounded g P) :
    Bounded g' P :=
  (boundedDegree_2 σ σ g g' P P).1 h hP

private theorem boundedDegree_7 {g g' : ℕ} {q : Polynomial (MvPolynomial σ ℤ)} (h : g ≤ g')
    (hq : NatDegreeBoundedDegreeCondition g q) : NatDegreeBoundedDegreeCondition g' q :=
  ⟨hq.1.trans h, fun k => boundedDegree h (hq.2 k)⟩

private theorem boundedDegreeMvPolynomial_3 (g : ℕ) : Bounded g (0 : MvPolynomial σ ℤ) :=
  (boundedDegree_2 σ σ g g 0 0).2.1

private theorem boundedDegreeMvPolynomial_2 (g : ℕ) : Bounded g (1 : MvPolynomial σ ℤ) := by
  simpa using (boundedDegree_2 σ σ g g 0 0).2.2.2.1 1 (Nat.one_le_two_pow)

private theorem boundedDegree_5 {g : ℕ} {P : MvPolynomial σ ℤ} (hP : Bounded g P) : Bounded g (-P) :=
  (boundedDegree_2 σ σ g g P P).2.2.2.2.1 hP

private theorem boundedDegree_3 {g g' : ℕ} {P Q : MvPolynomial σ ℤ} (hP : Bounded g P)
    (hQ : Bounded g' Q) : Bounded (g + g') (P * Q) :=
  (boundedDegree_2 σ σ g g' P Q).2.2.2.2.2.2.1 hP hQ

private theorem boundedDegree_4 {g : ℕ} {P : MvPolynomial σ ℤ} (hP : Bounded g P) (k : ℕ) :
    Bounded (k * g) (P ^ k) :=
  (boundedDegree_2 σ σ g g P P).2.2.2.2.2.2.2.1 hP k

private theorem boundedDegreeRename {τ : Type} {g : ℕ} {P : MvPolynomial σ ℤ} (hP : Bounded g P)
    (f : σ → τ) : Bounded g (rename f P) :=
  (boundedDegree_2 σ τ g g P P).2.2.2.2.2.2.2.2.2.1 hP f

private theorem boundedDegreeMembership_5 {τ : Type} {g : ℕ} (s : Finset τ) (f : τ → MvPolynomial σ ℤ)
    (hf : ∀ i ∈ s, Bounded g (f i)) :
    Bounded (g + s.card) (∑ i ∈ s, f i) ∧ Bounded (s.card * g) (∏ i ∈ s, f i) :=
  (boundedDegree_2 σ τ g g 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 s f hf

private theorem optionEquivLeftInProof {g : ℕ} {R : MvPolynomial (Option σ) ℤ}
    (hR : Bounded g R) : NatDegreeBoundedDegreeCondition g (optionEquivLeft ℤ σ R) :=
  (boundedDegree_2 σ σ g g 0 0).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 R hR

private theorem boundedDegreeOptionEquivLeft_5 {g : ℕ} {q : Polynomial (MvPolynomial σ ℤ)}
    (hq : NatDegreeBoundedDegreeCondition g q) : Bounded (2 * g + 1) ((optionEquivLeft ℤ σ).symm q) :=
  (boundedDegree_2 σ σ g g 0 0).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 _ (by simpa using hq)

private theorem polynomialDerivative {g : ℕ} {ν : Polynomial (MvPolynomial σ ℤ)}
    (hν : NatDegreeBoundedDegreeCondition g ν) : NatDegreeBoundedDegreeCondition (g + g) (Polynomial.derivative ν) := by
  refine ⟨(Polynomial.natDegree_derivative_le ν).trans (by have := hν.1; omega), fun k => ?_⟩
  rw [Polynomial.coeff_derivative]
  by_cases hk : k + 1 ≤ g
  · have hc : ((k : MvPolynomial σ ℤ) + 1) = C ((k + 1 : ℕ) : ℤ) := by simp
    rw [hc]
    exact boundedDegree_3 (hν.2 _) ((boundedDegree_2 σ σ g g 0 0).2.2.2.1 _
      (by rw [Int.natAbs_natCast]; exact hk.trans Nat.lt_two_pow_self.le))
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by have := hν.1; omega), zero_mul]
    exact boundedDegreeMvPolynomial_3 _

end PairFilterLogUpdateCommData

section MeasurableSpaceMeasureCondition_4
variable {μ F : Type} [Field F]

private def MvPolynomialBoundedDegreeCondition_27 (b : ℕ) (S : Set (MvPolynomial (Option μ) ℤ)) (D : MvPolynomial (Option μ) ℤ)
    (t : Option μ → F) : Prop :=
  ∃ (S' : Set (MvPolynomial μ ℤ)) (D' : MvPolynomial μ ℤ), BoundedDegreeCondition_7 b S' ∧ Bounded b D' ∧
    AevalCondition_7 S' (t ∘ some) ∧ aeval (t ∘ some) D' ≠ 0 ∧ ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K]
      [IsAlgClosed K] [CharP K p] (y : μ → WittVector p K), AevalConditionAevalCondition S' D' y →
        ∃ x, AevalConditionAevalCondition S D x ∧ x ∘ some = y

private theorem MvPolynomialBoundedDegreeCondition_27.mono {b b' : ℕ} {S : Set (MvPolynomial (Option μ) ℤ)}
    {D : MvPolynomial (Option μ) ℤ} {t : Option μ → F} (h : b ≤ b') :
    MvPolynomialBoundedDegreeCondition_27 b S D t → MvPolynomialBoundedDegreeCondition_27 b' S D t := by
  rintro ⟨S', D', hS', hD', hrestImpl⟩
  exact ⟨S', D', fun q hq => boundedDegree h (hS' q hq), boundedDegree h hD', hrestImpl⟩

private theorem optionEquivLeftCoeff_2 {g : ℕ} {S : Set (MvPolynomial (Option μ) ℤ)}
    {D : MvPolynomial (Option μ) ℤ} {t : Option μ → F} (hS : BoundedDegreeCondition_7 g S) (hD : Bounded g D)
    (hDt : aeval t D ≠ 0)
    (transcendentalAlgebraMap_9 : ∀ q ∈ S, ∀ k, aeval (t ∘ some) ((optionEquivLeft ℤ μ q).coeff k) = 0) :
    MvPolynomialBoundedDegreeCondition_27 g S D t := by
  obtain ⟨k₀, hk₀⟩ := aevalNeZero_43 (w := t ∘ some) (x := t none)
    (ν := optionEquivLeft ℤ μ D) (by rwa [← aevalEqEvalAeval])
  refine ⟨{c | ∃ q ∈ S, ∃ k, c = (optionEquivLeft ℤ μ q).coeff k},
    (optionEquivLeft ℤ μ D).coeff k₀, ?_, (optionEquivLeftInProof hD).2 k₀, ?_, hk₀, ?_⟩
  · rintro _ ⟨q, hq, k, rfl⟩
    exact (optionEquivLeftInProof (hS q hq)).2 k
  · rintro _ ⟨q, hq, k, rfl⟩
    exact transcendentalAlgebraMap_9 q hq k
  intro p _ K _ _ _ y ⟨hy0, hyDImpl⟩
  set φ : MvPolynomial μ ℤ →+* K := WittVector.constantCoeff.comp (aeval y).toRingHom
  have hP : (optionEquivLeft ℤ μ D).map φ ≠ 0 := fun h0 => hyDImpl <| by
    have h1 := congrArg (Polynomial.coeff · k₀) h0
    simp only [Polynomial.coeff_map, Polynomial.coeff_zero] at h1
    rw [← WittVector.constantCoeff_apply]
    exact h1
  obtain ⟨a, ha⟩ := Polynomial.exists_eval_ne_zero_of_natDegree_lt_card _ hP
    (Cardinal.natCast_lt_aleph0.trans_le (Cardinal.aleph0_le_mk K))
  refine ⟨fun o => o.elim (WittVector.teichmuller p a) y, ⟨fun q hq => ?_, ?_⟩, rfl⟩
  · rw [aevalEqEvalAeval, evalAevalEqRange]
    exact Finset.sum_eq_zero fun k _ => mul_eq_zero_of_left (hy0 _ ⟨q, hq, k, rfl⟩) _
  · rw [← WittVector.constantCoeff_apply, aevalEqOptionEquivLeft_11]
    convert ha using 2 <;> rfl

end MeasurableSpaceMeasureCondition_4

private theorem lamIffSubmodule_2 {μ F : Type} [Field F] {G : ℕ → ℕ} (hG : ValuationCondition G)
    (skelInProof_2 : InfiniteMvPolynomialCondition_2 G) {g : ℕ} {t : Option μ → F} {ν : Polynomial (MvPolynomial μ ℤ)}
    (hν : NatDegreeBoundedDegreeCondition (G g) ν) (hdegImpl : 0 < ν.natDegree) (hlc : aeval (t ∘ some) ν.leadingCoeff ≠ 0)
    {f : MvPolynomial (Option μ) ℤ} (hf : Bounded g f) (hft : aeval t f = 0) :
    ∃ (E : MvPolynomial (Option μ) ℤ) (L : Set (MvPolynomial μ ℤ)), Bounded (G^[5] g) E ∧
      BoundedDegreeCondition_7 (G^[2] g) L ∧ AevalCondition_7 L (t ∘ some) ∧ aeval t E ≠ 0 ∧
      ∀ (R : Type) [CommRing R] [IsDomain R] (x : Option μ → R), AevalCondition_7 L (x ∘ some) →
        evalAeval (x ∘ some) (x none) ν = 0 → aeval x E ≠ 0 → aeval x f = 0 := by
  classical
  obtain ⟨hlt, -, -, hmono, hstepImpl, -⟩ := iterateSuccPos G hG
  have hle : ∀ i j, i ≤ j → G^[i] g ≤ G^[j] g := fun i j h => hmono i j g g h le_rfl
  set e : Option μ → Unit ⊕ μ := fun o => o.elim (Sum.inl ()) Sum.inr
  set h : Polynomial (MvPolynomial (Unit ⊕ μ) ℤ) := Polynomial.X - Polynomial.C (rename e f)
  have hh : NatDegreeBoundedDegreeCondition (G g) h := by
    refine ⟨(Polynomial.natDegree_X_sub_C_le _).trans (by have := hlt g; omega), fun k => ?_⟩
    rcases k with _ | _ | k
    · simpa [h] using boundedDegree_5 (boundedDegreeRename (boundedDegree (hlt g).le hf) e)
    · simpa [h] using boundedDegreeMvPolynomial_2 (G g)
    · simpa [h, Polynomial.coeff_X, Polynomial.coeff_C] using boundedDegreeMvPolynomial_3 (G g)
  obtain ⟨χ, n, hχ, hDerivationEqRingHom, oneLeExpExp⟩ := skelInProof_2 μ Unit (G g) (fun _ => ν) h
    (by simp only [Fintype.card_unit]; have := hlt g; omega) (fun _ => ⟨hν, hdegImpl⟩) hh
    (Polynomial.monic_X_sub_C _)
  have hex : ∃ r, aeval (t ∘ some) (χ.coeff r) ≠ 0 := ⟨χ.natDegree, by simp [hDerivationEqRingHom, hlc]⟩
  obtain ⟨r, hr, hlowImpl⟩ : ∃ r, aeval (t ∘ some) (χ.coeff r) ≠ 0 ∧
      ∀ k < r, aeval (t ∘ some) (χ.coeff k) = 0 :=
    ⟨Nat.find hex, Nat.find_spec hex, fun k hk => not_not.mp (Nat.find_min hex hk)⟩
  have hReflectEqNatDegreeReflectLe : r ≤ χ.natDegree :=
    Polynomial.le_natDegree_of_ne_zero fun h0 => hr (by rw [h0, map_zero])
  obtain ⟨m, hm⟩ : ∃ m, χ.natDegree + 1 = r + m := ⟨_, (Nat.add_sub_cancel' (by omega)).symm⟩
  set E := ∑ k ∈ Finset.range m, rename some (χ.coeff (r + k)) * f ^ k
  have hEval : ∀ (R : Type) [CommRing R] (x : Option μ → R), aeval x E =
      ∑ k ∈ Finset.range m, aeval (x ∘ some) (χ.coeff (r + k)) * aeval x f ^ k := by
    intro R _ x
    simp [E, aeval_rename]
  refine ⟨E, χ.coeff '' Set.Iio r, ?_, fun _ ⟨k, _, hk⟩ => hk ▸ hχ.2 k,
    fun _ ⟨k, hk, hk'⟩ => hk' ▸ hlowImpl k hk, ?_, ?_⟩
  · have hHasFDerivAtEqDifferentiableAt : χ.natDegree ≤ G^[2] g := hχ.1
    have htermImpl : ∀ k ∈ Finset.range m,
        Bounded (G^[4] g) (rename some (χ.coeff (r + k)) * f ^ k) := by
      intro k hk
      have hk' : k ≤ G^[2] g := by have := Finset.mem_range.mp hk; omega
      refine boundedDegree ?_ (boundedDegree_3 (boundedDegreeRename (hχ.2 _) some) (boundedDegree_4 hf k))
      exact (hstepImpl 3 g _ _ (hle 2 3 (by omega)) (hstepImpl 2 g k g hk' (hle 0 2 (by omega))).2.1).1
    refine boundedDegree ?_ (boundedDegreeMembership_5 _ _ htermImpl).1
    have h23 : G^[2] g < G^[3] g := by
      rw [Function.iterate_succ_apply' G 2]
      exact hlt _
    have ltTransPolynomialIdentityLt := hle 3 4 (by omega)
    exact (hstepImpl 4 g _ _ le_rfl (by rw [Finset.card_range]; omega)).1
  · rw [hEval]
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    rw [Finset.sum_range_succ']
    simpa [hft] using hr
  · intro R _ _ x hL realInProof_32 hE
    have hx : Sum.elim (fun _ : Unit => x none) (x ∘ some) ∘ e = x :=
      funext fun o => by cases o <;> rfl
    have h0 := oneLeExpExp R (x ∘ some) (fun _ => x none) (aeval x f) (fun _ => realInProof_32)
      (by simp [evalAeval, h, aeval_rename, hx])
    have hsplit : evalAeval (x ∘ some) (aeval x f) χ = ∑ k ∈ Finset.range r,
        aeval (x ∘ some) (χ.coeff k) * aeval x f ^ k + aeval x f ^ r * aeval x E := by
      rw [evalAevalEqRange, hm, Finset.sum_range_add, hEval, Finset.mul_sum]
      exact congrArg _ (Finset.sum_congr rfl fun k _ => by ring)
    rw [hsplit, Finset.sum_eq_zero fun k hk => by
      rw [hL _ ⟨k, Finset.mem_range.mp hk, rfl⟩, zero_mul], zero_add] at h0
    by_contra hNeInProof
    exact mul_ne_zero (pow_ne_zero _ hNeInProof) hE h0

theorem liftCondition_181 : LiftCondition_50 := by
  intro hRootInProof_10 G G' liftInProof_39 hdInProof skelInProof_2 valuationCondition_92 naturalInProof_44 μ _ F _ _ g S D t hcard hS hD hzeroImpl hDt
  obtain ⟨hG, hG'⟩ := liftInProof_39
  obtain ⟨hlt, -, -, hmono, hstepImpl, -⟩ := iterateSuccPos G hG
  have hle : ∀ i j, i ≤ j → G^[i] g ≤ G^[j] g := fun i j h => hmono i j g g h le_rfl
  have hsucc : ∀ i, G^[i] g < G^[i + 1] g := fun i => by
    rw [Function.iterate_succ_apply']
    exact hlt _
  suffices hP : MvPolynomialBoundedDegreeCondition_27 (G^[99] g) S D t from hP.mono (hG' g)
  by_cases transcendentalAlgebraMap_9 : ∀ q ∈ S, ∀ k, aeval (t ∘ some) ((optionEquivLeft ℤ μ q).coeff k) = 0
  · exact (optionEquivLeftCoeff_2 hS hD hDt transcendentalAlgebraMap_9).mono (hle 0 99 (by omega))
  push Not at transcendentalAlgebraMap_9
  obtain ⟨q, hq, k, hk⟩ := transcendentalAlgebraMap_9
  obtain ⟨ν, hν, hdegImpl, hlc, hPowBound_97, hAevalGtElim_2⟩ := valuationCondition_92 μ F g (t ∘ some) (t none)
    ⟨optionEquivLeft ℤ μ q, optionEquivLeftInProof (hS q hq), ⟨k, hk⟩,
      by rw [← aevalEqEvalAeval]; exact hzeroImpl q hq⟩
  have hLamEqZero : ∀ f, ∃ (E : MvPolynomial (Option μ) ℤ) (L : Set (MvPolynomial μ ℤ)), f ∈ S →
      Bounded (G^[5] g) E ∧ BoundedDegreeCondition_7 (G^[2] g) L ∧ AevalCondition_7 L (t ∘ some) ∧ aeval t E ≠ 0 ∧
      ∀ (R : Type) [CommRing R] [IsDomain R] (x : Option μ → R), AevalCondition_7 L (x ∘ some) →
        evalAeval (x ∘ some) (x none) ν = 0 → aeval x E ≠ 0 → aeval x f = 0 := fun f => by
    by_cases hf : f ∈ S
    · obtain ⟨E, L, hE⟩ := lamIffSubmodule_2 hG skelInProof_2 hν hdegImpl hlc (hS f hf) (hzeroImpl f hf)
      exact ⟨E, L, fun _ => hE⟩
    · exact ⟨0, ∅, fun h => (hf h).elim⟩
  choose E L liminfInProof using hLamEqZero
  classical
  obtain ⟨s, hscard, hsmemImpl⟩ := naturalInProof_44 (Option μ) g (by omega)
  set s' := s.filter (· ∈ S)
  set MatrixIffCondition := D * (optionEquivLeft ℤ μ).symm (Polynomial.derivative ν) * ∏ f ∈ s', E f
  have hDe : Bounded (G^[8] g) MatrixIffCondition := by
    have hprodImpl := (boundedDegreeMembership_5 s' E fun f hf => (liminfInProof f (Finset.mem_filter.mp hf).2).1).2
    refine boundedDegree ?_ (boundedDegree_3 (boundedDegree_3 hD
      (boundedDegreeOptionEquivLeft_5 (polynomialDerivative hν))) hprodImpl)
    have h2 : G g + G g ≤ G^[2] g := (hstepImpl 1 g (G g) (G g) le_rfl le_rfl).1
    have h3 : G g + G g + (G g + G g) ≤ G^[3] g := (hstepImpl 2 g _ _ h2 h2).1
    have ltTransPolynomialIdentityLt : G^[3] g < G^[4] g := hsucc 3
    have hcardImpl : s'.card ≤ G^[5] g :=
      (Finset.card_filter_le _ _).trans (hscard.trans (hle 1 5 (by omega)))
    have h6Impl : s'.card * G^[5] g ≤ G^[6] g := (hstepImpl 5 g _ _ hcardImpl le_rfl).2.1
    have h7 : g + (2 * (G g + G g) + 1) ≤ G^[7] g :=
      (hstepImpl 6 g g _ (hle 0 6 (by omega)) (by have := hle 4 6 (by omega); omega)).1
    exact (hstepImpl 7 g _ _ h7 (h6Impl.trans (hle 6 7 (by omega)))).1
  obtain ⟨qq, rem, hdivImpl, hRem_3, hrem⟩ :=
    hdInProof μ (G^[9] g) ν (optionEquivLeft ℤ μ (MatrixIffCondition ^ ν.natDegree))
    (boundedDegree_7 (hle 1 9 (by omega)) hν)
    (optionEquivLeftInProof (boundedDegree
      (hstepImpl 8 g _ _ (hν.1.trans (hle 1 8 (by omega))) le_rfl).2.1 (boundedDegree_4 hDe _))) hdegImpl
  have hAevalDistinct_52 : aeval t MatrixIffCondition ≠ 0 := by
    simp only [MatrixIffCondition, map_mul, map_prod]
    refine mul_ne_zero (mul_ne_zero hDt ?_)
      (Finset.prod_ne_zero_iff.mpr fun f hf => (liminfInProof f (Finset.mem_filter.mp hf).2).2.2.2.1)
    rw [aevalEqEvalAeval, AlgEquiv.apply_symm_apply]
    exact hAevalGtElim_2
  have hEvalAevalDistinct : evalAeval (t ∘ some) (t none) rem ≠ 0 := by
    have h1 := congrArg (evalAeval (t ∘ some) (t none)) hdivImpl
    have h2 := (aevalEqEvalAeval t (MatrixIffCondition ^ ν.natDegree)).symm
    simp only [evalAeval, Polynomial.eval₂_mul, Polynomial.eval₂_add, Polynomial.eval₂_pow,
      Polynomial.eval₂_C] at h1 h2 hPowBound_97
    rw [hPowBound_97, mul_zero, zero_add, h2] at h1
    rw [evalAeval, ← h1]
    exact mul_ne_zero (pow_ne_zero _ hlc) (by rw [map_pow]; exact pow_ne_zero _ hAevalDistinct_52)
  obtain ⟨j, hj⟩ := aevalNeZero_43 hEvalAevalDistinct
  refine ⟨{c | ∃ f ∈ S, c ∈ L f}, ν.leadingCoeff * rem.coeff j, ?_, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨f, hf, hc⟩
    exact boundedDegree (hle 2 99 (by omega)) ((liminfInProof f hf).2.1 _ hc)
  · refine boundedDegree ?_ (boundedDegree_3 (hν.2 _) (hrem.2 j))
    have h10Impl : G (G^[9] g) = G^[10] g := (Function.iterate_succ_apply' G 9 g).symm
    rw [h10Impl]
    exact ((hstepImpl 10 g _ _ (hle 1 10 (by omega)) le_rfl).1).trans (hle 11 99 (by omega))
  · rintro _ ⟨f, hf, hc⟩
    exact (liminfInProof f hf).2.2.1 _ hc
  · rw [map_mul]
    exact mul_ne_zero hlc hj
  intro p _ K _ _ _ y ⟨hy0, hyDImpl⟩
  set ψ : MvPolynomial μ ℤ →+* WittVector p K := (aeval y).toRingHom
  set φ : MvPolynomial μ ℤ →+* K := WittVector.constantCoeff.comp ψ
  have hφ : φ ν.leadingCoeff * φ (rem.coeff j) ≠ 0 := by
    rw [← map_mul, RingHom.comp_apply, WittVector.constantCoeff_apply]
    exact hyDImpl
  have hLeadingCoeffEqMapOne_2 := left_ne_zero_of_mul hφ
  have hNatDegreeIdentity_32 : (ν.map φ).natDegree = ν.natDegree :=
    Polynomial.natDegree_map_of_leadingCoeff_ne_zero φ hLeadingCoeffEqMapOne_2
  have hmapImpl := congrArg (Polynomial.map φ) hdivImpl
  simp only [Polynomial.map_mul, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_C,
    map_pow] at hmapImpl
  rw [← hNatDegreeIdentity_32] at hmapImpl
  obtain ⟨a, ha0, hAsIdealIffValuation⟩ := evalIdentity_405
    (fun h0 => by rw [h0, Polynomial.natDegree_zero] at hNatDegreeIdentity_32; omega)
    (fun h0 => right_ne_zero_of_mul hφ (by simpa using congrArg (Polynomial.coeff · j) h0))
    ((Polynomial.natDegree_map_le).trans_lt (hNatDegreeIdentity_32 ▸ hRem_3)) hmapImpl
  simp only [MatrixIffCondition, map_mul, map_prod, AlgEquiv.apply_symm_apply, Polynomial.map_mul,
    Polynomial.map_prod, Polynomial.eval_mul, Polynomial.eval_prod, mul_ne_zero_iff,
    Finset.prod_ne_zero_iff] at hAsIdealIffValuation
  obtain ⟨⟨hPowBound_85, hSubmoduleMemSup⟩, haE⟩ := hAsIdealIffValuation
  have hLeadingCoeffNeRingHom : ψ ν.leadingCoeff ≠ 0 := fun h0 => hLeadingCoeffEqMapOne_2 (by rw [RingHom.comp_apply, h0, map_zero])
  obtain ⟨z, hz, hza⟩ := hRootInProof_10 p K (ν.map ψ) a
    (by rw [Polynomial.leadingCoeff_map_of_leadingCoeff_ne_zero ψ hLeadingCoeffNeRingHom,
      ← WittVector.constantCoeff_apply]; exact hLeadingCoeffEqMapOne_2)
    (by rw [Polynomial.eval₂_map]; rwa [Polynomial.eval_map] at ha0)
    (by rw [Polynomial.derivative_map, Polynomial.eval₂_map]; rwa [Polynomial.eval_map] at hSubmoduleMemSup)
  have hWittVectorIdentity_18 : WittVector.constantCoeff z = a := by rw [WittVector.constantCoeff_apply, hza]
  have hAdjIdentity : evalAeval y z ν = 0 := by rw [← hz, Polynomial.eval_map]; rfl
  refine ⟨fun o => o.elim z y, ⟨fun f hf => ?_, ?_⟩, rfl⟩
  · have hfsImpl : f ∈ s' := Finset.mem_filter.mpr ⟨hsmemImpl f (hS f hf), hf⟩
    refine (liminfInProof f hf).2.2.2.2 (WittVector p K) _ (fun c hc => hy0 c ⟨f, hf, hc⟩) hAdjIdentity
      fun h0 => haE f hfsImpl ?_
    have h1 := aevalEqOptionEquivLeft_11 WittVector.constantCoeff (fun o => o.elim z y) (E f)
    rw [h0, map_zero] at h1
    exact hWittVectorIdentity_18 ▸ h1.symm
  · rw [← WittVector.constantCoeff_apply, aevalEqOptionEquivLeft_11]
    exact hWittVectorIdentity_18 ▸ hPowBound_85

end Arithmetic.CurveReduction.EffectiveFormImpl
