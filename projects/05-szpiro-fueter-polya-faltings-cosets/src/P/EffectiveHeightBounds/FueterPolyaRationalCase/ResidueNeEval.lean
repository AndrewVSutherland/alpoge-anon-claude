module
public import P.EffectiveHeightBounds.FueterPolyaRationalCase.Closed

@[expose] public section

noncomputable section
namespace Arithmetic.Deduction.RationalValues
open Polynomial

namespace FamIsAlgebraicCondition
universe u

theorem aevalAevalIdentity_22 {B : Type*} [CommRing B] [Algebra ℚ B] (φ : BinaryPolynomialImpl →+* B) (h : BinaryPolynomialImpl) :
    φ h = aevalAeval (φ (C X)) (φ X) h := by
  have : φ.toRatAlgHom = aevalAeval (φ (C X)) (φ X) := by
    rw [← (aevalAevalEquiv ℚ B).apply_symm_apply φ.toRatAlgHom]
    rfl
  exact congrArg (fun g : BinaryPolynomialImpl →ₐ[ℚ] B => g h) this

theorem aevalAevalEqRed {B B' : Type*} [CommRing B] [CommRing B'] [Algebra ℚ B] [Algebra ℚ B']
    (φ : B →+* B') (v c : B) (Φ : BinaryPolynomialImpl) : φ (aevalAeval v c Φ) = aevalAeval (φ v) (φ c) Φ := by
  have := aevalAevalIdentity_22 (φ.comp (aevalAeval v c : BinaryPolynomialImpl →ₐ[ℚ] B).toRingHom) Φ
  simpa [aevalAeval_X] using this

theorem mvPolynomialIdentity_18 {B B' : Type*} [CommRing B] [CommRing B'] [Algebra ℚ B] [Algebra ℚ B']
    (φ : B →+* B') (v : B) (p : ℚ[X]) : φ (aeval v p) = aeval (φ v) p := by
  simpa [aevalAeval_C] using aevalAevalEqRed φ v 0 (C p)

theorem optionEquivLeftEqAeval (h : BinaryPolynomialImpl) (z : ℚ × ℚ) : ev h z = aevalAeval z.1 z.2 h := by
  rw [coe_aevalAeval_eq_evalEval]; rfl

theorem transcendentalInProof_13 {L : Type*} [Field L] [Algebra ℚ L] {w : L} (hw : Transcendental ℚ w)
    {a b : ℚ} (hab : a ≠ b) : Transcendental ℚ ((w - a) / (w - b)) := by
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap ℚ L).injective
  have hq : ∀ q : ℚ, IsAlgebraic ℚ (q : L) := fun q => by
    simpa using isAlgebraic_algebraMap (R := ℚ) (A := L) q
  have hb : w - b ≠ 0 := fun h => hw (by rw [sub_eq_zero.1 h]; exact hq b)
  intro hu
  have hu1 : (w - a) / (w - b) - 1 ≠ 0 := by
    rw [div_sub_one hb, div_ne_zero_iff]
    exact ⟨by rw [sub_sub_sub_cancel_left, sub_ne_zero, Ne, Rat.cast_inj]; exact hab.symm, hb⟩
  have key : w = (b * ((w - a) / (w - b)) - a) / ((w - a) / (w - b) - 1) := by
    rw [eq_div_iff hu1]; field_simp; ring
  rw [← mem_algebraicClosure_iff] at hu
  apply hw
  rw [key, ← mem_algebraicClosure_iff]
  have hqm : ∀ q : ℚ, (q : L) ∈ algebraicClosure ℚ L := fun q => mem_algebraicClosure_iff.2 (hq q)
  exact div_mem (sub_mem (mul_mem (hqm b) hu) (hqm a)) (sub_mem hu (one_mem _))

theorem isLocalizationAway_3 {D F : Type*} [CommRing D] [Field F] (s : D) (g : D →+* F)
    (hg : IsUnit (g s)) :
    IsLocalization.Away.lift (S := Localization.Away s) s hg (IsLocalization.Away.invSelf s) =
      (g s)⁻¹ := by
  have := congrArg (IsLocalization.Away.lift (S := Localization.Away s) s hg)
    (IsLocalization.Away.mul_invSelf (S := Localization.Away s) s)
  rw [map_mul, map_one, IsLocalization.Away.lift_eq] at this
  exact eq_inv_of_mul_eq_one_right this

theorem specEqQ {D K : Type u} [CommRing D] [Algebra ℚ D] [Field K]
    (ι : D →+* K) (hι : Function.Injective ι) (e : D →+* ℚ) (s : D) (hs : e s ≠ 0) :
    ∃ (O : Type u) (_ : CommRing O) (_ : Algebra ℚ O) (j : O →+* K) (ε : O →+* ℚ) (g : D →+* O)
      (σ : O), Function.Injective j ∧ (∀ r, j (g r) = ι r) ∧ (∀ r, ε (g r) = e r) ∧
      j σ = (ι s)⁻¹ ∧ ε σ = (e s)⁻¹ := by
  have hs0 : s ≠ 0 := fun h => hs (by rw [h, map_zero])
  have hIsUnitEqMapNeZeroIff : IsUnit (ι s) := (map_ne_zero_iff ι hι |>.2 hs0).isUnit
  let j := IsLocalization.Away.lift (S := Localization.Away s) s hIsUnitEqMapNeZeroIff
  let ε := IsLocalization.Away.lift (S := Localization.Away s) s hs.isUnit
  refine ⟨Localization.Away s, inferInstance, inferInstance, j, ε, algebraMap D _,
    IsLocalization.Away.invSelf s, ?_, IsLocalization.Away.lift_eq s hIsUnitEqMapNeZeroIff,
    IsLocalization.Away.lift_eq s hs.isUnit, isLocalizationAway_3 s ι hIsUnitEqMapNeZeroIff,
    isLocalizationAway_3 s e hs.isUnit⟩
  refine (IsLocalization.lift_injective_iff _).2 fun r r' => ⟨fun h => ?_, fun h => ?_⟩
  · simpa [j, IsLocalization.Away.lift_eq] using congrArg j h
  · rw [hι h]

theorem totalDegreeEqPow (Φ : BinaryPolynomialImpl) (hΦ : Φ ≠ 0) :
    ∃ (k : ℕ) (Ψ : BinaryPolynomialImpl), Φ = C (X ^ k) * Ψ ∧ Ψ.map (evalRingHom 0) ≠ 0 := by
  obtain ⟨r, hr, hrX⟩ := Φ.content.exists_eq_pow_rootMultiplicity_mul_and_not_dvd
    (by rwa [Ne, content_eq_zero_iff]) 0
  refine ⟨rootMultiplicity 0 Φ.content, C r * Φ.primPart, ?_, ?_⟩
  · conv_lhs => rw [Φ.eq_C_content_mul_primPart, hr]
    simp [mul_assoc]
  · intro h0
    have hr0 : r.eval 0 ≠ 0 := by
      rwa [map_zero, sub_zero, X_dvd_iff, coeff_zero_eq_eval_zero] at hrX
    have h1 : Φ.primPart.map (evalRingHom 0) = 0 := by
      rw [Polynomial.map_mul, map_C, mul_eq_zero] at h0
      simpa [hr0] using h0
    have hdvd : C X ∣ Φ.primPart := (C_dvd_iff_dvd_coeff _ _).2 fun i => by
      rw [X_dvd_iff, coeff_zero_eq_eval_zero]
      simpa using congrArg (coeff · i) h1
    exact not_isUnit_X (Φ.isPrimitive_primPart _ hdvd)

theorem monicEqZero_3 {L : Type*} [Field L] [Algebra ℚ L] (u θ : L) (Φ : BinaryPolynomialImpl) (hΦ : Φ ≠ 0)
    (h : aevalAeval u θ Φ = 0) : ∃ d : ℚ[X], d ≠ 0 ∧ ∃ R : BinaryPolynomialImpl, R.Monic ∧ Irreducible R ∧
      1 ≤ R.natDegree ∧ aevalAeval u (θ * aeval u d) R = 0 ∧
      (R.natDegree = 1 → ∃ n : ℚ[X], θ * aeval u d = aeval u n) := by
  let _ : Algebra ℚ[X] L := (aeval u).toRingHom.toAlgebra
  have hmapImpl : ∀ p : ℚ[X], algebraMap ℚ[X] L p = aeval u p := fun _ => rfl
  have heval : ∀ (t : L) (Ψ : BinaryPolynomialImpl), aevalAeval u t Ψ = Polynomial.aeval t Ψ := by
    intro t Ψ
    induction Ψ using Polynomial.induction_on with
    | C p => simp [hmapImpl]
    | add p q hp hq => rw [map_add, map_add, hp, hq]
    | monomial n p ih => simp [hmapImpl, pow_succ]
  have halg : IsAlgebraic ℚ[X] θ := ⟨Φ, hΦ, (heval θ Φ) ▸ h⟩
  obtain ⟨d, hd, hint⟩ := halg.exists_integral_multiple
  have hθ : d • θ = θ * aeval u d := by rw [Algebra.smul_def, hmapImpl, mul_comm]
  rw [hθ] at hint
  refine ⟨d, hd, minpoly ℚ[X] _, minpoly.monic hint, minpoly.irreducible hint,
    minpoly.natDegree_pos hint, by rw [heval]; exact minpoly.aeval _ _, fun h1 => ?_⟩
  have := minpoly.aeval ℚ[X] (θ * aeval u d)
  rw [(minpoly.monic hint).eq_X_add_C h1] at this
  refine ⟨-(minpoly ℚ[X] (θ * aeval u d)).coeff 0, ?_⟩
  simp only [map_add, aeval_X, aeval_C, hmapImpl, map_neg] at this ⊢
  linear_combination this

theorem aevalAevalEqMvPolynomial {L : Type*} [CommRing L] [Algebra ℚ L] (v c : L)
    (M : MvPolynomial (Fin 2) ℚ) :
    aevalAeval v c ((Bivariate.equivMvPolynomial ℚ).symm M) = MvPolynomial.aeval ![v, c] M := by
  have : (aevalAeval v c).comp
      ((Bivariate.equivMvPolynomial ℚ).symm : MvPolynomial (Fin 2) ℚ →ₐ[ℚ] BinaryPolynomialImpl)
      = MvPolynomial.aeval ![v, c] := by
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i <;> simp
  exact congrArg (fun g : MvPolynomial (Fin 2) ℚ →ₐ[ℚ] L => g M) this

theorem algebraicIndependentGtElim_2 {L : Type*} [CommRing L] [Algebra ℚ L] (v c : L) (Φ : BinaryPolynomialImpl)
    (hΦ : Φ ≠ 0) (h : aevalAeval v c Φ = 0) : ¬ AlgebraicIndependent ℚ ![v, c] := by
  intro hind
  rw [algebraicIndependent_iff] at hind
  have := hind (Bivariate.equivMvPolynomial ℚ Φ)
    (by rw [← aevalAevalEqMvPolynomial, AlgEquiv.symm_apply_apply, h])
  exact hΦ (by simpa using this)

theorem monicEqZero {L : Type*} [Field L] [Algebra ℚ L] (x y : L) (G : BinaryPolynomialImpl) (hG : G ≠ 0)
    (hxy : aevalAeval x y G = 0)
    (hgen : ∀ k : L, ∃ p q : BinaryPolynomialImpl, aevalAeval x y q ≠ 0 ∧ k * aevalAeval x y q = aevalAeval x y p)
    (v c : L) : ∃ Φ : BinaryPolynomialImpl, Φ ≠ 0 ∧ aevalAeval v c Φ = 0 := by
  classical
  set S := Algebra.adjoin ℚ ({x, y} : Set L)
  have hmem : ∀ q : BinaryPolynomialImpl, aevalAeval x y q ∈ S := fun q => by
    have hx : x ∈ S := Algebra.subset_adjoin (by simp)
    have hy : y ∈ S := Algebra.subset_adjoin (by simp)
    have : aevalAeval x y q = (S.val : S →+* L) (aevalAeval ⟨x, hx⟩ ⟨y, hy⟩ q) :=
      (aevalAevalEqRed (S.val : S →+* L) ⟨x, hx⟩ ⟨y, hy⟩ q).symm
    rw [this]
    exact Subtype.prop _
  have : Algebra.IsAlgebraic S L := ⟨fun k => by
    obtain ⟨p, q, hq, hk⟩ := hgen k
    refine ⟨C ⟨_, hmem q⟩ * X - C ⟨_, hmem p⟩, fun h0 => hq ?_, ?_⟩
    · have := congrArg (coeff · 1) h0
      simpa using congrArg Subtype.val this
    · rw [map_sub, map_mul, aeval_C, aeval_C, aeval_X]
      change aevalAeval x y q * k - aevalAeval x y p = 0
      rw [← hk, mul_comm, sub_self]⟩
  have : FaithfulSMul ℚ L :=
    (faithfulSMul_iff_algebraMap_injective ℚ L).mpr (algebraMap ℚ L).injective
  obtain ⟨t, htsImpl, ht⟩ := exists_isTranscendenceBasis_subset (R := ℚ) ({x, y} : Set L)
  by_contra hNeInProof
  push Not at hNeInProof
  have hind : AlgebraicIndependent ℚ ![v, c] := by
    rw [algebraicIndependent_iff]
    intro M hM
    by_contra hM0Impl
    exact hNeInProof _ (fun h => hM0Impl ((Bivariate.equivMvPolynomial ℚ).symm.injective
      (h.trans (map_zero _).symm))) (by rw [aevalAevalEqMvPolynomial, hM])
  have h2 : (2 : Cardinal) ≤ Cardinal.mk t := by
    have := hind.lift_cardinalMk_le_trdeg
    rw [ht.cardinalMk_eq_trdeg]
    simpa using this
  obtain ⟨a, b, hab⟩ := Cardinal.two_le_iff.1 h2
  have hAlgebraicIndependentEqBy_5 : AlgebraicIndependent ℚ ![a.1, b.1] := by
    have := ht.1.comp ![a, b] (by
      intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [eq_comm])
    convert this using 1
    ext i; fin_cases i <;> rfl
  have ha := htsImpl a.2
  have hb := htsImpl b.2
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb
  rcases ha with ha | ha <;> rcases hb with hb | hb
  · exact hab (Subtype.ext (ha.trans hb.symm))
  · rw [ha, hb] at hAlgebraicIndependentEqBy_5
    exact algebraicIndependentGtElim_2 x y G hG hxy hAlgebraicIndependentEqBy_5
  · rw [ha, hb] at hAlgebraicIndependentEqBy_5
    refine algebraicIndependentGtElim_2 y x (Bivariate.swap G) (by simpa using hG) ?_ hAlgebraicIndependentEqBy_5
    rw [Bivariate.aevalAeval_swap, hxy]
  · exact hab (Subtype.ext (ha.trans hb.symm))

theorem subIdentity_256 (h : BinaryPolynomialImpl) (q : ℚ) (z : ℚ × ℚ) : ev (h - C (C q)) z = ev h z - q := by
  simp [ev]

theorem polynomialIdentity_18 (x t : ℚ) (Ψ : BinaryPolynomialImpl) :
    Ψ.evalEval x t = (Ψ.map (evalRingHom x)).eval t := by
  induction Ψ using Polynomial.induction_on with
  | C p => simp [evalEval_C]
  | add p q hp hq => simp [hp, hq]
  | monomial n p ih => simp [evalEval_C, pow_succ]

end FamIsAlgebraicCondition

open FamIsAlgebraicCondition in
theorem residueNeEval : FamIsAlgebraicCondition := by
  intro f G a b hG hab
  classical
  have : IsDomain (AdjoinRoot G) := AdjoinRoot.isDomain_of_prime hG.prime
  let A := AdjoinRoot G
  let K := FractionRing A
  let ι : BinaryPolynomialImpl →+* K := (algebraMap A K).comp (AdjoinRoot.mk G)
  have hAK : Function.Injective (algebraMap A K) := IsFractionRing.injective A K
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ K).injective
  set x : K := ι (C X) with hx
  set y : K := ι X with hy
  set w : K := ι f with hw
  have hι : ∀ h, ι h = aevalAeval x y h := fun h => aevalAevalIdentity_22 ι h
  have hAevalAeval_4 : ∀ q : ℚ, ι (C (C q)) = q := fun q => by
    rw [hι]; simp
  have hT : ∀ v c : K, ∃ Φ : BinaryPolynomialImpl, Φ ≠ 0 ∧ aevalAeval v c Φ = 0 := by
    refine monicEqZero x y G hG.ne_zero ?_ ?_
    · rw [← hι]
      change algebraMap A K (AdjoinRoot.mk G G) = 0
      rw [AdjoinRoot.mk_self, map_zero]
    · intro k
      obtain ⟨⟨a', s', hs'⟩, rfl⟩ := IsLocalization.mk'_surjective (nonZeroDivisors A) k
      obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective a'
      obtain ⟨q, rfl⟩ := AdjoinRoot.mk_surjective s'
      refine ⟨p, q, ?_, ?_⟩
      · rw [← hι]; exact IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hs'
      · rw [← hι, ← hι]; exact IsLocalization.mk'_spec K _ _
  by_cases hwa : IsAlgebraic ℚ w
  · left
    obtain ⟨p, hp, hAevalEqPow⟩ := hwa
    refine (Polynomial.finite_setOfPred_isRoot hp).subset ?_
    rintro _ ⟨z, hz, rfl⟩
    have h1 : aeval (AdjoinRoot.mk G f) p = 0 :=
      hAK (by rw [map_zero, mvPolynomialIdentity_18]; exact hAevalEqPow)
    have h2 := congrArg (AdjoinRoot.evalEval (show G.evalEval z.1 z.2 = 0 from hz)) h1
    rw [mvPolynomialIdentity_18, AdjoinRoot.evalEval_mk, map_zero] at h2
    simpa [ev] using h2
  have hwTImpl : Transcendental ℚ w := hwa
  set u : K := (w - a) / (w - b) with hu
  have logNumberField_3 : Transcendental ℚ u := transcendentalInProof_13 hwTImpl hab
  have transfer : ∀ z : ℚ × ℚ, ev G z = 0 → ∀ (p s g : BinaryPolynomialImpl) (d : ℚ[X]) (R : BinaryPolynomialImpl), ev s z ≠ 0 →
      aevalAeval (ι p / ι s) (ι g * aeval (ι p / ι s) d) R = 0 →
      aevalAeval (ev p z / ev s z) (ev g z * aeval (ev p z / ev s z) d) R = 0 := by
    intro z hz p s g d R hs h
    let e := AdjoinRoot.evalEval (show G.evalEval z.1 z.2 = 0 from hz)
    have he : ∀ h, e (AdjoinRoot.mk G h) = ev h z := fun h => AdjoinRoot.evalEval_mk _ h
    obtain ⟨O, _, _, j, ε, g', σ, hj, hOrderEqBy, hSingleEqBy, hAevalAeval_13, hPowLePowIffLeftIdentity_2⟩ :=
      specEqQ (algebraMap A K) hAK e (AdjoinRoot.mk G s) (by rwa [he])
    have hValuationEqBy_3 : j (g' (AdjoinRoot.mk G p)) * j σ = ι p / ι s := by
      simp [hOrderEqBy, hAevalAeval_13, div_eq_mul_inv, ι]
    have hSubMemIdentity : ε (g' (AdjoinRoot.mk G p)) * ε σ = ev p z / ev s z := by
      simp [hSingleEqBy, hPowLePowIffLeftIdentity_2, he, div_eq_mul_inv]
    have h0 : aevalAeval (g' (AdjoinRoot.mk G p) * σ)
        (g' (AdjoinRoot.mk G g) * aeval (g' (AdjoinRoot.mk G p) * σ) d) R = 0 :=
      hj (by simp only [aevalAevalEqRed, map_zero, map_mul, mvPolynomialIdentity_18]; rw [hValuationEqBy_3, hOrderEqBy]; exact h)
    have := congrArg ε h0
    simp only [aevalAevalEqRed, map_zero, map_mul, mvPolynomialIdentity_18] at this
    rwa [hSubMemIdentity, hSingleEqBy, he] at this
  have case3 : ∀ (g : BinaryPolynomialImpl) (d : ℚ[X]) (R : BinaryPolynomialImpl), aevalAeval u (ι g * aeval u d) R = 0 →
      {z : ℚ × ℚ | ev G z = 0 ∧ ∀ θ, R.evalEval ((ev f z - a) / (ev f z - b)) θ ≠ 0} ⊆
        {z | ev G z = 0 ∧ ev f z = b} := by
    rintro g d R hR z ⟨hz, hθ⟩
    refine ⟨hz, by_contra fun hb => ?_⟩
    have := transfer z hz (f - C (C a)) (f - C (C b)) g d R
      (by rw [subIdentity_256]; exact sub_ne_zero.2 hb) (by rw [map_sub, map_sub, hAevalAeval_4, hAevalAeval_4]; exact hR)
    rw [subIdentity_256, subIdentity_256, coe_aevalAeval_eq_evalEval] at this
    exact hθ _ this
  have hfin : {z : ℚ × ℚ | ev G z = 0 ∧ ev f z = b}.Finite := by
    have hvT : Transcendental ℚ ((w - b) / (w - a)) := transcendentalInProof_13 hwTImpl hab.symm
    have hv0Impl : (w - b) / (w - a) ≠ 0 := fun h => hvT (by rw [h]; exact isAlgebraic_zero)
    have key : ∀ g : BinaryPolynomialImpl, ∃ S : Set ℚ, S.Finite ∧ ∀ z, ev G z = 0 → ev f z = b → ev g z ∈ S := by
      intro g
      obtain ⟨Φ, hΦ, hMvPolynomialEqSupport⟩ := hT ((w - b) / (w - a)) (ι g)
      obtain ⟨k, Ψ, rfl, hΨ⟩ := totalDegreeEqPow Φ hΦ
      refine ⟨{t | IsRoot (Ψ.map (evalRingHom 0)) t}, finite_setOfPred_isRoot hΨ,
        fun z hz hfz => ?_⟩
      rw [map_mul, aevalAeval_C, map_pow, aeval_X, mul_eq_zero] at hMvPolynomialEqSupport
      have hResolveLeftIdentity := hMvPolynomialEqSupport.resolve_left (pow_ne_zero _ hv0Impl)
      have := transfer z hz (f - C (C b)) (f - C (C a)) g 1 Ψ
        (by rw [subIdentity_256, hfz]; exact sub_ne_zero.2 hab.symm)
        (by rw [map_sub, map_sub, hAevalAeval_4, hAevalAeval_4, map_one, mul_one]; exact hResolveLeftIdentity)
      rw [subIdentity_256, subIdentity_256, hfz, sub_self, zero_div, map_one, mul_one,
        coe_aevalAeval_eq_evalEval, polynomialIdentity_18] at this
      exact this
    obtain ⟨S₁, hS₁, h₁⟩ := key (C X)
    obtain ⟨S₂, hS₂, h₂⟩ := key X
    refine (hS₁.prod hS₂).subset fun z ⟨hz, hfz⟩ => ⟨?_, ?_⟩
    · simpa [ev, evalEval_C] using h₁ z hz hfz
    · simpa [ev] using h₂ z hz hfz
  obtain ⟨rationalInProof_9, polynomialAeval_27, hAevalAeval_16⟩ := hT u x
  obtain ⟨derivationRatFunc_2, hdx, Rx, hAevalAeval_12, hAevalAeval_19, hCardEqBy_55, castAddInProof_7, hAevalAeval_7⟩ := monicEqZero_3 u x rationalInProof_9 polynomialAeval_27 hAevalAeval_16
  obtain ⟨rationalInProof_10, hSingleIdentity, hAevalAeval_18⟩ := hT u y
  obtain ⟨valueEqZero_14, hdy, SingleSubAddCancelCondition, hAevalAeval_17, hAevalAeval_14, hAevalAeval_6, natAddInProof_5, hAevalAeval_8⟩ := monicEqZero_3 u y rationalInProof_10 hSingleIdentity hAevalAeval_18
  by_cases hMulMemLattice : 2 ≤ Rx.natDegree
  · exact Or.inr (Or.inr ⟨Rx, hAevalAeval_12, hAevalAeval_19, hMulMemLattice, hfin.subset (case3 (C X) derivationRatFunc_2 Rx castAddInProof_7)⟩)
  by_cases isUnitInProof_124 : 2 ≤ SingleSubAddCancelCondition.natDegree
  · exact Or.inr (Or.inr ⟨SingleSubAddCancelCondition, hAevalAeval_17, hAevalAeval_14, isUnitInProof_124, hfin.subset (case3 X valueEqZero_14 SingleSubAddCancelCondition natAddInProof_5)⟩)
  obtain ⟨casesZero, hnx⟩ := hAevalAeval_7 (by omega)
  obtain ⟨ny, hny⟩ := hAevalAeval_8 (by omega)
  right; left
  have hinj : Function.Injective (aeval u : ℚ[X] →ₐ[ℚ] K) := transcendental_iff_injective.1 logNumberField_3
  have hNeInProof : ∀ p : ℚ[X], p ≠ 0 → aeval u p ≠ 0 :=
    fun p hp h => hp (hinj (h.trans (map_zero _).symm))
  have hwb : w - b ≠ 0 := fun h => hwTImpl (by
    rw [sub_eq_zero.1 h]; simpa using isAlgebraic_algebraMap (R := ℚ) (A := K) b)
  have hu1 : u - 1 ≠ 0 := by
    rw [hu, div_sub_one hwb, div_ne_zero_iff]
    exact ⟨by rw [sub_sub_sub_cancel_left, sub_ne_zero, Ne, Rat.cast_inj]; exact hab.symm, hwb⟩
  have hwu : w * (u - 1) = u * b - a := by
    have key : u * (w - b) = w - a := div_mul_cancel₀ _ hwb
    linear_combination key
  have hparImpl : ∀ t : ℚ, derivationRatFunc_2.eval t ≠ 0 → valueEqZero_14.eval t ≠ 0 → t ≠ 1 →
      ∃ z : ℚ × ℚ, ev G z = 0 ∧ ev f z * (t - 1) = t * b - a := by
    intro t hxt hytImpl ht1Impl
    obtain ⟨O, _, _, j, ε, g', σ, hj, hOrderEqBy, hSingleEqBy, hAevalAeval_13, hPowLePowIffLeftIdentity_2⟩ :=
      specEqQ (aeval u : ℚ[X] →ₐ[ℚ] K).toRingHom
      hinj (evalRingHom t) (derivationRatFunc_2 * valueEqZero_14 * (X - 1)) (by simp [hxt, hytImpl, sub_ne_zero.2 ht1Impl])
    have hAlgebraMapIdentity_12 : j (g' (casesZero * valueEqZero_14 * (X - 1)) * σ) = x := by
      rw [map_mul, hAevalAeval_13, hOrderEqBy]
      simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_mul, map_sub, aeval_X, map_one,
        ← hnx]
      rw [show x * aeval u derivationRatFunc_2 * aeval u valueEqZero_14 * (u - 1) = x * (aeval u derivationRatFunc_2 * aeval u valueEqZero_14 * (u - 1))
        by ring]
      exact mul_inv_cancel_right₀ (mul_ne_zero (mul_ne_zero (hNeInProof derivationRatFunc_2 hdx) (hNeInProof valueEqZero_14 hdy)) hu1) x
    have hjy : j (g' (ny * derivationRatFunc_2 * (X - 1)) * σ) = y := by
      rw [map_mul, hAevalAeval_13, hOrderEqBy]
      simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_mul, map_sub, aeval_X, map_one,
        ← hny]
      rw [show y * aeval u valueEqZero_14 * aeval u derivationRatFunc_2 * (u - 1) = y * (aeval u derivationRatFunc_2 * aeval u valueEqZero_14 * (u - 1))
        by ring]
      exact mul_inv_cancel_right₀ (mul_ne_zero (mul_ne_zero (hNeInProof derivationRatFunc_2 hdx) (hNeInProof valueEqZero_14 hdy)) hu1) y
    have hG0Impl : aevalAeval (g' (casesZero * valueEqZero_14 * (X - 1)) * σ) (g' (ny * derivationRatFunc_2 * (X - 1)) * σ) G = 0 := hj (by
      rw [aevalAevalEqRed, hAlgebraMapIdentity_12, hjy, map_zero, ← hι]
      change algebraMap A K (AdjoinRoot.mk G G) = 0
      rw [AdjoinRoot.mk_self, map_zero])
    have rEqZero : aevalAeval (g' (casesZero * valueEqZero_14 * (X - 1)) * σ) (g' (ny * derivationRatFunc_2 * (X - 1)) * σ) f * (g' X - 1) =
        g' (X * C b - C a) := hj (by
      rw [map_mul, aevalAevalEqRed, hAlgebraMapIdentity_12, hjy, ← hι, map_sub, map_one, hOrderEqBy, hOrderEqBy]
      simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_sub, map_mul, aeval_X, aeval_C,
        eq_ratCast]
      linear_combination hwu)
    refine ⟨(ε (g' (casesZero * valueEqZero_14 * (X - 1)) * σ), ε (g' (ny * derivationRatFunc_2 * (X - 1)) * σ)), ?_, ?_⟩
    · have := congrArg ε hG0Impl
      rw [aevalAevalEqRed, map_zero] at this
      rw [optionEquivLeftEqAeval]; exact this
    · have := congrArg ε rEqZero
      rw [map_mul, aevalAevalEqRed, map_sub, map_one, hSingleEqBy, hSingleEqBy] at this
      rw [optionEquivLeftEqAeval, mul_comm t]; simpa using this
  have hUnivGtGood : ∀ v : ℚ, v ≠ b → (v - a) / (v - b) - 1 ≠ 0 := fun v hvImpl => by
    rw [div_sub_one (sub_ne_zero.2 hvImpl), div_ne_zero_iff]
    exact ⟨by rw [sub_sub_sub_cancel_left, sub_ne_zero]; exact hab.symm, sub_ne_zero.2 hvImpl⟩
  refine ((Set.finite_singleton b).union (((finite_setOfPred_isRoot hdx).union
    (finite_setOfPred_isRoot hdy)).image fun t => (t * b - a) / (t - 1))).subset ?_
  intro v hvImpl
  by_cases hvb : v = b
  · exact Or.inl hvb
  have ht1Impl : (v - a) / (v - b) ≠ 1 := fun h => hUnivGtGood v hvb (by rw [h, sub_self])
  have hinv : ((v - a) / (v - b) * b - a) / ((v - a) / (v - b) - 1) = v := by
    rw [div_eq_iff (hUnivGtGood v hvb)]
    field_simp [sub_ne_zero.2 hvb]
    ring
  refine Or.inr ⟨(v - a) / (v - b), ?_, hinv⟩
  by_contra hE
  simp only [Set.mem_union, Set.mem_ofPred_eq, IsRoot.def, not_or] at hE
  obtain ⟨z, hz, hfz⟩ := hparImpl _ hE.1 hE.2 ht1Impl
  refine hvImpl ⟨z, hz, ?_⟩
  rw [← hinv, eq_div_iff (sub_ne_zero.2 ht1Impl), hfz]

end Arithmetic.Deduction.RationalValues
