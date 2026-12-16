import P.ArithmeticVariants.GrowthSteps.ArithmeticPointsCondition
import P.ArithmeticVariants.EtaleCoordinateSystems.SupportCoeff
import P.ArithmeticVariants.ParameterDependence.MvPolynomialBoundedDegreeCondition13Split

noncomputable section
namespace Arithmetic.Variants.PointsImpl.HeightTransferCondition_2
open MvPolynomial NumberField AbcStatement Arithmetic.V Arithmetic.V.EffectiveForm Arithmetic.V.GrowthSteps
open Arithmetic.SuperellipticCurves.ExplicitInequalitiesImpl.MvPolynomialBoundedDegreeCondition_13 (split boundedDegreeCoeff totalDegreeBound_26 mvPolynomialLeTotalDegree)
open Fintype (card)

namespace NumberFieldPolynomialCondition_3

private theorem boundedDegree {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g') (hP : Bounded g P) :
    Bounded g' P :=
  (boundedDegree_2 σ σ g g' P P).1 h hP

private theorem boundedDegreeMvPolynomial_3 {σ : Type} (g : ℕ) : Bounded g (0 : MvPolynomial σ ℤ) :=
  (boundedDegree_2 σ σ g g 0 0).2.1

private theorem boundedDegreeMvPolynomial {σ : Type} (i : σ) : Bounded 1 (X i : MvPolynomial σ ℤ) :=
  (boundedDegree_2 σ σ 1 1 0 0).2.2.1 i

private theorem boundedDegreeMvPolynomial_2 {σ : Type} (g : ℕ) : Bounded g (1 : MvPolynomial σ ℤ) := by
  simpa using (boundedDegree_2 σ σ g g 0 0).2.2.2.1 1 (by simpa using Nat.one_le_two_pow)

private theorem boundedDegree_6 {σ : Type} {g : ℕ} {P Q : MvPolynomial σ ℤ} (hP : Bounded g P) (hQ : Bounded g Q) :
    Bounded (g + 1) (P + Q) :=
  (boundedDegree_2 σ σ g g P Q).2.2.2.2.2.1 hP hQ

private theorem boundedDegree_3 {σ : Type} {g g' : ℕ} {P Q : MvPolynomial σ ℤ} (hP : Bounded g P) (hQ : Bounded g' Q) :
    Bounded (g + g') (P * Q) :=
  (boundedDegree_2 σ σ g g' P Q).2.2.2.2.2.2.1 hP hQ

private theorem boundedDegreeRename {σ τ : Type} {g : ℕ} {P : MvPolynomial σ ℤ} (hP : Bounded g P) (f : σ → τ) :
    Bounded g (rename f P) :=
  (boundedDegree_2 σ τ g g P P).2.2.2.2.2.2.2.2.2.1 hP f

private theorem boundedDegreeMembership_2 {σ ι : Type} {g : ℕ} (t : Finset ι) (f : ι → MvPolynomial σ ℤ)
    (hf : ∀ i ∈ t, Bounded g (f i)) : Bounded (g + t.card) (∑ i ∈ t, f i) :=
  ((boundedDegree_2 σ ι g 0 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 t f hf).1

private theorem boundedDegreeDegree {σ : Type} {D : ℕ} (α : σ →₀ ℕ) (h : (α.sum fun _ e => e) ≤ D) :
    Bounded D (monomial α (1 : ℤ)) := by
  classical
  refine ⟨(totalDegree_monomial α one_ne_zero).le.trans h, ?_⟩
  simp [support_monomial, Nat.one_le_two_pow]

private theorem sumBound_19 {σ : Type} (α : σ →₀ ℕ) (i : σ) : α i ≤ α.sum fun _ e => e := by
  classical
  by_cases hi : α i = 0
  · rw [hi]; exact Nat.zero_le _
  · exact Finset.single_le_sum (f := fun j => α j) (fun _ _ => Nat.zero_le _) (Finsupp.mem_support_iff.2 hi)

private theorem finsuppEqSum_19 {σ : Type} (n : ℕ) (μ : σ →₀ ℕ) :
    ((Finsupp.optionElim n μ).sum fun _ e => e) = n + μ.sum fun _ e => e := by
  rw [Finsupp.sum_option_index _ _ (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.optionElim_apply_none,
    Finsupp.some_optionElim]

private theorem supportLeTotalDegree {R : Type} [CommSemiring R] {s D : ℕ} (p : MvPolynomial (Fin s) R)
    (h : ∀ α ∈ p.support, (α.sum fun _ e => e) ≤ D) : p.support.card ≤ (D + 1) ^ s := by
  classical
  have hlt : ∀ α ∈ p.support, ∀ i, α i < D + 1 := fun α hα i =>
    Nat.lt_succ_of_le ((sumBound_19 α i).trans (h α hα))
  calc p.support.card ≤ (Finset.univ : Finset (Fin s → Fin (D + 1))).card := by
        refine Finset.card_le_card_of_injOn (fun α i => (⟨α i % (D + 1), Nat.mod_lt _ (Nat.succ_pos D)⟩ : Fin (D + 1)))
          (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _)) fun α hα β hβ hαβ => Finsupp.ext fun i => ?_
        have := congrArg (fun f : Fin s → Fin (D + 1) => (f i : ℕ)) hαβ
        simp only at this
        rwa [Nat.mod_eq_of_lt (hlt α hα i), Nat.mod_eq_of_lt (hlt β hβ i)] at this
    _ = (D + 1) ^ s := by simp

variable {F K : Type} [Field F] [Field K] [Algebra F K] {s : ℕ}

def spec {ε : Type} (e : ε → F) : MvPolynomial (ε ⊕ Fin s) ℤ →+* MvPolynomial (Fin s) F :=
  (map (aeval e).toRingHom).comp ((sumAlgEquiv ℤ (Fin s) ε).toRingHom.comp (rename Sum.swap).toRingHom)

theorem specEqAeval {ε : Type} (e : ε → F) (q : MvPolynomial (ε ⊕ Fin s) ℤ) :
    spec e q = map (aeval e).toRingHom (split q) := rfl

theorem specInProof_17 {ε : Type} (e : ε → F) (v : ε) : spec (s := s) e (X (.inl v)) = C (e v) := by
  simp [spec]

theorem specIdentity_26 {ε : Type} (e : ε → F) (i : Fin s) : spec e (X (.inr i)) = X i := by
  simp [spec]

theorem algebraMapEqAeval_4 {ε : Type} (e : ε → F) (T : Fin s → K) (q : MvPolynomial (ε ⊕ Fin s) ℤ) :
    derivationInProof_2 (algebraMap F K ∘ e) T q = aeval T (spec e q) := by
  have h : derivationInProof_2 (algebraMap F K ∘ e) T = (aeval T).toRingHom.comp (spec e) := by
    refine MvPolynomial.ringHom_ext (fun r => by simp) fun v => ?_
    cases v with
    | inl v => simp [derivationInProof_2, specInProof_17]
    | inr i => simp [derivationInProof_2, specIdentity_26]
  rw [h]
  rfl

theorem algebraMapEqSpec {ε : Type} (e : ε → F) (T : Fin s → K) (Θ : K)
    (w : Polynomial (MvPolynomial (ε ⊕ Fin s) ℤ)) :
    evalDerivation (algebraMap F K ∘ e) T Θ w = (w.map (spec e)).eval₂ (aeval T).toRingHom Θ := by
  rw [evalDerivation, Polynomial.eval₂_map]
  congr 1
  exact RingHom.ext fun q => algebraMapEqAeval_4 e T q

theorem degreeEqZero {T : Fin s → K} (hT : AlgebraicIndependent F T) {Θ : K}
    {P : Polynomial (MvPolynomial (Fin s) F)} (hP : P.Monic) (evalAeval_9 : P.eval₂ (aeval T).toRingHom Θ = 0) :
    ∃ W₀ : Polynomial (MvPolynomial (Fin s) F), W₀.Monic ∧ W₀ ∣ P ∧ W₀.eval₂ (aeval T).toRingHom Θ = 0 ∧
      ∀ q : Polynomial (MvPolynomial (Fin s) F), q.eval₂ (aeval T).toRingHom Θ = 0 → q.degree < W₀.degree →
        q = 0 := by
  let _ : Algebra (MvPolynomial (Fin s) F) K := (aeval T).toRingHom.toAlgebra
  have hinj : Function.Injective (algebraMap (MvPolynomial (Fin s) F) K) := hT
  have : FaithfulSMul (MvPolynomial (Fin s) F) K := (faithfulSMul_iff_algebraMap_injective _ _).2 hinj
  have hint : IsIntegral (MvPolynomial (Fin s) F) Θ := ⟨P, hP, evalAeval_9⟩
  refine ⟨minpoly _ Θ, minpoly.monic hint, minpoly.isIntegrallyClosed_dvd hint evalAeval_9, minpoly.aeval _ Θ,
    fun q hq hlt => ?_⟩
  by_contra h0
  exact absurd (minpoly.IsIntegrallyClosed.degree_le_of_ne_zero h0 hq) (not_le.2 hlt)

theorem algebraMapEqZero_30 {T : Fin s → K} {Θ : K} {W₀ : Polynomial (MvPolynomial (Fin s) F)}
    (hminImpl : ∀ q : Polynomial (MvPolynomial (Fin s) F), q.eval₂ (aeval T).toRingHom Θ = 0 → q.degree < W₀.degree →
      q = 0)
    {ε : Type} (e : ε → F) (w : Polynomial (MvPolynomial (ε ⊕ Fin s) ℤ)) (hw : w.degree < W₀.degree)
    (algebraMapInProof_183 : evalDerivation (algebraMap F K ∘ e) T Θ w = 0) (k : ℕ) : derivationInProof_2 (algebraMap F K ∘ e) T (w.coeff k) = 0 := by
  have h0 := hminImpl _ (by rwa [← algebraMapEqSpec]) (Polynomial.degree_map_le.trans_lt hw)
  rw [algebraMapEqAeval_4, ← Polynomial.coeff_map, h0, Polynomial.coeff_zero, map_zero]

abbrev CardCarrier (W₀ : Polynomial (MvPolynomial (Fin s) F)) : Type := Σ k : Fin W₀.natDegree, (W₀.coeff k).support

def finrankEqLogHeight (W₀ : Polynomial (MvPolynomial (Fin s) F)) : CardCarrier W₀ → F := fun p => (W₀.coeff p.1).coeff p.2

def mvPolynomialCardCarrier_4 {γ : Type} (W₀ : Polynomial (MvPolynomial (Fin s) F)) (k : Fin W₀.natDegree) :
    MvPolynomial ((γ ⊕ CardCarrier W₀) ⊕ Fin s) ℤ :=
  ∑ α ∈ (W₀.coeff k).support.attach, X (.inl (.inr ⟨k, α⟩)) * rename Sum.inr (monomial α.1 1)

def lift {γ : Type} (W₀ : Polynomial (MvPolynomial (Fin s) F)) :
    Polynomial (MvPolynomial ((γ ⊕ CardCarrier W₀) ⊕ Fin s) ℤ) :=
  Polynomial.X ^ W₀.natDegree + ∑ k : Fin W₀.natDegree, Polynomial.C (mvPolynomialCardCarrier_4 W₀ k) * Polynomial.X ^ (k : ℕ)

theorem specElim {γ : Type} (c : γ → F) (W₀ : Polynomial (MvPolynomial (Fin s) F)) (k : Fin W₀.natDegree) :
    spec (Sum.elim c (finrankEqLogHeight W₀)) (mvPolynomialCardCarrier_4 (γ := γ) W₀ k) = W₀.coeff k := by
  have hr : (spec (Sum.elim c (finrankEqLogHeight W₀))).comp
      (rename (R := ℤ) (Sum.inr : Fin s → (γ ⊕ CardCarrier W₀) ⊕ Fin s)).toRingHom = map (Int.castRingHom F) :=
    MvPolynomial.ringHom_ext (fun r => by simp) fun i => by simp [specIdentity_26]
  have hr' : ∀ p, spec (Sum.elim c (finrankEqLogHeight W₀)) (rename (Sum.inr : Fin s → (γ ⊕ CardCarrier W₀) ⊕ Fin s) p) =
      map (Int.castRingHom F) p := fun p => by rw [← hr]; rfl
  simp only [mvPolynomialCardCarrier_4, map_sum, map_mul, specInProof_17, hr', map_monomial, Sum.elim_inr, finrankEqLogHeight, C_mul_monomial,
    map_one, mul_one]
  conv_rhs => rw [← support_sum_monomial_coeff (W₀.coeff k)]
  exact Finset.sum_attach _ (fun α => monomial α ((W₀.coeff k).coeff α))

theorem liftInProof_28 {γ : Type} (W₀ : Polynomial (MvPolynomial (Fin s) F)) : (lift (γ := γ) W₀).Monic :=
  Polynomial.monic_X_pow_add (Polynomial.degree_sum_fin_lt _)

theorem liftInProof_29 {γ : Type} (c : γ → F) {W₀ : Polynomial (MvPolynomial (Fin s) F)} (monicInProof_36 : W₀.Monic) :
    (lift (γ := γ) W₀).map (spec (Sum.elim c (finrankEqLogHeight W₀))) = W₀ := by
  simp only [lift, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_sum,
    Polynomial.map_mul, Polynomial.map_C, specElim]
  rw [Fin.sum_univ_eq_sum_range (fun i => Polynomial.C (W₀.coeff i) * Polynomial.X ^ i)]
  exact monicInProof_36.as_sum.symm

theorem liftInProof_31 {γ : Type} (c : γ → F) {W₀ : Polynomial (MvPolynomial (Fin s) F)} (monicInProof_36 : W₀.Monic) :
    (lift (γ := γ) W₀).degree = W₀.degree := by
  conv_rhs => rw [← liftInProof_29 c monicInProof_36]
  exact ((liftInProof_28 W₀).degree_map _).symm

theorem boundedDegreeNatDegree_3 {γ : Type} (W₀ : Polynomial (MvPolynomial (Fin s) F)) {D N : ℕ}
    (hD : ∀ k, ∀ α ∈ (W₀.coeff k).support, (α.sum fun _ e => e) ≤ D) (hN : ∀ k, (W₀.coeff k).support.card ≤ N)
    (j : ℕ) : Bounded (1 + D + N + W₀.natDegree + 1) ((lift (γ := γ) W₀).coeff j) := by
  have hlowImpl : ∀ k, Bounded (1 + D + N) (mvPolynomialCardCarrier_4 (γ := γ) W₀ k) := by
    intro k
    refine boundedDegree (by have := hN k; simp only [Finset.card_attach]; omega)
      (boundedDegreeMembership_2 _ _ fun α _ => boundedDegree_3 (boundedDegreeMvPolynomial _) (boundedDegreeRename (boundedDegreeDegree α.1 (hD k α.1 α.2)) _))
  simp only [lift, Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.finsetSum_coeff,
    Polynomial.coeff_C_mul_X_pow]
  refine boundedDegree_6 (boundedDegree le_rfl ?_) ?_
  · split_ifs
    · exact boundedDegreeMvPolynomial_2 _
    · exact boundedDegreeMvPolynomial_3 _
  · simpa using boundedDegreeMembership_2 (g := 1 + D + N) Finset.univ
      (fun k : Fin W₀.natDegree => if j = (k : ℕ) then mvPolynomialCardCarrier_4 (γ := γ) W₀ k else 0) fun k _ => by
        split_ifs
        · exact hlowImpl k
        · exact boundedDegreeMvPolynomial_3 _

theorem optionEquivLeftLeAdd {R : Type} [CommSemiring R] (V : Polynomial (MvPolynomial (Fin s) R)) {D₁ D₂ : ℕ}
    (h1 : V.natDegree ≤ D₁) (h2 : ∀ j, (V.coeff j).totalDegree ≤ D₂) :
    ((optionEquivLeft R (Fin s)).symm V).totalDegree ≤ D₁ + D₂ := by
  refine Finset.sup_le fun β hβ => ?_
  rw [← Finsupp.optionElim_some β] at hβ ⊢
  rw [← mem_support_coeff_optionEquivLeft, AlgEquiv.apply_symm_apply] at hβ
  rw [finsuppEqSum_19]
  have hn : V.coeff (β none) ≠ 0 := fun h0 => by simp [h0] at hβ
  exact Nat.add_le_add ((Polynomial.le_natDegree_of_ne_zero hn).trans h1) ((le_totalDegree hβ).trans (h2 _))

theorem totalDegreeBound_5 {σ : Type} {p q : MvPolynomial σ F} (h : p ∣ q) (hq : q ≠ 0) :
    p.totalDegree ≤ q.totalDegree := by
  obtain ⟨r, rfl⟩ := h
  rw [totalDegree_mul_of_isDomain (left_ne_zero_of_mul hq) (right_ne_zero_of_mul hq)]
  exact Nat.le_add_right _ _

private theorem cardLeAnalyticAt {a : ℕ} {G : ℕ → ℕ} (hG : MonotoneCondition a G) (b : ℕ) : (b + 2) ^ 3 ≤ G b :=
  calc (b + 2) ^ 3 ≤ (a + b + 2) ^ 3 := Nat.pow_le_pow_left (by omega) _
    _ ≤ (a + b + 2) ^ (a + 10) ^ 2 :=
      Nat.pow_le_pow_right (by omega) ((by norm_num : 3 ≤ 10 ^ 2).trans (Nat.pow_le_pow_left (by omega) 2))
    _ ≤ G b := hG.2 b

private theorem finsuppLeCard {a g s m : ℕ} {G : ℕ → ℕ} (hG : MonotoneCondition a G) (hs : s ≤ a) (hm : m ≤ g) :
    m * (2 * g + 1) ^ s ≤ G g ∧ 1 + 2 * g + (2 * g + 1) ^ s + m + 1 ≤ G g := by
  obtain ⟨X, hAlgebraMapEqEval⟩ : ∃ X, X = a + g + 2 := ⟨_, rfl⟩
  have hX : 2 ≤ X := by omega
  have hSubmoduleSubfieldIdentity_2 : g + 2 ≤ X := by omega
  have h1 : 2 * g + 1 ≤ X ^ 2 := by
    have := Nat.mul_le_mul hSubmoduleSubfieldIdentity_2 hSubmoduleSubfieldIdentity_2
    rw [sq]; nlinarith
  have hY : (2 * g + 1) ^ s ≤ X ^ (2 * a) :=
    calc (2 * g + 1) ^ s ≤ (X ^ 2) ^ s := Nat.pow_le_pow_left h1 _
      _ = X ^ (2 * s) := by rw [← pow_mul]
      _ ≤ X ^ (2 * a) := Nat.pow_le_pow_right (by omega) (by omega)
  have hHahnSeriesIdentity : 0 < X ^ (2 * a) := Nat.pow_pos (by omega)
  have ha : 2 * a + 3 ≤ (a + 10) ^ 2 := by
    have := Nat.mul_le_mul_left (a + 10) (show 2 ≤ a + 10 by omega)
    rw [sq]; linarith
  have hcastInProof : X ^ (2 * a + 3) ≤ G g := by
    refine le_trans (Nat.pow_le_pow_right (by omega) ha) ?_
    rw [hAlgebraMapEqEval]; exact hG.2 g
  have hpowImpl : X ^ (2 * a + 3) = X ^ 3 * X ^ (2 * a) := by rw [pow_add, mul_comm]
  have h4 : 4 * X ≤ X ^ 3 := by
    rw [pow_succ]; exact Nat.mul_le_mul_right X (Nat.pow_le_pow_left hX 2)
  constructor
  · calc m * (2 * g + 1) ^ s ≤ X * X ^ (2 * a) := Nat.mul_le_mul (by omega) hY
      _ ≤ X ^ 3 * X ^ (2 * a) := Nat.mul_le_mul_right _ (by omega)
      _ = X ^ (2 * a + 3) := hpowImpl.symm
      _ ≤ G g := hcastInProof
  · have e1 : 3 * X ≤ 3 * X * X ^ (2 * a) := Nat.le_mul_of_pos_right _ hHahnSeriesIdentity
    have e2 : X ^ (2 * a) ≤ X * X ^ (2 * a) := Nat.le_mul_of_pos_left _ (by omega)
    have e3Impl : 4 * X * X ^ (2 * a) ≤ X ^ 3 * X ^ (2 * a) := Nat.mul_le_mul_right _ h4
    calc 1 + 2 * g + (2 * g + 1) ^ s + m + 1 ≤ 3 * X + X ^ (2 * a) := by omega
      _ ≤ 4 * X * X ^ (2 * a) := by rw [show 4 * X * X ^ (2 * a) = 3 * X * X ^ (2 * a) + X * X ^ (2 * a) by ring]; omega
      _ ≤ X ^ 3 * X ^ (2 * a) := e3Impl
      _ = X ^ (2 * a + 3) := hpowImpl.symm
      _ ≤ G g := hcastInProof

private theorem exceptionalLeLogHeight {a g : ℕ} {G : ℕ → ℕ} (hG : MonotoneCondition a G) {H : ℝ} (hH : 1 ≤ H) :
    (G (2 * g) : ℝ) * (1 + G g * (1 + g * H)) ≤ (G^[3] g : ℕ) * H := by
  have hlinImpl : ∀ b, 4 * (b + 2) ≤ G b := fun b => by
    refine le_trans ?_ (cardLeAnalyticAt hG b)
    rw [pow_succ]; exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (show 2 ≤ b + 2 by omega) 2)
  have h2g : 2 * g ≤ G g := le_trans (show 2 * g ≤ 4 * (g + 2) by omega) (hlinImpl g)
  have hB : G (2 * g) ≤ G (G g) := hG.1 h2g
  have hgA : g + 2 ≤ G g := le_trans (show g + 2 ≤ 4 * (g + 2) by omega) (hlinImpl g)
  have hAC : G g ≤ G (G g) := le_trans (show G g ≤ 4 * (G g + 2) by omega) (hlinImpl (G g))
  have hCE : G (G g) ^ 3 ≤ G (G (G g)) :=
    le_trans (Nat.pow_le_pow_left (by omega) _) (cardLeAnalyticAt hG (G (G g)))
  have hnatImpl : G (2 * g) * (G g * G g) ≤ G^[3] g := by
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    calc G (2 * g) * (G g * G g) ≤ G (G g) * (G (G g) * G (G g)) := Nat.mul_le_mul hB (Nat.mul_le_mul hAC hAC)
      _ = G (G g) ^ 3 := by ring
      _ ≤ _ := hCE
  have hPowIdentity_27 : (G (2 * g) : ℝ) * ((G g : ℝ) * G g) ≤ (G^[3] g : ℕ) := by exact_mod_cast hnatImpl
  have hAddIdentity_405 : (g : ℝ) + 2 ≤ G g := by exact_mod_cast hgA
  have hB0 : (0 : ℝ) ≤ G (2 * g) := Nat.cast_nonneg _
  have hA0Impl : (0 : ℝ) ≤ G g := Nat.cast_nonneg _
  have hg0 : (0 : ℝ) ≤ g := Nat.cast_nonneg _
  have e1 : (G g : ℝ) * (g + 2) ≤ G g * G g := mul_le_mul_of_nonneg_left hAddIdentity_405 hA0Impl
  have e2 : (G g : ℝ) * (g + 2) * H ≤ G g * G g * H := mul_le_mul_of_nonneg_right e1 (by linarith)
  have e3Impl : (G g : ℝ) * 1 ≤ G g * H := mul_le_mul_of_nonneg_left hH hA0Impl
  have hinner : 1 + (G g : ℝ) * (1 + g * H) ≤ (G g * G g) * H := by nlinarith
  calc (G (2 * g) : ℝ) * (1 + G g * (1 + g * H)) ≤ G (2 * g) * ((G g * G g) * H) :=
        mul_le_mul_of_nonneg_left hinner hB0
    _ = (G (2 * g) * (G g * G g)) * H := by ring
    _ ≤ (G^[3] g : ℕ) * H := mul_le_mul_of_nonneg_right hPowIdentity_27 (by linarith)

end NumberFieldPolynomialCondition_3

open NumberFieldPolynomialCondition_3 in
theorem specMonic_2 : MonotoneConditionCondition_17 := by
  intro a G hG hQ hF F K γ _ _ _ _ _ s g c T Θ W H hs hγ maximalIdealValuation_2 hB hH hc hT oneLeExpExp _
  classical
  set P₀ := W.map (spec c) with hP₀
  have hMonicIdentity_14 : P₀.Monic := maximalIdealValuation_2.map _
  have hEvalIdentity_72 : P₀.eval₂ (aeval T).toRingHom Θ = 0 := by rw [← algebraMapEqSpec]; exact oneLeExpExp
  obtain ⟨W₀, hSpec_4, hdvd, hSpec_6, hminImpl⟩ := degreeEqZero hT hMonicIdentity_14 hEvalIdentity_72
  have hNatDegreeEqPolynomial_4 : P₀.natDegree ≤ g := Polynomial.natDegree_map_le.trans hB.1
  have hm : W₀.natDegree ≤ g := (Polynomial.natDegree_le_of_dvd hdvd hMonicIdentity_14.ne_zero).trans hNatDegreeEqPolynomial_4
  set P := (optionEquivLeft F (Fin s)).symm P₀ with hP
  set V := (optionEquivLeft F (Fin s)).symm W₀ with hV
  have hP0 : P ≠ 0 := by
    intro h0
    exact hMonicIdentity_14.ne_zero ((optionEquivLeft F (Fin s)).symm.injective (h0.trans (map_zero _).symm))
  have hAddBound_24 : V ∣ P := map_dvd _ hdvd
  have hPdeg : P.totalDegree ≤ 2 * g := by
    refine (optionEquivLeftLeAdd P₀ hNatDegreeEqPolynomial_4 (D₂ := g) fun j => ?_).trans (by omega)
    rw [hP₀, Polynomial.coeff_map, specEqAeval]
    exact (mvPolynomialLeTotalDegree _ _).trans ((totalDegreeBound_26 _).trans (hB.2 j).1)
  have hCoeffIdentity_41 : ∀ k α, V.coeff (Finsupp.optionElim k α) = (W₀.coeff k).coeff α := by
    intro k α
    rw [← optionEquivLeft_coeff_coeff, hV, AlgEquiv.apply_symm_apply]
  have hD : ∀ k, ∀ α ∈ (W₀.coeff k).support, (α.sum fun _ e => e) ≤ 2 * g := by
    intro k α hα
    have hα' : Finsupp.optionElim k α ∈ V.support := by
      rw [mem_support_iff, hCoeffIdentity_41]; exact mem_support_iff.1 hα
    have := (le_totalDegree hα').trans ((totalDegreeBound_5 hAddBound_24 hP0).trans hPdeg)
    rw [finsuppEqSum_19] at this
    omega
  have hN : ∀ k, (W₀.coeff k).support.card ≤ (2 * g + 1) ^ s := fun k => supportLeTotalDegree _ (hD k)
  obtain ⟨hcountImpl, hsize⟩ := finsuppLeCard hG hs hm
  have hIteratedPreimageMembership : ∑ l, ht (c l) ≤ g * H := by
    calc ∑ l, ht (c l) ≤ (Finset.univ : Finset γ).card • H := Finset.sum_le_card_nsmul _ _ _ fun l _ => hc l
      _ = card γ * H := by rw [nsmul_eq_mul, Finset.card_univ]
      _ ≤ g * H := mul_le_mul_of_nonneg_right (by exact_mod_cast hγ) (by linarith)
  have hCoeffEqBy_9 : ∀ β, ht (P.coeff β) ≤ G g * (1 + g * H) := by
    intro β
    rw [← Finsupp.optionElim_some β, ← optionEquivLeft_coeff_coeff, hP, AlgEquiv.apply_symm_apply, hP₀,
      Polynomial.coeff_map, specEqAeval, coeff_map]
    refine (hQ g F γ c _ ⟨(split (W.coeff (β none))).coeff β.some, 1, boundedDegreeCoeff (hB.2 _) _,
      boundedDegreeMvPolynomial_2 g, by simp, by simp⟩).trans ?_
    have hG0Impl : (0 : ℝ) ≤ G g := Nat.cast_nonneg _
    gcongr
  have hHPdegIdentity := hF (2 * g) F (Option (Fin s)) P V (G g * (1 + g * H)) (by simp; omega) hP0 hPdeg hCoeffEqBy_9 hAddBound_24
    ⟨Finsupp.optionElim W₀.natDegree 0, by rw [hCoeffIdentity_41, hSpec_4.coeff_natDegree]; simp⟩
  refine ⟨CardCarrier W₀, inferInstance, finrankEqLogHeight W₀, lift W₀, liftInProof_28 W₀, ?_, ⟨?_, fun j => ?_⟩, fun p => ?_, ?_,
    fun w hw algebraMapInProof_183 k => ?_, fun δ' d' w hw algebraMapInProof_183 k => ?_⟩
  · calc card (CardCarrier W₀) = ∑ k : Fin W₀.natDegree, (W₀.coeff k).support.card := by
          simp [Fintype.card_sigma]
      _ ≤ ∑ _k : Fin W₀.natDegree, (2 * g + 1) ^ s := Finset.sum_le_sum fun k _ => hN k
      _ = W₀.natDegree * (2 * g + 1) ^ s := by simp
      _ ≤ G g := hcountImpl
  · rw [Polynomial.natDegree_eq_of_degree_eq (liftInProof_31 c hSpec_4)]
    omega
  · exact boundedDegree (by omega) (boundedDegreeNatDegree_3 W₀ hD hN j)
  · rw [finrankEqLogHeight, ← hCoeffIdentity_41]
    exact (hHPdegIdentity _).trans (exceptionalLeLogHeight hG hH)
  · rw [algebraMapEqSpec, liftInProof_29 c hSpec_4]; exact hSpec_6
  · exact algebraMapEqZero_30 hminImpl _ w (hw.trans_eq (liftInProof_31 c hSpec_4)) algebraMapInProof_183 k
  · refine algebraMapEqZero_30 hminImpl _ w (hw.trans_eq ?_) algebraMapInProof_183 k
    rw [(liftInProof_28 W₀).degree_map, liftInProof_31 c hSpec_4]

end Arithmetic.Variants.PointsImpl.HeightTransferCondition_2
