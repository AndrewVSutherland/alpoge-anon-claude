module
public import P.DiophantineApplications.CurveDerivativeSizes.LiftConditionCondition
import P.DiophantineApplications.CurveDerivativeSizes.AlgebraMapLeTotalDegree

@[expose] public section

noncomputable section
namespace Corollaries.Curves
open NumberField Module Polynomial Arithmetic.V Arithmetic.V.EffectiveForm AbcStatement Corollaries.ModelValuationSubringFieldAdjoinData Corollaries.Curves.HabcdZsmulOneTheory

private abbrev CorollariesCurvesCarrier (g : ℕ) (φ S : Type) : Type :=
  (Fin (g + 1) × Fin (g + 1)) ⊕ (φ × Fin (g + 1) × Fin (g + 1)) ⊕ (φ × Fin (g + 1)) ⊕ S

private abbrev CorollariesCurvesCarrier_2 (M φ U : Type) : Type := Option (M ⊕ (M × φ) ⊕ U)

private def inlInr_134 {M φ U : Type} : CorollariesCurvesCarrier_2 M φ U → ℕ
  | none => 0
  | some (.inl _) => 0
  | some (.inr (.inl _)) => 1
  | some (.inr (.inr _)) => 2

open MvPolynomial in
private def mvPolynomialInProof_727 (g : ℕ) {M φ S U : Type} (aMembership mulSumProdUnivTwo : U → MvPolynomial (M × φ) ℤ) :
    CorollariesCurvesCarrier_2 M φ U → MvPolynomial (CorollariesCurvesCarrier g φ S ⊕ M ⊕ CorollariesCurvesCarrier_2 M φ U) ℤ
  | none => X (.inr (.inr none))
  | some (.inl i) => ∑ differentiableOnIdentity : Fin (g + 1) × Fin (g + 1),
      X (.inl (.inl differentiableOnIdentity)) * X (.inr (.inl i)) ^ (differentiableOnIdentity.2 : ℕ) *
        X (.inr (.inr (some (.inl i)))) ^ (differentiableOnIdentity.1 : ℕ)
  | some (.inr (.inl (i, f))) => (∑ b : Fin (g + 1), X (.inl (.inr (.inr (.inl (f, b))))) *
      X (.inr (.inl i)) ^ (b : ℕ)) * X (.inr (.inr (some (.inr (.inl (i, f)))))) -
      ∑ differentiableOnIdentity : Fin (g + 1) × Fin (g + 1), X (.inl (.inr (.inl (f, differentiableOnIdentity.1, differentiableOnIdentity.2)))) *
        X (.inr (.inl i)) ^ (differentiableOnIdentity.2 : ℕ) * X (.inr (.inr (some (.inl i)))) ^ (differentiableOnIdentity.1 : ℕ)
  | some (.inr (.inr u)) => rename (fun p => .inr (.inr (some (.inr (.inl p))))) (mulSumProdUnivTwo u) *
      X (.inr (.inr (some (.inr (.inr u))))) -
      rename (fun p => .inr (.inr (some (.inr (.inl p))))) (aMembership u)

open MvPolynomial in
private theorem mvPolynomialEqZero_36 {σ τ : Type} (f : σ → τ) (j : τ) (hf : ∀ a, f a ≠ j)
    (p : MvPolynomial σ ℤ) : MvPolynomial.pderiv j (MvPolynomial.rename f p) = 0 := by
  classical
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p a hp =>
    simp [Derivation.leibniz, hp, MvPolynomial.pderiv_X, hf a]

open MvPolynomial in
private theorem pderivInr_3 (g : ℕ) {M φ S U : Type}
    (aMembership mulSumProdUnivTwo : U → MvPolynomial (M × φ) ℤ) (r j : CorollariesCurvesCarrier_2 M φ U) (hJNeR : j ≠ r)
    (hrk : inlInr_134 r ≤ inlInr_134 j) :
    pderiv (.inr (.inr j)) (mvPolynomialInProof_727 (S := S) g aMembership mulSumProdUnivTwo r) = 0 := by
  classical
  rcases r with _ | (i | ⟨i, f⟩ | u) <;> rcases j with _ | (j | ⟨j, f'⟩ | u') <;>
    simp_all [mvPolynomialInProof_727, inlInr_134, map_sum, Derivation.leibniz, Derivation.leibniz_pow,
      mvPolynomialEqZero_36]

open MvPolynomial in
private theorem pderivInr_2 (g : ℕ) {M φ S U : Type}
    (aMembership mulSumProdUnivTwo : U → MvPolynomial (M × φ) ℤ) :
    pderiv (.inr (.inr none)) (mvPolynomialInProof_727 (S := S) g aMembership mulSumProdUnivTwo none) = 1 ∧
    (∀ i, pderiv (.inr (.inr (some (.inl i)))) (mvPolynomialInProof_727 (S := S) g aMembership mulSumProdUnivTwo (some (.inl i))) =
      ∑ differentiableOnIdentity : Fin (g + 1) × Fin (g + 1), X (.inl (.inl differentiableOnIdentity)) * X (.inr (.inl i)) ^ (differentiableOnIdentity.2 : ℕ) *
        (((differentiableOnIdentity.1 : ℕ) : MvPolynomial (CorollariesCurvesCarrier g φ S ⊕ M ⊕ CorollariesCurvesCarrier_2 M φ U) ℤ) *
          X (.inr (.inr (some (.inl i)))) ^ ((differentiableOnIdentity.1 : ℕ) - 1))) ∧
    (∀ i f, pderiv (.inr (.inr (some (.inr (.inl (i, f))))))
        (mvPolynomialInProof_727 (S := S) g aMembership mulSumProdUnivTwo (some (.inr (.inl (i, f))))) =
      ∑ b : Fin (g + 1), X (.inl (.inr (.inr (.inl (f, b))))) * X (.inr (.inl i)) ^ (b : ℕ)) ∧
    ∀ u, pderiv (.inr (.inr (some (.inr (.inr u)))))
        (mvPolynomialInProof_727 (S := S) g aMembership mulSumProdUnivTwo (some (.inr (.inr u)))) =
      rename (fun p => .inr (.inr (some (.inr (.inl p))))) (mulSumProdUnivTwo u) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [mvPolynomialInProof_727]
  · intro i
    simp [mvPolynomialInProof_727, map_sum, Derivation.leibniz, Derivation.leibniz_pow]
  · intro i f
    simp [mvPolynomialInProof_727, map_sum, Derivation.leibniz, Derivation.leibniz_pow]
  · intro u
    have h0 : ∀ w : MvPolynomial (M × φ) ℤ,
        pderiv (Sum.inr (Sum.inr (some (Sum.inr (Sum.inr u)))) :
            CorollariesCurvesCarrier g φ S ⊕ M ⊕ CorollariesCurvesCarrier_2 M φ U)
          (rename (fun p : M × φ => (Sum.inr (Sum.inr (some (Sum.inr (Sum.inl p)))) :
            CorollariesCurvesCarrier g φ S ⊕ M ⊕ CorollariesCurvesCarrier_2 M φ U)) w) = 0 :=
      fun w => mvPolynomialEqZero_36 _ _ (fun p => by simp) w
    simp [mvPolynomialInProof_727, Derivation.leibniz, h0]

private theorem boundedDegreeMvPolynomial_109 (hBd : MvPolynomialBoundedDegreeCondition) (g : ℕ) {M φ S U : Type}
    (aMembership mulSumProdUnivTwo : U → MvPolynomial (M × φ) ℤ) (ha : ∀ u, Bounded g (aMembership u)) (hb : ∀ u, Bounded g (mulSumProdUnivTwo u))
    (r : CorollariesCurvesCarrier_2 M φ U) : Bounded (3 * (g + 2) ^ 2) (mvPolynomialInProof_727 (S := S) g aMembership mulSumProdUnivTwo r) := by
  classical
  set V := CorollariesCurvesCarrier g φ S ⊕ M ⊕ CorollariesCurvesCarrier_2 M φ U
  have mono : ∀ {a b : ℕ} {P : MvPolynomial V ℤ}, a ≤ b → Bounded a P → Bounded b P :=
    fun {a b P} h hP => (hBd V V a b P P).1 h hP
  have hX : ∀ v : V, Bounded 1 (MvPolynomial.X v : MvPolynomial V ℤ) :=
    fun v => (hBd V V 0 0 0 0).2.2.1 v
  have hneg : ∀ {a : ℕ} {P : MvPolynomial V ℤ}, Bounded a P → Bounded a (-P) :=
    fun {a P} hP => (hBd V V a 0 P P).2.2.2.2.1 hP
  have haddImpl : ∀ {a : ℕ} {P Q : MvPolynomial V ℤ}, Bounded a P → Bounded a Q →
      Bounded (a + 1) (P + Q) :=
    fun {a P Q} hP hQ => (hBd V V a 0 P Q).2.2.2.2.2.1 hP hQ
  have hmul : ∀ {a b : ℕ} {P Q : MvPolynomial V ℤ}, Bounded a P → Bounded b Q →
      Bounded (a + b) (P * Q) :=
    fun {a b P Q} hP hQ => (hBd V V a b P Q).2.2.2.2.2.2.1 hP hQ
  have hpowImpl : ∀ {a : ℕ} {P : MvPolynomial V ℤ} (k : ℕ), Bounded a P → Bounded (k * a) (P ^ k) :=
    fun {a P} k hP => (hBd V V a 0 P P).2.2.2.2.2.2.2.1 hP k
  have hAevalIdentity_4 : ∀ {a : ℕ} {P : MvPolynomial (M × φ) ℤ} (f : M × φ → V), Bounded a P →
      Bounded a (MvPolynomial.rename f P) :=
    fun {a P} f hP => (hBd (M × φ) V a 0 P P).2.2.2.2.2.2.2.2.2.1 hP f
  have hsum : ∀ {ι : Type} {a : ℕ} (s : Finset ι) (f : ι → MvPolynomial V ℤ),
      (∀ i ∈ s, Bounded a (f i)) → Bounded (a + s.card) (∑ i ∈ s, f i) :=
    fun {ι a} s f hf => ((hBd V ι a 0 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 s f hf).1
  have hsub : ∀ {a : ℕ} {P Q : MvPolynomial V ℤ}, Bounded a P → Bounded a Q →
      Bounded (a + 1) (P - Q) :=
    fun hP hQ => by rw [sub_eq_add_neg]; exact haddImpl hP (hneg hQ)
  have htermImpl : ∀ (c t y : V) (a b : ℕ), a ≤ g → b ≤ g →
      Bounded (2 * g + 1)
        (MvPolynomial.X c * MvPolynomial.X t ^ b * MvPolynomial.X y ^ a : MvPolynomial V ℤ) := by
    intro c t y a b ha hb
    exact mono (by nlinarith) (hmul (hmul (hX c) (hpowImpl b (hX t))) (hpowImpl a (hX y)))
  have hP : ∀ (c : Fin (g + 1) × Fin (g + 1) → V) (t y : V),
      Bounded (2 * g + 1 + (g + 1) ^ 2) (∑ differentiableOnIdentity : Fin (g + 1) × Fin (g + 1), MvPolynomial.X (c differentiableOnIdentity) *
        MvPolynomial.X t ^ (differentiableOnIdentity.2 : ℕ) * MvPolynomial.X y ^ (differentiableOnIdentity.1 : ℕ) : MvPolynomial V ℤ) := by
    intro c t y
    have h := hsum (Finset.univ : Finset (Fin (g + 1) × Fin (g + 1))) _
      (fun differentiableOnIdentity _ => htermImpl (c differentiableOnIdentity) t y differentiableOnIdentity.1 differentiableOnIdentity.2 (Nat.lt_succ_iff.mp differentiableOnIdentity.1.2)
        (Nat.lt_succ_iff.mp differentiableOnIdentity.2.2))
    simpa [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, sq] using h
  have hB : ∀ (c : Fin (g + 1) → V) (t : V),
      Bounded (2 * g + 2) (∑ b : Fin (g + 1), MvPolynomial.X (c b) * MvPolynomial.X t ^ (b : ℕ) :
        MvPolynomial V ℤ) := by
    intro c t
    have h := hsum (Finset.univ : Finset (Fin (g + 1))) _
      (fun b _ => mono (a := 1 + (b : ℕ) * 1) (b := g + 1) (by have := b.2; omega)
        (hmul (hX (c b)) (hpowImpl b (hX t))))
    rw [Finset.card_univ, Fintype.card_fin] at h
    exact mono (by omega) h
  rcases r with _ | i | ⟨i, f⟩ | u
  · exact mono (Nat.one_le_iff_ne_zero.mpr (by positivity)) (hX _)
  · exact mono (by nlinarith) (hP _ _ _)
  · refine mono (a := 2 * g + 3 + (g + 1) ^ 2 + 1) (by nlinarith) (hsub ?_ ?_)
    · exact mono (by nlinarith) (hmul (hB _ _) (hX _))
    · exact mono (by nlinarith) (hP _ _ _)
  · refine mono (a := g + 1 + 1) (by nlinarith) (hsub ?_ ?_)
    · exact hmul (hAevalIdentity_4 _ (hb u)) (hX _)
    · exact mono (by omega) (hAevalIdentity_4 _ (ha u))

private def inlMatrix {L M φ U : Type} [Zero L] (matrixInProof_30 idealQuotient : M → L) (hMap_314 : M × φ → L) (mulEqOneCommIsNilpotent : U → L) :
    M ⊕ CorollariesCurvesCarrier_2 M φ U → L
  | .inl i => matrixInProof_30 i
  | .inr none => 0
  | .inr (some (.inl i)) => idealQuotient i
  | .inr (some (.inr (.inl p))) => hMap_314 p
  | .inr (some (.inr (.inr u))) => mulEqOneCommIsNilpotent u

private def inlInr_122 {F : Type} (g : ℕ) {φ S : Type} (c₀ : Fin (g + 1) × Fin (g + 1) → F)
    (isAdicCompleteIdeal_2 : φ × Fin (g + 1) × Fin (g + 1) → F) (cBImpl : φ × Fin (g + 1) → F) (cS : S → F) :
    CorollariesCurvesCarrier g φ S → F
  | .inl differentiableOnIdentity => c₀ differentiableOnIdentity
  | .inr (.inl p) => isAdicCompleteIdeal_2 p
  | .inr (.inr (.inl p)) => cBImpl p
  | .inr (.inr (.inr s)) => cS s

open MvPolynomial in
theorem hcardHeightNonneg : ValuationConditionCondition_26 := by
  intro hV hAlgebraMapIdentity_8 hBd hE G hG hR F K _ _ _ _ P₀ t y D g H A M φ _ _ _ _ _ P q Φ 𝒰 S hmodImpl hDt hdegImpl hFinrankIdentity
    hcard hrep h𝒰 hS
  classical
  obtain ⟨hVr, -⟩ := hV F K
  obtain ⟨hUnivGtGood, injectiveAlgebraMap_25⟩ := hR F K P₀ t y D g H hmodImpl hDt hdegImpl hFinrankIdentity
  have hH : 0 ≤ H := (heightNonneg_4 P₀).trans hFinrankIdentity
  obtain ⟨hgT, hGT, hPowLeT_3, hPowEqInvPow⟩ := gLePow_2 hAlgebraMapIdentity_8 hG g
  obtain ⟨hN1, hN2, hPowBound_4, extInProof_11, extInProof_19, hPowEqLeTrans_9, extInProof_21⟩ := addLePow_93 g (G g) (G^[3] g) (Fintype.card M)
    (Fintype.card φ) 𝒰.card S.card (G^[40] g) hcard hgT hGT hPowLeT_3 hPowEqInvPow
  have hv0Impl : ∀ O : pointsImpl F K, valueImpl O 0 = 0 := fun O => by
    obtain ⟨ψ, hψ, -⟩ := hVr O
    simpa using (hψ 0).symm
  have hFibreIdentity := hrep
  choose Af FInProof hBDistinct hAevalEqMulLeMulRight hAevalEqMulLeMulRight_2 hByIdentity_48 hHH_2 encardUnionLe using hrep
  have hq : ∀ u : {u // u ∈ 𝒰}, ∃ a b : MvPolynomial (M × φ) ℤ, Bounded g a ∧ Bounded g b ∧
      aeval (fun p : M × φ => P.x (.inr p.1) (Φ p.2)) b ≠ 0 ∧
      aeval (fun p : M × φ => P.x (.inr p.1) (Φ p.2)) b * (u : P.L) =
        aeval (fun p : M × φ => P.x (.inr p.1) (Φ p.2)) a :=
    fun u => (h𝒰 u u.2).2
  choose aMembership mulSumProdUnivTwo hALeB hStepEqLeISup complexInProof_10 hab using hq
  have hane : ∀ u : {u // u ∈ 𝒰}, aeval (fun p : M × φ => P.x (.inr p.1) (Φ p.2)) (aMembership u) ≠ 0 := by
    intro u h
    rw [← hab u] at h
    exact (h𝒰 u u.2).1 ((mul_eq_zero.mp h).resolve_left (complexInProof_10 u))
  set uLiftPlace : K := (derivative P₀).eval₂ (aeval t : F[X] →ₐ[F] K).toRingHom y with hPY
  have hEncardUnionLe_2 : uLiftPlace ≠ 0 := derivativeNeZero_2 hmodImpl
  obtain ⟨hSubfieldIdentity_4, hEncardUnionLe_5⟩ := degreeLeEqCoeff P₀ g hdegImpl
  have hInlConditionEqBy_3 : InlCondition F t y g (H + g + 1) uLiftPlace := by
    refine ⟨derivative P₀, 1, one_ne_zero, hSubfieldIdentity_4, by simp, fun i j => ?_, fun j => ?_,
      by simp [hPY]⟩
    · rw [hEncardUnionLe_5]
      by_cases hi : i + 1 ≤ g
      · rw [mul_comm]
        refine (mulLeAdd_41 _ _).trans ?_
        have := heightNonneg_3 P₀ (i + 1) j
        have : ((i + 1 : ℕ) : ℝ) ≤ g := by exact_mod_cast hi
        linarith
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (p := P₀) (by have := hdegImpl.1; omega),
          Polynomial.coeff_zero, zero_mul, (unfoldHeightEq).1]
        positivity
    · rw [Polynomial.coeff_one]
      split_ifs <;> simp only [(unfoldHeightEq).1, (unfoldHeightEq).2] <;> positivity
  obtain ⟨-, hMulEqMulAssoc⟩ := hR F K P₀ t y D g (H + g + 1) hmodImpl hDt hdegImpl (by linarith)
  have hValueNonneg_119 : ∀ f, aeval t (FInProof f) ≠ 0 := fun f h => hmodImpl.transcendental ⟨FInProof f, hBDistinct f, h⟩
  have hRepEqLeFloor : ∀ f, InlCondition F t y g H (aeval t (FInProof f)) := by
    intro f
    refine ⟨Polynomial.C (FInProof f), 1, one_ne_zero, ⟨by simp, fun i => ?_⟩, by simp, fun i j => ?_,
      fun j => ?_, by simp⟩
    · rw [Polynomial.coeff_C]; split_ifs
      · exact hAevalEqMulLeMulRight_2 f
      · simp
    · rw [Polynomial.coeff_C]; split_ifs
      · exact hHH_2 f j
      · simp [(unfoldHeightEq).1, hH]
    · rw [Polynomial.coeff_one]
      split_ifs <;> simp [(unfoldHeightEq).1, (unfoldHeightEq).2, hH]
  let pointsInProof_19 : K → Set (pointsImpl F K) := fun a =>
    {O | (G g : ℝ) * (1 + H + ht (valueImpl O t) + ht (valueImpl O y)) < ht (valueImpl O a)}
  let B : Set (pointsImpl F K) := {O | ¬(t ∈ O.1 ∧ y ∈ O.1 ∧ ∀ f ∈ O.1, D f ∈ O.1)} ∪
    {O | valueImpl O uLiftPlace = 0} ∪ ⋃ f, ({O | valueImpl O (aeval t (FInProof f)) = 0} ∪ pointsInProof_19 (Φ f))
  have hexc : ∀ f, (pointsInProof_19 (Φ f)).encard ≤ G g := by
    intro f
    by_cases hf : Φ f = 0
    · have : pointsInProof_19 (Φ f) = ∅ := by
        ext O
        simp only [pointsInProof_19, hf, hv0Impl, (unfoldHeightEq).1, Set.mem_ofPred_eq, Set.mem_empty_iff_false,
          iff_false, not_lt]
        have := valueNonneg_18 (valueImpl O t); have := valueNonneg_18 (valueImpl O y)
        positivity
      rw [this, Set.encard_empty]; simp
    · exact (Set.encard_le_encard fun O hO => Or.inr hO).trans
        ((injectiveAlgebraMap_25 _ _ (hFibreIdentity f) (hFibreIdentity f)).2.1 hf)
  have hBcard : B.encard ≤ (G^[40] g : ℕ) := by
    have h1 : ({O : pointsImpl F K | valueImpl O uLiftPlace = 0}).encard ≤ G g :=
      (Set.encard_le_encard fun O hO => Or.inl hO).trans ((hMulEqMulAssoc _ _ hInlConditionEqBy_3 hInlConditionEqBy_3).2.1 hEncardUnionLe_2)
    have h2 : ∀ f, ({O : pointsImpl F K | valueImpl O (aeval t (FInProof f)) = 0} ∪ pointsInProof_19 (Φ f)).encard ≤
        (G g + G g : ℕ) :=
      fun f => (Set.encard_union_le _ _).trans (by
        push_cast
        exact add_le_add ((Set.encard_le_encard fun O hO => Or.inl hO).trans
          ((injectiveAlgebraMap_25 _ _ (hRepEqLeFloor f) (hRepEqLeFloor f)).2.1 (hValueNonneg_119 f))) (hexc f))
    refine (Set.encard_union_le _ _).trans ((add_le_add
      ((Set.encard_union_le _ _).trans (add_le_add hUnivGtGood h1)) (encardLeCard _ _ h2)).trans ?_)
    exact_mod_cast hPowBound_4
  have hPointsDegreeLe : ∀ O : pointsImpl F K, t ∈ O.1 → y ∈ O.1 → ∀ Q : F[X][X], DegreeLe Q g →
      Q.eval₂ (aeval t : F[X] →ₐ[F] K).toRingHom y ∈ O.1 := by
    intro O ht hy Q hQ
    rw [← algebraMapEqEval_2 Q g hQ t y]
    exact sum_mem fun differentiableOnIdentity _ => mul_mem (mul_mem (O.2.1 _) (pow_mem ht _)) (pow_mem hy _)
  have hAevalEqBy_25 : ∀ O : pointsImpl F K, t ∈ O.1 → ∀ Q : F[X], Q.natDegree ≤ g → aeval t Q ∈ O.1 := by
    intro O ht Q hQ
    rw [← algebraMapEqAeval_15 Q g hQ t]
    exact sum_mem fun b _ => mul_mem (O.2.1 _) (pow_mem ht _)
  have hgood : ∀ O, O ∉ B → t ∈ O.1 ∧ y ∈ O.1 ∧ (∀ f ∈ O.1, D f ∈ O.1) ∧ valueImpl O uLiftPlace ≠ 0 ∧
      (∀ f, valueImpl O (aeval t (FInProof f)) ≠ 0) ∧
      (∀ f, ht (valueImpl O (Φ f)) ≤ G g * (1 + H + ht (valueImpl O t) + ht (valueImpl O y))) := by
    intro O hO
    simp only [B, pointsInProof_19, Set.mem_union, Set.mem_iUnion, Set.mem_ofPred_eq, not_or, not_exists,
      not_not, not_lt] at hO
    exact ⟨hO.1.1.1, hO.1.1.2.1, hO.1.1.2.2, hO.1.2, fun f => (hO.2 f).1, fun f => (hO.2 f).2⟩
  have hEquivFinIdentity : ∀ O, O ∉ B → ∀ f, Φ f ∈ O.1 := by
    intro O hO f
    obtain ⟨ht, hy, -, -, hOneBound_30, -⟩ := hgood O hO
    obtain ⟨ψ, -, -, hinv⟩ := hVr O
    have : Φ f = (aeval t (FInProof f))⁻¹ * (Af f).eval₂ (aeval t : F[X] →ₐ[F] K).toRingHom y := by
      rw [← encardUnionLe f, inv_mul_cancel_left₀ (hValueNonneg_119 f)]
    rw [this]
    exact mul_mem (hinv _ (hOneBound_30 f)) (hPointsDegreeLe O ht hy _ (hAevalEqMulLeMulRight f))
  let c : CorollariesCurvesCarrier g φ {c // c ∈ S} → F := inlInr_122 g (fun differentiableOnIdentity => (P₀.coeff differentiableOnIdentity.1).coeff differentiableOnIdentity.2)
    (fun p => ((Af p.1).coeff p.2.1).coeff p.2.2) (fun p => (FInProof p.1).coeff p.2) fun s => s.1
  let co : P.L → CorollariesCurvesCarrier_2 M φ {u // u ∈ 𝒰} := fun u =>
    if h : u ∈ 𝒰 then some (.inr (.inr ⟨u, h⟩)) else none
  let 𝒲 : Finset (MvPolynomial (M × φ) F) :=
    Finset.univ.image (fun u : {u // u ∈ 𝒰} => map (Int.castRingHom F) (aMembership u)) ∪
      Finset.univ.image (fun u : {u // u ∈ 𝒰} => map (Int.castRingHom F) (mulSumProdUnivTwo u))
  have hMvPolynomial_26 : ∀ (w : M × φ → P.L) (Q : MvPolynomial (M × φ) ℤ),
      aeval w (map (Int.castRingHom F) Q) = aeval w Q := by
    intro w Q
    rw [← algebraMap_int_eq, MvPolynomial.aeval_map_algebraMap]
  have hMvPolynomial_19 : ∀ (w : M × φ → F) (Q : MvPolynomial (M × φ) ℤ),
      eval w (map (Int.castRingHom F) Q) = aeval w Q := by
    intro w Q
    rw [MvPolynomial.eval_map, MvPolynomial.aeval_def, algebraMap_int_eq]
  refine ⟨CorollariesCurvesCarrier g φ {c // c ∈ S}, CorollariesCurvesCarrier_2 M φ {u // u ∈ 𝒰}, inferInstance, inferInstance,
    inferInstance, mvPolynomialInProof_727 (S := {c // c ∈ S}) g aMembership mulSumProdUnivTwo, c, co, 𝒲, B, ?_, fun r => ?_, ?_, ?_,
    ?_, ?_, hBcard, ?_, ?_⟩
  · calc Fintype.card (CorollariesCurvesCarrier g φ {c // c ∈ S} ⊕ M ⊕ CorollariesCurvesCarrier_2 M φ {u // u ∈ 𝒰})
        = (g + 1) * (g + 1) + Fintype.card φ * ((g + 1) * (g + 1)) + Fintype.card φ * (g + 1) +
          S.card + Fintype.card M +
            (Fintype.card M + Fintype.card M * Fintype.card φ + 𝒰.card + 1) := by
          simp [CorollariesCurvesCarrier, CorollariesCurvesCarrier_2, Fintype.card_sum, Fintype.card_option, Fintype.card_prod]
          ring
      _ ≤ _ := hN1
  · exact (hBd _ Unit (3 * (g + 2) ^ 2) (G^[40] g) _ 0).1 hN2
      (boundedDegreeMvPolynomial_109 hBd g aMembership mulSumProdUnivTwo hALeB hStepEqLeISup r)
  · intro b hb
    exact ⟨.inr (.inr (.inr ⟨b, hb⟩)), rfl⟩
  · have hcj : ∀ j, ht (c j) ≤ H := by
      rintro (differentiableOnIdentity | p | p | s)
      · exact (heightNonneg_3 P₀ _ _).trans hFinrankIdentity
      · exact hByIdentity_48 _ _ _
      · exact hHH_2 _ _
      · exact (hS s.1 s.2).2
    have hZImpl : Fintype.card (CorollariesCurvesCarrier g φ {c // c ∈ S}) ≤ G^[40] g := by
      calc Fintype.card (CorollariesCurvesCarrier g φ {c // c ∈ S})
          = (g + 1) * (g + 1) + Fintype.card φ * ((g + 1) * (g + 1)) + Fintype.card φ * (g + 1) +
            S.card := by
            simp [CorollariesCurvesCarrier, Fintype.card_sum, Fintype.card_prod]
            ring
        _ ≤ _ := extInProof_21
    calc ∑ j, ht (c j) ≤ ∑ _j : CorollariesCurvesCarrier g φ {c // c ∈ S}, (1 + H) :=
          Finset.sum_le_sum fun j _ => by linarith [hcj j]
      _ = (Fintype.card (CorollariesCurvesCarrier g φ {c // c ∈ S}) : ℝ) * (1 + H) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ (G^[40] g : ℝ) * (1 + H) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hZImpl) (by linarith)
  · refine (Finset.card_union_le _ _).trans (le_trans
      (add_le_add (Finset.card_image_le.trans (by simp)) (Finset.card_image_le.trans (by simp)))
      extInProof_11)
  · intro h hh
    simp only [𝒲, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hh
    rcases hh with ⟨u, rfl⟩ | ⟨u, rfl⟩
    · exact ⟨((algebraMapLeTotalDegree _ _).trans (hALeB u).1).trans extInProof_19,
        by rw [hMvPolynomial_26]; exact hane u⟩
    · exact ⟨((algebraMapLeTotalDegree _ _).trans (hStepEqLeISup u).1).trans extInProof_19,
        by rw [hMvPolynomial_26]; exact complexInProof_10 u⟩
  · intro O hO
    obtain ⟨ht, hy, hD, -⟩ := hgood O hO
    exact ⟨ht, hy, hEquivFinIdentity O hO, hD⟩
  · intro x z hx hz defaultInProof_2
    have hxg := fun i => hgood (x i) (hx i)
    have hmem : ∀ i, ∀ f ∈ (x i).1,
        P.x (.inr i) f ∈ z.A ∧ z.val (P.x (.inr i) f) = valueImpl (x i) f :=
      fun i f hf => by simpa using hz.mem (.inr i) f hf
    have hAbsNormIdentity : ∀ p : M × φ, P.x (.inr p.1) (Φ p.2) ∈ z.A :=
      fun p => (hmem p.1 (Φ p.2) (hEquivFinIdentity _ (hx p.1) p.2)).1
    have hMvPolynomialEqSupport : (fun p : M × φ => z.val (P.x (.inr p.1) (Φ p.2))) =
        fun p : M × φ => valueImpl (x p.1) (Φ p.2) :=
      funext fun p => (hmem p.1 (Φ p.2) (hEquivFinIdentity _ (hx p.1) p.2)).2
    have hYMembership : ∀ u : {u // u ∈ 𝒰}, aeval (fun p : M × φ => P.x (.inr p.1) (Φ p.2)) (aMembership u) ∈ z.A ∧
        z.val (aeval (fun p : M × φ => P.x (.inr p.1) (Φ p.2)) (aMembership u)) =
          aeval (fun p : M × φ => valueImpl (x p.1) (Φ p.2)) (aMembership u) := by
      intro u; rw [← hMvPolynomialEqSupport]; exact mvPolynomialIdentity_3 z _ hAbsNormIdentity (aMembership u)
    have hBuImpl : ∀ u : {u // u ∈ 𝒰}, aeval (fun p : M × φ => P.x (.inr p.1) (Φ p.2)) (mulSumProdUnivTwo u) ∈ z.A ∧
        z.val (aeval (fun p : M × φ => P.x (.inr p.1) (Φ p.2)) (mulSumProdUnivTwo u)) =
          aeval (fun p : M × φ => valueImpl (x p.1) (Φ p.2)) (mulSumProdUnivTwo u) := by
      intro u; rw [← hMvPolynomialEqSupport]; exact mvPolynomialIdentity_3 z _ hAbsNormIdentity (mulSumProdUnivTwo u)
    have hWa : ∀ u : {u // u ∈ 𝒰}, aeval (fun p : M × φ => valueImpl (x p.1) (Φ p.2)) (aMembership u) ≠ 0 := by
      intro u
      have := defaultInProof_2 _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ u)))
      rwa [hMvPolynomial_19] at this
    have hsizeInProof_2 : ∀ u : {u // u ∈ 𝒰}, aeval (fun p : M × φ => valueImpl (x p.1) (Φ p.2)) (mulSumProdUnivTwo u) ≠ 0 := by
      intro u
      have := defaultInProof_2 _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ u)))
      rwa [hMvPolynomial_19] at this
    have hMem_23 : ∀ u : {u // u ∈ 𝒰}, (u : P.L) ∈ z.A ∧
        z.val (u : P.L) * z.val (aeval (fun p : M × φ => P.x (.inr p.1) (Φ p.2)) (mulSumProdUnivTwo u)) =
          z.val (aeval (fun p : M × φ => P.x (.inr p.1) (Φ p.2)) (aMembership u)) := by
      intro u
      have hb0Impl : z.val (aeval (fun p : M × φ => P.x (.inr p.1) (Φ p.2)) (mulSumProdUnivTwo u)) ≠ 0 := by
        rw [(hBuImpl u).2]; exact hsizeInProof_2 u
      have hinv := hz.inv _ (hBuImpl u).1 hb0Impl
      have hu : (u : P.L) = (aeval (fun p : M × φ => P.x (.inr p.1) (Φ p.2)) (mulSumProdUnivTwo u))⁻¹ *
          aeval (fun p : M × φ => P.x (.inr p.1) (Φ p.2)) (aMembership u) := by
        rw [← hab u, inv_mul_cancel_left₀ (complexInProof_10 u)]
      have hMem_23 : (u : P.L) ∈ z.A := by rw [hu]; exact z.A.mul_mem hinv (hYMembership u).1
      refine ⟨hMem_23, ?_⟩
      rw [← mulIdentity_138 z hMem_23 (hBuImpl u).1, mul_comm, hab u]
    let W : M ⊕ CorollariesCurvesCarrier_2 M φ {u // u ∈ 𝒰} → P.L := inlMatrix (fun i => P.x (.inr i) t)
      (fun i => P.x (.inr i) y) (fun p : M × φ => P.x (.inr p.1) (Φ p.2)) fun u => (u : P.L)
    have hAMembership : ∀ l, W l ∈ z.A := by
      rintro (i | _ | i | p | u)
      · exact (hmem i t (hxg i).1).1
      · exact z.A.zero_mem
      · exact (hmem i y (hxg i).2.1).1
      · exact hAbsNormIdentity p
      · exact (hMem_23 u).1
    have transcendentalAlgebraMap_9 : ∀ s t', P.pd (.inr s) (W (.inl t')) = if s = t' then 1 else 0 := by
      intro s t'
      simp only [W, inlMatrix, P.hEqInProof, hDt, map_one, Sum.inr.injEq]
    have heq : ∀ r, aeval (Sum.elim (fun j => algebraMap F P.L (c j)) W)
        (mvPolynomialInProof_727 (S := {c // c ∈ S}) g aMembership mulSumProdUnivTwo r) = 0 := by
      rintro (_ | i | ⟨i, f⟩ | u)
      · simp [mvPolynomialInProof_727, W, inlMatrix]
      · refine (?_ : _ = P.x (.inr i) (P₀.eval₂ (aeval t : F[X] →ₐ[F] K).toRingHom y)).trans
          (by rw [hmodImpl.root, map_zero])
        rw [← algebraMapEqEval_2 P₀ g hdegImpl t y]
        simp [mvPolynomialInProof_727, W, inlMatrix, c, inlInr_122, map_sum, map_mul, map_pow, AlgHom.commutes]
      · have hK : (∑ b : Fin (g + 1), algebraMap F K ((FInProof f).coeff b) * t ^ (b : ℕ)) * Φ f -
            ∑ differentiableOnIdentity : Fin (g + 1) × Fin (g + 1), algebraMap F K (((Af f).coeff differentiableOnIdentity.1).coeff differentiableOnIdentity.2) *
              t ^ (differentiableOnIdentity.2 : ℕ) * y ^ (differentiableOnIdentity.1 : ℕ) = 0 := by
          rw [algebraMapEqAeval_15 (FInProof f) g (hAevalEqMulLeMulRight_2 f) t, algebraMapEqEval_2 (Af f) g (hAevalEqMulLeMulRight f) t y, encardUnionLe f,
            sub_self]
        have := congrArg (P.x (.inr i)) hK
        simp only [map_sub, map_mul, map_sum, map_pow, AlgHom.commutes, map_zero] at this
        rw [← this]
        simp [mvPolynomialInProof_727, W, inlMatrix, c, inlInr_122]
      · have := hab u
        simp [mvPolynomialInProof_727, W, inlMatrix, MvPolynomial.aeval_rename, Function.comp_def, this]
    have hwA : ∀ k, Sum.elim (fun j => algebraMap F P.L (c j)) W k ∈ z.A := by
      rintro (j | l)
      · exact (hz.const _).1
      · exact hAMembership l
    have hwv : (fun k => z.val (Sum.elim (fun j => algebraMap F P.L (c j)) W k)) =
        Sum.elim c fun l => z.val (W l) := by
      funext k; rcases k with j | l
      · exact (hz.const _).2
      · rfl
    have htrans : ∀ Q : MvPolynomial
        (CorollariesCurvesCarrier g φ {c // c ∈ S} ⊕ M ⊕ CorollariesCurvesCarrier_2 M φ {u // u ∈ 𝒰}) ℤ,
        aeval (Sum.elim c fun l => z.val (W l)) Q =
          z.val (aeval (Sum.elim (fun j => algebraMap F P.L (c j)) W) Q) := by
      intro Q; rw [← hwv]; exact (mvPolynomialIdentity_3 z _ hwA Q).2.symm
    have hdetImpl : (Matrix.of fun i j => aeval (Sum.elim c fun l => z.val (W l))
        (pderiv (.inr (.inr j)) (mvPolynomialInProof_727 (S := {c // c ∈ S}) g aMembership mulSumProdUnivTwo i))).det ≠ 0 := by
      obtain ⟨d0, valueEqZero_14, fderivInProof_4, du⟩ := pderivInr_2 (S := {c // c ∈ S}) g aMembership mulSumProdUnivTwo
      refine detNeZero_26 _ inlInr_134 (fun r j hJNeR hrk => ?_) (fun r => ?_)
      · simp only [Matrix.of_apply, pderivInr_3 g aMembership mulSumProdUnivTwo r j hJNeR hrk, map_zero]
      · rcases r with _ | i | ⟨i, f⟩ | u
        · simp [Matrix.of_apply, d0]
        · rw [Matrix.of_apply, valueEqZero_14, htrans]
          have hK := congrArg (P.x (.inr i)) (algebraMapEqDerivative P₀ g hdegImpl t y)
          rw [← hPY] at hK
          have e : MvPolynomial.aeval (Sum.elim (fun j => algebraMap F P.L (c j)) W)
              (∑ differentiableOnIdentity : Fin (g + 1) × Fin (g + 1), MvPolynomial.X (.inl (.inl differentiableOnIdentity)) *
                MvPolynomial.X (.inr (.inl i)) ^ (differentiableOnIdentity.2 : ℕ) *
                (((differentiableOnIdentity.1 : ℕ) : MvPolynomial
                  (CorollariesCurvesCarrier g φ {c // c ∈ S} ⊕ M ⊕ CorollariesCurvesCarrier_2 M φ {u // u ∈ 𝒰}) ℤ) *
                  MvPolynomial.X (.inr (.inr (some (.inl i)))) ^ ((differentiableOnIdentity.1 : ℕ) - 1))) =
                P.x (.inr i) uLiftPlace := by
            rw [← hK]
            simp [W, inlMatrix, c, inlInr_122, map_sum, map_mul, map_pow, AlgHom.commutes]
          rw [e, (hmem i uLiftPlace (hPointsDegreeLe _ (hxg i).1 (hxg i).2.1 _ hSubfieldIdentity_4)).2]
          exact (hxg i).2.2.2.1
        · rw [Matrix.of_apply, fderivInProof_4, htrans]
          have e : MvPolynomial.aeval (Sum.elim (fun j => algebraMap F P.L (c j)) W)
              (∑ b : Fin (g + 1), MvPolynomial.X (.inl (.inr (.inr (.inl (f, b))))) *
                MvPolynomial.X (.inr (.inl i)) ^ (b : ℕ) :
                MvPolynomial (CorollariesCurvesCarrier g φ {c // c ∈ S} ⊕ M ⊕ CorollariesCurvesCarrier_2 M φ {u // u ∈ 𝒰}) ℤ) =
                P.x (.inr i) (Polynomial.aeval t (FInProof f)) := by
            rw [← algebraMapEqAeval_15 (FInProof f) g (hAevalEqMulLeMulRight_2 f) t]
            simp [W, inlMatrix, c, inlInr_122, map_sum, map_mul, map_pow, AlgHom.commutes]
          rw [e, (hmem i _ (hAevalEqBy_25 _ (hxg i).1 _ (hAevalEqMulLeMulRight_2 f))).2]
          exact (hxg i).2.2.2.2.1 f
        · rw [Matrix.of_apply, du, htrans, MvPolynomial.aeval_rename]
          have e : (Sum.elim (fun j => algebraMap F P.L (c j)) W ∘
              fun p : M × φ => (Sum.inr (Sum.inr (some (Sum.inr (Sum.inl p)))) :
                CorollariesCurvesCarrier g φ {c // c ∈ S} ⊕ M ⊕ CorollariesCurvesCarrier_2 M φ {u // u ∈ 𝒰})) =
              fun p : M × φ => P.x (.inr p.1) (Φ p.2) := rfl
          rw [e, (hBuImpl u).2]
          exact hsizeInProof_2 u
    have isLeftInProof_7 := endConditionGt z (mvPolynomialInProof_727 (S := {c // c ∈ S}) g aMembership mulSumProdUnivTwo) c W
      (fun s => P.pd (.inr s)) (fun j => hz.const _) hAMembership (fun s l => hz.intermediateFieldAlgebraicNumbers _ _ (hAMembership l)) transcendentalAlgebraMap_9
      heq hdetImpl
    refine ⟨fun u hu => ⟨(hMem_23 ⟨u, hu⟩).1, fun h0 => ?_⟩, fun l => z.val (W l),
      fun s l => z.val (P.pd (.inr s) (W l)), isLeftInProof_7, fun i => (hmem i t (hxg i).1).2,
      fun u hu => ?_, ?_⟩
    · have := (hMem_23 ⟨u, hu⟩).2
      rw [h0, zero_mul, (hYMembership ⟨u, hu⟩).2] at this
      exact hWa ⟨u, hu⟩ this.symm
    · simp only [co, hu, ↓reduceDIte]
      exact ⟨rfl, fun s => rfl⟩
    · have ht' : ∀ i, z.val (P.x (.inr i) t) = valueImpl (x i) t := fun i => (hmem i t (hxg i).1).2
      have hy' : ∀ i, z.val (P.x (.inr i) y) = valueImpl (x i) y := fun i => (hmem i y (hxg i).2.1).2
      have latticeInProof_18 : ∀ p : M × φ, z.val (P.x (.inr p.1) (Φ p.2)) = valueImpl (x p.1) (Φ p.2) :=
        fun p => congrFun hMvPolynomialEqSupport p
      have hsum : ∑ l, ht (z.val (W l)) = ∑ i, ht (valueImpl (x i) t) + (0 + (∑ i, ht (valueImpl (x i) y) +
          (∑ p : M × φ, ht (valueImpl (x p.1) (Φ p.2)) +
            ∑ u : {u // u ∈ 𝒰}, ht (z.val (u : P.L))))) := by
        simp only [Fintype.sum_sum_type, Fintype.sum_option, W, inlMatrix, ht', hy', latticeInProof_18,
          (evalIdentityEq_2 z).1, (unfoldHeightEq).1]
      rw [hsum]
      have hM : Fintype.card M ≤ g := by omega
      have hφ : Fintype.card φ ≤ g := by omega
      have hU : Fintype.card {u // u ∈ 𝒰} ≤ g := by simp; omega
      refine (etaleLamBound g (G g) H hM hφ hU hH (fun i => ht (valueImpl (x i) t))
        (fun i => ht (valueImpl (x i) y)) (fun p => ht (valueImpl (x p.1) (Φ p.2)))
        (fun u => ht (z.val (u : P.L))) (fun _ => valueNonneg_18 _) (fun _ => valueNonneg_18 _)
        (fun p => ?_) (fun u => ?_)).trans ?_
      · have := (hxg p.1).2.2.2.2.2 p.2
        have e : (1 + H + ht (valueImpl (x p.1) t) + ht (valueImpl (x p.1) y)) =
            1 + H + (ht (valueImpl (x p.1) t) + ht (valueImpl (x p.1) y)) := by ring
        rw [e] at this; exact this
      · have hb0Impl := hsizeInProof_2 u
        have hq : z.val (u : P.L) = aeval (fun p : M × φ => valueImpl (x p.1) (Φ p.2)) (aMembership u) *
            (aeval (fun p : M × φ => valueImpl (x p.1) (Φ p.2)) (mulSumProdUnivTwo u))⁻¹ := by
          rw [← (hYMembership u).2, ← (hMem_23 u).2, (hBuImpl u).2, mul_inv_cancel_right₀ hb0Impl]
        rw [hq]
        refine (mulLeAdd_2 _ _).trans ?_
        rw [abcStatementIdentity_2]
        have h1 := hE F (M × φ) g (aMembership u) (fun p : M × φ => valueImpl (x p.1) (Φ p.2)) (hALeB u)
        have h2 := hE F (M × φ) g (mulSumProdUnivTwo u) (fun p : M × φ => valueImpl (x p.1) (Φ p.2)) (hStepEqLeISup u)
        linarith
      · refine mul_le_mul_of_nonneg_right (by exact_mod_cast hPowEqLeTrans_9) ?_
        have := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) =>
          add_nonneg (valueNonneg_18 (valueImpl (x i) t)) (valueNonneg_18 (valueImpl (x i) y))
        linarith

end Corollaries.Curves
