import P.EffectiveFunctionFields.SpecialisationHeights.ValuationConditionCondition
import P.EffectiveFunctionFields.SpecialisationHeights.Height
import P.EffectiveFunctionFields.DivisorialForms.BoundedDegree

noncomputable section

namespace Arithmetic.MilnorWood.Cone
open MvPolynomial NumberField Module Arithmetic.V.EffectiveForm

private theorem boundedDegree {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g') (hP : Bounded g P) :
    Bounded g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right two_pos h)⟩

private theorem exceptionalInProof {σ K : Type} [CommRing K] {t : σ → K} {g g' : ℕ} (h : g ≤ g')
    (ht : Exceptional g t) : Exceptional g' t := by
  obtain ⟨H, h0, hb, hvImpl⟩ := ht
  exact ⟨H, h0, boundedDegree h hb, hvImpl⟩

private theorem algOfSize {σ K : Type} [CommRing K] {y : σ → K} {x : K} {g g' : ℕ} (h : g ≤ g')
    (hx : AlgOfSize g y x) : AlgOfSize g' y x :=
  exceptionalInProof h hx

private theorem aevalIdentity_102 {σ A B : Type} [CommRing A] [CommRing B] (ρ : A →+* B) (y : σ → A)
    (P : MvPolynomial σ ℤ) : aeval (ρ ∘ y) P = ρ (aeval y P) :=
  (comp_aeval_apply y ρ.toIntAlgHom P).symm

private theorem algOfSizeGtAlgebraMap {σ A B : Type} [CommRing A] [CommRing B] (ρ : A →+* B) {y : σ → A} {x : A} {g : ℕ}
    (hx : AlgOfSize g y x) : AlgOfSize g (ρ ∘ y) (ρ x) := by
  obtain ⟨H, h0, hb, hvImpl⟩ := hx
  refine ⟨H, h0, hb, ?_⟩
  have : (fun o : Option σ => o.elim (ρ x) (ρ ∘ y)) = ρ ∘ fun o : Option σ => o.elim x y := by
    funext o; cases o <;> rfl
  rw [this, aevalIdentity_102, hvImpl, map_zero]

private theorem boundedDegreeMvPolynomial {σ : Type} (i : σ) : Bounded 1 (X i : MvPolynomial σ ℤ) :=
  (boundedDegree_2 σ σ 1 1 0 0).2.2.1 i

private theorem boundedDegreeMvPolynomial_8 {σ : Type} (i : σ) (k : ℕ) : Bounded k (X i ^ k : MvPolynomial σ ℤ) := by
  simpa using (boundedDegree_2 σ σ 1 1 (X i) 0).2.2.2.2.2.2.2.1 (boundedDegreeMvPolynomial i) k

private theorem algOfSizeGtAlgebraMap_2 {σ L : Type} [CommRing L] {y : σ → L} {x : L} {g k : ℕ} (hk : 0 < k)
    (hx : AlgOfSize g y (x ^ k)) : AlgOfSize (g + g * k) y x := by
  obtain ⟨H, h0, hb, hvImpl⟩ := hx
  let f : Option σ → MvPolynomial (Option σ) ℤ := fun o => o.elim (X none ^ k) fun l => X (some l)
  have hind : AlgebraicIndependent ℤ f := by
    have hX := MvPolynomial.algebraicIndependent_X (Option σ) ℤ
    have hX' : (MvPolynomial.X : Option σ → MvPolynomial (Option σ) ℤ) =
        fun o => o.elim (X none) fun l => X (some l) := by
      funext o; cases o <;> rfl
    rw [hX', AlgebraicIndependent.option_iff] at hX
    exact AlgebraicIndependent.option_iff.2 ⟨hX.1, hX.2.pow hk⟩
  refine ⟨aeval f H, ?_, ?_, ?_⟩
  · intro h
    apply h0
    exact (algebraicIndependent_iff_injective_aeval.1 hind) (h.trans (map_zero _).symm)
  · refine (boundedDegree_2 _ _ g k H H).2.2.2.2.2.2.2.2.2.2.2.1 hb f ?_
    intro o
    cases o
    · simpa [f] using boundedDegreeMvPolynomial_8 (σ := Option σ) none k
    · exact boundedDegree hk (boundedDegreeMvPolynomial _)
  · change aeval _ (bind₁ f H) = 0
    rw [aeval_bind₁]
    convert hvImpl using 3
    funext o
    cases o <;> simp [f]

private theorem addBound_28 {G : ℕ → ℕ} (hG : ValuationCondition G) (b : ℕ) : b + 2 ≤ G b :=
  (Nat.le_self_pow (by omega) _).trans (hG.2 b)

private theorem powBoundInProof_132 {G : ℕ → ℕ} (hG : ValuationCondition G) {i j b b' : ℕ} (hij : i ≤ j) (hb : b ≤ b') :
    G^[i] b ≤ G^[j] b' := by
  induction j, hij using Nat.le_induction with
  | base => exact hG.1.iterate i hb
  | succ j _ ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans ((addBound_28 hG _).trans' (by omega))

private theorem leAddRightLeSelfPowLe {G G' : ℕ → ℕ} (hL : Lift G G') {i b x : ℕ} (hx : x ≤ G^[i] b) (hi : i ≤ 99) :
    x ≤ G' b :=
  (hx.trans (powBoundInProof_132 hL.1 hi le_rfl)).trans (hL.2 b)

private theorem boundedDegreeMvPolynomial_21 {σ : Type} (i : σ) : Bounded 2 (X i - 1 : MvPolynomial σ ℤ) := by
  have h := (boundedDegree_2 σ σ 1 1 (X i) (C (-1))).2.2.2.2.2.1 (boundedDegreeMvPolynomial i)
    ((boundedDegree_2 σ σ 1 1 0 0).2.2.2.1 (-1) (by norm_num))
  simpa [sub_eq_add_neg] using h

private theorem algOfSize_2 {σ K : Type} [CommRing K] {y : σ → K} {g : ℕ} (hg : 1 ≤ g) : AlgOfSize g y 0 := by
  refine ⟨X none, fun h => ?_, boundedDegree hg (boundedDegreeMvPolynomial none), by simp⟩
  simpa using congrArg (eval fun _ => (1 : ℤ)) h

private theorem algOfSize_5 {σ K : Type} [CommRing K] {y : σ → K} {g : ℕ} (hg : 2 ≤ g) : AlgOfSize g y 1 := by
  refine ⟨X none - 1, fun h => ?_, boundedDegree hg (boundedDegreeMvPolynomial_21 none), by simp⟩
  simpa using congrArg (eval fun _ => (0 : ℤ)) h

private theorem powEqAlgebraMap_3 (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    [IsGalois F E] (c : F) {k : ℕ} (hk : 0 < k) :
    ∃ (E₁ : Type) (_ : Field E₁) (_ : NumberField E₁) (_ : Algebra F E₁) (_ : Algebra E E₁)
      (_ : IsScalarTower F E E₁) (_ : IsGalois F E₁) (ν : E₁), ν ^ k = algebraMap F E₁ c := by
  have : FiniteDimensional F E := Module.Finite.of_restrictScalars_finite ℚ F E
  obtain ⟨p, hps, hp⟩ := IsGalois.is_separable_splitting_field F E
  have := hp
  let q : Polynomial F := p * (Polynomial.X ^ k - Polynomial.C c)
  have hr : Polynomial.X ^ k - Polynomial.C c ≠ 0 := Polynomial.X_pow_sub_C_ne_zero hk c
  have hq : q ≠ 0 := mul_ne_zero hps.ne_zero hr
  let E₁ := q.SplittingField
  have hsq := Polynomial.SplittingField.splits q
  have hq' : Polynomial.map (algebraMap F E₁) q ≠ 0 := Polynomial.map_ne_zero hq
  have hspImpl : (Polynomial.map (algebraMap F E₁) p).Splits :=
    hsq.of_dvd hq' (Polynomial.map_dvd _ (dvd_mul_right _ _))
  have hsr : (Polynomial.map (algebraMap F E₁) (Polynomial.X ^ k - Polynomial.C c)).Splits :=
    hsq.of_dvd hq' (Polynomial.map_dvd _ (dvd_mul_left _ _))
  have hdegImpl : (Polynomial.map (algebraMap F E₁) (Polynomial.X ^ k - Polynomial.C c)).degree ≠ 0 := by
    rw [Polynomial.degree_map, Polynomial.degree_X_pow_sub_C hk]
    exact_mod_cast hk.ne'
  obtain ⟨ν, hν⟩ := hsr.exists_eval_eq_zero hdegImpl
  let φ : E →ₐ[F] E₁ := Polynomial.IsSplittingField.lift E p hspImpl
  let _ : Algebra E E₁ := φ.toRingHom.toAlgebra
  have : NumberField E₁ := NumberField.of_module_finite F E₁
  have : Algebra.IsSeparable F E₁ := Algebra.IsSeparable.of_integral F E₁
  refine ⟨E₁, inferInstance, inferInstance, inferInstance, inferInstance, IsScalarTower.of_algHom φ, {}, ν, ?_⟩
  simpa [sub_eq_zero] using hν

namespace submoduleInProof_4
variable {G : ℕ → ℕ} {n : ℕ} (X : submoduleInProof_4 n)

private theorem algOfSizeGtAlgebraMap_3 {g : ℕ} (hg : 2 ≤ g) (l : Fin n) : AlgOfSize g X.τ (X.τ l) := by
  refine ⟨MvPolynomial.X none - MvPolynomial.X (some l), fun h => ?_, ?_, by simp⟩
  · have := congrArg (eval fun o : Option (Fin n) => o.elim (1 : ℤ) fun _ => 0) h
    simp at this
  · rw [sub_eq_add_neg]
    exact boundedDegree hg ((boundedDegree_2 (Option (Fin n)) (Option (Fin n)) 1 1 (MvPolynomial.X none) (-MvPolynomial.X (some l))).2.2.2.2.2.1
      (boundedDegreeMvPolynomial _) ((boundedDegree_2 _ (Option (Fin n)) 1 1 (MvPolynomial.X (some l)) 0).2.2.2.2.1 (boundedDegreeMvPolynomial _)))

private theorem aevalEqZero_144 (hV : DerivationValuationCondition G) {E : Type} [Field E] (z : FieldPointAbsoluteValueStrictData X.K E) {S : ℕ}
    (hnS : n ≤ S) (hgen : X.FilterCondition z (G S)) {ι : Type} [Fintype ι] (w : ι → X.K) (hw : ∀ i, AlgOfSize S X.τ (w i))
    (P : MvPolynomial ι ℤ) (hP : Bounded S P) (h0 : aeval (z.val ∘ w) P = 0) : aeval w P = 0 :=
  (((hV S n X E z hnS hgen).2.2 ι w hw).1 P).2 hP h0

private theorem algOfSizeElim_2 (hV : DerivationValuationCondition G) {E : Type} [Field E] (z : FieldPointAbsoluteValueStrictData X.K E) {σ S : ℕ} (hnS : n ≤ S)
    (ballInProof_13 : σ ≤ S) (h2 : 2 ≤ S) (hgen : X.FilterCondition z (G S)) (hL : X.AbsoluteValueCastCondition z.val S) : X.AbsoluteValueCastCondition z.val σ := by
  intro L _ ρ y hy
  obtain ⟨a, ha, hTsupportEqBallSubsetBall⟩ := hL L ρ y (algOfSize ballInProof_13 hy)
  refine ⟨a, ?_, hTsupportEqBallSubsetBall⟩
  obtain ⟨H, hH0, boundedDegree_138, polynomialEval_20⟩ := hy
  refine ⟨H, hH0, boundedDegree_138, ?_⟩
  have hw : ∀ o : Option (Fin n), AlgOfSize S X.τ (o.elim a X.τ) := by
    intro o; cases o
    · exact ha
    · exact X.algOfSizeGtAlgebraMap_3 h2 _
  refine X.aevalEqZero_144 hV z hnS hgen _ hw H (boundedDegree ballInProof_13 boundedDegree_138) ?_
  apply ρ.injective
  rw [← aevalIdentity_102, map_zero, ← polynomialEval_20]
  congr 2
  funext o; cases o
  · exact hTsupportEqBallSubsetBall
  · rfl

end submoduleInProof_4

namespace System
variable (Q : System)

private theorem unfoldSystemEq {A B : Type} [Field A] [Field B] (ρ : A →+* B) (y : Fin Q.N → A) (p : Fin Q.N) :
    Q.pow (ρ ∘ y) p = ρ (Q.pow y p) := by
  unfold System.pow; split_ifs <;> simp

private theorem isPoint_3 {A B : Type} [Field A] [Field B] (ρ : A →+* B) (y : Fin Q.N → A)
    (h : Q.IsPointInProof (ρ ∘ y)) : Q.IsPointInProof y := by
  obtain ⟨h1, l, h2⟩ := h
  refine ⟨fun i => ρ.injective ?_, l, fun h0 => h2 ?_⟩
  · rw [← aevalIdentity_102, h1, map_zero]
  · rw [aevalIdentity_102, h0, map_zero]

private theorem sizeBound_2 {s s' : ℕ} (h : s ≤ s') (hs : Q.CardNatAbsCondition s) : Q.CardNatAbsCondition s' :=
  ⟨hs.1.trans h, fun i => ⟨boundedDegree h (hs.2 i).1, fun S => ⟨boundedDegree h ((hs.2 i).2 S).1,
    boundedDegree h ((hs.2 i).2 S).2⟩⟩⟩

end System

private theorem submoduleInProof_4.filterCondition_2 {n : ℕ} {X : submoduleInProof_4 n} {E : Type} [Field E] {z : FieldPointAbsoluteValueStrictData X.K E} {e e' : ℕ} (h : e' ≤ e)
    (hz : X.FilterCondition z e) : X.FilterCondition z e' :=
  fun f hf => hz f (algOfSize h hf)

theorem hsizeAddBound : ArithmeticCondition_22 := by
  intro rpowNonneg_2 G G' hL _ hV errInProof_15 hsizeInProof_5 s e n Q F _ _ x p₀ T hQs hLogLeJ hx hwt hx0 hns constantZeroNumberField hexc hsize
  have hG := hL.1
  set t : Fin n → F := fun l => Q.pow x (T l) / Q.pow x p₀
  obtain ⟨s₁, hs₁, hSystem_11, idealSpan_48⟩ := hsizeInProof_5 (G s)
  have hsG : s + 2 ≤ G s := addBound_28 hG s
  have hW : 0 < Q.W := hLogLeJ.weights.1
  have hsWImpl : 2 * Q.N + Q.W ≤ s := by have := hQs.1; omega
  have h2 : G s ≤ G^[2] s := hG.1 (by omega)
  have hPowIdentity_822 : s₁ ≤ G^[2] s := hSystem_11
  have hSpecIdentity_2 : s₁ ≤ G^[3] e := hPowIdentity_822.trans (powBoundInProof_132 hG (i := 2) (j := 3) (by norm_num) constantZeroNumberField)
  have hPowIdentity_268 : G s₁ ≤ G^[3] s := hG.1 hSystem_11
  have hPowEqPowBound_34 : G s₁ ≤ G^[3] e := hPowIdentity_268.trans (powBoundInProof_132 hG le_rfl constantZeroNumberField)
  have hSystem_2 : G s₁ ≤ G' s := leAddRightLeSelfPowLe hL hPowIdentity_268 (by norm_num)
  have hSystem_6 : s₁ ≤ G' s := leAddRightLeSelfPowLe hL hPowIdentity_822 (by norm_num)
  have hExceptionalIdentity_5 : ¬ Exceptional (G (G^[3] e)) t := fun h =>
    hexc (exceptionalInProof (leAddRightLeSelfPowLe hL (i := 4) (Function.iterate_succ_apply' G 3 e).symm.le (by norm_num)) h)
  obtain ⟨X, E, _, _, _, z, schemeInProof_20, hrank, hFieldIdentity, leMaxRight, hτ, hHrank_6, hArithmeticIdentity_7⟩ :=
    errInProof_15 s₁ (G^[3] e) n F t (by omega) hSpecIdentity_2 hExceptionalIdentity_5
  have := schemeInProof_20
  have hw₀ : 0 < (Q.wt p₀).toNat := by omega
  obtain ⟨E₁, _, _, _, _, _, _, ν, hν⟩ := powEqAlgebraMap_3 F E (x p₀) hw₀
  have hAlgebraMapNeMapNeZero_7 : algebraMap F E₁ (x p₀) ≠ 0 := (map_ne_zero _).2 hx0
  have realInProof_32 : ν ≠ 0 := by
    rintro rfl
    rw [zero_pow hw₀.ne'] at hν
    exact hAlgebraMapNeMapNeZero_7 hν.symm
  set x₁ : Fin Q.N → E₁ := Q.evalIff ν⁻¹ (algebraMap F E₁ ∘ x) with hx₁
  obtain ⟨hAlgebraMapInvNeZero, hValuationConditionIdentity_2, -⟩ := rpowNonneg_2 Q F E₁ (algebraMap F E₁) x ν⁻¹ hLogLeJ hx (inv_ne_zero realInProof_32)
  have hSystem_7 : x₁ p₀ = 1 := by
    simp only [hx₁, System.evalIff, Function.comp]
    rw [← Int.toNat_of_nonneg hwt.le, zpow_natCast, inv_pow, hν, inv_mul_cancel₀ hAlgebraMapNeMapNeZero_7]
  have hSystemIdentity : ν⁻¹ ^ Q.W * algebraMap F E₁ (Q.pow x p₀) = 1 := by
    have h1 : Q.pow x₁ p₀ = 1 := by
      unfold System.pow
      simp only [hwt, ↓reduceIte, hSystem_7, one_pow]
    rw [← hValuationConditionIdentity_2 p₀]
    exact h1
  have hAlgebraMapIdentity_252 : ∀ p, Q.pow x₁ p = algebraMap F E₁ (Q.pow x p / Q.pow x p₀) := by
    intro p
    have hNeInProof : algebraMap F E₁ (Q.pow x p₀) ≠ 0 := fun h => by
      rw [h, mul_zero] at hSystemIdentity
      exact zero_ne_one hSystemIdentity
    rw [hValuationConditionIdentity_2 p, map_div₀, eq_div_iff hNeInProof]
    linear_combination (algebraMap F E₁ (Q.pow x p)) * hSystemIdentity
  have hLe_113 : algebraMap E E₁ ∘ z.val ∘ X.τ = algebraMap F E₁ ∘ t := by
    rw [hτ]
    funext l
    simp [IsScalarTower.algebraMap_apply F E E₁]
  have hss : s + s * s ≤ G s := by
    have h1 := hG.2 s
    have h3 : (s + 2) ^ 2 ≤ (s + 2) ^ (s + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    nlinarith
  have hAlgOfSizeEqBy_34 : ∀ p, AlgOfSize (G s) (algebraMap E E₁ ∘ z.val ∘ X.τ) (x₁ p) := by
    intro p
    rw [hLe_113]
    by_cases hp : 0 < Q.wt p
    · have hdvd : Q.wt p ≤ (Q.W : ℤ) := Int.le_of_dvd (by exact_mod_cast hW) (hLogLeJ.weights.2.1 p hp.ne')
      have hk : 0 < Q.W / (Q.wt p).toNat := Nat.div_pos (by omega) (by omega)
      have hAddIdentity_12 : Q.W / (Q.wt p).toNat ≤ Q.W := Nat.div_le_self _ _
      have oneLeExpExp : x₁ p ^ (Q.W / (Q.wt p).toNat) = algebraMap F E₁ (Q.pow x p / Q.pow x p₀) := by
        rw [← hAlgebraMapIdentity_252 p]
        unfold System.pow
        simp only [hp, ↓reduceIte]
      have h := algOfSizeGtAlgebraMap_2 hk (oneLeExpExp ▸ algOfSizeGtAlgebraMap (algebraMap F E₁) (hsize p))
      refine algOfSize ?_ h
      have : s * (Q.W / (Q.wt p).toNat) ≤ s * s := Nat.mul_le_mul_left _ (by omega)
      omega
    · rcases (hLogLeJ.point F x hx).2.1 p (not_lt.1 hp) with h0 | ⟨hw0, h1⟩
      · have : x₁ p = 0 := by simp [hx₁, System.evalIff, h0]
        rw [this]
        exact algOfSize_2 (by      omega)
      · have : x₁ p = 1 := by simp [hx₁, System.evalIff, h1, hw0]
        rw [this]
        exact algOfSize_5 (by      omega)
  have hFilterConditionEqSubmodule : X.FilterCondition z (G s₁) := submoduleInProof_4.filterCondition_2 hPowEqPowBound_34 leMaxRight
  have hLogIdentity_74 := X.algOfSizeElim_2 hV z (σ := G s) (S := s₁) (by omega) hs₁.le (by omega) hFilterConditionEqSubmodule hArithmeticIdentity_7
  choose x' hAlgOfSizeEqSize algebraMapInProof_204 using fun p => hLogIdentity_74 E₁ (algebraMap E E₁) (x₁ p) (hAlgOfSizeEqBy_34 p)
  have hAlgebraMapIdentity_160 : algebraMap E E₁ ∘ z.val ∘ x' = x₁ := funext algebraMapInProof_204
  have hMvPolynomialIdentity_25 : Q.IsPointInProof (z.val ∘ x') := Q.isPoint_3 (algebraMap E E₁) _ (by rw [hAlgebraMapIdentity_160]; exact hAlgebraMapInvNeZero)
  have finInfLeD : X.FamImpl (G s) x' := ⟨by omega, hAlgOfSizeEqSize⟩
  obtain ⟨hEvalGtElim, hHcardSizeBound, hHcardSizeBound_3, hcard, hfo, hHcardSizeBound_2⟩ := idealSpan_48 n Q X E z x' (Q.sizeBound_2 (by omega) hQs) hLogLeJ
    (by omega) finInfLeD (submoduleInProof_4.filterCondition_2 (powBoundInProof_132 hG (i := 2) (j := 3) (by norm_num) constantZeroNumberField) leMaxRight) hHrank_6 hArithmeticIdentity_7 hMvPolynomialIdentity_25
  have hwS : ∀ p, AlgOfSize s₁ X.τ (x' p) := fun p => algOfSize hs₁.le (hAlgOfSizeEqSize p)
  have hSystem_5 : x' p₀ = 1 := by
    have hvImpl : z.val (x' p₀) = 1 := (algebraMap E E₁).injective (by rw [map_one]; exact (algebraMapInProof_204 p₀).trans hSystem_7)
    have h := X.aevalEqZero_144 hV z (S := s₁) (by omega) hFilterConditionEqSubmodule x' hwS (MvPolynomial.X p₀ - 1)
      (boundedDegree (by omega) (boundedDegreeMvPolynomial_21 p₀)) (by simp [hvImpl])
    simpa [sub_eq_zero] using h
  have hPowEqHc_2 : ∀ l, Q.pow x' (T l) = X.τ l := by
    intro l
    let w : Fin Q.N ⊕ Fin n → X.K := Sum.elim x' X.τ
    let A : MvPolynomial (Fin Q.N ⊕ Fin n) ℤ :=
      if 0 < Q.wt (T l) then MvPolynomial.X (Sum.inl (T l)) ^ (Q.W / (Q.wt (T l)).toNat) else 0
    have hMvPolynomialEqZero_2 : ∀ (K : Type) [Field K] (v : Fin Q.N ⊕ Fin n → K),
        aeval v (A - MvPolynomial.X (Sum.inr l)) = Q.pow (v ∘ Sum.inl) (T l) - v (Sum.inr l) := by
      intro K _ v
      simp only [A, System.pow]
      split_ifs <;> simp
    have hArithmeticActionIdentity_2 : ∀ i, AlgOfSize s₁ X.τ (w i) := by
      rintro (p | l)
      exacts [hwS p, X.algOfSizeGtAlgebraMap_3 (by omega) l]
    have hA : Bounded s A := by
      simp only [A]
      split_ifs
      · exact boundedDegree (le_trans (Nat.div_le_self _ _) (by omega)) (boundedDegreeMvPolynomial_8 _ _)
      · exact (boundedDegree_2 (Fin Q.N ⊕ Fin n) (Fin Q.N ⊕ Fin n) s s 0 0).2.1
    have hPb : Bounded s₁ (A - MvPolynomial.X (Sum.inr l)) := by
      rw [sub_eq_add_neg]
      refine boundedDegree (g := s + 1) (by omega) ((boundedDegree_2 _ (Fin Q.N ⊕ Fin n) s s A (-MvPolynomial.X (Sum.inr l))).2.2.2.2.2.1 hA ?_)
      exact (boundedDegree_2 _ (Fin Q.N ⊕ Fin n) s s (MvPolynomial.X (Sum.inr l)) 0).2.2.2.2.1
        (boundedDegree (by omega) (boundedDegreeMvPolynomial _))
    have h := X.aevalEqZero_144 hV z (by omega) hFilterConditionEqSubmodule w hArithmeticActionIdentity_2 _ hPb ?_
    · rw [hMvPolynomialEqZero_2] at h
      simpa [w, sub_eq_zero] using h
    · rw [hMvPolynomialEqZero_2]
      apply (algebraMap E E₁).injective
      rw [map_sub, map_zero, ← Q.unfoldSystemEq, sub_eq_zero]
      have h1 : algebraMap E E₁ ∘ (z.val ∘ w) ∘ Sum.inl = x₁ := by rw [← hAlgebraMapIdentity_160]; rfl
      have h2 := congrFun hLe_113 l
      simp only [Function.comp_apply] at h2
      rw [h1, hAlgebraMapIdentity_252]
      exact h2.symm
  refine ⟨X, E, inferInstance, inferInstance, inferInstance, z, x', schemeInProof_20, hrank.trans hSystem_2, ?_,
    submoduleInProof_4.filterCondition_2 (show e ≤ G^[3] e from powBoundInProof_132 hG (i := 0) (by norm_num) le_rfl) leMaxRight, ?_, ?_, hfo⟩
  · obtain ⟨h1, h2, r, w, ⟨hr, hw⟩, h3, h4⟩ := hFieldIdentity
    exact ⟨h1.trans hSystem_2, h2, r, w, ⟨hr.trans hSystem_2, fun i => algOfSize hSystem_2 (hw i)⟩, h3, h4⟩
  · obtain ⟨-, -, r, w, ⟨hr, hw⟩, h3, -⟩ := hFieldIdentity
    refine ⟨Q.sizeBound_2 (leAddRightLeSelfPowLe hL (i := 0) le_rfl (by norm_num)) hQs,
      ⟨X.basis.1, by omega, r, hr.trans hSystem_2, w, fun i => algOfSize hSystem_2 (hw i), h3⟩,
      ⟨hEvalGtElim, hHcardSizeBound, hcard.trans (by exact_mod_cast (leAddRightLeSelfPowLe hL (i := 2) le_rfl (by norm_num))), ⟨p₀, hwt, hSystem_5⟩,
        fun l => ⟨T l, hPowEqHc_2 l⟩⟩, fun w hw => ?_⟩
    obtain ⟨⟨hr', hw'⟩, hd⟩ := hHcardSizeBound_2 w hw
    refine ⟨⟨hr'.trans hSystem_6, fun i => algOfSize hSystem_6 (hw' i)⟩, fun p hp => ?_⟩
    obtain ⟨a, ha, ha'⟩ := hd p hp
    exact ⟨a, algOfSize hSystem_6 ha, ha'⟩
  · refine ⟨hMvPolynomialIdentity_25, hHcardSizeBound_3, E₁, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
      inferInstance, ν, realInProof_32, ?_⟩
    rw [hAlgebraMapIdentity_160]
    funext p
    simp only [hx₁, System.evalIff, Function.comp_apply]
    rw [← mul_assoc, ← mul_zpow, mul_inv_cancel₀ realInProof_32, one_zpow, one_mul]

end Arithmetic.MilnorWood.Cone
