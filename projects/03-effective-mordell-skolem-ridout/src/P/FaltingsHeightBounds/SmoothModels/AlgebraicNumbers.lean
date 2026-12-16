import P.FaltingsHeightBounds.SmoothModels.ArithmeticAbelianHeightsCondition
import P.EffectiveAbelianVarieties.ComplexUniformization.OutEqCondition
import P.EffectiveAbelianVarieties.AnalyticCones.FinInf

noncomputable section
namespace Arithmetic.AbelianHeights.Dual
namespace NumberFieldWeierstrassCurveCondition_52
open WeierstrassCurve.Projective AlgebraicNumberSetting

variable {K : snocLast}

def algebraicNumbers_17 (g : DualCondition K) : AlgebraicNumbers →ₐ[K] AlgebraicNumbers :=
  { (g.1 : AlgebraicNumbers →+* AlgebraicNumbers) with commutes' := fun r => g.2 _ r.2 }

theorem injectiveAlgebraicNumbers_2 (g : DualCondition K) : Function.Injective (algebraicNumbers_17 g) := fun _ _ h => g.1.injective h

theorem algebraicNumbers_2 (g : DualCondition K) {v w : Fin 3 → AlgebraicNumbers} (h : v ≈ w) : algebraicNumbers_17 g ∘ v ≈ algebraicNumbers_17 g ∘ w := by
  obtain ⟨u, hu⟩ := h
  refine ⟨Units.map (algebraicNumbers_17 g : AlgebraicNumbers →* AlgebraicNumbers) u, ?_⟩
  subst hu
  ext i
  simp [Units.smul_def]

theorem mvPolynomialIdentity_5 {p : MvPolynomial (Fin 3) AlgebraicNumbers} {d : ℕ} (hp : p.IsHomogeneous d) (c : AlgebraicNumbers)
    (v : Fin 3 → AlgebraicNumbers) : MvPolynomial.eval (c • v) p = c ^ d * MvPolynomial.eval v p :=
  ChartsAndUniformization.evalIdentity_92 (RingHom.id AlgebraicNumbers) hp c v

theorem polynomialIsHomogeneous {R : Type*} [CommRing R] (W : WeierstrassCurve.Projective R) :
    W.polynomial.IsHomogeneous 3 := by
  have hX : ∀ i : Fin 3, (MvPolynomial.X i : MvPolynomial (Fin 3) R).IsHomogeneous 1 :=
    fun i => MvPolynomial.isHomogeneous_X (R := R) (i := i)
  have hC : ∀ a : R, (MvPolynomial.C a : MvPolynomial (Fin 3) R).IsHomogeneous 0 :=
    fun a => MvPolynomial.isHomogeneous_C (σ := Fin 3) (r := a)
  have h3 : ∀ {p : MvPolynomial (Fin 3) R} {n : ℕ}, p.IsHomogeneous n → n = 3 → p.IsHomogeneous 3 :=
    fun h e => e ▸ h
  rw [WeierstrassCurve.Projective.polynomial]
  refine ((((h3 (((hX 1).pow 2).mul (hX 2)) rfl).add (h3 ((((hC _).mul (hX 0)).mul (hX 1)).mul (hX 2)) rfl)).add
    (h3 (((hC _).mul (hX 1)).mul ((hX 2).pow 2)) rfl)).sub ?_)
  exact (((h3 ((hX 0).pow 3) rfl).add (h3 (((hC _).mul ((hX 0).pow 2)).mul (hX 2)) rfl)).add
    (h3 (((hC _).mul (hX 0)).mul ((hX 2).pow 2)) rfl)).add (h3 ((hC _).mul ((hX 2).pow 3)) rfl)

variable {W : WeierstrassCurve.Projective K}

theorem baseChangeAlgebraicNumbers (P : (W.baseChange AlgebraicNumbers).Point) : (W.baseChange AlgebraicNumbers).Nonsingular P.point.out := by
  have h := P.nonsingular
  rw [← Quotient.out_eq P.point, nonsingularLift_iff] at h
  exact h

theorem pointNeZero (P : (W.baseChange AlgebraicNumbers).Point) : P.point.out ≠ 0 := by
  intro h
  have hn := (baseChangeAlgebraicNumbers P).2
  rw [h, eval_polynomialX, eval_polynomialY, eval_polynomialZ] at hn
  simp at hn

theorem baseChangeAlgebraicNumbers_2 (g : DualCondition K) (P : (W.baseChange AlgebraicNumbers).Point) :
    (W.baseChange AlgebraicNumbers).Nonsingular (algebraicNumbers_17 g ∘ P.point.out) :=
  (baseChange_nonsingular W (injectiveAlgebraicNumbers_2 g) _).2 (baseChangeAlgebraicNumbers P)

instance : SMul (DualCondition K) (W.baseChange AlgebraicNumbers).Point where
  smul g P := ⟨(nonsingularLift_iff _).2 (baseChangeAlgebraicNumbers_2 g P)⟩

theorem pointEqAlgebraicNumbers (g : DualCondition K) (P : (W.baseChange AlgebraicNumbers).Point) :
    (g • P).point = ⟦algebraicNumbers_17 g ∘ P.point.out⟧ := rfl

theorem pointEqAlgebraicNumbers_2 (g : DualCondition K) (P : (W.baseChange AlgebraicNumbers).Point) {v : Fin 3 → AlgebraicNumbers} (hvImpl : P.point = ⟦v⟧) :
    (g • P).point = ⟦algebraicNumbers_17 g ∘ v⟧ := by
  rw [pointEqAlgebraicNumbers]
  refine Quotient.sound (algebraicNumbers_2 g ?_)
  have h := Quotient.mk_out (s := MulAction.orbitRel AlgebraicNumbersˣ (Fin 3 → AlgebraicNumbers)) v
  rw [← hvImpl] at h
  exact h

theorem pointOut (g : DualCondition K) (P : (W.baseChange AlgebraicNumbers).Point) :
    (g • P).point.out ≈ algebraicNumbers_17 g ∘ P.point.out :=
  Quotient.mk_out (s := MulAction.orbitRel AlgebraicNumbersˣ (Fin 3 → AlgebraicNumbers)) _

theorem pointEqBaseChange (P Q : (W.baseChange AlgebraicNumbers).Point) :
    (P + Q).point = ⟦(W.baseChange AlgebraicNumbers).add P.point.out Q.point.out⟧ := by
  rw [WeierstrassCurve.Projective.Point.add_point, ← addMap_eq, Quotient.out_eq, Quotient.out_eq]

instance : DistribMulAction (DualCondition K) (W.baseChange AlgebraicNumbers).Point where
  one_smul P := by
    ext1
    exact Quotient.out_eq P.point
  mul_smul g h P := by
    ext1
    rw [pointEqAlgebraicNumbers, pointEqAlgebraicNumbers_2 g (h • P) (pointEqAlgebraicNumbers h P)]
    rfl
  smul_zero g := by
    ext1
    rw [pointEqAlgebraicNumbers_2 g 0 WeierstrassCurve.Projective.Point.zero_point,
      WeierstrassCurve.Projective.Point.zero_point]
    congr 1
    ext i
    fin_cases i <;> simp
  smul_add g P Q := by
    ext1
    rw [pointEqAlgebraicNumbers_2 g (P + Q) (pointEqBaseChange P Q),
      ← baseChange_add (algebraicNumbers_17 g) (baseChangeAlgebraicNumbers P) (baseChangeAlgebraicNumbers Q), pointEqBaseChange]
    exact Quotient.sound (add_equiv (Setoid.symm (pointOut g P)) (Setoid.symm (pointOut g Q)))

theorem fDvdP {σ : Type} {f p : MvPolynomial σ K} (hf : f ≠ 0)
    (h : MvPolynomial.map (algebraMap K AlgebraicNumbers) f ∣ MvPolynomial.map (algebraMap K AlgebraicNumbers) p) : f ∣ p := by
  obtain ⟨Q, hQ⟩ := h
  have hinj : Function.Injective (MvPolynomial.map (σ := σ) (algebraMap K AlgebraicNumbers)) :=
    MvPolynomial.map_injective (f := algebraMap K AlgebraicNumbers) (algebraMap K AlgebraicNumbers).injective
  have hf' : MvPolynomial.map (algebraMap K AlgebraicNumbers) f ≠ 0 := fun h0 => hf (hinj (h0.trans (map_zero _).symm))
  have hfix : ∀ m, Q.coeff m ∈ K := by
    intro m
    have := AllData.C2Impl.detIdentityLeM ℚ
    rw [← InfiniteGalois.fixedField_fixingSubgroup K, IntermediateField.mem_fixedField_iff]
    intro γ hγ
    let g : DualCondition K := ⟨γ.toRingEquiv, (IntermediateField.mem_fixingSubgroup_iff _ _).1 hγ⟩
    have hc : (algebraicNumbers_17 g : AlgebraicNumbers →+* AlgebraicNumbers).comp (algebraMap K AlgebraicNumbers) = algebraMap K AlgebraicNumbers :=
      RingHom.ext fun r => (algebraicNumbers_17 g).commutes r
    have e := congrArg (MvPolynomial.map (algebraicNumbers_17 g : AlgebraicNumbers →+* AlgebraicNumbers)) hQ
    rw [map_mul, MvPolynomial.map_map, MvPolynomial.map_map, hc] at e
    have hQ' : MvPolynomial.map (algebraicNumbers_17 g : AlgebraicNumbers →+* AlgebraicNumbers) Q = Q := mul_left_cancel₀ hf' (e.symm.trans hQ)
    have := congrArg (fun P => P.coeff m) hQ'
    simp only [MvPolynomial.coeff_map] at this
    exact this
  refine ⟨∑ m ∈ Q.support, MvPolynomial.monomial m ⟨Q.coeff m, hfix m⟩, hinj ?_⟩
  rw [hQ, map_mul, map_sum]
  simp only [MvPolynomial.map_monomial]
  congr 1
  exact (MvPolynomial.support_sum_monomial_coeff Q).symm

theorem yEqPoint (hsmooth : ∀ y : Fin 3 → AlgebraicNumbers, y ≠ 0 → (W.baseChange AlgebraicNumbers).Equation y →
    (W.baseChange AlgebraicNumbers).Nonsingular y) (y : Fin 3 → AlgebraicNumbers) (hy : (W.baseChange AlgebraicNumbers).Equation y) :
    ∃ (a : (W.baseChange AlgebraicNumbers).Point) (c : AlgebraicNumbers), y = c • a.point.out := by
  by_cases y0Impl : y = 0
  · exact ⟨0, 0, by rw [y0Impl, zero_smul]⟩
  obtain ⟨u, hu⟩ := Quotient.mk_out (s := MulAction.orbitRel AlgebraicNumbersˣ (Fin 3 → AlgebraicNumbers)) y
  change u • y = _ at hu
  refine ⟨⟨(nonsingularLift_iff y).2 (hsmooth y y0Impl hy)⟩, ((u⁻¹ : AlgebraicNumbersˣ) : AlgebraicNumbers), ?_⟩
  show y = ((u⁻¹ : AlgebraicNumbersˣ) : AlgebraicNumbers) • (⟦y⟧ : PointClass AlgebraicNumbers).out
  rw [← hu, Units.smul_def, smul_smul, Units.inv_mul, one_smul]

theorem mvPolynomialEqZero_84 (P : (W.baseChange AlgebraicNumbers).Point) (c : AlgebraicNumbers) :
    MvPolynomial.eval (c • P.point.out) (W.baseChange AlgebraicNumbers).polynomial = 0 := by
  rw [mvPolynomialIdentity_5 (polynomialIsHomogeneous _), (baseChangeAlgebraicNumbers P).1, mul_zero]

theorem baseChangeGtPoint (hprime : Prime (W.baseChange AlgebraicNumbers).polynomial)
    (hvan : ∀ p : MvPolynomial (Fin 3) AlgebraicNumbers, (∀ y, (W.baseChange AlgebraicNumbers).Equation y → MvPolynomial.eval y p = 0) →
      (W.baseChange AlgebraicNumbers).polynomial ∣ p)
    (hsmooth : ∀ y : Fin 3 → AlgebraicNumbers, y ≠ 0 → (W.baseChange AlgebraicNumbers).Equation y → (W.baseChange AlgebraicNumbers).Nonsingular y) :
    ChartsAndUniformization.MulActionAlgebraicNumbersInjAddData K fun P : (W.baseChange AlgebraicNumbers).Point => P.point.out where
  nonempty := ⟨0⟩
  ne a := pointNeZero a
  inj a b c h := by
    have h' : a.point.out = c • b.point.out := h
    have c0 : c ≠ 0 := by
      rintro rfl
      exact pointNeZero a (by rw [h', zero_smul])
    ext1
    rw [← Quotient.out_eq a.point, ← Quotient.out_eq b.point]
    refine Quotient.sound ⟨Units.mk0 c c0, ?_⟩
    show Units.mk0 c c0 • b.point.out = a.point.out
    rw [Units.smul_def, Units.val_mk0, ← h']
  smul g a := by
    obtain ⟨u, hu⟩ := pointOut g a
    change u • _ = _ at hu
    refine ⟨((u⁻¹ : AlgebraicNumbersˣ) : AlgebraicNumbers), ?_⟩
    show algebraicNumbers_17 g ∘ a.point.out = ((u⁻¹ : AlgebraicNumbersˣ) : AlgebraicNumbers) • (g • a).point.out
    rw [← hu, Units.smul_def, smul_smul, Units.inv_mul, one_smul]
  closed y _ h := yEqPoint hsmooth y (h _ fun a c => mvPolynomialEqZero_84 a c)
  vanishingIdealEqIdeal p q h := by
    have hd : (W.baseChange AlgebraicNumbers).polynomial ∣ p * q := hvan _ fun y hy => by
      obtain ⟨a, c, rfl⟩ := yEqPoint hsmooth y hy
      exact h a c
    refine (hprime.dvd_or_dvd hd).imp (fun ⟨r, hr⟩ a c => ?_) fun ⟨r, hr⟩ a c => ?_
    · rw [hr, map_mul, mvPolynomialEqZero_84, zero_mul]
    · rw [hr, map_mul, mvPolynomialEqZero_84, zero_mul]

theorem dimEqOne_2 (A : OverSpecGrpGaloisData K) (θ : AllData.MatrixMvPolynomialMatrixZeroLocus A ≃+ (W.baseChange AlgebraicNumbers).Point)
    (cardBaseChange : Nat.card {P : (W.baseChange AlgebraicNumbers).Point // 2 • P = 0} = 4) : AllData.dim A = 1 := by
  have h2 := (ChartsAndUniformization.finInf K A 2 two_ne_zero).2
  have hcard : Nat.card (nsmulAddMonoidHom (α := AllData.MatrixMvPolynomialMatrixZeroLocus A) 2).ker =
      Nat.card {P : (W.baseChange AlgebraicNumbers).Point // 2 • P = 0} := by
    refine Nat.card_congr (θ.toEquiv.subtypeEquiv fun P => ?_)
    rw [AddMonoidHom.mem_ker, nsmulAddMonoidHom_apply]
    change 2 • P = 0 ↔ 2 • θ P = 0
    rw [← map_nsmul, AddEquiv.map_eq_zero_iff]
  rw [h2, cardBaseChange] at hcard
  have memComplSingletonIff_2 : 2 ^ (2 * AllData.dim A) = 2 ^ 2 := by rw [hcard]; norm_num
  have := Nat.pow_right_injective (le_refl 2) memComplSingletonIff_2
  omega

theorem mvPolynomialIff_16 (hprime : Prime (W.baseChange AlgebraicNumbers).polynomial)
    (hvan : ∀ p : MvPolynomial (Fin 3) AlgebraicNumbers, (∀ y, (W.baseChange AlgebraicNumbers).Equation y → MvPolynomial.eval y p = 0) →
      (W.baseChange AlgebraicNumbers).polynomial ∣ p)
    (hsmooth : ∀ y : Fin 3 → AlgebraicNumbers, y ≠ 0 → (W.baseChange AlgebraicNumbers).Equation y → (W.baseChange AlgebraicNumbers).Nonsingular y)
    {R : Type} [CommRing R] (e : K →+* R) (y : Fin 3 → R) :
    (∀ (p : MvPolynomial (Fin 3) K) d, p.IsHomogeneous d →
      (∀ a : (W.baseChange AlgebraicNumbers).Point, MvPolynomial.eval₂ (algebraMap K AlgebraicNumbers) a.point.out p = 0) →
        MvPolynomial.eval₂ e y p = 0) ↔ MvPolynomial.eval₂ e y W.polynomial = 0 := by
  have aevalEqEvalEval : (W.baseChange AlgebraicNumbers).polynomial = MvPolynomial.map (algebraMap K AlgebraicNumbers) W.polynomial :=
    map_polynomial W (algebraMap K AlgebraicNumbers)
  constructor
  · intro h
    refine h _ 3 (polynomialIsHomogeneous W) fun a => ?_
    rw [← MvPolynomial.eval_map, ← aevalEqEvalEval]
    exact (baseChangeAlgebraicNumbers a).1
  · intro h p d hp hp0
    have hmapImpl : (W.baseChange AlgebraicNumbers).polynomial ∣ MvPolynomial.map (algebraMap K AlgebraicNumbers) p :=
      hvan _ fun y' hy' => by
        obtain ⟨a, c', rfl⟩ := yEqPoint hsmooth y' hy'
        rw [MvPolynomial.eval_map, ChartsAndUniformization.evalIdentity_92 _ hp, hp0, mul_zero]
    have hPolynomialGtAlgebraMap : W.polynomial ≠ 0 := fun h0 => hprime.ne_zero (by rw [aevalEqEvalEval, h0, map_zero])
    rw [aevalEqEvalEval] at hmapImpl
    obtain ⟨q, rfl⟩ := fDvdP hPolynomialGtAlgebraMap hmapImpl
    rw [MvPolynomial.eval₂_mul, h, zero_mul]

end NumberFieldWeierstrassCurveCondition_52

open NumberFieldWeierstrassCurveCondition_52 AlgebraicNumberSetting in
theorem hidealHaveI : NumberFieldWeierstrassCurveCondition_52 := by
  intro hframesInProof hideal_2 K _ W _
  haveI : (W.baseChange AlgebraicNumbers).IsElliptic :=
    inferInstanceAs (WeierstrassCurve.map W (algebraMap K AlgebraicNumbers)).IsElliptic
  obtain ⟨hprime, hvan, hsmooth, cardBaseChange⟩ := hideal_2 (W.baseChange AlgebraicNumbers)
  obtain ⟨A, c, θ, -, -, hA⟩ :=
    (baseChangeGtPoint hprime hvan hsmooth).addBound_34
      (hframesInProof (W.baseChange AlgebraicNumbers) (fun P => P.point.out) fun P => (Quotient.out_eq P.point).symm)
  exact ⟨A, c, dimEqOne_2 A θ cardBaseChange, fun R _ e y hy =>
    (hA R e y hy).trans (mvPolynomialIff_16 hprime hvan hsmooth e y)⟩

end Arithmetic.AbelianHeights.Dual
