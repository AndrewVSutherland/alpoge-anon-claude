module
public import P.VarietiesOverNumberFields.KaehlerDifferentials.ComputableCondition
import P.VarietiesOverNumberFields.KaehlerDifferentials.SmoothExistsIsStandardSmoothOf
import P.ArithmeticVariants.EtaleCoordinateSystems.SupportCoeff

@[expose] public section

namespace Arithmetic.V.SchemeSetting

open AlgebraicGeometry CategoryTheory NumberField Module MvPolynomial SchemeToBaseSpecToBaseData
open Arithmetic.V.EffectiveForm Arithmetic.V.EffectiveForm.MvPolynomialBoundedDegreeCondition

private theorem aevalEqAlgebraMap_2 {σ F : Type} [Finite σ] [Field F]
    {g : MvPolynomial σ ℤ} {n : ℕ} (hg : g.IsHomogeneous n) (c : F) (y : σ → F) :
    aeval (c • y) g = c ^ n * aeval y g := by
  have := Fintype.ofFinite σ
  rw [aeval_def, aeval_def, eval₂_eq', eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun e he => ?_
  have hdegImpl : ∑ i, e i = n := by
    rw [← hg (mem_support_iff.mp he), Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]
    simp
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, hdegImpl]
  ring

private theorem unfoldAbcStatementEq (P : AbcStatement.Pair) {F : Type} [Field F] [NumberField F]
    (y : Fin (P.M + 1) → F) {c : F} (hc : c ≠ 0) :
    P.heightOneSpectrumValuation (c • y) = P.heightOneSpectrumValuation y := by
  unfold AbcStatement.Pair.heightOneSpectrumValuation
  congr 1
  refine finsum_congr fun v => ?_
  have hvImpl : (0 : WithZero (Multiplicative ℤ)) < v.valuation F c :=
    zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr hc)
  have key : (∀ j, ∃ b, v.valuation F (aeval (c • y) (P.g j)) <
      v.valuation F ((c • y) b) ^ P.deg j) ↔
      (∀ j, ∃ b, v.valuation F (aeval y (P.g j)) < v.valuation F (y b) ^ P.deg j) := by
    refine forall_congr' fun j => exists_congr fun b => ?_
    rw [aevalEqAlgebraMap_2 (P.homogeneous j), Pi.smul_apply, smul_eq_mul, map_mul,
      map_mul, map_pow, mul_pow]
    exact mul_lt_mul_iff_right₀ (pow_pos hvImpl _)
  rw [key]

private theorem algebraMapIdentity_128 {k : Type} [Field k] (V : SchemeToBaseSpecToBaseData k)
    (x : V.X) (c : k) :
    algebraMap (V.X.presheaf.stalk x) V.K (V.X.presheaf.germ ⊤ x trivial (V.const c)) =
      algebraMap k V.K c := by
  rw [V.algebraMap_eq, RingHom.algebraMap_toAlgebra]
  simp only [const]
  have h := V.X.presheaf.germ_stalkSpecializes_apply (U := ⊤) (y := x) trivial
    ((genericPoint_spec V.X).specializes trivial)
    (((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ V.toBase.appTop).hom c)
  exact h.trans rfl

private theorem aevalIdentity_89 {σ A B : Type} [CommRing A] [CommRing B] (ρ : A →+* B) (c : σ → A)
    (f : MvPolynomial σ ℤ) : aeval (fun j => ρ (c j)) f = ρ (aeval c f) := by
  induction f using MvPolynomial.induction_on with
  | C n => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

private theorem exceptionalInProof {σ F : Type} [CommRing F] {e e' : ℕ} {t : σ → F} (h : e ≤ e')
    (ht : Exceptional e t) : Exceptional e' t := by
  obtain ⟨H, hH, hb, hz⟩ := ht
  exact ⟨H, hH, boundedDegree h hb, hz⟩

private theorem algOfSize {τ K : Type} [CommRing K] {g g' : ℕ} {y : τ → K} {x : K}
    (h : g ≤ g') (hx : AlgOfSize g y x) : AlgOfSize g' y x :=
  exceptionalInProof h hx

private theorem boundedDegree_9 {g g' : ℕ} {P : AbcStatement.Pair} {T : Fin P.n → Fin (P.M + 1)}
    (h : g ≤ g') (hP : AlgebraicIndependentAlgOfSize g P T) : AlgebraicIndependentAlgOfSize g' P T :=
  ⟨hP.1.trans h, hP.2.1, fun b => algOfSize h (hP.2.2.1 b),
    fun j => boundedDegree h (hP.2.2.2 j)⟩

private theorem coordIdentity_10 {k : Type} [Field k] [NumberField k]
    (V : SchemeToBaseSpecToBaseData k) (θ : 𝓞 k) (i : Fin (V.M + 1)) :
    V.isHomogeneousEqEval_2 θ (arithmeticSchemeSetting_2 i) = V.coord i / V.coord 0 := by
  have e1 : (2 * i.val) / 2 = i.val := by omega
  have e2 : (2 * i.val) % 2 = 0 := by omega
  simp [isHomogeneousEqEval_2, isLtAlgebraMap, arithmeticSchemeSetting_2, e1, e2]

private theorem algebraMapIdentity_158 {k : Type} [Field k] [NumberField k]
    (V : SchemeToBaseSpecToBaseData k) (θ : 𝓞 k) :
    V.isHomogeneousEqEval_2 θ ⟨1, by omega⟩ = algebraMap k V.K (θ : k) := by
  simp [isHomogeneousEqEval_2, isLtAlgebraMap, div_self (V.coordNeZero 0)]


private theorem powBoundInProof_225 {G : ℕ → ℕ} (hG : ValuationCondition G) (g : ℕ) : 4 * (g + 1) ^ 2 ≤ G g := by
  refine le_trans ?_ (hG.2 g)
  rcases Nat.eq_zero_or_pos g with rfl | hg
  · norm_num
  · calc 4 * (g + 1) ^ 2 ≤ (g + 2) ^ 3 := by nlinarith
      _ ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)

private theorem presheafEqMul {k : Type} [Field k] [NumberField k] {V : SchemeToBaseSpecToBaseData k}
    {F : Type} [Field F] [Algebra k F] (θ : 𝓞 k) (P : V.PointImpl F) {y : Fin (V.M + 1) → F}
    (hy : PresheafStalkCondition P V.coord y) (hy0 : y 0 ≠ 0) :
    ∃ c : Fin (2 * V.M + 1 + 1) → V.X.presheaf.stalk P.pt,
      (∀ j, algebraMap _ V.K (c j) = V.isHomogeneousEqEval_2 θ j) ∧
      ∀ j, P.iso ((V.X.residue P.pt).hom (c j)) = (y 0)⁻¹ * isLtAlgebraMap V.M θ y j := by
  obtain ⟨w, b, hw, hb, -, hyb⟩ := hy
  have hunit : IsUnit (b 0) := by
    by_contra h
    apply hy0
    rw [hyb 0]
    have : (V.X.residue P.pt).hom (b 0) = 0 :=
      (IsLocalRing.residue_eq_zero_iff (b 0)).mpr ((IsLocalRing.mem_maximalIdeal _).mpr h)
    rw [this, map_zero]
  have hb0Impl : algebraMap _ V.K (b 0) ≠ 0 := (hunit.map _).ne_zero
  have infinitePlaceInProof_41 : ∀ i, V.coord i / V.coord 0 =
      algebraMap _ V.K (b i) / algebraMap _ V.K (b 0) := by
    intro i; rw [hb i, hb 0, smul_eq_mul, smul_eq_mul, mul_div_mul_right _ _ hw]
  refine ⟨fun j => b ⟨j / 2, by have := j.isLt; omega⟩ * ↑hunit.unit⁻¹ *
      V.X.presheaf.germ ⊤ P.pt trivial (V.const (θ : k)) ^ (j.val % 2), fun j => ?_, fun j => ?_⟩
  · simp only [map_mul, map_pow, algebraMapIdentity_128, isHomogeneousEqEval_2, isLtAlgebraMap, infinitePlaceInProof_41, map_units_inv,
      IsUnit.unit_spec]
    rw [div_eq_mul_inv]
  · have hρ : ∀ s, P.iso ((V.X.residue P.pt).hom s) =
        (P.iso.toRingHom.comp (V.X.residue P.pt).hom) s := fun s => rfl
    rw [hρ, map_mul, map_mul, map_pow, map_units_inv, IsUnit.unit_spec, ← hρ, ← hρ, ← hρ,
      P.toBaseInProof, ← hyb, ← hyb, isLtAlgebraMap]
    ring


private theorem boundedDegreeEqExceptional (hform : NumberFieldCharZeroCondition) (hoff : NumberFieldIdealSheafDataCondition_4)
    (differentiableOnEqExp : NumberFieldIdealSheafDataCondition_7) {G : ℕ → ℕ} (hG : ValuationCondition G) (hframesInProof : SizeCalculus.ModelCondition G)
    (hgen : NumberFieldIntermediateField_3 G) (hcomp : NumberFieldIdealSheafDataCondition_6 G) (g : ℕ) {k : Type} [Field k]
    [NumberField k] {V : SchemeToBaseSpecToBaseData k} {D : V.X.IdealSheafData} (d : V.ModelMvPolynomialDualIsHomogeneous D)
    (T : Fin V.dim → Fin (V.M + 1)) {a N : ℕ} {ω : Fin (N + 1) → ⋀[V.K]^V.dim Ω[V.K⁄k]}
    (hD : IsStrictNormalCrossingsDivisor D) (hω : ∀ i, V.ChartAffineOpensCondition D a (ω i)) (ha : a ≤ g)
    (heightLeFinrank : QuotOfSizeExteriorPowerCondition g d T ω)
    {F : Type} [Field F] [NumberField F] [Algebra k F] (P : V.PointImpl F) (hP : P.pt ∉ D.support)
    {y : Fin (V.M + 1) → F} {z : Fin (N + 1) → F} (hy : PresheafStalkCondition P V.coord y)
    (hz : PresheafStalkCondition P ω z) (hy0 : y 0 ≠ 0) :
    ∃ (f : Fin (N + 1) → V.K) (p : Fin (N + 1) → MvPolynomial (Fin (2 * V.M + 1 + 1)) ℤ)
      (q : V.K) (y' : Fin (2 * V.M + 1 + 1) → F),
      ExplicitHeights.QuotOfSizeMatrixDetCondition (G g) d.abcStatementPair (fun l => arithmeticSchemeSetting_2 (T l)) 1 a f ∧
      (∀ i, d.abcStatementPair.AevalConditionMatrixDetCondition 1 a (f i)) ∧ (∀ i, Bounded (G g) (p i)) ∧
      (∀ i, q * f i = aeval d.abcStatementPair.x (p i)) ∧ Specialises d.abcStatementPair.x y' ∧
      (y' ∘ fun l => arithmeticSchemeSetting_2 (T l)) = (fun l => y (T l) / y 0) ∧
      (Exceptional (G (G g)) (fun l => y (T l) / y 0) ∨
        Height.logHeight (fun i => aeval y' (p i)) = Height.logHeight z) ∧
      d.abcStatementPair.heightOneSpectrumValuation y' = d.abcStatementPair.heightOneSpectrumValuation (isLtAlgebraMap V.M d.θ y) ∧
      Height.logHeight y' = Height.logHeight (isLtAlgebraMap V.M d.θ y) ∧
      (finrank ℚ k : ℝ) * d.abcStatementPair.heightOneSpectrumValuation (isLtAlgebraMap V.M d.θ y) ≤
        V.heightOneSpectrumLog D y + G (G (g + 1)) ∧
      Height.logHeight (isLtAlgebraMap V.M d.θ y) ≤
        Height.logHeight y + G (G (g + 1)) * finrank k F ∧
      finrank ℚ k ≤ G (g + 1) ∧ |discr k| ≤ G (G (g + 1)) := by
  classical
  have hDerivativeIdentity_2 : 4 * (g + 1) ^ 2 ≤ G g := powBoundInProof_225 hG g
  have hUnivGtGood_2 : N + 1 ≤ g := heightLeFinrank.2.1
  have hM : 2 * V.M + 1 + d.r ≤ g := heightLeFinrank.1.1
  have hn : V.dim ≤ g + 1 := by
    have hinj := (heightLeFinrank.1.2.1.injective).of_comp
    have := Fintype.card_le_of_injective _ hinj
    simp only [Fintype.card_fin] at this
    change V.dim ≤ 2 * V.M + 1 + 1 at this
    omega
  set x := V.isHomogeneousEqEval_2 d.θ with hx
  obtain ⟨E, hE, hInjectiveEqSubtype_2⟩ := hform k V.K V.dim (smoothExistsIsStandardSmoothOf_2 k V) d.aevalEqPolynomial
  choose hexInProof_3 hAevalIdentity_17 hexInProof_2 using heightLeFinrank.2.2
  choose sumLeMul nb hna hnb hNbNonneg hnab using hAevalIdentity_17
  set W := exteriorPower.ιMulti V.K V.dim
    (fun l => KaehlerDifferential.D k V.K (V.coord (T l) / V.coord 0)) with hW
  have hMapSmulIdentity : ∀ i, E (ω i) = hexInProof_3 i * E W := fun i => by rw [hexInProof_2 i, map_smul, smul_eq_mul]
  obtain ⟨w, α, hw, hα, ⟨i₁, hi₁⟩, hPowEqAeval_2⟩ := hz
  have hOneDistinct_2 : ω i₁ ≠ 0 := by rw [hα i₁]; exact smul_ne_zero (hi₁.map _).ne_zero hw
  have hMapZeroDistinct_8 : E (ω i₁) ≠ 0 := fun h => hOneDistinct_2 (hInjectiveEqSubtype_2 (h.trans (map_zero E).symm))
  have hJImpl : E W ≠ 0 := fun h => hMapZeroDistinct_8 (by rw [hMapSmulIdentity, h, mul_zero])
  have hu : ∀ l, x (arithmeticSchemeSetting_2 (T l)) ≠ 0 := fun l => V.valueNeZero_170 d.θ d.hValueNeZero_7 _
  have fieldRangeInProof_3 : d.abcStatementPair.matrixDet (d.abcStatementPair.x ∘ fun l => arithmeticSchemeSetting_2 (T l)) =
      (∏ l, x (arithmeticSchemeSetting_2 (T l)))⁻¹ * E W := by
    rw [hW, hE, ← Finset.prod_inv_distrib, ← Matrix.det_mul_column]
    change (Matrix.of fun i j => d.aevalEqPolynomial j (x (arithmeticSchemeSetting_2 (T i))) / x (arithmeticSchemeSetting_2 (T i))).det = _
    congr 1
    ext i j
    simp only [Matrix.of_apply, hx, coordIdentity_10]
    rw [div_eq_inv_mul]
  set q := (∏ i, aeval x (nb i)) / E W with rangePolynomial_2
  have hq0Impl : q ≠ 0 := div_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ => hNbNonneg i) hJImpl
  set p : Fin (N + 1) → MvPolynomial (Fin (2 * V.M + 1 + 1)) ℤ :=
    fun i => sumLeMul i * ∏ j ∈ Finset.univ.erase i, nb j with hSpanIdentity
  have hq : ∀ i, q * E (ω i) = aeval x (p i) := by
    intro i
    have h1 : q * (hexInProof_3 i * E W) = (∏ j, aeval x (nb j)) * hexInProof_3 i := by
      rw [rangePolynomial_2]; field_simp
    rw [hMapSmulIdentity, h1, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i), hSpanIdentity]
    simp only [map_mul, map_prod]
    rw [← hnab i]
    ring
  have hp : ∀ i, Bounded (G g) (p i) := by
    intro i
    refine boundedDegree ?_ (boundedDegree_3 (hna i) (boundedDegreeMembership_3 _ nb fun j _ => hnb j))
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin,
      Nat.add_sub_cancel]
    have : N * g ≤ g * g := Nat.mul_le_mul_right _ (by omega)
    nlinarith
  have distCone : ExplicitHeights.QuotOfSizeMatrixDetCondition (G g) d.abcStatementPair (fun l => arithmeticSchemeSetting_2 (T l)) 1 a
      fun i => E (ω i) := by
    refine ⟨boundedDegree_9 (by nlinarith) heightLeFinrank.1, by nlinarith, fun i => ?_⟩
    refine ⟨sumLeMul i * ∏ l, X (arithmeticSchemeSetting_2 (T l)), nb i,
      boundedDegree ?_ (boundedDegree_3 (hna i) (boundedDegreeMembership_3 _ _ fun l _ => boundedDegreeMvPolynomial _)),
      boundedDegree (by nlinarith) (hnb i), hNbNonneg i, ?_⟩
    · rw [Finset.card_univ, Fintype.card_fin]
      nlinarith
    · have key : aeval x (nb i) * (E (ω i) / ((∏ l, x (arithmeticSchemeSetting_2 (T l)))⁻¹ * E W)) =
          aeval x (sumLeMul i * ∏ l, X (arithmeticSchemeSetting_2 (T l))) := by
        rw [hMapSmulIdentity, map_mul, map_prod]
        simp only [aeval_X]
        rw [← hnab i]
        have hprodImpl : ∏ l, x (arithmeticSchemeSetting_2 (T l)) ≠ 0 :=
          Finset.prod_ne_zero_iff.mpr fun l _ => hu l
        field_simp
        exact mul_comm _ _
      rw [pow_one, fieldRangeInProof_3]
      exact key
  have hLinearIndependentGt : ∀ i, d.abcStatementPair.AevalConditionMatrixDetCondition 1 a (E (ω i)) := fun i =>
    differentiableOnEqExp k V D hD d E hE a (ω i) (hω i)
  obtain ⟨c, hc, continuousInProof_99⟩ := presheafEqMul d.θ P hy hy0
  set ρ : V.X.presheaf.stalk P.pt →+* F := P.iso.toRingHom.comp (V.X.residue P.pt).hom with hρ
  set y' : Fin (2 * V.M + 1 + 1) → F := fun j => ρ (c j) with depInProof_148
  have hy' : y' = (y 0)⁻¹ • isLtAlgebraMap V.M d.θ y := funext fun j => continuousInProof_99 j
  have hcx : (fun j => algebraMap _ V.K (c j)) = x := funext hc
  have logHeightLeFinrank : ∀ f : MvPolynomial (Fin (2 * V.M + 1 + 1)) ℤ,
      algebraMap _ V.K (aeval c f) = aeval x f := fun f => by rw [← aevalIdentity_89, hcx]
  have hspec' : ∀ f : MvPolynomial (Fin (2 * V.M + 1 + 1)) ℤ, aeval x f = 0 →
      aeval y' f = 0 := by
    intro f hf
    have h0 : aeval c f = 0 :=
      IsFractionRing.injective _ V.K (by rw [logHeightLeFinrank, map_zero]; exact hf)
    rw [depInProof_148, aevalIdentity_89, h0, map_zero]
  have hspec : Specialises d.abcStatementPair.x y' := hspec'
  have hyT : (y' ∘ fun l => arithmeticSchemeSetting_2 (T l)) = fun l => y (T l) / y 0 := by
    funext l
    have e1 : (2 * (T l).val) / 2 = (T l).val := by omega
    have e2 : (2 * (T l).val) % 2 = 0 := by omega
    simp only [Function.comp_apply, hy', Pi.smul_apply, smul_eq_mul, isLtAlgebraMap, arithmeticSchemeSetting_2, e1,
      e2, pow_zero, mul_one]
    rw [div_eq_inv_mul]
  set s := aeval c (p i₁) * ↑hi₁.unit⁻¹ with hsdef
  have hα0 : algebraMap _ V.K (α i₁) ≠ 0 := (hi₁.map _).ne_zero
  have hs : algebraMap _ V.K s = q * E w := by
    rw [hsdef, map_mul, map_units_inv, IsUnit.unit_spec, logHeightLeFinrank, ← hq, hα i₁, map_smul, smul_eq_mul]
    field_simp
  have hps : ∀ i, aeval c (p i) = α i * s := fun i =>
    IsFractionRing.injective _ V.K (by
      rw [logHeightLeFinrank, ← hq, map_mul, hs, hα i, map_smul, smul_eq_mul]
      ring)
  have hpz : (fun i => aeval y' (p i)) = ρ s • z := by
    funext i
    rw [depInProof_148, aevalIdentity_89, hps, map_mul, Pi.smul_apply, smul_eq_mul, hPowEqAeval_2 i, mul_comm]
    rfl
  let subalgebraInProof_4 : FieldCharZeroCharZeroQuotData :=
    { K := V.K, τ := Fin V.dim, y := (fun l => x (arithmeticSchemeSetting_2 (T l))), indep := heightLeFinrank.1.2.1 }
  have hcaseImpl : Exceptional (G (G g)) (fun l => y (T l) / y 0) ∨
      Height.logHeight (fun i => aeval y' (p i)) = Height.logHeight z := by
    by_cases hAlgebraMapNeZero : ρ s = 0
    · left
      have hp1 : aeval x (p i₁) ≠ 0 := by rw [← hq]; exact mul_ne_zero hq0Impl hMapZeroDistinct_8
      obtain ⟨H, hH0, boundedDegree_138, hHs⟩ := hframesInProof.2.2.2.2.2.2.2.2.1 subalgebraInProof_4 (G g) (Fin (2 * V.M + 1 + 1)) x
        (fun l => arithmeticSchemeSetting_2 (T l)) (p i₁) rfl
        (fun l => algOfSize (by nlinarith) (heightLeFinrank.1.2.2.1 l)) (hp i₁) hp1
      refine ⟨H, hH0, boundedDegree_138, ?_⟩
      have h0 : aeval y' (p i₁) = 0 := by
        have := congrFun hpz i₁
        rw [Pi.smul_apply, hAlgebraMapNeZero, zero_smul] at this
        exact this
      rw [← hyT]
      exact hHs F y' hspec' h0
    · right
      rw [hpz, Height.logHeight_smul_eq_logHeight _ hAlgebraMapNeZero]
  have hMulIdentity_20 : Exceptional (G (g + 1)) (fun _ : Unit => algebraMap k V.K (d.θ : k)) := by
    refine hframesInProof.2.2.1 subalgebraInProof_4 (g + 1) Unit (fun _ => algebraMap k V.K (d.θ : k))
      ⟨by simp only [subalgebraInProof_4, Fintype.card_fin]; omega, by simp only [Fintype.card_unit]; omega,
        fun _ => ?_⟩ ?_
    · rw [← algebraMapIdentity_158 V d.θ]
      exact algOfSize (Nat.le_succ g) (heightLeFinrank.1.2.2.1 ⟨1, by change 1 < 2 * V.M + 1 + 1; omega⟩)
    · intro hind
      exact hind.transcendental () (Algebra.IsAlgebraic.isAlgebraic (d.θ : k)).algebraMap
  have submoduleInProof_683 : Exceptional (G (g + 1)) (fun _ : Unit => (d.θ : k)) := by
    obtain ⟨H, h0, hb, hz0Impl⟩ := hMulIdentity_20
    refine ⟨H, h0, hb, (algebraMap k V.K).injective ?_⟩
    rw [map_zero, ← aevalIdentity_89]
    exact hz0Impl
  obtain ⟨hκ, hdisc, -⟩ := hgen (G (g + 1)) k d.θ d.hValueNeZero_7 d.hIntermediateFieldEqTop_2 submoduleInProof_683
  obtain ⟨hc1, hc2Impl⟩ := hcomp (G (g + 1)) k V D d submoduleInProof_683 F y (hoff k V D F P y hP hy)
    (fun h => hy0 (by rw [h]; rfl))
  refine ⟨fun i => E (ω i), p, q, y', distCone, hLinearIndependentGt, hp, hq, hspec, hyT, hcaseImpl, ?_, ?_, hc1, hc2Impl,
    hκ, hdisc⟩
  · rw [hy']
    exact unfoldAbcStatementEq d.abcStatementPair (isLtAlgebraMap V.M d.θ y) (inv_ne_zero hy0)
  · rw [hy', Height.logHeight_smul_eq_logHeight _ (inv_ne_zero hy0)]


private theorem logBound_5 {G G' : ℕ → ℕ} (liftInProof_38 : Lift G G') {g a r κ : ℕ} (ha : a ≤ g)
    (hr : 1 ≤ r) (hκ : κ ≤ G (g + 1)) :
    G (G g + κ * r) ≤ G' (g + r) ∧ G (G g) ≤ G' g ∧ G (G g) ≤ G' (g + r) ∧
      G (G (g + 1)) + (a + 1) * G (G (g + 1)) + κ * G (G g + κ * r) + G (G (g + 1)) ≤
        G' (g + r) := by
  have hG := liftInProof_38.1
  have hmono : Monotone G := hG.1
  have hlt : ∀ c, c < G c := fun c =>
    lt_of_lt_of_le (lt_of_lt_of_le (by omega) (Nat.le_self_pow (by omega) (c + 2))) (hG.2 c)
  have hsq : ∀ c, (c + 2) ^ 2 ≤ G c := fun c =>
    (Nat.pow_le_pow_right (by omega) (by omega)).trans (hG.2 c)
  have hitImpl : ∀ j i b, G^[i] b ≤ G^[i + j] b := by
    intro j
    induction j with
    | zero => intro i b; rfl
    | succ j ih =>
      intro i b
      rw [← Nat.add_assoc, Function.iterate_succ_apply']
      exact (ih i b).trans (hlt _).le
  have h2 : ∀ c, G (G c) ≤ G' c := fun c => (hitImpl 97 2 c).trans (liftInProof_38.2 c)
  have h4 : ∀ c, G (G (G (G c))) ≤ G' c := fun c => (hitImpl 95 4 c).trans (liftInProof_38.2 c)
  have h6Impl : ∀ c, G (G (G (G (G (G c))))) ≤ G' c := fun c => (hitImpl 93 6 c).trans (liftInProof_38.2 c)
  set b := g + r with hb
  set A := G (G b) with hA
  have hBaseMembership : G (g + 1) ≤ G b := hmono (by omega)
  have hc1 : G (G (g + 1)) ≤ A := hmono hBaseMembership
  have hMem_21 : b ≤ A := ((hlt b).trans (hlt (G b))).le
  have hIdealIdentity_9 : κ ≤ A := hκ.trans (hBaseMembership.trans (hlt (G b)).le)
  have hHmonoIdentity_13 : G g ≤ A := (hmono (by omega : g ≤ b)).trans (hlt (G b)).le
  have hABound_2 : r ≤ A := (by omega : r ≤ b).trans hMem_21
  have hMvPolynomialIdentity_8 : κ * r ≤ A * A := Nat.mul_le_mul hIdealIdentity_9 hABound_2
  have hA3 : G g + κ * r ≤ G A := by nlinarith [hsq A]
  have frameInProof_4 : G (G g + κ * r) ≤ G (G A) := hmono hA3
  have hHex_2 : A ≤ G (G A) := ((hlt A).trans (hlt (G A))).le
  have hMap_10 : 2 * (G (G A) + 2) ^ 2 ≤ G (G (G A)) + G (G (G A)) := by
    nlinarith [hsq (G (G A))]
  refine ⟨frameInProof_4.trans (h4 b), h2 g, (hmono (hmono (by omega : g ≤ b))).trans (h2 b), ?_⟩
  have t1 : (a + 1) * G (G (g + 1)) ≤ G (G A) * G (G A) :=
    Nat.mul_le_mul ((by omega : a + 1 ≤ b).trans (hMem_21.trans hHex_2)) (hc1.trans hHex_2)
  have t2 : κ * G (G g + κ * r) ≤ G (G A) * G (G A) := Nat.mul_le_mul (hIdealIdentity_9.trans hHex_2) frameInProof_4
  have t3Impl : G (G (G A)) + G (G (G A)) ≤ G (G (G (G A))) := by
    nlinarith [hsq (G (G (G A)))]
  have univPiFinset := h6Impl b
  nlinarith [hc1.trans hHex_2]

private theorem filterBound_8 {PowLePowRightOneLeTwoCondition HsImpl filterInProof_5 algebraMapIdentity_3 explicitBounds_8 c X ε ε' a κ r : ℝ} (hκ : 0 < κ) (hr : 0 < r)
    (hLe_73 : ε' ≤ ε) (hSubMemPow : ε' ≤ 1) (ha : 0 ≤ a) (hε0 : 0 ≤ ε') (polynomialEval_20 : 0 ≤ filterInProof_5) (hc : 0 ≤ c)
    (htop : PowLePowRightOneLeTwoCondition / (κ * r) ≤ ((1 : ℕ) : ℝ) * algebraMapIdentity_3 + (a + ε') * (HsImpl / (κ * r)) + X)
    (htc : κ * algebraMapIdentity_3 ≤ explicitBounds_8 + c) (hHs : HsImpl ≤ filterInProof_5 + c * r) :
    PowLePowRightOneLeTwoCondition / r ≤ explicitBounds_8 + (a + ε) * (filterInProof_5 / r) + (κ * X + c + (a + 1) * c) := by
  have e1 : PowLePowRightOneLeTwoCondition / r = κ * (PowLePowRightOneLeTwoCondition / (κ * r)) := by field_simp
  have e2 : κ * (((1 : ℕ) : ℝ) * algebraMapIdentity_3 + (a + ε') * (HsImpl / (κ * r)) + X) =
      κ * algebraMapIdentity_3 + (a + ε') * (HsImpl / r) + κ * X := by
    field_simp
    ring
  have h1 := mul_le_mul_of_nonneg_left htop hκ.le
  rw [e2, ← e1] at h1
  have h3 : HsImpl / r ≤ filterInProof_5 / r + c := by
    rw [div_add' _ _ _ hr.ne', div_le_div_iff_of_pos_right hr]
    linarith
  have h3Impl : (a + ε') * (HsImpl / r) ≤ (a + ε') * (filterInProof_5 / r) + (a + ε') * c := by
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left h3 (by linarith)
  have h4 : (a + ε') * (filterInProof_5 / r) ≤ (a + ε) * (filterInProof_5 / r) :=
    mul_le_mul_of_nonneg_right (by linarith) (div_nonneg polynomialEval_20 hr.le)
  have h5 : (a + ε') * c ≤ (a + 1) * c := mul_le_mul_of_nonneg_right (by linarith) hc
  linarith


private theorem finrankLeLog {k : Type} [Field k] [NumberField k] {c : ℕ}
    (h : |discr k| ≤ c) : Real.log |(discr k : ℝ)| ≤ c := by
  have hpos : (0 : ℝ) < |(discr k : ℝ)| := abs_pos.mpr (by exact_mod_cast discr_ne_zero k)
  have hc : |(discr k : ℝ)| ≤ c := by exact_mod_cast h
  linarith [Real.log_le_sub_one_of_pos hpos]

private theorem logNonneg_2 (F : Type) [Field F] [NumberField F] :
    0 ≤ Real.log |(discr F : ℝ)| := by
  refine Real.log_nonneg ?_
  have h : (1 : ℤ) ≤ |discr F| := Int.one_le_abs (discr_ne_zero F)
  exact_mod_cast h

private theorem addBound_113 {G : ℕ → ℕ} (hG : ValuationCondition G) (g : ℕ) :
    1 / (((G g : ℕ) : ℝ) + 1) ≤ 1 / ((g : ℝ) + 1) := by
  have h : g ≤ G g := (powBoundInProof_225 hG g).trans' (by nlinarith)
  have h' : (g : ℝ) ≤ G g := by exact_mod_cast h
  gcongr

private theorem cardLeOne_2 {G : ℕ → ℕ} (g : ℕ) : 1 / (((G g : ℕ) : ℝ) + 1) ≤ 1 := by
  rw [div_le_one (by positivity)]
  linarith [(Nat.cast_nonneg (G g) : (0 : ℝ) ≤ _)]

theorem hformHcomp : LiftProConditionCondition := by
  intro hform hoff differentiableOnEqExp G G' liftInProof_38 hframesInProof hgen hcomp
  refine ⟨fun himageInProof => ?_, fun hspecHineq => ?_⟩
  · intro g k _ _ V D d T a N ω hD hω ha heightLeFinrank F _ _ _ P hP y z hy hz hy0
    obtain ⟨f, p, q, y', distCone, hLinearIndependentGt, hp, hq, hspec, hyT, hcaseImpl, htc, hHs, hc1, hc2Impl, hκ, hdisc⟩ :=
      boundedDegreeEqExceptional hform hoff differentiableOnEqExp liftInProof_38.1 hframesInProof hgen hcomp g d T hD hω ha heightLeFinrank P hP hy hz hy0
    have hdegImpl : finrank ℚ k * finrank k F = finrank ℚ F := Module.finrank_mul_finrank ℚ k F
    have hr : 1 ≤ finrank k F := Module.finrank_pos
    have hLtOfLtOfLeIdentity_5 : 0 < finrank ℚ k := Module.finrank_pos
    obtain ⟨hb1, -, coeffInProof_53, realInProof_35⟩ := logBound_5 liftInProof_38 ha hr hκ
    rcases himageInProof (G g) d.abcStatementPair _ 1 a (N + 1) f p q distCone hLinearIndependentGt hp hq F y' hspec with hex | hineq
    · left
      have hex' : Exceptional (G (G g + finrank ℚ F)) (fun l => y' (arithmeticSchemeSetting_2 (T l))) := hex
      rw [show (fun l => y' (arithmeticSchemeSetting_2 (T l))) = fun l => y (T l) / y 0 from hyT] at hex'
      refine exceptionalInProof ?_ hex'
      simp only [atSum]
      rw [← hdegImpl]
      exact hb1
    rcases hcaseImpl with hex | hH
    · exact Or.inl (exceptionalInProof coeffInProof_53 hex)
    right
    have hHeightBound : Height.logHeight (fun i => aeval y' (p i)) / (finrank ℚ F : ℝ) ≤
        ((1 : ℕ) : ℝ) * d.abcStatementPair.heightOneSpectrumValuation y' +
          ((a : ℝ) + 1 / ((G g : ℕ) + 1)) * (Height.logHeight y' / finrank ℚ F) +
          (((1 : ℕ) : ℝ) * (Real.log |(discr F : ℝ)| / finrank ℚ F) +
            ((G (G g + finrank ℚ F) : ℕ) : ℝ)) := hineq
    rw [hH, htc, hHs] at hHeightBound
    have hFinrankIdentity_12 : (finrank ℚ F : ℝ) = finrank ℚ k * finrank k F := by exact_mod_cast hdegImpl.symm
    rw [hFinrankIdentity_12] at hHeightBound
    have hmainImpl := filterBound_8 (ε := 1 / ((g : ℝ) + 1)) (by exact_mod_cast hLtOfLtOfLeIdentity_5)
      (by exact_mod_cast hr) (addBound_113 liftInProof_38.1 g) (cardLeOne_2 g)
      (Nat.cast_nonneg a) (by positivity) (Height.logHeight_nonneg y) (Nat.cast_nonneg _)
      hHeightBound hc1 hc2Impl
    refine hmainImpl.trans ?_
    have hL0Impl := finrankLeLog hdisc
    have hFinrank_2 : ((G (G (g + 1)) + (a + 1) * G (G (g + 1)) +
        finrank ℚ k * G (G g + finrank ℚ k * finrank k F) + G (G (g + 1)) : ℕ) : ℝ) ≤
        G' (g + finrank k F) := by exact_mod_cast realInProof_35
    push_cast at hFinrank_2
    have hFinrankNeNe_2 : (0 : ℝ) < finrank ℚ k := by exact_mod_cast hLtOfLtOfLeIdentity_5
    have hrR : (0 : ℝ) < finrank k F := by exact_mod_cast hr
    have e : (finrank ℚ k : ℝ) * (((1 : ℕ) : ℝ) * (Real.log |(discr F : ℝ)| /
        ((finrank ℚ k : ℝ) * finrank k F))) = Real.log |(discr F : ℝ)| / finrank k F := by
      rw [Nat.cast_one, one_mul]
      field_simp
    have e' : ((G (G g + finrank ℚ k * finrank k F) : ℕ) : ℝ) =
        ((G (G g + finrank ℚ F) : ℕ) : ℝ) := by rw [hdegImpl]
    rw [mul_add, e, ← e']
    linarith
  · intro g k _ _ V D d T a N ω hD hω ha heightLeFinrank F _ _ _ P hP y z hy hz hy0
    obtain ⟨f, p, q, y', distCone, hLinearIndependentGt, hp, hq, hspec, hyT, hcaseImpl, htc, hHs, hc1, hc2Impl, hκ, -⟩ :=
      boundedDegreeEqExceptional hform hoff differentiableOnEqExp liftInProof_38.1 hframesInProof hgen hcomp g d T hD hω ha heightLeFinrank P hP hy hz hy0
    have hdegImpl : finrank ℚ k * finrank k F = finrank ℚ F := Module.finrank_mul_finrank ℚ k F
    have hr : 1 ≤ finrank k F := Module.finrank_pos
    have hLtOfLtOfLeIdentity_5 : 0 < finrank ℚ k := Module.finrank_pos
    obtain ⟨-, hb2, -, realInProof_35⟩ := logBound_5 liftInProof_38 ha hr hκ
    rcases hspecHineq (G g) d.abcStatementPair _ 1 a (N + 1) f p q distCone hLinearIndependentGt hp hq F y' hspec with hex | hineq
    · left
      have hex' : Exceptional (G (G g)) (fun l => y' (arithmeticSchemeSetting_2 (T l))) := hex
      rw [show (fun l => y' (arithmeticSchemeSetting_2 (T l))) = fun l => y (T l) / y 0 from hyT] at hex'
      exact exceptionalInProof hb2 hex'
    rcases hcaseImpl with hex | hH
    · exact Or.inl (exceptionalInProof hb2 hex)
    right
    have hHeightBound : Height.logHeight (fun i => aeval y' (p i)) / (finrank ℚ F : ℝ) ≤
        ((1 : ℕ) : ℝ) * d.abcStatementPair.heightOneSpectrumValuation y' +
          ((a : ℝ) + 1 / ((G g : ℕ) + 1)) * (Height.logHeight y' / finrank ℚ F) +
          ((G (G g + finrank ℚ F) : ℕ) : ℝ) * (1 + Real.log |(discr F : ℝ)|) := hineq
    rw [hH, htc, hHs] at hHeightBound
    have hFinrankIdentity_12 : (finrank ℚ F : ℝ) = finrank ℚ k * finrank k F := by exact_mod_cast hdegImpl.symm
    rw [hFinrankIdentity_12] at hHeightBound
    have hmainImpl := filterBound_8 (ε := 1 / ((g : ℝ) + 1)) (by exact_mod_cast hLtOfLtOfLeIdentity_5)
      (by exact_mod_cast hr) (addBound_113 liftInProof_38.1 g) (cardLeOne_2 g)
      (Nat.cast_nonneg a) (by positivity) (Height.logHeight_nonneg y) (Nat.cast_nonneg _)
      hHeightBound hc1 hc2Impl
    refine hmainImpl.trans ?_
    have hFinrank_2 : ((G (G (g + 1)) + (a + 1) * G (G (g + 1)) +
        finrank ℚ k * G (G g + finrank ℚ k * finrank k F) + G (G (g + 1)) : ℕ) : ℝ) ≤
        G' (g + finrank k F) := by exact_mod_cast realInProof_35
    push_cast at hFinrank_2
    have hL := logNonneg_2 F
    have e' : ((G (G g + finrank ℚ k * finrank k F) : ℕ) : ℝ) =
        ((G (G g + finrank ℚ F) : ℕ) : ℝ) := by rw [hdegImpl]
    rw [← e'] at hmainImpl ⊢
    beta_reduce
    set c : ℝ := ((G (G (g + 1)) : ℕ) : ℝ)
    set StdIsUnitSepData : ℝ := ((G (G g + finrank ℚ k * finrank k F) : ℕ) : ℝ)
    have hc0 : 0 ≤ c := Nat.cast_nonneg _
    have hEvalNeZero : 0 ≤ StdIsUnitSepData := Nat.cast_nonneg _
    have ha0 : (0 : ℝ) ≤ a := Nat.cast_nonneg _
    have hsum : c + (a + 1) * c + (finrank ℚ k : ℝ) * StdIsUnitSepData ≤ G' (g + finrank k F) := by
      linarith
    have h1 := mul_le_mul_of_nonneg_right hsum
      (by linarith : (0 : ℝ) ≤ 1 + Real.log |(discr F : ℝ)|)
    have h2 : c + (a + 1) * c ≤ (c + (a + 1) * c) * (1 + Real.log |(discr F : ℝ)|) :=
      le_mul_of_one_le_right (by positivity) (by linarith)
    nlinarith

end Arithmetic.V.SchemeSetting
