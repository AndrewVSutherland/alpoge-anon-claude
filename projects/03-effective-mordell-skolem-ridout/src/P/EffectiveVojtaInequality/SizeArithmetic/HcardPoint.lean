module
public import P.EffectiveVojtaInequality.SizeArithmetic.Germ
public import P.EffectiveVojtaInequality.SizeArithmetic.PowLePowRightTotalDegreeNeg2

@[expose] public section

noncomputable section
namespace Arithmetic.V.SharpForm
open MvPolynomial Arithmetic.V.EffectiveForm Arithmetic.V.EffectiveLogDerivatives
open Arithmetic.WittVectorMethod.NumberFieldSide (supportCoeff)
open Arithmetic.V.EffectiveLogDerivatives.TopologicalSpaceENNRealCondition (subst CharZeroPointCondition)
open Fintype (card)

namespace DualConditionLiftConditionCondition_4

private theorem sizeInProof_2 {σ : Type} {X b b' : ℕ} (hX : 1 ≤ X) (hb : b ≤ b') {P : MvPolynomial σ ℤ}
    (hP : WittVectorMethod.NumberFieldSide.MatrixDerivationCondition X b P) : WittVectorMethod.NumberFieldSide.MatrixDerivationCondition X b' P :=
  ⟨hP.1.trans hb, hP.2.trans (Nat.pow_le_pow_right hX hb)⟩

private theorem submoduleMatrixRename {σ σ' : Type} {f : σ → σ'} (hf : Function.Injective f) {X b : ℕ}
    {P : MvPolynomial σ ℤ} (hP : WittVectorMethod.NumberFieldSide.MatrixDerivationCondition X b P) : WittVectorMethod.NumberFieldSide.MatrixDerivationCondition X b (rename f P) := by
  classical
  refine ⟨(totalDegree_rename_le f P).trans hP.1, ?_⟩
  have h : supportCoeff (rename f P) = supportCoeff P := by
    unfold supportCoeff
    rw [support_rename_of_injective hf, Finset.sum_image fun a _ b _ h => Finsupp.mapDomain_injective hf h]
    simp only [coeff_rename_mapDomain f hf]
  rw [h]
  exact hP.2

private theorem mvPolynomialInProof_78 {σ : Type} {B b : ℕ} (hB : 1 ≤ B) (hb : 1 ≤ b) (i : σ) :
    WittVectorMethod.NumberFieldSide.MatrixDerivationCondition B b (X i : MvPolynomial σ ℤ) := by
  classical
  refine ⟨by rw [totalDegree_X]; exact hb, ?_⟩
  have h : supportCoeff (X i : MvPolynomial σ ℤ) = 1 := by
    rw [X, Arithmetic.WittVectorMethod.NumberFieldSide.SupportTsubTsubApplyTheory.supportCoeffLeNatAbs]
    rfl
  rw [h]
  exact Nat.one_le_pow _ _ hB

private theorem sizeBound_2 {L L' : ℕ} (h : L ≤ L') : size L ≤ size L' :=
  Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by norm_num) h)

private theorem sizeIdentity_6 (L : ℕ) : size (L + 1) = size L * size L := by
  unfold size
  rw [pow_succ, pow_mul, sq]

private theorem sizedInProof {σ K : Type} [CommRing K] {y : σ → K} {f : K} {X L L' : ℕ} (hX : 1 ≤ X) (h : L ≤ L')
    (hf : SizedImpl X L y f) : SizedImpl X L' y f := by
  obtain ⟨P, hP, hs, h0⟩ := hf
  exact ⟨P, hP, sizeInProof_2 hX (sizeBound_2 h) hs, h0⟩

private theorem sizedInProof_29 {σ σ' K : Type} [CommRing K] {y : σ → K} {y' : σ' → K} {g : σ → σ'}
    (hg : Function.Injective g) (hy : ∀ i, y' (g i) = y i) {X L : ℕ} {f : K} (hf : SizedImpl X L y f) :
    SizedImpl X L y' f := by
  obtain ⟨P, hP, hs, h0⟩ := hf
  refine ⟨rename (Option.map g) P, fun h => hP (rename_injective _ (Option.map_injective hg)
    (h.trans (map_zero _).symm)), submoduleMatrixRename (Option.map_injective hg) hs, ?_⟩
  have hc : (fun o : Option σ' => o.elim f y') ∘ Option.map g = fun o => o.elim f y := by
    funext o
    cases o <;> simp [hy]
  rw [aeval_rename, hc]
  exact h0


section Simple
variable {σ K : Type} [Field K] (y : σ → K)

private def aevalIdentity_20 (P : MvPolynomial (Option σ) ℤ) : Polynomial K :=
  (optionEquivLeft ℤ σ P).map (aeval y : MvPolynomial σ ℤ →ₐ[ℤ] K).toRingHom

private theorem aevalIdentityEqAeval (x : K) (P : MvPolynomial (Option σ) ℤ) :
    (aevalIdentity_20 y P).eval x = aeval (fun o : Option σ => o.elim x y) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [aevalIdentity_20]
  | add p q hp hq => simp_all [aevalIdentity_20]
  | mul_X p n hp => cases n <;> simp_all [aevalIdentity_20]

private theorem aevalIdentityEqPolynomial (P : MvPolynomial (Option σ) ℤ) :
    aevalIdentity_20 y (pderiv none P) = (aevalIdentity_20 y P).derivative := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [aevalIdentity_20]
  | add p q hp hq => simp_all [aevalIdentity_20]
  | mul_X p n hp => cases n <;> simp_all [aevalIdentity_20, Derivation.leibniz] <;> ring

private theorem pderivLeTotalDegree_3 {τ : Type} (i : τ) {b : ℕ} {P : MvPolynomial τ ℤ} (hP : P.totalDegree ≤ b)
    (k : ℕ) : ((pderiv i)^[k] P).totalDegree ≤ b ∧ supportCoeff ((pderiv i)^[k] P) ≤ b ^ k * supportCoeff P := by
  induction k with
  | zero => exact ⟨hP, by simp⟩
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    refine ⟨(Arithmetic.WittVectorMethod.NumberFieldSide.SupportTsubTsubApplyTheory.pderivEqZero _ i).trans ih.1,
      (Arithmetic.WittVectorMethod.NumberFieldSide.SupportTsubTsubApplyTheory.supportCoeffLeTotalDegree _ i).trans ?_⟩
    calc _ ≤ b * (b ^ k * supportCoeff P) := Nat.mul_le_mul ih.1 ih.2
      _ = b ^ (k + 1) * supportCoeff P := by ring

private theorem sizeBound_6 {X b k : ℕ} (hX : 2 ≤ X) (hk : k < b) : b ^ k * X ^ b ≤ X ^ (b * b) := by
  have hb : b ≤ X ^ b := b.lt_two_pow_self.le.trans (Nat.pow_le_pow_left hX b)
  calc b ^ k * X ^ b ≤ (X ^ b) ^ (b - 1) * X ^ b :=
        Nat.mul_le_mul_right _ ((Nat.pow_le_pow_left hb k).trans
          (Nat.pow_le_pow_right (Nat.one_le_pow _ _ (by omega)) (by omega)))
    _ = X ^ (b * b) := by
        rw [← pow_mul, ← pow_add]
        congr 1
        obtain ⟨c, rfl⟩ : ∃ c, b = c + 1 := ⟨b - 1, by omega⟩
        simp only [Nat.add_sub_cancel]
        ring

private theorem valuationEqOne_21 [CharZero K] (hy : AlgebraicIndependent ℚ y) {X L : ℕ} (hX : 2 ≤ X) {f : K}
    (hf : SizedImpl X L y f) : ∃ Q : MvPolynomial (Option σ) ℤ, WittVectorMethod.NumberFieldSide.MatrixDerivationCondition X (size (L + 1)) Q ∧
      aeval (fun o : Option σ => o.elim f y) Q = 0 ∧ aeval (fun o : Option σ => o.elim f y) (pderiv none Q) ≠ 0 := by
  obtain ⟨H, hH0, hHs, hAevalIdentity_5⟩ := hf
  set q := aevalIdentity_20 y H with hq
  have hinj : Function.Injective (aeval y : MvPolynomial σ ℤ →ₐ[ℤ] K) :=
    hy.restrictScalars (R := ℤ) (RingHom.injective_int (algebraMap ℤ ℚ))
  have hq0Impl : q ≠ 0 := (Polynomial.map_ne_zero_iff hinj).mpr (EmbeddingLike.map_ne_zero_iff.mpr hH0)
  have oneLeExpExp : q.IsRoot f := by rw [Polynomial.IsRoot, hq, aevalIdentityEqAeval]; exact hAevalIdentity_5
  set m := q.rootMultiplicity f with hMEqAdd
  have hm : 0 < m := (Polynomial.rootMultiplicity_pos hq0Impl).mpr oneLeExpExp
  have hNeInProof : (Polynomial.derivative^[m] q).eval f ≠ 0 := by
    rw [hMEqAdd, Polynomial.eval_iterate_derivative_rootMultiplicity]
    exact smul_ne_zero (Nat.factorial_ne_zero _) (Polynomial.eval_divByMonic_pow_rootMultiplicity_ne_zero f hq0Impl)
  have hmb : m ≤ size L := by
    have hdegImpl : m ≤ q.natDegree := by
      by_contra h
      exact hNeInProof (by rw [Polynomial.iterate_derivative_eq_zero (by omega)]; simp)
    refine hdegImpl.trans (Polynomial.natDegree_map_le.trans ?_)
    rw [natDegree_optionEquivLeft]
    exact (degreeOf_le_totalDegree H none).trans hHs.1
  have hiterImpl : ∀ k, aevalIdentity_20 y ((pderiv none)^[k] H) = Polynomial.derivative^[k] q := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', aevalIdentityEqPolynomial, ih]
  refine ⟨(pderiv none)^[m - 1] H, ?_, ?_, ?_⟩
  · obtain ⟨h1, h2⟩ := pderivLeTotalDegree_3 none hHs.1 (m - 1)
    rw [sizeIdentity_6]
    refine ⟨h1.trans (Nat.le_mul_of_pos_right _ (by unfold size; positivity)), h2.trans ?_⟩
    exact (Nat.mul_le_mul_left _ hHs.2).trans (sizeBound_6 hX (by omega))
  · rw [← aevalIdentityEqAeval, hiterImpl]
    exact Polynomial.isRoot_iterate_derivative_of_lt_rootMultiplicity (by omega)
  · have hsucc : m - 1 + 1 = m := by omega
    rw [← Function.iterate_succ_apply' (pderiv none), ← aevalIdentityEqAeval, hiterImpl, Nat.succ_eq_add_one, hsucc]
    exact hNeInProof

end Simple

section Point

private theorem pointEq {K F : Type} [Field K] [Field F] (z : PointImpl K F) {w : K} (hw : w ∈ z.A) :
    z.val w = z.φ ⟨w, hw⟩ := by
  simp [PointImpl.val, hw]

private theorem mvPolynomialIdentity_16 {K F ι : Type} [Field K] [Field F] (z : PointImpl K F) {y : ι → K} (hy : ∀ i, y i ∈ z.A)
    (P : MvPolynomial ι ℤ) : aeval y P ∈ z.A ∧ z.val (aeval y P) = aeval (z.val ∘ y) P := by
  set submoduleSubfield_4 : ι → z.A := fun i => ⟨y i, hy i⟩
  have h1 : ∀ P : MvPolynomial ι ℤ, aeval y P = ((aeval submoduleSubfield_4 P : z.A) : K) := by
    intro P
    induction P using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq => simp [hp, hq]
    | mul_X p n hp => simp [hp, submoduleSubfield_4]
  have h2 : ∀ P : MvPolynomial ι ℤ, z.φ (aeval submoduleSubfield_4 P) = aeval (z.val ∘ y) P := by
    intro P
    induction P using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq => simp [hp, hq]
    | mul_X p n hp => simp [hp, submoduleSubfield_4, pointEq z (hy n)]
  rw [h1]
  exact ⟨(aeval submoduleSubfield_4 P).2, by rw [pointEq z (aeval submoduleSubfield_4 P).2]; exact h2 P⟩

private theorem onePointEqSum {τ R : Type} [Fintype τ] [DecidableEq τ] [CommRing R] (U : Finset τ) (v B : τ → R)
    (hvImpl : ∀ l ∈ U, v l = 0) : ∑ l, v l * B l = ∑ l : {l // l ∉ U}, B l * v l := by
  rw [← Fintype.sum_subtype_add_sum_subtype (· ∈ U)]
  rw [Finset.sum_eq_zero (fun l _ => by simp [hvImpl l l.2]), zero_add]
  exact Finset.sum_congr rfl fun l _ => mul_comm _ _

private theorem wEqZero_13 {K F τ : Type} [Field K] [Field F] [Fintype τ] (z : PointImpl K F) (U : Finset τ)
    (A : τ → τ → K) (hA : ∀ i l, A i l ∈ z.A)
    (hF : ∀ v : τ → F, (∀ l ∈ U, v l = 0) → (∀ i ∉ U, ∑ l, v l * z.val (A i l) = 0) → v = 0)
    (w : τ → K) (hw : ∀ l ∈ U, w l = 0) (hs : ∀ i ∉ U, ∑ l, w l * A i l = 0) : w = 0 := by
  classical
  let MA : Matrix {l // l ∉ U} {l // l ∉ U} z.A := fun i l => ⟨A i l, hA i l⟩
  have hdetImpl : MA.det ≠ 0 := by
    intro h0
    have hF0 : (z.φ.mapMatrix MA).det = 0 := by rw [← RingHom.map_det, h0, map_zero]
    obtain ⟨u, hu0, hu⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hF0
    set v : τ → F := fun l => if h : l ∈ U then 0 else u ⟨l, h⟩
    have hv0Impl : ∀ l ∈ U, v l = 0 := fun l hl => by simp [v, hl]
    have hvImpl : v = 0 := by
      refine hF v hv0Impl (fun i hi => ?_)
      rw [onePointEqSum U v _ hv0Impl]
      have mulLeAdd := congrFun hu ⟨i, hi⟩
      simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, RingHom.mapMatrix_apply, Matrix.map_apply] at mulLeAdd
      rw [← mulLeAdd]
      refine Finset.sum_congr rfl fun l _ => ?_
      simp [v, l.2, pointEq z (hA i l), MA]
    exact hu0 (funext fun l => by simpa [v, l.2] using congrFun hvImpl l)
  have hK : ((z.A.subtype).mapMatrix MA).det ≠ 0 := by
    rw [← RingHom.map_det]
    intro h
    exact hdetImpl (Subtype.ext (by simpa using h))
  have hw' : (fun l : {l // l ∉ U} => w l) = 0 := by
    refine Matrix.eq_zero_of_mulVec_eq_zero hK (funext fun i => ?_)
    have h := hs i i.2
    rw [onePointEqSum U w _ hw] at h
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply]
    exact h
  funext l
  by_cases hl : l ∈ U
  · exact hw l hl
  · exact congrFun hw' ⟨l, hl⟩

end Point

private theorem aevalIdentity_53 {α ι F : Type} [Fintype α] [Fintype ι] [Field F] {f : α → ι}
    (hf : Function.Injective f) (v w : ι → F) (p : MvPolynomial α ℤ) :
    ∑ l, v l * aeval w (pderiv l (rename f p)) = ∑ a, v (f a) * aeval (w ∘ f) (pderiv a p) := by
  classical
  symm
  refine Fintype.sum_of_injective f hf _ _ (fun l hl => ?_) (fun a => ?_)
  · rw [pderiv_eq_zero_of_notMem_vars, map_zero, mul_zero]
    intro h
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 (vars_rename f p h)
    exact hl ⟨a, rfl⟩
  · rw [pderiv_rename hf, aeval_rename]

private theorem aevalIdentity_15 {π ι F : Type} [Field F] (p : π → F) (x : ι → F) (q : MvPolynomial (π ⊕ ι) ℤ) :
    aeval x (subst p q) = aeval (Sum.elim p x) q := by
  induction q using MvPolynomial.induction_on with
  | C a => simp [subst]
  | add q r hq hr => simp only [subst, map_add] at hq hr ⊢; rw [hq, hr]
  | mul_X q n hq =>
    simp only [subst, map_mul, aeval_X] at hq ⊢
    rw [hq]
    rcases n with j | i <;> simp

private theorem pderivEqAeval_2 {π ι F : Type} [Field F] (p : π → F) (l : ι) (q : MvPolynomial (π ⊕ ι) ℤ) :
    pderiv l (subst p q) = subst p (pderiv (Sum.inr l) q) := by
  classical
  induction q using MvPolynomial.induction_on with
  | C a => simp [subst]
  | add q r hq hr => simp only [subst, map_add] at hq hr ⊢; rw [hq, hr]
  | mul_X q n hq =>
    simp only [subst] at hq ⊢
    rcases n with j | i
    · simp [hq]
    · by_cases h : i = l <;> simp [hq, h]

private theorem isAlgebraicIntermediateField_27 {σ K : Type} [Field K] [CharZero K] {y : σ → K} {X L : ℕ} {f : K}
    (hy : AlgebraicIndependent ℚ y) (hf : SizedImpl X L y f) :
    IsAlgebraic (IntermediateField.adjoin ℚ (Set.range y)) f := by
  obtain ⟨H, hH, -, hzeroImpl⟩ := hf
  by_contra hna
  have htrImpl : Transcendental (Algebra.adjoin ℚ (Set.range y)) f := fun halg =>
    hna (IsAlgebraic.tower_top_of_subalgebra_le (IntermediateField.algebra_adjoin_le_adjoin ℚ (Set.range y)) halg)
  have hind := (AlgebraicIndependent.option_iff_transcendental hy f).2 htrImpl
  have h0 : MvPolynomial.map (algebraMap ℤ ℚ) H = 0 :=
    hind.eq_zero_of_aeval_eq_zero _ (by rw [MvPolynomial.aeval_map_algebraMap]; exact hzeroImpl)
  exact hH (MvPolynomial.map_injective _ (RingHom.injective_int (algebraMap ℤ ℚ)) (by rw [h0, map_zero]))

private theorem isAlgebraicInProof_22 {A B : Type} [Field A] [Field B] [CharZero A] [CharZero B] (φ : A →+* B)
    {E : IntermediateField ℚ A} {E' : IntermediateField ℚ B} (h : ∀ y ∈ E, φ y ∈ E') {x : A}
    (hx : IsAlgebraic E x) : IsAlgebraic E' (φ x) := by
  obtain ⟨q, hq, evalDerivative_2⟩ := hx
  let ψ : E →+* E' :=
    { toFun := fun y => ⟨φ y, h y y.2⟩
      map_one' := Subtype.ext (map_one φ)
      map_mul' := fun a b => Subtype.ext (map_mul φ (a : A) b)
      map_zero' := Subtype.ext (map_zero φ)
      map_add' := fun a b => Subtype.ext (map_add φ (a : A) b) }
  refine ⟨q.map ψ, (Polynomial.map_ne_zero_iff ψ.injective).2 hq, ?_⟩
  have hcomp : (algebraMap E' B).comp ψ = φ.comp (algebraMap E A) := by ext y; rfl
  rw [Polynomial.aeval_def, Polynomial.eval₂_map, hcomp, ← Polynomial.hom_eval₂, ← Polynomial.aeval_def, evalDerivative_2,
    map_zero]

private def intermediateFieldInProof_73 {A B : Type} [Field A] [Field B] [CharZero A] [CharZero B] (φ : A →+* B) (M : Subfield B) :
    IntermediateField ℚ A :=
  (Subfield.comap φ M).toIntermediateField fun q => by
    rw [eq_ratCast (algebraMap ℚ A) q]
    show φ q ∈ M
    rw [map_ratCast]
    exact SubfieldClass.ratCast_mem M q

end DualConditionLiftConditionCondition_4

open DualConditionLiftConditionCondition_4 in
theorem hcardPoint : DualConditionLiftConditionCondition_4 := by
  intro injectiveAlgebraMap_25 hDE hDX hESImpl F₀ F _ _ _ _ 𝒢 a X L π τ _ _ p U ρ ω hsa hALeL hX hcard hp hρ het
  classical
  let z₀ : PointImpl 𝒢.K F := ⟨𝒢.z.A, (algebraMap F₀ F).comp 𝒢.z.φ⟩
  have hz₀ : ∀ x, z₀.val x = algebraMap F₀ F (𝒢.z.val x) := by
    intro x
    by_cases hx : x ∈ 𝒢.z.A
    · rw [pointEq z₀ hx, pointEq 𝒢.z hx]
      rfl
    · simp [PointImpl.val, hx, z₀]
  have hEmptyGtFinrank : AevalPderivCondition U (fun i => subst (z₀.val ∘ p) (ρ i)) ω := by
    have hc : z₀.val ∘ p = fun k => algebraMap F₀ F (𝒢.z.val (p k)) := funext fun k => hz₀ (p k)
    rw [hc]
    exact het
  obtain ⟨K', hK', hA', x', z', hloc, hvalImpl, hx', heq, hind, htop⟩ :=
    injectiveAlgebraMap_25 𝒢.K F π τ z₀ p U ρ ω (fun k => (hp k).1) 𝒢.mvPolynomialEqEval hEmptyGtFinrank
  have : CharZero K' := charZero_of_injective_algebraMap (algebraMap 𝒢.K K').injective
  have hxA : ∀ t, x' t ∈ z'.A := fun t => (hx' t).1
  have hCoeffMemComap : ∀ k, algebraMap 𝒢.K K' (p k) ∈ z'.A := fun k => (hvalImpl _ (hp k).1).1
  let eq : Fin 𝒢.s ⊕ U ≃ Fin (𝒢.s + U.card) := (Equiv.sumCongr (Equiv.refl _) U.equivFin).trans finSumFinEquiv
  let y₀ : Fin 𝒢.s ⊕ U → K' := Sum.elim (fun i => algebraMap 𝒢.K K' (𝒢.T i)) fun u => x' u
  let T' : Fin (𝒢.s + U.card) → K' := fun k => y₀ (eq.symm k)
  have hTe : ∀ w, T' (eq w) = y₀ w := fun w => by simp [T']
  have sumCondition_5 : ∀ k, T' k ∈ z'.A := by
    intro k
    show y₀ (eq.symm k) ∈ z'.A
    generalize eq.symm k = w
    rcases w with i | u
    · exact (hvalImpl _ (𝒢.mem i)).1
    · exact hxA u
  let A : τ → τ → K' := fun i l => aeval (Sum.elim (algebraMap 𝒢.K K' ∘ p) x') (pderiv (Sum.inr l) (ρ i))
  have hyA : ∀ l, Sum.elim (algebraMap 𝒢.K K' ∘ p) x' l ∈ z'.A := by
    rintro (k | t)
    · exact hCoeffMemComap k
    · exact hxA t
  have hyV : z'.val ∘ Sum.elim (algebraMap 𝒢.K K' ∘ p) x' = Sum.elim (z₀.val ∘ p) ω := by
    funext l
    rcases l with k | t
    · exact (hvalImpl _ (hp k).1).2
    · exact (hx' t).2
  have hkerImpl : ∀ w : τ → K', (∀ l ∈ U, w l = 0) → (∀ i ∉ U, ∑ l, w l * A i l = 0) → w = 0 := by
    refine wEqZero_13 z' U A (fun i l => (mvPolynomialIdentity_16 z' hyA _).1) fun v hvImpl hs => hEmptyGtFinrank.2 v hvImpl fun i hi => ?_
    refine (Finset.sum_congr rfl fun l _ => ?_).trans (hs i hi)
    show v l * aeval ω (pderiv l (subst (z₀.val ∘ p) (ρ i))) = v l * z'.val (A i l)
    rw [pderivEqAeval_2, aevalIdentity_15, (mvPolynomialIdentity_16 z' hyA _).2, hyV]
  have hQ : ∀ k, ∃ Q : MvPolynomial (Option (Fin 𝒢.s)) ℤ, WittVectorMethod.NumberFieldSide.MatrixDerivationCondition X (size (L + 1)) Q ∧
      aeval (fun o : Option (Fin 𝒢.s) => o.elim (p k) 𝒢.T) Q = 0 ∧
      aeval (fun o : Option (Fin 𝒢.s) => o.elim (p k) 𝒢.T) (pderiv none Q) ≠ 0 :=
    fun k => valuationEqOne_21 𝒢.T 𝒢.basis.1 hX (hp k).2
  choose Q hQs hAevalGtElim hQ1Impl using hQ
  let T₀ : Finset (Fin 𝒢.s ⊕ (π ⊕ τ)) := (Finset.univ : Finset (Fin 𝒢.s)).disjSum ((∅ : Finset π).disjSum U)
  let fkImpl : π → Option (Fin 𝒢.s) → Fin 𝒢.s ⊕ (π ⊕ τ) := fun k o => o.elim (Sum.inr (Sum.inl k)) Sum.inl
  have hfkImpl : ∀ k, Function.Injective (fkImpl k) := by
    intro k o o' h
    cases o <;> cases o' <;> simp_all [fkImpl]
  let ρ' : Fin 𝒢.s ⊕ (π ⊕ τ) → MvPolynomial (Fin 𝒢.s ⊕ (π ⊕ τ)) ℤ :=
    Sum.elim (fun _ => 0) (Sum.elim (fun k => rename (fkImpl k) (Q k)) fun t => rename Sum.inr (ρ t))
  let matrixLog : Fin 𝒢.s ⊕ (π ⊕ τ) → K' :=
    Sum.elim (fun i => algebraMap 𝒢.K K' (𝒢.T i)) (Sum.elim (fun k => algebraMap 𝒢.K K' (p k)) x')
  have hMatrixLogEqAlgebraMap : ∀ k, matrixLog ∘ fkImpl k = algebraMap 𝒢.K K' ∘ fun o : Option (Fin 𝒢.s) => o.elim (p k) 𝒢.T := by
    intro k
    funext o
    cases o <;> rfl
  have hMatrixLogEqElim : matrixLog ∘ Sum.inr = Sum.elim (algebraMap 𝒢.K K' ∘ p) x' := by
    funext l
    cases l <;> rfl
  have hInlIdentity_38 : ∀ i, (Sum.inl i : Fin 𝒢.s ⊕ (π ⊕ τ)) ∈ T₀ := fun i => by simp [T₀]
  have hInrIdentity_54 : ∀ k, (Sum.inr (Sum.inl k) : Fin 𝒢.s ⊕ (π ⊕ τ)) ∉ T₀ := fun k => by simp [T₀]
  have hInrIff_2 : ∀ t, (Sum.inr (Sum.inr t) : Fin 𝒢.s ⊕ (π ⊕ τ)) ∈ T₀ ↔ t ∈ U := fun t => by simp [T₀]
  have hetale : AevalPderivCondition T₀ ρ' matrixLog := by
    refine ⟨?_, fun v hvImpl hs => ?_⟩
    · rintro (i | k | t) hi
      · exact absurd (hInlIdentity_38 i) hi
      · show aeval matrixLog (rename (fkImpl k) (Q k)) = 0
        rw [aeval_rename, hMatrixLogEqAlgebraMap, MvPolynomial.aeval_algebraMap_apply, hAevalGtElim, map_zero]
      · show aeval matrixLog (rename Sum.inr (ρ t)) = 0
        rw [aeval_rename, hMatrixLogEqElim]
        exact heq t fun h => hi ((hInrIff_2 t).2 h)
    · have hk : ∀ k, v (Sum.inr (Sum.inl k)) = 0 := by
        intro k
        have h := hs _ (hInrIdentity_54 k)
        change ∑ l, v l * aeval matrixLog (pderiv l (rename (fkImpl k) (Q k))) = 0 at h
        rw [aevalIdentity_53 (hfkImpl k), hMatrixLogEqAlgebraMap, Fintype.sum_option] at h
        simp only [MvPolynomial.aeval_algebraMap_apply] at h
        rw [Finset.sum_eq_zero (fun i _ => by simp [fkImpl, hvImpl _ (hInlIdentity_38 i)]), add_zero] at h
        exact (mul_eq_zero.1 h).resolve_right ((map_ne_zero _).2 (hQ1Impl k))
      have ht : (fun t => v (Sum.inr (Sum.inr t))) = 0 := by
        refine hkerImpl _ (fun l hl => hvImpl _ ((hInrIff_2 l).2 hl)) fun i hi => ?_
        have h := hs _ fun h => hi ((hInrIff_2 i).1 h)
        change ∑ l, v l * aeval matrixLog (pderiv l (rename Sum.inr (ρ i))) = 0 at h
        rw [aevalIdentity_53 Sum.inr_injective, hMatrixLogEqElim, Fintype.sum_sum_type,
          Finset.sum_eq_zero (fun k _ => by simp [hk k]), zero_add] at h
        exact h
      funext l
      rcases l with i | k | t
      · exact hvImpl _ (hInlIdentity_38 i)
      · exact hk k
      · exact congrFun ht t
  have hcardImpl : card (Fin 𝒢.s ⊕ (π ⊕ τ)) ≤ 2 ^ (a + 2) := by
    simp only [Fintype.card_sum, Fintype.card_fin]
    have h1 := a.lt_two_pow_self
    rw [show 2 ^ (a + 2) = 4 * 2 ^ a by ring]
    generalize 2 ^ a = N at h1 hcard ⊢
    omega
  have finsuppSingle_53 : ∀ i, WittVectorMethod.NumberFieldSide.MatrixDerivationCondition X (size (L + 1)) (ρ' i) := by
    rintro (i | k | t)
    · exact ⟨by simp [ρ'], by simp [ρ', supportCoeff]⟩
    · exact submoduleMatrixRename (hfkImpl k) (hQs k)
    · exact submoduleMatrixRename Sum.inr_injective (sizeInProof_2 (by omega) (sizeBound_2 (by omega)) (hρ t))
  let φ : Fin 𝒢.s ⊕ U → T₀ :=
    Sum.elim (fun i => ⟨Sum.inl i, hInlIdentity_38 i⟩) fun u => ⟨Sum.inr (Sum.inr u.1), (hInrIff_2 u).2 u.2⟩
  have hφ : Function.Bijective φ := by
    refine ⟨?_, ?_⟩
    · rintro (i | u) (i' | u') h <;> simp [φ] at h ⊢
      · exact h
      · exact h
    · rintro ⟨i | k | t, hm⟩
      · exact ⟨Sum.inl i, rfl⟩
      · exact absurd hm (hInrIdentity_54 k)
      · exact ⟨Sum.inr ⟨t, (hInrIff_2 t).1 hm⟩, rfl⟩
  let e₀ := Equiv.ofBijective φ hφ
  have hsize : ∀ t, SizedImpl X (L + dimInProof a 1) T' (x' t) := by
    intro t
    have h := hESImpl a X (L + 1) K' (Fin 𝒢.s ⊕ (π ⊕ τ)) T₀ ρ' (MvPolynomial.X (Sum.inr (Sum.inr t))) matrixLog hcardImpl
      (by omega) hX finsuppSingle_53 (mvPolynomialInProof_78 (by omega) (by unfold size; exact Nat.one_le_two_pow) _) hetale
    rw [aeval_X] at h
    refine sizedInProof (by omega) (by simp only [dimInProof, pow_one]; omega)
      (sizedInProof_29 (g := fun t => eq (e₀.symm t)) (fun t t' h => e₀.symm.injective (eq.injective h))
        (fun t => ?_) h)
    rw [hTe]
    conv_rhs => rw [← e₀.apply_symm_apply t]
    generalize e₀.symm t = w
    rcases w with i | u <;> rfl
  have hAlgebraicIndependentIdentity_10 : AlgebraicIndependent ℚ T' := by
    have hs := AlgebraicIndependent.sumElim_comp 𝒢.basis.1 hind
    convert hs.comp (fun k => (eq.symm k).swap) (fun k k' h => eq.symm.injective (by simpa using congrArg Sum.swap h))
      using 1
    funext k
    simp only [T', Function.comp_apply]
    generalize eq.symm k = w
    rcases w with i | u <;> rfl
  have hbasis : IsTranscendenceBasis ℚ T' := by
    refine hAlgebraicIndependentIdentity_10.isTranscendenceBasis_iff_isAlgebraic.2
      (IntermediateField.isAlgebraic_adjoin_iff_top.mp ⟨fun f => ?_⟩)
    let M : Subfield K' := (algebraicClosure (IntermediateField.adjoin ℚ (Set.range T')) K').toSubfield
    have hK : ∀ f : 𝒢.K, algebraMap 𝒢.K K' f ∈ M := by
      intro f
      have hf : IsAlgebraic (IntermediateField.adjoin ℚ (Set.range 𝒢.T)) f :=
        (IntermediateField.isAlgebraic_adjoin_iff_top.mpr 𝒢.basis.isAlgebraic).isAlgebraic f
      refine mem_algebraicClosure_iff.2 (isAlgebraicInProof_22 (algebraMap 𝒢.K K') (fun y hy => ?_) hf)
      have hle : IntermediateField.adjoin ℚ (Set.range 𝒢.T) ≤
          intermediateFieldInProof_73 (algebraMap 𝒢.K K') (IntermediateField.adjoin ℚ (Set.range T')).toSubfield := by
        rw [IntermediateField.adjoin_le_iff]
        rintro _ ⟨i, rfl⟩
        exact IntermediateField.subset_adjoin _ _ ⟨eq (Sum.inl i), hTe _⟩
      exact hle hy
    have hN : IntermediateField.adjoin 𝒢.K (Set.range x') ≤ M.toIntermediateField hK := by
      rw [IntermediateField.adjoin_le_iff]
      rintro _ ⟨t, rfl⟩
      exact mem_algebraicClosure_iff.2 (isAlgebraicIntermediateField_27 hAlgebraicIndependentIdentity_10 (hsize t))
    exact mem_algebraicClosure_iff.1 (hN (htop ▸ IntermediateField.mem_top : f ∈ _))
  obtain ⟨D', -, hD'⟩ := hDE K' ⊥ (𝒢.s + U.card) T'
    ((Algebra.IsAlgebraic.isTranscendenceBasis_iff ℚ (⊥ : IntermediateField ℚ K')).mp hbasis)
  have hValuationIdentity : Subfield.closure (z'.A : Set K') = ⊤ := by
    have derivationInProof_134 : ∀ f : 𝒢.K, algebraMap 𝒢.K K' f ∈ Subfield.closure (z'.A : Set K') := by
      have hle : Subfield.closure (𝒢.z.A : Set 𝒢.K) ≤
          (Subfield.closure (z'.A : Set K')).comap (algebraMap 𝒢.K K') := by
        rw [Subfield.closure_le]
        intro f hf
        exact Subfield.subset_closure (hvalImpl f hf).1
      intro f
      have hf : f ∈ Subfield.closure (𝒢.z.A : Set 𝒢.K) := by rw [𝒢.mvPolynomialEqEval]; exact Subfield.mem_top f
      exact hle hf
    rw [eq_top_iff]
    intro f _
    have hf : f ∈ IntermediateField.adjoin 𝒢.K (Set.range x') := htop ▸ IntermediateField.mem_top
    have hle : (IntermediateField.adjoin 𝒢.K (Set.range x')).toSubfield ≤ Subfield.closure (z'.A : Set K') := by
      rw [IntermediateField.adjoin_toSubfield, Subfield.closure_le]
      rintro _ (⟨g, rfl⟩ | ⟨t, rfl⟩)
      · exact derivationInProof_134 g
      · exact Subfield.subset_closure (hxA t)
    exact hle hf
  let 𝒢' : Germ F :=
    { K := K', s := 𝒢.s + U.card, T := T', basis := hbasis, D := D', dual := hD', z := z', isLocal := hloc,
      mvPolynomialEqEval := hValuationIdentity, mem := sumCondition_5 }
  have hderiv : ∀ (k : Fin (𝒢.s + U.card)) (δ : Derivation ℚ 𝒢.K 𝒢.K),
      (∀ l, D' k (T' (eq (Sum.inl l))) = algebraMap 𝒢.K K' (δ (𝒢.T l))) →
      ∀ x, D' k (algebraMap 𝒢.K K' x) = algebraMap 𝒢.K K' (δ x) := by
    intro k δ hT x
    let d : Derivation ℚ 𝒢.K K' := (D' k).compAlgebraMap 𝒢.K - (Algebra.linearMap 𝒢.K K').compDer δ
    have hd : d = 0 := hDX 𝒢.K ⊥ K' (Fin 𝒢.s) 𝒢.T
      ((Algebra.IsAlgebraic.isTranscendenceBasis_iff ℚ (⊥ : IntermediateField ℚ 𝒢.K)).mp 𝒢.basis) d
      (fun y hy => by
        obtain ⟨q, rfl⟩ := IntermediateField.mem_bot.1 hy
        exact d.map_algebraMap q)
      (fun l => by
        have h := hT l
        simp only [hTe, y₀, Sum.elim_inl] at h
        simp [d, h])
    have h := congrArg (fun d' : Derivation ℚ 𝒢.K K' => d' x) hd
    simp only [d, Derivation.zero_apply] at h
    simpa [sub_eq_zero] using h
  let ε : 𝒢.EtaleCoordinatesCoordConstPrimesData 𝒢' :=
    { j := algebraMap 𝒢.K K'
      e := ⟨fun i => eq (Sum.inl i), fun i i' h => Sum.inl_injective (eq.injective h)⟩
      coord := fun i => hTe (Sum.inl i)
      val := fun x hx => ⟨(hvalImpl x hx).1, (hvalImpl x hx).2.trans (hz₀ x)⟩
      deriv := fun x => ⟨fun i => hderiv (eq (Sum.inl i)) (𝒢.D i) (fun l => by
          rw [hD', 𝒢.dual]
          by_cases h : i = l
          · subst h
            simp
          · have h' : eq (Sum.inl i) ≠ eq (Sum.inl l) := fun h' => h (Sum.inl_injective (eq.injective h'))
            simp [h, h']) x,
        fun k hk => by
          have h := hderiv k 0 (fun l => by
            have existsDenCast : k ≠ eq (Sum.inl l) := fun h' => hk ⟨l, h'.symm⟩
            simp [hD', existsDenCast]) x
          simpa using h⟩ }
  exact ⟨𝒢', ε, x', eq, fun t => ⟨⟨hxA t, hsize t⟩, (hx' t).2⟩, fun i => rfl, fun u => hTe (Sum.inr u),
    fun t ht => heq t ht⟩

end Arithmetic.V.SharpForm
