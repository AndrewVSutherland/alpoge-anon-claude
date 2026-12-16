module
public import P.EffectiveFunctionFields.BirationalPresentations.LiftCondition4

@[expose] public section

noncomputable section
namespace Arithmetic.CurveReduction.EffectiveFormImpl
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial Arithmetic.V.EffectiveForm
open Arithmetic.WittVectorMethod.RationalPointInProof (MatrixCoeffCarrier)

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type}

private def elimInr_76 (l : ι) : elimInr (fun _ : ι => 2) := ⟨(l, 0), Nat.two_pos⟩

private theorem elimInrIdentity_16 (l : ι) : (elimInr_76 l).1 = (l, 0) := rfl

private theorem depBound {γ γ' : ℝ} (h : γ ≤ γ') :
    submoduleDep p (fun _ : ι => 2) K 1 γ ≤ submoduleDep p _ K 1 γ' := fun _ hQ =>
  (depIffSupport (p := p)).2 fun a ha => ((depIffSupport (p := p)).1 hQ a ha).trans h

private theorem mulMemSubmodule_41 {S : Set (MatrixCoeffCarrier K 2 ι)} {Q A : MatrixCoeffCarrier K 2 ι} {b b' c : ℝ}
    (hQ : Q ∈ submoduleDep p _ K 1 c) (hc : b + c ≤ b') (hA : A ∈ Submodule.span K S * submoduleDep p _ K 1 b) :
    Q * A ∈ Submodule.span K S * submoduleDep p _ K 1 b' := by
  refine Submodule.mul_induction_on hA (fun m hm n hn => ?_) fun x y hx hy => ?_
  · rw [mul_left_comm]
    exact Submodule.mul_mem_mul hm (depBound (by linarith) (mulMemDep hQ hn))
  · rw [mul_add]
    exact add_mem hx hy

private theorem mulLeMulLeRflLe {κ : Type} (ρ : κ → MvPolynomial ι ℤ) {b b' : ℕ} (h : b ≤ b') :
    submoduleInProof_247 p K ρ b ≤ submoduleInProof_247 p K ρ b' :=
  mul_le_mul' le_rfl (depBound (by exact_mod_cast h))

private theorem coeffEqAeval_8 {S : Type} [CommRing S] [Algebra K S]
    (χ : MatrixCoeffCarrier K 2 ι →ₐ[K] S) (f : MvPolynomial ι ℤ) :
    χ ((wittVector_20 p K f).coeff 0) = aeval (fun l => χ (X (elimInr_76 l))) f := by
  have h := AlgHom.congr_fun (comp_aeval (aevalIdentity p (fun _ : ι => 2) K)
    ((χ.toRingHom.comp (WittVector.constantCoeff (p := p))).toIntAlgHom)) f
  refine h.trans (congrArg (aeval · f) (funext fun l => ?_))
  simp [aevalIdentity, elimInr_76]

private theorem coeffIdentity_292 (f f' : MvPolynomial ι ℤ) :
    (wittVector_20 p K (f * f')).coeff 0 =
      (wittVector_20 p K f).coeff 0 * (wittVector_20 p K f').coeff 0 := by
  have h := coeffEqAeval_8 (p := p) (AlgHom.id K (MatrixCoeffCarrier K 2 ι))
  simp only [AlgHom.id_apply] at h
  rw [h, h, h, map_mul]

private theorem valueEqZero_1120 (hComp : PrimeCharPCondition_42) [CharP K p] {κ : Type}
    {ρ : κ → MvPolynomial ι ℤ} {x : Pt p ι K} (hx : ∀ i, aeval x (ρ i) = 0) {b : ℕ}
    {A : MatrixCoeffCarrier K 2 ι} (hA : A ∈ submoduleInProof_247 p K ρ b) : ev K _ x A = 0 := by
  rw [submoduleInProof_247] at hA
  refine Submodule.mul_induction_on hA (fun m hm n _ => ?_) fun y z hy hz => by simp [hy, hz]
  rw [map_mul]
  induction hm using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨i, j, hj, rfl⟩ := hy
    simp [(hComp p K ι (ρ i)).2.2 K x j hj, hx i]
  | zero => simp
  | add y z _ _ hy hz => simp [add_mul, hy, hz]
  | smul a y _ hy => simp [mul_assoc, hy]

private theorem coeffMemSubmoduleDep_18 (hComp : PrimeCharPCondition_42) [CharP K p] (f : MvPolynomial ι ℤ) :
    (wittVector_20 p K f).coeff 0 ∈ submoduleDep p _ K 1 (f.totalDegree / p) := by
  simpa using ((hComp p K ι f).1 f.totalDegree 1 1 le_rfl zero_le_one fun _ => le_rfl).1

private theorem submoduleDepMembership_16 (hComp : PrimeCharPCondition_42) [CharP K p] (f : MvPolynomial ι ℤ) :
    mvPolynomialSubfield p K f ∈ submoduleDep p _ K 1 f.totalDegree := by
  have h := powMemDep (coeffMemSubmoduleDep_18 hComp (K := K) f) p
  rw [mvPolynomialSubfield]
  convert h using 1
  field_simp [(Fact.out : p.Prime).ne_zero]

section Local
variable [DecidableEq ι] (𝒟 : NormedAddCommGroupInnerProduct ι) (ξ : elimInr (fun _ : ι => 2) → K)

private def mvPolynomialInProof_792 : MvPolynomial 𝒟.T ℤ →+* K :=
  (aeval fun t : 𝒟.T => ξ (elimInr_76 t.1)).toRingHom

private def polynomialInProof_104 (v : elimInr (fun _ : ι => 2)) : Polynomial K :=
  if h : v.1.1 ∉ 𝒟.T ∧ v.1.2 = 0 then (𝒟.ν ⟨v.1.1, h.1⟩).map (mvPolynomialInProof_792 𝒟 ξ)
  else Polynomial.X - Polynomial.C (ξ v)

private def localIdeal : Ideal (MatrixCoeffCarrier K 2 ι) :=
  Ideal.span (Set.range fun v => Polynomial.aeval (X v) (polynomialInProof_104 𝒟 ξ v))

private def mvPolynomialInProof_404 : MatrixCoeffCarrier K 2 ι →ₐ[K] MatrixCoeffCarrier K 2 ι :=
  aeval fun v => if v.1.1 ∉ 𝒟.T ∧ v.1.2 = 0 then X v else C (ξ v)

private theorem mvPolynomialIdentity_489 (v : elimInr (fun _ : ι => 2)) :
    mvPolynomialInProof_404 𝒟 ξ (X v) = if v.1.1 ∉ 𝒟.T ∧ v.1.2 = 0 then X v else C (ξ v) :=
  aeval_X _ _

private theorem idealIdentity_128 (f : MatrixCoeffCarrier K 2 ι) :
    Ideal.Quotient.mk (localIdeal 𝒟 ξ) (mvPolynomialInProof_404 𝒟 ξ f) = Ideal.Quotient.mk (localIdeal 𝒟 ξ) f := by
  have h : (Ideal.Quotient.mkₐ K (localIdeal 𝒟 ξ)).comp (mvPolynomialInProof_404 𝒟 ξ) =
      Ideal.Quotient.mkₐ K (localIdeal 𝒟 ξ) := by
    refine algHom_ext fun v => ?_
    by_cases hvImpl : v.1.1 ∉ 𝒟.T ∧ v.1.2 = 0
    · simp [mvPolynomialIdentity_489, hvImpl]
    · simp only [AlgHom.comp_apply, mvPolynomialIdentity_489, hvImpl, ite_false, Ideal.Quotient.mkₐ_eq_mk]
      refine (Ideal.Quotient.eq.2 ?_).symm
      refine Ideal.subset_span ⟨v, ?_⟩
      simp [polynomialInProof_104, hvImpl]
  exact AlgHom.congr_fun h f

private theorem evalIdentity_222 (f : MatrixCoeffCarrier K 2 ι) : eval ξ (mvPolynomialInProof_404 𝒟 ξ f) = eval ξ f := by
  have h : (aeval ξ).comp (mvPolynomialInProof_404 𝒟 ξ) = aeval ξ := by
    refine algHom_ext fun v => ?_
    by_cases hvImpl : v.1.1 ∉ 𝒟.T ∧ v.1.2 = 0 <;> simp [mvPolynomialIdentity_489, hvImpl]
  simpa [coe_aeval_eq_eval] using AlgHom.congr_fun h f

private theorem mvPolynomialEqPolynomial_27 (q : Polynomial (MvPolynomial 𝒟.T ℤ)) (l : {l // l ∉ 𝒟.T}) :
    mvPolynomialInProof_404 𝒟 ξ ((wittVector_20 p K (evalAeval (fun i : 𝒟.T => X i.1) (X l.1) q)).coeff 0) =
      Polynomial.aeval (X (elimInr_76 l.1)) (q.map (mvPolynomialInProof_792 𝒟 ξ)) := by
  rw [coeffEqAeval_8, evalAeval, ← AlgHom.coe_toRingHom, Polynomial.hom_eval₂,
    Polynomial.aeval_def, Polynomial.eval₂_map]
  congr 1
  · refine ringHom_ext (fun n => by simp) fun t => ?_
    simp [mvPolynomialIdentity_489, mvPolynomialInProof_792, elimInrIdentity_16]
  · simp [mvPolynomialIdentity_489, elimInrIdentity_16, l.2]

private theorem polynomialEqMvPolynomial_19 (l : {l // l ∉ 𝒟.T}) :
    polynomialInProof_104 𝒟 ξ (elimInr_76 l.1) = (𝒟.ν l).map (mvPolynomialInProof_792 𝒟 ξ) :=
  dite_eq_left ⟨l.2, rfl⟩

private theorem polynomialIdentity_198 {v : elimInr (fun _ : ι => 2)} (hvImpl : ¬(v.1.1 ∉ 𝒟.T ∧ v.1.2 = 0)) :
    polynomialInProof_104 𝒟 ξ v = Polynomial.X - Polynomial.C (ξ v) :=
  dite_eq_right hvImpl

private theorem mvPolynomialEqPolynomial_33 [Fintype ι] :
    mvPolynomialInProof_404 𝒟 ξ ((wittVector_20 p K 𝒟.arithmeticEqMvPolynomial).coeff 0) =
      ∏ v, Polynomial.aeval (X v) (Polynomial.derivative (polynomialInProof_104 𝒟 ξ v)) := by
  have hl (l : {l // l ∉ 𝒟.T}) : mvPolynomialInProof_404 𝒟 ξ ((wittVector_20 p K
      (evalAeval (fun i : 𝒟.T => X i.1) (X l.1) (Polynomial.derivative (𝒟.ν l)))).coeff 0) =
      Polynomial.aeval (X (elimInr_76 l.1))
        (Polynomial.derivative (polynomialInProof_104 𝒟 ξ (elimInr_76 l.1))) := by
    rw [mvPolynomialEqPolynomial_27, polynomialEqMvPolynomial_19, Polynomial.derivative_map]
  have hinj : Set.InjOn (fun l : {l // l ∉ 𝒟.T} => elimInr_76 l.1)
      (Finset.univ : Finset {l // l ∉ 𝒟.T}) :=
    fun l _ l' _ h => Subtype.ext (congrArg (·.1.1) h)
  rw [coeffEqAeval_8, NormedAddCommGroupInnerProduct.arithmeticEqMvPolynomial, map_prod]
  rw [Finset.prod_congr rfl fun l _ => (coeffEqAeval_8 _ _).symm.trans (hl l)]
  rw [← Finset.prod_image (f := fun v => Polynomial.aeval (X v)
    (Polynomial.derivative (polynomialInProof_104 𝒟 ξ v))) hinj]
  refine Finset.prod_subset (Finset.subset_univ _) fun v _ hvImpl => ?_
  have hv' : ¬(v.1.1 ∉ 𝒟.T ∧ v.1.2 = 0) := by
    rintro ⟨h₁, h₂⟩
    refine hvImpl (Finset.mem_image.2 ⟨⟨v.1.1, h₁⟩, Finset.mem_univ _, Subtype.ext ?_⟩)
    exact Prod.ext rfl h₂.symm
  simp [polynomialIdentity_198 𝒟 ξ hv']

private def wittVector_106 (y : elimInr (fun _ : ι => 2) → K) (l : ι) : WittVector p K :=
  WittVector.mk p fun n => if h : n < 2 then y ⟨(l, n), h⟩ else 0

private theorem coeffIdentity_26 (hRoot : PrimeIsAlgClosedCondition_8) [IsAlgClosed K] [CharP K p]
    (hlead : ∀ l, mvPolynomialInProof_792 𝒟 ξ (𝒟.ν l).leadingCoeff ≠ 0) (y : elimInr (fun _ : ι => 2) → K)
    (hy : ∀ v, (polynomialInProof_104 𝒟 ξ v).eval (y v) = 0 ∧
      (Polynomial.derivative (polynomialInProof_104 𝒟 ξ v)).eval (y v) ≠ 0) :
    ∃ x : Pt p ι K, AevalCondition_7 (Set.range 𝒟.rel) x ∧
      ∀ v : elimInr (fun _ : ι => 2), v.1.1 ∈ 𝒟.T ∨ v.1.2 = 0 → (x v.1.1).coeff v.1.2 = y v := by
  have hAevalIdentity_60 (v : elimInr (fun _ : ι => 2)) (hvImpl : ¬(v.1.1 ∉ 𝒟.T ∧ v.1.2 = 0)) : y v = ξ v := by
    have h := (hy v).1
    rwa [polynomialIdentity_198 𝒟 ξ hvImpl, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
      sub_eq_zero] at h
  set φ : MvPolynomial 𝒟.T ℤ →+* WittVector p K :=
    (aeval fun t : 𝒟.T => wittVector_106 y t.1).toRingHom
  have hφ : WittVector.constantCoeff.comp φ = mvPolynomialInProof_792 𝒟 ξ := by
    refine ringHom_ext (fun n => by simp) fun t => ?_
    have h := hAevalIdentity_60 (elimInr_76 t.1) fun h => h.1 t.2
    simp only [RingHom.comp_apply, φ, mvPolynomialInProof_792, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
      aeval_X]
    exact h
  have hcoeff (q : Polynomial (MvPolynomial 𝒟.T ℤ)) (a : K) :
      (q.map φ).eval₂ WittVector.constantCoeff a = (q.map (mvPolynomialInProof_792 𝒟 ξ)).eval a := by
    rw [Polynomial.eval₂_map, hφ, Polynomial.eval_map]
  have oneLeExpExp (l : {l // l ∉ 𝒟.T}) :
      ∃ Y : WittVector p K, ((𝒟.ν l).map φ).eval Y = 0 ∧ Y.coeff 0 = y (elimInr_76 l.1) := by
    have hvImpl := hy (elimInr_76 l.1)
    rw [polynomialEqMvPolynomial_19] at hvImpl
    have h0 : (φ (𝒟.ν l).leadingCoeff).coeff 0 ≠ 0 := by
      change WittVector.constantCoeff (φ _) ≠ 0
      rw [← RingHom.comp_apply, hφ]
      exact hlead l
    refine hRoot p K _ _ ?_ ?_ ?_
    · rwa [Polynomial.leadingCoeff_map_of_leadingCoeff_ne_zero φ fun h => h0 (by simp [h])]
    · rw [hcoeff]
      exact hvImpl.1
    · rw [Polynomial.derivative_map, hcoeff, ← Polynomial.derivative_map]
      exact hvImpl.2
  choose Y hY hY0Impl using oneLeExpExp
  let x : Pt p ι K := fun l => if h : l ∈ 𝒟.T then wittVector_106 y l else Y ⟨l, h⟩
  refine ⟨x, ?_, ?_⟩
  · rintro _ ⟨l, rfl⟩
    have h := hY l
    rw [Polynomial.eval_map] at h
    rw [NormedAddCommGroupInnerProduct.rel, evalAeval, ← AlgHom.coe_toRingHom, Polynomial.hom_eval₂]
    convert h using 2
    · exact ringHom_ext (fun n => by simp) fun t => by simp [x, φ, t.2]
    · simp [x, l.2]
  · rintro ⟨⟨l, j⟩, hj⟩ hvImpl
    by_cases hl : l ∈ 𝒟.T
    · have hj' : j ≤ 1 := Nat.lt_succ_iff.mp hj
      simp [x, hl, wittVector_106, hj']
    · obtain rfl : j = 0 := hvImpl.resolve_left hl
      simp only [x, dite_eq_right hl]
      exact hY0Impl ⟨l, hl⟩

end Local

private theorem degreeOfBound_4 {σ : Type} [DecidableEq σ] (g : σ → MvPolynomial σ K) (w : σ)
    (k : ℕ) (hg : ∀ v, degreeOf w (g v) ≤ if v = w then k else 0) (f : MvPolynomial σ K) :
    degreeOf w (aeval g f) ≤ k * degreeOf w f := by
  conv_lhs => rw [f.as_sum]
  rw [map_sum]
  refine (degreeOf_sum_le _ _ _).trans (Finset.sup_le fun m hm => ?_)
  rw [aeval_monomial, algebraMap_eq, Finsupp.prod]
  calc degreeOf w (C (f.coeff m) * ∏ i ∈ m.support, g i ^ m i)
      ≤ ∑ i ∈ m.support, degreeOf w (g i ^ m i) :=
        (degreeOf_C_mul_le _ _ _).trans (degreeOf_prod_le _ _ _)
    _ ≤ ∑ i ∈ m.support, m i * (if i = w then k else 0) :=
        Finset.sum_le_sum fun i _ => (degreeOf_pow_le _ _ _).trans (Nat.mul_le_mul_left _ (hg i))
    _ ≤ k * m w := by
        simp only [mul_ite, mul_zero, Finset.sum_ite_eq']
        split_ifs <;> simp [mul_comm]
    _ ≤ k * degreeOf w f := Nat.mul_le_mul_left _ (monomial_le_degreeOf w hm)

private theorem boundedDegree {σ : Type} {P : MvPolynomial σ ℤ} {g g' : ℕ} (h : g ≤ g')
    (hP : Bounded g P) : Bounded g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right two_pos h)⟩

private theorem sizedInProof [Fintype ι] [DecidableEq ι] {𝒟 : NormedAddCommGroupInnerProduct ι} {g g' : ℕ} (h : g ≤ g')
    (hMinpolyIdentity_4 : 𝒟.SizedImpl g) : 𝒟.SizedImpl g' where
  card_le := hMinpolyIdentity_4.card_le.trans h
  bounded l := ⟨(hMinpolyIdentity_4.bounded l).1.trans h, fun k => boundedDegree h ((hMinpolyIdentity_4.bounded l).2 k)⟩
  pos := hMinpolyIdentity_4.pos
  boundedDegree_26 := boundedDegree h hMinpolyIdentity_4.boundedDegree_26
  hDvd_2 := hMinpolyIdentity_4.hDvd_2
  hLeadDivisibility := hMinpolyIdentity_4.hLeadDivisibility

private theorem powLeLog {G G' : ℕ → ℕ} (h : Lift G G') (g : ℕ) :
    G (3 * g + G g) + 2 * G g + (3 * g + G g) * G g + 3 * g +
      (2 * g + (3 * g + G g) * g + g * g) ≤ G' g ∧ 1 + (3 * g + G g) + 3 + g ≤ G' g := by
  obtain ⟨⟨hmono, hbig⟩, hitImpl⟩ := h
  have hsq (b : ℕ) : (b + 2) ^ 2 ≤ G b :=
    (Nat.pow_le_pow_right (by omega) (by omega)).trans (hbig b)
  have hle (b : ℕ) : b ≤ G b := by nlinarith [hsq b]
  have hga : 3 * g + 2 ≤ G g := by nlinarith [hsq g]
  have h4 : 3 * g + G g ≤ G (G g) := by nlinarith [hsq (G g)]
  have hc : G (3 * g + G g) ≤ G (G (G g)) := hmono h4
  have hac : G g ≤ G (G (G g)) := (hle _).trans (hmono (hle _))
  have hc4Impl : (G (G (G g)) + 2) ^ 4 ≤ G (G (G (G g))) :=
    (Nat.pow_le_pow_right (by omega) (by nlinarith [hle (G (G g))])).trans (hbig _)
  have hPowEqLeTrans_5 : G^[4] g ≤ G^[99] g :=
    Function.monotone_iterate_of_id_le (fun b => hle b) (by norm_num) g
  have hfin : G (G (G (G g))) ≤ G' g := hPowEqLeTrans_5.trans (hitImpl g)
  have h₁ : (3 * g + G g) * G g ≤ 2 * (G (G (G g)) * G (G (G g))) := by
    rw [← mul_assoc]; exact Nat.mul_le_mul (by omega) hac
  have h₂ : (3 * g + G g) * g ≤ 2 * (G (G (G g)) * G (G (G g))) := by
    rw [← mul_assoc]; exact Nat.mul_le_mul (by omega) (by omega)
  have h₃ : g * g ≤ G (G (G g)) * G (G (G g)) := Nat.mul_le_mul (by omega) (by omega)
  have h₄ : 8 * G (G (G g)) + 5 * (G (G (G g)) * G (G (G g))) + 4 ≤ (G (G (G g)) + 2) ^ 4 := by
    nlinarith
  constructor <;> omega

private theorem leadEqZero (hComp : PrimeCharPCondition_42) (hRoot : PrimeIsAlgClosedCondition_8)
    (hCompInProof_10 : IsAlgClosedPolynomialCondition) (hCompInProof_13 : PolynomialMvPolynomialCondition_17) [Fintype ι] [DecidableEq ι] {𝒟 : NormedAddCommGroupInnerProduct ι}
    [IsAlgClosed K] [CharP K p] (hpos : ∀ l, 0 < (𝒟.ν l).natDegree) (hjacImpl : 𝒟.arithmeticEqMvPolynomial ∣ 𝒟.E)
    {A' r c : MatrixCoeffCarrier K 2 ι}
    {N : Submodule K (MatrixCoeffCarrier K 2 ι)}
    (honeImpl : ∀ l ∉ 𝒟.T, A'.degreeOf ⟨(l, 1), Nat.one_lt_two⟩ = 0)
    (hvan : ∀ x : Pt p ι K, AevalConditionAevalCondition (Set.range 𝒟.rel) 𝒟.E x → ev K _ x A' = 0)
    (hdegImpl : ∀ l : {l // l ∉ 𝒟.T}, r.degreeOf ⟨(l.1, 0), Nat.two_pos⟩ < (𝒟.ν l).natDegree)
    (hr : c * (mvPolynomialSubfield p K 𝒟.E ^ 3 * A') - r ∈
      Submodule.span K (Set.range fun l => (wittVector_20 p K (𝒟.rel l)).coeff 0) * N) :
    (wittVector_20 p K 𝒟.lead).coeff 0 * r = 0 := by
  refine MvPolynomial.funext fun ξ => ?_
  rw [map_mul, map_zero]
  by_cases hξ : eval ξ ((wittVector_20 p K 𝒟.lead).coeff 0) = 0
  · rw [hξ, zero_mul]
  have hlead (l : {l // l ∉ 𝒟.T}) : mvPolynomialInProof_792 𝒟 ξ (𝒟.ν l).leadingCoeff ≠ 0 := by
    have hAevalIffEval : aeval (R := K) ξ ((wittVector_20 p K 𝒟.lead).coeff 0) ≠ 0 := hξ
    rw [coeffEqAeval_8, NormedAddCommGroupInnerProduct.lead, map_prod] at hAevalIffEval
    have h' := Finset.prod_ne_zero_iff.1 hAevalIffEval l (Finset.mem_univ _)
    rw [aeval_rename] at h'
    convert h' using 2
    simp only [mvPolynomialInProof_792, aeval_X]
    rfl
  set I := localIdeal 𝒟 ξ
  have hNeInProof (v : elimInr (fun _ : ι => 2)) : polynomialInProof_104 𝒟 ξ v ≠ 0 := by
    by_cases hvImpl : v.1.1 ∉ 𝒟.T ∧ v.1.2 = 0
    · obtain ⟨l, rfl⟩ : ∃ l : {l // l ∉ 𝒟.T}, v = elimInr_76 l.1 :=
        ⟨⟨v.1.1, hvImpl.1⟩, Subtype.ext (Prod.ext rfl hvImpl.2)⟩
      refine Polynomial.ne_zero_of_natDegree_gt (n := 0) ?_
      rw [polynomialEqMvPolynomial_19, Polynomial.natDegree_map_of_leadingCoeff_ne_zero _ (hlead _)]
      exact hpos l
    · rw [polynomialIdentity_198 𝒟 ξ hvImpl]
      exact Polynomial.X_sub_C_ne_zero _
  have hAevalIdentity_16 (y : elimInr (fun _ : ι => 2) → K)
      (hy : ∀ v, (polynomialInProof_104 𝒟 ξ v).eval (y v) = 0 ∧
        (Polynomial.derivative (polynomialInProof_104 𝒟 ξ v)).eval (y v) ≠ 0) :
      eval y (mvPolynomialSubfield p K 𝒟.E * A') = 0 := by
    obtain ⟨x, hx0, hxy⟩ := coeffIdentity_26 𝒟 ξ hRoot hlead y hy
    have hE : eval y (mvPolynomialSubfield p K 𝒟.E) = ((aeval x 𝒟.E).coeff 0) ^ p := by
      rw [← (hComp p K ι 𝒟.E).2.2 K x 0 Nat.two_pos, mvPolynomialSubfield, map_pow]
      congr 1
      have h₁ := coeffEqAeval_8 (p := p) (aeval (R := K) y) 𝒟.E
      have h₂ := coeffEqAeval_8 (p := p) (ev K (fun _ : ι => 2) x) 𝒟.E
      refine (h₁.trans ?_).trans h₂.symm
      refine congrArg (aeval · 𝒟.E) (funext fun l => ?_)
      simp only [ev, aeval_X]
      exact (hxy _ (Or.inr rfl)).symm
    have hA : eval y A' = ev K _ x A' := by
      change eval₂ (RingHom.id K) y A' = eval₂ (RingHom.id K) (fun v => (x v.1.1).coeff v.1.2) A'
      refine eval₂_congr _ _ _ fun {v m} hvImpl hm => (hxy v ?_).symm
      by_contra hcon
      simp only [not_or] at hcon
      obtain ⟨⟨l, j⟩, hj⟩ := v
      obtain rfl : j = 1 := by simp only at hcon hj; omega
      have h₁ := monomial_le_degreeOf ⟨(l, 1), hj⟩ (mem_support_iff.2 hm)
      have h₂ := honeImpl l hcon.1
      have h₃ := Finsupp.mem_support_iff.1 hvImpl
      omega
    rw [map_mul, hE, hA]
    by_cases hE0 : (aeval x 𝒟.E).coeff 0 = 0
    · rw [hE0, zero_pow (Fact.out : p.Prime).ne_zero, zero_mul]
    · rw [hvan x ⟨hx0, hE0⟩, mul_zero]
  have hSR := hCompInProof_10 K _ (polynomialInProof_104 𝒟 ξ) (mvPolynomialSubfield p K 𝒟.E * A') hNeInProof hAevalIdentity_16
  have hJImpl : Ideal.Quotient.mk I ((wittVector_20 p K 𝒟.arithmeticEqMvPolynomial).coeff 0) ^ 2 *
      Ideal.Quotient.mk I (mvPolynomialSubfield p K 𝒟.E * A') = 0 := by
    rw [← idealIdentity_128, mvPolynomialEqPolynomial_33, ← map_pow, ← map_mul, Ideal.Quotient.eq_zero_iff_mem]
    exact hSR
  obtain ⟨d, hd⟩ := hjacImpl
  obtain ⟨k, hk⟩ : ∃ k, p = k + 1 :=
    ⟨p - 1, (Nat.sub_add_cancel (Fact.out : p.Prime).one_lt.le).symm⟩
  have hB : mvPolynomialSubfield p K 𝒟.E ^ 3 * A' ∈ I := by
    set a := (wittVector_20 p K 𝒟.arithmeticEqMvPolynomial).coeff 0
    set b := (wittVector_20 p K d).coeff 0
    have hEqInProof_34 : mvPolynomialSubfield p K 𝒟.E = (a * b) ^ (k + 1) := by
      rw [mvPolynomialSubfield, hd, coeffIdentity_292, ← hk]
    have h : ((a * b) ^ (k + 1)) ^ 3 * A' =
        a ^ 2 * ((a * b) ^ (k + 1) * A') * (a ^ (2 * k) * b ^ (2 * (k + 1))) := by ring
    rw [← Ideal.Quotient.eq_zero_iff_mem, hEqInProof_34, h, map_mul, map_mul, map_pow, ← hEqInProof_34, hJImpl, zero_mul]
  have hrel (l : {l // l ∉ 𝒟.T}) : (wittVector_20 p K (𝒟.rel l)).coeff 0 ∈ I := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, ← idealIdentity_128, Ideal.Quotient.eq_zero_iff_mem]
    have h := mvPolynomialEqPolynomial_27 (p := p) 𝒟 ξ (𝒟.ν l) l
    rw [← polynomialEqMvPolynomial_19] at h
    change mvPolynomialInProof_404 𝒟 ξ ((wittVector_20 p K (evalAeval _ _ (𝒟.ν l))).coeff 0) ∈ I
    rw [h]
    exact Ideal.subset_span ⟨_, rfl⟩
  have hspanImpl : Submodule.span K (Set.range fun l => (wittVector_20 p K (𝒟.rel l)).coeff 0) * N ≤
      I.restrictScalars K := by
    refine Submodule.mul_le.2 fun m hm n _ => I.mul_mem_right n ?_
    refine (Submodule.span_le (p := I.restrictScalars K)).2 ?_ hm
    rintro _ ⟨l, rfl⟩
    exact hrel l
  have hCircleMapIdentity_2 : r ∈ I := by
    have h := I.sub_mem (I.mul_mem_left c hB) (hspanImpl hr)
    rwa [sub_sub_cancel] at h
  have hfr : mvPolynomialInProof_404 𝒟 ξ r ∈ I := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, idealIdentity_128, Ideal.Quotient.eq_zero_iff_mem]
    exact hCircleMapIdentity_2
  have hred (v : elimInr (fun _ : ι => 2)) :
      (mvPolynomialInProof_404 𝒟 ξ r).degreeOf v < (polynomialInProof_104 𝒟 ξ v).natDegree := by
    have hle := degreeOfBound_4 (fun u => if u.1.1 ∉ 𝒟.T ∧ u.1.2 = 0 then X u else C (ξ u)) v
      (if v.1.1 ∉ 𝒟.T ∧ v.1.2 = 0 then 1 else 0) ?_ r
    · by_cases hvImpl : v.1.1 ∉ 𝒟.T ∧ v.1.2 = 0
      · rw [ite_eq_left hvImpl, one_mul] at hle
        obtain ⟨l, rfl⟩ : ∃ l : {l // l ∉ 𝒟.T}, v = elimInr_76 l.1 :=
          ⟨⟨v.1.1, hvImpl.1⟩, Subtype.ext (Prod.ext rfl hvImpl.2)⟩
        rw [polynomialEqMvPolynomial_19, Polynomial.natDegree_map_of_leadingCoeff_ne_zero _ (hlead l)]
        exact hle.trans_lt (hdegImpl l)
      · rw [ite_eq_right hvImpl, zero_mul] at hle
        rw [polynomialIdentity_198 𝒟 ξ hvImpl, Polynomial.natDegree_X_sub_C]
        exact hle.trans_lt one_pos
    · intro u
      by_cases hu : u.1.1 ∉ 𝒟.T ∧ u.1.2 = 0
      · rw [ite_eq_left hu, degreeOf_X]
        by_cases huv : u = v
        · subst huv
          simp [hu]
        · simp [huv, Ne.symm huv]
      · rw [ite_eq_right hu, degreeOf_C]
        exact Nat.zero_le _
  have hzeroImpl := hCompInProof_13 K _ (polynomialInProof_104 𝒟 ξ) (mvPolynomialInProof_404 𝒟 ξ r) hfr hred
  rw [← evalIdentity_222 𝒟 ξ r, hzeroImpl, map_zero, mul_zero]

theorem hCompHRoot : LiftCondition_96 := by
  intro hComp hRoot hCompInProof_10 hCompInProof_13 G G' liftInProof_39 weierstrassPInProof_13 hOne leOfDvd_2 ι _ _ 𝒟 g hg
  obtain ⟨hsize, hexpImpl⟩ := powLeLog liftInProof_39 g
  set g₁ := 3 * g + G g with hg₁
  refine ⟨1 + g₁ + 3 + g, hexpImpl, fun p _ K _ _ _ A hA hvan => ?_⟩
  have hp := (Fact.out : p.Prime)
  by_cases hE0 : 𝒟.E = 0
  · have h : mvPolynomialSubfield p K 𝒟.E = 0 := by simp [hE0, mvPolynomialSubfield, wittVector_20, hp.ne_zero]
    rw [h, zero_pow (by omega), zero_mul]
    exact zero_mem _
  obtain ⟨-, -, -, hHComp_4⟩ := weierstrassPInProof_13 ι 𝒟 g hg
  obtain ⟨A', hHA_2, hHA_5, hA'⟩ := hOne ι 𝒟 g hg p K A hA
  have hdivImpl (f : MvPolynomial ι ℤ) {b : ℕ} (hf : f.totalDegree ≤ b) :
      (wittVector_20 p K f).coeff 0 ∈ submoduleDep p _ K 1 b :=
    depBound ((div_le_self (Nat.cast_nonneg _) (by exact_mod_cast hp.one_lt.le)).trans
      (by exact_mod_cast hf)) (coeffMemSubmoduleDep_18 hComp f)
  have hEqInProof_34 (f : MvPolynomial ι ℤ) {b : ℕ} (hf : f.totalDegree ≤ b) :
      mvPolynomialSubfield p K f ∈ submoduleDep p _ K 1 b :=
    depBound (by exact_mod_cast hf) (submoduleDepMembership_16 hComp f)
  have hE := hEqInProof_34 𝒟.E hg.boundedDegree_26.1
  have hB : mvPolynomialSubfield p K 𝒟.E ^ 3 * A' ∈ submoduleDep p _ K 1 g₁ :=
    depBound (le_of_eq (by push_cast [g₁]; ring)) (mulMemDep (powMemDep hE 3) hHA_2)
  obtain ⟨r, hReflectEqNatDegreeReflectLe, hr⟩ := leOfDvd_2 ι 𝒟 g₁ (sizedInProof (by omega) hg) p K _ hB
  have hAevalIdentity_25 (x : Pt p ι K) (hx : AevalConditionAevalCondition (Set.range 𝒟.rel) 𝒟.E x) : ev K _ x A' = 0 := by
    have h := valueEqZero_1120 hComp (fun i => hx.1 _ ⟨i, rfl⟩) hA'
    rwa [map_sub, map_mul, hvan x hx, mul_zero, zero_sub, neg_eq_zero] at h
  have hkeyImpl := leadEqZero hComp hRoot hCompInProof_10 hCompInProof_13 hg.pos hg.hDvd_2 hHA_5
    hAevalIdentity_25 hReflectEqNatDegreeReflectLe hr
  have hL0Impl := hdivImpl 𝒟.lead hHComp_4.1
  have hLbImpl := hEqInProof_34 𝒟.lead hHComp_4.1
  have h₁ : (wittVector_20 p K 𝒟.lead).coeff 0 * (mvPolynomialSubfield p K 𝒟.lead ^ g₁ *
      (mvPolynomialSubfield p K 𝒟.E ^ 3 * A')) ∈ submoduleInProof_247 p K 𝒟.rel (G g₁ + G g) := by
    have h := mulMemSubmodule_41 (b' := ((G g₁ + G g : ℕ) : ℝ)) hL0Impl (by push_cast; rfl) hr
    rw [mul_sub, hkeyImpl, sub_zero] at h
    refine mul_le_mul' (Submodule.span_mono ?_) le_rfl h
    rintro _ ⟨l, rfl⟩
    exact ⟨l, 0, Nat.two_pos, rfl⟩
  have hM : (wittVector_20 p K 𝒟.lead).coeff 0 * mvPolynomialSubfield p K 𝒟.lead ^ g₁ * mvPolynomialSubfield p K 𝒟.E ^ 3 ∈
      submoduleDep p _ K 1 ((G g + g₁ * G g + 3 * g : ℕ) : ℝ) :=
    depBound (le_of_eq (by push_cast; ring)) (mulMemDep (mulMemDep hL0Impl (powMemDep hLbImpl g₁)) (powMemDep hE 3))
  have h₂ := mulMemSubmodule_41 (b' := ((G g + (G g + g₁ * G g + 3 * g) : ℕ) : ℝ)) hM
    (by push_cast; rfl) hA'
  have h₃ : (wittVector_20 p K 𝒟.lead).coeff 0 * mvPolynomialSubfield p K 𝒟.lead ^ g₁ * mvPolynomialSubfield p K 𝒟.E ^ 3 *
      mvPolynomialSubfield p K 𝒟.arithmeticEqMvPolynomial ^ g * A ∈ submoduleInProof_247 p K 𝒟.rel (G g₁ + 2 * G g + g₁ * G g + 3 * g) := by
    have h := add_mem (mulLeMulLeRflLe (p := p) (K := K) 𝒟.rel
      (show G g + (G g + g₁ * G g + 3 * g) ≤ G g₁ + 2 * G g + g₁ * G g + 3 * g by omega) h₂)
      (mulLeMulLeRflLe 𝒟.rel (show G g₁ + G g ≤ G g₁ + 2 * G g + g₁ * G g + 3 * g by omega) h₁)
    convert h using 1
    ring
  obtain ⟨c₁, hc₁⟩ := hg.hLeadDivisibility
  obtain ⟨c₂, hc₂⟩ := hg.hDvd_2
  have hdegImpl (f f' : MvPolynomial ι ℤ) (h : 𝒟.E = f * f') : f'.totalDegree ≤ g := by
    have h' := totalDegree_mul_of_isDomain (left_ne_zero_of_mul (h ▸ hE0))
      (right_ne_zero_of_mul (h ▸ hE0))
    rw [← h] at h'
    have := hg.boundedDegree_26.1
    omega
  have hpowImpl : (wittVector_20 p K 𝒟.E).coeff 0 ^ (p - 1) ∈ submoduleDep p _ K 1 g := by
    refine depBound ?_ (powMemDep (coeffMemSubmoduleDep_18 hComp 𝒟.E) (p - 1))
    have hd : (𝒟.E.totalDegree : ℝ) ≤ g := by exact_mod_cast hg.boundedDegree_26.1
    calc ((p - 1 : ℕ) : ℝ) * (𝒟.E.totalDegree / p) ≤ p * (𝒟.E.totalDegree / p) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le p 1) (by positivity)
      _ ≤ g := by rwa [mul_div_cancel₀ _ (by exact_mod_cast hp.ne_zero)]
  have hQ : (wittVector_20 p K c₁).coeff 0 * (wittVector_20 p K 𝒟.E).coeff 0 ^ (p - 1) *
      mvPolynomialSubfield p K c₁ ^ g₁ * mvPolynomialSubfield p K c₂ ^ g ∈ submoduleDep p _ K 1 ((2 * g + g₁ * g + g * g : ℕ) : ℝ) :=
    depBound (le_of_eq (by push_cast; ring)) (mulMemDep (mulMemDep (mulMemDep
      (hdivImpl c₁ (hdegImpl _ _ hc₁)) hpowImpl) (powMemDep (hEqInProof_34 c₁ (hdegImpl _ _ hc₁)) g₁))
      (powMemDep (hEqInProof_34 c₂ (hdegImpl _ _ hc₂)) g))
  have hCoeffMemExpBound : mvPolynomialSubfield p K 𝒟.E = (wittVector_20 p K 𝒟.lead).coeff 0 *
      ((wittVector_20 p K c₁).coeff 0 * (wittVector_20 p K 𝒟.E).coeff 0 ^ (p - 1)) := by
    rw [← mul_assoc, ← coeffIdentity_292, ← hc₁, ← pow_succ',
      Nat.sub_add_cancel hp.one_lt.le, mvPolynomialSubfield]
  have monicInProof_35 : mvPolynomialSubfield p K 𝒟.E = mvPolynomialSubfield p K 𝒟.lead * mvPolynomialSubfield p K c₁ := by
    simp only [mvPolynomialSubfield]
    rw [hc₁, coeffIdentity_292, mul_pow]
  have hMonoIdentity : mvPolynomialSubfield p K 𝒟.E = mvPolynomialSubfield p K 𝒟.arithmeticEqMvPolynomial * mvPolynomialSubfield p K c₂ := by
    simp only [mvPolynomialSubfield]
    rw [hc₂, coeffIdentity_292, mul_pow]
  have hsplit : mvPolynomialSubfield p K 𝒟.E ^ (1 + g₁ + 3 + g) * A =
      ((wittVector_20 p K c₁).coeff 0 * (wittVector_20 p K 𝒟.E).coeff 0 ^ (p - 1) *
        mvPolynomialSubfield p K c₁ ^ g₁ * mvPolynomialSubfield p K c₂ ^ g) *
      ((wittVector_20 p K 𝒟.lead).coeff 0 * mvPolynomialSubfield p K 𝒟.lead ^ g₁ * mvPolynomialSubfield p K 𝒟.E ^ 3 *
        mvPolynomialSubfield p K 𝒟.arithmeticEqMvPolynomial ^ g * A) := by
    calc mvPolynomialSubfield p K 𝒟.E ^ (1 + g₁ + 3 + g) * A =
        ((wittVector_20 p K 𝒟.lead).coeff 0 *
          ((wittVector_20 p K c₁).coeff 0 * (wittVector_20 p K 𝒟.E).coeff 0 ^ (p - 1))) *
          (mvPolynomialSubfield p K 𝒟.lead * mvPolynomialSubfield p K c₁) ^ g₁ * mvPolynomialSubfield p K 𝒟.E ^ 3 *
          (mvPolynomialSubfield p K 𝒟.arithmeticEqMvPolynomial * mvPolynomialSubfield p K c₂) ^ g * A := by
          rw [← hCoeffMemExpBound, ← monicInProof_35, ← hMonoIdentity]
          ring
      _ = _ := by ring
  rw [hsplit]
  exact mulLeMulLeRflLe 𝒟.rel hsize (mulMemSubmodule_41 hQ (by push_cast; rfl) h₃)

end Arithmetic.CurveReduction.EffectiveFormImpl
