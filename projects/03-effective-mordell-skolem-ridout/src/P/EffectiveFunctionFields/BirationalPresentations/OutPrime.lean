import P.EffectiveFunctionFields.BirationalPresentations.LiftCondition4
import P.NumberFieldHouses.HomogeneousProjections.WittStructureIntWittAdd

noncomputable section
namespace Arithmetic.CurveReduction.EffectiveFormImpl
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial Arithmetic.V.EffectiveForm
open Arithmetic.WittVectorMethod.RationalPointInProof (MatrixCoeffCarrier)

section Witt
variable {p : ℕ} [Fact p.Prime] {R : Type} [CommRing R]

private theorem evalEqZero_171 (x : WittVector p R) :
    eval₂Hom (Int.castRingHom R) ![x.coeff 0, 0] (Arithmetic.D.mvPolynomialInProof_182 p) = 0 := by
  have h := Arithmetic.D.coeffIdentity_13 p x 0
  simp only [add_zero, WittVector.zero_coeff] at h
  linear_combination -h

private theorem evalIdentity_226 [CharP R p] (P : Polynomial (WittVector p R))
    (θ : WittVector p R) :
    (P.eval θ).coeff 1 = (P.eval (WittVector.teichmuller p (θ.coeff 0))).coeff 1 +
      (P.derivative.eval θ).coeff 0 ^ p * θ.coeff 1 := by
  have hp0 : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  obtain ⟨e, he⟩ : ∃ e, e = WittVector.teichmuller p (θ.coeff 0) := ⟨_, rfl⟩
  rw [← he]
  have he0 : e.coeff 0 = θ.coeff 0 := by rw [he, WittVector.teichmuller_coeff_zero]
  have he1 : e.coeff 1 = 0 := by rw [he, WittVector.teichmuller_coeff_pos p _ 1 one_pos]
  have listHeightLog : (θ - e).coeff 0 = 0 := by
    simp only [← WittVector.constantCoeff_apply, map_sub]
    simp only [WittVector.constantCoeff_apply, he0, sub_self]
  have hh1Impl : (θ - e).coeff 1 = θ.coeff 1 := by
    have h := Arithmetic.D.coeffIdentity_13 p e (θ - e)
    rw [add_sub_cancel, listHeightLog, evalEqZero_171, he1] at h
    linear_combination -h
  have hd : (P.derivative.eval e).coeff 0 = (P.derivative.eval θ).coeff 0 := by
    simp only [← WittVector.constantCoeff_apply, ← Polynomial.eval₂_at_apply]
    simp only [WittVector.constantCoeff_apply, he0]
  obtain ⟨k, hk⟩ := Polynomial.binomExpansion P e (θ - e)
  rw [add_sub_cancel] at hk
  have hb0Impl : (P.derivative.eval e * (θ - e)).coeff 0 = 0 := by
    rw [WittVector.mul_coeff_zero, listHeightLog, mul_zero]
  have hb1 : (P.derivative.eval e * (θ - e)).coeff 1 =
      (P.derivative.eval θ).coeff 0 ^ p * θ.coeff 1 := by
    rw [Arithmetic.D.powerSeriesIdentity_3, listHeightLog, hh1Impl, hd, zero_pow hp0, zero_mul, add_zero]
  have hk0Impl : (k * (θ - e) ^ 2).coeff 0 = 0 := by
    rw [WittVector.mul_coeff_zero, pow_two, WittVector.mul_coeff_zero, listHeightLog, zero_mul, mul_zero]
  have hk1Impl : (k * (θ - e) ^ 2).coeff 1 = 0 := by
    rw [Arithmetic.D.powerSeriesIdentity_3, pow_two, Arithmetic.D.powerSeriesIdentity_3, WittVector.mul_coeff_zero, listHeightLog]
    simp [hp0]
  rw [hk, Arithmetic.D.coeffIdentity_13, hk1Impl, hk0Impl, evalEqZero_171, Arithmetic.D.coeffIdentity_13, hb0Impl,
    evalEqZero_171, hb1]
  ring

variable {L : Type} (A : Subring R)

private theorem aevalMemA_2 {x : L → R} (hx : ∀ l, x l ∈ A) (F : MvPolynomial L ℤ) :
    aeval x F ∈ A := by
  induction F using MvPolynomial.induction_on with
  | C a => simp
  | add f g hf hg => simpa using A.add_mem hf hg
  | mul_X f l hf => simpa using A.mul_mem hf (hx l)

private theorem aevalMemA_3 {x : L → WittVector p R} (hx : ∀ l j, (x l).coeff j ∈ A)
    (F : MvPolynomial L ℤ) (j : ℕ) : (aeval x F).coeff j ∈ A := by
  let y : L → WittVector p A := fun l ↦ WittVector.mk p fun j ↦ ⟨(x l).coeff j, hx l j⟩
  have hy : x = fun l ↦ WittVector.map A.subtype (y l) := by
    funext l
    ext j
    simp [y, WittVector.map_coeff]
  have h : aeval x F = WittVector.map A.subtype (aeval y F) := by
    rw [hy]
    exact (DFunLike.congr_fun (comp_aeval y (WittVector.map (p := p) A.subtype).toIntAlgHom) F).symm
  rw [h, WittVector.map_coeff]
  exact ((aeval y F).coeff j).2

private theorem wittVectorMemDep {t : R} (ht : t ∈ A) (j : ℕ) :
    (WittVector.teichmuller p t).coeff j ∈ A := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · rwa [WittVector.teichmuller_coeff_zero]
  · rw [WittVector.teichmuller_coeff_pos p t j hj]
    exact A.zero_mem

private theorem powerSeriesEqAeval_2 (x : L → WittVector p R) (F : MvPolynomial L ℤ) :
    (aeval x F).coeff 0 = aeval (fun l ↦ (x l).coeff 0) F := by
  rw [← WittVector.constantCoeff_apply]
  exact DFunLike.congr_fun (comp_aeval x (WittVector.constantCoeff (p := p) (R := R)).toIntAlgHom) F

end Witt


section EtaleCoordinates
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {ι : Type}

private def elimInr_75 (T : Finset ι) : Set (elimInr fun _ : ι ↦ 2) := {v | v.1.1 ∈ T ∨ v.1.2 = 0}

omit [Fact p.Prime] in
private theorem aevalIdentityEqZero (l : ι) (j : ℕ) (hj : j < 2) :
    (aevalIdentity p (fun _ : ι ↦ 2) K l).coeff j = X ⟨(l, j), hj⟩ := by
  rw [aevalIdentity, WittVector.coeff_mk, dite_eq_left_of_eq_true (eq_true hj)]

omit [Fact p.Prime] in
private theorem aevalIdentityMemSupported_2 {T : Finset ι} {l : ι} (hl : l ∈ T) (j : ℕ) :
    (aevalIdentity p (fun _ : ι ↦ 2) K l).coeff j ∈ supported K (elimInr_75 T) := by
  rw [aevalIdentity, WittVector.coeff_mk]
  split_ifs
  · exact X_mem_supported.2 (Or.inl hl)
  · exact zero_mem _

private theorem aevalIdentity_334 {T : Finset ι} {R : Type} [CommRing R] (x : ι → R) (l : ι)
    (q : Polynomial (MvPolynomial T ℤ)) :
    aeval x (evalAeval (fun i : T ↦ (X i.1 : MvPolynomial ι ℤ)) (X l) q) =
      (q.map (aeval fun i : T ↦ x i.1).toRingHom).eval (x l) := by
  rw [evalAeval, Polynomial.eval_map]
  change (aeval x).toRingHom (q.eval₂ _ _) = _
  rw [Polynomial.hom_eval₂]
  congr 1
  · exact RingHom.ext fun F ↦ by
      induction F using MvPolynomial.induction_on <;> simp_all
  · exact aeval_X _ _

private theorem supportedMembership_6 (T : Finset ι) (f : MvPolynomial ι ℤ) :
    mvPolynomialSubfield p K f ∈ supported K (elimInr_75 T) := by
  rw [mvPolynomialSubfield, wittVector_20, powerSeriesEqAeval_2]
  refine Subalgebra.pow_mem _ (aevalMemA_2 (supported K _).toSubring (fun l ↦ ?_) f) p
  rw [aevalIdentityEqZero p K l 0 two_pos]
  exact X_mem_supported.2 (Or.inr rfl)

private theorem relMemSupported [CharP K p] (𝒟 : NormedAddCommGroupInnerProduct ι)
    (v : elimInr fun _ : ι ↦ 2) (hvImpl : v.1.1 ∉ 𝒟.T) (h1 : v.1.2 = 1) :
    (wittVector_20 p K (𝒟.rel ⟨v.1.1, hvImpl⟩)).coeff 1 - mvPolynomialSubfield p K (evalAeval
      (fun i : 𝒟.T ↦ X i.1) (X v.1.1) (Polynomial.derivative (𝒟.ν ⟨v.1.1, hvImpl⟩))) * X v ∈
      supported K (elimInr_75 𝒟.T) := by
  classical
  obtain ⟨⟨l, j⟩, hj⟩ := v
  dsimp only at hvImpl h1 ⊢
  subst h1
  have hrel : wittVector_20 p K (𝒟.rel ⟨l, hvImpl⟩) = ((𝒟.ν ⟨l, hvImpl⟩).map
      (aeval fun i : 𝒟.T ↦ aevalIdentity p (fun _ : ι ↦ 2) K i.1).toRingHom).eval
        (aevalIdentity p (fun _ : ι ↦ 2) K l) := aevalIdentity_334 _ _ _
  rw [hrel, mvPolynomialSubfield, wittVector_20, aevalIdentity_334, ← Polynomial.derivative_map,
    ← aevalIdentityEqZero p K l 1 one_lt_two, evalIdentity_226, add_sub_cancel_right]
  set t := WittVector.teichmuller p ((aevalIdentity p (fun _ : ι ↦ 2) K l).coeff 0)
  let y : ι → WittVector p (MatrixCoeffCarrier K 2 ι) := fun i ↦
    if i = l then t else if i ∈ 𝒟.T then aevalIdentity p (fun _ : ι ↦ 2) K i else 0
  have hT : (fun i : 𝒟.T ↦ y i.1) = fun i ↦ aevalIdentity p (fun _ : ι ↦ 2) K i.1 :=
    funext fun i ↦ by simp [y, ne_of_mem_of_not_mem i.2 hvImpl, i.2]
  have hy : ((𝒟.ν ⟨l, hvImpl⟩).map (aeval fun i : 𝒟.T ↦ aevalIdentity p (fun _ : ι ↦ 2) K i.1).toRingHom).eval t =
      aeval y (𝒟.rel ⟨l, hvImpl⟩) := by
    rw [NormedAddCommGroupInnerProduct.rel, aevalIdentity_334, hT]
    simp [y]
  rw [hy]
  refine aevalMemA_3 (supported K _).toSubring (fun i k ↦ ?_) _ 1
  simp only [y]
  split_ifs with hl hT'
  · refine wittVectorMemDep _ ?_ k
    rw [aevalIdentityEqZero p K l 0 two_pos]
    exact X_mem_supported.2 (Or.inr rfl)
  · exact aevalIdentityMemSupported_2 p K hT' k
  · simp

end EtaleCoordinates


section Degrees
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type}

private theorem evalAevalLeMul {T : Finset ι} (l : ι) {q : Polynomial (MvPolynomial T ℤ)}
    {g : ℕ} (hq : q.natDegree ≤ g) (hc : ∀ k, (q.coeff k).totalDegree ≤ g) :
    (evalAeval (fun i : T ↦ (X i.1 : MvPolynomial ι ℤ)) (X l) q).totalDegree ≤ 2 * g := by
  rw [evalAeval, Polynomial.eval₂_eq_sum_range]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun k hk ↦ ?_)
  have hk : k ≤ g := by have := Finset.mem_range.1 hk; omega
  have h1 : ((aeval fun i : T ↦ (X i.1 : MvPolynomial ι ℤ)).toRingHom (q.coeff k)).totalDegree ≤
      g := by
    have e (F : MvPolynomial T ℤ) : (aeval fun i : T ↦ (X i.1 : MvPolynomial ι ℤ)).toRingHom F =
        rename Subtype.val F := by
      induction F using MvPolynomial.induction_on <;> simp_all
    rw [e]
    exact (totalDegree_rename_le _ _).trans (hc k)
  have h2 : ((X l : MvPolynomial ι ℤ) ^ k).totalDegree ≤ k :=
    (totalDegree_pow _ _).trans (by simp [totalDegree_X])
  calc _ ≤ _ := totalDegree_mul _ _
    _ ≤ g + k := add_le_add h1 h2
    _ ≤ 2 * g := by omega

private theorem polynomialBound_55 {T : Type} {q : Polynomial (MvPolynomial T ℤ)} {g : ℕ}
    (hq : q.natDegree ≤ g) (hc : ∀ k, (q.coeff k).totalDegree ≤ g) :
    (Polynomial.derivative q).natDegree ≤ g ∧
      ∀ k, ((Polynomial.derivative q).coeff k).totalDegree ≤ g := by
  refine ⟨(Polynomial.natDegree_derivative_le q).trans (by omega), fun k ↦ ?_⟩
  rw [Polynomial.coeff_derivative]
  have h : ((k : MvPolynomial T ℤ) + 1).totalDegree = 0 := by
    rw [show ((k : MvPolynomial T ℤ) + 1) = C ((k : ℤ) + 1) by simp]
    exact totalDegree_C _
  exact (totalDegree_mul _ _).trans (by rw [h, add_zero]; exact hc _)

variable (p K) in
private theorem submoduleDepMembership_16 [CharP K p] (hC : PrimeCharPCondition_42) {f : MvPolynomial ι ℤ} {c : ℕ}
    (hf : f.totalDegree ≤ c) :
    mvPolynomialSubfield p K f ∈ submoduleDep p (fun _ : ι ↦ 2) K 1 c ∧
      (wittVector_20 p K f).coeff 1 ∈ submoduleDep p (fun _ : ι ↦ 2) K 1 c := by
  obtain ⟨h0, h1⟩ := (hC p K ι f).1 c 1 1 hf zero_le_one fun _ ↦ le_rfl
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have h := powMemDep h0 p
  rw [show (p : ℝ) * (c * 1 / p) = c by field_simp] at h
  exact ⟨h, by simpa using h1⟩

private theorem depBound {Q : MatrixCoeffCarrier K 2 ι} {a b : ℝ} (h : Q ∈ submoduleDep p (fun _ : ι ↦ 2) K 1 a)
    (hab : a ≤ b) : Q ∈ submoduleDep p (fun _ : ι ↦ 2) K 1 b :=
  depIffSupport.2 fun m hm ↦ (depIffSupport.1 h m hm).trans hab

private theorem monomialMemSubmoduleDep_3 (m : ProjectiveVarietiesCondition fun _ : ι ↦ 2) :
    (monomial m 1 : MatrixCoeffCarrier K 2 ι) ∈ submoduleDep p (fun _ : ι ↦ 2) K 1 (asIdealEqP p 1 m) :=
  depIffSupport.2 fun a ha ↦ by rw [Finset.mem_singleton.1 (support_monomial_subset ha)]

private theorem prodMemDep {β : Type} (s : Finset β) (f : β → MatrixCoeffCarrier K 2 ι) {c : ℝ}
    (h : ∀ b ∈ s, f b ∈ submoduleDep p (fun _ : ι ↦ 2) K 1 c) :
    ∏ b ∈ s, f b ∈ submoduleDep p (fun _ : ι ↦ 2) K 1 (s.card * c) := by
  induction s using Finset.cons_induction with
  | empty => simpa [asIdealEqP] using monomialMemSubmoduleDep_3 (p := p) (K := K) (0 : ProjectiveVarietiesCondition fun _ : ι ↦ 2)
  | cons a s ha ih =>
    rw [Finset.prod_cons, Finset.card_cons]
    convert mulMemDep (h a (Finset.mem_cons_self a s))
      (ih fun b hb ↦ h b (Finset.mem_cons_of_mem hb)) using 2
    push_cast
    ring

private theorem submoduleDepBound_2 (H : Submodule K (MatrixCoeffCarrier K 2 ι)) {r r' : ℝ} (h : r ≤ r') :
    H * submoduleDep p (fun _ : ι ↦ 2) K 1 r ≤ H * submoduleDep p (fun _ : ι ↦ 2) K 1 r' :=
  mul_le_mul' le_rfl fun _ hx ↦ depBound hx h

private theorem mulMemDep_2 {H : Submodule K (MatrixCoeffCarrier K 2 ι)} {x y : MatrixCoeffCarrier K 2 ι} {r k : ℝ}
    (hx : x ∈ H * submoduleDep p (fun _ : ι ↦ 2) K 1 r) (hy : y ∈ submoduleDep p (fun _ : ι ↦ 2) K 1 k) :
    x * y ∈ H * submoduleDep p (fun _ : ι ↦ 2) K 1 (r + k) := by
  have h : H * submoduleDep p (fun _ : ι ↦ 2) K 1 r * submoduleDep p (fun _ : ι ↦ 2) K 1 k ≤
      H * submoduleDep p (fun _ : ι ↦ 2) K 1 (r + k) := by
    rw [mul_assoc]
    exact mul_le_mul' le_rfl (Submodule.mul_le.2 fun _ ha _ hb ↦ mulMemDep ha hb)
  exact h (Submodule.mul_mem_mul hx hy)

end Degrees


section Substitution
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type}

private def finsuppWeight_32 (D : elimInr (fun _ : ι ↦ 2) → Prop) [DecidablePred D] (m : ProjectiveVarietiesCondition fun _ : ι ↦ 2) :
    ℕ :=
  Finsupp.weight (fun v ↦ if D v then 1 else 0) m

variable (p) in
private def FinsuppWeightAevalCondition (H : Submodule K (MatrixCoeffCarrier K 2 ι)) (D : elimInr (fun _ : ι ↦ 2) → Prop)
    [DecidablePred D] (b : MatrixCoeffCarrier K 2 ι) (s : elimInr (fun _ : ι ↦ 2) → MatrixCoeffCarrier K 2 ι) (β : ℝ)
    (m : ProjectiveVarietiesCondition fun _ : ι ↦ 2) : Prop :=
  (finsuppWeight_32 D m : ℝ) ≤ asIdealEqP p 1 m ∧
    aeval (fun v ↦ if D v then b * X v else X v) (monomial m (1 : K)) =
      b ^ finsuppWeight_32 D m * monomial m 1 ∧
    aeval (fun v ↦ if D v then s v else X v) (monomial m (1 : K)) ∈
      submoduleDep p (fun _ : ι ↦ 2) K 1 (asIdealEqP p 1 m + β * finsuppWeight_32 D m) ∧
    aeval (fun v ↦ if D v then b * X v else X v) (monomial m (1 : K)) -
        aeval (fun v ↦ if D v then s v else X v) (monomial m (1 : K)) ∈
      H * submoduleDep p (fun _ : ι ↦ 2) K 1 (asIdealEqP p 1 m + β * finsuppWeight_32 D m)

variable {H : Submodule K (MatrixCoeffCarrier K 2 ι)} {D : elimInr (fun _ : ι ↦ 2) → Prop} [DecidablePred D]
  {b : MatrixCoeffCarrier K 2 ι} {s : elimInr (fun _ : ι ↦ 2) → MatrixCoeffCarrier K 2 ι} {β : ℝ}

private theorem finsuppWeight_27 : FinsuppWeightAevalCondition p H D b s β 0 := by
  refine ⟨by simp [finsuppWeight_32, asIdealEqP], by simp [finsuppWeight_32], ?_, by simp⟩
  simpa [asIdealEqP, finsuppWeight_32] using monomialMemSubmoduleDep_3 (p := p) (K := K) (0 : ProjectiveVarietiesCondition fun _ : ι ↦ 2)

private theorem finsuppWeightMapAdd (hb : b ∈ submoduleDep p (fun _ : ι ↦ 2) K 1 β)
    {m₁ m₂ : ProjectiveVarietiesCondition fun _ : ι ↦ 2} (h₁ : FinsuppWeightAevalCondition p H D b s β m₁)
    (h₂ : FinsuppWeightAevalCondition p H D b s β m₂) : FinsuppWeightAevalCondition p H D b s β (m₁ + m₂) := by
  obtain ⟨c₁, e₁, d₁, r₁⟩ := h₁
  obtain ⟨c₂, e₂, d₂, r₂⟩ := h₂
  have hn : finsuppWeight_32 D (m₁ + m₂) = finsuppWeight_32 D m₁ + finsuppWeight_32 D m₂ := map_add _ _ _
  have hg : asIdealEqP p 1 (m₁ + m₂) = asIdealEqP p 1 m₁ + asIdealEqP p 1 m₂ := map_add _ _ _
  have hr : asIdealEqP p 1 (m₁ + m₂) + β * (finsuppWeight_32 D (m₁ + m₂) : ℝ) =
      asIdealEqP p 1 m₁ + β * finsuppWeight_32 D m₁ + (asIdealEqP p 1 m₂ + β * finsuppWeight_32 D m₂) := by
    rw [hg, hn]
    push_cast
    ring
  have hm : (monomial (m₁ + m₂) (1 : K) : MatrixCoeffCarrier K 2 ι) = monomial m₁ 1 * monomial m₂ 1 := by
    rw [monomial_mul_monomial, one_mul]
  have hΦ : aeval (fun v ↦ if D v then b * X v else X v) (monomial m₂ (1 : K)) ∈
      submoduleDep p (fun _ : ι ↦ 2) K 1 (asIdealEqP p 1 m₂ + β * finsuppWeight_32 D m₂) := by
    rw [e₂]
    exact depBound (mulMemDep (powMemDep hb _) (monomialMemSubmoduleDep_3 m₂)) (le_of_eq (by ring))
  refine ⟨by rw [hn, hg]; push_cast; linarith, by rw [hm, map_mul, e₁, e₂, hn]; ring, ?_, ?_⟩
  · rw [hm, map_mul, hr]
    exact mulMemDep d₁ d₂
  · rw [hm, map_mul, map_mul, hr]
    have key : ∀ x y z w : MatrixCoeffCarrier K 2 ι, x * y - z * w = (x - z) * y + (y - w) * z := fun _ _ _ _ ↦ by
      ring
    rw [key]
    refine add_mem (mulMemDep_2 r₁ hΦ) ?_
    exact submoduleDepBound_2 H (le_of_eq (by ring)) (mulMemDep_2 r₂ d₁)

private theorem finsuppSingle_43 (hD : ∀ v, D v → v.1.2 = 1)
    (hs : ∀ v, D v → s v ∈ submoduleDep p (fun _ : ι ↦ 2) K 1 (1 + β))
    (hd : ∀ v, D v → b * X v - s v ∈ H * submoduleDep p (fun _ : ι ↦ 2) K 1 (1 + β))
    (v : elimInr fun _ : ι ↦ 2) : FinsuppWeightAevalCondition p H D b s β (Finsupp.single v 1) := by
  have hX : (monomial (Finsupp.single v 1) (1 : K) : MatrixCoeffCarrier K 2 ι) = X v := rfl
  have hdegImpl : asIdealEqP p 1 (Finsupp.single v 1) = natDegreeBound p v := by simp [asIdealEqP, Finsupp.weight_single]
  have hn : finsuppWeight_32 D (Finsupp.single v 1) = if D v then 1 else 0 := by
    simp [finsuppWeight_32, Finsupp.weight_single]
  have hX' := monomialMemSubmoduleDep_3 (p := p) (K := K) (Finsupp.single v 1)
  rw [hX, hdegImpl] at hX'
  by_cases h : D v
  · have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
    have h1 : natDegreeBound p v = 1 := by simp [natDegreeBound, hD v h, hp]
    have hr : 1 + β =
        asIdealEqP p 1 (Finsupp.single v 1) + β * (finsuppWeight_32 D (Finsupp.single v 1) : ℝ) := by
      simp [hdegImpl, hn, h, h1]
    refine ⟨by simp [hn, hdegImpl, h, h1], ?_, ?_, ?_⟩
    · simp only [hX, aeval_X, hn, h, ↓reduceIte, pow_one]
    · simp only [hX, aeval_X, h, ↓reduceIte]
      rw [← hr]
      exact hs v h
    · simp only [hX, aeval_X, h, ↓reduceIte]
      rw [← hr]
      exact hd v h
  · have hr : asIdealEqP p 1 (Finsupp.single v 1) =
        asIdealEqP p 1 (Finsupp.single v 1) + β * (finsuppWeight_32 D (Finsupp.single v 1) : ℝ) := by
      simp [hn, h]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hdegImpl, hn]
      simp only [h, ↓reduceIte, Nat.cast_zero]
      unfold natDegreeBound
      positivity
    · simp only [hX, aeval_X, hn, h, ↓reduceIte, pow_zero, one_mul]
    · simp only [hX, aeval_X, h, ↓reduceIte]
      rw [← hr, hdegImpl]
      exact hX'
    · simp only [hX, aeval_X, h, ↓reduceIte, sub_self]
      exact zero_mem _

private theorem finsuppInductionLinear (hb : b ∈ submoduleDep p (fun _ : ι ↦ 2) K 1 β)
    (hD : ∀ v, D v → v.1.2 = 1) (hs : ∀ v, D v → s v ∈ submoduleDep p (fun _ : ι ↦ 2) K 1 (1 + β))
    (hd : ∀ v, D v → b * X v - s v ∈ H * submoduleDep p (fun _ : ι ↦ 2) K 1 (1 + β))
    (m : ProjectiveVarietiesCondition fun _ : ι ↦ 2) : FinsuppWeightAevalCondition p H D b s β m := by
  induction m using Finsupp.induction_linear with
  | zero => exact finsuppWeight_27
  | add m₁ m₂ h₁ h₂ => exact finsuppWeightMapAdd hb h₁ h₂
  | single v k =>
    induction k with
    | zero =>
      rw [Finsupp.single_zero]
      exact finsuppWeight_27
    | succ k ih =>
      rw [Finsupp.single_add]
      exact finsuppWeightMapAdd hb ih (finsuppSingle_43 hD hs hd v)

end Substitution


section Bounds

private theorem powBoundInProof_503 (g : ℕ) : g + (2 * g * g + 2 * g) * g ≤ (g + 2) ^ (g + 2) := by
  rcases Nat.lt_or_ge g 2 with hg | hg
  · interval_cases g <;> norm_num
  · calc g + (2 * g * g + 2 * g) * g ≤ (g + 2) ^ 4 := by
          nlinarith [Nat.zero_le (g ^ 4), Nat.zero_le (g ^ 3), Nat.zero_le (g ^ 2)]
      _ ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)

private theorem addBound_672 {G G' : ℕ → ℕ} (hL : Lift G G') (g : ℕ) :
    g + (2 * g * g + 2 * g) * g ≤ G' g := by
  have hG (b : ℕ) : b ≤ G b :=
    ((Nat.le_add_right b 2).trans (Nat.le_self_pow (by omega) _)).trans (hL.1.2 b)
  have hitImpl (n : ℕ) : ∀ b, b ≤ G^[n] b := by
    induction n with
    | zero => exact fun _ ↦ le_rfl
    | succ n ih => exact fun b ↦ (hG b).trans (by rw [Function.iterate_succ_apply]; exact ih _)
  calc _ ≤ (g + 2) ^ (g + 2) := powBoundInProof_503 g
    _ ≤ G g := hL.1.2 g
    _ ≤ G^[98] (G g) := hitImpl 98 _
    _ = G^[99] g := (Function.iterate_succ_apply G 98 g).symm
    _ ≤ G' g := hL.2 g

private theorem degreeOfEqZero_2 {σ K : Type} [Field K] {s : Set σ}
    {Q : MvPolynomial σ K} (hQ : Q ∈ supported K s) {v : σ} (hvImpl : v ∉ s) : Q.degreeOf v = 0 := by
  by_contra h
  exact hvImpl (mem_supported.1 hQ (Finset.mem_coe.2 (mem_vars_iff_degreeOf_ne_zero.2 h)))

end Bounds

theorem outPrime_20 : LiftLiftConditionCondition_7 := by
  intro hC G G' hL _ ι _ _ 𝒟 g hs p _ K _ _ A hA
  classical
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  let D (l : {l // l ∉ 𝒟.T}) : MatrixCoeffCarrier K 2 ι := mvPolynomialSubfield p K (evalAeval (fun i : 𝒟.T ↦
    (X i.1 : MvPolynomial ι ℤ)) (X l.1) (Polynomial.derivative (𝒟.ν l)))
  let R (l : {l // l ∉ 𝒟.T}) : MatrixCoeffCarrier K 2 ι := (wittVector_20 p K (𝒟.rel l)).coeff 1
  let E (l : {l // l ∉ 𝒟.T}) : MatrixCoeffCarrier K 2 ι := ∏ m ∈ Finset.univ.erase l, D m
  have hjacImpl : mvPolynomialSubfield p K 𝒟.arithmeticEqMvPolynomial = ∏ l, D l := by
    simp only [D, NormedAddCommGroupInnerProduct.arithmeticEqMvPolynomial, mvPolynomialSubfield, wittVector_20, map_prod, ← WittVector.constantCoeff_apply,
      Finset.prod_pow]
  have hDE (l) : mvPolynomialSubfield p K 𝒟.arithmeticEqMvPolynomial = D l * E l := by
    rw [hjacImpl, Finset.mul_prod_erase _ _ (Finset.mem_univ l)]
  have hcard : Fintype.card {l // l ∉ 𝒟.T} ≤ g :=
    (Fintype.card_subtype_le _).trans hs.card_le
  have hD (l) : D l ∈ submoduleDep p (fun _ : ι ↦ 2) K 1 (2 * g) := by
    obtain ⟨h1, h2⟩ := hs.bounded l
    obtain ⟨h1Impl, h2'⟩ := polynomialBound_55 h1 fun k ↦ (h2 k).1
    exact_mod_cast (submoduleDepMembership_16 p K hC (evalAevalLeMul l.1 h1Impl h2')).1
  have hR (l) : R l ∈ submoduleDep p (fun _ : ι ↦ 2) K 1 (2 * g) := by
    obtain ⟨h1, h2⟩ := hs.bounded l
    exact_mod_cast (submoduleDepMembership_16 p K hC (evalAevalLeMul l.1 h1 fun k ↦ (h2 k).1)).2
  have hprodImpl (s : Finset {l // l ∉ 𝒟.T}) :
      ∏ l ∈ s, D l ∈ submoduleDep p (fun _ : ι ↦ 2) K 1 (2 * g * g) := by
    refine depBound (prodMemDep s D fun l _ ↦ hD l) ?_
    have : (s.card : ℝ) ≤ g := by exact_mod_cast (Finset.card_le_univ s).trans hcard
    nlinarith
  have hg0 : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  obtain ⟨β, hβ⟩ : ∃ β : ℝ, β = 2 * g * g + 2 * g := ⟨_, rfl⟩
  have hUpdateEqMul : mvPolynomialSubfield p K 𝒟.arithmeticEqMvPolynomial ∈ submoduleDep p (fun _ : ι ↦ 2) K 1 β :=
    depBound (hjacImpl ▸ hprodImpl Finset.univ) (by linarith)
  have hX (v : elimInr fun _ : ι ↦ 2) (h : v.1.2 = 1) : X v ∈ submoduleDep p (fun _ : ι ↦ 2) K 1 1 := by
    refine depIffSupport.2 fun a ha ↦ ?_
    rw [support_X, Finset.mem_singleton] at ha
    subst ha
    simp [asIdealEqP, Finsupp.weight_single, natDegreeBound, h, hp]
  let Dv (v : elimInr fun _ : ι ↦ 2) : Prop := v.1.1 ∉ 𝒟.T ∧ v.1.2 = 1
  let s (v : elimInr fun _ : ι ↦ 2) : MatrixCoeffCarrier K 2 ι := if h : v.1.1 ∈ 𝒟.T then 0 else
    mvPolynomialSubfield p K 𝒟.arithmeticEqMvPolynomial * X v - E ⟨v.1.1, h⟩ * R ⟨v.1.1, h⟩
  let H : Submodule K (MatrixCoeffCarrier K 2 ι) :=
    Submodule.span K {a | ∃ i, ∃ j < 2, a = (wittVector_20 p K (𝒟.rel i)).coeff j}
  have hs' (v) (h : Dv v) : s v ∈ submoduleDep p (fun _ : ι ↦ 2) K 1 (1 + β) := by
    simp only [s, h.1, ↓reduceDIte]
    refine sub_mem (depBound (mulMemDep hUpdateEqMul (hX v h.2)) (by linarith)) ?_
    exact depBound (mulMemDep (hprodImpl _) (hR _)) (by linarith)
  have hd (v) (h : Dv v) :
      mvPolynomialSubfield p K 𝒟.arithmeticEqMvPolynomial * X v - s v ∈ H * submoduleDep p (fun _ : ι ↦ 2) K 1 (1 + β) := by
    have hmem : R ⟨v.1.1, h.1⟩ ∈ H := Submodule.subset_span (R := K)
      (s := {a | ∃ i, ∃ j < 2, a = (wittVector_20 p K (𝒟.rel i)).coeff j})
      ⟨⟨v.1.1, h.1⟩, 1, one_lt_two, rfl⟩
    have hE : E ⟨v.1.1, h.1⟩ ∈ submoduleDep p (fun _ : ι ↦ 2) K 1 (1 + β) :=
      depBound (hprodImpl _) (by linarith)
    simp only [s, h.1, ↓reduceDIte, sub_sub_cancel]
    rw [show E ⟨v.1.1, h.1⟩ * R ⟨v.1.1, h.1⟩ = R ⟨v.1.1, h.1⟩ * E ⟨v.1.1, h.1⟩ from mul_comm _ _]
    exact Submodule.mul_mem_mul hmem hE
  have key := finsuppInductionLinear hUpdateEqMul (fun v h ↦ h.2) hs' hd
  let ψ : MatrixCoeffCarrier K 2 ι →ₐ[K] MatrixCoeffCarrier K 2 ι := aeval (fun v ↦ if Dv v then s v else X v)
  have hψ (Q : MatrixCoeffCarrier K 2 ι) : ψ Q ∈ supported K (elimInr_75 𝒟.T) := by
    induction Q using MvPolynomial.induction_on with
    | C a => simpa [ψ] using Subalgebra.algebraMap_mem (supported K _) a
    | add f₁ f₂ hf₁ hf₂ => simpa [ψ] using add_mem hf₁ hf₂
    | mul_X f v hf =>
      rw [map_mul]
      refine mul_mem hf ?_
      by_cases h : Dv v
      · have hvImpl := relMemSupported p K 𝒟 v h.1 h.2
        have hE : E ⟨v.1.1, h.1⟩ ∈ supported K (elimInr_75 𝒟.T) :=
          Subalgebra.prod_mem _ fun l _ ↦ supportedMembership_6 p K _ _
        have he : s v = -(E ⟨v.1.1, h.1⟩ * (R ⟨v.1.1, h.1⟩ - D ⟨v.1.1, h.1⟩ * X v)) := by
          simp only [s, h.1, ↓reduceDIte, hDE ⟨v.1.1, h.1⟩]
          ring
        simp only [ψ, aeval_X, h, ↓reduceIte, he]
        exact neg_mem (mul_mem hE hvImpl)
      · simp only [ψ, aeval_X, h, ↓reduceIte]
        refine X_mem_supported.2 ?_
        have hv2Impl : v.1.2 < 2 := v.2
        simp only [Dv, not_and] at h
        by_cases hT : v.1.1 ∈ 𝒟.T
        · exact Or.inl hT
        · exact Or.inr (by have := h hT; omega)
  have hG : (g : ℝ) + β * g ≤ G' g := by
    have := addBound_672 hL g
    rw [hβ]
    exact_mod_cast this
  have filterInProof_54 : 0 ≤ β := by rw [hβ]; positivity
  have hmonImpl (m) (hm : m ∈ A.support) :
      asIdealEqP p 1 m ≤ g ∧ finsuppWeight_32 Dv m ≤ g := by
    have h := depIffSupport.1 hA m hm
    exact ⟨h, by exact_mod_cast (key m).1.trans h⟩
  refine ⟨∑ m ∈ A.support, A.coeff m •
    (mvPolynomialSubfield p K 𝒟.arithmeticEqMvPolynomial ^ (g - finsuppWeight_32 Dv m) * ψ (monomial m 1)), ?_, fun l hl ↦ ?_, ?_⟩
  · refine Submodule.sum_mem _ fun m hm ↦ Submodule.smul_mem _ _ ?_
    obtain ⟨hm1, hm2Impl⟩ := hmonImpl m hm
    refine depBound (mulMemDep (powMemDep hUpdateEqMul _) (key m).2.2.1) ?_
    rw [Nat.cast_sub hm2Impl]
    nlinarith
  · refine degreeOfEqZero_2 (Subalgebra.sum_mem _ fun m _ ↦
      Subalgebra.smul_mem _ (mul_mem (pow_mem (supportedMembership_6 p K _ _) _) (hψ _)) _) ?_
    rintro (h | h)
    · exact hl h
    · exact one_ne_zero h
  · change _ ∈ H * submoduleDep p (fun _ : ι ↦ 2) K 1 (G' g)
    nth_rw 1 [A.as_sum]
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Submodule.sum_mem _ fun m hm ↦ ?_
    obtain ⟨hm1, hm2Impl⟩ := hmonImpl m hm
    obtain ⟨-, he, -, hr⟩ := key m
    have hsplit : mvPolynomialSubfield p K 𝒟.arithmeticEqMvPolynomial ^ g * monomial m (A.coeff m) -
        A.coeff m • (mvPolynomialSubfield p K 𝒟.arithmeticEqMvPolynomial ^ (g - finsuppWeight_32 Dv m) * ψ (monomial m 1)) =
        A.coeff m • ((aeval fun v ↦ if Dv v then mvPolynomialSubfield p K 𝒟.arithmeticEqMvPolynomial * X v else X v)
          (monomial m (1 : K)) - ψ (monomial m 1)) * mvPolynomialSubfield p K 𝒟.arithmeticEqMvPolynomial ^ (g - finsuppWeight_32 Dv m) := by
      have hmcImpl : (monomial m (A.coeff m) : MatrixCoeffCarrier K 2 ι) = A.coeff m • monomial m (1 : K) := by
        rw [smul_monomial, smul_eq_mul, mul_one]
      rw [hmcImpl, he, ← pow_sub_mul_pow _ hm2Impl]
      simp only [smul_eq_C_mul]
      ring
    rw [hsplit, Algebra.smul_mul_assoc]
    refine Submodule.smul_mem _ _ (submoduleDepBound_2 H ?_ (mulMemDep_2 hr (powMemDep hUpdateEqMul _)))
    rw [Nat.cast_sub hm2Impl]
    nlinarith

end Arithmetic.CurveReduction.EffectiveFormImpl
