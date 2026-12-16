module
public import P.ArithmeticVariants.GrowthSteps.Regular
public import P.ArithmeticVariants.ParameterDependence.Sized

@[expose] public section

noncomputable section
namespace Arithmetic.Variants.Toolkit.ParameterDependence.LocLocalTensorTensorData
open Polynomial Arithmetic.V Arithmetic.V.EffectiveForm Arithmetic.V.GrowthSteps Arithmetic.Variants.Toolkit.ParameterDependence.SmulModByMonicModByMonicHomApplyTheory
open Arithmetic.MvPolynomialIsHomogeneousCondition_7.ExplicitInequalitiesImpl.SizedImpl (supportCoeff_2 supportSubsetUnionLeft)

section Linear
variable {γ σ S : Type} [Fintype γ] [Field S] {s r : ℕ}
  (𝒮 : FieldCharZeroCharZeroData γ s (σ ⊕ Fin r)) (c : γ → S) (t : Fin s → S) (ϑ : S)

def sumPolynomialInProof_3 (z : γ ⊕ Fin s → S) (h : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) : S :=
  ∑ k, z k * evalDerivation c t ϑ (h.sum fun n b => Polynomial.monomial n (MvPolynomial.pderiv k b))

theorem valuationIdentityEqEqn (z : γ ⊕ Fin s → S) (f : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) :
    𝒮.valuationIdentity_5 c t ϑ z f = sumPolynomialInProof_3 c t ϑ z f -
      evalDerivation c t ϑ (derivative f) * sumPolynomialInProof_3 c t ϑ z 𝒮.W / evalDerivation c t ϑ (derivative 𝒮.W) := rfl

theorem sumPolynomialIdentity (z z' : γ ⊕ Fin s → S) (h : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) :
    sumPolynomialInProof_3 c t ϑ (z + z') h = sumPolynomialInProof_3 c t ϑ z h + sumPolynomialInProof_3 c t ϑ z' h := by
  simp only [sumPolynomialInProof_3, Pi.add_apply, add_mul, Finset.sum_add_distrib]

theorem sumPolynomialIdentity_4 (a : S) (z : γ ⊕ Fin s → S) (h : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) :
    sumPolynomialInProof_3 c t ϑ (a • z) h = a * sumPolynomialInProof_3 c t ϑ z h := by
  simp only [sumPolynomialInProof_3, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]

theorem sumPolynomialEqZero_2 (h : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) : sumPolynomialInProof_3 c t ϑ 0 h = 0 := by
  simp [sumPolynomialInProof_3]

theorem valuationIdentityIdentity_77 (z z' : γ ⊕ Fin s → S) (l : σ ⊕ Fin r) :
    𝒮.valuationIdentity_9 c t ϑ (z + z') l = 𝒮.valuationIdentity_9 c t ϑ z l + 𝒮.valuationIdentity_9 c t ϑ z' l := by
  simp only [FieldCharZeroCharZeroData.valuationIdentity_9, valuationIdentityEqEqn, sumPolynomialIdentity]
  ring

theorem valuationIdentityIdentity_22 (a : S) (z : γ ⊕ Fin s → S) (l : σ ⊕ Fin r) :
    𝒮.valuationIdentity_9 c t ϑ (a • z) l = a * 𝒮.valuationIdentity_9 c t ϑ z l := by
  simp only [FieldCharZeroCharZeroData.valuationIdentity_9, valuationIdentityEqEqn, sumPolynomialIdentity_4]
  ring

theorem valuationIdentityEqZero_11 (l : σ ⊕ Fin r) : 𝒮.valuationIdentity_9 c t ϑ 0 l = 0 := by
  simp [FieldCharZeroCharZeroData.valuationIdentity_9, valuationIdentityEqEqn, sumPolynomialEqZero_2]

theorem valuationIdentityIdentity_14 {β : Type} (u : Finset β) (a : β → S) (z : β → γ ⊕ Fin s → S) (l : σ ⊕ Fin r) :
    𝒮.valuationIdentity_9 c t ϑ (∑ b ∈ u, a b • z b) l = ∑ b ∈ u, a b * 𝒮.valuationIdentity_9 c t ϑ (z b) l := by
  classical
  induction u using Finset.induction_on with
  | empty => simpa using valuationIdentityEqZero_11 𝒮 c t ϑ l
  | insert b u hb ih => rw [Finset.sum_insert hb, Finset.sum_insert hb, valuationIdentityIdentity_77, valuationIdentityIdentity_22, ih]

theorem valuationIdentityIdentity_13 (z : γ → S) (y : Fin s → S) (l : σ ⊕ Fin r) :
    𝒮.valuationIdentity_9 c t ϑ (Sum.elim z y) l = 𝒮.valuationIdentity_9 c t ϑ (Sum.elim z 0) l +
      ∑ j, y j * 𝒮.valuationIdentity_9 c t ϑ (Sum.elim 0 (Pi.single j 1)) l := by
  have h : Sum.elim z y = Sum.elim z 0 + ∑ j ∈ Finset.univ, y j • Sum.elim (0 : γ → S) (Pi.single j 1) := by
    funext k
    cases k with
    | inl k => simp [Finset.sum_apply]
    | inr k => simp [Finset.sum_apply, Pi.single_apply]
  rw [h, valuationIdentityIdentity_77, valuationIdentityIdentity_14]

theorem valuationIdentityIdentity_31 {β : Type} [Fintype β] (y' : β → S) (z : β → γ → S) (l : σ ⊕ Fin r) :
    𝒮.valuationIdentity_9 c t ϑ (Sum.elim (∑ b, y' b • z b) 0) l = ∑ b, y' b * 𝒮.valuationIdentity_9 c t ϑ (Sum.elim (z b) 0) l := by
  have h : Sum.elim (∑ b, y' b • z b) (0 : Fin s → S) = ∑ b ∈ Finset.univ, y' b • Sum.elim (z b) 0 := by
    funext k
    cases k with
    | inl k => simp [Finset.sum_apply]
    | inr k => simp [Finset.sum_apply]
  rw [h, valuationIdentityIdentity_14]

end Linear

section FilterCondition
variable {γ σ π : Type} [Fintype γ] {s r : ℕ} (𝒮 : FieldCharZeroCharZeroData γ s (σ ⊕ Fin r)) (emb : γ → π)

def lift (h : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) : Polynomial (MvPolynomial (π ⊕ Fin s) ℤ) :=
  h.map (MvPolynomial.rename (Sum.map emb id)).toRingHom

def polynomialMvPolynomial_89 (Z : γ ⊕ Fin s → MvPolynomial (π ⊕ Fin s) ℤ) (h : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) :
    Polynomial (MvPolynomial (π ⊕ Fin s) ℤ) :=
  ∑ k, C (Z k) * lift emb (h.sum fun n b => Polynomial.monomial n (MvPolynomial.pderiv k b))

def polynomialMvPolynomial_48 (Z : γ ⊕ Fin s → MvPolynomial (π ⊕ Fin s) ℤ) (h : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) :
    Polynomial (MvPolynomial (π ⊕ Fin s) ℤ) :=
  polynomialMvPolynomial_89 emb Z h * lift emb (derivative 𝒮.W) - lift emb (derivative h) * polynomialMvPolynomial_89 emb Z 𝒮.W

def polynomialMvPolynomial_24 (Z : γ ⊕ Fin s → MvPolynomial (π ⊕ Fin s) ℤ) (l : σ ⊕ Fin r) : Polynomial (MvPolynomial (π ⊕ Fin s) ℤ) :=
  polynomialMvPolynomial_48 𝒮 emb Z (𝒮.A l) * lift emb 𝒮.B - polynomialMvPolynomial_48 𝒮 emb Z 𝒮.B * lift emb (𝒮.A l)

variable {K : Type} [Field K] (p : π → K) (t : Fin s → K) (θ : K)

omit [Fintype γ] in
theorem elimIdentity_17 (h : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) :
    evalDerivation p t θ (lift emb h) = evalDerivation (p ∘ emb) t θ h := by
  unfold evalDerivation lift
  rw [eval₂_map]
  congr 1
  refine MvPolynomial.ringHom_ext (fun n => ?_) (fun i => ?_)
  · simp [derivationInProof_2]
  · cases i <;> simp [derivationInProof_2]

theorem embEqSumPolynomial (Z : γ ⊕ Fin s → MvPolynomial (π ⊕ Fin s) ℤ) (h : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) :
    evalDerivation p t θ (polynomialMvPolynomial_89 emb Z h) = sumPolynomialInProof_3 (p ∘ emb) t θ (fun k => derivationInProof_2 p t (Z k)) h := by
  unfold polynomialMvPolynomial_89 sumPolynomialInProof_3
  rw [show evalDerivation p t θ = fun a => a.eval₂ (derivationInProof_2 p t) θ from rfl]
  simp only [eval₂_finsetSum, eval₂_mul, eval₂_C]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← elimIdentity_17 emb p t θ]
  rfl

theorem embEqValuationIdentity_2 (Z : γ ⊕ Fin s → MvPolynomial (π ⊕ Fin s) ℤ) (h : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ))
    (hW : evalDerivation (p ∘ emb) t θ (derivative 𝒮.W) ≠ 0) :
    evalDerivation p t θ (polynomialMvPolynomial_48 𝒮 emb Z h) =
      𝒮.valuationIdentity_5 (p ∘ emb) t θ (fun k => derivationInProof_2 p t (Z k)) h * evalDerivation (p ∘ emb) t θ (derivative 𝒮.W) := by
  have e : ∀ a b : Polynomial (MvPolynomial (π ⊕ Fin s) ℤ), evalDerivation p t θ (a * b) = evalDerivation p t θ a * evalDerivation p t θ b :=
    fun a b => eval₂_mul _ _
  have e' : ∀ a b : Polynomial (MvPolynomial (π ⊕ Fin s) ℤ), evalDerivation p t θ (a - b) = evalDerivation p t θ a - evalDerivation p t θ b :=
    fun a b => eval₂_sub _
  rw [polynomialMvPolynomial_48, e', e, e, embEqSumPolynomial, embEqSumPolynomial, elimIdentity_17, elimIdentity_17, valuationIdentityEqEqn]
  field_simp

theorem embEqValuationIdentity (Z : γ ⊕ Fin s → MvPolynomial (π ⊕ Fin s) ℤ) (l : σ ⊕ Fin r)
    (hW : evalDerivation (p ∘ emb) t θ (derivative 𝒮.W) ≠ 0) (hA : evalDerivation (p ∘ emb) t θ (𝒮.A l) ≠ 0)
    (hB : evalDerivation (p ∘ emb) t θ 𝒮.B ≠ 0) :
    evalDerivation p t θ (polynomialMvPolynomial_24 𝒮 emb Z l) = 𝒮.valuationIdentity_9 (p ∘ emb) t θ (fun k => derivationInProof_2 p t (Z k)) l *
      (evalDerivation (p ∘ emb) t θ (derivative 𝒮.W) * evalDerivation (p ∘ emb) t θ (𝒮.A l) * evalDerivation (p ∘ emb) t θ 𝒮.B) := by
  have e : ∀ a b : Polynomial (MvPolynomial (π ⊕ Fin s) ℤ), evalDerivation p t θ (a * b) = evalDerivation p t θ a * evalDerivation p t θ b :=
    fun a b => eval₂_mul _ _
  have e' : ∀ a b : Polynomial (MvPolynomial (π ⊕ Fin s) ℤ), evalDerivation p t θ (a - b) = evalDerivation p t θ a - evalDerivation p t θ b :=
    fun a b => eval₂_sub _
  rw [polynomialMvPolynomial_24, e', e, e, embEqValuationIdentity_2 𝒮 emb p t θ Z _ hW, embEqValuationIdentity_2 𝒮 emb p t θ Z _ hW,
    elimIdentity_17, elimIdentity_17, FieldCharZeroCharZeroData.valuationIdentity_9]
  field_simp

end FilterCondition

section PairFilterLogUpdateCommData

theorem boundedDegreeMvPolynomial_13 {α β : Type} {f : α → β} (hf : Function.Injective f) {b : ℕ}
    {P : MvPolynomial α ℤ} (hP : Bounded b P) : Bounded b (MvPolynomial.rename f P) := by
  classical
  refine ⟨(MvPolynomial.totalDegree_rename_le f P).trans hP.1, ?_⟩
  rw [MvPolynomial.support_rename_of_injective hf,
    Finset.sum_image fun a _ b _ h => Finsupp.mapDomain_injective hf h]
  simp_rw [MvPolynomial.coeff_rename_mapDomain f hf]
  exact hP.2

private theorem supportCoeffBound_4 {α ι : Type} (u : Finset ι) (f : ι → MvPolynomial α ℤ) :
    supportCoeff_2 (∑ i ∈ u, f i) ≤ ∑ i ∈ u, supportCoeff_2 (f i) := by
  classical
  induction u using Finset.induction_on with
  | empty => simp [supportCoeff_2]
  | insert a u ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (supportSubsetUnionLeft _ _).trans (Nat.add_le_add_left ih _)

private theorem supportCoeffLeNatAbs_3 {α : Type} (m : α →₀ ℕ) (x : ℤ) :
    supportCoeff_2 (MvPolynomial.monomial m x) ≤ x.natAbs := by
  classical
  unfold supportCoeff_2
  rw [MvPolynomial.support_monomial]
  split_ifs with hx
  · simp
  · simp

private theorem sumBound_19 {α : Type} (m : α →₀ ℕ) (k : α) : m k ≤ m.sum fun _ e => e := by
  by_cases hk : k ∈ m.support
  · exact Finset.single_le_sum (f := fun i => m i) (fun i _ => Nat.zero_le _) hk
  · rw [Finsupp.notMem_support_iff.mp hk]
    exact Nat.zero_le _

theorem boundedDegreeMvPolynomial_5 {α : Type} {b : ℕ} {P : MvPolynomial α ℤ} (hP : Bounded b P) (k : α) :
    Bounded (2 * b) (MvPolynomial.pderiv k P) := by
  classical
  have hsplit : MvPolynomial.pderiv k P = ∑ m ∈ P.support,
      MvPolynomial.monomial (m - Finsupp.single k 1) (P.coeff m * (m k : ℤ)) := by
    conv_lhs => rw [← P.support_sum_monomial_coeff]
    rw [map_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [MvPolynomial.pderiv_monomial]
  rw [hsplit]
  refine ⟨?_, ?_⟩
  · refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun m hm => ?_)
    refine (MvPolynomial.totalDegree_monomial_le _ _).trans ?_
    have h1 : (m - Finsupp.single k 1).degree ≤ m.degree := Finsupp.degree_mono tsub_le_self
    have h2 := MvPolynomial.le_totalDegree hm
    have h3 : (m.sum fun _ e => e) = m.degree := rfl
    have h4 : ((m - Finsupp.single k 1).sum fun _ => id) = (m - Finsupp.single k 1).degree := rfl
    have := hP.1
    omega
  · show supportCoeff_2 _ ≤ _
    have hP2 : supportCoeff_2 P ≤ 2 ^ b := hP.2
    have hb : b ≤ 2 ^ b := (Nat.lt_two_pow_self).le
    calc supportCoeff_2 (∑ m ∈ P.support, MvPolynomial.monomial (m - Finsupp.single k 1) (P.coeff m * (m k : ℤ)))
        ≤ ∑ m ∈ P.support, (P.coeff m).natAbs * b := by
          refine (supportCoeffBound_4 _ _).trans (Finset.sum_le_sum fun m hm => ?_)
          refine (supportCoeffLeNatAbs_3 _ _).trans ?_
          rw [Int.natAbs_mul, Int.natAbs_natCast]
          refine Nat.mul_le_mul_left _ ?_
          exact (sumBound_19 m k).trans ((MvPolynomial.le_totalDegree hm).trans hP.1)
      _ = supportCoeff_2 P * b := by rw [supportCoeff_2, Finset.sum_mul]
      _ ≤ 2 ^ b * 2 ^ b := Nat.mul_le_mul hP2 hb
      _ = 2 ^ (2 * b) := by rw [← pow_add, two_mul]

theorem sumEqMvPolynomial {α : Type} (h : Polynomial (MvPolynomial α ℤ)) (k : α) (j : ℕ) :
    (h.sum fun n b => Polynomial.monomial n (MvPolynomial.pderiv k b)).coeff j =
      MvPolynomial.pderiv k (h.coeff j) := by
  classical
  rw [Polynomial.sum_def, finsetSum_coeff]
  simp only [coeff_monomial, Finset.sum_ite_eq', Polynomial.mem_support_iff]
  split_ifs with hj <;> simp_all

theorem sizedGtPolynomial {α : Type} {d b : ℕ} {h : Polynomial (MvPolynomial α ℤ)} (hh : SizedImpl d b h) (k : α) :
    SizedImpl d (2 * b) (h.sum fun n b => Polynomial.monomial n (MvPolynomial.pderiv k b)) := by
  refine ⟨?_, fun j => by rw [sumEqMvPolynomial]; exact boundedDegreeMvPolynomial_5 (hh.2 j) k⟩
  refine (natDegree_le_iff_coeff_eq_zero).2 fun j hj => ?_
  rw [sumEqMvPolynomial, coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hh.1 hj), map_zero]

variable {γ σ π : Type} [Fintype γ] {s r : ℕ} (𝒮 : FieldCharZeroCharZeroData γ s (σ ⊕ Fin r)) {emb : γ → π}

omit [Fintype γ] in
theorem sizedLift (hembImpl : Function.Injective emb) {d b : ℕ} {h : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)}
    (hh : SizedImpl d b h) : SizedImpl d b (lift (s := s) emb h) :=
  ⟨(natDegree_map_le).trans hh.1, fun j => by
    rw [lift, coeff_map]
    exact boundedDegreeMvPolynomial_13 (hembImpl.sumMap Function.injective_id) (hh.2 j)⟩

theorem sizedCard_3 (hembImpl : Function.Injective emb) {g d : ℕ} {Z : γ ⊕ Fin s → MvPolynomial (π ⊕ Fin s) ℤ}
    (hZImpl : ∀ k, Bounded g (Z k)) {h : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)} (hh : SizedImpl d g h) :
    SizedImpl d (3 * g + 1 + (Fintype.card γ + s)) (polynomialMvPolynomial_89 emb Z h) := by
  have htermImpl : ∀ k ∈ (Finset.univ : Finset (γ ⊕ Fin s)), SizedImpl d (3 * g + 1)
      (C (Z k) * lift emb (h.sum fun n b => Polynomial.monomial n (MvPolynomial.pderiv k b))) := by
    intro k _
    exact sizedInProof (sizedInProof_3 (sizedPolynomial (hZImpl k)) (sizedLift hembImpl (sizedGtPolynomial hh k))) (by omega) (by omega)
  have := sizedMembership _ _ htermImpl
  rwa [Finset.card_univ, Fintype.card_sum, Fintype.card_fin] at this

theorem sizedCard (hembImpl : Function.Injective emb) {g : ℕ} {Z : γ ⊕ Fin s → MvPolynomial (π ⊕ Fin s) ℤ}
    (hZImpl : ∀ k, Bounded g (Z k)) (hW : SizedImpl g g 𝒮.W) (hB : SizedImpl g g 𝒮.B) (l : σ ⊕ Fin r)
    (hA : SizedImpl g g (𝒮.A l)) : SizedImpl (3 * g) (9 * g + 5 + (Fintype.card γ + s)) (polynomialMvPolynomial_24 𝒮 emb Z l) := by
  have hS : ∀ h : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ), SizedImpl g g h →
      SizedImpl (2 * g) (6 * g + 3 + (Fintype.card γ + s)) (polynomialMvPolynomial_48 𝒮 emb Z h) := by
    intro h hh
    have h1 := sizedInProof_3 (sizedCard_3 hembImpl hZImpl hh) (sizedLift hembImpl (sizedDerivative hW))
    have h2 := sizedInProof_3 (sizedLift hembImpl (sizedDerivative hh)) (sizedCard_3 hembImpl hZImpl hW)
    have h1Impl : SizedImpl (2 * g) (6 * g + 2 + (Fintype.card γ + s)) _ := sizedInProof h1 (by omega) (by omega)
    have h2' : SizedImpl (2 * g) (6 * g + 2 + (Fintype.card γ + s)) _ := sizedInProof h2 (by omega) (by omega)
    exact sizedInProof (sizedInProof_6 h1Impl h2') le_rfl (by omega)
  have h1 := sizedInProof_3 (hS _ hA) (sizedLift hembImpl hB)
  have h2 := sizedInProof_3 (hS _ hB) (sizedLift hembImpl hA)
  have h1Impl : SizedImpl (3 * g) (9 * g + 4 + (Fintype.card γ + s)) _ := sizedInProof h1 (by omega) (by omega)
  have h2' : SizedImpl (3 * g) (9 * g + 4 + (Fintype.card γ + s)) _ := sizedInProof h2 (by omega) (by omega)
  exact sizedInProof (sizedInProof_6 h1Impl h2') le_rfl (by omega)

end PairFilterLogUpdateCommData

end Arithmetic.Variants.Toolkit.ParameterDependence.LocLocalTensorTensorData
