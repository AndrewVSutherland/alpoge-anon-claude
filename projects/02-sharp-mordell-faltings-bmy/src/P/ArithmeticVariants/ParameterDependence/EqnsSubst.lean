module
public import P.ArithmeticVariants.ParameterDependence.ArithmeticVariantsCondition
public import P.ArithmeticVariants.ParameterDependence.Matrix
public import P.ArithmeticVariants.ParameterDependence.Lift
public import P.ArithmeticVariants.EtaleCoordinateSystems.SupportCoeff

@[expose] public section

noncomputable section
namespace Arithmetic.Variants.Toolkit.ParameterDependence.SystemValuationCondition
open MvPolynomial Arithmetic.V Arithmetic.V.EffectiveForm Arithmetic.V.GrowthSteps Arithmetic.V.EffectiveForm.MvPolynomialBoundedDegreeCondition
open Arithmetic.Variants.Toolkit.ParameterDependence.LocLocalTensorTensorData (valuationIdentityIdentity_13 valuationIdentityIdentity_31 polynomialMvPolynomial_24 embEqValuationIdentity sizedCard
  elimIdentity_17 sizedLift)
open Arithmetic.Variants.Toolkit.ParameterDependence.SmulModByMonicModByMonicHomApplyTheory (SizedImpl sizedDerivative)
open Fintype (card)
open scoped Matrix

namespace SubstEquivalenceTheory

section Subst
variable {π : Type} {s : ℕ}

def subst (pt : Fin s → π) (θ : π) : Polynomial (MvPolynomial (π ⊕ Fin s) ℤ) →+* MvPolynomial π ℤ :=
  Polynomial.eval₂RingHom (rename (Sum.elim id pt)).toRingHom (X θ)

theorem aevalIdentity_15 {S : Type} [CommRing S] (pt : Fin s → π) (θ : π) (q : π → S)
    (f : Polynomial (MvPolynomial (π ⊕ Fin s) ℤ)) :
    aeval q (subst pt θ f) = evalDerivation q (q ∘ pt) (q θ) f := by
  rw [subst, Polynomial.coe_eval₂RingHom, ← AlgHom.coe_toRingHom, Polynomial.hom_eval₂, evalDerivation]
  congr 1
  · refine MvPolynomial.ringHom_ext (fun m => by simp [derivationInProof_2]) fun i => ?_
    rcases i with k | j <;> simp [derivationInProof_2]
  · simp

theorem boundedDegree_107 (pt : Fin s → π) (θ : π) {d b : ℕ} {f : Polynomial (MvPolynomial (π ⊕ Fin s) ℤ)}
    (hf : SizedImpl d b f) : Bounded (b + 2 * d + 1) (subst pt θ f) := by
  rw [subst, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_eq_sum_range' _ (Nat.lt_succ_of_le hf.1)]
  have := boundedDegreeMembership_2 (Finset.range (d + 1))
    (fun k => (rename (Sum.elim id pt)).toRingHom (f.coeff k) * X θ ^ k) fun k hk =>
      boundedDegree (g' := b + d) (by have := Finset.mem_range.mp hk; omega)
        (boundedDegree_3 (boundedDegreeRename (hf.2 k) _) (boundedDegree_4 (boundedDegreeMvPolynomial θ) k))
  rw [Finset.card_range] at this
  exact boundedDegree (by omega) this

end Subst

section Field
variable {γ σ S : Type} [Fintype γ] [Fintype σ] [Field S] {s r : ℕ}
  (𝒮 : FieldCharZeroCharZeroData γ s (σ ⊕ Fin r)) (c : γ → S) (t : Fin s → S) (ϑ : S)

omit [Fintype γ] in
theorem regularIffCoeff : 𝒮.RegularImpl c t ϑ ↔ evalDerivation c t ϑ 𝒮.W = 0 ∧
    evalDerivation c t ϑ (Polynomial.derivative 𝒮.W) * ∏ l, (evalDerivation c t ϑ (𝒮.A l) * evalDerivation c t ϑ 𝒮.B) ≠ 0 := by
  simp only [FieldCharZeroCharZeroData.RegularImpl, FieldCharZeroCharZeroData.coordImpl, ne_eq, div_eq_zero_iff, not_or, mul_eq_zero, Finset.prod_eq_zero_iff,
    Finset.mem_univ, true_and, not_exists]

def elimValuationIdentity_2 (z : Fin (card σ) → γ → S) (p : Fin (card σ) ⊕ Fin s) (l : σ ⊕ Fin r) : S :=
  p.elim (fun b => 𝒮.valuationIdentity_9 c t ϑ (Sum.elim (z b) 0) l) fun j => 𝒮.valuationIdentity_9 c t ϑ (Sum.elim 0 (Pi.single j 1)) l

theorem valuationIdentityEqElim (z : Fin (card σ) → γ → S) (y : Fin s → S) (y' : Fin (card σ) → S) (l : σ ⊕ Fin r) :
    𝒮.valuationIdentity_9 c t ϑ (Sum.elim (∑ b, y' b • z b) y) l = ∑ p, elimValuationIdentity_2 𝒮 c t ϑ z p l * Sum.elim y' y p := by
  rw [valuationIdentityIdentity_13, valuationIdentityIdentity_31, Fintype.sum_sum_type]
  simp only [elimValuationIdentity_2, Sum.elim_inl, Sum.elim_inr, mul_comm]

theorem submoduleMembership_25 (z : Fin (card σ) → γ → S) : 𝒮.ValuationIdentityElimCondition c t ϑ z ↔
    ∀ v : σ → S, ∃ x, (Matrix.of fun i p => elimValuationIdentity_2 𝒮 c t ϑ z p (.inl i)) *ᵥ x = v := by
  constructor
  · intro h v
    obtain ⟨y, y', hy⟩ := h v
    refine ⟨Sum.elim y' y, funext fun i => ?_⟩
    rw [hy i, valuationIdentityEqElim]
    simp [Matrix.mulVec, dotProduct]
  · intro h v
    obtain ⟨x, hx⟩ := h v
    refine ⟨x ∘ Sum.inr, x ∘ Sum.inl, fun i => ?_⟩
    rw [valuationIdentityEqElim, ← hx, Sum.elim_comp_inl_inr]
    simp [Matrix.mulVec, dotProduct]

omit [Fintype γ] [Fintype σ] in
theorem matrixEqV_5 {κ : Type} [Fintype κ] (M : Matrix σ κ S) (δ : σ → S) (hδ : ∀ i, δ i ≠ 0) :
    (∀ v : σ → S, ∃ x, M *ᵥ x = v) ↔ ∀ v : σ → S, ∃ x, (Matrix.of fun i p => δ i * M i p) *ᵥ x = v := by
  have key : ∀ x, (Matrix.of fun i p => δ i * M i p) *ᵥ x = fun i => δ i * (M *ᵥ x) i := by
    intro x; funext i; simp [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc]
  constructor
  · intro h v
    obtain ⟨x, hx⟩ := h fun i => v i / δ i
    refine ⟨x, ?_⟩
    rw [key, hx]
    funext i
    field_simp [hδ i]
  · intro h v
    obtain ⟨x, hx⟩ := h fun i => δ i * v i
    refine ⟨x, funext fun i => ?_⟩
    have := congrFun hx i
    rw [key] at this
    exact mul_left_cancel₀ (hδ i) this

end Field

section Poly
variable {γ σ : Type} [Fintype σ] {s r n : ℕ}

abbrev CardCarrier_5 (σ : Type) [Fintype σ] (s : ℕ) : Type := Unit ⊕ ((Fin (card σ) ⊕ Fin s) × σ)

abbrev CardCarrierCarrier (γ σ : Type) [Fintype σ] (s r n : ℕ) : Type := γ ⊕ (CardCarrier_3 γ σ s r n ⊕ CardCarrier_5 σ s)

def inrInl_49 : Fin s → CardCarrierCarrier γ σ s r n := fun j => .inr (.inl (.inr (.inr (.inl j))))

def mvPolynomialInProof_235 : CardCarrierCarrier γ σ s r n := .inr (.inl (.inr (.inr (.inr ()))))

def cardMvPolynomial_5 : Fin (card σ) ⊕ Fin s → γ ⊕ Fin s → MvPolynomial (CardCarrierCarrier γ σ s r n ⊕ Fin s) ℤ :=
  Sum.elim (fun b => Sum.elim (fun k => X (.inl (.inr (.inl (.inl (b, k)))))) 0) fun j => Sum.elim 0 (Pi.single j 1)

def evalIdentity_2 [Fintype γ] (𝒮 : FieldCharZeroCharZeroData γ s (σ ⊕ Fin r)) (i : σ) (p : Fin (card σ) ⊕ Fin s) :
    MvPolynomial (CardCarrierCarrier γ σ s r n) ℤ :=
  subst inrInl_49 mvPolynomialInProof_235 (polynomialMvPolynomial_24 𝒮 Sum.inl (cardMvPolynomial_5 p) (.inl i))

def valuationEqSubring (𝒮 : FieldCharZeroCharZeroData γ s (σ ⊕ Fin r)) : MvPolynomial (CardCarrierCarrier γ σ s r n) ℤ :=
  subst inrInl_49 mvPolynomialInProof_235 (LocLocalTensorTensorData.lift Sum.inl (Polynomial.derivative 𝒮.W) *
    ∏ l, (LocLocalTensorTensorData.lift Sum.inl (𝒮.A l) * LocLocalTensorTensorData.lift Sum.inl 𝒮.B))

def eqns [Fintype γ] [DecidableEq σ] (𝒮 : FieldCharZeroCharZeroData γ s (σ ⊕ Fin r)) :
    Unit ⊕ Unit ⊕ (σ × σ) → MvPolynomial (CardCarrierCarrier γ σ s r n) ℤ
  | .inl _ => subst inrInl_49 mvPolynomialInProof_235 (LocLocalTensorTensorData.lift Sum.inl 𝒮.W)
  | .inr (.inl _) => X (.inr (.inr (.inl ()))) * valuationEqSubring 𝒮 - 1
  | .inr (.inr (i, i')) => (∑ p, evalIdentity_2 𝒮 i p * X (.inr (.inr (.inr (p, i'))))) - if i = i' then 1 else 0

variable {S : Type} [Field S] (𝒮 : FieldCharZeroCharZeroData γ s (σ ⊕ Fin r)) (c : γ → S) (u : CardCarrier_3 γ σ s r n → S)
  (w : CardCarrier_5 σ s → S)

omit [Field S] in
theorem elimIdentity_82 : Sum.elim c (Sum.elim u w) ∘ inrInl_49 = algHomLiftEquiv u := rfl

omit [Field S] in
theorem elimIdentity_89 : Sum.elim c (Sum.elim u w) mvPolynomialInProof_235 = inrDecode u := rfl

theorem aevalIdentity_572 (f : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) :
    aeval (Sum.elim c (Sum.elim u w)) (subst inrInl_49 mvPolynomialInProof_235 (LocLocalTensorTensorData.lift Sum.inl f)) =
      evalDerivation c (algHomLiftEquiv u) (inrDecode u) f := by
  rw [aevalIdentity_15, elimIdentity_17]
  rfl

theorem aevalEqPolynomial_8 : aeval (Sum.elim c (Sum.elim u w)) (valuationEqSubring 𝒮) =
    evalDerivation c (algHomLiftEquiv u) (inrDecode u) (Polynomial.derivative 𝒮.W) *
      ∏ l, (evalDerivation c (algHomLiftEquiv u) (inrDecode u) (𝒮.A l) * evalDerivation c (algHomLiftEquiv u) (inrDecode u) 𝒮.B) := by
  simp only [valuationEqSubring, map_mul, map_prod, aevalIdentity_572]

theorem aevalEqPolynomial_18 [Fintype γ] (i : σ) (p : Fin (card σ) ⊕ Fin s)
    (hW : evalDerivation c (algHomLiftEquiv u) (inrDecode u) (Polynomial.derivative 𝒮.W) ≠ 0)
    (hA : evalDerivation c (algHomLiftEquiv u) (inrDecode u) (𝒮.A (.inl i)) ≠ 0) (hB : evalDerivation c (algHomLiftEquiv u) (inrDecode u) 𝒮.B ≠ 0) :
    aeval (Sum.elim c (Sum.elim u w)) (evalIdentity_2 𝒮 i p) =
      evalDerivation c (algHomLiftEquiv u) (inrDecode u) (Polynomial.derivative 𝒮.W) *
        evalDerivation c (algHomLiftEquiv u) (inrDecode u) (𝒮.A (.inl i)) * evalDerivation c (algHomLiftEquiv u) (inrDecode u) 𝒮.B *
          elimValuationIdentity_2 𝒮 c (algHomLiftEquiv u) (inrDecode u) (cardInProof_32 u) p (.inl i) := by
  have h := embEqValuationIdentity 𝒮 Sum.inl (Sum.elim c (Sum.elim u w)) (algHomLiftEquiv u) (inrDecode u) (cardMvPolynomial_5 p) (.inl i) hW hA hB
  rw [evalIdentity_2, aevalIdentity_15, elimIdentity_82, elimIdentity_89, h, mul_comm]
  congr 1
  rcases p with b | j
  · simp only [elimValuationIdentity_2, Sum.elim_inl]
    congr 1
    funext k
    rcases k with k | j <;> simp [cardMvPolynomial_5, derivationInProof_2, cardInProof_32]
  · simp only [elimValuationIdentity_2, Sum.elim_inr]
    congr 1
    funext k
    rcases k with k | j' <;> simp [cardMvPolynomial_5, derivationInProof_2, Pi.single_apply, apply_ite]

end Poly

section Equivalence
variable {γ σ : Type} [Fintype γ] [Fintype σ] [DecidableEq σ] {s r n : ℕ} {S : Type} [Field S]
  (𝒮 : FieldCharZeroCharZeroData γ s (σ ⊕ Fin r)) (c : γ → S) (u : CardCarrier_3 γ σ s r n → S)

omit [Fintype γ] [Fintype σ] [DecidableEq σ] in
theorem polynomialDistinct_9 {t : Fin s → S} {ϑ : S} (h : 𝒮.RegularImpl c t ϑ) :
    evalDerivation c t ϑ (Polynomial.derivative 𝒮.W) ≠ 0 ∧ ∀ l, evalDerivation c t ϑ (𝒮.A l) ≠ 0 ∧ evalDerivation c t ϑ 𝒮.B ≠ 0 :=
  ⟨h.2.1, fun l => div_ne_zero_iff.mp (h.2.2 l)⟩

theorem aevalEqZero_89 : (𝒮.RegularImpl c (algHomLiftEquiv u) (inrDecode u) ∧ 𝒮.ValuationIdentityElimCondition c (algHomLiftEquiv u) (inrDecode u) (cardInProof_32 u)) ↔
    ∃ w : CardCarrier_5 σ s → S, ∀ j, aeval (Sum.elim c (Sum.elim u w)) (eqns 𝒮 j) = 0 := by
  constructor
  · rintro ⟨hreg, hspanImpl⟩
    have hIdealEqBy_3 := (regularIffCoeff 𝒮 c _ _).mp hreg
    obtain ⟨hW, hAB⟩ := polynomialDistinct_9 𝒮 c hreg
    rw [submoduleMembership_25, matrixEqV_5 _ _ fun i => mul_ne_zero (mul_ne_zero hW (hAB (.inl i)).1)
      (hAB (.inl i)).2, DetFromBlocksInvOfEqNonsingInvTheory.matrixIff_34] at hspanImpl
    obtain ⟨R, hR⟩ := hspanImpl
    refine ⟨Sum.elim (fun _ => (evalDerivation c (algHomLiftEquiv u) (inrDecode u) (Polynomial.derivative 𝒮.W) *
      ∏ l, (evalDerivation c (algHomLiftEquiv u) (inrDecode u) (𝒮.A l) * evalDerivation c (algHomLiftEquiv u) (inrDecode u) 𝒮.B))⁻¹)
        fun q => R q.1 q.2, ?_⟩
    rintro (_ | _ | ⟨i, i'⟩)
    · simp only [eqns, aevalIdentity_572]
      exact hIdealEqBy_3.1
    · simp only [eqns, map_sub, map_mul, aeval_X, map_one, aevalEqPolynomial_8, Sum.elim_inr, Sum.elim_inl]
      rw [inv_mul_cancel₀ hIdealEqBy_3.2, sub_self]
    · have e := fun p => aevalEqPolynomial_18 𝒮 c u (Sum.elim (fun _ => (evalDerivation c (algHomLiftEquiv u) (inrDecode u)
        (Polynomial.derivative 𝒮.W) * ∏ l, (evalDerivation c (algHomLiftEquiv u) (inrDecode u) (𝒮.A l) *
          evalDerivation c (algHomLiftEquiv u) (inrDecode u) 𝒮.B))⁻¹) fun q => R q.1 q.2) i p hW (hAB (.inl i)).1 (hAB (.inl i)).2
      have hCastSuccIdentity_2 := congrFun (congrFun hR i) i'
      rw [Matrix.mul_apply, Matrix.one_apply] at hCastSuccIdentity_2
      simp only [Matrix.of_apply] at hCastSuccIdentity_2
      simp only [eqns, map_sub, map_sum, map_mul, aeval_X, e, Sum.elim_inr, hCastSuccIdentity_2]
      split_ifs <;> simp
  · rintro ⟨w, hw⟩
    have h1 := hw (.inl ())
    have h2 := hw (.inr (.inl ()))
    simp only [eqns, aevalIdentity_572] at h1
    simp only [eqns, map_sub, map_mul, aeval_X, map_one, aevalEqPolynomial_8, Sum.elim_inr, sub_eq_zero] at h2
    have hreg := (regularIffCoeff 𝒮 c _ _).mpr ⟨h1, right_ne_zero_of_mul_eq_one h2⟩
    refine ⟨hreg, ?_⟩
    obtain ⟨hW, hAB⟩ := polynomialDistinct_9 𝒮 c hreg
    rw [submoduleMembership_25, matrixEqV_5 _ _ fun i => mul_ne_zero (mul_ne_zero hW (hAB (.inl i)).1)
      (hAB (.inl i)).2, DetFromBlocksInvOfEqNonsingInvTheory.matrixIff_34]
    refine ⟨Matrix.of fun p i' => w (.inr (p, i')), ?_⟩
    ext i i'
    have h3 := hw (.inr (.inr (i, i')))
    have e := fun p => aevalEqPolynomial_18 𝒮 c u w i p hW (hAB (.inl i)).1 (hAB (.inl i)).2
    simp only [eqns, map_sub, map_sum, map_mul, aeval_X, e, Sum.elim_inr, sub_eq_zero] at h3
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [Matrix.of_apply]
    rw [h3]
    split_ifs <;> simp

end Equivalence

section PairFilterLogUpdateCommData
variable {γ σ : Type} [Fintype γ] [Fintype σ] {s r n g : ℕ} (𝒮 : FieldCharZeroCharZeroData γ s (σ ⊕ Fin r))

omit [Fintype γ] [Fintype σ] in
theorem boundedDegree_21 {τ : Type} {b : ℕ} {P Q : MvPolynomial τ ℤ} (hP : Bounded b P) (hQ : Bounded b Q) :
    Bounded (b + 1) (P - Q) := by
  rw [sub_eq_add_neg]
  exact boundedDegree_6 hP (boundedDegree_5 hQ)

omit [Fintype γ] [Fintype σ] in
theorem boundedDegreeMvPolynomial_2 {τ : Type} (b : ℕ) : Bounded b (1 : MvPolynomial τ ℤ) := by
  simpa using boundedDegreeMvPolynomial_4 (σ := τ) (g := b) (m := 1) (by simpa using Nat.one_le_two_pow)

omit [Fintype γ] in
theorem boundedDegree_133 (p : Fin (card σ) ⊕ Fin s) (k : γ ⊕ Fin s) :
    Bounded (g + 1) (cardMvPolynomial_5 (r := r) (n := n) p k) := by
  rcases p with b | j <;> rcases k with k | j'
  · exact boundedDegree (by omega) (boundedDegreeMvPolynomial _)
  · exact boundedDegreeMvPolynomial_3 _
  · exact boundedDegreeMvPolynomial_3 _
  · simp only [cardMvPolynomial_5, Sum.elim_inr, Pi.single_apply]
    split_ifs
    · exact boundedDegreeMvPolynomial_2 _
    · exact boundedDegreeMvPolynomial_3 _

omit [Fintype γ] in
theorem boundedDegreeInrInl_2 {f : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)} (hf : SizedImpl g g f) :
    Bounded (4 * g + 1) (subst (inrInl_49 (σ := σ) (r := r) (n := n)) mvPolynomialInProof_235 (LocLocalTensorTensorData.lift Sum.inl f)) :=
  boundedDegree (by omega) (boundedDegree_107 _ _ (sizedLift Sum.inl_injective hf))

omit [Fintype γ] in
theorem boundedDegreeInrInl {f : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)} (hf : SizedImpl g g f) :
    Bounded (4 * g + 1)
      (subst (inrInl_49 (σ := σ) (r := r) (n := n)) mvPolynomialInProof_235 (LocLocalTensorTensorData.lift Sum.inl (Polynomial.derivative f))) :=
  boundedDegree (by omega) (boundedDegree_107 _ _ (sizedLift Sum.inl_injective (sizedDerivative hf)))

omit [Fintype γ] in
theorem boundedDegreeCard_19 (hW : SizedImpl g g 𝒮.W) (hB : SizedImpl g g 𝒮.B) (hA : ∀ l, SizedImpl g g (𝒮.A l)) :
    Bounded ((4 * g + 1) + (card σ + r) * ((4 * g + 1) + (4 * g + 1))) (valuationEqSubring (n := n) 𝒮) := by
  rw [valuationEqSubring, map_mul, map_prod]
  simp_rw [map_mul]
  have := boundedDegreeMembership_3 Finset.univ _ fun l _ =>
    boundedDegree_3 (boundedDegreeInrInl_2 (σ := σ) (r := r) (n := n) (hA l)) (boundedDegreeInrInl_2 hB)
  rw [Finset.card_univ, Fintype.card_sum, Fintype.card_fin] at this
  exact boundedDegree_3 (boundedDegreeInrInl hW) this

theorem boundedDegreeCard_12 (hγ : card γ ≤ g) (hW : SizedImpl g g 𝒮.W) (hB : SizedImpl g g 𝒮.B) (hA : ∀ l, SizedImpl g g (𝒮.A l))
    (i : σ) (p : Fin (card σ) ⊕ Fin s) : Bounded (16 * g + s + 21) (evalIdentity_2 (n := n) 𝒮 i p) := by
  have mono : ∀ {f : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)}, SizedImpl g g f → SizedImpl (g + 1) (g + 1) f :=
    fun hf => ⟨hf.1.trans (by omega), fun k => boundedDegree (by omega) (hf.2 k)⟩
  have h := boundedDegree_107 (inrInl_49 (σ := σ) (r := r) (n := n)) mvPolynomialInProof_235
    (sizedCard 𝒮 Sum.inl_injective (boundedDegree_133 p) (mono hW) (mono hB) (.inl i) (mono (hA _)))
  exact boundedDegree (by omega) h

variable [DecidableEq σ]

theorem boundedDegreeCard_11 (hγ : card γ ≤ g) (hW : SizedImpl g g 𝒮.W) (hB : SizedImpl g g 𝒮.B) (hA : ∀ l, SizedImpl g g (𝒮.A l))
    (j : Unit ⊕ Unit ⊕ (σ × σ)) : Bounded (16 * (card σ + r + s + g + 2) ^ 2) (eqns (n := n) 𝒮 j) := by
  have hN : 2 ≤ card σ + r + s + g + 2 := by omega
  have hsq : 2 * (card σ + r + s + g + 2) ≤ (card σ + r + s + g + 2) ^ 2 := by nlinarith
  rcases j with _ | _ | ⟨i, i'⟩
  · refine boundedDegree ?_ (boundedDegreeInrInl_2 (σ := σ) (r := r) (n := n) hW)
    nlinarith
  · have h := boundedDegree_21
      (boundedDegree_3 (boundedDegreeMvPolynomial (.inr (.inr (.inl ())) : CardCarrierCarrier γ σ s r n)) (boundedDegreeCard_19 𝒮 hW hB hA))
      (boundedDegreeMvPolynomial_2 _)
    refine boundedDegree ?_ h
    have hm := Nat.mul_le_mul (show card σ + r ≤ card σ + r + s + g + 2 by omega)
      (show 4 * g + 1 + (4 * g + 1) ≤ 8 * (card σ + r + s + g + 2) by omega)
    nlinarith
  · have hs := boundedDegreeMembership_2 Finset.univ _ fun p _ =>
      boundedDegree_3 (boundedDegreeCard_12 𝒮 hγ hW hB hA i p) (boundedDegreeMvPolynomial (.inr (.inr (.inr (p, i'))) : CardCarrierCarrier γ σ s r n))
    simp only [Finset.card_univ, Fintype.card_sum, Fintype.card_fin] at hs
    have hc : Bounded (16 * g + s + 21 + 1 + (card σ + s))
        (if i = i' then 1 else 0 : MvPolynomial (CardCarrierCarrier γ σ s r n) ℤ) := by
      split_ifs
      · exact boundedDegreeMvPolynomial_2 _
      · exact boundedDegreeMvPolynomial_3 _
    refine boundedDegree ?_ (boundedDegree_21 hs hc)
    nlinarith

end PairFilterLogUpdateCommData

end SubstEquivalenceTheory

open SubstEquivalenceTheory in
theorem haCard : MvPolynomialCardCondition_38 := by
  intro a G hG γ σ _ _ _ s r n g 𝒮 ρ hs ha hn hS
  obtain ⟨hγ, hW, hB, hA, -⟩ := hS
  have ha' : card σ + r + 1 ≤ a := (Nat.le_self_pow (Nat.succ_ne_zero _) _).trans ha
  have hX : 64 * (a + g + 2) ^ 2 ≤ G g := by
    have h1 : 2 ^ 6 * (a + g + 2) ^ 2 ≤ (a + g + 2) ^ 6 * (a + g + 2) ^ 2 :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) 6)
    have h2 : (a + g + 2) ^ 6 * (a + g + 2) ^ 2 ≤ (a + g + 2) ^ (a + 10) ^ 2 := by
      rw [← pow_add]
      exact Nat.pow_le_pow_right (by omega) (by nlinarith)
    exact (h1.trans h2).trans (hG.2 g)
  have hN : 16 * (card σ + r + s + g + 2) ^ 2 ≤ 64 * (a + g + 2) ^ 2 := by
    have : card σ + r + s + g + 2 ≤ 2 * (a + g + 2) := by omega
    calc 16 * (card σ + r + s + g + 2) ^ 2 ≤ 16 * (2 * (a + g + 2)) ^ 2 := by gcongr
      _ = 64 * (a + g + 2) ^ 2 := by ring
  refine ⟨CardCarrier_5 σ s, Unit ⊕ Unit ⊕ (σ × σ), inferInstance, inferInstance, eqns 𝒮, ?_,
    fun j => boundedDegree (hN.trans hX) (boundedDegreeCard_11 𝒮 hγ hW hB hA j), fun S _ _ c u => aevalEqZero_89 𝒮 c u⟩
  simp only [CardCarrier_5, Fintype.card_sum, Fintype.card_unit, Fintype.card_prod, Fintype.card_fin]
  nlinarith

end Arithmetic.Variants.Toolkit.ParameterDependence.SystemValuationCondition
