import P.ArithmeticMiyaokaYau.NodalCharts.ReverseCondition

noncomputable section

namespace Arithmetic.Parshin.ToLinearMapSmulEqZModAddRightData

open SmoothCurve AlgebraicGeometry Polynomial IntermediateField KaehlerDifferential
open scoped TensorProduct

namespace presMvPolynomial

section Adjoin
variable {k : Type} [Field k] (A : k[X])

abbrev algebraMapIffMul : k[X][X] := Polynomial.X ^ 2 - C A

lemma monicInProof_27 : (algebraMapIffMul A).Monic := monic_X_pow_sub_C A (by norm_num)

lemma natDegreeIdentity_22 : (algebraMapIffMul A).natDegree = 2 := natDegree_X_pow_sub_C

lemma zEqAdjoinRoot (z : AdjoinRoot (algebraMapIffMul A)) :
    ∃ P Q : k[X], z = AdjoinRoot.of _ P + AdjoinRoot.of _ Q * AdjoinRoot.root _ := by
  obtain ⟨h, rfl⟩ := AdjoinRoot.mk_surjective z
  have hd : (h %ₘ algebraMapIffMul A).degree ≤ 1 := by
    have := degree_modByMonic_lt h (monicInProof_27 A)
    rw [degree_eq_natDegree (monicInProof_27 A).ne_zero, natDegreeIdentity_22] at this
    exact Order.le_of_lt_succ this
  refine ⟨(h %ₘ algebraMapIffMul A).coeff 0, (h %ₘ algebraMapIffMul A).coeff 1, ?_⟩
  have e1 : AdjoinRoot.mk (algebraMapIffMul A) h = AdjoinRoot.mk (algebraMapIffMul A) (h %ₘ algebraMapIffMul A) := by
    conv_lhs => rw [← modByMonic_add_div h (algebraMapIffMul A)]
    simp [AdjoinRoot.mk_self]
  rw [e1]
  conv_lhs => rw [eq_X_add_C_of_degree_le_one hd]
  simp only [map_add, map_mul, AdjoinRoot.mk_C, AdjoinRoot.mk_X]
  ring

lemma pIdentity_45 {P Q : k[X]}
    (h : AdjoinRoot.of (algebraMapIffMul A) P + AdjoinRoot.of _ Q * AdjoinRoot.root _ = 0) : P = 0 ∧ Q = 0 := by
  have e : AdjoinRoot.mk (algebraMapIffMul A) (C P + C Q * Polynomial.X) = 0 := by
    simpa only [map_add, map_mul, AdjoinRoot.mk_C, AdjoinRoot.mk_X] using h
  rw [AdjoinRoot.mk_eq_zero] at e
  have h0 : C P + C Q * Polynomial.X = 0 := by
    refine eq_zero_of_dvd_of_degree_lt e ?_
    rw [degree_eq_natDegree (monicInProof_27 A).ne_zero, natDegreeIdentity_22]
    rw [add_comm]; exact degree_linear_lt
  constructor
  · simpa using congrArg (coeff · 0) h0
  · simpa using congrArg (coeff · 1) h0

lemma adjoinRootIdentity_8 : AdjoinRoot.root (algebraMapIffMul A) ^ 2 = AdjoinRoot.of _ A := by
  have := AdjoinRoot.mk_self (f := algebraMapIffMul A)
  rw [map_sub, map_pow, AdjoinRoot.mk_X, AdjoinRoot.mk_C, sub_eq_zero] at this
  exact this

lemma isReducedAdjoinRoot_2 (hA : A ≠ 0) (h2 : (2 : k) ≠ 0) : IsReduced (AdjoinRoot (algebraMapIffMul A)) := by
  rw [isReduced_iff_pow_one_lt 2 (by norm_num)]
  intro z hz
  obtain ⟨P, Q, rfl⟩ := zEqAdjoinRoot A z
  have e : (AdjoinRoot.of (algebraMapIffMul A) P + AdjoinRoot.of _ Q * AdjoinRoot.root _) ^ 2 =
      AdjoinRoot.of (algebraMapIffMul A) (P ^ 2 + Q ^ 2 * A) +
        AdjoinRoot.of _ (2 * P * Q) * AdjoinRoot.root _ := by
    have := adjoinRootIdentity_8 A
    simp only [map_add, map_mul, map_pow, map_ofNat]
    linear_combination (AdjoinRoot.of (algebraMapIffMul A) Q) ^ 2 * this
  rw [e] at hz
  obtain ⟨h1, h2'⟩ := pIdentity_45 A hz
  have hAddLePmin : (2 : k[X]) ≠ 0 := by
    intro h; apply h2; simpa using congrArg (coeff · 0) h
  have hPQ : P = 0 ∨ Q = 0 := by
    rcases mul_eq_zero.mp h2' with h | h
    · rcases mul_eq_zero.mp h with h | h
      · exact absurd h hAddLePmin
      · exact Or.inl h
    · exact Or.inr h
  rcases hPQ with rfl | rfl
  · have : Q ^ 2 * A = 0 := by simpa using h1
    rcases mul_eq_zero.mp this with h | h
    · simp [pow_eq_zero_iff two_ne_zero |>.mp h]
    · exact absurd h hA
  · have : P ^ 2 = 0 := by simpa using h1
    simp [pow_eq_zero_iff two_ne_zero |>.mp this]

end Adjoin

end presMvPolynomial

namespace presMvPolynomial

section Basic
variable {F K : Type} [Field F] [Field K] [Algebra F K] {O : ValuationSubring F} {x y : K}

lemma aevalIdentity_455 (p : O[X]) : aeval x (p.map O.subtype) = aeval x p :=
  aeval_map_algebraMap F x p

lemma aevalMembership_18 (p : O[X]) : aeval x p ∈ F⟮x⟯ := by
  rw [← aevalIdentity_455]
  exact algebra_adjoin_le_adjoin F _ (aeval_mem_adjoin_singleton F _)

lemma pEqZero_13 (hx : Transcendental F x) {p : O[X]} (h : aeval x p = 0) : p = 0 := by
  have h0 : p.map O.subtype = 0 := by
    by_contra hNeInProof
    exact hx ⟨_, hNeInProof, by rw [aevalIdentity_455]; exact h⟩
  exact Polynomial.map_injective _ Subtype.val_injective (by simpa using h0)

lemma toPIdentity (hx : Transcendental F x) (hy : y ∉ F⟮x⟯) {p q : O[X]}
    (h : aeval x p + aeval x q * y = 0) : p = 0 ∧ q = 0 := by
  have hq : q = 0 := by
    by_contra hq
    have hq' : aeval x q ≠ 0 := fun h0 => hq (pEqZero_13 hx h0)
    apply hy
    have : y = -(aeval x p) / aeval x q := by
      field_simp
      linear_combination h
    rw [this]
    exact div_mem (neg_mem (aevalMembership_18 p)) (aevalMembership_18 q)
  subst hq
  simp only [map_zero, zero_mul, add_zero] at h
  exact ⟨pEqZero_13 hx h, rfl⟩

end Basic

end presMvPolynomial

namespace presMvPolynomial

section EtaleCoordinates
variable {F K : Type} [Field F] [Field K] [Algebra F K] {O : ValuationSubring F} {x y : K}

def polynomialInProof_15 (hrep : ∀ z : K, z ∈ existsCharZeroIsAlgClosed_2 O x ↔ ∃ p q : O[X], z = aeval x p + aeval x q * y) :
    existsCharZeroIsAlgClosed_2 O x := ⟨x, (hrep x).2 ⟨Polynomial.X, 0, by simp⟩⟩

def adjoinRoot_5 (hrep : ∀ z : K, z ∈ existsCharZeroIsAlgClosed_2 O x ↔ ∃ p q : O[X], z = aeval x p + aeval x q * y) :
    existsCharZeroIsAlgClosed_2 O x := ⟨y, (hrep y).2 ⟨0, 1, by simp⟩⟩

variable (hrep : ∀ z : K, z ∈ existsCharZeroIsAlgClosed_2 O x ↔ ∃ p q : O[X], z = aeval x p + aeval x q * y)

lemma polynomialIdentity_6 (p : O[X]) : ((aeval (polynomialInProof_15 hrep) p : existsCharZeroIsAlgClosed_2 O x) : K) = aeval x p :=
  aeval_subalgebra_coe p _ _

lemma rep (b : existsCharZeroIsAlgClosed_2 O x) :
    ∃ p q : O[X], b = aeval (polynomialInProof_15 hrep) p + aeval (polynomialInProof_15 hrep) q * adjoinRoot_5 hrep := by
  obtain ⟨p, q, h⟩ := (hrep b).1 b.2
  exact ⟨p, q, Subtype.ext (by simp [polynomialIdentity_6, h, adjoinRoot_5])⟩

lemma pIdentity_57 (hx : Transcendental F x) (hy : y ∉ F⟮x⟯) {p q : O[X]}
    (h : aeval (polynomialInProof_15 hrep) p + aeval (polynomialInProof_15 hrep) q * adjoinRoot_5 hrep = 0) : p = 0 ∧ q = 0 := by
  refine toPIdentity hx hy ?_
  have := congrArg Subtype.val h
  simpa [polynomialIdentity_6, adjoinRoot_5] using this

lemma powEqAeval_3 {a : O[X]} (h : y ^ 2 = aeval x (a.map O.subtype)) : adjoinRoot_5 hrep ^ 2 = aeval (polynomialInProof_15 hrep) a := by
  apply Subtype.ext
  simp [polynomialIdentity_6, adjoinRoot_5, h, aevalIdentity_455]

def val : Fin 2 → existsCharZeroIsAlgClosed_2 O x := ![adjoinRoot_5 hrep, polynomialInProof_15 hrep]

def rel (a : O[X]) : MvPolynomial (Fin 2) O := MvPolynomial.X 0 ^ 2 - aeval (MvPolynomial.X 1) a

lemma mvPolynomialEqAeval_53 (p : O[X]) :
    MvPolynomial.aeval (val hrep) (aeval (MvPolynomial.X 1 : MvPolynomial (Fin 2) O) p) =
      aeval (polynomialInProof_15 hrep) p := by
  rw [← Polynomial.aeval_algHom_apply]; simp [val]

lemma surjectiveMvPolynomial : Function.Surjective (MvPolynomial.aeval (R := O) (val hrep)) := by
  intro b
  obtain ⟨p, q, rfl⟩ := rep hrep b
  refine ⟨aeval (MvPolynomial.X 1) p + aeval (MvPolynomial.X 1) q * MvPolynomial.X 0, ?_⟩
  simp only [map_add, map_mul, mvPolynomialEqAeval_53]
  simp [val]

lemma reduce (a : O[X]) (f : MvPolynomial (Fin 2) O) : ∃ p q : O[X],
    f - (aeval (MvPolynomial.X 1) p + aeval (MvPolynomial.X 1) q * MvPolynomial.X 0) ∈
      Ideal.span {rel a} := by
  induction f using MvPolynomial.induction_on with
  | C c => exact ⟨C c, 0, by simp⟩
  | add f g hf hg =>
    obtain ⟨p, q, h⟩ := hf
    obtain ⟨p', q', h'⟩ := hg
    refine ⟨p + p', q + q', ?_⟩
    convert add_mem h h' using 1
    simp only [map_add]; ring
  | mul_X f n hf =>
    obtain ⟨p, q, h⟩ := hf
    fin_cases n
    · refine ⟨q * a, p, ?_⟩
      have hr : rel a ∈ Ideal.span {rel a} := Ideal.subset_span rfl
      convert add_mem (Ideal.mul_mem_right (MvPolynomial.X 0) _ h)
        (Ideal.mul_mem_left _ (aeval (MvPolynomial.X 1) q) hr) using 1
      simp only [rel, map_mul]; simp; ring
    · refine ⟨p * Polynomial.X, q * Polynomial.X, ?_⟩
      convert Ideal.mul_mem_right (MvPolynomial.X 1) _ h using 1
      simp only [map_mul]; simp; ring

end EtaleCoordinates

end presMvPolynomial

namespace presMvPolynomial

section MatrixAttributeFromColsData
variable {F K : Type} [Field F] [Field K] [Algebra F K] {O : ValuationSubring F} {x y : K}
  {a : O[X]}
variable (hrep : ∀ z : K, z ∈ existsCharZeroIsAlgClosed_2 O x ↔ ∃ p q : O[X], z = aeval x p + aeval x q * y)

lemma idealEqRingHom (hx : Transcendental F x) (hy : y ∉ F⟮x⟯)
    (h2 : y ^ 2 = aeval x (a.map O.subtype)) :
    RingHom.ker (MvPolynomial.aeval (R := O) (val hrep)) = Ideal.span {rel a} := by
  have hrel : MvPolynomial.aeval (val hrep) (rel a) = 0 := by
    simp only [rel, map_sub, map_pow, mvPolynomialEqAeval_53]
    simp [val, powEqAeval_3 hrep h2]
  apply le_antisymm
  · intro f hf
    obtain ⟨p, q, h⟩ := reduce a f
    have hk : Ideal.span {rel a} ≤ RingHom.ker (MvPolynomial.aeval (R := O) (val hrep)) := by
      rw [Ideal.span_le, Set.singleton_subset_iff]; exact hrel
    have h0 := hk h
    rw [RingHom.mem_ker] at hf h0
    rw [map_sub, hf, zero_sub, neg_eq_zero] at h0
    simp only [map_add, map_mul, mvPolynomialEqAeval_53] at h0
    obtain ⟨rfl, rfl⟩ := pIdentity_57 hrep hx hy (by simpa [val] using h0)
    simpa using h
  · rw [Ideal.span_le, Set.singleton_subset_iff]; exact hrel

def presImpl (hx : Transcendental F x) (hy : y ∉ F⟮x⟯) (h2 : y ^ 2 = aeval x (a.map O.subtype)) :
    Algebra.Presentation O (existsCharZeroIsAlgClosed_2 O x) (Fin 2) (Fin 1) where
  toGenerators := Algebra.Generators.ofSurjective (val hrep) (surjectiveMvPolynomial hrep)
  relation := fun _ => rel a
  span_range_relation_eq_ker := by
    rw [Algebra.Generators.ker_eq_ker_aeval_val, Set.range_const]
    exact (idealEqRingHom hrep hx hy h2).symm

lemma arithmeticEqMvPolynomial (p : MvPolynomial (Fin 2) O) :
    Arithmetic.SmoothCurve.jacobianWith (fun _ : Fin 1 => rel a) p =
      -(MvPolynomial.pderiv 0 p * aeval (MvPolynomial.X 1) (derivative a)) -
        MvPolynomial.pderiv 1 p * (2 * MvPolynomial.X 0) := by
  unfold Arithmetic.SmoothCurve.jacobianWith
  rw [Matrix.det_fin_two]
  simp [rel, Derivation.map_aeval, MvPolynomial.pderiv_X]

end MatrixAttributeFromColsData

end presMvPolynomial

namespace presMvPolynomial

section PolynomialIdentityCondition
variable {F K : Type} [Field F] [Field K] [Algebra F K] {O : ValuationSubring F} {x y : K}
  {a : O[X]}
variable (hrep : ∀ z : K, z ∈ existsCharZeroIsAlgClosed_2 O x ↔ ∃ p q : O[X], z = aeval x p + aeval x q * y)
variable {δ : Derivation O (existsCharZeroIsAlgClosed_2 O x) (existsCharZeroIsAlgClosed_2 O x)}
variable (hδ : ∀ p, δ (MvPolynomial.aeval (val hrep) p) =
  MvPolynomial.aeval (val hrep) (Arithmetic.SmoothCurve.jacobianWith (fun _ : Fin 1 => rel a) p))
include hδ

lemma aevalIdentity_600 : δ (adjoinRoot_5 hrep) = -aeval (polynomialInProof_15 hrep) (derivative a) := by
  have := hδ (MvPolynomial.X 0)
  rw [arithmeticEqMvPolynomial, map_sub, map_neg, map_mul, mvPolynomialEqAeval_53] at this
  simpa [val, MvPolynomial.pderiv_X] using this

lemma polynomialEqMul : δ (polynomialInProof_15 hrep) = -(2 * adjoinRoot_5 hrep) := by
  have := hδ (MvPolynomial.X 1)
  rw [arithmeticEqMvPolynomial] at this
  simpa [val, mvPolynomialEqAeval_53, MvPolynomial.pderiv_X] using this

lemma idealMembership_30 (b : existsCharZeroIsAlgClosed_2 O x) : δ b ∈ Ideal.span {adjoinRoot_5 hrep, aeval (polynomialInProof_15 hrep) (derivative a)} := by
  obtain ⟨q, rfl⟩ := surjectiveMvPolynomial hrep b
  rw [hδ, arithmeticEqMvPolynomial, Ideal.mem_span_pair]
  refine ⟨-(2 * MvPolynomial.aeval (val hrep) (MvPolynomial.pderiv 1 q)),
    -MvPolynomial.aeval (val hrep) (MvPolynomial.pderiv 0 q), ?_⟩
  simp only [map_sub, map_neg, map_mul, mvPolynomialEqAeval_53, map_ofNat]
  simp only [val, Matrix.cons_val_zero, MvPolynomial.aeval_X]
  ring

lemma idealIdentity_10 (h2 : IsUnit (2 : O)) :
    Ideal.span (Set.range δ) = Ideal.span {adjoinRoot_5 hrep, aeval (polynomialInProof_15 hrep) (derivative a)} := by
  apply le_antisymm
  · rw [Ideal.span_le]
    rintro _ ⟨b, rfl⟩
    exact idealMembership_30 hrep hδ b
  · rw [Ideal.span_le, Set.insert_subset_iff, Set.singleton_subset_iff]
    obtain ⟨u, hu⟩ := h2
    constructor
    · have e : adjoinRoot_5 hrep = -(algebraMap O (existsCharZeroIsAlgClosed_2 O x) (u⁻¹ : Oˣ)) * δ (polynomialInProof_15 hrep) := by
        rw [polynomialEqMul hrep hδ]
        have : algebraMap O (existsCharZeroIsAlgClosed_2 O x) (u⁻¹ : Oˣ) * 2 = 1 := by
          rw [← map_ofNat (algebraMap O (existsCharZeroIsAlgClosed_2 O x)) 2, ← map_mul, ← hu, Units.inv_mul,
            map_one]
        linear_combination (-(adjoinRoot_5 hrep)) * this
      rw [e]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨_, rfl⟩)
    · have e : aeval (polynomialInProof_15 hrep) (derivative a) = -δ (adjoinRoot_5 hrep) := by rw [aevalIdentity_600 hrep hδ, neg_neg]
      rw [e]
      exact neg_mem (Ideal.subset_span ⟨_, rfl⟩)

end PolynomialIdentityCondition

end presMvPolynomial

namespace presMvPolynomial

section FieldOfModuli
variable {F K : Type} [Field F] [Field K] [Algebra F K] {O : ValuationSubring F} {x y : K}
variable (hrep : ∀ z : K, z ∈ existsCharZeroIsAlgClosed_2 O x ↔ ∃ p q : O[X], z = aeval x p + aeval x q * y)
include hrep

lemma fin : Module.Finite (Algebra.adjoin O {x}) (integralClosure (Algebra.adjoin O {x}) K) := by
  let submoduleZModDerivationGtGt : integralClosure (Algebra.adjoin O {x}) K := ⟨y, (adjoinRoot_5 hrep).2⟩
  classical
  refine ⟨⟨{1, submoduleZModDerivationGtGt}, ?_⟩⟩
  rw [Submodule.eq_top_iff']
  intro z
  obtain ⟨p, q, hz⟩ := (hrep z).1 z.2
  rw [Finset.coe_insert, Finset.coe_singleton, Submodule.mem_span_pair]
  refine ⟨⟨aeval x p, aeval_mem_adjoin_singleton O x⟩,
    ⟨aeval x q, aeval_mem_adjoin_singleton O x⟩, ?_⟩
  apply Subtype.ext
  simp [Algebra.smul_def, hz, submoduleZModDerivationGtGt]

lemma mvPolynomialEqEval (hd : adjoin F {x, y} = ⊤) : IsFractionRing (existsCharZeroIsAlgClosed_2 O x) K := by
  have key : ∀ z : K, z ∈ Subfield.closure (existsCharZeroIsAlgClosed_2 O x : Set K) := by
    have hF : ∀ f : F, algebraMap F K f ∈ Subfield.closure (existsCharZeroIsAlgClosed_2 O x : Set K) := by
      intro f
      rcases O.mem_or_inv_mem f with h | h
      · apply Subfield.subset_closure
        exact (existsCharZeroIsAlgClosed_2 O x).algebraMap_mem (⟨f, h⟩ : O)
      · have : algebraMap F K f = (algebraMap F K f⁻¹)⁻¹ := by simp
        rw [this]
        apply inv_mem
        apply Subfield.subset_closure
        exact (existsCharZeroIsAlgClosed_2 O x).algebraMap_mem (⟨f⁻¹, h⟩ : O)
    let S := (Subfield.closure (existsCharZeroIsAlgClosed_2 O x : Set K)).toIntermediateField hF
    have hle : adjoin F {x, y} ≤ S := by
      rw [adjoin_le_iff, Set.insert_subset_iff, Set.singleton_subset_iff]
      exact ⟨Subfield.subset_closure (polynomialInProof_15 hrep).2, Subfield.subset_closure (adjoinRoot_5 hrep).2⟩
    intro z
    have : z ∈ S := hle (hd ▸ IntermediateField.mem_top)
    exact this
  apply IsFractionRing.of_field
  intro z
  obtain ⟨b, hb, c, hc, e⟩ := Subfield.mem_closure_iff.1 (key z)
  have hB : ∀ w ∈ Subring.closure (existsCharZeroIsAlgClosed_2 O x : Set K), w ∈ existsCharZeroIsAlgClosed_2 O x := by
    intro w hw
    exact (Subring.closure_le (t := (existsCharZeroIsAlgClosed_2 O x).toSubring)).2 (fun _ h => h) hw
  exact ⟨⟨b, hB b hb⟩, ⟨c, hB c hc⟩, e.symm⟩

end FieldOfModuli

end presMvPolynomial

namespace presMvPolynomial

section Lift
variable {F K : Type} [Field F] [Field K] [Algebra F K] {O : ValuationSubring F} {x y : K}
  {a : O[X]}
variable (hrep : ∀ z : K, z ∈ existsCharZeroIsAlgClosed_2 O x ↔ ∃ p q : O[X], z = aeval x p + aeval x q * y)
variable (hx : Transcendental F x) (hy : y ∉ F⟮x⟯) (h2 : y ^ 2 = aeval x (a.map O.subtype))

def idealQuotient_3 {T : Type} [CommRing T] [Algebra O T] (φ : MvPolynomial (Fin 2) O →ₐ[O] T)
    (hφ : φ (rel a) = 0) : existsCharZeroIsAlgClosed_2 O x →ₐ[O] T :=
  (Ideal.Quotient.liftₐ (RingHom.ker (MvPolynomial.aeval (R := O) (val hrep))) φ (by
    intro q hq
    rw [idealEqRingHom hrep hx hy h2] at hq
    have : Ideal.span {rel a} ≤ RingHom.ker φ := by
      rw [Ideal.span_le, Set.singleton_subset_iff]; exact hφ
    exact this hq)).comp (Ideal.quotientKerAlgEquivOfSurjective (surjectiveMvPolynomial hrep)).symm.toAlgHom

lemma idealQuotientIdentity {T : Type} [CommRing T] [Algebra O T] (φ : MvPolynomial (Fin 2) O →ₐ[O] T)
    (hφ : φ (rel a) = 0) (q : MvPolynomial (Fin 2) O) :
    idealQuotient_3 hrep hx hy h2 φ hφ (MvPolynomial.aeval (val hrep) q) = φ q := by
  have e : MvPolynomial.aeval (val hrep) q =
      Ideal.quotientKerAlgEquivOfSurjective (surjectiveMvPolynomial hrep) (Ideal.Quotient.mk _ q) := rfl
  simp only [idealQuotient_3, AlgHom.comp_apply, e]
  erw [AlgEquiv.symm_apply_apply]
  rfl

omit hx hy h2 in
lemma fEqG_37 {T : Type} [CommRing T] [Algebra O T] (f g : existsCharZeroIsAlgClosed_2 O x →ₐ[O] T)
    (h0 : f (adjoinRoot_5 hrep) = g (adjoinRoot_5 hrep)) (h1 : f (polynomialInProof_15 hrep) = g (polynomialInProof_15 hrep)) : f = g := by
  have e : f.comp (MvPolynomial.aeval (val hrep)) = g.comp (MvPolynomial.aeval (val hrep)) := by
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i <;> simp [val, h0, h1]
  ext b
  obtain ⟨q, rfl⟩ := surjectiveMvPolynomial hrep b
  exact AlgHom.congr_fun e q

omit hx hy h2 in
lemma mvPolynomialIdentity_154 : adjoinRoot_5 hrep = MvPolynomial.aeval (R := O) (val hrep) (MvPolynomial.X 0) := by simp [val]

omit hx hy h2 in
lemma polynomialEqMvPolynomial_4 : polynomialInProof_15 hrep = MvPolynomial.aeval (R := O) (val hrep) (MvPolynomial.X 1) := by simp [val]

end Lift

end presMvPolynomial

namespace presMvPolynomial

section Final
variable {F K : Type} [Field F] [Field K] [Algebra F K] {O : ValuationSubring F} {x y : K}
  {a : O[X]}
variable (hrep : ∀ z : K, z ∈ existsCharZeroIsAlgClosed_2 O x ↔ ∃ p q : O[X], z = aeval x p + aeval x q * y)
variable (hx : Transcendental F x) (hy : y ∉ F⟮x⟯) (h2 : y ^ 2 = aeval x (a.map O.subtype))

include hx hy h2 in
lemma formallyUnramifiedIdeal (hU : Algebra.FormallyUnramified O (O[X] ⧸ Ideal.span {a, derivative a})) :
    Algebra.FormallyUnramified O
      (existsCharZeroIsAlgClosed_2 O x ⧸ Ideal.span {adjoinRoot_5 hrep, aeval (polynomialInProof_15 hrep) (derivative a)}) := by
  set J := Ideal.span {adjoinRoot_5 hrep, aeval (polynomialInProof_15 hrep) (derivative a)} with hJImpl
  let φ : O[X] →ₐ[O] existsCharZeroIsAlgClosed_2 O x ⧸ J := (Ideal.Quotient.mkₐ O J).comp (aeval (polynomialInProof_15 hrep))
  have hyJImpl : adjoinRoot_5 hrep ∈ J := Ideal.subset_span (by simp)
  have hDMemJ : aeval (polynomialInProof_15 hrep) (derivative a) ∈ J := Ideal.subset_span (by simp)
  have hs : Function.Surjective φ := by
    intro z
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective z
    obtain ⟨p, q, rfl⟩ := rep hrep b
    refine ⟨p, ?_⟩
    have hy0 : Ideal.Quotient.mk J (adjoinRoot_5 hrep) = 0 := Ideal.Quotient.eq_zero_iff_mem.2 hyJImpl
    simp [φ, hy0]
  have hk : RingHom.ker φ = Ideal.span {a, derivative a} := by
    apply le_antisymm
    · intro p hp
      rw [RingHom.mem_ker] at hp
      have hm : aeval (polynomialInProof_15 hrep) p ∈ J := Ideal.Quotient.eq_zero_iff_mem.1 hp
      obtain ⟨c, d, hcd⟩ := Ideal.mem_span_pair.1 hm
      obtain ⟨c1, c2, rfl⟩ := rep hrep c
      obtain ⟨d1, d2, rfl⟩ := rep hrep d
      have hsq := powEqAeval_3 hrep h2
      obtain ⟨h0, -⟩ := pIdentity_57 hrep hx hy (p := p - c2 * a - d1 * derivative a)
        (q := -(c1 + d2 * derivative a)) (by
          simp only [map_sub, map_mul, map_add, map_neg]
          linear_combination (-1 : existsCharZeroIsAlgClosed_2 O x) * hcd + aeval (polynomialInProof_15 hrep) c2 * hsq)
      rw [Ideal.mem_span_pair]
      exact ⟨c2, d1, by linear_combination -h0⟩
    · rw [Ideal.span_le, Set.insert_subset_iff, Set.singleton_subset_iff]
      constructor
      · show φ a = 0
        simp only [φ, AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk]
        rw [← powEqAeval_3 hrep h2]
        exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.pow_mem_of_mem J hyJImpl 2 (by norm_num))
      · show φ (derivative a) = 0
        simp only [φ, AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk]
        exact Ideal.Quotient.eq_zero_iff_mem.2 hDMemJ
  exact Algebra.FormallyUnramified.of_equiv
    ((Ideal.quotientEquivAlgOfEq O hk.symm).trans (Ideal.quotientKerAlgEquivOfSurjective hs))

variable {δ : Derivation O (existsCharZeroIsAlgClosed_2 O x) (existsCharZeroIsAlgClosed_2 O x)}
variable (hδ : ∀ p, δ (MvPolynomial.aeval (val hrep) p) =
  MvPolynomial.aeval (val hrep) (Arithmetic.SmoothCurve.jacobianWith (fun _ : Fin 1 => rel a) p))

include hδ in
lemma valueEqZero_1456 (h2u : IsUnit (2 : O)) {k : Type} [Field k] [Algebra O k] (p : existsCharZeroIsAlgClosed_2 O x →ₐ[O] k)
    (hp : ∀ b, p (δ b) = 0) : p (adjoinRoot_5 hrep) = 0 := by
  have := hp (polynomialInProof_15 hrep)
  rw [polynomialEqMul hrep hδ, map_neg, map_mul, map_ofNat, neg_eq_zero] at this
  have hAddLePmin : (2 : k) ≠ 0 := by
    have := h2u.map (algebraMap O k)
    rw [map_ofNat] at this
    exact this.ne_zero
  exact (mul_eq_zero.1 this).resolve_left hAddLePmin

include hx hy h2 hδ in
lemma pointsImpl (h2u : IsUnit (2 : O)) (k : Type) [Field k] [Algebra O k] :
    Nonempty ({p : existsCharZeroIsAlgClosed_2 O x →ₐ[O] k // ∀ b, p (δ b) = 0} ≃
      {c : k // aeval c a = 0 ∧ aeval c a.derivative = 0}) := by
  have hc : ∀ c : {c : k // aeval c a = 0 ∧ aeval c a.derivative = 0},
      (MvPolynomial.aeval ![0, c.1] : MvPolynomial (Fin 2) O →ₐ[O] k) (rel a) = 0 := by
    intro c
    rw [rel, map_sub, map_pow, ← Polynomial.aeval_algHom_apply]
    simp [c.2.1]
  have hcx : ∀ c, idealQuotient_3 hrep hx hy h2 _ (hc c) (polynomialInProof_15 hrep) = c.1 := by
    intro c; rw [polynomialEqMvPolynomial_4 hrep, idealQuotientIdentity]; simp
  have hcyImpl : ∀ c, idealQuotient_3 hrep hx hy h2 _ (hc c) (adjoinRoot_5 hrep) = 0 := by
    intro c; rw [mvPolynomialIdentity_154 hrep, idealQuotientIdentity]; simp
  refine ⟨{
    toFun := fun p => ⟨p.1 (polynomialInProof_15 hrep), ?_, ?_⟩
    invFun := fun c => ⟨idealQuotient_3 hrep hx hy h2 _ (hc c), ?_⟩
    left_inv := ?_
    right_inv := ?_ }⟩
  · rw [Polynomial.aeval_algHom_apply, ← powEqAeval_3 hrep h2, map_pow, valueEqZero_1456 hrep hδ h2u p.1 p.2,
      zero_pow two_ne_zero]
  · rw [Polynomial.aeval_algHom_apply]
    have := p.2 (adjoinRoot_5 hrep)
    rwa [aevalIdentity_600 hrep hδ, map_neg, neg_eq_zero] at this
  · have hle : Ideal.span {adjoinRoot_5 hrep, aeval (polynomialInProof_15 hrep) (derivative a)} ≤
        RingHom.ker (idealQuotient_3 hrep hx hy h2 _ (hc c)) := by
      rw [Ideal.span_le, Set.insert_subset_iff, Set.singleton_subset_iff]
      refine ⟨hcyImpl c, ?_⟩
      show _ = _
      rw [← Polynomial.aeval_algHom_apply, hcx c]
      exact c.2.2
    exact fun b => hle (idealMembership_30 hrep hδ b)
  · intro p
    apply Subtype.ext
    apply fEqG_37 hrep
    · rw [hcyImpl, valueEqZero_1456 hrep hδ h2u p.1 p.2]
    · rw [hcx]
  · intro c
    apply Subtype.ext
    exact hcx c

end Final

end presMvPolynomial

namespace presMvPolynomial

section Red
variable {F K : Type} [Field F] [Field K] [Algebra F K] {O : ValuationSubring F} {x y : K}
  {a : O[X]}
variable (hrep : ∀ z : K, z ∈ existsCharZeroIsAlgClosed_2 O x ↔ ∃ p q : O[X], z = aeval x p + aeval x q * y)
variable (hx : Transcendental F x) (hy : y ∉ F⟮x⟯) (h2 : y ^ 2 = aeval x (a.map O.subtype))

include hrep hx hy h2 in
lemma polynomialIdentity (h2u : IsUnit (2 : O)) (hn : ∃ n, IsUnit (a.coeff n)) (k : Type) [Field k]
    [Algebra O k] :
    _root_.IsReduced (k ⊗[O] existsCharZeroIsAlgClosed_2 O x) := by
  set A : k[X] := a.map (algebraMap O k) with hAEqAdd
  have hA : A ≠ 0 := by
    obtain ⟨n, hn⟩ := hn
    intro h
    have := congrArg (coeff · n) h
    simp only [hAEqAdd, coeff_map, coeff_zero] at this
    exact (hn.map (algebraMap O k)).ne_zero this
  have hAddLePmin : (2 : k) ≠ 0 := by
    have := h2u.map (algebraMap O k)
    rw [map_ofNat] at this
    exact this.ne_zero
  have := isReducedAdjoinRoot_2 A hA hAddLePmin
  have eqvInProof_52 : ∀ {T : Type} [CommRing T] [Algebra O T] [Algebra k T] [IsScalarTower O k T] (t : T),
      aeval t A = aeval t a := fun t => aeval_map_algebraMap k t a
  have haAImpl : aeval (AdjoinRoot.of (algebraMapIffMul A) Polynomial.X) a = AdjoinRoot.of (algebraMapIffMul A) A := by
    rw [← AdjoinRoot.algebraMap_eq, Polynomial.aeval_algebraMap_apply, ← eqvInProof_52,
      aeval_X_left_apply]
  have hψ : (MvPolynomial.aeval ![AdjoinRoot.root (algebraMapIffMul A), AdjoinRoot.of (algebraMapIffMul A) Polynomial.X] :
      MvPolynomial (Fin 2) O →ₐ[O] AdjoinRoot (algebraMapIffMul A)) (rel a) = 0 := by
    rw [rel, map_sub, map_pow, ← Polynomial.aeval_algHom_apply]
    simp [haAImpl, adjoinRootIdentity_8]
  let idealQuotient_23 := idealQuotient_3 hrep hx hy h2 _ hψ
  let Ψ : k ⊗[O] existsCharZeroIsAlgClosed_2 O x →ₐ[k] AdjoinRoot (algebraMapIffMul A) :=
    Algebra.TensorProduct.lift (Algebra.ofId k _) idealQuotient_23 (fun _ _ => Commute.all _ _)
  have hMulLeLam : (algebraMapIffMul A).eval₂
      (aeval ((1 : k) ⊗ₜ[O] polynomialInProof_15 hrep) : k[X] →ₐ[k] k ⊗[O] existsCharZeroIsAlgClosed_2 O x)
      ((1 : k) ⊗ₜ[O] adjoinRoot_5 hrep) = 0 := by
    rw [eval₂_sub, eval₂_X_pow, eval₂_C, sub_eq_zero]
    simp only [AlgHom.coe_toRingHom]
    rw [eqvInProof_52,
      show ((1 : k) ⊗ₜ[O] polynomialInProof_15 hrep) = Algebra.TensorProduct.includeRight (polynomialInProof_15 hrep) from rfl,
      Polynomial.aeval_algHom_apply, ← powEqAeval_3 hrep h2, map_pow]
    rfl
  let toAffinePoint_50 : AdjoinRoot (algebraMapIffMul A) →ₐ[k] k ⊗[O] existsCharZeroIsAlgClosed_2 O x :=
    AdjoinRoot.liftAlgHom (algebraMapIffMul A) (aeval ((1 : k) ⊗ₜ[O] polynomialInProof_15 hrep)) ((1 : k) ⊗ₜ[O] adjoinRoot_5 hrep)
      hMulLeLam
  have e : toAffinePoint_50.comp Ψ = AlgHom.id k _ := by
    apply Algebra.TensorProduct.ext (Subsingleton.elim _ _)
    apply fEqG_37 hrep
    · simp only [AlgHom.comp_apply, AlgHom.restrictScalars_apply,
        Algebra.TensorProduct.includeRight_apply, AlgHom.id_apply]
      rw [show Ψ ((1 : k) ⊗ₜ[O] adjoinRoot_5 hrep) = idealQuotient_23 (adjoinRoot_5 hrep) by simp [Ψ]]
      rw [show idealQuotient_23 (adjoinRoot_5 hrep) = AdjoinRoot.root (algebraMapIffMul A) by
        simp only [idealQuotient_23]; rw [mvPolynomialIdentity_154 hrep, idealQuotientIdentity]; simp]
      simp [toAffinePoint_50]
    · simp only [AlgHom.comp_apply, AlgHom.restrictScalars_apply,
        Algebra.TensorProduct.includeRight_apply, AlgHom.id_apply]
      rw [show Ψ ((1 : k) ⊗ₜ[O] polynomialInProof_15 hrep) = idealQuotient_23 (polynomialInProof_15 hrep) by simp [Ψ]]
      rw [show idealQuotient_23 (polynomialInProof_15 hrep) = AdjoinRoot.of (algebraMapIffMul A) Polynomial.X by
        simp only [idealQuotient_23]; rw [polynomialEqMvPolynomial_4 hrep, idealQuotientIdentity]; simp]
      simp [toAffinePoint_50]
  refine isReduced_of_injective Ψ (fun s t h => ?_)
  have := congrArg toAffinePoint_50 h
  rwa [← AlgHom.comp_apply, ← AlgHom.comp_apply, e] at this

end Red

end presMvPolynomial

theorem presMvPolynomial : IntegralConditionCondition_4 := by
  intro hJImpl hRMembership F K _ _ _ O _ x y a h2u hd hsq hn hU
  have hrep := fun z => hRMembership F K O x y a h2u hd hsq z
  obtain ⟨hx, hadj, hy2, hy⟩ := hd
  obtain ⟨δ, hδ⟩ := hJImpl O (existsCharZeroIsAlgClosed_2 O x) 1 (presMvPolynomial.presImpl hrep hx hy hy2)
  have hLe_2 : ∀ p, δ (MvPolynomial.aeval (presMvPolynomial.val hrep) p) =
      MvPolynomial.aeval (presMvPolynomial.val hrep)
        (Arithmetic.SmoothCurve.jacobianWith (fun _ : Fin 1 => presMvPolynomial.rel a) p) := hδ
  refine ⟨presMvPolynomial.fin hrep, presMvPolynomial.mvPolynomialEqEval hrep hadj,
    fun k _ _ => presMvPolynomial.polynomialIdentity hrep hx hy hy2 h2u hn k, δ, ?_, ⟨1, _, hδ⟩, ?_,
    fun k _ _ => presMvPolynomial.pointsImpl hrep hx hy hy2 hLe_2 h2u k⟩
  · intro h
    obtain ⟨u, hu⟩ := h2u
    have h0 : (2 : existsCharZeroIsAlgClosed_2 O x) * presMvPolynomial.adjoinRoot_5 hrep = 0 := by
      have := presMvPolynomial.polynomialEqMul hrep hLe_2
      rw [h, Derivation.zero_apply] at this
      simpa using this.symm
    have hinv : algebraMap O (existsCharZeroIsAlgClosed_2 O x) (u⁻¹ : Oˣ) * 2 = 1 := by
      rw [← map_ofNat (algebraMap O (existsCharZeroIsAlgClosed_2 O x)) 2, ← map_mul, ← hu, Units.inv_mul, map_one]
    have hz : presMvPolynomial.adjoinRoot_5 hrep = 0 := by
      calc presMvPolynomial.adjoinRoot_5 hrep
          = (algebraMap O (existsCharZeroIsAlgClosed_2 O x) (u⁻¹ : Oˣ) * 2) * presMvPolynomial.adjoinRoot_5 hrep := by
            rw [hinv, one_mul]
        _ = algebraMap O (existsCharZeroIsAlgClosed_2 O x) (u⁻¹ : Oˣ) * (2 * presMvPolynomial.adjoinRoot_5 hrep) := by ring
        _ = 0 := by rw [h0, mul_zero]
    apply hy
    have : y = 0 := congrArg Subtype.val hz
    rw [this]
    exact zero_mem _
  · unfold Arithmetic.SmoothCurve.IsNodal
    rw [presMvPolynomial.idealIdentity_10 hrep hLe_2 h2u]
    exact presMvPolynomial.formallyUnramifiedIdeal hrep hx hy hy2 hU

end Arithmetic.Parshin.ToLinearMapSmulEqZModAddRightData
