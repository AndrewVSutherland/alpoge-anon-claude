module
public import P.DiophantineApplications.CurveDerivativeSizes.ArithmeticCondition

@[expose] public section

noncomputable section
namespace Arithmetic.CurveFunctionFields
open Corollaries.Curves Finset PowerSeries

namespace CharZeroCardCarrierCondition_9

section Leibniz
variable {k R : Type} [CommRing k] [CommRing R] [Algebra k R] (D : Derivation k R R)

theorem sumIdentity_132 {α : Type} (s : Finset α) (g : α → R) (n : ℕ) :
    (⇑D)^[n] (∑ a ∈ s, g a) = ∑ a ∈ s, (⇑D)^[n] (g a) := by
  induction n with
  | zero => simp
  | succ n ih => simp only [Function.iterate_succ_apply', ih, map_sum]

theorem powEqHasAntidiagonal_2 (n : ℕ) (a b : R) :
    (⇑D)^[n] (a * b) = ∑ ijImpl ∈ antidiagonal n, n.choose ijImpl.1 • ((⇑D)^[ijImpl.1] a * (⇑D)^[ijImpl.2] b) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_antidiagonal_choose_succ_nsmul (M := R) (fun i j => (⇑D)^[i] a * (⇑D)^[j] b) n]
    simp only [Function.iterate_succ_apply', ih, map_sum, map_nsmul, Derivation.leibniz, smul_eq_mul,
      smul_add, sum_add_distrib]
    congr 1
    refine sum_congr rfl fun ijImpl hij => ?_
    rw [n.choose_symm_of_eq_add (mem_antidiagonal.1 hij).symm, mul_comm]

end Leibniz

section Taylor
variable {k R : Type} [CommRing k] [Field R] [CharZero R] [Algebra k R] (D : Derivation k R R)

def aevalIdentity_10 (f : R) : PowerSeries R := PowerSeries.mk fun n => ((n.factorial : ℚ)⁻¹) • (⇑D)^[n] f

theorem coeffEqFactorial_2 (f : R) (n : ℕ) : coeff n (aevalIdentity_10 D f) = ((n.factorial : ℚ)⁻¹) • (⇑D)^[n] f :=
  coeff_mk _ _

theorem aevalIdentityIdentity_121 {c : R} (hc : D c = 0) : aevalIdentity_10 D c = C c := by
  ext (_ | n)
  · simp [coeffEqFactorial_2]
  · simp [coeffEqFactorial_2, Function.iterate_succ_apply, hc]

theorem aevalIdentityIdentity_128 (f g : R) : aevalIdentity_10 D (f + g) = aevalIdentity_10 D f + aevalIdentity_10 D g := by
  ext n
  simp [coeffEqFactorial_2, iterate_map_add, smul_add]

theorem aevalIdentityIdentity_97 (f g : R) : aevalIdentity_10 D (f * g) = aevalIdentity_10 D f * aevalIdentity_10 D g := by
  ext n
  rw [coeff_mul, coeffEqFactorial_2, powEqHasAntidiagonal_2, smul_sum]
  refine sum_congr rfl fun ⟨i, j⟩ hij => ?_
  obtain rfl : i + j = n := mem_antidiagonal.1 hij
  have h : ((i + j).choose j : R) * i.factorial * j.factorial = (i + j).factorial := by
    exact_mod_cast Nat.add_choose_mul_factorial_mul_factorial i j
  have hi : (i.factorial : R) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  have hj : (j.factorial : R) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  have hc : ((i + j).choose j : R) ≠ 0 := Nat.cast_ne_zero.2 (Nat.choose_pos (Nat.le_add_left _ _)).ne'
  simp only [coeffEqFactorial_2, Rat.smul_def, nsmul_eq_mul, Rat.cast_inv, Rat.cast_natCast]
  rw [Nat.choose_symm_add, ← h]
  field_simp

def powerSeriesMvPolynomial : R →+* PowerSeries R where
  toFun := aevalIdentity_10 D
  map_one' := aevalIdentityIdentity_121 D D.map_one_eq_zero
  map_mul' := aevalIdentityIdentity_97 D
  map_zero' := (aevalIdentityIdentity_121 D (map_zero D)).trans (map_zero C)
  map_add' := aevalIdentityIdentity_128 D

end Taylor

section Points
variable {k K : Type} [Field k] [Field K] [Algebra k K] {𝓑 : MatrixIsSymmHermiteHermiteData k K} {ι : Type} [DecidableEq ι]
  {P : PadicAlgClCondition 𝓑.D (𝓑.CardCarrier ⊕ ι)}

theorem inrIdentity_21 (p : 𝓑.CardCarrier ⊕ ι) (f : K) (n : ℕ) :
    (⇑(P.pd p))^[n] (P.x p f) = P.x p ((⇑𝓑.D)^[n] f) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [Function.iterate_succ_apply', ih, P.hEqInProof, ↓reduceIte]

theorem valueEqZero_1105 {p q : 𝓑.CardCarrier ⊕ ι} (h : p ≠ q) (f : K) : P.pd p (P.x q f) = 0 := by
  simp [P.hEqInProof, h]

theorem aevalIdentityEqPowerSeries (p : 𝓑.CardCarrier ⊕ ι) (f : K) : aevalIdentity_10 (P.pd p) (P.x p f) = PowerSeries.mk (factorialInProof_123 P p f) := by
  ext n
  rw [coeffEqFactorial_2, coeff_mk, factorialInProof_123, inrIdentity_21]

theorem powerSeriesEqAdd_2 (p : 𝓑.CardCarrier ⊕ ι) : PowerSeries.mk (factorialInProof_123 P p 𝓑.t) = X + C (P.x p 𝓑.t) := by
  ext (_ | _ | n)
  · simp [factorialInProof_123]
  · simp [factorialInProof_123, 𝓑.hOneIdentity]
  · simp [factorialInProof_123, Function.iterate_succ_apply, 𝓑.hOneIdentity, coeff_X]

theorem dualEqOne_3 [CharZero k] (𝓑 : MatrixIsSymmHermiteHermiteData k K) : ∑ l, 𝓑.dual l * 𝓑.ω l = 1 := by
  classical
  open IntermediateField in
  have : CharZero k⟮𝓑.t⟯ := charZero_of_injective_algebraMap (algebraMap k k⟮𝓑.t⟯).injective
  have : FiniteDimensional k⟮𝓑.t⟯ K := 𝓑.ω.finiteDimensional_of_finite
  have hrepr : ∀ (v : K) l, 𝓑.ω.repr v l = Algebra.trace k⟮𝓑.t⟯ K (v * 𝓑.dual l) := by
    intro v l
    conv_rhs => rw [← 𝓑.ω.sum_repr v]
    simp only [sum_mul, map_sum, smul_mul_assoc, LinearMap.map_smul, 𝓑.traceEqRepr, smul_eq_mul, mul_ite,
      mul_one, mul_zero, sum_ite_eq', mem_univ, ite_true]
  have htrImpl : ∀ y : K, Algebra.trace k⟮𝓑.t⟯ K (y * ∑ l, 𝓑.dual l * 𝓑.ω l) = Algebra.trace k⟮𝓑.t⟯ K y := by
    intro y
    rw [Algebra.trace_eq_matrix_trace 𝓑.ω y, Matrix.trace]
    simp only [Matrix.diag, Algebra.leftMulMatrix_eq_repr_mul, hrepr, mul_sum, map_sum]
    exact sum_congr rfl fun l _ => by ring_nf
  by_contra hNeInProof
  have h0 := htrImpl (∑ l, 𝓑.dual l * 𝓑.ω l - 1)⁻¹
  rw [← sub_eq_zero, ← map_sub, ← mul_sub_one, inv_mul_cancel₀ (sub_ne_zero.2 hNeInProof), ← map_one (algebraMap k⟮𝓑.t⟯ K),
    Algebra.trace_algebraMap, Module.finrank_eq_card_basis 𝓑.ω, nsmul_eq_mul, mul_one] at h0
  exact (Nat.cast_ne_zero.2 (Fintype.card_ne_zero)) h0

end Points

section Series
variable {k K : Type} [Field k] [Field K] [Algebra k K] {𝓑 : MatrixIsSymmHermiteHermiteData k K} {ι : Type} [DecidableEq ι]
  {P : PadicAlgClCondition 𝓑.D (𝓑.CardCarrier ⊕ ι)} {Y : EtaleCoordinatesCoordConstPrimesData P}

def MvPolynomialSupportCondition_3 (𝒪 : primeAlgebraicNumbers Y) (p : 𝓑.CardCarrier ⊕ ι) (f : Y.E) (F : PowerSeries P.L) : Prop :=
  ∃ h : f ∈ 𝒪.O (𝒪.pt p), 𝒪.powerSeriesEqTeichmuller p ⟨f, h⟩ = F

variable {𝒪 : primeAlgebraicNumbers Y} {p : 𝓑.CardCarrier ⊕ ι} {f g : Y.E} {F G : PowerSeries P.L}

theorem MvPolynomialSupportCondition_3.coeffIdentity_5 (h : MvPolynomialSupportCondition_3 𝒪 p f F) (n : ℕ) : 𝒪.coeff p n f = coeff n F := by
  obtain ⟨hf, rfl⟩ := h
  simp [primeAlgebraicNumbers.coeff, hf]

theorem MvPolynomialSupportCondition_3.isomorphicImpl (hF : MvPolynomialSupportCondition_3 𝒪 p f F) (hG : MvPolynomialSupportCondition_3 𝒪 p f G) : F = G := by
  obtain ⟨_, rfl⟩ := hF
  obtain ⟨_, rfl⟩ := hG
  rfl

theorem MvPolynomialSupportCondition_3.add (hf : MvPolynomialSupportCondition_3 𝒪 p f F) (hg : MvPolynomialSupportCondition_3 𝒪 p g G) : MvPolynomialSupportCondition_3 𝒪 p (f + g) (F + G) := by
  obtain ⟨hf, rfl⟩ := hf
  obtain ⟨hg, rfl⟩ := hg
  exact ⟨add_mem hf hg, map_add (𝒪.powerSeriesEqTeichmuller p) ⟨f, hf⟩ ⟨g, hg⟩⟩

theorem MvPolynomialSupportCondition_3.intermediateFieldGt (hf : MvPolynomialSupportCondition_3 𝒪 p f F) (hg : MvPolynomialSupportCondition_3 𝒪 p g G) : MvPolynomialSupportCondition_3 𝒪 p (f - g) (F - G) := by
  obtain ⟨hf, rfl⟩ := hf
  obtain ⟨hg, rfl⟩ := hg
  exact ⟨sub_mem hf hg, map_sub (𝒪.powerSeriesEqTeichmuller p) ⟨f, hf⟩ ⟨g, hg⟩⟩

theorem MvPolynomialSupportCondition_3.mul (hf : MvPolynomialSupportCondition_3 𝒪 p f F) (hg : MvPolynomialSupportCondition_3 𝒪 p g G) : MvPolynomialSupportCondition_3 𝒪 p (f * g) (F * G) := by
  obtain ⟨hf, rfl⟩ := hf
  obtain ⟨hg, rfl⟩ := hg
  exact ⟨mul_mem hf hg, map_mul (𝒪.powerSeriesEqTeichmuller p) ⟨f, hf⟩ ⟨g, hg⟩⟩

theorem MvPolynomialSupportCondition_3.smul (c : P.L) (hf : MvPolynomialSupportCondition_3 𝒪 p f F) : MvPolynomialSupportCondition_3 𝒪 p (c • f) (c • F) := by
  obtain ⟨hf, rfl⟩ := hf
  exact ⟨Subalgebra.smul_mem _ hf c, map_smul (𝒪.powerSeriesEqTeichmuller p) c ⟨f, hf⟩⟩

theorem oneMemMapOne : MvPolynomialSupportCondition_3 𝒪 p 1 1 := ⟨one_mem _, map_one _⟩

theorem algebraMapInProof_74 (c : P.L) : MvPolynomialSupportCondition_3 𝒪 p (algebraMap P.L Y.E c) (C c) :=
  ⟨Subalgebra.algebraMap_mem _ c, ((𝒪.powerSeriesEqTeichmuller p).commutes c).trans (by simp)⟩

theorem MvPolynomialSupportCondition_3.pow (hf : MvPolynomialSupportCondition_3 𝒪 p f F) (N : ℕ) : MvPolynomialSupportCondition_3 𝒪 p (f ^ N) (F ^ N) := by
  induction N with
  | zero => simpa using (oneMemMapOne : MvPolynomialSupportCondition_3 𝒪 p 1 1)
  | succ N ih => simpa [pow_succ] using ih.mul hf

theorem MvPolynomialSupportCondition_3.mprInProof {α : Type} (s : Finset α) {f : α → Y.E} {F : α → PowerSeries P.L}
    (h : ∀ a ∈ s, MvPolynomialSupportCondition_3 𝒪 p (f a) (F a)) : MvPolynomialSupportCondition_3 𝒪 p (∑ a ∈ s, f a) (∑ a ∈ s, F a) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [sum_empty]
    exact ⟨zero_mem _, map_zero _⟩
  | insert a s ha ih =>
    rw [sum_insert ha, sum_insert ha]
    exact (h a (mem_insert_self a s)).add (ih fun b hb => h b (mem_insert_of_mem hb))

variable (𝒪 p)

theorem aevalIff_70 : MvPolynomialSupportCondition_3 𝒪 p (Y.aevalIff_4 p) X := ⟨𝒪.localRingMembership_2 p, 𝒪.hPowerSeriesIdentity p⟩

theorem powerSeries_43 (l : Fin (𝓑.m + 1)) :
    MvPolynomialSupportCondition_3 𝒪 p (Y.y (𝓑.ω l)) (PowerSeries.mk (factorialInProof_123 P p (𝓑.ω l))) :=
  ⟨𝒪.lagrangeMemK p l, by ext n; rw [𝒪.hPowerSeriesIdentity_2, coeff_mk, factorialInProof_123]⟩

theorem aevalIff_75 (q : 𝓑.CardCarrier ⊕ ι) :
    MvPolynomialSupportCondition_3 𝒪 p (Y.aevalIff_4 q) (X + C (P.x p 𝓑.t - P.x q 𝓑.t)) := by
  have : Y.aevalIff_4 q = Y.aevalIff_4 p + algebraMap P.L Y.E (P.x p 𝓑.t - P.x q 𝓑.t) := by
    simp only [EtaleCoordinatesCoordConstPrimesData.aevalIff_4, map_sub]
    ring
  rw [this]
  exact (aevalIff_70 𝒪 p).add (algebraMapInProof_74 _)

theorem aevalIffEqOne {q : 𝓑.CardCarrier ⊕ ι} (h : p ≠ q) :
    ∃ G, MvPolynomialSupportCondition_3 𝒪 p (Y.aevalIff_4 q)⁻¹ G ∧ G * (X + C (P.x p 𝓑.t - P.x q 𝓑.t)) = 1 := by
  have hG : MvPolynomialSupportCondition_3 𝒪 p (Y.aevalIff_4 q)⁻¹ _ := ⟨𝒪.inv_mem p q h, rfl⟩
  refine ⟨_, hG, ?_⟩
  have h1 := hG.mul (aevalIff_75 𝒪 p q)
  rw [inv_mul_cancel₀ (𝒪.hAevalIffNeZero q)] at h1
  exact h1.isomorphicImpl oneMemMapOne

variable {𝒪 p}

theorem MvPolynomialSupportCondition_3.detLogMembership_2 (h : MvPolynomialSupportCondition_3 𝒪 p f (X * G)) : MvPolynomialSupportCondition_3 𝒪 p (f / Y.aevalIff_4 p) G := by
  obtain ⟨hf, hfG⟩ := h
  have hmem := 𝒪.div_mem p ⟨f, hf⟩ (by rw [hfG]; simp)
  have h0 : MvPolynomialSupportCondition_3 𝒪 p (f / Y.aevalIff_4 p) (𝒪.powerSeriesEqTeichmuller p ⟨_, hmem⟩) := ⟨hmem, rfl⟩
  have h1 := h0.mul (aevalIff_70 𝒪 p)
  rw [div_mul_cancel₀ _ (𝒪.hAevalIffNeZero p)] at h1
  refine ⟨hmem, mul_right_cancel₀ (X_ne_zero (R := P.L)) ?_⟩
  rw [(h1.isomorphicImpl ⟨hf, hfG⟩), mul_comm]

theorem MvPolynomialSupportCondition_3.powerSeriesAevalIff_2 : ∀ (N : ℕ) {G : PowerSeries P.L}, MvPolynomialSupportCondition_3 𝒪 p f (X ^ N * G) →
    MvPolynomialSupportCondition_3 𝒪 p (f / Y.aevalIff_4 p ^ N) G
  | 0, _, h => by simpa using h
  | N + 1, G, h => by
    have := (MvPolynomialSupportCondition_3.powerSeriesAevalIff_2 N (G := X * G) (by rwa [← mul_assoc, ← pow_succ])).detLogMembership_2
    rwa [div_div, ← pow_succ] at this

end Series

section EvaluationFoldrAppendTheory
variable {k K : Type} [Field k] [Field K] [Algebra k K] {𝓑 : MatrixIsSymmHermiteHermiteData k K} {ι : Type} [DecidableEq ι]
  {P : PadicAlgClCondition 𝓑.D (𝓑.CardCarrier ⊕ ι)} {Y : EtaleCoordinatesCoordConstPrimesData P}

theorem univIdentity_18 (j : 𝓑.CardCarrier ⊕ ι) (c : P.L) {g : Y.E} (hg : Y.pd j g = 0) : Y.pd j (c • g) = P.pd j c • g := by
  rw [Algebra.smul_def, Derivation.leibniz, hg, smul_zero, zero_add, Y.hAlgebraMapIdentity_2, smul_eq_mul, Algebra.smul_def,
    mul_comm]

theorem powIdentity_1065 (j : 𝓑.CardCarrier ⊕ ι) (c : P.L) {g : Y.E} (hg : Y.pd j g = 0) (n : ℕ) :
    (⇑(Y.pd j))^[n] (c • g) = ((⇑(P.pd j))^[n] c) • g := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih, univIdentity_18 j _ hg, Function.iterate_succ_apply']

theorem aevalIffEqAlgebraMap (j p : 𝓑.CardCarrier ⊕ ι) : Y.pd j (Y.aevalIff_4 p) = -algebraMap P.L Y.E (P.pd j (P.x p 𝓑.t)) := by
  rw [EtaleCoordinatesCoordConstPrimesData.aevalIff_4, map_sub, Y.hValueEqZero_5, Y.hAlgebraMapIdentity_2, zero_sub]

theorem aevalIffEqFactorial {j p : 𝓑.CardCarrier ⊕ ι} (h : Y.pd j (Y.aevalIff_4 p) = -1) (s : ℕ) :
    (⇑(Y.pd j))^[s] (Y.aevalIff_4 p)⁻¹ = s.factorial • (Y.aevalIff_4 p)⁻¹ ^ (s + 1) := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [Function.iterate_succ_apply', ih, map_nsmul, Derivation.leibniz_pow, Derivation.leibniz_inv, h]
    simp only [smul_eq_mul, nsmul_eq_mul, Nat.factorial_succ, Nat.cast_mul, Nat.add_sub_cancel]
    push_cast
    ring

theorem inrEqZero_4 (l : ι) (q : 𝓑.CardCarrier) : Y.pd (.inr l) (Y.kernel (.inl q)) = 0 := by
  have hNeInProof : (Sum.inr l : 𝓑.CardCarrier ⊕ ι) ≠ .inl q := Sum.inr_ne_inl
  rw [EtaleCoordinatesCoordConstPrimesData.kernel, Derivation.leibniz_div, map_sum, aevalIffEqAlgebraMap, valueEqZero_1105 hNeInProof]
  simp [univIdentity_18 _ _ (Y.hValueEqZero_5 _ _), valueEqZero_1105 hNeInProof]

theorem factorialIdentity (l : ι) (n : ℕ) : Y.valuationEqOne_2 l n = ∑ l', ∑ r ∈ range (n + 1), factorialInProof_123 P (.inr l) (𝓑.dual l') r •
    (Y.y (𝓑.ω l') * (Y.aevalIff_4 (.inr l))⁻¹ ^ (n - r + 1)) - ∑ j, factorialInr P l n j • Y.kernel (.inl j) := by
  have hD : Y.pd (.inr l) (Y.aevalIff_4 (.inr l)) = -1 := by
    rw [aevalIffEqAlgebraMap, P.hEqInProof]
    simp [𝓑.hOneIdentity]
  have hA : ∀ r, (⇑(Y.pd (.inr l)))^[r] (∑ l', P.x (.inr l) (𝓑.dual l') • Y.y (𝓑.ω l')) =
      ∑ l', P.x (.inr l) ((⇑𝓑.D)^[r] (𝓑.dual l')) • Y.y (𝓑.ω l') := fun r => by
    rw [sumIdentity_132]
    exact sum_congr rfl fun l' _ => by rw [powIdentity_1065 _ _ (Y.hValueEqZero_5 _ _), inrIdentity_21]
  rw [EtaleCoordinatesCoordConstPrimesData.valuationEqOne_2, iterate_map_sub, sumIdentity_132, EtaleCoordinatesCoordConstPrimesData.kernel, div_eq_mul_inv, powEqHasAntidiagonal_2,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, smul_sub]
  simp only [hA, aevalIffEqFactorial hD, powIdentity_1065 _ _ (inrEqZero_4 l _)]
  congr 1
  · simp only [sum_mul, smul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun l' _ => sum_congr rfl fun r hr => ?_
    have hr : r ≤ n := Nat.lt_succ_iff.1 (mem_range.1 hr)
    have h : (n.choose r : Y.E) * r.factorial * (n - r).factorial = n.factorial := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hr
    have h1 : (r.factorial : Y.E) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
    have h2 : ((n - r).factorial : Y.E) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
    have h3 : (n.choose r : Y.E) ≠ 0 := Nat.cast_ne_zero.2 (Nat.choose_pos hr).ne'
    simp only [factorialInProof_123, Algebra.smul_def, map_mul, map_inv₀, map_natCast, eq_natCast]
    rw [← h]
    field_simp
  · rw [smul_sum]
    exact sum_congr rfl fun j _ => by rw [factorialInr, smul_assoc]

end EvaluationFoldrAppendTheory

section Expansion
variable {k K : Type} [Field k] [Field K] [Algebra k K] {𝓑 : MatrixIsSymmHermiteHermiteData k K} {ι : Type} [DecidableEq ι]
  {P : PadicAlgClCondition 𝓑.D (𝓑.CardCarrier ⊕ ι)} {Y : EtaleCoordinatesCoordConstPrimesData P}

theorem powEqPowerSeries_3 {δ : P.L} {G : PowerSeries P.L} (hG : G * (X + C δ) = 1) (N : ℕ) :
    G ^ (N + 1) = PowerSeries.mk (arithmeticInProof_177 P δ (N + 1)) := by
  have hδ : δ ≠ 0 := by
    rintro rfl
    have := congrArg constantCoeff hG
    simp at this
  have h0 := congrArg (rescale (-δ⁻¹)) (mk_add_choose_mul_one_sub_pow_eq_one (S := P.L) (d := N))
  rw [map_mul, map_pow, map_sub, map_one, rescale_X] at h0
  have hH : PowerSeries.mk (arithmeticInProof_177 P δ (N + 1)) =
      C (δ⁻¹ ^ (N + 1)) * rescale (-δ⁻¹) (PowerSeries.mk fun b => ((N + b).choose N : P.L)) := by
    ext b
    rw [coeff_mk, coeff_C_mul, coeff_rescale, coeff_mk, arithmeticInProof_177, Nat.choose_symm_add,
      show N + 1 + b - 1 = N + b by omega]
    ring
  have hX : (X + C δ) ^ (N + 1) = C (δ ^ (N + 1)) * (1 - C (-δ⁻¹) * X) ^ (N + 1) := by
    rw [map_pow, ← mul_pow, mul_sub, mul_one, ← mul_assoc, ← map_mul, mul_neg, mul_inv_cancel₀ hδ, map_neg,
      map_one]
    ring
  have hHLeAdd : PowerSeries.mk (arithmeticInProof_177 P δ (N + 1)) * (X + C δ) ^ (N + 1) = 1 := by
    rw [hH, hX, mul_mul_mul_comm, ← map_mul, ← mul_pow, inv_mul_cancel₀ hδ, one_pow, map_one, one_mul, h0]
  calc G ^ (N + 1) = G ^ (N + 1) * (PowerSeries.mk (arithmeticInProof_177 P δ (N + 1)) * (X + C δ) ^ (N + 1)) := by
        rw [hHLeAdd, mul_one]
    _ = PowerSeries.mk (arithmeticInProof_177 P δ (N + 1)) * (G * (X + C δ)) ^ (N + 1) := by rw [mul_pow]; ring
    _ = PowerSeries.mk (arithmeticInProof_177 P δ (N + 1)) := by rw [hG, one_pow, mul_one]

theorem inrKernel_2 (𝒪 : primeAlgebraicNumbers Y) (i : ι) (q : 𝓑.CardCarrier) :
    MvPolynomialSupportCondition_3 𝒪 (.inr i) (Y.kernel (.inl q)) (aevalIdentity_10 (P.pd (.inr i)) (inlDual P i q)) := by
  have hNeInProof : (Sum.inr i : 𝓑.CardCarrier ⊕ ι) ≠ .inl q := Sum.inr_ne_inl
  obtain ⟨G, hG, hGX⟩ := aevalIffEqOne 𝒪 (.inr i) hNeInProof
  have hδ : P.x (.inr i) 𝓑.t - P.x (.inl q) 𝓑.t ≠ 0 := by
    intro h
    have := congrArg constantCoeff hGX
    simp [h] at this
  have hk := (MvPolynomialSupportCondition_3.mprInProof univ fun l _ =>
    (powerSeries_43 𝒪 (.inr i) l).smul (P.x (.inl q) (𝓑.dual l))).mul hG
  rw [← div_eq_mul_inv, ← EtaleCoordinatesCoordConstPrimesData.kernel] at hk
  convert hk using 1
  have hc : ∀ f, aevalIdentity_10 (P.pd (.inr i)) (P.x (.inl q) f) = C (P.x (.inl q) f) :=
    fun f => aevalIdentityIdentity_121 _ (valueEqZero_1105 hNeInProof f)
  have hprodImpl : aevalIdentity_10 (P.pd (.inr i)) (inlDual P i q) * (X + C (P.x (.inr i) 𝓑.t - P.x (.inl q) 𝓑.t)) =
      ∑ l, P.x (.inl q) (𝓑.dual l) • PowerSeries.mk (factorialInProof_123 P (.inr i) (𝓑.ω l)) := by
    have e1 := map_mul (powerSeriesMvPolynomial (P.pd (.inr i))) (inlDual P i q) (P.x (.inr i) 𝓑.t - P.x (.inl q) 𝓑.t)
    rw [inlDual, div_mul_cancel₀ _ hδ, map_sum, map_sub] at e1
    simp only [map_mul] at e1
    change _ = aevalIdentity_10 _ _ * (aevalIdentity_10 _ _ - aevalIdentity_10 _ _) at e1
    rw [hc, aevalIdentityEqPowerSeries, powerSeriesEqAdd_2] at e1
    rw [← inlDual] at e1
    rw [map_sub, ← add_sub_assoc, ← e1]
    refine sum_congr rfl fun l _ => ?_
    change aevalIdentity_10 _ _ * aevalIdentity_10 _ _ = _
    rw [hc, aevalIdentityEqPowerSeries, smul_eq_C_mul]
  calc aevalIdentity_10 (P.pd (.inr i)) (inlDual P i q)
      = aevalIdentity_10 (P.pd (.inr i)) (inlDual P i q) * ((X + C (P.x (.inr i) 𝓑.t - P.x (.inl q) 𝓑.t)) * G) := by
        rw [mul_comm _ G, hGX, mul_one]
    _ = _ := by rw [← mul_assoc, hprodImpl]

end Expansion

section IsOpenValuationConditionCondition
variable {k K : Type} [Field k] [Field K] [Algebra k K] {𝓑 : MatrixIsSymmHermiteHermiteData k K} {ι : Type}
  [DecidableEq ι] {P : PadicAlgClCondition 𝓑.D (𝓑.CardCarrier ⊕ ι)} {Y : EtaleCoordinatesCoordConstPrimesData P}

theorem coeffIdentity_237 (𝒪 : primeAlgebraicNumbers Y) {l i : ι} (hli : l ≠ i) (n j : ℕ) :
    𝒪.coeff (.inr i) j (Y.aevalIffInr l n i) = rangeFactorial_14 P l n i j := by
  have hNeInProof : (Sum.inr i : 𝓑.CardCarrier ⊕ ι) ≠ .inr l := fun h => hli (Sum.inr_injective h).symm
  obtain ⟨G, hG, hGX⟩ := aevalIffEqOne 𝒪 (.inr i) hNeInProof
  have hs := (MvPolynomialSupportCondition_3.mprInProof univ fun l' _ => MvPolynomialSupportCondition_3.mprInProof (range (n + 1)) fun r _ =>
      ((powerSeries_43 𝒪 (.inr i) l').mul (hG.pow (n - r + 1))).smul
        (factorialInProof_123 P (.inr l) (𝓑.dual l') r)).intermediateFieldGt
    (MvPolynomialSupportCondition_3.mprInProof univ fun q _ => (inrKernel_2 𝒪 i q).smul (factorialInr P l n q))
  rw [← factorialIdentity] at hs
  simp only [EtaleCoordinatesCoordConstPrimesData.aevalIffInr, hli, ↓reduceIte, sub_zero, hs.coeffIdentity_5, rangeFactorial_14]
  simp only [map_sub, map_sum, coeff_smul, smul_eq_mul, coeffEqFactorial_2, powEqPowerSeries_3 hGX, coeff_mul,
    coeff_mk, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]

theorem coeffIdentity_385 [CharZero k] (𝒪 : primeAlgebraicNumbers Y) (i : ι) (n j : ℕ) :
    𝒪.coeff (.inr i) j (Y.aevalIffInr i n i) = rangeFactorial_14 P i n i j := by
  have hπ : Y.aevalIff_4 (.inr i) ≠ 0 := 𝒪.hAevalIffNeZero _
  set T := fun f => PowerSeries.mk (factorialInProof_123 P (.inr i) f) with hT
  set Q := ∑ q, factorialInr P i n q • (X ^ (n + 1) * aevalIdentity_10 (P.pd (.inr i)) (inlDual P i q)) with hQ
  set F := (∑ l', ∑ r ∈ range (n + 1), factorialInProof_123 P (.inr i) (𝓑.dual l') r • (T (𝓑.ω l') * X ^ r)) - Q - 1
    with hF
  have hs : MvPolynomialSupportCondition_3 𝒪 (.inr i) (Y.aevalIff_4 (.inr i) ^ (n + 1) * Y.aevalIffInr i n i) F := by
    have h := ((MvPolynomialSupportCondition_3.mprInProof univ fun l' _ => MvPolynomialSupportCondition_3.mprInProof (range (n + 1)) fun r _ =>
      ((powerSeries_43 𝒪 (.inr i) l').mul ((aevalIff_70 𝒪 (.inr i)).pow r)).smul
        (factorialInProof_123 P (.inr i) (𝓑.dual l') r)).intermediateFieldGt
      (MvPolynomialSupportCondition_3.mprInProof univ fun q _ => (((aevalIff_70 𝒪 (.inr i)).pow (n + 1)).mul
        (inrKernel_2 𝒪 i q)).smul (factorialInr P i n q))).intermediateFieldGt oneMemMapOne
    convert h using 1
    simp only [EtaleCoordinatesCoordConstPrimesData.aevalIffInr, ↓reduceIte, factorialIdentity, mul_sub, mul_sum, mul_smul_comm]
    congr 1
    · congr 1
      refine sum_congr rfl fun l' _ => sum_congr rfl fun r hr => ?_
      have hr : r ≤ n := Nat.lt_succ_iff.1 (mem_range.1 hr)
      rw [show n + 1 = r + (n - r + 1) by omega, pow_add, inv_pow]
      field_simp
    · rw [← mul_pow, mul_inv_cancel₀ hπ, one_pow]
  have hSpanGtWithLp : ∀ l', X ^ (n + 1) ∣ T (𝓑.dual l') -
      ∑ r ∈ range (n + 1), C (factorialInProof_123 P (.inr i) (𝓑.dual l') r) * X ^ r := by
    intro l'
    rw [X_pow_dvd_iff]
    intro m hm
    simp [hT, mem_range.2 hm]
  have honeImpl : ∑ l', T (𝓑.dual l') * T (𝓑.ω l') = 1 := by
    have e := congrArg (powerSeriesMvPolynomial (P.pd (.inr i)) ∘ P.x (.inr i)) (dualEqOne_3 𝓑)
    simp only [Function.comp_apply, map_sum, map_mul, map_one] at e
    rw [← e]
    exact sum_congr rfl fun l' _ => by simp only [hT]; rw [← aevalIdentityEqPowerSeries, ← aevalIdentityEqPowerSeries]; rfl
  have hdvd : X ^ (n + 1) ∣ F := by
    have e : F = ∑ l', (∑ r ∈ range (n + 1), C (factorialInProof_123 P (.inr i) (𝓑.dual l') r) * X ^ r -
        T (𝓑.dual l')) * T (𝓑.ω l') - Q := by
      simp only [hF, sub_mul, sum_sub_distrib, honeImpl, sum_mul]
      rw [sub_right_comm]
      congr 2
      exact sum_congr rfl fun l' _ => sum_congr rfl fun r _ => by rw [smul_eq_C_mul]; ring
    rw [e]
    refine dvd_sub (dvd_sum fun l' _ => dvd_mul_of_dvd_left ?_ _) (dvd_sum fun q _ => ?_)
    · rw [← dvd_neg, neg_sub]
      exact hSpanGtWithLp l'
    · rw [smul_eq_C_mul]
      exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _
  obtain ⟨F', hF'⟩ := hdvd
  have h := (hF' ▸ hs).powerSeriesAevalIff_2 (n + 1)
  rw [mul_div_cancel_left₀ _ (pow_ne_zero _ hπ)] at h
  rw [h.coeffIdentity_5, ← coeff_X_pow_mul F' (n + 1) j, ← hF', hF, hQ, rangeFactorial_14]
  simp only [↓reduceIte, map_sub, map_sum, coeff_smul, smul_eq_mul, coeff_X_pow_mul, coeffEqFactorial_2, coeff_one,
    hT, coeff_mul_X_pow', coeff_mk]
  simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, sub_zero]
  congr 1
  refine sum_congr rfl fun l' _ => sum_congr rfl fun r hr => ?_
  have hr : r ≤ n := Nat.lt_succ_iff.1 (mem_range.1 hr)
  have hle : r ≤ j + (n + 1) := by omega
  simp only [hle, ↓reduceIte, show j + (n + 1) - r = j + n + 1 - r by omega]

end IsOpenValuationConditionCondition

end CharZeroCardCarrierCondition_9

open CharZeroCardCarrierCondition_9 in
theorem coeffIdentity_170 : CharZeroCardCarrierCondition_9 := by
  intro k K _ _ _ _ 𝓑 ι _ P Y 𝒪 l n i j
  by_cases h : l = i
  · subst h
    exact coeffIdentity_385 𝒪 l n j
  · exact coeffIdentity_237 𝒪 h n j

end Arithmetic.CurveFunctionFields
