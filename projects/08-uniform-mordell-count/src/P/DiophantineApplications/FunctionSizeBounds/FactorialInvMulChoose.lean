module
public import P.DiophantineApplications.CurveFunctionFields.Smooth

@[expose] public section

noncomputable section
namespace Corollaries.Curves
open MvPolynomial Finset

namespace CardCarrierPowerSeriesCondition

section FilterCondition

variable {k L σ : Type} [Field k] [Field L] [Algebra k L]

def mvPolynomialInProof_575 (d : Derivation k L L) (p : MvPolynomial σ L) : MvPolynomial σ L :=
  ∑ β ∈ p.support, monomial β (d (p.coeff β))

theorem mvPolynomialEqDerivative_5 (d : Derivation k L L) (p : MvPolynomial σ L) (γ : σ →₀ ℕ) :
    (mvPolynomialInProof_575 d p).coeff γ = d (p.coeff γ) := by
  classical
  rw [mvPolynomialInProof_575, coeff_sum]
  simp only [coeff_monomial, Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [notMem_support_iff.1 h, map_zero]

theorem mvPolynomialIdentity_366 (d : Derivation k L L) (p q : MvPolynomial σ L) :
    mvPolynomialInProof_575 d (p + q) = mvPolynomialInProof_575 d p + mvPolynomialInProof_575 d q := by
  ext γ; simp [mvPolynomialEqDerivative_5]

theorem mvPolynomialIdentity_476 (d : Derivation k L L) (c : k) (p : MvPolynomial σ L) :
    mvPolynomialInProof_575 d (c • p) = c • mvPolynomialInProof_575 d p := by
  ext γ; simp [mvPolynomialEqDerivative_5]

theorem mvPolynomialIdentity_520 (d : Derivation k L L) (c : L) :
    mvPolynomialInProof_575 d (C c : MvPolynomial σ L) = C (d c) := by
  classical
  ext γ; simp only [mvPolynomialEqDerivative_5, coeff_C]; split_ifs <;> simp

theorem mvPolynomialIdentity_641 (d : Derivation k L L) (c : L) (p : MvPolynomial σ L) :
    mvPolynomialInProof_575 d (C c * p) = C (d c) * p + C c * mvPolynomialInProof_575 d p := by
  ext γ; simp [mvPolynomialEqDerivative_5, coeff_C_mul, Derivation.leibniz]; ring

theorem mvPolynomialIdentity_534 (d : Derivation k L L) (i : σ) (p : MvPolynomial σ L) :
    mvPolynomialInProof_575 d (X i * p) = X i * mvPolynomialInProof_575 d p := by
  classical
  ext γ; simp only [mvPolynomialEqDerivative_5, coeff_X_mul']; split_ifs <;> simp

theorem mvPolynomialIdentity_385 (d : Derivation k L L) (p q : MvPolynomial σ L) :
    mvPolynomialInProof_575 d (p * q) = p * mvPolynomialInProof_575 d q + q * mvPolynomialInProof_575 d p := by
  induction p using MvPolynomial.induction_on with
  | C c => rw [mvPolynomialIdentity_641, mvPolynomialIdentity_520]; ring
  | add p₁ p₂ h₁ h₂ => rw [add_mul, mvPolynomialIdentity_366, mvPolynomialIdentity_366, h₁, h₂]; ring
  | mul_X p i h =>
    rw [show p * X i * q = X i * (p * q) by ring, mvPolynomialIdentity_534, h, mul_comm p (X i), mvPolynomialIdentity_534]
    ring

theorem mvPolynomialEqZero_102 (d : Derivation k L L) : mvPolynomialInProof_575 d (1 : MvPolynomial σ L) = 0 := by
  rw [← C_1, mvPolynomialIdentity_520, Derivation.map_one_eq_zero, C_0]

theorem sumIdentity_132 (δ : Derivation k (MvPolynomial σ L) (MvPolynomial σ L)) (n : ℕ) {A : Type} (s : Finset A)
    (g : A → MvPolynomial σ L) : δ^[n] (∑ a ∈ s, g a) = ∑ a ∈ s, δ^[n] (g a) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [Function.iterate_succ_apply', ih, map_sum]

theorem powEqHasAntidiagonal_2 (δ : Derivation k (MvPolynomial σ L) (MvPolynomial σ L)) (n : ℕ) (p q : MvPolynomial σ L) :
    δ^[n] (p * q) = ∑ ijImpl ∈ antidiagonal n, n.choose ijImpl.1 • (δ^[ijImpl.1] p * δ^[ijImpl.2] q) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_antidiagonal_choose_succ_nsmul (M := MvPolynomial σ L) (fun i j => δ^[i] p * δ^[j] q) n]
    simp only [Function.iterate_succ_apply', ih, map_sum, map_nsmul, Derivation.leibniz, smul_add,
      sum_add_distrib, smul_eq_mul]
    congr 1
    refine sum_congr rfl fun ijImpl hij => ?_
    rw [n.choose_symm_of_eq_add (mem_antidiagonal.1 hij).symm, mul_comm]

def mvPolynomialInProof_745 (δ : Derivation k (MvPolynomial σ L) (MvPolynomial σ L)) (n : ℕ) (p : MvPolynomial σ L) :
    MvPolynomial σ L :=
  ((n.factorial : L)⁻¹) • δ^[n] p

theorem factorial_inv_mul_choose [CharZero L] {n i j : ℕ} (h : i + j = n) :
    (n.factorial : L)⁻¹ * (n.choose i : L) = (i.factorial : L)⁻¹ * (j.factorial : L)⁻¹ := by
  subst h
  have e := congrArg (Nat.cast (R := L)) (Nat.add_choose_mul_factorial_mul_factorial j i)
  rw [add_comm j i] at e
  push_cast at e
  have hi : (i.factorial : L) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  have hj : (j.factorial : L) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  have hn : ((i + j).factorial : L) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  field_simp
  rw [← e]; ring

theorem mvPolynomialEqAntidiagonal [CharZero L] (δ : Derivation k (MvPolynomial σ L) (MvPolynomial σ L)) (n : ℕ)
    (p q : MvPolynomial σ L) :
    mvPolynomialInProof_745 δ n (p * q) = ∑ ijImpl ∈ antidiagonal n, mvPolynomialInProof_745 δ ijImpl.1 p * mvPolynomialInProof_745 δ ijImpl.2 q := by
  rw [mvPolynomialInProof_745, powEqHasAntidiagonal_2, Finset.smul_sum]
  refine sum_congr rfl fun ijImpl hij => ?_
  rw [mvPolynomialInProof_745, mvPolynomialInProof_745, smul_mul_smul_comm, ← Nat.cast_smul_eq_nsmul L, smul_smul,
    factorial_inv_mul_choose (mem_antidiagonal.1 hij)]

theorem mvPolynomialIdentity_423 (δ : Derivation k (MvPolynomial σ L) (MvPolynomial σ L)) (n : ℕ) :
    mvPolynomialInProof_745 δ n 1 = if n = 0 then 1 else 0 := by
  cases n with
  | zero => simp [mvPolynomialInProof_745]
  | succ n =>
    rw [mvPolynomialInProof_745, Function.iterate_succ_apply, Derivation.map_one_eq_zero, iterate_map_zero, smul_zero]
    simp

def powerSeriesMvPolynomial [CharZero L] (δ : Derivation k (MvPolynomial σ L) (MvPolynomial σ L)) :
    L →+* PowerSeries (MvPolynomial σ L) where
  toFun f := PowerSeries.mk fun m => mvPolynomialInProof_745 δ m (C f)
  map_one' := by ext m; simp [mvPolynomialIdentity_423, PowerSeries.coeff_one]
  map_mul' f g := by ext m; simp [PowerSeries.coeff_mul, mvPolynomialEqAntidiagonal]
  map_zero' := by ext m; simp [mvPolynomialInProof_745]
  map_add' f g := by ext m; simp [mvPolynomialInProof_745, iterate_map_add]

theorem powerSeriesEqMvPolynomial_5 [CharZero L] (δ : Derivation k (MvPolynomial σ L) (MvPolynomial σ L)) (f : L) (m : ℕ) :
    PowerSeries.coeff m (powerSeriesMvPolynomial δ f) = mvPolynomialInProof_745 δ m (C f) :=
  PowerSeries.coeff_mk m fun m => mvPolynomialInProof_745 δ m (C f)

theorem mvPolynomialIsHomogeneous_70 (d : Derivation k L L) {p : MvPolynomial σ L} {n : ℕ} (hp : p.IsHomogeneous n) :
    (mvPolynomialInProof_575 d p).IsHomogeneous n := by
  intro γ hγ
  rw [mvPolynomialEqDerivative_5] at hγ
  exact hp fun h => hγ (by rw [h, map_zero])

theorem sumEqPow_14 (D : ℕ) (τ : Equiv.Perm (Fin D)) : ∑ i, ((τ i : ℕ) + i + 1) = D ^ 2 := by
  rw [sum_add_distrib, sum_add_distrib, Equiv.sum_comp τ (fun i : Fin D => (i : ℕ)),
    Fin.sum_univ_eq_sum_range (fun i => i) D]
  have := Finset.sum_range_id_mul_two D
  cases D with
  | zero => simp
  | succ D => simp at this ⊢; nlinarith

theorem matrixDetIsHomogeneous {c : ℕ → MvPolynomial σ L} (hc : ∀ m, (c m).IsHomogeneous m) (D : ℕ) :
    (matrixDet_7 c D).IsHomogeneous (D ^ 2) := by
  rw [matrixDet_7, Matrix.det_apply, ← mem_homogeneousSubmodule]
  refine Submodule.sum_mem _ fun τ _ => ?_
  rw [Units.smul_def]
  refine Submodule.smul_of_tower_mem _ _ ?_
  rw [mem_homogeneousSubmodule, ← sumEqPow_14 D τ]
  exact IsHomogeneous.prod _ _ _ fun i _ => hc _

variable (F : IntermediateField k L)

theorem powerSeriesIff_2 (p : MvPolynomial σ L) :
    p ∈ (MvPolynomial.map (algebraMap F L)).range ↔ ∀ β, p.coeff β ∈ F := by
  constructor
  · rintro ⟨q, rfl⟩ β
    rw [coeff_map]
    exact (q.coeff β).2
  · intro h
    have := (mem_range_map_iff_coeffs_subset (f := algebraMap F L) (x := p)).2 fun c hc => by
      obtain ⟨β, -, rfl⟩ := mem_coeffs_iff.1 hc
      exact ⟨⟨_, h β⟩, rfl⟩
    exact this

theorem matrixDetMemMvPolynomial {c : ℕ → MvPolynomial σ L} (hc : ∀ m, c m ∈ (MvPolynomial.map (algebraMap F L)).range) (D : ℕ) :
    matrixDet_7 c D ∈ (MvPolynomial.map (algebraMap F L)).range := by
  rw [matrixDet_7, Matrix.det_apply]
  refine Subring.sum_mem _ fun τ _ => ?_
  rw [Units.smul_def]
  exact zsmul_mem (Subring.prod_mem _ fun i _ => hc _) _


variable [Fintype σ]

def derivationMvPolynomial_6 (d : σ → Derivation k L L) : Derivation k (MvPolynomial σ L) (MvPolynomial σ L) where
  toFun p := ∑ a, X a * mvPolynomialInProof_575 (d a) p
  map_add' p q := by simp only [mvPolynomialIdentity_366, mul_add, sum_add_distrib]
  map_smul' c p := by simp only [mvPolynomialIdentity_476, mul_smul_comm, RingHom.id_apply, Finset.smul_sum]
  map_one_eq_zero' := by simp [mvPolynomialEqZero_102]
  leibniz' p q := by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, mvPolynomialIdentity_385, smul_eq_mul, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun a _ => by ring

theorem inlIdentity_51 (d : σ → Derivation k L L) (p : MvPolynomial σ L) :
    derivationMvPolynomial_6 d p = ∑ a, X a * mvPolynomialInProof_575 (d a) p := rfl

theorem sumIdentity_687 (d : σ → Derivation k L L) (c : L) :
    derivationMvPolynomial_6 d (C c) = ∑ a, X a * C (d a c) := by
  simp only [inlIdentity_51, mvPolynomialIdentity_520]

theorem valueEqZero_1218 (d : σ → Derivation k L L) (i : σ) : derivationMvPolynomial_6 d (X i) = 0 := by
  rw [inlIdentity_51]
  refine Finset.sum_eq_zero fun a _ => ?_
  rw [show (X i : MvPolynomial σ L) = X i * 1 from (mul_one _).symm, mvPolynomialIdentity_534, mvPolynomialEqZero_102, mul_zero,
    mul_zero]

theorem powIdentity_943 (d : σ → Derivation k L L) (i : σ) (n : ℕ) (p : MvPolynomial σ L) :
    (derivationMvPolynomial_6 d)^[n] (X i * p) = X i * (derivationMvPolynomial_6 d)^[n] p := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, Derivation.leibniz,
      valueEqZero_1218, smul_zero, add_zero, smul_eq_mul]


theorem powerSeriesDerivative_5 [CharZero L] (d : σ → Derivation k L L) (f : L) :
    PowerSeries.derivative (R := MvPolynomial σ L) (powerSeriesMvPolynomial (derivationMvPolynomial_6 d) f) =
      ∑ a, PowerSeries.C (X a) * powerSeriesMvPolynomial (derivationMvPolynomial_6 d) (d a f) := by
  refine PowerSeries.ext fun n => ?_
  rw [PowerSeries.coeff_derivative, map_sum]
  simp only [PowerSeries.coeff_C_mul, powerSeriesMvPolynomial, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
    PowerSeries.coeff_mk]
  rw [mvPolynomialInProof_745, Function.iterate_succ_apply, sumIdentity_687, sumIdentity_132]
  simp only [powIdentity_943, mvPolynomialInProof_745, Finset.smul_sum, Finset.sum_mul]
  refine sum_congr rfl fun a _ => ?_
  have hc : ((n : MvPolynomial σ L) + 1) = C ((n : L) + 1) := by simp
  have hn : (n.factorial : L) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  have hs : ((n : L) + 1) * ((n + 1).factorial : L)⁻¹ = (n.factorial : L)⁻¹ := by
    rw [Nat.factorial_succ]; push_cast; field_simp
  rw [hc, mul_comm, ← smul_eq_C_mul, smul_smul, hs, mul_smul_comm]

theorem isHomogeneousInProof_91 (d : σ → Derivation k L L) {p : MvPolynomial σ L} {n : ℕ}
    (hp : p.IsHomogeneous n) : (derivationMvPolynomial_6 d p).IsHomogeneous (n + 1) := by
  rw [inlIdentity_51]
  refine IsHomogeneous.sum _ _ _ fun a _ => ?_
  rw [add_comm]
  exact (isHomogeneous_X L a).mul (mvPolynomialIsHomogeneous_70 _ hp)

theorem mvPolynomialIsHomogeneous_57 (d : σ → Derivation k L L) (f : L) (n : ℕ) :
    (mvPolynomialInProof_745 (derivationMvPolynomial_6 d) n (C f)).IsHomogeneous n := by
  have h : ((derivationMvPolynomial_6 d)^[n] (C f)).IsHomogeneous n := by
    induction n with
    | zero => exact isHomogeneous_C (σ := σ) f
    | succ n ih => rw [Function.iterate_succ_apply']; exact isHomogeneousInProof_91 d ih
  have := (isHomogeneous_C (σ := σ) ((n.factorial : L)⁻¹)).mul h
  rwa [zero_add, ← smul_eq_C_mul] at this


theorem mvPolynomialMembership_76 (d : σ → Derivation k L L) (hd : ∀ a, ∀ y ∈ F, d a y ∈ F) {f : L} (hf : f ∈ F) (n : ℕ) :
    mvPolynomialInProof_745 (derivationMvPolynomial_6 d) n (C f) ∈ (MvPolynomial.map (algebraMap F L)).range := by
  have hC : ∀ c ∈ F, (C c : MvPolynomial σ L) ∈ (MvPolynomial.map (algebraMap F L)).range :=
    fun c hc => ⟨C ⟨c, hc⟩, map_C _ _⟩
  have h : (derivationMvPolynomial_6 d)^[n] (C f) ∈ (MvPolynomial.map (algebraMap F L)).range := by
    induction n with
    | zero => exact hC f hf
    | succ n ih =>
      rw [Function.iterate_succ_apply', inlIdentity_51]
      refine Subring.sum_mem _ fun a _ => Subring.mul_mem _ ⟨X a, map_X _ _⟩ ?_
      rw [powerSeriesIff_2]
      intro γ
      rw [mvPolynomialEqDerivative_5]
      exact hd a _ ((powerSeriesIff_2 F _).1 ih γ)
  rw [mvPolynomialInProof_745, smul_eq_C_mul]
  exact Subring.mul_mem _ (hC _ (inv_mem (natCast_mem F _))) h

end FilterCondition


section Flow

variable {k K : Type} [Field k] [Field K] [Algebra k K] {𝓑 : MatrixIsSymmHermiteHermiteData k K} {ι : Type} [DecidableEq ι]
  (P : PadicAlgClCondition 𝓑.D (𝓑.CardCarrier ⊕ ι))

theorem inlMemRange (j : 𝓑.CardCarrier) (f : K) : P.x (.inl j) f ∈ P.intermediateFieldGt (Set.range Sum.inl) :=
  IntermediateField.subset_adjoin _ _ (Set.mem_iUnion₂.2 ⟨.inl j, ⟨j, rfl⟩, f, rfl⟩)

theorem rangeMembership_39 (d : Derivation k P.L P.L)
    (hd : ∀ j f, d (P.x (.inl j) f) ∈ P.intermediateFieldGt (Set.range Sum.inl)) {y : P.L}
    (hy : y ∈ P.intermediateFieldGt (Set.range Sum.inl)) : d y ∈ P.intermediateFieldGt (Set.range Sum.inl) := by
  induction hy using IntermediateField.adjoin_induction with
  | mem y hy =>
    simp only [Set.mem_iUnion, Set.mem_range] at hy
    obtain ⟨_, ⟨j, rfl⟩, f, rfl⟩ := hy
    exact hd j f
  | algebraMap c => rw [Derivation.map_algebraMap]; exact zero_mem _
  | add y z _ _ hy hz => rw [map_add]; exact add_mem hy hz
  | inv y hy h =>
    rw [Derivation.leibniz_inv, smul_eq_mul, neg_mul]
    exact neg_mem (mul_mem (pow_mem (inv_mem hy) 2) h)
  | mul y z hy hz h₁ h₂ =>
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact add_mem (mul_mem hy h₂) (mul_mem hz h₁)

theorem rangeMembership_49 (i : 𝓑.CardCarrier ⊕ ι) {y : P.L} (hy : y ∈ P.intermediateFieldGt (Set.range Sum.inl)) :
    P.pd i y ∈ P.intermediateFieldGt (Set.range Sum.inl) := by
  refine rangeMembership_39 P _ (fun j f => ?_) hy
  rw [P.hEqInProof]
  split_ifs with h
  · subst h; exact inlMemRange P j _
  · exact zero_mem _

theorem matrixMemRange (a j : 𝓑.CardCarrier) :
    (Matrix.of fun j b => inlIdentity P (.inl j) b)⁻¹ a j ∈ P.intermediateFieldGt (Set.range Sum.inl) := by
  let M : Matrix 𝓑.CardCarrier 𝓑.CardCarrier (P.intermediateFieldGt (Set.range Sum.inl)) :=
    Matrix.of fun j b => ⟨inlIdentity P (.inl j) b, inlMemRange P j _⟩
  have hM : (Matrix.of fun j b => inlIdentity P (.inl j) b) = (algebraMap _ P.L).mapMatrix M := by ext; rfl
  rw [hM, Matrix.inv_def, ← RingHom.map_det, ← RingHom.map_adjugate, Matrix.smul_apply, RingHom.mapMatrix_apply,
    Matrix.map_apply, smul_eq_mul, Ring.inverse_eq_inv', ← map_inv₀, ← map_mul]
  exact (M.det⁻¹ * M.adjugate a j).2

theorem aevalIffMemRange_2 (a : 𝓑.CardCarrier) {y : P.L} (hy : y ∈ P.intermediateFieldGt (Set.range Sum.inl)) :
    aevalIff_8 P a y ∈ P.intermediateFieldGt (Set.range Sum.inl) := by
  simp only [aevalIff_8, ← Derivation.coeFnAddMonoidHom_apply, map_sum, Finset.sum_apply]
  refine sum_mem fun j _ => ?_
  simp only [Derivation.coeFnAddMonoidHom_apply, Derivation.coe_smul, Pi.smul_apply, smul_eq_mul]
  exact mul_mem (matrixMemRange P a j) (rangeMembership_49 P _ hy)

theorem rangeMembership_43 (e : ℕ) : formallyUnramifiedIdeal P e ∈ P.intermediateFieldGt (Set.range Sum.inl) :=
  prod_mem fun j _ => sub_mem (natCast_mem _ e) (inlMemRange P j _)

end Flow

end CardCarrierPowerSeriesCondition

open CardCarrierPowerSeriesCondition in
theorem aevalIffRange : CardCarrierPowerSeriesCondition := by
  intro k K _ _ _ 𝓑 ι _ P
  refine ⟨⟨powerSeriesMvPolynomial (derivationMvPolynomial_6 (aevalIff_8 P)), fun f m => powerSeriesEqMvPolynomial_5 _ f m,
    fun f => powerSeriesDerivative_5 (aevalIff_8 P) f⟩, fun e D => ⟨?_, fun β => ?_⟩⟩
  · exact matrixDetIsHomogeneous (fun m => mvPolynomialIsHomogeneous_57 (aevalIff_8 P) _ m) D
  · have hf : formallyUnramifiedIdeal P e / formallyUnramifiedIdeal P 0 ∈ P.intermediateFieldGt (Set.range Sum.inl) := div_mem (rangeMembership_43 P e) (rangeMembership_43 P 0)
    exact (powerSeriesIff_2 _ _).1
      (matrixDetMemMvPolynomial _ (fun m => mvPolynomialMembership_76 _ (aevalIff_8 P) (fun a _ hy => aevalIffMemRange_2 P a hy) hf m) D) β

end Corollaries.Curves
