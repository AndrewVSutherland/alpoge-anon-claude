module
public import P.FaltingsHeightBounds.RelativeFaltingsHeight.MatrixSiegelCondition
import P.FaltingsHeightBounds.RelativeFaltingsHeight.ENNRealLeSum

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights.FunInvTsumEqSingleTheory

open MeasureTheory MvPolynomial ExistsPartitionApproximatesLinearTheory Filter Topology

section Values

variable {g M : ℕ} {L : Type} [Field L] {F : Type} [Field F] [Algebra L F]
  {ρ : MvPolynomial (CharZeroDerivationRankGermData g M) L →ₐ[L] F} {s : L →+* ℂ}
  {τ : Matrix (Fin g) (Fin g) ℂ} {σ : CharZeroDerivationRankGermData g M ≃ CharZeroDerivationRankGermData g M}
  {ε : CharZeroDerivationRankGermData g M → ℂ}

theorem mulIdentity_176 (P : MvPolynomial (CharZeroDerivationRankGermData g M) L)
    (z : Fin g → ℂ) :
    MvPolynomial.eval₂Hom ((Pi.constRingHom (Fin g → ℂ) ℂ).comp s)
      (fun c z => ε c * expInProof_2 M τ z (σ c)) P z = mvPolynomialEval_3 s τ σ ε P z := by
  have h2 := MvPolynomial.eval₂_comp_left (Pi.evalRingHom (fun _ : Fin g → ℂ => ℂ) z)
    ((Pi.constRingHom (Fin g → ℂ) ℂ).comp s) (fun c z => ε c * expInProof_2 M τ z (σ c)) P
  have h3 : (Pi.evalRingHom (fun _ : Fin g → ℂ => ℂ) z).comp
      ((Pi.constRingHom (Fin g → ℂ) ℂ).comp s) = s := RingHom.ext fun _ => rfl
  rw [h3] at h2
  exact h2

theorem mulIdentity_246 (P Q : MvPolynomial (CharZeroDerivationRankGermData g M) L)
    (z : Fin g → ℂ) :
    mvPolynomialEval_3 s τ σ ε (P * Q) z =
      mvPolynomialEval_3 s τ σ ε P z * mvPolynomialEval_3 s τ σ ε Q z := by
  simp [mvPolynomialEval_3, MvPolynomial.eval₂_mul]

theorem addIdentity_174 (P Q : MvPolynomial (CharZeroDerivationRankGermData g M) L)
    (z : Fin g → ℂ) :
    mvPolynomialEval_3 s τ σ ε (P + Q) z =
      mvPolynomialEval_3 s τ σ ε P z + mvPolynomialEval_3 s τ σ ε Q z := by
  simp [mvPolynomialEval_3, MvPolynomial.eval₂_add]

theorem valueEqZero_156
    (hkerImpl : RingHom.ker ρ = idealMvPolynomial_7 L s τ M σ ε)
    {P : MvPolynomial (CharZeroDerivationRankGermData g M) L} (h : ρ P = 0) (z : Fin g → ℂ) :
    mvPolynomialEval_3 s τ σ ε P z = 0 := by
  have hP : P ∈ idealMvPolynomial_7 L s τ M σ ε := by
    rw [← hkerImpl]
    exact h
  have h1 := congrFun (RingHom.mem_ker.1 hP) z
  rw [← mulIdentity_176]
  exact h1

theorem differentiableInProof_2 (hτ : SiegelImpl τ)
    (P : MvPolynomial (CharZeroDerivationRankGermData g M) L) :
    Differentiable ℂ (mvPolynomialEval_3 s τ σ ε P) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    have : mvPolynomialEval_3 s τ σ ε (MvPolynomial.C a) = fun _ => s a :=
      funext fun z => by simp [mvPolynomialEval_3]
    rw [this]
    exact differentiable_const _
  | add p q hp hq =>
    have : mvPolynomialEval_3 s τ σ ε (p + q) =
        fun z => mvPolynomialEval_3 s τ σ ε p z + mvPolynomialEval_3 s τ σ ε q z :=
      funext fun z => addIdentity_174 p q z
    rw [this]
    exact hp.add hq
  | mul_X p c hp =>
    have : mvPolynomialEval_3 s τ σ ε (p * MvPolynomial.X c) =
        fun z => mvPolynomialEval_3 s τ σ ε p z * (ε c * expInProof_2 M τ z (σ c)) := by
      funext z
      rw [mulIdentity_246]
      simp [mvPolynomialEval_3]
    rw [this]
    exact hp.mul ((differentiable_const _).mul (differentiableGt hτ.2 (σ c)))

theorem mapSubSubSelfEq
    (hkerImpl : RingHom.ker ρ = idealMvPolynomial_7 L s τ M σ ε)
    {P Q : MvPolynomial (CharZeroDerivationRankGermData g M) L} (h : ρ P = ρ Q) (z : Fin g → ℂ) :
    mvPolynomialEval_3 s τ σ ε P z = mvPolynomialEval_3 s τ σ ε Q z := by
  have h0 : ρ (P - Q) = 0 := by rw [map_sub, h, sub_self]
  have h1 := valueEqZero_156 hkerImpl h0 z
  simp only [mvPolynomialEval_3, MvPolynomial.eval₂_sub] at h1 ⊢
  exact sub_eq_zero.1 h1

theorem valueNeZero_64 (hτ : SiegelImpl τ)
    (hkerImpl : RingHom.ker ρ = idealMvPolynomial_7 L s τ M σ ε)
    {P : MvPolynomial (CharZeroDerivationRankGermData g M) L} (h : ρ P ≠ 0) :
    ∀ᵐ z, mvPolynomialEval_3 s τ σ ε P z ≠ 0 := by
  refine valueNeZero_42 (differentiableInProof_2 hτ P) ?_
  by_contra hallImpl
  push Not at hallImpl
  apply h
  have hP : P ∈ idealMvPolynomial_7 L s τ M σ ε := by
    rw [idealMvPolynomial_7, RingHom.mem_ker]
    funext z
    rw [mulIdentity_176]
    exact hallImpl z
  rw [← hkerImpl] at hP
  exact hP

def subalgebraInProof_52 (s : L →+* ℂ) (τ : Matrix (Fin g) (Fin g) ℂ)
    (σ : CharZeroDerivationRankGermData g M ≃ CharZeroDerivationRankGermData g M) (ε : CharZeroDerivationRankGermData g M → ℂ)
    (ρ : MvPolynomial (CharZeroDerivationRankGermData g M) L →ₐ[L] F) (k : F) : Set (Fin g → ℂ) :=
  {u | ∃ AB : MvPolynomial (CharZeroDerivationRankGermData g M) L × MvPolynomial (CharZeroDerivationRankGermData g M) L,
    ρ AB.2 ≠ 0 ∧ k = ρ AB.1 / ρ AB.2 ∧ mvPolynomialEval_3 s τ σ ε AB.2 u ≠ 0}

open Classical in
def subalgebraInProof_97 (s : L →+* ℂ) (τ : Matrix (Fin g) (Fin g) ℂ)
    (σ : CharZeroDerivationRankGermData g M ≃ CharZeroDerivationRankGermData g M) (ε : CharZeroDerivationRankGermData g M → ℂ)
    (ρ : MvPolynomial (CharZeroDerivationRankGermData g M) L →ₐ[L] F) (k : F) (u : Fin g → ℂ) : ℂ :=
  if h : u ∈ subalgebraInProof_52 s τ σ ε ρ k then
    mvPolynomialEval_3 s τ σ ε h.choose.1 u / mvPolynomialEval_3 s τ σ ε h.choose.2 u
  else 0

theorem subalgebraIdentity_15 (hkerImpl : RingHom.ker ρ = idealMvPolynomial_7 L s τ M σ ε)
    {k : F} {A B : MvPolynomial (CharZeroDerivationRankGermData g M) L} (hB : ρ B ≠ 0) (hk : k = ρ A / ρ B)
    {u : Fin g → ℂ} (hBuImpl : mvPolynomialEval_3 s τ σ ε B u ≠ 0) :
    subalgebraInProof_97 s τ σ ε ρ k u = mvPolynomialEval_3 s τ σ ε A u / mvPolynomialEval_3 s τ σ ε B u := by
  have hu : u ∈ subalgebraInProof_52 s τ σ ε ρ k := ⟨(A, B), hB, hk, hBuImpl⟩
  rw [subalgebraInProof_97, dite_eq_left hu]
  obtain ⟨hB', hk', hPadicAlgCl_3⟩ := hu.choose_spec
  have hPowIdentity_9 : ρ (hu.choose.1 * B) = ρ (A * hu.choose.2) := by
    rw [map_mul, map_mul]
    exact (div_eq_div_iff hB' hB).1 (hk'.symm.trans hk)
  have h1 := mapSubSubSelfEq hkerImpl hPowIdentity_9 u
  rw [mulIdentity_246, mulIdentity_246] at h1
  rw [div_eq_div_iff hPadicAlgCl_3 hBuImpl]
  exact h1

theorem isOpenDistinct_2 (hτ : SiegelImpl τ)
    (B : MvPolynomial (CharZeroDerivationRankGermData g M) L) :
    IsOpen {u | mvPolynomialEval_3 s τ σ ε B u ≠ 0} :=
  isOpen_ne_fun (differentiableInProof_2 hτ B).continuous continuous_const

theorem isOpenSubalgebra (hτ : SiegelImpl τ) (k : F) :
    IsOpen (subalgebraInProof_52 s τ σ ε ρ k) := by
  rw [isOpen_iff_mem_nhds]
  rintro u ⟨AB, hB, hk, hBuImpl⟩
  exact Filter.mem_of_superset ((isOpenDistinct_2 hτ AB.2).mem_nhds hBuImpl)
    fun v hvImpl => ⟨AB, hB, hk, hvImpl⟩

theorem subalgebraIdentity_21 (hτ : SiegelImpl τ)
    (hkerImpl : RingHom.ker ρ = idealMvPolynomial_7 L s τ M σ ε)
    {k : F} {A B : MvPolynomial (CharZeroDerivationRankGermData g M) L} (hB : ρ B ≠ 0) (hk : k = ρ A / ρ B)
    {u : Fin g → ℂ} (hBuImpl : mvPolynomialEval_3 s τ σ ε B u ≠ 0) :
    subalgebraInProof_97 s τ σ ε ρ k =ᶠ[𝓝 u]
      fun v => mvPolynomialEval_3 s τ σ ε A v / mvPolynomialEval_3 s τ σ ε B v := by
  filter_upwards [(isOpenDistinct_2 hτ B).mem_nhds hBuImpl] with v hvImpl
  exact subalgebraIdentity_15 hkerImpl hB hk hvImpl

theorem differentiableAtSubalgebra_2 (hτ : SiegelImpl τ)
    (hkerImpl : RingHom.ker ρ = idealMvPolynomial_7 L s τ M σ ε) {k : F} {u : Fin g → ℂ}
    (hu : u ∈ subalgebraInProof_52 s τ σ ε ρ k) :
    DifferentiableAt ℂ (subalgebraInProof_97 s τ σ ε ρ k) u := by
  obtain ⟨⟨A, B⟩, hB, hk, hBuImpl⟩ := hu
  have hd : DifferentiableAt ℂ
      (fun v => mvPolynomialEval_3 s τ σ ε A v / mvPolynomialEval_3 s τ σ ε B v) u := by
    simp only [div_eq_mul_inv]
    exact ((differentiableInProof_2 hτ A) u).fun_mul
      (((differentiableInProof_2 hτ B) u).fun_inv hBuImpl)
  exact hd.congr_of_eventuallyEq (subalgebraIdentity_21 hτ hkerImpl hB hk hBuImpl)

theorem subalgebraDistinct (hτ : SiegelImpl τ)
    (hkerImpl : RingHom.ker ρ = idealMvPolynomial_7 L s τ M σ ε) {k : F}
    (hex : ∃ PQ : MvPolynomial (CharZeroDerivationRankGermData g M) L × MvPolynomial (CharZeroDerivationRankGermData g M) L,
      ρ PQ.2 ≠ 0 ∧ k = ρ PQ.1 / ρ PQ.2) :
    ∃ Q : MvPolynomial (CharZeroDerivationRankGermData g M) L, (∀ᵐ u, mvPolynomialEval_3 s τ σ ε Q u ≠ 0) ∧
      ∀ u, mvPolynomialEval_3 s τ σ ε Q u ≠ 0 →
        mvPolynomialInProof_34 s τ σ ε ρ k =ᶠ[𝓝 u] subalgebraInProof_97 s τ σ ε ρ k := by
  refine ⟨hex.choose.2, valueNeZero_64 hτ hkerImpl hex.choose_spec.1, fun u hu => ?_⟩
  have hfunImpl : mvPolynomialInProof_34 s τ σ ε ρ k = fun v =>
      mvPolynomialEval_3 s τ σ ε hex.choose.1 v / mvPolynomialEval_3 s τ σ ε hex.choose.2 v := by
    funext v
    rw [mvPolynomialInProof_34, dite_eq_left hex]
  rw [hfunImpl]
  exact (subalgebraIdentity_21 hτ hkerImpl hex.choose_spec.1 hex.choose_spec.2 hu).symm

theorem subalgebraIdentity_31 (hkerImpl : RingHom.ker ρ = idealMvPolynomial_7 L s τ M σ ε)
    (a : L) (u : Fin g → ℂ) :
    u ∈ subalgebraInProof_52 s τ σ ε ρ (algebraMap L F a) ∧
      subalgebraInProof_97 s τ σ ε ρ (algebraMap L F a) u = s a := by
  have h1 : ρ 1 ≠ 0 := by
    rw [map_one]
    exact one_ne_zero
  have hk : algebraMap L F a = ρ (C a) / ρ 1 := by
    rw [map_one, div_one, ← MvPolynomial.algebraMap_eq, AlgHom.commutes]
  have hu : mvPolynomialEval_3 s τ σ ε (1 : MvPolynomial (CharZeroDerivationRankGermData g M) L) u ≠ 0 := by
    simp [mvPolynomialEval_3]
  refine ⟨⟨(C a, 1), h1, hk, hu⟩, ?_⟩
  rw [subalgebraIdentity_15 hkerImpl h1 hk hu]
  simp [mvPolynomialEval_3]

theorem subalgebraIdentity_36 (hkerImpl : RingHom.ker ρ = idealMvPolynomial_7 L s τ M σ ε) {a b : F}
    {u : Fin g → ℂ} (ha : u ∈ subalgebraInProof_52 s τ σ ε ρ a) (hb : u ∈ subalgebraInProof_52 s τ σ ε ρ b) :
    u ∈ subalgebraInProof_52 s τ σ ε ρ (a + b) ∧
      subalgebraInProof_97 s τ σ ε ρ (a + b) u =
        subalgebraInProof_97 s τ σ ε ρ a u + subalgebraInProof_97 s τ σ ε ρ b u := by
  obtain ⟨⟨A, B⟩, hB, hk, hBuImpl⟩ := ha
  obtain ⟨⟨A', B'⟩, hB', hk', hPadicAlgCl_3⟩ := hb
  dsimp only at hB hk hBuImpl hB' hk' hPadicAlgCl_3
  have hB2 : ρ (B * B') ≠ 0 := by
    rw [map_mul]
    exact mul_ne_zero hB hB'
  have hk2Impl : a + b = ρ (A * B' + B * A') / ρ (B * B') := by
    rw [hk, hk', div_add_div _ _ hB hB', map_add, map_mul, map_mul, map_mul]
  have hMulDistinct_14 : mvPolynomialEval_3 s τ σ ε (B * B') u ≠ 0 := by
    rw [mulIdentity_246]
    exact mul_ne_zero hBuImpl hPadicAlgCl_3
  refine ⟨⟨(A * B' + B * A', B * B'), hB2, hk2Impl, hMulDistinct_14⟩, ?_⟩
  rw [subalgebraIdentity_15 hkerImpl hB2 hk2Impl hMulDistinct_14, subalgebraIdentity_15 hkerImpl hB hk hBuImpl,
    subalgebraIdentity_15 hkerImpl hB' hk' hPadicAlgCl_3, addIdentity_174, mulIdentity_246,
    mulIdentity_246, mulIdentity_246, div_add_div _ _ hBuImpl hPadicAlgCl_3]

theorem subalgebraIdentity_34 (hkerImpl : RingHom.ker ρ = idealMvPolynomial_7 L s τ M σ ε) {a b : F}
    {u : Fin g → ℂ} (ha : u ∈ subalgebraInProof_52 s τ σ ε ρ a) (hb : u ∈ subalgebraInProof_52 s τ σ ε ρ b) :
    u ∈ subalgebraInProof_52 s τ σ ε ρ (a * b) ∧
      subalgebraInProof_97 s τ σ ε ρ (a * b) u =
        subalgebraInProof_97 s τ σ ε ρ a u * subalgebraInProof_97 s τ σ ε ρ b u := by
  obtain ⟨⟨A, B⟩, hB, hk, hBuImpl⟩ := ha
  obtain ⟨⟨A', B'⟩, hB', hk', hPadicAlgCl_3⟩ := hb
  dsimp only at hB hk hBuImpl hB' hk' hPadicAlgCl_3
  have hB2 : ρ (B * B') ≠ 0 := by
    rw [map_mul]
    exact mul_ne_zero hB hB'
  have hk2Impl : a * b = ρ (A * A') / ρ (B * B') := by
    rw [hk, hk', div_mul_div_comm, map_mul, map_mul]
  have hMulDistinct_14 : mvPolynomialEval_3 s τ σ ε (B * B') u ≠ 0 := by
    rw [mulIdentity_246]
    exact mul_ne_zero hBuImpl hPadicAlgCl_3
  refine ⟨⟨(A * A', B * B'), hB2, hk2Impl, hMulDistinct_14⟩, ?_⟩
  rw [subalgebraIdentity_15 hkerImpl hB2 hk2Impl hMulDistinct_14, subalgebraIdentity_15 hkerImpl hB hk hBuImpl,
    subalgebraIdentity_15 hkerImpl hB' hk' hPadicAlgCl_3, mulIdentity_246, mulIdentity_246,
    div_mul_div_comm]

theorem uMemSubalgebra_2 {hM : 0 < M}
    (hkerImpl : RingHom.ker ρ = idealMvPolynomial_7 L s τ M σ ε)
    {T : Set (intermediateFieldInProof_4 hM ρ)} {u : Fin g → ℂ}
    (hT : ∀ k ∈ T, u ∈ subalgebraInProof_52 s τ σ ε ρ (k : F)) {k : intermediateFieldInProof_4 hM ρ}
    (hk : k ∈ Algebra.adjoin L T) : u ∈ subalgebraInProof_52 s τ σ ε ρ (k : F) := by
  induction hk using Algebra.adjoin_induction with
  | mem x hx => exact hT x hx
  | algebraMap a => exact (subalgebraIdentity_31 hkerImpl a u).1
  | add x y _ _ hx hy => exact (subalgebraIdentity_36 hkerImpl hx hy).1
  | mul x y _ _ hx hy => exact (subalgebraIdentity_34 hkerImpl hx hy).1

def toFunSubalgebra {hM : 0 < M} (hkerImpl : RingHom.ker ρ = idealMvPolynomial_7 L s τ M σ ε)
    (m : TopFormModel L (intermediateFieldInProof_4 hM ρ) g) (u : Fin g → ℂ)
    (hu : ∀ r : m.ring, u ∈ subalgebraInProof_52 s τ σ ε ρ ((r : intermediateFieldInProof_4 hM ρ) : F)) :
    m.ring →+* ℂ where
  toFun r := subalgebraInProof_97 s τ σ ε ρ ((r : intermediateFieldInProof_4 hM ρ) : F) u
  map_one' := by
    have h := (subalgebraIdentity_31 hkerImpl (1 : L) u).2
    simp only [map_one] at h
    exact h
  map_mul' x y := (subalgebraIdentity_34 hkerImpl (hu x) (hu y)).2
  map_zero' := by
    have h := (subalgebraIdentity_31 hkerImpl (0 : L) u).2
    simp only [map_zero] at h
    exact h
  map_add' x y := (subalgebraIdentity_36 hkerImpl (hu x) (hu y)).2

theorem algebraMapEqS_2 {hM : 0 < M}
    (hkerImpl : RingHom.ker ρ = idealMvPolynomial_7 L s τ M σ ε)
    (m : TopFormModel L (intermediateFieldInProof_4 hM ρ) g) (u : Fin g → ℂ)
    (hu : ∀ r : m.ring, u ∈ subalgebraInProof_52 s τ σ ε ρ ((r : intermediateFieldInProof_4 hM ρ) : F)) :
    (toFunSubalgebra hkerImpl m u hu).comp (algebraMap L m.ring) = s :=
  RingHom.ext fun a => (subalgebraIdentity_31 hkerImpl a u).2

end Values

section Points

variable {g M : ℕ} {L : Type} [Field L] {F : Type} [Field F] [Algebra L F]
  {ρ : MvPolynomial (CharZeroDerivationRankGermData g M) L →ₐ[L] F} {s : L →+* ℂ}
  {τ : Matrix (Fin g) (Fin g) ℂ} {σ : CharZeroDerivationRankGermData g M ≃ CharZeroDerivationRankGermData g M}
  {ε : CharZeroDerivationRankGermData g M → ℂ}

theorem mvPolynomialIdentity_27 {S : Type} [CommSemiring S] (f : L →+* S) {d : ℕ}
    {B : MvPolynomial (CharZeroDerivationRankGermData g M) L} (hB : B.IsHomogeneous d) (a : S)
    (x : CharZeroDerivationRankGermData g M → S) :
    eval₂ f (fun c => a * x c) B = a ^ d * eval₂ f x B := by
  rw [eval₂_eq', eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun e he => ?_
  have hdegImpl : ∑ i, e i = d := by
    rw [← Finsupp.degree_eq_sum]
    by_contra h
    exact (mem_support_iff.mp he) (hB.coeff_eq_zero h)
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hdegImpl]
  ring

def intermediateFieldInProof_69 {hM : 0 < M} (m : TopFormModel L (intermediateFieldInProof_4 hM ρ) g) :
    m.ring →ₐ[L] F :=
  (intermediateFieldInProof_4 hM ρ).val.comp m.ring.val

theorem injectiveInProof_136 {hM : 0 < M}
    (m : TopFormModel L (intermediateFieldInProof_4 hM ρ) g) : Function.Injective (intermediateFieldInProof_69 m) :=
  Subtype.val_injective.comp Subtype.val_injective

theorem aevalEqPow_6 {hM : 0 < M}
    {m : TopFormModel L (intermediateFieldInProof_4 hM ρ) g} (hm : ∀ c, expInProof_10 hM ρ c ∈ m.ring)
    {d : ℕ} {B : MvPolynomial (CharZeroDerivationRankGermData g M) L} (hB : B.IsHomogeneous d) :
    intermediateFieldInProof_69 m (aeval (fun c => (⟨expInProof_10 hM ρ c, hm c⟩ : m.ring)) B) =
      ρ B / ρ (X (arithmeticAbelianHeights_5 hM)) ^ d := by
  rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
  have ht : (fun c => intermediateFieldInProof_69 m (⟨expInProof_10 hM ρ c, hm c⟩ : m.ring)) =
      fun c => (ρ (X (arithmeticAbelianHeights_5 hM)))⁻¹ * ρ (X c) := by
    funext c
    exact div_eq_inv_mul _ _
  rw [ht, aeval_def, mvPolynomialIdentity_27 _ hB, ← aeval_def, inv_pow, inv_mul_eq_div]
  congr 1
  exact (DFunLike.congr_fun (aeval_unique ρ) B).symm

theorem aevalEqZero_70 {hM : 0 < M}
    {m : TopFormModel L (intermediateFieldInProof_4 hM ρ) g} (hm : ∀ c, expInProof_10 hM ρ c ∈ m.ring)
    (logHeightLeNum : ∀ P ∈ RingHom.ker ρ, aeval (fun c => expInProof_10 hM ρ c) P = 0)
    {P : MvPolynomial (CharZeroDerivationRankGermData g M) L} (hP : P ∈ RingHom.ker ρ) :
    aeval (fun c => (⟨expInProof_10 hM ρ c, hm c⟩ : m.ring)) P = 0 := by
  apply Subtype.val_injective
  have h := DFunLike.congr_fun (MvPolynomial.comp_aeval
    (f := fun c => (⟨expInProof_10 hM ρ c, hm c⟩ : m.ring)) m.ring.val) P
  rw [ZeroMemClass.coe_zero]
  exact h.trans (logHeightLeNum P hP)

theorem oneIdentity_189 [IsEmpty (Fin g)] (z : Fin g → ℂ)
    (c : CharZeroDerivationRankGermData g M) : expInProof_2 M τ z c = 1 := by
  rw [expInProof_2, tsum_eq_single 0 fun n hn => absurd (Subsingleton.elim n 0) hn]
  simp [dotProduct]

theorem valueNeZero_179 (hM : 0 < M)
    (hkerImpl : RingHom.ker ρ = idealMvPolynomial_7 L s τ M σ ε) (hε : ∀ c, ‖ε c‖ = 1)
    (m : TopFormModel L (intermediateFieldInProof_4 hM ρ) g) : ρ (X (arithmeticAbelianHeights_5 hM)) ≠ 0 := by
  intro h0
  have hbot : ∀ k : intermediateFieldInProof_4 hM ρ, ∃ a : L, algebraMap L _ a = k := by
    intro k
    have hle : intermediateFieldInProof_4 hM ρ ≤ ⊥ := by
      rw [intermediateFieldInProof_4, IntermediateField.adjoin_le_iff]
      rintro _ ⟨c, rfl⟩
      have h0Impl : ρ (X (fun _ => ⟨0, hM⟩, fun _ => ⟨0, hM⟩)) = 0 := h0
      simp only [h0Impl, div_zero]
      exact zero_mem _
    obtain ⟨a, ha⟩ := IntermediateField.mem_bot.1 (hle k.2)
    exact ⟨a, Subtype.ext ha⟩
  have hempty : IsEmpty (Fin g) := ⟨fun j => by
    obtain ⟨a, ha⟩ := hbot (m.coord j)
    apply m.isTranscendenceBasis.1.transcendental j
    rw [← ha]
    exact isAlgebraic_algebraMap a⟩
  have h1 := valueEqZero_156 (σ := σ) (ε := ε) hkerImpl h0 0
  rw [mvPolynomialEval_3, eval₂_X, oneIdentity_189, mul_one] at h1
  have h2 := hε (arithmeticAbelianHeights_5 hM)
  rw [h1, norm_zero] at h2
  exact zero_ne_one h2

theorem subalgebraIdentity_8 (hM : 0 < M) (hτ : SiegelImpl τ)
    (hshift : MatrixSiegelCondition_70) (hBInProof_4 : MatrixSiegelCondition_68)
    (hkerImpl : RingHom.ker ρ = idealMvPolynomial_7 L s τ M σ ε)
    (logHeightLeNum : ∀ P ∈ RingHom.ker ρ, aeval (fun c => expInProof_10 hM ρ c) P = 0)
    (himage : RingHomKerCondition_2 ρ s τ σ ε) {m : TopFormModel L (intermediateFieldInProof_4 hM ρ) g}
    (hchart : MvPolynomialIsHomogeneousCondition_38 hM m) (hClosedBallMembership : ρ (X (arithmeticAbelianHeights_5 hM)) ≠ 0)
    (φ : m.ring →+* ℂ) (hφ : φ.comp (algebraMap L m.ring) = s) :
    ∃ u ∈ icoMatrix τ M, ∀ r : m.ring,
      u ∈ subalgebraInProof_52 s τ σ ε ρ ((r : intermediateFieldInProof_4 hM ρ) : F) ∧
        φ r = subalgebraInProof_97 s τ σ ε ρ ((r : intermediateFieldInProof_4 hM ρ) : F) u := by
  set w := ρ (X (arithmeticAbelianHeights_5 hM)) with hw
  let t : CharZeroDerivationRankGermData g M → m.ring := fun c => ⟨expInProof_10 hM ρ c, hchart.1 c⟩
  let p : CharZeroDerivationRankGermData g M → ℂ := fun c => φ (t c)
  have hφa : ∀ P, φ (aeval t P) = eval₂ s p P := by
    intro P
    rw [aeval_def, eval₂_comp_left, hφ]
    rfl
  have ht0Impl : t (arithmeticAbelianHeights_5 hM) = 1 := by
    apply injectiveInProof_136 m
    rw [map_one]
    exact div_self hClosedBallMembership
  have hp0 : p ≠ 0 := by
    intro h
    have h1 := congrFun h (arithmeticAbelianHeights_5 hM)
    simp only [p, ht0Impl, map_one, Pi.zero_apply] at h1
    exact one_ne_zero h1
  have hEvalIdentity_25 : ∀ P ∈ RingHom.ker ρ, eval₂ s p P = 0 := by
    intro P hP
    rw [← hφa, aevalEqZero_70 hchart.1 logHeightLeNum hP, map_zero]
  obtain ⟨z, κ, hκ, hpz⟩ := himage p hp0 hEvalIdentity_25
  obtain ⟨a, b, hab⟩ := hshift g M τ hM hτ z
  obtain ⟨e, he, hSubringMemDep⟩ := hBInProof_4 g M τ σ ε hM hτ z a b
  refine ⟨z + matrixMulVec_2 τ M a b, hab, fun r => ?_⟩
  set u := z + matrixMulVec_2 τ M a b with hu
  have hpvImpl : p = fun c => (κ * e⁻¹) * expInProof_52 M τ σ ε u c := by
    funext c
    have h1 := congrFun hpz c
    have h2 := congrFun hSubringMemDep c
    simp only [Pi.smul_apply, smul_eq_mul] at h1 h2
    rw [h1, h2, mul_assoc κ, inv_mul_cancel_left₀ he]
  have hvalImpl : ∀ {d : ℕ} {A : MvPolynomial (CharZeroDerivationRankGermData g M) L}, A.IsHomogeneous d →
      eval₂ s p A = (κ * e⁻¹) ^ d * mvPolynomialEval_3 s τ σ ε A u := by
    intro d A hA
    rw [hpvImpl, mvPolynomialIdentity_27 s hA]
    rfl
  obtain ⟨d, A, B, hA, hB, hBBound_9, hr, β, hβ, effectiveForm_25⟩ := hchart.2 (r : intermediateFieldInProof_4 hM ρ) r.2
  have hWLeD : w ^ d ≠ 0 := pow_ne_zero _ hClosedBallMembership
  have hBt : intermediateFieldInProof_69 m (aeval t B) = ρ B / w ^ d := aevalEqPow_6 hchart.1 hB
  have isIntegralInProof_181 : intermediateFieldInProof_69 m (aeval t A) = ρ A / w ^ d := aevalEqPow_6 hchart.1 hA
  have hinv : aeval t B * (⟨β, hβ⟩ : m.ring) = 1 := by
    apply injectiveInProof_136 m
    rw [map_mul, map_one, hBt]
    change ρ B / w ^ d * ((β : intermediateFieldInProof_4 hM ρ) : F) = 1
    rw [effectiveForm_25, ← hw]
    field_simp
  have bInProof_3 : r * aeval t B = aeval t A := by
    apply injectiveInProof_136 m
    rw [map_mul, hBt, isIntegralInProof_181]
    change ((r : intermediateFieldInProof_4 hM ρ) : F) * (ρ B / w ^ d) = ρ A / w ^ d
    rw [hr]
    field_simp
  have hBBound_14 : φ (aeval t B) ≠ 0 := by
    intro h
    have h1 := congrArg φ hinv
    rw [map_mul, h, zero_mul, map_one] at h1
    exact zero_ne_one h1
  have hBuImpl : mvPolynomialEval_3 s τ σ ε B u ≠ 0 := by
    intro h
    apply hBBound_14
    rw [hφa, hvalImpl hB, h, mul_zero]
  have hk : (κ * e⁻¹) ^ d ≠ 0 := pow_ne_zero _ (mul_ne_zero hκ (inv_ne_zero he))
  have huvInProof : φ r = mvPolynomialEval_3 s τ σ ε A u / mvPolynomialEval_3 s τ σ ε B u := by
    have h1 := congrArg φ bInProof_3
    rw [map_mul, hφa, hφa, hvalImpl hB, hvalImpl hA] at h1
    rw [eq_div_iff hBuImpl]
    apply mul_left_cancel₀ hk
    linear_combination h1
  exact ⟨⟨(A, B), hBBound_9, hr, hBuImpl⟩, by rw [huvInProof, subalgebraIdentity_15 hkerImpl hBBound_9 hr hBuImpl]⟩

end Points

end Arithmetic.AbelianHeights.FunInvTsumEqSingleTheory
