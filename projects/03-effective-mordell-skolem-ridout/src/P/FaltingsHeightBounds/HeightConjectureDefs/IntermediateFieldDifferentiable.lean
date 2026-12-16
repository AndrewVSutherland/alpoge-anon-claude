module
public import P.FaltingsHeightBounds.HeightConjectureDefs.NumberFieldHeightCondition
import P.FaltingsHeightBounds.RelativeFaltingsHeight.ENNRealLeSum
import P.FaltingsHeightBounds.HeightConjectureDefs.DifferentiableGtFderiv
import P.FaltingsHeightBounds.HeightConjectureDefs.IntegralLtTop
import P.FaltingsHeightBounds.HeightConjectureDefs.ENNRealBound

public section

noncomputable section

namespace Arithmetic.AbelianHeights

open MeasureTheory MvPolynomial ExistsPartitionApproximatesLinearTheory Filter Topology MapTsumApplyApplyTheory
  MeasurePreservingSubRightFloorNegTheory MeasureUnionNullIffMeasurableProdTheory

section Realize

variable {g M : ℕ} {L : Type} [Field L] {F : Type} [Field F] [Algebra L F]
  {ρ : MvPolynomial (CharZeroDerivationRankGermData g M) L →ₐ[L] F} {s : L →+* ℂ}
  {τ : Matrix (Fin g) (Fin g) ℂ} {σ : CharZeroDerivationRankGermData g M ≃ CharZeroDerivationRankGermData g M}
  {ε : CharZeroDerivationRankGermData g M → ℂ}

private theorem mulIdentity_176 (P : MvPolynomial (CharZeroDerivationRankGermData g M) L)
    (z : Fin g → ℂ) :
    MvPolynomial.eval₂Hom ((Pi.constRingHom (Fin g → ℂ) ℂ).comp s)
      (fun c z => ε c * expInProof_2 M τ z (σ c)) P z = mvPolynomialEval_3 s τ σ ε P z := by
  have h2 := MvPolynomial.eval₂_comp_left (Pi.evalRingHom (fun _ : Fin g → ℂ => ℂ) z)
    ((Pi.constRingHom (Fin g → ℂ) ℂ).comp s) (fun c z => ε c * expInProof_2 M τ z (σ c)) P
  have h3 : (Pi.evalRingHom (fun _ : Fin g → ℂ => ℂ) z).comp
      ((Pi.constRingHom (Fin g → ℂ) ℂ).comp s) = s := RingHom.ext fun _ => rfl
  rw [h3] at h2
  exact h2

private theorem mulIdentity_246 (P Q : MvPolynomial (CharZeroDerivationRankGermData g M) L)
    (z : Fin g → ℂ) :
    mvPolynomialEval_3 s τ σ ε (P * Q) z =
      mvPolynomialEval_3 s τ σ ε P z * mvPolynomialEval_3 s τ σ ε Q z := by
  simp [mvPolynomialEval_3, MvPolynomial.eval₂_mul]

private theorem addIdentity_174 (P Q : MvPolynomial (CharZeroDerivationRankGermData g M) L)
    (z : Fin g → ℂ) :
    mvPolynomialEval_3 s τ σ ε (P + Q) z =
      mvPolynomialEval_3 s τ σ ε P z + mvPolynomialEval_3 s τ σ ε Q z := by
  simp [mvPolynomialEval_3, MvPolynomial.eval₂_add]

private theorem valueEqZero_156
    (hkerImpl : RingHom.ker ρ = idealMvPolynomial_7 L s τ M σ ε)
    {P : MvPolynomial (CharZeroDerivationRankGermData g M) L} (h : ρ P = 0) (z : Fin g → ℂ) :
    mvPolynomialEval_3 s τ σ ε P z = 0 := by
  have hP : P ∈ idealMvPolynomial_7 L s τ M σ ε := by
    rw [← hkerImpl]
    exact h
  have h1 := congrFun (RingHom.mem_ker.1 hP) z
  rw [← mulIdentity_176]
  exact h1

private theorem differentiableInProof_2 (hτ : SiegelImpl τ)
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

private theorem differentiableGtFderiv_2 (hτ : SiegelImpl τ)
    (P : MvPolynomial (CharZeroDerivationRankGermData g M) L) (v : Fin g → ℂ) :
    Differentiable ℂ fun z => fderiv ℂ (mvPolynomialEval_3 s τ σ ε P) z v := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    have : mvPolynomialEval_3 s τ σ ε (MvPolynomial.C a) = fun _ => s a :=
      funext fun z => by simp [mvPolynomialEval_3]
    have h0 : (fun z => fderiv ℂ (fun _ : Fin g → ℂ => s a) z v) = fun _ => 0 :=
      funext fun z => by simp
    rw [this, h0]
    exact differentiable_const _
  | add p q hp hq =>
    have : mvPolynomialEval_3 s τ σ ε (p + q) =
        fun z => mvPolynomialEval_3 s τ σ ε p z + mvPolynomialEval_3 s τ σ ε q z :=
      funext fun z => addIdentity_174 p q z
    have e : (fun z => fderiv ℂ (mvPolynomialEval_3 s τ σ ε (p + q)) z v) = fun z =>
        fderiv ℂ (mvPolynomialEval_3 s τ σ ε p) z v +
          fderiv ℂ (mvPolynomialEval_3 s τ σ ε q) z v := by
      funext z
      rw [this, fderiv_fun_add (differentiableInProof_2 hτ p z)
        (differentiableInProof_2 hτ q z)]
      rfl
    rw [e]
    exact hp.add hq
  | mul_X p c hp =>
    have hθ : Differentiable ℂ fun z => expInProof_2 M τ z (σ c) :=
      differentiableGt hτ.2 (σ c)
    have hh : Differentiable ℂ fun z => ε c * expInProof_2 M τ z (σ c) :=
      (differentiable_const _).mul hθ
    have : mvPolynomialEval_3 s τ σ ε (p * MvPolynomial.X c) =
        fun z => mvPolynomialEval_3 s τ σ ε p z * (ε c * expInProof_2 M τ z (σ c)) := by
      funext z
      rw [mulIdentity_246]
      simp [mvPolynomialEval_3]
    have e : (fun z => fderiv ℂ (mvPolynomialEval_3 s τ σ ε (p * MvPolynomial.X c)) z v) =
        fun z => mvPolynomialEval_3 s τ σ ε p z *
            (ε c * fderiv ℂ (fun w => expInProof_2 M τ w (σ c)) z v) +
          ε c * expInProof_2 M τ z (σ c) * fderiv ℂ (mvPolynomialEval_3 s τ σ ε p) z v := by
      funext z
      rw [this, fderiv_fun_mul (differentiableInProof_2 hτ p z) (hh z),
        fderiv_const_mul (hθ z)]
      simp
    rw [e]
    exact ((differentiableInProof_2 hτ p).mul
      ((differentiable_const _).mul (differentiableGtFderiv hτ.2 (σ c) v))).add
      (hh.mul hp)

private theorem valueNeZero_320
    (hkerImpl : RingHom.ker ρ = idealMvPolynomial_7 L s τ M σ ε)
    {P : MvPolynomial (CharZeroDerivationRankGermData g M) L} (h : ρ P ≠ 0) :
    ∃ z, mvPolynomialEval_3 s τ σ ε P z ≠ 0 := by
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

private theorem valueNeZero_64 (hτ : SiegelImpl τ)
    (hkerImpl : RingHom.ker ρ = idealMvPolynomial_7 L s τ M σ ε)
    {P : MvPolynomial (CharZeroDerivationRankGermData g M) L} (h : ρ P ≠ 0) :
    ∀ᵐ z, mvPolynomialEval_3 s τ σ ε P z ≠ 0 :=
  valueNeZero_42 (differentiableInProof_2 hτ P)
    (valueNeZero_320 hkerImpl h)

private theorem mapSubSubSelfEq
    (hkerImpl : RingHom.ker ρ = idealMvPolynomial_7 L s τ M σ ε)
    {P Q : MvPolynomial (CharZeroDerivationRankGermData g M) L} (h : ρ P = ρ Q) (z : Fin g → ℂ) :
    mvPolynomialEval_3 s τ σ ε P z = mvPolynomialEval_3 s τ σ ε Q z := by
  have h0 : ρ (P - Q) = 0 := by rw [map_sub, h, sub_self]
  have h1 := valueEqZero_156 hkerImpl h0 z
  simp only [mvPolynomialEval_3, MvPolynomial.eval₂_sub] at h1 ⊢
  exact sub_eq_zero.1 h1

variable (s τ σ ε) in
private def ExpCondition_36 (d : ℕ) (P : MvPolynomial (CharZeroDerivationRankGermData g M) L) : Prop :=
  ∀ z w : Fin g → ℂ, ∀ E : ℂ, (∀ c, expInProof_2 M τ w c = E * expInProof_2 M τ z c) →
    mvPolynomialEval_3 s τ σ ε P w = E ^ d * mvPolynomialEval_3 s τ σ ε P z

private theorem mvPolynomialInProof_988 (a : L) : ExpCondition_36 s τ σ ε 0 (MvPolynomial.C a) :=
  fun z w E _ => by simp [mvPolynomialEval_3]

private theorem mvPolynomialInProof_841 : ExpCondition_36 s τ σ ε 0 (1 : MvPolynomial _ L) :=
  fun z w E _ => by simp [mvPolynomialEval_3]

private theorem mvPolynomialInProof_701 (d : ℕ) :
    ExpCondition_36 s τ σ ε d (0 : MvPolynomial (CharZeroDerivationRankGermData g M) L) :=
  fun z w E _ => by simp [mvPolynomialEval_3]

private theorem mvPolynomialInProof_913 (c : CharZeroDerivationRankGermData g M) :
    ExpCondition_36 s τ σ ε 1 (MvPolynomial.X c : MvPolynomial _ L) :=
  fun z w E hE => by simp only [mvPolynomialEval_3, eval₂_X, hE]; ring

private theorem ExpCondition_36.mul {d d' : ℕ} {P P' : MvPolynomial (CharZeroDerivationRankGermData g M) L}
    (h : ExpCondition_36 s τ σ ε d P) (h' : ExpCondition_36 s τ σ ε d' P') :
    ExpCondition_36 s τ σ ε (d + d') (P * P') := fun z w E hE => by
  rw [mulIdentity_246, mulIdentity_246, h z w E hE, h' z w E hE]
  ring

private theorem ExpCondition_36.add {d : ℕ} {P P' : MvPolynomial (CharZeroDerivationRankGermData g M) L}
    (h : ExpCondition_36 s τ σ ε d P) (h' : ExpCondition_36 s τ σ ε d P') :
    ExpCondition_36 s τ σ ε d (P + P') := fun z w E hE => by
  rw [addIdentity_174, addIdentity_174, h z w E hE, h' z w E hE]
  ring

private theorem existsMvPolynomial_20 (hM : 0 < M) (k : intermediateFieldInProof_4 hM ρ) :
    ∃ (A B : MvPolynomial (CharZeroDerivationRankGermData g M) L) (d : ℕ), ρ B ≠ 0 ∧ (k : F) = ρ A / ρ B ∧
      ExpCondition_36 s τ σ ε d A ∧ ExpCondition_36 s τ σ ε d B := by
  obtain ⟨k, hk⟩ := k
  simp only
  induction hk using IntermediateField.adjoin_induction with
  | mem x hx =>
    obtain ⟨c, rfl⟩ := hx
    by_cases h0 : ρ (MvPolynomial.X (fun _ => ⟨0, hM⟩, fun _ => ⟨0, hM⟩)) = 0
    · exact ⟨0, 1, 0, by simp, by simp [h0], mvPolynomialInProof_701 0, mvPolynomialInProof_841⟩
    · exact ⟨MvPolynomial.X c, _, 1, h0, rfl, mvPolynomialInProof_913 c, mvPolynomialInProof_913 _⟩
  | algebraMap x =>
    exact ⟨MvPolynomial.C x, 1, 0, by simp, by simp, mvPolynomialInProof_988 x, mvPolynomialInProof_841⟩
  | add x y _ _ hx hy =>
    obtain ⟨P, Q, d, hQ, rfl, hP1, hQ1Impl⟩ := hx
    obtain ⟨P', Q', d', hQ', rfl, hP2, hQ2Impl⟩ := hy
    refine ⟨P * Q' + P' * Q, Q * Q', d + d', by simp [hQ, hQ'], by
      rw [div_add_div _ _ hQ hQ']; simp only [map_add, map_mul]; ring, ?_, hQ1Impl.mul hQ2Impl⟩
    refine (hP1.mul hQ2Impl).add ?_
    rw [add_comm]
    exact hP2.mul hQ1Impl
  | inv x _ hx =>
    obtain ⟨P, Q, d, hQ, rfl, hP1, hQ1Impl⟩ := hx
    by_cases hP : ρ P = 0
    · exact ⟨0, 1, 0, by simp, by simp [hP], mvPolynomialInProof_701 0, mvPolynomialInProof_841⟩
    · exact ⟨Q, P, d, hP, by rw [inv_div], hQ1Impl, hP1⟩
  | mul x y _ _ hx hy =>
    obtain ⟨P, Q, d, hQ, rfl, hP1, hQ1Impl⟩ := hx
    obtain ⟨P', Q', d', hQ', rfl, hP2, hQ2Impl⟩ := hy
    exact ⟨P * P', Q * Q', d + d', by simp [hQ, hQ'], by rw [map_mul, map_mul, mul_div_mul_comm],
      hP1.mul hP2, hQ1Impl.mul hQ2Impl⟩

private theorem existsMvPolynomial_16 (hM : 0 < M) (k : intermediateFieldInProof_4 hM ρ) :
    ∃ A B : MvPolynomial (CharZeroDerivationRankGermData g M) L, ρ B ≠ 0 ∧ (k : F) = ρ A / ρ B ∧
      mvPolynomialInProof_34 s τ σ ε ρ (k : F) =
        fun z => mvPolynomialEval_3 s τ σ ε A z / mvPolynomialEval_3 s τ σ ε B z := by
  obtain ⟨P, Q, _, hQ, hk, -, -⟩ := existsMvPolynomial_20 (s := s) (τ := τ) (σ := σ) (ε := ε) hM k
  have hex : ∃ PQ : MvPolynomial (CharZeroDerivationRankGermData g M) L × MvPolynomial (CharZeroDerivationRankGermData g M) L,
      ρ PQ.2 ≠ 0 ∧ (k : F) = ρ PQ.1 / ρ PQ.2 := ⟨(P, Q), hQ, hk⟩
  refine ⟨hex.choose.1, hex.choose.2, hex.choose_spec.1, hex.choose_spec.2, ?_⟩
  funext z
  rw [mvPolynomialInProof_34, dite_eq_left_of_eq_true (eq_true hex)]

private theorem addIdentity_1077 (hM : 0 < M) (hτ : SiegelImpl τ)
    (hkerImpl : RingHom.ker ρ = idealMvPolynomial_7 L s τ M σ ε) (k : intermediateFieldInProof_4 hM ρ)
    (p q : Fin g → ℤ) :
    ∀ᵐ z, (fun w => mvPolynomialInProof_34 s τ σ ε ρ (k : F) (w + matrixMulVec_2 τ M p q)) =ᶠ[𝓝 z]
      mvPolynomialInProof_34 s τ σ ε ρ (k : F) := by
  obtain ⟨P, Q, hQ, hk, hfunImpl⟩ :=
    existsMvPolynomial_16 (s := s) (τ := τ) (σ := σ) (ε := ε) hM k
  obtain ⟨A, B, d, hB, hk', hA, hBs⟩ :=
    existsMvPolynomial_20 (s := s) (τ := τ) (σ := σ) (ε := ε) hM k
  set v := matrixMulVec_2 τ M p q
  have hPowIdentity_9 : ∀ w, mvPolynomialEval_3 s τ σ ε P w * mvPolynomialEval_3 s τ σ ε B w =
      mvPolynomialEval_3 s τ σ ε A w * mvPolynomialEval_3 s τ σ ε Q w := by
    intro w
    have h1 : ρ (P * B) = ρ (A * Q) := by
      rw [map_mul, map_mul]
      exact (div_eq_div_iff hQ hB).1 (hk.symm.trans hk')
    have h2 := mapSubSubSelfEq hkerImpl h1 w
    rwa [mulIdentity_246, mulIdentity_246] at h2
  have hNatDegreeLeN_2 := differentiableInProof_2 (s := s) (σ := σ) (ε := ε) hτ Q
  have hBd := differentiableInProof_2 (s := s) (σ := σ) (ε := ε) hτ B
  have hDifferentiableIdentity_5 : Differentiable ℂ (mvPolynomialEval_3 s τ σ ε Q ∘ fun z => z + v) :=
    hNatDegreeLeN_2.comp (differentiable_id.add_const v)
  have comapAlgebraMap_11 : ∀ᵐ z, mvPolynomialEval_3 s τ σ ε Q (z + v) ≠ 0 := by
    refine valueNeZero_42 hDifferentiableIdentity_5 ?_
    obtain ⟨z, hz⟩ := valueNeZero_320 hkerImpl hQ
    exact ⟨z - v, by simpa using hz⟩
  filter_upwards [valueNeZero_64 hτ hkerImpl hQ, comapAlgebraMap_11,
    valueNeZero_64 hτ hkerImpl hB] with z hz1Impl hz2 hz3
  have hU : IsOpen ({w | mvPolynomialEval_3 s τ σ ε Q w ≠ 0} ∩
      ({w | mvPolynomialEval_3 s τ σ ε Q (w + v) ≠ 0} ∩ {w | mvPolynomialEval_3 s τ σ ε B w ≠ 0})) :=
    (isOpen_ne_fun hNatDegreeLeN_2.continuous continuous_const).inter
      ((isOpen_ne_fun hDifferentiableIdentity_5.continuous continuous_const).inter
        (isOpen_ne_fun hBd.continuous continuous_const))
  filter_upwards [hU.mem_nhds ⟨hz1Impl, hz2, hz3⟩] with w hw
  obtain ⟨hw1, hw2Impl, hPowIdentity_11⟩ := hw
  obtain ⟨E, hE, hEcImpl⟩ := eNeAdd_2 hτ.1 hM p q w
  have hMem_22 := hA w (w + v) E hEcImpl
  have hLogBound_49 := hBs w (w + v) E hEcImpl
  have detFinThree_13 : E ^ d ≠ 0 := pow_ne_zero _ hE
  rw [hfunImpl]
  simp only
  rw [div_eq_div_iff hw2Impl hw1]
  have c1 := hPowIdentity_9 w
  have c2 := hPowIdentity_9 (w + v)
  rw [hMem_22, hLogBound_49] at c2
  apply mul_left_cancel₀ (mul_ne_zero detFinThree_13 hPowIdentity_11)
  linear_combination (mvPolynomialEval_3 s τ σ ε Q w) * c2 -
    (E ^ d * mvPolynomialEval_3 s τ σ ε Q (w + v)) * c1

end Realize

private theorem fderivIdentity_74 {g : ℕ} {A B : (Fin g → ℂ) → ℂ} (hA : Differentiable ℂ A)
    (hB : Differentiable ℂ B) {z : Fin g → ℂ} (hz : B z ≠ 0) (v : Fin g → ℂ) :
    fderiv ℂ (fun w => A w / B w) z v * B z ^ 2 =
      fderiv ℂ A z v * B z - A z * fderiv ℂ B z v := by
  have hR : DifferentiableAt ℂ (fun w => A w / B w) z := by
    simp only [div_eq_mul_inv]
    exact (hA z).fun_mul ((hB z).fun_inv hz)
  have logHeightLeFinrank : (fun w => A w / B w * B w) =ᶠ[𝓝 z] A :=
    (hB.continuous.continuousAt.eventually_ne hz).mono fun w hw => div_mul_cancel₀ (A w) hw
  have h1 : fderiv ℂ (fun w => A w / B w * B w) z = fderiv ℂ A z := logHeightLeFinrank.fderiv_eq
  rw [fderiv_fun_mul hR (hB z)] at h1
  have h2 := congrArg (fun T : (Fin g → ℂ) →L[ℂ] ℂ => T v) h1
  simp only [add_apply, smul_apply, smul_eq_mul] at h2
  rw [← h2]
  field_simp
  ring

private theorem differentiableGtProd {g : ℕ} {ι : Type} (u : Finset ι)
    (f : ι → (Fin g → ℂ) → ℂ) (h : ∀ i, Differentiable ℂ (f i)) :
    Differentiable ℂ fun z => ∏ i ∈ u, f i z := by
  classical
  induction u using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty]
    exact differentiable_const _
  | insert a u ha ih =>
    simp only [Finset.prod_insert ha]
    exact (h a).mul ih

private theorem differentiableGtDet_2 {g : ℕ} {N : (Fin g → ℂ) → Matrix (Fin g) (Fin g) ℂ}
    (h : ∀ j k, Differentiable ℂ fun z => N z j k) : Differentiable ℂ fun z => (N z).det := by
  simp only [Matrix.det_apply']
  exact Differentiable.fun_sum fun π _ => (differentiable_const _).mul
    (differentiableGtProd Finset.univ (fun i z => N z (π i) i) fun i => h _ _)

theorem intermediateFieldDifferentiable : NumberFieldMvPolynomialCondition_77 := by
  intro g M hM L _ _ F _ _ ρ s τ σ ε m hτ _ hkerImpl hsep hreg
  choose A B hB hk hfunImpl using fun k : intermediateFieldInProof_4 hM ρ =>
    existsMvPolynomial_16 (s := s) (τ := τ) (σ := σ) (ε := ε) hM k
  let T := mvPolynomialEval_3 s τ σ ε
  have argumentInProof : ∀ P, Differentiable ℂ (T P) := fun P => differentiableInProof_2 hτ P
  let f : intermediateFieldInProof_4 hM ρ := m.coeff
  let x : Fin g → intermediateFieldInProof_4 hM ρ := fun j => m.coord j
  let D : (Fin g → ℂ) → Matrix (Fin g) (Fin g) ℂ := fun z => Matrix.of fun j k =>
    fderiv ℂ (T (A (x j))) z (Pi.single k 1) * T (B (x j)) z -
      T (A (x j)) z * fderiv ℂ (T (B (x j))) z (Pi.single k 1)
  let PullBindCondition : (Fin g → ℂ) → ℂ := fun z => T (A f) z * (D z).det
  let mvPowerSeries_6 : (Fin g → ℂ) → ℂ := fun z => T (B f) z * ∏ j, T (B (x j)) z ^ 2
  have hNatDegreeLeN : Differentiable ℂ PullBindCondition := (argumentInProof _).mul (differentiableGtDet_2 fun j k =>
    ((differentiableGtFderiv_2 hτ _ _).mul (argumentInProof _)).sub
      ((argumentInProof _).mul (differentiableGtFderiv_2 hτ _ _)))
  have hNatDegreeLeN_2 : Differentiable ℂ mvPowerSeries_6 :=
    (argumentInProof _).mul (differentiableGtProd Finset.univ
      (fun j z => T (B (x j)) z ^ 2) fun j => (argumentInProof _).pow 2)
  have hgood : ∀ᵐ z, T (B f) z ≠ 0 ∧ ∀ j, T (B (x j)) z ≠ 0 :=
    (valueNeZero_64 hτ hkerImpl (hB f)).and
      (ae_all_iff.2 fun j => valueNeZero_64 hτ hkerImpl (hB (x j)))
  have helimInProof : ∀ᵐ z, mvPowerSeries_6 z ≠ 0 ∧ mvPolynomialCoeff hM m s τ σ ε z = PullBindCondition z / mvPowerSeries_6 z := by
    filter_upwards [hgood] with z hz
    have hprodImpl : ∏ j, T (B (x j)) z ^ 2 ≠ 0 :=
      Finset.prod_ne_zero_iff.2 fun j _ => pow_ne_zero _ (hz.2 j)
    refine ⟨mul_ne_zero hz.1 hprodImpl, ?_⟩
    have hDz : D z = Matrix.of fun j k => T (B (x j)) z ^ 2 *
        fderiv ℂ (mvPolynomialInProof_34 s τ σ ε ρ ((x j : intermediateFieldInProof_4 hM ρ) : F)) z
          (Pi.single k 1) := by
      ext j k
      simp only [D, Matrix.of_apply]
      rw [hfunImpl (x j), mul_comm (T (B (x j)) z ^ 2),
        fderivIdentity_74 (argumentInProof _) (argumentInProof _) (hz.2 j)]
    have hform : mvPolynomialCoeff hM m s τ σ ε z =
        mvPolynomialInProof_34 s τ σ ε ρ ((f : intermediateFieldInProof_4 hM ρ) : F) z *
          (Matrix.of fun j k : Fin g =>
            fderiv ℂ (mvPolynomialInProof_34 s τ σ ε ρ ((x j : intermediateFieldInProof_4 hM ρ) : F)) z
              (Pi.single k 1)).det := rfl
    have hdetImpl : (Matrix.of fun j k => T (B (x j)) z ^ 2 *
        fderiv ℂ (mvPolynomialInProof_34 s τ σ ε ρ ((x j : intermediateFieldInProof_4 hM ρ) : F)) z
          (Pi.single k 1)).det = (∏ j, T (B (x j)) z ^ 2) *
        (Matrix.of fun j k : Fin g =>
          fderiv ℂ (mvPolynomialInProof_34 s τ σ ε ρ ((x j : intermediateFieldInProof_4 hM ρ) : F)) z
            (Pi.single k 1)).det := by
      rw [← Matrix.det_mul_column]
      simp only [Matrix.of_apply]
    have hb := hz.1
    simp only [PullBindCondition, mvPowerSeries_6]
    rw [hform, hDz, hdetImpl, hfunImpl f]
    have hp := hprodImpl
    simp only [T] at hb hp ⊢
    field_simp
  have hper : ∀ p q : Fin g → ℤ, ∀ᵐ z, mvPolynomialCoeff hM m s τ σ ε (z + matrixMulVec_2 τ M p q) =
      mvPolynomialCoeff hM m s τ σ ε z := by
    intro p q
    filter_upwards [addIdentity_1077 hM hτ hkerImpl f p q,
      ae_all_iff.2 fun j => addIdentity_1077 hM hτ hkerImpl (x j) p q]
      with z hz hzjImpl
    simp only [mvPolynomialCoeff]
    rw [← hz.eq_of_nhds]
    congr 2
    ext j k
    simp only [Matrix.of_apply]
    rw [← fderiv_comp_add_right, (hzjImpl j).fderiv_eq]
  have hquot : ∀ p q : Fin g → ℤ, ∀ᵐ z, mvPowerSeries_6 z ≠ 0 ∧ mvPowerSeries_6 (z + matrixMulVec_2 τ M p q) ≠ 0 ∧
      PullBindCondition (z + matrixMulVec_2 τ M p q) / mvPowerSeries_6 (z + matrixMulVec_2 τ M p q) =
        PullBindCondition z / mvPowerSeries_6 z := by
    intro p q
    have htrImpl := (measurePreserving_add_right volume
      (matrixMulVec_2 τ M p q)).quasiMeasurePreserving.ae helimInProof
    filter_upwards [helimInProof, htrImpl, hper p q] with z h1 h2 h3
    exact ⟨h1.1, h2.1, by rw [← h2.2, ← h1.2, h3]⟩
  refine ⟨PullBindCondition, mvPowerSeries_6, hNatDegreeLeN, hNatDegreeLeN_2, helimInProof.mono fun z hz => hz.1, helimInProof.mono fun z hz => hz.2,
    fun p q => ?_, fun K hK => ?_⟩
  · filter_upwards [hquot p q] with z hz
    exact (div_eq_div_iff hz.2.1 hz.1).1 hz.2.2
  · refine integralLtTop hτ hM
      (fun p q => (hquot p q).mono fun z hz => by simp only [hz.2.2]) ?_ hK
    calc ∫⁻ z in icoMatrix τ M, (‖PullBindCondition z / mvPowerSeries_6 z‖₊ : ENNReal) ^ 2
        = ∫⁻ z in icoMatrix τ M, (‖mvPolynomialCoeff hM m s τ σ ε z‖₊ : ENNReal) ^ 2 :=
          lintegral_congr_ae (ae_restrict_of_ae (helimInProof.mono fun z hz => by simp only [hz.2]))
      _ ≤ m.eNNReal s := eNNRealBound_26 hM m hτ hkerImpl hsep
      _ < ⊤ := (hreg s).2

end Arithmetic.AbelianHeights
