import Mathlib
import P.EllipticTranscendence.MultiplicityEstimates.MvPowerSeries
import P.EllipticTranscendence.MultiplicityEstimates.MulMemOfReal
import P.EllipticTranscendence.MultiplicityEstimates.MvPolynomialAeval
import P.EllipticTranscendence.PeriodLattices.PeriodPairDerivWeierstrassP

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace IsogenyEstimates.TranscendenceMethod.PderivInvConsZeroZeroTheory

open IsogenyEstimates.TranscendenceMethod IsogenyEstimates.TranscendenceMethod.Z

noncomputable section

section Gen

variable {B B' : Type} [CommRing B] [Algebra ℂ B] [CommRing B'] [Algebra ℂ B']

theorem succSemiconjEq {n : ℕ} (δ : Fin n → Derivation ℂ B B) (δ' : Fin n → Derivation ℂ B' B')
    (φ : B' → B) (h : ∀ j b, φ (δ' j b) = δ j (φ b)) (μ : Fin n →₀ ℕ) (b : B') :
    finRangeFoldr δ μ (φ b) = φ (finRangeFoldr δ' μ b) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [MaxSynthPendingDepthCodisjointIffTheory.succIdentity_8, MaxSynthPendingDepthCodisjointIffTheory.succIdentity_8,
      ih (fun j => δ j.succ) (fun j => δ' j.succ) (fun j b => h j.succ b)]
    have hc : Function.Semiconj φ (δ' 0) (δ 0) := fun b => h 0 b
    exact ((hc.iterate_right (μ 0)) _).symm

theorem derivationIdentity_61 {n : ℕ} (δ : Fin n → Derivation ℂ B B)
    (hc : ∀ i j b, δ i (δ j b) = δ j (δ i b)) (μ : Fin n →₀ ℕ) (j : Fin n) (b : B) :
    finRangeFoldr δ (μ + Finsupp.single j 1) b = finRangeFoldr δ μ (δ j b) := by
  induction n with
  | zero => exact j.elim0
  | succ n ih =>
    rw [MaxSynthPendingDepthCodisjointIffTheory.succIdentity_8, MaxSynthPendingDepthCodisjointIffTheory.succIdentity_8]
    refine Fin.cases ?_ (fun j => ?_) j
    · have h1 : (μ + Finsupp.single 0 1).tail = μ.tail := by
        ext k
        simp [Finsupp.tail_apply, Finsupp.single_apply, (Fin.succ_ne_zero k).symm]
      have h2 : (μ + Finsupp.single (0 : Fin (n + 1)) 1 : Fin (n + 1) →₀ ℕ) 0 = μ 0 + 1 := by simp
      rw [h1, h2, Function.iterate_succ_apply,
        succSemiconjEq (fun j => δ j.succ) (fun j => δ j.succ) (δ 0) (fun k b => hc 0 k.succ b)]
    · have h1 : (μ + Finsupp.single j.succ 1).tail = μ.tail + Finsupp.single j 1 := by
        ext k
        simp [Finsupp.tail_apply, Finsupp.single_apply, Fin.succ_inj]
      have h2 : (μ + Finsupp.single j.succ 1 : Fin (n + 1) →₀ ℕ) 0 = μ 0 := by
        simp [Finsupp.single_apply, (Fin.succ_ne_zero j).symm]
      rw [h1, h2, ih (fun j => δ j.succ) (fun a b c => hc a.succ b.succ c)]

theorem finsuppEqFactorial {n : ℕ} (μ : Fin n →₀ ℕ) (j : Fin n) :
    (∏ k, (((μ + Finsupp.single j 1 : Fin n →₀ ℕ) k).factorial : ℂ)) =
      ((μ j : ℂ) + 1) * ∏ k, ((μ k).factorial : ℂ) := by
  classical
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),
    ← Finset.mul_prod_erase Finset.univ (fun k => ((μ k).factorial : ℂ)) (Finset.mem_univ j)]
  have hrestImpl : ∏ k ∈ Finset.univ.erase j, (((μ + Finsupp.single j 1 : Fin n →₀ ℕ) k).factorial : ℂ) =
      ∏ k ∈ Finset.univ.erase j, ((μ k).factorial : ℂ) := by
    refine Finset.prod_congr rfl fun k hk => ?_
    have hk' : k ≠ j := Finset.ne_of_mem_erase hk
    simp [Finsupp.single_apply, hk'.symm]
  rw [hrestImpl]
  simp [Nat.factorial_succ]
  ring

theorem mvPowerSeriesIdentity_30 {n : ℕ} (δ : Fin n → Derivation ℂ B B)
    (hc : ∀ i j b, δ i (δ j b) = δ j (δ i b)) (α : B →+* ℂ) (j : Fin n) (b : B) :
    MvPowerSeries.pderiv j (mvPowerSeries_17 δ α b) = mvPowerSeries_17 δ α (δ j b) := by
  ext μ
  rw [MvPowerSeries.coeff_pderiv]
  show mvPowerSeries_17 δ α b (μ + Finsupp.single j 1 : Fin n →₀ ℕ) * ((μ j : ℂ) + 1) = mvPowerSeries_17 δ α (δ j b) μ
  unfold mvPowerSeries_17
  rw [derivationIdentity_61 δ hc, finsuppEqFactorial]
  have h1 : ((μ j : ℂ) + 1) ≠ 0 := Nat.cast_add_one_ne_zero _
  have h2 : (∏ k, ((μ k).factorial : ℂ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun k _ => Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  field_simp

theorem powIdentity_797 {X Y : Type} (f : X → Y) (g : X → X) (g' : Y → Y)
    (h : ∀ x, g' (f x) = f (g x)) (k : ℕ) (x : X) : g'^[k] (f x) = f (g^[k] x) := by
  have hc : Function.Semiconj f g g' := fun x => (h x).symm
  exact ((hc.iterate_right k) x).symm

theorem mvPowerSeriesIdentity_24 {n : ℕ} (δ : Fin n → Derivation ℂ B B) (α : B →+* ℂ) (b : B) :
    MvPowerSeries.constantCoeff (mvPowerSeries_17 δ α b) = α b := by
  rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply]
  show mvPowerSeries_17 δ α b 0 = α b
  unfold mvPowerSeries_17 finRangeFoldr
  simp

theorem valueEqZero_649 {n : ℕ} (δ : Fin n → Derivation ℂ B B) (g : B) (h : ∀ j, δ j g = 0)
    (μ : Fin n →₀ ℕ) : finRangeFoldr δ μ g = g ∨ finRangeFoldr δ μ g = 0 := by
  induction n with
  | zero => left; rfl
  | succ n ih =>
    rw [MaxSynthPendingDepthCodisjointIffTheory.succIdentity_8]
    have hz : ∀ k, (⇑(δ 0))^[k] (0 : B) = 0 := fun k => Function.iterate_fixed (map_zero _) k
    rcases ih (fun j => δ j.succ) (fun j => h j.succ) μ.tail with e | e <;> rw [e]
    · rcases Nat.eq_zero_or_pos (μ 0) with h0 | h0
      · left; rw [h0]; rfl
      · right
        obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero h0.ne'
        rw [hk, Function.iterate_succ_apply, h 0, hz]
    · right; exact hz _

theorem valueEqZero_984 {n : ℕ} (δ : Fin n → Derivation ℂ B B) (α : B →+* ℂ) (g : B)
    (h : ∀ j, δ j g = 0) (hα : α g = 0) : mvPowerSeries_17 δ α g = 0 := by
  ext μ
  show mvPowerSeries_17 δ α g μ = 0
  unfold mvPowerSeries_17
  rcases valueEqZero_649 δ g h μ with e | e <;> rw [e] <;> simp [hα]

theorem revertFinsuppEq {n : ℕ} {X : Type} (δ : Fin n → X → X) (complexInProof_23 frobeniusEquivInProof : X → MvPowerSeries (Fin n) ℂ)
    (h1 : ∀ j b, MvPowerSeries.pderiv j (complexInProof_23 b) = complexInProof_23 (δ j b))
    (h2 : ∀ j b, MvPowerSeries.pderiv j (frobeniusEquivInProof b) = frobeniusEquivInProof (δ j b))
    (h0 : ∀ b, MvPowerSeries.constantCoeff (complexInProof_23 b) = MvPowerSeries.constantCoeff (frobeniusEquivInProof b))
    (b : X) : complexInProof_23 b = frobeniusEquivInProof b := by
  ext μ
  revert b
  refine Finsupp.induction μ ?_ ?_
  · intro b
    rw [MvPowerSeries.coeff_zero_eq_constantCoeff_apply, MvPowerSeries.coeff_zero_eq_constantCoeff_apply, h0]
  · intro a k f _ _ ih
    have key : ∀ t : ℕ, ∀ b, MvPowerSeries.coeff (Finsupp.single a t + f) (complexInProof_23 b) =
        MvPowerSeries.coeff (Finsupp.single a t + f) (frobeniusEquivInProof b) := by
      intro t
      induction t with
      | zero => simpa using ih
      | succ t hSum =>
        intro b
        have e1 := congrArg (MvPowerSeries.coeff (Finsupp.single a t + f)) (h1 a b)
        have e2 := congrArg (MvPowerSeries.coeff (Finsupp.single a t + f)) (h2 a b)
        rw [MvPowerSeries.coeff_pderiv] at e1 e2
        have hs : Finsupp.single a t + f + Finsupp.single a 1 = Finsupp.single a (t + 1) + f := by
          rw [Finsupp.single_add]; abel
        rw [hs] at e1 e2
        have hNeInProof : (((Finsupp.single a t + f : Fin n →₀ ℕ) a : ℕ) : ℂ) + 1 ≠ 0 :=
          Nat.cast_add_one_ne_zero _
        have := e1.trans ((hSum (δ a b)).trans e2.symm)
        exact mul_right_cancel₀ hNeInProof this
    exact key k

end Gen

section Res

variable {k : ℕ}

def mvPowerSeries_35 (f : MvPowerSeries (Fin (k + 1)) ℂ) : MvPowerSeries (Fin k) ℂ :=
  fun μ => MvPowerSeries.coeff (Finsupp.cons 0 μ) f

def residueIffSubmonoidEnd (k : ℕ) : MvPowerSeries (Fin (k + 1)) ℂ →+* MvPowerSeries (Fin k) ℂ where
  toFun f := mvPowerSeries_35 f
  map_one' := by
    ext μ
    show MvPowerSeries.coeff (Finsupp.cons 0 μ) 1 = MvPowerSeries.coeff μ 1
    rw [MvPowerSeries.coeff_one, MvPowerSeries.coeff_one]
    have : (Finsupp.cons 0 μ = 0) ↔ μ = 0 := by
      constructor
      · intro h
        ext i
        have := congrArg (fun s => s i.succ) h
        simpa [Finsupp.cons_succ] using this
      · intro h; rw [h, Finsupp.cons_zero_zero]
    simp only [this]
  map_mul' := by
    intro f g
    ext μ
    show MvPowerSeries.coeff (Finsupp.cons 0 μ) (f * g) = _
    rw [MvPowerSeries.coeff_mul, MvPowerSeries.coeff_mul]
    symm
    refine Finset.sum_nbij' (fun p => (Finsupp.cons 0 p.1, Finsupp.cons 0 p.2))
      (fun q => (q.1.tail, q.2.tail)) ?_ ?_ ?_ ?_ ?_
    · intro p hp
      have hp' : p.1 + p.2 = μ := Finset.HasAntidiagonal.mem_antidiagonal.1 hp
      rw [Finset.HasAntidiagonal.mem_antidiagonal, MaxSynthPendingDepthCodisjointIffTheory.finsuppIdentity_75, hp']
    · intro q hq
      have hq' : q.1 + q.2 = Finsupp.cons 0 μ := Finset.HasAntidiagonal.mem_antidiagonal.1 hq
      rw [Finset.HasAntidiagonal.mem_antidiagonal, ← MaxSynthPendingDepthCodisjointIffTheory.tailIdentity_4, hq',
        Finsupp.tail_cons]
    · intro p _
      simp [Finsupp.tail_cons]
    · intro q hq
      have hq' : q.1 + q.2 = Finsupp.cons 0 μ := Finset.HasAntidiagonal.mem_antidiagonal.1 hq
      have h0 : q.1 0 + q.2 0 = 0 := by
        have := congrArg (fun s => s 0) hq'
        simpa [Finsupp.cons_zero] using this
      have a0 : q.1 0 = 0 := by omega
      have b0Impl : q.2 0 = 0 := by omega
      ext1
      · show Finsupp.cons 0 q.1.tail = q.1
        rw [← a0, Finsupp.cons_tail]
      · show Finsupp.cons 0 q.2.tail = q.2
        rw [← b0Impl, Finsupp.cons_tail]
    · intro p _
      rfl
  map_zero' := by
    ext μ
    rfl
  map_add' := by
    intro f g
    ext μ
    show MvPowerSeries.coeff (Finsupp.cons 0 μ) (f + g) = _
    rw [map_add]
    rfl

theorem mvPowerSeriesIdentity_28 (f : MvPowerSeries (Fin (k + 1)) ℂ) (μ : Fin k →₀ ℕ) :
    MvPowerSeries.coeff μ (residueIffSubmonoidEnd k f) = MvPowerSeries.coeff (Finsupp.cons 0 μ) f := rfl

end Res

end

end IsogenyEstimates.TranscendenceMethod.PderivInvConsZeroZeroTheory

namespace IsogenyEstimates.TranscendenceMethod.PderivInvConsZeroZeroTheory

open IsogenyEstimates.TranscendenceMethod IsogenyEstimates.TranscendenceMethod.Z MvPolynomial

noncomputable section

theorem castAddEqNatAdd (k : Fin 8) : (∃ i : Fin 4, k = Fin.castAdd 4 i) ∨ ∃ i : Fin 4, k = Fin.natAdd 4 i := by
  revert k; decide

theorem mvPolynomialDerivationExtEq {σ : Type} (D1 D2 : Derivation ℂ (MvPolynomial σ ℂ) (MvPolynomial σ ℂ))
    (h : ∀ k, D1 (D2 (X k)) = D2 (D1 (X k))) (p : MvPolynomial σ ℂ) : D1 (D2 p) = D2 (D1 p) := by
  have hz : ⁅D1, D2⁆ = 0 := MvPolynomial.derivation_ext fun k => by
    rw [Derivation.commutator_apply, h k, sub_self]; rfl
  have := congrArg (fun D : Derivation ℂ (MvPolynomial σ ℂ) (MvPolynomial σ ℂ) => D p) hz
  simp only [Derivation.commutator_apply] at this
  exact sub_eq_zero.mp this

theorem mulIdentity_1029 {A : Type} [CommRing A] [Algebra ℂ A] (D : Derivation ℂ A A) (p : A) :
    D (2 * p) = 2 * D p := by
  rw [two_mul, map_add, two_mul]

section DerivationConstFilterParData

variable {l : ℂ} (Λ : PeriodPairMatrixPrimData l)

def derivationInProof_130 (i : Fin 4) : Derivation ℂ MvPolynomialCarrier_6 MvPolynomialCarrier_6 :=
  (2 * mvPolynomialInl_2 i) • MvPolynomial.pderiv (Sum.inl (Fin.castAdd 4 i)) +
    (Polynomial.aeval (mvPolynomialInl i) (Polynomial.derivative (Λ.traceEqZero i))) •
      MvPolynomial.pderiv (Sum.inl (Fin.natAdd 4 i))

def derivationInProof_108 (v : Fin 4 → ℂ) : Derivation ℂ MvPolynomialCarrier_6 MvPolynomialCarrier_6 := ∑ i, v i • derivationInProof_130 Λ i

theorem derivationEqMul_4 (v : Fin 4 → ℂ) (i : Fin 4) : derivationInProof_108 Λ v (mvPolynomialInl i) = v i • (2 * mvPolynomialInl_2 i) := by
  simp only [derivationInProof_108, derivationInProof_130, Fin.sum_univ_four, Derivation.add_apply, Derivation.smul_apply, mvPolynomialInl,
    MvPolynomial.pderiv_X]
  fin_cases i <;> simp [Fin.ext_iff, mvPolynomialInl_2]

theorem derivationEqPolynomial_2 (v : Fin 4 → ℂ) (i : Fin 4) :
    derivationInProof_108 Λ v (mvPolynomialInl_2 i) = v i • Polynomial.aeval (mvPolynomialInl i) (Polynomial.derivative (Λ.traceEqZero i)) := by
  simp only [derivationInProof_108, derivationInProof_130, Fin.sum_univ_four, Derivation.add_apply, Derivation.smul_apply, mvPolynomialInl_2,
    MvPolynomial.pderiv_X]
  fin_cases i <;> simp [Fin.ext_iff, mvPolynomialInl]

theorem derivationEqZero_11 (v : Fin 4 → ℂ) (i : Fin 4) : derivationInProof_108 Λ v (mvPolynomialInr i) = 0 := by
  simp only [derivationInProof_108, derivationInProof_130, Fin.sum_univ_four, Derivation.add_apply, Derivation.smul_apply, mvPolynomialInr,
    MvPolynomial.pderiv_X]
  simp

theorem derivationEqZero_14 (v : Fin 4 → ℂ) (i : Fin 4) : derivationInProof_108 Λ v (rangeInclusionDep i) = 0 := by
  simp only [derivationInProof_108, derivationInProof_130, Fin.sum_univ_four, Derivation.add_apply, Derivation.smul_apply, rangeInclusionDep,
    MvPolynomial.pderiv_X]
  simp

theorem derivationEqMul (v : Fin 4 → ℂ) (i : Fin 4) : derivationInProof_36 Λ v (mvPolynomialInr i) = v i • (2 * rangeInclusionDep i) := by
  simp only [derivationInProof_36, derivationInProof_38, Fin.sum_univ_four, Derivation.add_apply, Derivation.smul_apply, mvPolynomialInr,
    MvPolynomial.pderiv_X]
  fin_cases i <;> simp [Fin.ext_iff, rangeInclusionDep]

theorem derivationEqPolynomial (v : Fin 4 → ℂ) (i : Fin 4) :
    derivationInProof_36 Λ v (rangeInclusionDep i) = v i • Polynomial.aeval (mvPolynomialInr i) (Polynomial.derivative (Λ.traceEqZero i)) := by
  simp only [derivationInProof_36, derivationInProof_38, Fin.sum_univ_four, Derivation.add_apply, Derivation.smul_apply, rangeInclusionDep,
    MvPolynomial.pderiv_X]
  fin_cases i <;> simp [Fin.ext_iff, mvPolynomialInr]

theorem derivationEqZero_12 (v : Fin 4 → ℂ) (i : Fin 4) : derivationInProof_36 Λ v (mvPolynomialInl i) = 0 := by
  simp only [derivationInProof_36, derivationInProof_38, Fin.sum_univ_four, Derivation.add_apply, Derivation.smul_apply, mvPolynomialInl,
    MvPolynomial.pderiv_X]
  simp

theorem derivationEqZero_9 (v : Fin 4 → ℂ) (i : Fin 4) : derivationInProof_36 Λ v (mvPolynomialInl_2 i) = 0 := by
  simp only [derivationInProof_36, derivationInProof_38, Fin.sum_univ_four, Derivation.add_apply, Derivation.smul_apply, mvPolynomialInl_2,
    MvPolynomial.pderiv_X]
  simp

def InlPolynomialCondition (D : Derivation ℂ MvPolynomialCarrier_6 MvPolynomialCarrier_6) (c : Fin 4 ⊕ Fin 4 → ℂ) : Prop :=
  ∀ i, D (mvPolynomialInl i) = c (Sum.inl i) • (2 * mvPolynomialInl_2 i) ∧
    D (mvPolynomialInl_2 i) = c (Sum.inl i) • Polynomial.aeval (mvPolynomialInl i) (Polynomial.derivative (Λ.traceEqZero i)) ∧
    D (mvPolynomialInr i) = c (Sum.inr i) • (2 * rangeInclusionDep i) ∧
    D (rangeInclusionDep i) = c (Sum.inr i) • Polynomial.aeval (mvPolynomialInr i) (Polynomial.derivative (Λ.traceEqZero i))

theorem derivationElim (v : Fin 4 → ℂ) : InlPolynomialCondition Λ (derivationInProof_108 Λ v) (Sum.elim v 0) := fun i =>
  ⟨derivationEqMul_4 Λ v i, derivationEqPolynomial_2 Λ v i, by rw [derivationEqZero_11]; simp, by rw [derivationEqZero_14]; simp⟩

theorem derivationElim_2 (v : Fin 4 → ℂ) : InlPolynomialCondition Λ (derivationInProof_36 Λ v) (Sum.elim 0 v) := fun i =>
  ⟨by rw [derivationEqZero_12]; simp, by rw [derivationEqZero_9]; simp, derivationEqMul Λ v i, derivationEqPolynomial Λ v i⟩

theorem derivationMapSmulEq {D1 D2 : Derivation ℂ MvPolynomialCarrier_6 MvPolynomialCarrier_6} {c1 c2 : Fin 4 ⊕ Fin 4 → ℂ}
    (h1 : InlPolynomialCondition Λ D1 c1) (h2 : InlPolynomialCondition Λ D2 c2) (p : MvPolynomialCarrier_6) : D1 (D2 p) = D2 (D1 p) := by
  refine mvPolynomialDerivationExtEq D1 D2 (fun k => ?_) p
  rcases k with k | k <;> rcases castAddEqNatAdd k with ⟨i, rfl⟩ | ⟨i, rfl⟩
  · show D1 (D2 (mvPolynomialInl i)) = D2 (D1 (mvPolynomialInl i))
    rw [(h2 i).1, (h1 i).1, Derivation.map_smul, Derivation.map_smul, mulIdentity_1029, mulIdentity_1029, (h1 i).2.1, (h2 i).2.1]
    simp only [MvPolynomial.smul_eq_C_mul]; ring
  · show D1 (D2 (mvPolynomialInl_2 i)) = D2 (D1 (mvPolynomialInl_2 i))
    rw [(h2 i).2.1, (h1 i).2.1, Derivation.map_smul, Derivation.map_smul, Derivation.map_aeval, Derivation.map_aeval,
      (h1 i).1, (h2 i).1]
    simp only [MvPolynomial.smul_eq_C_mul]; ring
  · show D1 (D2 (mvPolynomialInr i)) = D2 (D1 (mvPolynomialInr i))
    rw [(h2 i).2.2.1, (h1 i).2.2.1, Derivation.map_smul, Derivation.map_smul, mulIdentity_1029, mulIdentity_1029, (h1 i).2.2.2,
      (h2 i).2.2.2]
    simp only [MvPolynomial.smul_eq_C_mul]; ring
  · show D1 (D2 (rangeInclusionDep i)) = D2 (D1 (rangeInclusionDep i))
    rw [(h2 i).2.2.2, (h1 i).2.2.2, Derivation.map_smul, Derivation.map_smul, Derivation.map_aeval, Derivation.map_aeval,
      (h1 i).2.2.1, (h2 i).2.2.1]
    simp only [MvPolynomial.smul_eq_C_mul]; ring

theorem polynomialEqZero_33 {D : Derivation ℂ MvPolynomialCarrier_6 MvPolynomialCarrier_6} {c : Fin 4 ⊕ Fin 4 → ℂ} (h : InlPolynomialCondition Λ D c)
    (i : Fin 4) : D (mvPolynomialInl_2 i ^ 2 - Polynomial.aeval (mvPolynomialInl i) (Λ.traceEqZero i)) = 0 := by
  rw [map_sub, Derivation.leibniz_pow, Derivation.map_aeval, (h i).1, (h i).2.1]
  simp only [MvPolynomial.smul_eq_C_mul, nsmul_eq_mul, smul_eq_mul]; ring

theorem polynomialEqZero_24 {D : Derivation ℂ MvPolynomialCarrier_6 MvPolynomialCarrier_6} {c : Fin 4 ⊕ Fin 4 → ℂ} (h : InlPolynomialCondition Λ D c)
    (i : Fin 4) : D (rangeInclusionDep i ^ 2 - Polynomial.aeval (mvPolynomialInr i) (Λ.traceEqZero i)) = 0 := by
  rw [map_sub, Derivation.leibniz_pow, Derivation.map_aeval, (h i).2.2.1, (h i).2.2.2]
  simp only [MvPolynomial.smul_eq_C_mul, nsmul_eq_mul, smul_eq_mul]; ring

theorem mulIdentityDerivationEq (v w : Fin 4 → ℂ) (p : addSubmonoidInProof) : Λ.natDegreeBound v (Λ.natDegreeBound w p) = Λ.natDegreeBound w (Λ.natDegreeBound v p) := by
  refine mvPolynomialDerivationExtEq _ _ (fun k => ?_) p
  rcases castAddEqNatAdd k with ⟨i, rfl⟩ | ⟨i, rfl⟩
  · show Λ.natDegreeBound v (Λ.natDegreeBound w (nodeInProof i)) = Λ.natDegreeBound w (Λ.natDegreeBound v (nodeInProof i))
    rw [DerivWeierstrassPSqDerivTheory.mulIdentity_247, DerivWeierstrassPSqDerivTheory.mulIdentity_247, Derivation.map_smul, Derivation.map_smul, mulIdentity_1029, mulIdentity_1029,
      DerivWeierstrassPSqDerivTheory.polynomialIdentity_39, DerivWeierstrassPSqDerivTheory.polynomialIdentity_39]
    simp only [MvPolynomial.smul_eq_C_mul]; ring
  · show Λ.natDegreeBound v (Λ.natDegreeBound w (eisensteinSeriesUpperHalfPlane i)) = Λ.natDegreeBound w (Λ.natDegreeBound v (eisensteinSeriesUpperHalfPlane i))
    rw [DerivWeierstrassPSqDerivTheory.polynomialIdentity_39, DerivWeierstrassPSqDerivTheory.polynomialIdentity_39, Derivation.map_smul, Derivation.map_smul, Derivation.map_aeval,
      Derivation.map_aeval, DerivWeierstrassPSqDerivTheory.mulIdentity_247, DerivWeierstrassPSqDerivTheory.mulIdentity_247]
    simp only [MvPolynomial.smul_eq_C_mul]; ring

theorem polynomialEqZero_7 (v : Fin 4 → ℂ) (i : Fin 4) :
    Λ.natDegreeBound v (eisensteinSeriesUpperHalfPlane i ^ 2 - Polynomial.aeval (nodeInProof i) (Λ.traceEqZero i)) = 0 := by
  rw [map_sub, Derivation.leibniz_pow, Derivation.map_aeval, DerivWeierstrassPSqDerivTheory.mulIdentity_247, DerivWeierstrassPSqDerivTheory.polynomialIdentity_39]
  simp only [MvPolynomial.smul_eq_C_mul, nsmul_eq_mul, smul_eq_mul]; ring

theorem specIdentity_25 (Q : Fin 8 → ℂ) (i : Fin 4) : spec Q (mvPolynomialInl i) = nodeInProof i := by simp [spec, mvPolynomialInl, nodeInProof]
theorem specIdentity_37 (Q : Fin 8 → ℂ) (i : Fin 4) : spec Q (mvPolynomialInl_2 i) = eisensteinSeriesUpperHalfPlane i := by simp [spec, mvPolynomialInl_2, eisensteinSeriesUpperHalfPlane]
theorem specEqCastAdd (Q : Fin 8 → ℂ) (i : Fin 4) : spec Q (mvPolynomialInr i) = C (Q (Fin.castAdd 4 i)) := by
  simp [spec, mvPolynomialInr]
theorem specEqNatAdd (Q : Fin 8 → ℂ) (i : Fin 4) : spec Q (rangeInclusionDep i) = C (Q (Fin.natAdd 4 i)) := by
  simp [spec, rangeInclusionDep]

theorem specIdentity_50 (Q : Fin 8 → ℂ) (v : Fin 4 → ℂ) (k : Fin 8 ⊕ Fin 8) :
    spec Q (derivationInProof_108 Λ v (X k)) = Λ.natDegreeBound v (spec Q (X k)) := by
  rcases k with k | k <;> rcases castAddEqNatAdd k with ⟨i, rfl⟩ | ⟨i, rfl⟩
  · show spec Q (derivationInProof_108 Λ v (mvPolynomialInl i)) = Λ.natDegreeBound v (spec Q (mvPolynomialInl i))
    rw [derivationEqMul_4, specIdentity_25, DerivWeierstrassPSqDerivTheory.mulIdentity_247, map_smul, map_mul, specIdentity_37, map_ofNat]
  · show spec Q (derivationInProof_108 Λ v (mvPolynomialInl_2 i)) = Λ.natDegreeBound v (spec Q (mvPolynomialInl_2 i))
    rw [derivationEqPolynomial_2, specIdentity_37, DerivWeierstrassPSqDerivTheory.polynomialIdentity_39, map_smul, ← Polynomial.aeval_algHom_apply, specIdentity_25]
  · show spec Q (derivationInProof_108 Λ v (mvPolynomialInr i)) = Λ.natDegreeBound v (spec Q (mvPolynomialInr i))
    rw [derivationEqZero_11, specEqCastAdd, map_zero, MvPolynomial.derivation_C]
  · show spec Q (derivationInProof_108 Λ v (rangeInclusionDep i)) = Λ.natDegreeBound v (spec Q (rangeInclusionDep i))
    rw [derivationEqZero_14, specEqNatAdd, map_zero, MvPolynomial.derivation_C]

theorem specIdentity_41 (Q : Fin 8 → ℂ) (v : Fin 4 → ℂ) (h : MvPolynomialCarrier_6) :
    spec Q (derivationInProof_108 Λ v h) = Λ.natDegreeBound v (spec Q h) := by
  induction h using MvPolynomial.induction_on with
  | C a =>
    rw [MvPolynomial.derivation_C, map_zero, MvPolynomial.algHom_C, Derivation.map_algebraMap]
  | add p q hp hq =>
    rw [map_add, map_add, hp, hq, map_add, map_add]
  | mul_X p k hp =>
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul, specIdentity_50, hp,
      map_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul]

def mvPolynomialAeval_62 (P Q : Fin 8 → ℂ) : MvPolynomialCarrier_6 →ₐ[ℂ] ℂ := MvPolynomial.aeval (Sum.elim P Q)

theorem mvPolynomialIdentity_401 (P Q : Fin 8 → ℂ) (h : MvPolynomialCarrier_6) :
    MvPolynomial.aeval P (spec Q h) = mvPolynomialAeval_62 P Q h := by
  have e : (MvPolynomial.aeval P).comp (spec Q) = mvPolynomialAeval_62 P Q := by
    apply MvPolynomial.algHom_ext
    intro k
    rcases k with k | k <;> simp [spec, mvPolynomialAeval_62]
  exact DFunLike.congr_fun e h

theorem polynomialEqAlgebraMap_15 {A : Type} [CommRing A] [Algebra ℂ A] (i : Fin 4) (t : A) :
    Polynomial.aeval t (Λ.traceEqZero i) = (t + algebraMap ℂ A (arrIdentity l / 3)) ^ 3 -
      algebraMap ℂ A ((Λ.detEqFromCols i).g₂ / 4) * (t + algebraMap ℂ A (arrIdentity l / 3)) -
        algebraMap ℂ A ((Λ.detEqFromCols i).g₃ / 4) := by
  simp [PeriodPairMatrixPrimData.traceEqZero, lIdentity]

theorem polynomialEqAlgebraMap_13 {A : Type} [CommRing A] [Algebra ℂ A] (i : Fin 4) (t : A) :
    Polynomial.aeval t (Polynomial.derivative (Λ.traceEqZero i)) =
      3 * (t + algebraMap ℂ A (arrIdentity l / 3)) ^ 2 - algebraMap ℂ A ((Λ.detEqFromCols i).g₂ / 4) := by
  simp only [PeriodPairMatrixPrimData.traceEqZero, lIdentity, Polynomial.derivative_sub, Polynomial.derivative_pow,
    Polynomial.derivative_add, Polynomial.derivative_X, Polynomial.derivative_C,
    Polynomial.derivative_mul, map_sub, map_mul, map_add, map_pow, Polynomial.aeval_X,
    Polynomial.aeval_C, map_natCast, Nat.cast_ofNat, Nat.reduceSub, zero_mul, mul_zero, add_zero,
    sub_zero, mul_one, zero_add, map_ofNat]

def ddImpl (i : Fin 4) : MvPolynomialCarrier_6 := mvPolynomialInl i - mvPolynomialInr i

def mvPowerSeries_37 (l : ℂ) (i : Fin 4) : MvPolynomialCarrier_6 :=
  -(mvPolynomialInl_2 i * ddImpl i ^ 3 + (mvPolynomialInl_2 i - rangeInclusionDep i) * (mvPolynomialArrIdentity l i - mvPolynomialInl i * ddImpl i ^ 2))

theorem arrIdentityIdentity_7 : (C (arrIdentity l) : MvPolynomialCarrier_6) = 3 * C (arrIdentity l / 3) := by
  rw [← map_ofNat (C : ℂ →+* MvPolynomialCarrier_6) 3, ← map_mul]
  congr 1
  ring

theorem inlIdentity_91 {D : Derivation ℂ MvPolynomialCarrier_6 MvPolynomialCarrier_6} {c : Fin 4 ⊕ Fin 4 → ℂ} (h : InlPolynomialCondition Λ D c) (i : Fin 4) :
    ddImpl i * D (mvPolynomialArrIdentity l i) - 2 * mvPolynomialArrIdentity l i * D (ddImpl i) -
        2 * C (c (Sum.inl i) + c (Sum.inr i)) * mvPowerSeries_37 l i =
      (2 * (C (c (Sum.inl i)) - C (c (Sum.inr i))) * (rangeInclusionDep i - mvPolynomialInl_2 i)) *
          (mvPolynomialInl_2 i ^ 2 - Polynomial.aeval (mvPolynomialInl i) (Λ.traceEqZero i)) -
        (2 * (C (c (Sum.inl i)) - C (c (Sum.inr i))) * (rangeInclusionDep i - mvPolynomialInl_2 i)) *
          (rangeInclusionDep i ^ 2 - Polynomial.aeval (mvPolynomialInr i) (Λ.traceEqZero i)) := by
  simp only [mvPolynomialArrIdentity, ddImpl, mvPowerSeries_37, map_sub, map_add, map_neg, Derivation.leibniz, Derivation.leibniz_pow,
    MvPolynomial.derivation_C, smul_eq_mul, nsmul_eq_mul, (h i).1, (h i).2.1, (h i).2.2.1,
    (h i).2.2.2, MvPolynomial.smul_eq_C_mul, Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_zero,
    zero_mul, add_zero, zero_add]
  simp only [polynomialEqAlgebraMap_15, polynomialEqAlgebraMap_13, MvPolynomial.algebraMap_eq, arrIdentityIdentity_7, map_add]
  ring

theorem inlIdentity_125 {D : Derivation ℂ MvPolynomialCarrier_6 MvPolynomialCarrier_6} {c : Fin 4 ⊕ Fin 4 → ℂ} (h : InlPolynomialCondition Λ D c) (i : Fin 4) :
    ddImpl i * D (mvPowerSeries_37 l i) - 3 * mvPowerSeries_37 l i * D (ddImpl i) -
        C (c (Sum.inl i) + c (Sum.inr i)) *
          (3 * (mvPolynomialArrIdentity l i + C (arrIdentity l / 3) * ddImpl i ^ 2) ^ 2 - C ((Λ.detEqFromCols i).g₂ / 4) * ddImpl i ^ 4) =
      ((-3) * (C ((Λ.detEqFromCols i).g₃ / 4)) * (C (c (Sum.inl i))) + (-3) * (C (c (Sum.inr i))) * (C (arrIdentity l / 3))^3 + (-3) * (C (c (Sum.inr i))) * (mvPolynomialInr i)^3 + (-3) * (C (c (Sum.inr i))) * (mvPolynomialInl_2 i)^2 + (3) * (C ((Λ.detEqFromCols i).g₃ / 4)) * (C (c (Sum.inr i))) + (3) * (C (c (Sum.inr i))) * (mvPolynomialInl i)^3 + (3) * (C (c (Sum.inl i))) * (C (arrIdentity l / 3))^3 + (3) * (C (c (Sum.inl i))) * (mvPolynomialInl_2 i)^2 + (-9) * (C (c (Sum.inr i))) * (mvPolynomialInr i) * (C (arrIdentity l / 3))^2 + (-6) * (C (c (Sum.inr i))) * (C (arrIdentity l / 3)) * (mvPolynomialInr i)^2 + (-6) * (C (c (Sum.inr i))) * (mvPolynomialInr i) * (mvPolynomialInl i)^2 + (-6) * (C (c (Sum.inl i))) * (rangeInclusionDep i) * (mvPolynomialInl_2 i) + (-3) * (C ((Λ.detEqFromCols i).g₂ / 4)) * (C (c (Sum.inl i))) * (C (arrIdentity l / 3)) + (-3) * (C ((Λ.detEqFromCols i).g₂ / 4)) * (C (c (Sum.inl i))) * (mvPolynomialInr i) + (-3) * (C (c (Sum.inl i))) * (C (arrIdentity l / 3)) * (mvPolynomialInl i)^2 + (-3) * (C (c (Sum.inl i))) * (mvPolynomialInr i) * (mvPolynomialInl i)^2 + (3) * (C ((Λ.detEqFromCols i).g₂ / 4)) * (C (c (Sum.inr i))) * (C (arrIdentity l / 3)) + (3) * (C ((Λ.detEqFromCols i).g₂ / 4)) * (C (c (Sum.inr i))) * (mvPolynomialInr i) + (3) * (C (c (Sum.inr i))) * (C (arrIdentity l / 3)) * (mvPolynomialInl i)^2 + (3) * (C (c (Sum.inr i))) * (mvPolynomialInl i) * (mvPolynomialInr i)^2 + (6) * (C (c (Sum.inr i))) * (rangeInclusionDep i) * (mvPolynomialInl_2 i) + (6) * (C (c (Sum.inl i))) * (C (arrIdentity l / 3)) * (mvPolynomialInr i)^2 + (6) * (C (c (Sum.inl i))) * (mvPolynomialInl i) * (mvPolynomialInr i)^2 + (9) * (C (c (Sum.inl i))) * (mvPolynomialInr i) * (C (arrIdentity l / 3))^2 + (-6) * (C (c (Sum.inr i))) * (C (arrIdentity l / 3)) * (mvPolynomialInr i) * (mvPolynomialInl i) + (6) * (C (c (Sum.inl i))) * (C (arrIdentity l / 3)) * (mvPolynomialInr i) * (mvPolynomialInl i)) * (mvPolynomialInl_2 i ^ 2 - Polynomial.aeval (mvPolynomialInl i) (Λ.traceEqZero i)) +
        ((-3) * (C ((Λ.detEqFromCols i).g₃ / 4)) * (C (c (Sum.inr i))) + (-3) * (C (c (Sum.inl i))) * (C (arrIdentity l / 3))^3 + (-3) * (C (c (Sum.inl i))) * (mvPolynomialInl i)^3 + (-3) * (C (c (Sum.inl i))) * (rangeInclusionDep i)^2 + (3) * (C ((Λ.detEqFromCols i).g₃ / 4)) * (C (c (Sum.inl i))) + (3) * (C (c (Sum.inr i))) * (C (arrIdentity l / 3))^3 + (3) * (C (c (Sum.inr i))) * (rangeInclusionDep i)^2 + (3) * (C (c (Sum.inl i))) * (mvPolynomialInr i)^3 + (-9) * (C (c (Sum.inl i))) * (mvPolynomialInl i) * (C (arrIdentity l / 3))^2 + (-6) * (C (c (Sum.inr i))) * (rangeInclusionDep i) * (mvPolynomialInl_2 i) + (-6) * (C (c (Sum.inl i))) * (C (arrIdentity l / 3)) * (mvPolynomialInl i)^2 + (-6) * (C (c (Sum.inl i))) * (mvPolynomialInl i) * (mvPolynomialInr i)^2 + (-3) * (C ((Λ.detEqFromCols i).g₂ / 4)) * (C (c (Sum.inr i))) * (C (arrIdentity l / 3)) + (-3) * (C ((Λ.detEqFromCols i).g₂ / 4)) * (C (c (Sum.inr i))) * (mvPolynomialInl i) + (-3) * (C (c (Sum.inr i))) * (C (arrIdentity l / 3)) * (mvPolynomialInr i)^2 + (-3) * (C (c (Sum.inr i))) * (mvPolynomialInl i) * (mvPolynomialInr i)^2 + (3) * (C ((Λ.detEqFromCols i).g₂ / 4)) * (C (c (Sum.inl i))) * (C (arrIdentity l / 3)) + (3) * (C ((Λ.detEqFromCols i).g₂ / 4)) * (C (c (Sum.inl i))) * (mvPolynomialInl i) + (3) * (C (c (Sum.inl i))) * (C (arrIdentity l / 3)) * (mvPolynomialInr i)^2 + (3) * (C (c (Sum.inl i))) * (mvPolynomialInr i) * (mvPolynomialInl i)^2 + (6) * (C (c (Sum.inr i))) * (C (arrIdentity l / 3)) * (mvPolynomialInl i)^2 + (6) * (C (c (Sum.inr i))) * (mvPolynomialInr i) * (mvPolynomialInl i)^2 + (6) * (C (c (Sum.inl i))) * (rangeInclusionDep i) * (mvPolynomialInl_2 i) + (9) * (C (c (Sum.inr i))) * (mvPolynomialInl i) * (C (arrIdentity l / 3))^2 + (-6) * (C (c (Sum.inl i))) * (C (arrIdentity l / 3)) * (mvPolynomialInr i) * (mvPolynomialInl i) + (6) * (C (c (Sum.inr i))) * (C (arrIdentity l / 3)) * (mvPolynomialInr i) * (mvPolynomialInl i)) * (rangeInclusionDep i ^ 2 - Polynomial.aeval (mvPolynomialInr i) (Λ.traceEqZero i)) := by
  simp only [mvPolynomialArrIdentity, ddImpl, mvPowerSeries_37, map_sub, map_add, map_neg, Derivation.leibniz, Derivation.leibniz_pow,
    MvPolynomial.derivation_C, smul_eq_mul, nsmul_eq_mul, (h i).1, (h i).2.1, (h i).2.2.1,
    (h i).2.2.2, MvPolynomial.smul_eq_C_mul, Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_zero,
    zero_mul, add_zero, zero_add]
  simp only [polynomialEqAlgebraMap_15, polynomialEqAlgebraMap_13, MvPolynomial.algebraMap_eq, arrIdentityIdentity_7, map_add]
  ring

end DerivationConstFilterParData

theorem addEqPow_25 (L : PeriodPair) (c a b : ℂ) (ha : a ∉ L.lattice) (hb : b ∉ L.lattice)
    (hab : a + b ∉ L.lattice) (hNeInProof : U.periodPairWeierstrassP_2 L c a ≠ U.periodPairWeierstrassP_2 L c b) :
    U.periodPairWeierstrassP_2 L c (a + b) = ((U.periodPairDerivWeierstrassP L a - U.periodPairDerivWeierstrassP L b) / (U.periodPairWeierstrassP_2 L c a - U.periodPairWeierstrassP_2 L c b)) ^ 2 - c -
        U.periodPairWeierstrassP_2 L c a - U.periodPairWeierstrassP_2 L c b ∧
      U.periodPairDerivWeierstrassP L (a + b) = -((U.periodPairDerivWeierstrassP L a - U.periodPairDerivWeierstrassP L b) / (U.periodPairWeierstrassP_2 L c a - U.periodPairWeierstrassP_2 L c b) *
        (U.periodPairWeierstrassP_2 L c (a + b) - U.periodPairWeierstrassP_2 L c a) + U.periodPairDerivWeierstrassP L a) := by
  have key := (analyticAtMemSingleton L c).1 a b
  rw [TidLePureIffTheory.arrIdentityIdentity_2 L c ha, TidLePureIffTheory.arrIdentityIdentity_2 L c hb, TidLePureIffTheory.arrIdentityIdentity_2 L c hab,
    WeierstrassCurve.Affine.Point.add_of_X_ne hNeInProof] at key
  simp only [WeierstrassCurve.Affine.Point.some.injEq] at key
  obtain ⟨k1Impl, k2Impl⟩ := key
  rw [WeierstrassCurve.Affine.slope_of_X_ne hNeInProof] at k1Impl k2Impl
  have k1' : U.periodPairWeierstrassP_2 L c (a + b) = ((U.periodPairDerivWeierstrassP L a - U.periodPairDerivWeierstrassP L b) / (U.periodPairWeierstrassP_2 L c a - U.periodPairWeierstrassP_2 L c b)) ^ 2 - c -
      U.periodPairWeierstrassP_2 L c a - U.periodPairWeierstrassP_2 L c b := by
    rw [k1Impl]; simp only [WeierstrassCurve.Affine.addX, U.weierstrassCurve_5]; ring
  refine ⟨k1', ?_⟩
  rw [k2Impl, WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negAddY, ← k1Impl,
    WeierstrassCurve.Affine.negY]
  simp only [U.weierstrassCurve_5]; ring

section MvPolynomialAevalCondition

variable {l : ℂ} (Λ : PeriodPairMatrixPrimData l)

theorem addIdentity_8 (i : Fin 4) (a b : ℂ) (ha : a ∉ (Λ.detEqFromCols i).lattice) (hb : b ∉ (Λ.detEqFromCols i).lattice)
    (hab : a + b ∉ (Λ.detEqFromCols i).lattice) (hNeInProof : Λ.inlEqValueNonpos i a ≠ Λ.inlEqValueNonpos i b) :
    Λ.inlEqValueNonpos i (a + b) = ((Λ.derivWeierstrassPInProof i a - Λ.derivWeierstrassPInProof i b) ^ 2 - (arrIdentity l + Λ.inlEqValueNonpos i a + Λ.inlEqValueNonpos i b) *
        (Λ.inlEqValueNonpos i a - Λ.inlEqValueNonpos i b) ^ 2) * ((Λ.inlEqValueNonpos i a - Λ.inlEqValueNonpos i b)⁻¹) ^ 2 ∧
      Λ.derivWeierstrassPInProof i (a + b) = -(Λ.derivWeierstrassPInProof i a * (Λ.inlEqValueNonpos i a - Λ.inlEqValueNonpos i b) ^ 3 + (Λ.derivWeierstrassPInProof i a - Λ.derivWeierstrassPInProof i b) *
        (((Λ.derivWeierstrassPInProof i a - Λ.derivWeierstrassPInProof i b) ^ 2 - (arrIdentity l + Λ.inlEqValueNonpos i a + Λ.inlEqValueNonpos i b) * (Λ.inlEqValueNonpos i a - Λ.inlEqValueNonpos i b) ^ 2) -
          Λ.inlEqValueNonpos i a * (Λ.inlEqValueNonpos i a - Λ.inlEqValueNonpos i b) ^ 2)) * ((Λ.inlEqValueNonpos i a - Λ.inlEqValueNonpos i b)⁻¹) ^ 3 := by
  obtain ⟨h1, h2⟩ := addEqPow_25 (Λ.detEqFromCols i) (arrIdentity l) a b ha hb hab hNeInProof
  have hd : Λ.inlEqValueNonpos i a - Λ.inlEqValueNonpos i b ≠ 0 := sub_ne_zero.mpr hNeInProof
  have e1 : Λ.inlEqValueNonpos i (a + b) = ((Λ.derivWeierstrassPInProof i a - Λ.derivWeierstrassPInProof i b) / (Λ.inlEqValueNonpos i a - Λ.inlEqValueNonpos i b)) ^ 2 - arrIdentity l -
      Λ.inlEqValueNonpos i a - Λ.inlEqValueNonpos i b := h1
  have e2 : Λ.derivWeierstrassPInProof i (a + b) = -((Λ.derivWeierstrassPInProof i a - Λ.derivWeierstrassPInProof i b) / (Λ.inlEqValueNonpos i a - Λ.inlEqValueNonpos i b) *
      (Λ.inlEqValueNonpos i (a + b) - Λ.inlEqValueNonpos i a) + Λ.derivWeierstrassPInProof i a) := h2
  refine ⟨?_, ?_⟩
  · rw [e1]; field_simp; ring
  · rw [e2, e1]; field_simp; ring

theorem powEqPolynomial_3 (i : Fin 4) (w : ℂ) (hw : w ∉ (Λ.detEqFromCols i).lattice) :
    Λ.derivWeierstrassPInProof i w ^ 2 = Polynomial.eval (Λ.inlEqValueNonpos i w) (Λ.traceEqZero i) :=
  (DerivWeierstrassPSqDerivTheory.evalEqPeriodPair _ _ _ hw).symm

end MvPolynomialAevalCondition

end

end IsogenyEstimates.TranscendenceMethod.PderivInvConsZeroZeroTheory

namespace IsogenyEstimates.TranscendenceMethod.PderivInvConsZeroZeroTheory

open IsogenyEstimates.TranscendenceMethod IsogenyEstimates.TranscendenceMethod.Z MvPolynomial

noncomputable section

def mvPowerSeries_38 (l : ℂ) (J : Finset (Fin 4)) {n : ℕ} (Ω : MvPolynomialCarrier_6 →+* MvPowerSeries (Fin n) ℂ) :
    Fin 8 → MvPowerSeries (Fin n) ℂ := fun k =>
  Fin.addCases (motive := fun _ => MvPowerSeries (Fin n) ℂ)
    (fun i => if i ∈ J then Ω (mvPolynomialArrIdentity l i) * (Ω (ddImpl i))⁻¹ ^ 2 else Ω (mvPolynomialInr i))
    (fun i => if i ∈ J then Ω (mvPowerSeries_37 l i) * (Ω (ddImpl i))⁻¹ ^ 3 else Ω (rangeInclusionDep i)) k

def addSubmonoidMvPowerSeries_2 (l : ℂ) (J : Finset (Fin 4)) {n : ℕ} (Ω : MvPolynomialCarrier_6 →+* MvPowerSeries (Fin n) ℂ) :
    addSubmonoidInProof →ₐ[ℂ] MvPowerSeries (Fin n) ℂ :=
  MvPolynomial.aeval (mvPowerSeries_38 l J Ω)

section matrixPowerSeries

variable {l : ℂ} (Λ : PeriodPairMatrixPrimData l) {n : ℕ} (J : Finset (Fin 4))

def idealInProof_17 : Ideal MvPolynomialCarrier_6 :=
  Ideal.span {p | (∃ i ∈ J, p = mvPolynomialInl_2 i ^ 2 - Polynomial.aeval (mvPolynomialInl i) (Λ.traceEqZero i)) ∨
    ∃ i, p = rangeInclusionDep i ^ 2 - Polynomial.aeval (mvPolynomialInr i) (Λ.traceEqZero i)}

theorem polynomialMemIdeal_2 {i : Fin 4} (hi : i ∈ J) : mvPolynomialInl_2 i ^ 2 - Polynomial.aeval (mvPolynomialInl i) (Λ.traceEqZero i) ∈ idealInProof_17 Λ J :=
  Ideal.subset_span (Or.inl ⟨i, hi, rfl⟩)

theorem polynomialMemIdeal (i : Fin 4) : rangeInclusionDep i ^ 2 - Polynomial.aeval (mvPolynomialInr i) (Λ.traceEqZero i) ∈ idealInProof_17 Λ J :=
  Ideal.subset_span (Or.inr ⟨i, rfl⟩)


theorem powIdentity_556 (Ω : MvPolynomialCarrier_6 →+* MvPowerSeries (Fin n) ℂ) (i : Fin 4) :
    addSubmonoidMvPowerSeries_2 l J Ω (nodeInProof i) = if i ∈ J then Ω (mvPolynomialArrIdentity l i) * (Ω (ddImpl i))⁻¹ ^ 2 else Ω (mvPolynomialInr i) := by
  unfold addSubmonoidMvPowerSeries_2 nodeInProof
  rw [MvPolynomial.aeval_X]
  simp only [mvPowerSeries_38, Fin.addCases_left]

theorem powIdentity_704 (Ω : MvPolynomialCarrier_6 →+* MvPowerSeries (Fin n) ℂ) (i : Fin 4) :
    addSubmonoidMvPowerSeries_2 l J Ω (eisensteinSeriesUpperHalfPlane i) = if i ∈ J then Ω (mvPowerSeries_37 l i) * (Ω (ddImpl i))⁻¹ ^ 3 else Ω (rangeInclusionDep i) := by
  unfold addSubmonoidMvPowerSeries_2 eisensteinSeriesUpperHalfPlane
  rw [MvPolynomial.aeval_X]
  simp only [mvPowerSeries_38, Fin.addCases_right]

theorem mvPowerSeriesEqVec (Ω : MvPolynomialCarrier_6 →+* MvPowerSeries (Fin n) ℂ)
    (derivationInProof_10 : Fin n → Derivation ℂ MvPolynomialCarrier_6 MvPolynomialCarrier_6) (c : Fin n → Fin 4 ⊕ Fin 4 → ℂ)
    (vec : Fin n → Fin 4 → ℂ) (hCD : ∀ j, InlPolynomialCondition Λ (derivationInProof_10 j) (c j))
    (periodPair : ∀ j i, vec j i = c j (Sum.inl i) + c j (Sum.inr i))
    (hoff : ∀ j, ∀ i ∉ J, c j (Sum.inl i) = 0)
    (mvPowerSeriesPderiv : ∀ j H, MvPowerSeries.pderiv j (Ω H) = Ω (derivationInProof_10 j H))
    (mvPowerSeries_54 : ∀ a, Ω (C a) = algebraMap ℂ _ a) (hkill : ∀ p ∈ idealInProof_17 Λ J, Ω p = 0)
    (hu : ∀ i ∈ J, MvPowerSeries.constantCoeff (Ω (ddImpl i)) ≠ 0) (j : Fin n) (b : addSubmonoidInProof) :
    MvPowerSeries.pderiv j (addSubmonoidMvPowerSeries_2 l J Ω b) = addSubmonoidMvPowerSeries_2 l J Ω (Λ.natDegreeBound (vec j) b) := by
  have gen : ∀ k, MvPowerSeries.pderiv j (addSubmonoidMvPowerSeries_2 l J Ω (X k)) =
      addSubmonoidMvPowerSeries_2 l J Ω (Λ.natDegreeBound (vec j) (X k)) := by
    intro k
    rcases castAddEqNatAdd k with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · have hk : (X (Fin.castAdd 4 i) : addSubmonoidInProof) = nodeInProof i := rfl
      rw [hk, DerivWeierstrassPSqDerivTheory.mulIdentity_247, map_smul, map_mul, map_ofNat, powIdentity_556, powIdentity_704]
      by_cases hi : i ∈ J
      · rw [if_pos hi, if_pos hi]
        have hinv : Ω (ddImpl i) * (Ω (ddImpl i))⁻¹ = 1 := MvPowerSeries.mul_inv_cancel _ (hu i hi)
        have mem : ddImpl i * derivationInProof_10 j (mvPolynomialArrIdentity l i) - 2 * mvPolynomialArrIdentity l i * derivationInProof_10 j (ddImpl i) -
            2 * C (c j (Sum.inl i) + c j (Sum.inr i)) * mvPowerSeries_37 l i ∈ idealInProof_17 Λ J := by
          rw [inlIdentity_91 Λ (hCD j) i]
          exact Ideal.sub_mem _ (Ideal.mul_mem_left _ _ (polynomialMemIdeal_2 Λ J hi))
            (Ideal.mul_mem_left _ _ (polynomialMemIdeal Λ J i))
        have key := hkill _ mem
        simp only [map_sub, map_mul, map_ofNat, mvPowerSeries_54] at key
        rw [Derivation.leibniz, Derivation.leibniz_pow, MvPowerSeries.pderiv_inv', mvPowerSeriesPderiv, mvPowerSeriesPderiv,
          periodPair j i]
        simp only [smul_eq_mul, nsmul_eq_mul, Algebra.smul_def, Nat.cast_ofNat, Nat.reduceSub,
          pow_one] at key ⊢
        linear_combination ((Ω (ddImpl i))⁻¹ ^ 3) * key +
          (-(Ω (derivationInProof_10 j (mvPolynomialArrIdentity l i))) * (Ω (ddImpl i))⁻¹ ^ 2) * hinv
      · rw [if_neg hi, if_neg hi, mvPowerSeriesPderiv, (hCD j i).2.2.1, periodPair, hoff j i hi, zero_add,
          MvPolynomial.smul_eq_C_mul, map_mul, mvPowerSeries_54, map_mul, map_ofNat, Algebra.smul_def]
    · have hk : (X (Fin.natAdd 4 i) : addSubmonoidInProof) = eisensteinSeriesUpperHalfPlane i := rfl
      rw [hk, DerivWeierstrassPSqDerivTheory.polynomialIdentity_39, map_smul, ← Polynomial.aeval_algHom_apply, powIdentity_556, powIdentity_704]
      by_cases hi : i ∈ J
      · rw [if_pos hi, if_pos hi, polynomialEqAlgebraMap_13]
        have hinv : Ω (ddImpl i) * (Ω (ddImpl i))⁻¹ = 1 := MvPowerSeries.mul_inv_cancel _ (hu i hi)
        have mem : ddImpl i * derivationInProof_10 j (mvPowerSeries_37 l i) - 3 * mvPowerSeries_37 l i * derivationInProof_10 j (ddImpl i) -
            C (c j (Sum.inl i) + c j (Sum.inr i)) *
              (3 * (mvPolynomialArrIdentity l i + C (arrIdentity l / 3) * ddImpl i ^ 2) ^ 2 - C ((Λ.detEqFromCols i).g₂ / 4) * ddImpl i ^ 4) ∈
              idealInProof_17 Λ J := by
          rw [inlIdentity_125 Λ (hCD j) i]
          exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ (polynomialMemIdeal_2 Λ J hi))
            (Ideal.mul_mem_left _ _ (polynomialMemIdeal Λ J i))
        have key := hkill _ mem
        simp only [map_sub, map_mul, map_ofNat, map_add, map_pow, mvPowerSeries_54] at key
        rw [Derivation.leibniz, Derivation.leibniz_pow, MvPowerSeries.pderiv_inv', mvPowerSeriesPderiv, mvPowerSeriesPderiv,
          periodPair j i]
        simp only [smul_eq_mul, nsmul_eq_mul, Algebra.smul_def, Nat.cast_ofNat, Nat.reduceSub,
          map_add] at key ⊢
        linear_combination ((Ω (ddImpl i))⁻¹ ^ 4) * key +
          (-(algebraMap ℂ _ ((Λ.detEqFromCols i).g₂ / 4)) * (algebraMap ℂ _ (c j (Sum.inl i)) +
              algebraMap ℂ _ (c j (Sum.inr i))) *
            ((Ω (ddImpl i)) ^ 3 * (Ω (ddImpl i))⁻¹ ^ 3 + (Ω (ddImpl i)) ^ 2 * (Ω (ddImpl i))⁻¹ ^ 2 +
              Ω (ddImpl i) * (Ω (ddImpl i))⁻¹ + 1) +
            3 * (algebraMap ℂ _ (arrIdentity l / 3)) ^ 2 * (algebraMap ℂ _ (c j (Sum.inl i)) +
              algebraMap ℂ _ (c j (Sum.inr i))) *
            ((Ω (ddImpl i)) ^ 3 * (Ω (ddImpl i))⁻¹ ^ 3 + (Ω (ddImpl i)) ^ 2 * (Ω (ddImpl i))⁻¹ ^ 2 +
              Ω (ddImpl i) * (Ω (ddImpl i))⁻¹ + 1) +
            6 * algebraMap ℂ _ (arrIdentity l / 3) * Ω (mvPolynomialArrIdentity l i) * (algebraMap ℂ _ (c j (Sum.inl i)) +
              algebraMap ℂ _ (c j (Sum.inr i))) *
              (Ω (ddImpl i) * (Ω (ddImpl i))⁻¹ ^ 3 + (Ω (ddImpl i))⁻¹ ^ 2) -
            Ω (derivationInProof_10 j (mvPowerSeries_37 l i)) * (Ω (ddImpl i))⁻¹ ^ 3) * hinv
      · rw [if_neg hi, if_neg hi, polynomialEqAlgebraMap_13, mvPowerSeriesPderiv, (hCD j i).2.2.2, periodPair, hoff j i hi, zero_add,
          MvPolynomial.smul_eq_C_mul, map_mul, mvPowerSeries_54, polynomialEqAlgebraMap_13]
        simp only [MvPolynomial.algebraMap_eq, map_sub, map_mul, map_pow, map_add, map_ofNat, mvPowerSeries_54,
          Algebra.smul_def]
  induction b using MvPolynomial.induction_on with
  | C a =>
    rw [MvPolynomial.algHom_C, Derivation.map_algebraMap, MvPolynomial.derivation_C, map_zero]
  | add p q hp hq =>
    rw [map_add, map_add, hp, hq, map_add, map_add]
  | mul_X p k hp =>
    rw [map_mul, Derivation.leibniz, hp, gen k, Derivation.leibniz, smul_eq_mul, smul_eq_mul,
      smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul]

theorem mvPowerSeriesEqMvPolynomial_3 (Ω : MvPolynomialCarrier_6 →+* MvPowerSeries (Fin n) ℂ) (R : Fin 8 → ℂ)
    (h : ∀ k, MvPowerSeries.constantCoeff (mvPowerSeries_38 l J Ω k) = R k) (b : addSubmonoidInProof) :
    MvPowerSeries.constantCoeff (addSubmonoidMvPowerSeries_2 l J Ω b) = MvPolynomial.aeval R b := by
  have e : (MvPowerSeries.constantCoeff).comp (addSubmonoidMvPowerSeries_2 l J Ω).toRingHom =
      (MvPolynomial.aeval R).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [MvPowerSeries.algebraMap_apply]
    · intro k
      simp [addSubmonoidMvPowerSeries_2, h k]
  exact DFunLike.congr_fun e b

end matrixPowerSeries

end

end IsogenyEstimates.TranscendenceMethod.PderivInvConsZeroZeroTheory

namespace IsogenyEstimates.TranscendenceMethod.PderivInvConsZeroZeroTheory

open IsogenyEstimates.TranscendenceMethod IsogenyEstimates.TranscendenceMethod.Z MvPolynomial

noncomputable section

theorem toRingHomIdentity_8 {B : Type} [CommRing B] [Algebra ℂ B] {n : ℕ} (δ : Fin n → Derivation ℂ B B)
    (φ : B →ₐ[ℂ] ℂ) (a : ℂ) (b : B) :
    mvPowerSeries_17 δ φ.toRingHom (a • b) = a • mvPowerSeries_17 δ φ.toRingHom b := by
  ext μ
  rw [MvPowerSeries.coeff_smul]
  show mvPowerSeries_17 δ φ.toRingHom (a • b) μ = a * mvPowerSeries_17 δ φ.toRingHom b μ
  rw [MaxSynthPendingDepthCodisjointIffTheory.factorialIdentity_8, MaxSynthPendingDepthCodisjointIffTheory.factorialIdentity_8, MaxSynthPendingDepthCodisjointIffTheory.factorialIdentity_6]
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_smul, smul_eq_mul]

theorem toRingHomEqAlgebraMap_2 {n : ℕ} (δ : Fin n → Derivation ℂ MvPolynomialCarrier_6 MvPolynomialCarrier_6) (φ : MvPolynomialCarrier_6 →ₐ[ℂ] ℂ) (a : ℂ) :
    MaxSynthPendingDepthCodisjointIffTheory.mvPowerSeries_20 δ φ.toRingHom (C a) = algebraMap ℂ _ a := by
  have e : (C a : MvPolynomialCarrier_6) = a • 1 := by rw [MvPolynomial.smul_eq_C_mul, mul_one]
  rw [e]
  show mvPowerSeries_17 δ φ.toRingHom (a • 1) = _
  rw [toRingHomIdentity_8]
  show a • MaxSynthPendingDepthCodisjointIffTheory.mvPowerSeries_20 δ φ.toRingHom 1 = _
  rw [map_one, Algebra.algebraMap_eq_smul_one]

def mvPowerSeries_25 (k : ℕ) : MvPowerSeries (Fin (k + 2)) ℂ →+* MvPowerSeries (Fin k) ℂ :=
  (residueIffSubmonoidEnd k).comp (residueIffSubmonoidEnd (k + 1))

theorem succIdentity_31 {B : Type} [CommRing B] [Algebra ℂ B] {k : ℕ} (δ : Fin (k + 2) → Derivation ℂ B B)
    (α : B →+* ℂ) (b : B) : mvPowerSeries_25 k (mvPowerSeries_17 δ α b) = mvPowerSeries_17 (fun j => δ j.succ.succ) α b := by
  ext μ
  show mvPowerSeries_17 δ α b (Finsupp.cons 0 (Finsupp.cons 0 μ)) = mvPowerSeries_17 (fun j => δ j.succ.succ) α b μ
  unfold mvPowerSeries_17
  rw [MaxSynthPendingDepthCodisjointIffTheory.succIdentity_8, MaxSynthPendingDepthCodisjointIffTheory.succIdentity_8]
  simp only [Finsupp.cons_zero, Finsupp.tail_cons, Function.iterate_zero, id, Fin.prod_univ_succ,
    Finsupp.cons_succ, Nat.factorial_zero, Nat.cast_one, one_mul]

section IndexMatrixCondition

variable {k : ℕ}

def mvPowerSeries_7 (a b : ℕ) (f : MvPowerSeries (Fin (k + 2)) ℂ) : MvPowerSeries (Fin (k + 2)) ℂ :=
  (⇑(MvPowerSeries.pderiv (0 : Fin (k + 2))))^[a]
    ((⇑(MvPowerSeries.pderiv ((0 : Fin (k + 1)).succ)))^[b] f)

def idealMvPowerSeries_3 (a b : ℕ) (g : MvPowerSeries (Fin (k + 2)) ℂ) : Ideal (MvPowerSeries (Fin (k + 2)) ℂ) :=
  Ideal.span {x | ∃ a' b', a' ≤ a ∧ b' ≤ b ∧ x = mvPowerSeries_7 a' b' g}

theorem idealSpanMonoLe_2 {a b a' b' : ℕ} (ha : a ≤ a') (hb : b ≤ b') (g : MvPowerSeries (Fin (k + 2)) ℂ) :
    idealMvPowerSeries_3 a b g ≤ idealMvPowerSeries_3 a' b' g :=
  Ideal.span_mono fun _ ⟨a'', b'', h1, h2, hx⟩ => ⟨a'', b'', h1.trans ha, h2.trans hb, hx⟩

theorem mvPowerSeriesIdentity_48 {σ : Type} (i j : σ) (f : MvPowerSeries σ ℂ) :
    MvPowerSeries.pderiv i (MvPowerSeries.pderiv j f) =
      MvPowerSeries.pderiv j (MvPowerSeries.pderiv i f) := by
  classical
  by_cases h : i = j
  · subst h; rfl
  ext μ
  simp only [MvPowerSeries.coeff_pderiv]
  rw [show μ + Finsupp.single i 1 + Finsupp.single j 1 = μ + Finsupp.single j 1 + Finsupp.single i 1
    by abel]
  simp only [Finsupp.add_apply, Finsupp.single_apply, if_neg h, if_neg (Ne.symm h), add_zero]
  ring

theorem mvPowerSeriesMemAdd_2 {a b : ℕ} {g x : MvPowerSeries (Fin (k + 2)) ℂ} (hx : x ∈ idealMvPowerSeries_3 a b g) :
    MvPowerSeries.pderiv (0 : Fin (k + 2)) x ∈ idealMvPowerSeries_3 (a + 1) b g := by
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨a', b', ha, hb, rfl⟩ := hy
    exact Ideal.subset_span ⟨a' + 1, b', by omega, hb, by
      simp only [mvPowerSeries_7, Function.iterate_succ_apply']⟩
  | zero => rw [map_zero]; exact Ideal.zero_mem _
  | add y w _ _ hy hw => rw [map_add]; exact Ideal.add_mem _ hy hw
  | smul r y hy' hy =>
    rw [smul_eq_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ hy)
      (Ideal.mul_mem_right _ _ (idealSpanMonoLe_2 (Nat.le_succ a) le_rfl g hy'))

theorem mvPowerSeriesMemAdd {a b : ℕ} {g x : MvPowerSeries (Fin (k + 2)) ℂ} (hx : x ∈ idealMvPowerSeries_3 a b g) :
    MvPowerSeries.pderiv ((0 : Fin (k + 1)).succ) x ∈ idealMvPowerSeries_3 a (b + 1) g := by
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨a', b', ha, hb, rfl⟩ := hy
    refine Ideal.subset_span ⟨a', b' + 1, ha, by omega, ?_⟩
    have hc : Function.Commute ⇑(MvPowerSeries.pderiv ((0 : Fin (k + 1)).succ))
        ⇑(MvPowerSeries.pderiv (0 : Fin (k + 2))) := fun f => mvPowerSeriesIdentity_48 _ _ f
    simp only [mvPowerSeries_7]
    rw [(hc.iterate_right a') _, Function.iterate_succ_apply']
  | zero => rw [map_zero]; exact Ideal.zero_mem _
  | add y w _ _ hy hw => rw [map_add]; exact Ideal.add_mem _ hy hw
  | smul r y hy' hy =>
    rw [smul_eq_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ hy)
      (Ideal.mul_mem_right _ _ (idealSpanMonoLe_2 le_rfl (Nat.le_succ b) g hy'))

theorem mulMembership_86 (f g : MvPowerSeries (Fin (k + 2)) ℂ) (a b : ℕ) : mvPowerSeries_7 a b (f * g) ∈ idealMvPowerSeries_3 a b g := by
  have hb : ∀ b, (⇑(MvPowerSeries.pderiv ((0 : Fin (k + 1)).succ)))^[b] (f * g) ∈ idealMvPowerSeries_3 0 b g := by
    intro b
    induction b with
    | zero =>
      exact Ideal.mul_mem_left _ f (Ideal.subset_span ⟨0, 0, le_rfl, le_rfl, rfl⟩)
    | succ b ih =>
      rw [Function.iterate_succ_apply']
      exact mvPowerSeriesMemAdd ih
  induction a with
  | zero => exact hb b
  | succ a ih =>
    show (⇑(MvPowerSeries.pderiv (0 : Fin (k + 2))))^[a + 1] _ ∈ _
    rw [Function.iterate_succ_apply']
    exact mvPowerSeriesMemAdd_2 ih

theorem mulMemIdeal_16 (f g : MvPowerSeries (Fin (k + 2)) ℂ) (a b : ℕ) :
    mvPowerSeries_25 k (mvPowerSeries_7 a b (f * g)) ∈
      Ideal.span {y | ∃ a' b', a' ≤ a ∧ b' ≤ b ∧ y = mvPowerSeries_25 k (mvPowerSeries_7 a' b' g)} := by
  have h := Ideal.mem_map_of_mem (mvPowerSeries_25 k) (mulMembership_86 f g a b)
  rw [idealMvPowerSeries_3, Ideal.map_span] at h
  refine Ideal.span_mono ?_ h
  rintro _ ⟨x, ⟨a', b', ha, hb, rfl⟩, rfl⟩
  exact ⟨a', b', ha, hb, rfl⟩

end IndexMatrixCondition

end

end IsogenyEstimates.TranscendenceMethod.PderivInvConsZeroZeroTheory

namespace IsogenyEstimates.TranscendenceMethod.PderivInvConsZeroZeroTheory

open IsogenyEstimates.TranscendenceMethod IsogenyEstimates.TranscendenceMethod.Z MvPolynomial

noncomputable section

def mvPowerSeries_41 (J : Finset (Fin 4)) (D : ℕ) : MvPolynomialCarrier_6 := ∏ i ∈ J, ddImpl i ^ (2 * D)

theorem matrixZModLePow {l : ℂ} {n : ℕ} (Ω : MvPolynomialCarrier_6 →+* MvPowerSeries (Fin n) ℂ)
    (mvPowerSeries_54 : ∀ a, Ω (C a) = algebraMap ℂ _ a) (J : Finset (Fin 4)) (D : ℕ)
    (F : MvPolynomial (Fin 4) ℂ) (hdegImpl : ∀ i, F.degreeOf i < D)
    (hinv : ∀ i ∈ J, Ω (ddImpl i) * (Ω (ddImpl i))⁻¹ = 1) :
    Ω (PowBoundAddBoundLamSqLeData l J D F) = Ω (mvPowerSeries_41 J D) * addSubmonoidMvPowerSeries_2 l J Ω (mvPolynomialAddSubmonoid F) := by
  have hF : addSubmonoidMvPowerSeries_2 l J Ω (mvPolynomialAddSubmonoid F) = ∑ μ ∈ F.support, algebraMap ℂ _ (F.coeff μ) *
      ∏ i, (mvPowerSeries_38 l J Ω (Fin.castAdd 4 i)) ^ μ i := by
    rw [mvPolynomialAddSubmonoid, addSubmonoidMvPowerSeries_2, MvPolynomial.aeval_rename, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
    rfl
  have hden : Ω (mvPowerSeries_41 J D) = ∏ i, (if i ∈ J then Ω (ddImpl i) ^ (2 * D) else 1) := by
    rw [mvPowerSeries_41, map_prod, Finset.prod_ite_mem, Finset.univ_inter]
    simp only [map_pow]
  rw [hF, IsogenyEstimates.TranscendenceMethod.Z.PowBoundAddBoundLamSqLeData, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun μ hμ => ?_)
  rw [map_mul, mvPowerSeries_54, hden, map_prod]
  rw [show (∏ i, (if i ∈ J then Ω (ddImpl i) ^ (2 * D) else 1)) *
      (algebraMap ℂ _ (F.coeff μ) * ∏ i, mvPowerSeries_38 l J Ω (Fin.castAdd 4 i) ^ μ i) =
      algebraMap ℂ _ (F.coeff μ) * ∏ i, ((if i ∈ J then Ω (ddImpl i) ^ (2 * D) else 1) *
        mvPowerSeries_38 l J Ω (Fin.castAdd 4 i) ^ μ i) by rw [Finset.prod_mul_distrib]; ring]
  congr 1
  refine Finset.prod_congr rfl (fun i _ => ?_)
  have hValuePos_29 : μ i < D := lt_of_le_of_lt (MvPolynomial.monomial_le_degreeOf i hμ) (hdegImpl i)
  simp only [mvPowerSeries_38, Fin.addCases_left]
  split_ifs with hi
  · rw [map_mul, map_pow, map_pow]
    rw [show Ω (ddImpl i) ^ (2 * D) = Ω (ddImpl i) ^ (2 * D - 2 * μ i) * Ω (ddImpl i) ^ (2 * μ i) by
      rw [← pow_add]; congr 1; omega]
    have h1 := hinv i hi
    calc Ω (ddImpl i) ^ (2 * D - 2 * μ i) * Ω (mvPolynomialArrIdentity l i) ^ μ i
        = Ω (ddImpl i) ^ (2 * D - 2 * μ i) * Ω (mvPolynomialArrIdentity l i) ^ μ i *
            (Ω (ddImpl i) * (Ω (ddImpl i))⁻¹) ^ (2 * μ i) := by rw [h1, one_pow, mul_one]
      _ = _ := by ring
  · rw [map_pow, one_mul]

section Local

variable {l : ℂ} (Λ : PeriodPairMatrixPrimData l) {m : ℕ} (u : Fin m → Fin 4 → ℂ)

def consInProof_13 : Fin (m + 2) → Fin 4 → ℂ := Fin.cons Λ.w1Impl (Fin.cons Λ.w2Impl u)

def derivationAddSubmonoid_2 : Fin (m + 2) → Derivation ℂ addSubmonoidInProof addSubmonoidInProof := fun j => Λ.natDegreeBound (consInProof_13 Λ u j)

def aMemE : Fin (m + 2) → Fin 4 ⊕ Fin 4 → ℂ :=
  Fin.cons (Sum.elim 0 Λ.w1Impl) (Fin.cons (Sum.elim 0 Λ.w2Impl) (fun j => Sum.elim (u j) 0))

def derivationInProof_10 : Fin (m + 2) → Derivation ℂ MvPolynomialCarrier_6 MvPolynomialCarrier_6 :=
  Fin.cons (derivationInProof_36 Λ Λ.w1Impl) (Fin.cons (derivationInProof_36 Λ Λ.w2Impl) (fun j => derivationInProof_108 Λ (u j)))

theorem derivationInProof_81 (j : Fin (m + 2)) : InlPolynomialCondition Λ (derivationInProof_10 Λ u j) (aMemE Λ u j) := by
  refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun j => ?_) j) j
  · simp only [derivationInProof_10, aMemE, Fin.cons_zero]; exact derivationElim_2 Λ Λ.w1Impl
  · simp only [derivationInProof_10, aMemE, Fin.cons_zero, Fin.cons_succ]; exact derivationElim_2 Λ Λ.w2Impl
  · simp only [derivationInProof_10, aMemE, Fin.cons_succ]; exact derivationElim Λ (u j)

theorem consEqInl (j : Fin (m + 2)) (i : Fin 4) :
    consInProof_13 Λ u j i = aMemE Λ u j (Sum.inl i) + aMemE Λ u j (Sum.inr i) := by
  refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun j => ?_) j) j <;>
    simp [consInProof_13, aMemE, Fin.cons_zero, Fin.cons_succ]

theorem inlEqZero_8 (J : Finset (Fin 4)) (hu : ∀ j, u j ∈ subringMvPowerSeries_2 J) (j : Fin (m + 2)) :
    ∀ i ∉ J, aMemE Λ u j (Sum.inl i) = 0 := by
  intro i hi
  refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun j => ?_) j) j
  · simp [aMemE]
  · simp [aMemE]
  · simp only [aMemE, Fin.cons_succ, Sum.elim_inl]; exact hu j i hi

theorem derivationIdentity_81 (i j : Fin (m + 2)) (b : MvPolynomialCarrier_6) :
    derivationInProof_10 Λ u i (derivationInProof_10 Λ u j b) = derivationInProof_10 Λ u j (derivationInProof_10 Λ u i b) :=
  derivationMapSmulEq Λ (derivationInProof_81 Λ u i) (derivationInProof_81 Λ u j) b

theorem mvPowerSeriesEq (i j : Fin (m + 2)) (b : addSubmonoidInProof) : derivationAddSubmonoid_2 Λ u i (derivationAddSubmonoid_2 Λ u j b) = derivationAddSubmonoid_2 Λ u j (derivationAddSubmonoid_2 Λ u i b) :=
  mulIdentityDerivationEq Λ _ _ b

def mvPowerSeries_46 (P Q : Fin 8 → ℂ) : MvPolynomialCarrier_6 →+* MvPowerSeries (Fin (m + 2)) ℂ :=
  MaxSynthPendingDepthCodisjointIffTheory.mvPowerSeries_20 (derivationInProof_10 Λ u) (mvPolynomialAeval_62 P Q).toRingHom

def addSubmonoidMvPowerSeries_3 (R : Fin 8 → ℂ) : addSubmonoidInProof →+* MvPowerSeries (Fin (m + 2)) ℂ :=
  MaxSynthPendingDepthCodisjointIffTheory.mvPowerSeries_20 (derivationAddSubmonoid_2 Λ u) (MvPolynomial.aeval R).toRingHom

theorem mvPowerSeriesEqDerivation (P Q : Fin 8 → ℂ) (j : Fin (m + 2)) (H : MvPolynomialCarrier_6) :
    MvPowerSeries.pderiv j (mvPowerSeries_46 Λ u P Q H) = mvPowerSeries_46 Λ u P Q (derivationInProof_10 Λ u j H) :=
  mvPowerSeriesIdentity_30 _ (derivationIdentity_81 Λ u) _ j H

theorem mvPowerSeriesIdentity_38 (R : Fin 8 → ℂ) (j : Fin (m + 2)) (b : addSubmonoidInProof) :
    MvPowerSeries.pderiv j (addSubmonoidMvPowerSeries_3 Λ u R b) = addSubmonoidMvPowerSeries_3 Λ u R (derivationAddSubmonoid_2 Λ u j b) :=
  mvPowerSeriesIdentity_30 _ (mvPowerSeriesEq Λ u) _ j b

theorem mvPowerSeriesIdentity_37 (P Q : Fin 8 → ℂ) (H : MvPolynomialCarrier_6) :
    MvPowerSeries.constantCoeff (mvPowerSeries_46 Λ u P Q H) = mvPolynomialAeval_62 P Q H :=
  mvPowerSeriesIdentity_24 _ _ H

theorem mvPowerSeriesEqMvPolynomial (R : Fin 8 → ℂ) (b : addSubmonoidInProof) :
    MvPowerSeries.constantCoeff (addSubmonoidMvPowerSeries_3 Λ u R b) = MvPolynomial.aeval R b :=
  mvPowerSeriesIdentity_24 _ _ b

theorem castAddIdentity_23 (P Q : Fin 8 → ℂ) (i : Fin 4) : mvPolynomialAeval_62 P Q (mvPolynomialInl i) = P (Fin.castAdd 4 i) := by
  simp [mvPolynomialAeval_62, mvPolynomialInl]
theorem natAddIdentity_17 (P Q : Fin 8 → ℂ) (i : Fin 4) : mvPolynomialAeval_62 P Q (mvPolynomialInl_2 i) = P (Fin.natAdd 4 i) := by
  simp [mvPolynomialAeval_62, mvPolynomialInl_2]
theorem castAddIdentity_21 (P Q : Fin 8 → ℂ) (i : Fin 4) : mvPolynomialAeval_62 P Q (mvPolynomialInr i) = Q (Fin.castAdd 4 i) := by
  simp [mvPolynomialAeval_62, mvPolynomialInr]
theorem natAddIdentity_9 (P Q : Fin 8 → ℂ) (i : Fin 4) : mvPolynomialAeval_62 P Q (rangeInclusionDep i) = Q (Fin.natAdd 4 i) := by
  simp [mvPolynomialAeval_62, rangeInclusionDep]

theorem valueEqZero_938 (J : Finset (Fin 4)) (P Q : Fin 8 → ℂ)
    (hP : ∀ i ∈ J, P (Fin.natAdd 4 i) ^ 2 = Polynomial.eval (P (Fin.castAdd 4 i)) (Λ.traceEqZero i))
    (hQ : ∀ i, Q (Fin.natAdd 4 i) ^ 2 = Polynomial.eval (Q (Fin.castAdd 4 i)) (Λ.traceEqZero i)) :
    ∀ p ∈ idealInProof_17 Λ J, mvPowerSeries_46 Λ u P Q p = 0 := by
  have hle : idealInProof_17 Λ J ≤ RingHom.ker (mvPowerSeries_46 Λ u P Q) := by
    rw [idealInProof_17, Ideal.span_le]
    rintro p (⟨i, hi, rfl⟩ | ⟨i, rfl⟩)
    · rw [SetLike.mem_coe, RingHom.mem_ker]
      refine valueEqZero_984 _ _ _ (fun j => polynomialEqZero_33 Λ (derivationInProof_81 Λ u j) i) ?_
      show mvPolynomialAeval_62 P Q _ = 0
      rw [map_sub, map_pow, ← Polynomial.aeval_algHom_apply, castAddIdentity_23, natAddIdentity_17,
        Polynomial.coe_aeval_eq_eval, hP i hi, sub_self]
    · rw [SetLike.mem_coe, RingHom.mem_ker]
      refine valueEqZero_984 _ _ _ (fun j => polynomialEqZero_24 Λ (derivationInProof_81 Λ u j) i) ?_
      show mvPolynomialAeval_62 P Q _ = 0
      rw [map_sub, map_pow, ← Polynomial.aeval_algHom_apply, castAddIdentity_21, natAddIdentity_9,
        Polynomial.coe_aeval_eq_eval, hQ i, sub_self]
  exact fun p hp => hle hp

theorem castAddIdentity_22 (P Q : Fin 8 → ℂ) (i : Fin 4) :
    mvPolynomialAeval_62 P Q (ddImpl i) = P (Fin.castAdd 4 i) - Q (Fin.castAdd 4 i) := by
  rw [ddImpl, map_sub, castAddIdentity_23, castAddIdentity_21]

theorem mvPowerSeriesConstantCoeffEq (J : Finset (Fin 4)) (hu : ∀ j, u j ∈ subringMvPowerSeries_2 J) (P Q R : Fin 8 → ℂ)
    (hP : ∀ i ∈ J, P (Fin.natAdd 4 i) ^ 2 = Polynomial.eval (P (Fin.castAdd 4 i)) (Λ.traceEqZero i))
    (hQ : ∀ i, Q (Fin.natAdd 4 i) ^ 2 = Polynomial.eval (Q (Fin.castAdd 4 i)) (Λ.traceEqZero i))
    (hNeInProof : ∀ i ∈ J, P (Fin.castAdd 4 i) ≠ Q (Fin.castAdd 4 i))
    (castAddInProof_7 : ∀ i ∈ J, R (Fin.castAdd 4 i) = mvPolynomialAeval_62 P Q (mvPolynomialArrIdentity l i) * (mvPolynomialAeval_62 P Q (ddImpl i))⁻¹ ^ 2)
    (natAddInProof_5 : ∀ i ∈ J, R (Fin.natAdd 4 i) = mvPolynomialAeval_62 P Q (mvPowerSeries_37 l i) * (mvPolynomialAeval_62 P Q (ddImpl i))⁻¹ ^ 3)
    (hoff : ∀ i ∉ J, R (Fin.castAdd 4 i) = Q (Fin.castAdd 4 i) ∧
      R (Fin.natAdd 4 i) = Q (Fin.natAdd 4 i)) (b : addSubmonoidInProof) :
    addSubmonoidMvPowerSeries_2 l J (mvPowerSeries_46 Λ u P Q) b = addSubmonoidMvPowerSeries_3 Λ u R b := by
  have hu0 : ∀ i ∈ J, MvPowerSeries.constantCoeff (mvPowerSeries_46 Λ u P Q (ddImpl i)) ≠ 0 := by
    intro i hi
    rw [mvPowerSeriesIdentity_37, castAddIdentity_22]
    exact sub_ne_zero.mpr (hNeInProof i hi)
  have hgen : ∀ k, MvPowerSeries.constantCoeff (mvPowerSeries_38 l J (mvPowerSeries_46 Λ u P Q) k) = R k := by
    intro k
    rcases castAddEqNatAdd k with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · simp only [mvPowerSeries_38, Fin.addCases_left]
      split_ifs with hi
      · rw [map_mul, map_pow, MvPowerSeries.constantCoeff_inv, mvPowerSeriesIdentity_37, mvPowerSeriesIdentity_37, castAddInProof_7 i hi]
      · rw [mvPowerSeriesIdentity_37, castAddIdentity_21, (hoff i hi).1]
    · simp only [mvPowerSeries_38, Fin.addCases_right]
      split_ifs with hi
      · rw [map_mul, map_pow, MvPowerSeries.constantCoeff_inv, mvPowerSeriesIdentity_37, mvPowerSeriesIdentity_37, natAddInProof_5 i hi]
      · rw [mvPowerSeriesIdentity_37, natAddIdentity_9, (hoff i hi).2]
  refine revertFinsuppEq (fun j => ⇑(Λ.natDegreeBound (consInProof_13 Λ u j))) _ _ (fun j b => ?_)
    (fun j b => mvPowerSeriesIdentity_38 Λ u R j b) (fun b => ?_) b
  · exact mvPowerSeriesEqVec Λ J (mvPowerSeries_46 Λ u P Q) (derivationInProof_10 Λ u) (aMemE Λ u) (consInProof_13 Λ u) (derivationInProof_81 Λ u) (consEqInl Λ u)
      (inlEqZero_8 Λ u J hu) (mvPowerSeriesEqDerivation Λ u P Q) (toRingHomEqAlgebraMap_2 _ _) (valueEqZero_938 Λ u J P Q hP hQ) hu0 j b
  · rw [mvPowerSeriesEqMvPolynomial_3 J (mvPowerSeries_46 Λ u P Q) R hgen, mvPowerSeriesEqMvPolynomial]

theorem mvPolynomialIdentity_568 (P Q : Fin 8 → ℂ) (H : MvPolynomialCarrier_6) :
    mvPowerSeries_25 m (mvPowerSeries_46 Λ u P Q H) =
      mvPowerSeries_17 (fun j => Λ.natDegreeBound (u j)) (MvPolynomial.aeval P).toRingHom (spec Q H) := by
  show mvPowerSeries_25 m (mvPowerSeries_17 (derivationInProof_10 Λ u) (mvPolynomialAeval_62 P Q).toRingHom H) = _
  rw [succIdentity_31]
  have hδ : (fun j : Fin m => derivationInProof_10 Λ u j.succ.succ) = fun j => derivationInProof_108 Λ (u j) := by
    funext j; simp [derivationInProof_10, Fin.cons_succ]
  rw [hδ]
  ext μ
  show mvPowerSeries_17 _ _ H μ = mvPowerSeries_17 _ _ (spec Q H) μ
  unfold mvPowerSeries_17
  rw [succSemiconjEq (fun j => Λ.natDegreeBound (u j)) (fun j => derivationInProof_108 Λ (u j)) (spec Q)
    (fun j b => specIdentity_41 Λ Q (u j) b)]
  congr 1
  exact (mvPolynomialIdentity_401 P Q _).symm

theorem mvPolynomialIdentity_590 (R : Fin 8 → ℂ) (b : addSubmonoidInProof) :
    mvPowerSeries_25 m (addSubmonoidMvPowerSeries_3 Λ u R b) = mvPowerSeries_17 (fun j => Λ.natDegreeBound (u j)) (MvPolynomial.aeval R).toRingHom b := by
  show mvPowerSeries_25 m (mvPowerSeries_17 (derivationAddSubmonoid_2 Λ u) (MvPolynomial.aeval R).toRingHom b) = _
  rw [succIdentity_31]
  have hδ : (fun j : Fin m => derivationAddSubmonoid_2 Λ u j.succ.succ) = fun j => Λ.natDegreeBound (u j) := by
    funext j; simp [derivationAddSubmonoid_2, consInProof_13, Fin.cons_succ]
  rw [hδ]

theorem derivationIdentity_91 (P Q : Fin 8 → ℂ) (κ : Fin 2 → ℕ) (H : MvPolynomialCarrier_6) :
    mvPowerSeries_46 Λ u P Q (derivationInProof_34 Λ κ H) = mvPowerSeries_7 (κ 0) (κ 1) (mvPowerSeries_46 Λ u P Q H) := by
  have h0 : ∀ x, MvPowerSeries.pderiv (0 : Fin (m + 2)) (mvPowerSeries_46 Λ u P Q x) =
      mvPowerSeries_46 Λ u P Q (derivationInProof_36 Λ Λ.w1Impl x) := fun x => by
    rw [mvPowerSeriesEqDerivation]; simp [derivationInProof_10, Fin.cons_zero]
  have h1 : ∀ x, MvPowerSeries.pderiv ((0 : Fin (m + 1)).succ) (mvPowerSeries_46 Λ u P Q x) =
      mvPowerSeries_46 Λ u P Q (derivationInProof_36 Λ Λ.w2Impl x) := fun x => by
    rw [mvPowerSeriesEqDerivation]; simp [derivationInProof_10, Fin.cons_zero, Fin.cons_succ]
  simp only [mvPowerSeries_7]
  rw [powIdentity_797 _ _ _ h1 (κ 1) H, powIdentity_797 _ _ _ h0 (κ 0)]
  rfl

theorem addSubmonoidIdentity_6 (R : Fin 8 → ℂ) (κ : Fin 2 → ℕ) (b : addSubmonoidInProof) :
    addSubmonoidMvPowerSeries_3 Λ u R (Λ.addSubmonoidInProof_2 κ b) = mvPowerSeries_7 (κ 0) (κ 1) (addSubmonoidMvPowerSeries_3 Λ u R b) := by
  have h0 : ∀ x, MvPowerSeries.pderiv (0 : Fin (m + 2)) (addSubmonoidMvPowerSeries_3 Λ u R x) =
      addSubmonoidMvPowerSeries_3 Λ u R (Λ.natDegreeBound Λ.w1Impl x) := fun x => by
    rw [mvPowerSeriesIdentity_38]; simp [derivationAddSubmonoid_2, consInProof_13, Fin.cons_zero]
  have h1 : ∀ x, MvPowerSeries.pderiv ((0 : Fin (m + 1)).succ) (addSubmonoidMvPowerSeries_3 Λ u R x) =
      addSubmonoidMvPowerSeries_3 Λ u R (Λ.natDegreeBound Λ.w2Impl x) := fun x => by
    rw [mvPowerSeriesIdentity_38]; simp [derivationAddSubmonoid_2, consInProof_13, Fin.cons_zero, Fin.cons_succ]
  simp only [mvPowerSeries_7]
  rw [powIdentity_797 _ _ _ h1 (κ 1) b, powIdentity_797 _ _ _ h0 (κ 0)]
  rfl

end Local

end

end IsogenyEstimates.TranscendenceMethod.PderivInvConsZeroZeroTheory

namespace IsogenyEstimates.TranscendenceMethod.PderivInvConsZeroZeroTheory

open IsogenyEstimates.TranscendenceMethod IsogenyEstimates.TranscendenceMethod.Z MvPolynomial

noncomputable section

theorem zNotMemLattice {L : PeriodPair} {w : ℂ} (h : 2 * w ∉ L.lattice) : w ∉ L.lattice := by
  intro hw
  apply h
  rw [two_mul]
  exact L.lattice.add_mem hw hw

theorem natAddIdentity_14 {l : ℂ} (P Q : Fin 8 → ℂ) (i : Fin 4) :
    mvPolynomialAeval_62 P Q (mvPolynomialArrIdentity l i) = (P (Fin.natAdd 4 i) - Q (Fin.natAdd 4 i)) ^ 2 -
      (arrIdentity l + P (Fin.castAdd 4 i) + Q (Fin.castAdd 4 i)) *
        (P (Fin.castAdd 4 i) - Q (Fin.castAdd 4 i)) ^ 2 := by
  rw [mvPolynomialArrIdentity]
  simp only [map_sub, map_mul, map_pow, map_add, castAddIdentity_23, natAddIdentity_17, castAddIdentity_21, natAddIdentity_9,
    MvPolynomial.algHom_C, Algebra.algebraMap_self, RingHom.id_apply]

theorem natAddIdentity_18 {l : ℂ} (P Q : Fin 8 → ℂ) (i : Fin 4) :
    mvPolynomialAeval_62 P Q (mvPowerSeries_37 l i) = -(P (Fin.natAdd 4 i) * (P (Fin.castAdd 4 i) - Q (Fin.castAdd 4 i)) ^ 3 +
      (P (Fin.natAdd 4 i) - Q (Fin.natAdd 4 i)) *
        (((P (Fin.natAdd 4 i) - Q (Fin.natAdd 4 i)) ^ 2 -
          (arrIdentity l + P (Fin.castAdd 4 i) + Q (Fin.castAdd 4 i)) *
            (P (Fin.castAdd 4 i) - Q (Fin.castAdd 4 i)) ^ 2) -
          P (Fin.castAdd 4 i) * (P (Fin.castAdd 4 i) - Q (Fin.castAdd 4 i)) ^ 2)) := by
  rw [mvPowerSeries_37]
  simp only [map_neg, map_add, map_mul, map_pow, map_sub, castAddIdentity_23, natAddIdentity_17, natAddIdentity_9,
    castAddIdentity_22, natAddIdentity_14]

theorem addLeSpec {l : ℂ} (Λ : PeriodPairMatrixPrimData l) (F : MvPolynomial (Fin 4) ℂ) (D n : ℕ) (p : Ideal addSubmonoidInProof)
    (J : Finset (Fin 4)) (Γ : Finset (Fin 4 → ℂ)) (p1 : Fin 4 → ℂ) {m : ℕ}
    (u : Fin m → Fin 4 → ℂ) (hdegImpl : ∀ i, F.degreeOf i < D) (huJ : ∀ j, u j ∈ subringMvPowerSeries_2 J)
    (hΓ : ∀ γ ∈ Γ, γ ∈ subringMvPowerSeries_2 J) (hgen : GeneralPositionImpl Λ p J Γ p1) (γ : Fin 4 → ℂ) (hγ : γ ∈ Γ)
    (z : Fin 4 → ℂ) (hz : IntegralIdentityLogCondition Λ p J Γ p1 z) :
    (∀ κ : Fin 2 → ℕ, κ 0 + κ 1 ≤ n →
      addSubmonoidMvPowerSeries Λ u (p1 + γ) (spec (Λ.maxLeRange (z - p1)) (derivationInProof_34 Λ κ (PowBoundAddBoundLamSqLeData l J D F))) ∈
        idealMvPowerSeries_9 Λ F n p J Γ p1 u γ) ∧
    (∀ b ∈ idealAddSubmonoid Λ F n, addSubmonoidMvPowerSeries Λ u (z + γ) b ∈
      Ideal.span (addSubmonoidMvPowerSeries Λ u (p1 + γ) '' addSubmonoidInProof_8 Λ F D n p J Γ p1)) := by
  have matrixInProof_970 : LatticeCondition_5 Λ (z + γ) := (hz.2.2 γ hγ).1
  have hP : ∀ i ∈ J, Λ.maxLeRange (p1 + γ) (Fin.natAdd 4 i) ^ 2 =
      Polynomial.eval (Λ.maxLeRange (p1 + γ) (Fin.castAdd 4 i)) (Λ.traceEqZero i) := by
    intro i hi
    rw [DerivWeierstrassPSqDerivTheory.castAddIdentity, DerivWeierstrassPSqDerivTheory.natAddIdentity_3]
    exact powEqPolynomial_3 Λ i _ (zNotMemLattice ((hgen.2 i hi).1 γ hγ))
  have hQ : ∀ i, Λ.maxLeRange (z - p1) (Fin.natAdd 4 i) ^ 2 =
      Polynomial.eval (Λ.maxLeRange (z - p1) (Fin.castAdd 4 i)) (Λ.traceEqZero i) := by
    intro i
    rw [DerivWeierstrassPSqDerivTheory.castAddIdentity, DerivWeierstrassPSqDerivTheory.natAddIdentity_3]
    exact powEqPolynomial_3 Λ i _ (hz.2.1 i)
  have hNeInProof : ∀ i ∈ J, Λ.maxLeRange (p1 + γ) (Fin.castAdd 4 i) ≠ Λ.maxLeRange (z - p1) (Fin.castAdd 4 i) := by
    intro i hi
    rw [DerivWeierstrassPSqDerivTheory.castAddIdentity, DerivWeierstrassPSqDerivTheory.castAddIdentity]
    exact (hz.2.2 γ hγ).2 i hi
  have hsum : ∀ i, (z + γ) i = (p1 + γ) i + (z - p1) i := fun i => by
    simp only [Pi.add_apply, Pi.sub_apply]; ring
  have hAddIdentityIdentity_6 := fun i (hi : i ∈ J) => addIdentity_8 Λ i ((p1 + γ) i) ((z - p1) i)
    (zNotMemLattice ((hgen.2 i hi).1 γ hγ)) (hz.2.1 i) (by rw [← hsum]; exact matrixInProof_970 i)
    ((hz.2.2 γ hγ).2 i hi)
  have castAddInProof_7 : ∀ i ∈ J, Λ.maxLeRange (z + γ) (Fin.castAdd 4 i) =
      mvPolynomialAeval_62 (Λ.maxLeRange (p1 + γ)) (Λ.maxLeRange (z - p1)) (mvPolynomialArrIdentity l i) *
        (mvPolynomialAeval_62 (Λ.maxLeRange (p1 + γ)) (Λ.maxLeRange (z - p1)) (ddImpl i))⁻¹ ^ 2 := by
    intro i hi
    rw [natAddIdentity_14, castAddIdentity_22]
    simp only [DerivWeierstrassPSqDerivTheory.castAddIdentity, DerivWeierstrassPSqDerivTheory.natAddIdentity_3]
    rw [hsum, (hAddIdentityIdentity_6 i hi).1]
  have natAddInProof_5 : ∀ i ∈ J, Λ.maxLeRange (z + γ) (Fin.natAdd 4 i) =
      mvPolynomialAeval_62 (Λ.maxLeRange (p1 + γ)) (Λ.maxLeRange (z - p1)) (mvPowerSeries_37 l i) *
        (mvPolynomialAeval_62 (Λ.maxLeRange (p1 + γ)) (Λ.maxLeRange (z - p1)) (ddImpl i))⁻¹ ^ 3 := by
    intro i hi
    rw [natAddIdentity_18, castAddIdentity_22]
    simp only [DerivWeierstrassPSqDerivTheory.castAddIdentity, DerivWeierstrassPSqDerivTheory.natAddIdentity_3]
    rw [hsum, (hAddIdentityIdentity_6 i hi).2]
  have hoff : ∀ i ∉ J, Λ.maxLeRange (z + γ) (Fin.castAdd 4 i) = Λ.maxLeRange (z - p1) (Fin.castAdd 4 i) ∧
      Λ.maxLeRange (z + γ) (Fin.natAdd 4 i) = Λ.maxLeRange (z - p1) (Fin.natAdd 4 i) := by
    intro i hi
    have hIsLtIdentity : γ i = 0 := hΓ γ hγ i hi
    have hpi : p1 i = 0 := hgen.1 i hi
    have e : (z + γ) i = (z - p1) i := by simp [hIsLtIdentity, hpi]
    refine ⟨?_, ?_⟩
    · rw [DerivWeierstrassPSqDerivTheory.castAddIdentity, DerivWeierstrassPSqDerivTheory.castAddIdentity, e]
    · rw [DerivWeierstrassPSqDerivTheory.natAddIdentity_3, DerivWeierstrassPSqDerivTheory.natAddIdentity_3, e]
  have hMvPowerSeries := mvPowerSeriesConstantCoeffEq Λ u J huJ _ _ _ hP hQ hNeInProof castAddInProof_7 natAddInProof_5 hoff
  have hMvPowerSeries_6 : ∀ i ∈ J, mvPowerSeries_46 Λ u (Λ.maxLeRange (p1 + γ)) (Λ.maxLeRange (z - p1)) (ddImpl i) *
      (mvPowerSeries_46 Λ u (Λ.maxLeRange (p1 + γ)) (Λ.maxLeRange (z - p1)) (ddImpl i))⁻¹ = 1 := fun i hi =>
    MvPowerSeries.mul_inv_cancel _ (by rw [mvPowerSeriesIdentity_37, castAddIdentity_22]; exact sub_ne_zero.mpr (hNeInProof i hi))
  have hnum := matrixZModLePow (l := l) (mvPowerSeries_46 Λ u (Λ.maxLeRange (p1 + γ)) (Λ.maxLeRange (z - p1))) (toRingHomEqAlgebraMap_2 _ _) J D F
    hdegImpl hMvPowerSeries_6
  rw [hMvPowerSeries] at hnum
  have hden0Impl : MvPowerSeries.constantCoeff
      (mvPowerSeries_46 Λ u (Λ.maxLeRange (p1 + γ)) (Λ.maxLeRange (z - p1)) (mvPowerSeries_41 J D)) ≠ 0 := by
    rw [mvPowerSeriesIdentity_37, mvPowerSeries_41, map_prod]
    exact Finset.prod_ne_zero_iff.mpr fun i hi => by
      rw [map_pow, castAddIdentity_22]; exact pow_ne_zero _ (sub_ne_zero.mpr (hNeInProof i hi))
  have hDenIdentity_4 := MvPowerSeries.mul_inv_cancel _ hden0Impl
  have hAddIdentity_210 : addSubmonoidMvPowerSeries_3 Λ u (Λ.maxLeRange (z + γ)) (mvPolynomialAddSubmonoid F) =
      (mvPowerSeries_46 Λ u (Λ.maxLeRange (p1 + γ)) (Λ.maxLeRange (z - p1)) (mvPowerSeries_41 J D))⁻¹ *
        mvPowerSeries_46 Λ u (Λ.maxLeRange (p1 + γ)) (Λ.maxLeRange (z - p1)) (PowBoundAddBoundLamSqLeData l J D F) := by
    rw [hnum]
    linear_combination (-(addSubmonoidMvPowerSeries_3 Λ u (Λ.maxLeRange (z + γ)) (mvPolynomialAddSubmonoid F))) * hDenIdentity_4
  have numInProof_6 : ∀ H, addSubmonoidMvPowerSeries Λ u (p1 + γ) (spec (Λ.maxLeRange (z - p1)) H) =
      mvPowerSeries_25 m (mvPowerSeries_46 Λ u (Λ.maxLeRange (p1 + γ)) (Λ.maxLeRange (z - p1)) H) := fun H =>
    (mvPolynomialIdentity_568 Λ u _ _ H).symm
  have hAlgebraMapMembership : ∀ b, addSubmonoidMvPowerSeries Λ u (z + γ) b = mvPowerSeries_25 m (addSubmonoidMvPowerSeries_3 Λ u (Λ.maxLeRange (z + γ)) b) := fun b =>
    (mvPolynomialIdentity_590 Λ u _ b).symm
  have hFinrankLeFactorial : ∀ a' b', mvPowerSeries_25 m (mvPowerSeries_7 a' b' (addSubmonoidMvPowerSeries_3 Λ u (Λ.maxLeRange (z + γ)) (mvPolynomialAddSubmonoid F))) =
      addSubmonoidMvPowerSeries Λ u (z + γ) (Λ.addSubmonoidInProof_2 ![a', b'] (mvPolynomialAddSubmonoid F)) := by
    intro a' b'
    have h2 := addSubmonoidIdentity_6 Λ u (Λ.maxLeRange (z + γ)) ![a', b'] (mvPolynomialAddSubmonoid F)
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h2
    rw [hAlgebraMapMembership, h2]
  have hdA : ∀ a' b', mvPowerSeries_25 m (mvPowerSeries_7 a' b' (mvPowerSeries_46 Λ u (Λ.maxLeRange (p1 + γ)) (Λ.maxLeRange (z - p1)) (PowBoundAddBoundLamSqLeData l J D F))) =
      addSubmonoidMvPowerSeries Λ u (p1 + γ) (spec (Λ.maxLeRange (z - p1)) (derivationInProof_34 Λ ![a', b'] (PowBoundAddBoundLamSqLeData l J D F))) := by
    intro a' b'
    have h2 := derivationIdentity_91 Λ u (Λ.maxLeRange (p1 + γ)) (Λ.maxLeRange (z - p1)) ![a', b'] (PowBoundAddBoundLamSqLeData l J D F)
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h2
    rw [numInProof_6, h2]
  refine ⟨fun κ hκ => ?_, fun b hb => ?_⟩
  · rw [numInProof_6, derivationIdentity_91, hnum]
    refine Ideal.span_le.mpr ?_ (mulMemIdeal_16 _ _ _ _)
    rintro _ ⟨a', b', ha, hb, rfl⟩
    rw [hFinrankLeFactorial]
    refine Ideal.subset_span ⟨z, _, hz, ?_, rfl⟩
    unfold idealAddSubmonoid
    exact Ideal.mem_sup_right (Ideal.subset_span ⟨![a', b'], by simp; omega, rfl⟩)
  · unfold idealAddSubmonoid at hb
    obtain ⟨y, hy, w, hw, rfl⟩ := Submodule.mem_sup.mp hb
    have hE : ∀ c, addSubmonoidMvPowerSeries Λ u (z + γ) c =
        MaxSynthPendingDepthCodisjointIffTheory.mvPowerSeries_20 (fun j => Λ.natDegreeBound (u j)) (MvPolynomial.aeval (Λ.maxLeRange (z + γ))).toRingHom c :=
      fun c => rfl
    rw [hE, map_add]
    have hy0 : MaxSynthPendingDepthCodisjointIffTheory.mvPowerSeries_20 (fun j => Λ.natDegreeBound (u j))
        (MvPolynomial.aeval (Λ.maxLeRange (z + γ))).toRingHom y = 0 := by
      have hle : idealAddSubmonoid_2 Λ ≤ RingHom.ker (MaxSynthPendingDepthCodisjointIffTheory.mvPowerSeries_20 (fun j => Λ.natDegreeBound (u j))
          (MvPolynomial.aeval (Λ.maxLeRange (z + γ))).toRingHom) := by
        rw [idealAddSubmonoid_2, Ideal.span_le]
        rintro _ ⟨i, rfl⟩
        rw [SetLike.mem_coe, RingHom.mem_ker]
        refine valueEqZero_984 _ _ _ (fun j => polynomialEqZero_7 Λ (u j) i) ?_
        exact ringHomKer_10 l Λ (z + γ) matrixInProof_970 _ (Ideal.subset_span ⟨i, rfl⟩)
      exact hle hy
    rw [hy0, zero_add]
    have hmapImpl := Ideal.mem_map_of_mem (MaxSynthPendingDepthCodisjointIffTheory.mvPowerSeries_20 (fun j => Λ.natDegreeBound (u j))
      (MvPolynomial.aeval (Λ.maxLeRange (z + γ))).toRingHom) hw
    rw [Ideal.map_span] at hmapImpl
    refine Ideal.span_le.mpr ?_ hmapImpl
    rintro _ ⟨s, ⟨κ, hκ, rfl⟩, rfl⟩
    rw [← hE, hAlgebraMapMembership, addSubmonoidIdentity_6, hAddIdentity_210]
    refine Ideal.span_le.mpr ?_ (mulMemIdeal_16 _ _ _ _)
    rintro _ ⟨a', b', ha, hb', rfl⟩
    rw [hdA]
    refine Ideal.subset_span ⟨_, ⟨![a', b'], z, by simp; omega, hz, rfl⟩, rfl⟩

end

end IsogenyEstimates.TranscendenceMethod.PderivInvConsZeroZeroTheory

namespace IsogenyEstimates.TranscendenceMethod

theorem leAntisymmIdeal_2 : IsogenyEstimates.TranscendenceMethod.Z.MvPolynomialIdealCondition_11 := by
  intro _ l Λ F D n p J Γ p1 m u hdegImpl huJ hΓ hgen γ hγ
  apply le_antisymm
  · rw [Ideal.span_le]
    rintro _ ⟨b, ⟨κ, z, hκ, hz, rfl⟩, rfl⟩
    exact (PderivInvConsZeroZeroTheory.addLeSpec Λ F D n p J Γ p1 u hdegImpl huJ hΓ hgen γ hγ z hz).1 κ hκ
  · rw [IsogenyEstimates.TranscendenceMethod.Z.idealMvPowerSeries_9, Ideal.span_le]
    rintro _ ⟨z, b, hz, hb, rfl⟩
    exact (PderivInvConsZeroZeroTheory.addLeSpec Λ F D n p J Γ p1 u hdegImpl huJ hΓ hgen γ hγ z hz).2 b hb

end IsogenyEstimates.TranscendenceMethod
