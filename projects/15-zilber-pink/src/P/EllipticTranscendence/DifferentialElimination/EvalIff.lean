import Mathlib
import P.EllipticTranscendence.AuxiliaryFunctionBounds.DegreeOfLattice
import P.EllipticTranscendence.DifferentialElimination.IsAlgebraicAlgebraMap
import P.EllipticTranscendence.DifferentialElimination.LamBind

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace IsogenyEstimates.TranscendenceMethod.UnusedSimpArgsSumUnivFourTheory

open IsogenyEstimates.TranscendenceMethod IsogenyEstimates.TranscendenceMethod.A MvPolynomial

noncomputable section

abbrev subringInProof_27 : Type := MvPolynomial (Fin 8 ⊕ Fin 9) ℤ

def subringInProof_101 (i : Fin 4) : subringInProof_27 := X (Sum.inl (Fin.castAdd 4 i))

def subringInProof_117 (i : Fin 4) : subringInProof_27 := X (Sum.inl (Fin.natAdd 4 i))

def subringInProof_80 (j : Fin 9) : subringInProof_27 := X (Sum.inr j)

def castAddInProof_2 (i : Fin 4) : Fin 9 := if (i : ℕ) < 2 then 2 else 3

def castAddInProof (i : Fin 4) : Fin 9 := if (i : ℕ) < 2 then 1 else 4

def subringInProof_8 (i : Fin 4) : subringInProof_27 := C 3 * subringInProof_101 i ^ 2 + C 2 * subringInProof_80 (castAddInProof_2 i) * subringInProof_101 i + subringInProof_80 (castAddInProof i)

def derivationInProof_3 (i : Fin 4) : Derivation ℤ subringInProof_27 subringInProof_27 :=
  (C 2 * subringInProof_117 i) • pderiv (Sum.inl (Fin.castAdd 4 i)) + subringInProof_8 i • pderiv (Sum.inl (Fin.natAdd 4 i))

def derivationSubring (v : Fin 4 → ℤ) : Derivation ℤ subringInProof_27 subringInProof_27 := ∑ i, v i • derivationInProof_3 i

def aevalIdentity_3 {K1 : Type} [Field K1] (ι : K1 →+* ℂ) (l1 : K1) (r : Fin 3 → K1) : subringInProof_27 →ₐ[ℤ] addSubmonoidInProof :=
  aeval (Sum.elim (fun k => X k) (fun j => C (ι (periodPair l1 r j))))

lemma castAddNeNatAdd_3 (i j : Fin 4) : Fin.castAdd 4 i ≠ Fin.natAdd 4 j := by
  intro h
  have := congrArg Fin.val h
  simp at this
  omega

lemma natAddNeCastAdd (i j : Fin 4) : Fin.natAdd 4 i ≠ Fin.castAdd 4 j := fun h => castAddNeNatAdd_3 j i h.symm


section Gen

variable {l : ℂ} {Λ : PeriodPairMatrixPrimData l} {ℓ : ℕ} {K1 : Type} [Field K1] [NumberField K1] {ι : K1 →+* ℂ}
  {l1 : K1} {r : Fin 3 → K1}

lemma castAddEq_2 : Λ.traceEqZero 3 = Λ.traceEqZero 2 := by simp [PeriodPairMatrixPrimData.traceEqZero, PeriodPairMatrixPrimData.detEqFromCols]

lemma polynomialEqPow_9 (H : OrderReductionHypotheses Λ ℓ K1 ι l1 r) (i : Fin 4) :
    Polynomial.aeval (nodeInProof i) (Polynomial.derivative (Λ.traceEqZero i)) =
      C 3 * nodeInProof i ^ 2 + C 2 * C (ι (periodPair l1 r (castAddInProof_2 i))) * nodeInProof i + C (ι (periodPair l1 r (castAddInProof i))) := by
  have h01Impl : ∀ j : Fin 4, (j : ℕ) < 2 → Λ.traceEqZero j = IsogenyEstimates.f l := by
    intro j hj
    have : Λ.detEqFromCols j = Λ.L1 := by simp [PeriodPairMatrixPrimData.detEqFromCols, hj]
    simp only [PeriodPairMatrixPrimData.traceEqZero, this, Λ.sInfExp]
  have hf : ∀ j, Polynomial.aeval (nodeInProof j) (Polynomial.derivative (IsogenyEstimates.f l)) =
      C 3 * nodeInProof j ^ 2 + C 2 * C (-(1 + l)) * nodeInProof j + C l := by
    intro j
    simp only [IsogenyEstimates.f, Polynomial.derivative_mul, Polynomial.derivative_sub, Polynomial.derivative_X,
      Polynomial.derivative_one, Polynomial.derivative_C, map_add, map_mul, map_sub,
      Polynomial.aeval_X, Polynomial.aeval_C, map_one, sub_zero, MvPolynomial.algebraMap_eq, map_neg]
    simp only [C_mul, C_add, C_1, C_neg, map_ofNat]
    ring
  have hg : ∀ j, Polynomial.aeval (nodeInProof j) (Polynomial.derivative (Λ.traceEqZero 2)) =
      C 3 * nodeInProof j ^ 2 + C 2 * C (ι (-(r 0 + r 1 + r 2))) * nodeInProof j +
        C (ι (r 0 * r 1 + r 0 * r 2 + r 1 * r 2)) := by
    intro j
    rw [H.hg, Fin.prod_univ_three]
    simp only [Polynomial.derivative_mul, Polynomial.derivative_sub, Polynomial.derivative_X,
      Polynomial.derivative_C, map_add, map_mul, map_sub, Polynomial.aeval_X, Polynomial.aeval_C,
      sub_zero, MvPolynomial.algebraMap_eq, map_neg, map_one]
    simp only [C_mul, C_add, C_neg, map_ofNat]
    ring
  fin_cases i
  · rw [show ((⟨0, by decide⟩ : Fin 4)) = 0 from rfl, h01Impl 0 (by decide), hf]
    simp [castAddInProof_2, castAddInProof, periodPair, H.hl]
  · rw [show ((⟨1, by decide⟩ : Fin 4)) = 1 from rfl, h01Impl 1 (by decide), hf]
    simp [castAddInProof_2, castAddInProof, periodPair, H.hl]
  · rw [show ((⟨2, by decide⟩ : Fin 4)) = 2 from rfl, hg]
    simp [castAddInProof_2, castAddInProof, periodPair]
  · rw [show ((⟨3, by decide⟩ : Fin 4)) = 3 from rfl, castAddEq_2, hg]
    simp [castAddInProof_2, castAddInProof, periodPair]

end Gen

lemma sumIdentity_224 {R A M : Type} [CommSemiring R] [CommSemiring A] [AddCommMonoid M] [Algebra R A]
    [Module A M] [Module R M] {κ : Type} (s : Finset κ) (D : κ → Derivation R A M) (a : A) :
    (∑ i ∈ s, D i) a = ∑ i ∈ s, D i a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih => simp [Finset.sum_insert hx, ih]

section castAddInProof_14

variable {l : ℂ} {Λ : PeriodPairMatrixPrimData l} {ℓ : ℕ} {K1 : Type} [Field K1] [NumberField K1] {ι : K1 →+* ℂ}
  {l1 : K1} {r : Fin 3 → K1}

lemma derivationSubringEqSubring_2 (v : Fin 4 → ℤ) (i : Fin 4) : derivationSubring v (subringInProof_101 i) = C (v i) * (C 2 * subringInProof_117 i) := by
  fin_cases i <;> simp [derivationSubring, derivationInProof_3, subringInProof_101, sumIdentity_224, Fin.sum_univ_four, pderiv_X, Pi.single_apply,
    smul_eq_C_mul, zsmul_eq_mul] <;> ring

lemma derivationSubringEqMul (v : Fin 4 → ℤ) (i : Fin 4) : derivationSubring v (subringInProof_117 i) = C (v i) * subringInProof_8 i := by
  fin_cases i <;> simp [derivationSubring, derivationInProof_3, subringInProof_117, sumIdentity_224, Fin.sum_univ_four, pderiv_X, Pi.single_apply,
    smul_eq_C_mul, zsmul_eq_mul] <;> ring

lemma derivationSubringEqZero (v : Fin 4 → ℤ) (j : Fin 9) : derivationSubring v (subringInProof_80 j) = 0 := by
  simp [derivationSubring, derivationInProof_3, subringInProof_80, sumIdentity_224, Fin.sum_univ_four, pderiv_X, Pi.single_apply]

lemma mulIdentity_1383 (w : Fin 4 → ℂ) (i : Fin 4) : Λ.natDegreeBound w (nodeInProof i) = w i • (2 * eisensteinSeriesUpperHalfPlane i) := by
  fin_cases i <;> simp [PeriodPairMatrixPrimData.natDegreeBound, PeriodPairMatrixPrimData.derivationAddSubmonoid, nodeInProof, sumIdentity_224, Fin.sum_univ_four, pderiv_X, Pi.single_apply]

lemma polynomialIdentity_204 (w : Fin 4 → ℂ) (i : Fin 4) :
    Λ.natDegreeBound w (eisensteinSeriesUpperHalfPlane i) = w i • Polynomial.aeval (nodeInProof i) (Polynomial.derivative (Λ.traceEqZero i)) := by
  fin_cases i <;> simp [PeriodPairMatrixPrimData.natDegreeBound, PeriodPairMatrixPrimData.derivationAddSubmonoid, eisensteinSeriesUpperHalfPlane, sumIdentity_224, Fin.sum_univ_four, pderiv_X, Pi.single_apply]

lemma polynomialIdentity_13 (w : Fin 4 → ℂ) (c : ℂ) : Λ.natDegreeBound w (C c) = 0 := by
  rw [← MvPolynomial.algebraMap_eq]
  exact Derivation.map_algebraMap _ _

end castAddInProof_14

section ApprSubringCondition

variable {l : ℂ} {Λ : PeriodPairMatrixPrimData l} {ℓ : ℕ} {K1 : Type} [Field K1] [NumberField K1] {ι : K1 →+* ℂ}
  {l1 : K1} {r : Fin 3 → K1}

lemma addSubmonoidIdentity_4 (a : ℤ) : ((a : addSubmonoidInProof)) = C (a : ℂ) := (map_intCast (C : ℂ →+* addSubmonoidInProof) a).symm

omit [NumberField K1] in
lemma aevalIdentityIdentity_101 (k : Fin 8) : aevalIdentity_3 ι l1 r (X (Sum.inl k)) = X k := by simp [aevalIdentity_3]

omit [NumberField K1] in
lemma aevalIdentityIdentity_142 (j : Fin 9) : aevalIdentity_3 ι l1 r (X (Sum.inr j)) = C (ι (periodPair l1 r j)) := by simp [aevalIdentity_3]

lemma castAddEqNatAdd (k : Fin 8) : (∃ i : Fin 4, k = Fin.castAdd 4 i) ∨ ∃ i : Fin 4, k = Fin.natAdd 4 i := by
  fin_cases k <;> decide

omit [NumberField K1] in
lemma aevalIdentityIdentity_140 (a : ℤ) : aevalIdentity_3 ι l1 r (C a) = C (a : ℂ) := by
  rw [aevalIdentity_3, aeval_C, eq_intCast, addSubmonoidIdentity_4]

lemma aevalIdentityIdentity_104 (H : OrderReductionHypotheses Λ ℓ K1 ι l1 r) (v : Fin 4 → ℤ) (s : Fin 8 ⊕ Fin 9) :
    aevalIdentity_3 ι l1 r (derivationSubring v (X s)) = Λ.natDegreeBound (fun i => (v i : ℂ)) (aevalIdentity_3 ι l1 r (X s)) := by
  rcases s with k | j
  · rcases castAddEqNatAdd k with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · change aevalIdentity_3 ι l1 r (derivationSubring v (subringInProof_101 i)) = Λ.natDegreeBound _ (aevalIdentity_3 ι l1 r (subringInProof_101 i))
      have hx : aevalIdentity_3 ι l1 r (subringInProof_101 i) = nodeInProof i := by simp [aevalIdentity_3, subringInProof_101, nodeInProof]
      rw [derivationSubringEqSubring_2, hx, mulIdentity_1383]
      simp [aevalIdentity_3, subringInProof_117, eisensteinSeriesUpperHalfPlane, smul_eq_C_mul, aevalIdentityIdentity_140]
    · change aevalIdentity_3 ι l1 r (derivationSubring v (subringInProof_117 i)) = Λ.natDegreeBound _ (aevalIdentity_3 ι l1 r (subringInProof_117 i))
      have hy : aevalIdentity_3 ι l1 r (subringInProof_117 i) = eisensteinSeriesUpperHalfPlane i := by simp [aevalIdentity_3, subringInProof_117, eisensteinSeriesUpperHalfPlane]
      rw [derivationSubringEqMul, hy, polynomialIdentity_204, polynomialEqPow_9 H]
      simp [aevalIdentity_3, subringInProof_8, subringInProof_101, subringInProof_80, nodeInProof, smul_eq_C_mul, aevalIdentityIdentity_140, map_ofNat]
      ring
  · change aevalIdentity_3 ι l1 r (derivationSubring v (subringInProof_80 j)) = Λ.natDegreeBound _ (aevalIdentity_3 ι l1 r (subringInProof_80 j))
    have hz : aevalIdentity_3 ι l1 r (subringInProof_80 j) = C (ι (periodPair l1 r j)) := by simp [aevalIdentity_3, subringInProof_80]
    rw [derivationSubringEqZero, map_zero, hz, polynomialIdentity_13]

lemma aevalIdentityIdentity_129 (H : OrderReductionHypotheses Λ ℓ K1 ι l1 r) (v : Fin 4 → ℤ) (P : subringInProof_27) :
    aevalIdentity_3 ι l1 r (derivationSubring v P) = Λ.natDegreeBound (fun i => (v i : ℂ)) (aevalIdentity_3 ι l1 r P) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    have e : (C a : subringInProof_27) = algebraMap ℤ subringInProof_27 a := rfl
    rw [e, Derivation.map_algebraMap, map_zero, ← e, aevalIdentityIdentity_140, polynomialIdentity_13]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p s hp =>
    simp only [Derivation.leibniz, smul_eq_mul, map_add, map_mul, hp, aevalIdentityIdentity_104 H v s]

lemma aevalIdentityIdentity_99 (H : OrderReductionHypotheses Λ ℓ K1 ι l1 r) (v : Fin 4 → ℤ) (k : ℕ) (P : subringInProof_27) :
    aevalIdentity_3 ι l1 r ((⇑(derivationSubring v))^[k] P) = (⇑(Λ.natDegreeBound (fun i => (v i : ℂ))))^[k] (aevalIdentity_3 ι l1 r P) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', aevalIdentityIdentity_129 H, ih]

def inrInl_15 : Fin 4 → Fin 8 ⊕ Fin 9 := fun i => Sum.inl (Fin.castAdd 4 i)

lemma aevalIdentityEqMvPolynomial_6 (F : MvPolynomial (Fin 4) ℤ) :
    aevalIdentity_3 ι l1 r (rename inrInl_15 F) = mvPolynomialAddSubmonoid (MvPolynomial.map (Int.castRingHom ℂ) F) := by
  induction F using MvPolynomial.induction_on with
  | C a => simp [aevalIdentityIdentity_140, mvPolynomialAddSubmonoid]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p s hp =>
    rw [map_mul, map_mul, map_mul, map_mul, hp, rename_X, map_X, inrInl_15, aevalIdentityIdentity_101]
    simp [mvPolynomialAddSubmonoid]

lemma aevalIdentity_896 (P : subringInProof_27) :
    aeval Λ.valuationBound_7 (aevalIdentity_3 ι l1 r P) = aeval (Sum.elim Λ.valuationBound_7 (fun j => ι (periodPair l1 r j))) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [aevalIdentityIdentity_140]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p s hp =>
    rw [map_mul, map_mul, map_mul, hp]
    rcases s with k | j
    · rw [aevalIdentityIdentity_101, aeval_X, aeval_X]; rfl
    · rw [aevalIdentityIdentity_142, aeval_C, aeval_X]; rfl

end ApprSubringCondition

section ThetaNullHeight

variable {l : ℂ} {Λ : PeriodPairMatrixPrimData l} {ℓ : ℕ} {K1 : Type} [Field K1] [NumberField K1] {ι : K1 →+* ℂ}
  {l1 : K1} {r : Fin 3 → K1}

lemma derivWeierstrassPEqZero_7 (L : PeriodPair) (w : ℂ) (hw : w ∈ L.lattice) :
    L.derivWeierstrassP (w / 2) = 0 := by
  have h1 := L.derivWeierstrassP_sub_coe (w / 2) ⟨w, hw⟩
  have h2 := L.derivWeierstrassP_neg (w / 2)
  have e : w / 2 - w = -(w / 2) := by ring
  simp only at h1
  rw [e, h2] at h1
  linear_combination (-1 / 2 : ℂ) * h1

lemma periodPairEqPolynomial (L : PeriodPair) (c w : ℂ) (hw : w ∈ L.lattice) (hn : w / 2 ∉ L.lattice) :
    (lIdentity L c).eval (L.weierstrassP (w / 2) - c / 3) = 0 := by
  have h := L.derivWeierstrassP_sq (w / 2) hn
  rw [derivWeierstrassPEqZero_7 L w hw] at h
  simp only [lIdentity, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X,
    Polynomial.eval_C, Polynomial.eval_mul]
  linear_combination (-1 / 4 : ℂ) * h

lemma latticeMembership_2 (i : Fin 4) : Λ.periodPair_14 i ∈ (Λ.detEqFromCols i).lattice ∧ Λ.periodPair_14 i / 2 ∉ (Λ.detEqFromCols i).lattice := by
  fin_cases i <;>
    simp [PeriodPairMatrixPrimData.periodPair_14, PeriodPairMatrixPrimData.detEqFromCols, PeriodPair.ω₁_mem_lattice, PeriodPair.ω₂_mem_lattice,
      PeriodPair.ω₁_div_two_notMem_lattice, PeriodPair.ω₂_div_two_notMem_lattice]

lemma valuationBoundEqZero_3 (i : Fin 4) : Λ.valuationBound_7 (Fin.natAdd 4 i) = 0 := by
  simp only [PeriodPairMatrixPrimData.valuationBound_7, PeriodPairMatrixPrimData.maxLeRange, Fin.addCases_right, PeriodPairMatrixPrimData.derivWeierstrassPInProof]
  rw [derivWeierstrassPEqZero_7 _ _ (latticeMembership_2 i).1, zero_div]

lemma evalEqZero_189 (i : Fin 4) : (Λ.traceEqZero i).eval (Λ.valuationBound_7 (Fin.castAdd 4 i)) = 0 := by
  simp only [PeriodPairMatrixPrimData.valuationBound_7, PeriodPairMatrixPrimData.maxLeRange, Fin.addCases_left, PeriodPairMatrixPrimData.inlEqValueNonpos, PeriodPairMatrixPrimData.traceEqZero]
  exact periodPairEqPolynomial _ _ _ (latticeMembership_2 i).1 (latticeMembership_2 i).2

def CastAddCondition (s : MvPolynomial (Fin 9) ℤ) : Prop := s = 0 ∨ ∃ j, s = X j

lemma valuationBoundEqAeval (H : OrderReductionHypotheses Λ ℓ K1 ι l1 r) (i : Fin 4) :
    ∃ s : MvPolynomial (Fin 9) ℤ, CastAddCondition s ∧ Λ.valuationBound_7 (Fin.castAdd 4 i) = ι (aeval (periodPair l1 r) s) := by
  have hr := evalEqZero_189 (Λ := Λ) i
  set x := Λ.valuationBound_7 (Fin.castAdd 4 i)
  by_cases hi : (i : ℕ) < 2
  · have hf : Λ.traceEqZero i = IsogenyEstimates.f l := by
      have : Λ.detEqFromCols i = Λ.L1 := by simp [PeriodPairMatrixPrimData.detEqFromCols, hi]
      simp only [PeriodPairMatrixPrimData.traceEqZero, this, Λ.sInfExp]
    rw [hf] at hr
    simp only [IsogenyEstimates.f, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_one, Polynomial.eval_C, mul_eq_zero, sub_eq_zero] at hr
    rcases hr with (h | h) | h
    · exact ⟨0, Or.inl rfl, by simp [h]⟩
    · exact ⟨X 0, Or.inr ⟨0, rfl⟩, by simp [h, periodPair]⟩
    · exact ⟨X 1, Or.inr ⟨1, rfl⟩, by simp [h, periodPair, H.hl]⟩
  · have hf : Λ.traceEqZero i = Λ.traceEqZero 2 := by
      have h1 : Λ.detEqFromCols i = Λ.L2 := by simp [PeriodPairMatrixPrimData.detEqFromCols, hi]
      have h2 : Λ.detEqFromCols 2 = Λ.L2 := by simp [PeriodPairMatrixPrimData.detEqFromCols]
      simp only [PeriodPairMatrixPrimData.traceEqZero, h1, h2]
    rw [hf, H.hg, Polynomial.eval_prod, Fin.prod_univ_three] at hr
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, mul_eq_zero,
      sub_eq_zero] at hr
    rcases hr with (h | h) | h
    · exact ⟨X 6, Or.inr ⟨6, rfl⟩, by simp [h, periodPair]⟩
    · exact ⟨X 7, Or.inr ⟨7, rfl⟩, by simp [h, periodPair]⟩
    · exact ⟨X 8, Or.inr ⟨8, rfl⟩, by simp [h, periodPair]⟩

end ThetaNullHeight

section castAddInProof_10

variable {l : ℂ} {Λ : PeriodPairMatrixPrimData l} {ℓ : ℕ} {K1 : Type} [Field K1] [NumberField K1] {ι : K1 →+* ℂ}
  {l1 : K1} {r : Fin 3 → K1}

def evalIff_4 (Λ : PeriodPairMatrixPrimData l) (a : ℕ) : Fin 4 → ℤ :=
  ![Λ.M 0 0 + a * Λ.M 0 1, Λ.M 1 0 + a * Λ.M 1 1, 1, a]

lemma mvPolynomialIffArithmeticAction (a : ℕ) : Λ.w1Impl + (a : ℂ) • Λ.w2Impl = fun i => ((evalIff_4 Λ a i : ℤ) : ℂ) := by
  funext i
  fin_cases i <;> simp [PeriodPairMatrixPrimData.w1Impl, PeriodPairMatrixPrimData.w2Impl, PeriodPairMatrixPrimData.continuousMultilinearMap, evalIff_4]

lemma aevalIdentity_648 {σ : Type} (x : σ → K1) (Q : MvPolynomial σ ℤ) :
    ι (aeval x Q) = aeval (fun j => ι (x j)) Q := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p s hp => simp only [map_mul, hp, aeval_X]

theorem mvPolynomialEqAeval_8 (H : OrderReductionHypotheses Λ ℓ K1 ι l1 r) (F : MvPolynomial (Fin 4) ℤ) (a k : ℕ) :
    ∃ lam : Fin 8 ⊕ Fin 9 → MvPolynomial (Fin 9) ℤ, (∀ s, CastAddCondition (lam s)) ∧
      gam Λ F a k = ι (aeval (periodPair l1 r) (bind₁ lam ((⇑(derivationSubring (evalIff_4 Λ a)))^[k] (rename inrInl_15 F)))) := by
  choose selImpl hInrIdentity hvalImpl using valuationBoundEqAeval H
  let lx : Fin (4 + 4) → MvPolynomial (Fin 9) ℤ := Fin.addCases selImpl (fun _ => 0)
  let lam : Fin 8 ⊕ Fin 9 → MvPolynomial (Fin 9) ℤ := Sum.elim lx X
  have hx : ∀ k : Fin 8, Sum.elim Λ.valuationBound_7 (fun j => ι (periodPair l1 r j)) (Sum.inl k) =
      aeval (fun j => ι (periodPair l1 r j)) (lam (Sum.inl k)) := by
    intro k
    rcases castAddEqNatAdd k with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · simp only [Sum.elim_inl, lam, lx, Fin.addCases_left]
      rw [hvalImpl i, aevalIdentity_648]
    · simp only [Sum.elim_inl, lam, lx, Fin.addCases_right, map_zero]
      exact valuationBoundEqZero_3 i
  refine ⟨lam, ?_, ?_⟩
  · rintro (k | j)
    · rcases castAddEqNatAdd k with ⟨i, rfl⟩ | ⟨i, rfl⟩
      · simp only [Sum.elim_inl, lam, lx, Fin.addCases_left]
        exact hInrIdentity i
      · simp only [Sum.elim_inl, lam, lx, Fin.addCases_right]
        exact Or.inl rfl
    · exact Or.inr ⟨j, rfl⟩
  · unfold gam
    rw [mvPolynomialIffArithmeticAction, ← aevalIdentityEqMvPolynomial_6 (ι := ι) (l1 := l1) (r := r), ← aevalIdentityIdentity_99 H, aevalIdentity_896, aevalIdentity_648,
      aeval_bind₁]
    have e : Sum.elim Λ.valuationBound_7 (fun j => ι (periodPair l1 r j)) =
        fun s => aeval (fun j => ι (periodPair l1 r j)) (lam s) := by
      funext s
      rcases s with k | j
      · exact hx k
      · simp [lam]
    rw [e]

end castAddInProof_10

end

end IsogenyEstimates.TranscendenceMethod.UnusedSimpArgsSumUnivFourTheory
