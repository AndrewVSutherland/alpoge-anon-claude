module

public import P.BinaryFormInterpolation.NodePolynomials.PolynomialLcoeff
public import P.BinaryFormInterpolation.NodePolynomials.OfRealMulNonposOfNonposOfNonneg
public import P.BinaryFormInterpolation.NodePolynomials.SumIdentity

@[expose] public section

noncomputable section

namespace ArtinLSeries.NodeInterpolation.NodeIfTrueTheory

open ArithmeticProofFramework ArithmeticProofFramework.ArithmeticGaussianGeometry ArithmeticProofFramework.BinaryForms Matrix Polynomial

variable {A : ArithmeticGaussianGeometry} {k : ℕ} (F : NodeInjInjectiveNodeData A k)

def mvPolynomialInProof_92 (m i : ℕ) (v : Fin k) : Matrix (Fin i) (Fin (2 * F.intermediateFieldFrame) × Fin k) ℤ :=
  Matrix.of fun j p => if p.2 = v ∧ (p.1 : ℕ) = j + m then 1 else 0

theorem matrixEqSel_4 {m i : ℕ} (hmi : m + i = 2 * F.intermediateFieldFrame) (v : Fin k) :
    polyMulMatrix ((Polynomial.X : ℤ[X]) ^ m) i (2 * F.intermediateFieldFrame) * mvPolynomialInProof_92 F m i v =
      selImpl ℤ (fun r : Fin (2 * F.intermediateFieldFrame) => (r, v)) * matrixInProof_362 F m := by
  ext r p
  obtain ⟨j', v'⟩ := p
  simp only [Matrix.mul_apply, polyMulMatrix, mvPolynomialInProof_92, selImpl, matrixInProof_362, Matrix.of_apply, Matrix.diagonal_apply, ← pow_add,
    Polynomial.coeff_X_pow, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  have hr : (r : ℕ) < m + i := by have := r.2; omega
  by_cases h : m ≤ (r : ℕ)
  · rw [Finset.sum_eq_single ⟨(r : ℕ) - m, by omega⟩]
    · simp only [Fin.val_mk, Prod.mk.injEq, Fin.ext_iff]
      split_ifs <;> first | rfl | omega | (exfalso; tauto) | skip
      all_goals omega
    · intro j _ hj
      rw [if_neg]
      intro h'
      exact hj (Fin.ext (by simp only [Fin.val_mk]; omega))
    · intro hh
      exact absurd (Finset.mem_univ _) hh
  · rw [Finset.sum_eq_zero]
    · simp [h]
    · intro j _
      rw [if_neg (by omega)]

theorem matrixIdentity_1243 (b : ℕ) {m i : ℕ} (hmi : m + i = 2 * F.intermediateFieldFrame) (v : Fin k) :
    polyMulMatrix (((F.univErase v).comp (Polynomial.X + Polynomial.C (F.node v))) ^ i) b b *
        (trunc ℤ b i * mvPolynomialInProof_92 F m i v) =
      Matrix.of fun j p => matrixInProof_381 F b m (j, v) p := by
  have htsImpl : trunc ℤ b i * mvPolynomialInProof_92 F m i v =
      Matrix.of fun (a : Fin b) (p : Fin (2 * F.intermediateFieldFrame) × Fin k) => if p.2 = v ∧ (p.1 : ℕ) = a + m then 1 else 0 := by
    ext a p
    obtain ⟨j', v'⟩ := p
    simp only [Matrix.mul_apply, trunc, mvPolynomialInProof_92, Matrix.of_apply, ite_mul, one_mul, zero_mul]
    have hj' : (j' : ℕ) < m + i := by have := j'.2; omega
    by_cases ha : (a : ℕ) < i
    · rw [Finset.sum_eq_single ⟨a, ha⟩]
      · simp
      · intro j _ hj
        rw [if_neg]
        intro h'
        exact hj (Fin.ext (by simp only [Fin.val_mk]; omega))
      · intro hh
        exact absurd (Finset.mem_univ _) hh
    · rw [Finset.sum_eq_zero]
      · rw [if_neg]
        omega
      · intro j _
        rw [if_neg (by omega)]
  rw [htsImpl]
  ext j p
  obtain ⟨j', v'⟩ := p
  simp only [Matrix.mul_apply, polyMulMatrix, matrixInProof_381, Matrix.of_apply, mul_ite, mul_one, mul_zero]
  by_cases hc : v' = v ∧ m ≤ (j' : ℕ)
  · obtain ⟨rfl, hm⟩ := hc
    rw [if_pos ⟨by simp, hm⟩]
    by_cases hb : (j' : ℕ) - m < b
    · rw [Finset.sum_eq_single ⟨(j' : ℕ) - m, hb⟩]
      · simp only [Fin.val_mk]
        rw [if_pos ⟨by simp, by omega⟩, show i = 2 * F.intermediateFieldFrame - m by omega]
      · intro a _ ha
        rw [if_neg]
        intro h'
        exact ha (Fin.ext (by simp only [Fin.val_mk]; omega))
      · intro hh
        exact absurd (Finset.mem_univ _) hh
    · rw [Finset.sum_eq_zero]
      · rw [Polynomial.coeff_mul_X_pow', if_neg]
        have := j.2
        omega
      · intro a _
        rw [if_neg]
        intro h'
        have := a.2
        omega
  · rw [Finset.sum_eq_zero, if_neg]
    · intro h'
      exact hc ⟨h'.1.symm, h'.2⟩
    · intro a _
      rw [if_neg]
      intro h'
      exact hc ⟨h'.1, by omega⟩

theorem matrixEqTrunc_6 (b i : ℕ) : intMatrixCast ℚ (trunc ℤ b i) = trunc ℚ b i := by
  ext a j
  simp only [intMatrixCast, trunc, Matrix.map_apply]
  split_ifs <;> simp

theorem selIdentity_2 {ι κ : Type} [DecidableEq ι] (f : κ → ι) : intMatrixCast ℚ (selImpl ℤ f) = selImpl ℚ f := by
  ext a j
  simp only [intMatrixCast, selImpl, Matrix.map_apply]
  split_ifs <;> simp

theorem matrixIdentity_1199 (m i e : ℕ) :
    intMatrixCast ℚ (polyMulMatrix ((Polynomial.X : ℤ[X]) ^ m) i e) = polyMulMatrix ((Polynomial.X : ℚ[X]) ^ m) i e := by
  rw [show (Polynomial.X : ℚ[X]) ^ m = ((Polynomial.X : ℤ[X]) ^ m).map (Int.castRingHom ℚ) by simp,
    ← BinaryForms.matrixIdentity_66]
  rfl

theorem grpOverLeMul_4 (ℓ : Nat.Primes) {b : ℕ} (hb : 1 ≤ b) (finiteIndexInProof_16 : b ∣ 2 * F.intermediateFieldFrame)
    {B : ℕ → SaturatedFamily A.M} (hB : Antitone B) (hfin : ∀ i, (B i).HasFiniteDegree) {t : ℕ} (ht : t < 2 * F.intermediateFieldFrame / b) :
    (A.realize ℓ (F.subInProof_83 b B) ⊓ SubmoduleSystem.Sub.comap (matrixInProof_385 F (t * b)) ⊥).map (matrixInProof_381 F b (t * b)) ≤
      F.subInProof_137 ℓ (B (2 * F.intermediateFieldFrame - t * b)) b (2 * F.intermediateFieldFrame - t * b) := by
  have hm : t * b + b ≤ 2 * F.intermediateFieldFrame := by
    have h1 : t + 1 ≤ 2 * F.intermediateFieldFrame / b := ht
    calc t * b + b = (t + 1) * b := by ring
      _ ≤ 2 * F.intermediateFieldFrame / b * b := Nat.mul_le_mul_right _ h1
      _ ≤ 2 * F.intermediateFieldFrame := Nat.div_mul_le_self _ _
  have hmi : t * b + (2 * F.intermediateFieldFrame - t * b) = 2 * F.intermediateFieldFrame := by omega
  have hCastSuccIdentity_2 : 2 * F.intermediateFieldFrame - (2 * F.intermediateFieldFrame - t * b) = t * b := by omega
  have hlev : 2 * F.intermediateFieldFrame - t * b ∈ iccImage F.intermediateFieldFrame b := by
    unfold iccImage
    rw [Finset.mem_image]
    refine ⟨2 * F.intermediateFieldFrame / b - t, Finset.mem_Icc.2 ⟨by omega, by omega⟩, ?_⟩
    rw [Nat.sub_mul, Nat.div_mul_cancel finiteIndexInProof_16]
  letI : Module ℤ (A.pl ℓ).T.W := (A.pl ℓ).T.mod
  have hHiLeMul : matrixInProof_362 F (t * b) = 1 - matrixInProof_385 F (t * b) := by
    unfold matrixInProof_362 matrixInProof_385
    rw [← Matrix.diagonal_one, Matrix.diagonal_sub]
    congr 1
    funext q
    split_ifs <;> omega
  rw [SubmoduleSystem.Sub.iffIffConst]
  intro y hy
  obtain ⟨c, hc, rfl⟩ := SubmoduleSystem.Sub.specIffTop.1 hy
  have hc1 : c ∈ (A.realize ℓ (F.subInProof_83 b B)).1 := SubmoduleSystem.Sub.iffIffConst.1 inf_le_left hc
  have hc0 := SubmoduleSystem.Sub.submoduleSystemIffArithmeticAction.1 (SubmoduleSystem.Sub.iffIffConst.1 inf_le_right hc)
  simp only [SubmoduleSystem.Sub.subEqBot_3, Submodule.mem_bot] at hc0
  have hAddBound_17 : arithmeticAction (A.pl ℓ).T.W (matrixInProof_362 F (t * b)) c = c := by
    rw [hHiLeMul, arithmeticActionIdentity_8, arithmeticActionEqEval, hc0, sub_zero]
  unfold NodeInjInjectiveNodeData.subInProof_137
  rw [SubmoduleSystem.Sub.submoduleSystemIff]
  intro v
  rw [SubmoduleSystem.Sub.specIffTop]
  set i := 2 * F.intermediateFieldFrame - t * b with hi
  set d := arithmeticAction (A.pl ℓ).T.W (mvPolynomialInProof_92 F (t * b) i v) c with hSubEqD
  have hInrIdentity : (F.subInProof_83 b B).map (intMatrixCast ℚ (selImpl ℤ fun r : Fin (2 * F.intermediateFieldFrame) => (r, v))) ≤ F.subInProof_46 b B v := by
    rw [selIdentity_2, SubmoduleSystem.Sub.iffIffConst]
    intro x hx
    obtain ⟨z, hz, rfl⟩ := SubmoduleSystem.Sub.selIff.1 hx
    exact (SubmoduleSystem.Sub.submoduleSystemIff.1 hz) v
  have hd : d ∈ (A.realize ℓ ((F.subInProof_46 b B v).comap (polyMulMatrix ((Polynomial.X : ℚ[X]) ^ (2 * F.intermediateFieldFrame - i)) i (2 * F.intermediateFieldFrame)))).1 := by
    have e1 := A.realize_inf_comap ℓ (polyMulMatrix ((Polynomial.X : ℤ[X]) ^ (t * b)) i (2 * F.intermediateFieldFrame)) ⊤ (F.subInProof_46 b B v)
    rw [top_inf_eq, matrixIdentity_1199] at e1
    rw [hCastSuccIdentity_2, e1, SubmoduleSystem.Sub.subMatrixEq]
    refine ⟨?_, ?_⟩
    · have h1 : d ∈ ((A.realize ℓ (F.subInProof_83 b B)).map (mvPolynomialInProof_92 F (t * b) i v)).1 := SubmoduleSystem.Sub.specIffTop.2 ⟨c, hc1, rfl⟩
      exact SubmoduleSystem.Sub.iffIffConst.1 ((A.map_realize_le ℓ _ _).trans ((A.realize ℓ).monotone le_top)) h1
    · apply SubmoduleSystem.Sub.submoduleSystemIffArithmeticAction.2
      rw [hSubEqD, ← arithmeticActionIdentity, matrixEqSel_4 F hmi v, arithmeticActionIdentity, hAddBound_17]
      have h2 : arithmeticAction (A.pl ℓ).T.W (selImpl ℤ fun r : Fin (2 * F.intermediateFieldFrame) => (r, v)) c ∈
          ((A.realize ℓ (F.subInProof_83 b B)).map (selImpl ℤ fun r : Fin (2 * F.intermediateFieldFrame) => (r, v))).1 :=
        SubmoduleSystem.Sub.specIffTop.2 ⟨c, hc1, rfl⟩
      exact SubmoduleSystem.Sub.iffIffConst.1 ((A.map_realize_le ℓ _ _).trans ((A.realize ℓ).monotone hInrIdentity)) h2
  refine ⟨arithmeticAction (A.pl ℓ).T.W (trunc ℤ b i) d, ?_, ?_⟩
  · have h3 : arithmeticAction (A.pl ℓ).T.W (trunc ℤ b i) d ∈ ((A.realize ℓ ((F.subInProof_46 b B v).comap
        (polyMulMatrix ((Polynomial.X : ℚ[X]) ^ (2 * F.intermediateFieldFrame - i)) i (2 * F.intermediateFieldFrame)))).map (trunc ℤ b i)).1 :=
      SubmoduleSystem.Sub.specIffTop.2 ⟨d, hd, rfl⟩
    have h4 := A.map_realize_le ℓ (trunc ℤ b i)
      ((F.subInProof_46 b B v).comap (polyMulMatrix ((Polynomial.X : ℚ[X]) ^ (2 * F.intermediateFieldFrame - i)) i (2 * F.intermediateFieldFrame)))
    rw [matrixEqTrunc_6, NodeInjInjectiveNodeData.comapSubmoduleIdentity_50 F hb finiteIndexInProof_16 hB hfin v hlev] at h4
    exact SubmoduleSystem.Sub.iffIffConst.1 h4 h3
  · rw [hSubEqD, ← arithmeticActionIdentity, ← arithmeticActionIdentity, Matrix.mul_assoc, matrixIdentity_1243 F b hmi v]
    funext j
    simp only [arithmeticActionEqSum, Matrix.of_apply]

end ArtinLSeries.NodeInterpolation.NodeIfTrueTheory
