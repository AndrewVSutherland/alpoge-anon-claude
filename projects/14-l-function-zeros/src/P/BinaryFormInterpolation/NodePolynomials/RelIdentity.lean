module

public import P.BinaryFormInterpolation.NodePolynomials.NodePolynomial
public import P.BinaryFormInterpolation.NodePolynomials.RelEqENNReal2
public import P.GaloisGaussianGeometry.BaseGeometryExistence.RelEqPadicValInt

@[expose] public section

noncomputable section

namespace ArtinLSeries.NodeInterpolation

open ArithmeticProofFramework ArithmeticProofFramework.ArithmeticGaussianGeometry ArithmeticProofFramework.BinaryForms Matrix Polynomial
open scoped ENNReal

variable {A : ArithmeticGaussianGeometry} {ι κ : Type} [Fintype ι] [Fintype κ]

theorem submoduleSystemSubLe_8 (ℓ : Nat.Primes) {P : Matrix κ ι ℤ} (hP : Function.Injective P.mulVec)
    {S S' : A.M.Sub ι} (h : S' ≤ S) : A.localImageDefectENNReal ℓ P S' ≤ A.localImageDefectENNReal ℓ P S := by
  classical
  have hkerImpl : S ⊓ SubmoduleSystem.Sub.comap (intMatrixCast ℚ P) ⊥ = ⊥ := by
    have hb : A.realize ℓ (S ⊓ SubmoduleSystem.Sub.comap (intMatrixCast ℚ P) ⊥) = ⊥ := by
      rw [ArithmeticGaussianGeometry.submoduleSystemIdentity_4 ℓ P S]
      exact ArithmeticProofFramework.EvalIdentityCastNeZeroCondition.comapSubmoduleEqBot_6 A ℓ hP (A.isPure_and_localRank_eq_rank ℓ S).1.1
    have hlg : FiniteMassSubmoduleSystem.rank (S ⊓ SubmoduleSystem.Sub.comap (intMatrixCast ℚ P) ⊥) = 0 := by
      rw [← (A.isPure_and_localRank_eq_rank ℓ _).2, hb]
      exact ((A.pl ℓ).T.subEqZero_3 (ι := ι)).2
    by_contra hNeInProof
    have hlt := FiniteMassSubmoduleSystem.strictMono_rank (bot_lt_iff_ne_bot.mpr hNeInProof)
    rw [FiniteMassSubmoduleSystem.rank_bot, hlg] at hlt
    exact lt_irrefl _ hlt
  have hS : S ⊓ (S' ⊔ SubmoduleSystem.Sub.comap (intMatrixCast ℚ P) ⊥) = S' := by
    rw [inf_comm, sup_inf_assoc_of_le _ h, inf_comm, hkerImpl, sup_bot_eq]
  have key : (A.realize ℓ S).map P ⊓ A.realize ℓ (S'.map (intMatrixCast ℚ P)) = (A.realize ℓ S').map P := by
    rw [← SubmoduleSystem.Sub.comapSubmoduleIdentity_2, ← A.realize_inf_comap ℓ P S (S'.map (intMatrixCast ℚ P)), SubmoduleSystem.Sub.algebraMapEqI, hS]
  have hm : A.realize ℓ (S'.map (intMatrixCast ℚ P)) ≤ A.realize ℓ (S.map (intMatrixCast ℚ P)) :=
    (A.realize ℓ).monotone (SubmoduleSystem.Sub.monoIdentity _ h)
  have hle := MeasuredSubmoduleSystem.relBound_7 _ (A.realize ℓ (S.map (intMatrixCast ℚ P))) ((A.realize ℓ S).map P)
    (A.realize ℓ (S'.map (intMatrixCast ℚ P)))
  rw [inf_eq_right.mpr hm, key] at hle
  exact hle

theorem relEqENNReal_30 (ℓ : Nat.Primes) {b : ℕ} {J : A.M.Sub (Fin b)}
    (hJImpl : (J.map (intMatrixCast ℚ (polyMulMatrix (Polynomial.X : ℤ[X]) b b)) : A.M.Sub (Fin b)) ≤ J) {f : ℤ[X]}
    (hf : f.coeff 0 ≠ 0) :
    (A.pl ℓ).T.rel (A.realize ℓ J) ((A.realize ℓ J).map (polyMulMatrix f b b)) =
      ENNReal.ofReal (padicValInt ℓ (f.coeff 0) * FiniteMassSubmoduleSystem.rank J) :=
  Loc.PolyCoeffCZeroTheory.relEqENNReal_41 ℓ hJImpl hf

theorem relBound_53 (T : ClosedSubmoduleSystem) {I J : T.Sub ι} (hI : I ∈ T.C ι) (hJImpl : J ∈ T.C ι) (h : I ≤ J) (e : ℕ) :
    T.rel J (I ⊔ T.scale e J) ≤ e * T.rel J (I ⊔ T.scale 1 J) := by
  classical
  induction e with
  | zero =>
    simp only [Nat.cast_zero, zero_mul, nonpos_iff_eq_zero]
    rw [T.sIdentity hJImpl, sup_eq_right.mpr h]
    exact T.rel_eq_zero_of_le le_rfl
  | succ n ih =>
    push_cast
    have hle : I ⊔ T.scale ((n : ℝ) + 1) J ≤ I ⊔ T.scale (n : ℝ) J :=
      sup_le_sup_left (T.subAddCancelSubNonnegLe (by linarith) hJImpl) I
    have hIdealEqBy_2 : I ⊔ T.scale (n : ℝ) J ≤ J := sup_le h (T.scale_le _ (Nat.cast_nonneg n) J hJImpl)
    rw [T.rel_add hle hIdealEqBy_2]
    have e1 : T.rel (I ⊔ T.scale (n : ℝ) J) (I ⊔ T.scale ((n : ℝ) + 1) J) =
        T.rel (T.scale (n : ℝ) J) (I ⊔ T.scale ((n : ℝ) + 1) J) := by
      have e0 := T.rel_map (1 : Matrix ι ι ℤ) (T.scale (n : ℝ) J) (I ⊔ T.scale ((n : ℝ) + 1) J)
      rw [SubmoduleSystem.Sub.matrixEqS, SubmoduleSystem.Sub.comapIffValuation_4] at e0
      rw [← e0]
      congr 1
      exact le_antisymm (sup_le (le_sup_of_le_right le_sup_left) le_sup_left) (sup_le le_sup_right hle)
    have hAevalEqPow : T.scale (n : ℝ) (I ⊔ T.scale 1 J) ≤ I ⊔ T.scale ((n : ℝ) + 1) J := by
      rw [T.supMemHSEq _ hI (T.scale_mem_C 1 J hJImpl), ← T.singleEqMul _ _ hJImpl]
      exact sup_le_sup_right (T.scale_le _ (Nat.cast_nonneg n) I hI) _
    have step : T.rel (I ⊔ T.scale (n : ℝ) J) (I ⊔ T.scale ((n : ℝ) + 1) J) ≤ T.rel J (I ⊔ T.scale 1 J) := by
      rw [e1, ← T.relEqENNReal (n : ℝ) hJImpl (Sublattice.sup_mem hI (T.scale_mem_C 1 J hJImpl))]
      calc T.rel (T.scale (n : ℝ) J) (I ⊔ T.scale ((n : ℝ) + 1) J)
          ≤ T.rel (T.scale (n : ℝ) J) (T.scale (n : ℝ) (I ⊔ T.scale 1 J)) +
            T.rel (T.scale (n : ℝ) (I ⊔ T.scale 1 J)) (I ⊔ T.scale ((n : ℝ) + 1) J) := MeasuredSubmoduleSystem.relBound_2 _ _ _ _
        _ = T.rel (T.scale (n : ℝ) J) (T.scale (n : ℝ) (I ⊔ T.scale 1 J)) := by rw [T.rel_eq_zero_of_le hAevalEqPow, add_zero]
    calc T.rel J (I ⊔ T.scale (n : ℝ) J) + T.rel (I ⊔ T.scale (n : ℝ) J) (I ⊔ T.scale ((n : ℝ) + 1) J)
        ≤ n * T.rel J (I ⊔ T.scale 1 J) + T.rel J (I ⊔ T.scale 1 J) := add_le_add ih step
      _ = ((n : ℝ≥0∞) + 1) * T.rel J (I ⊔ T.scale 1 J) := by ring

theorem relEqENNReal_42 (T : ClosedSubmoduleSystem) {I J : T.Sub ι} (hI : T.IsPure I) (hJImpl : T.IsPure J) (h : I ≤ J) :
    T.rel J (I ⊔ T.scale 1 J) = ENNReal.ofReal (T.localRank J - T.localRank I) := by
  classical
  have hJ1 := hJImpl.relEqENNReal (t := 1) zero_le_one
  have hI1 := hI.relEqENNReal (t := 1) zero_le_one
  rw [one_mul] at hJ1 hI1
  have haddImpl := T.rel_add (le_sup_right : T.scale 1 J ≤ I ⊔ T.scale 1 J) (sup_le h (T.scale_le 1 zero_le_one J hJImpl.1))
  have e2 : T.rel (I ⊔ T.scale 1 J) (T.scale 1 J) = T.rel I (T.scale 1 I) := by
    have e0 := T.rel_map (1 : Matrix ι ι ℤ) I (T.scale 1 J)
    rw [SubmoduleSystem.Sub.matrixEqS, SubmoduleSystem.Sub.comapIffValuation_4] at e0
    rw [e0, ← T.rel_inf I (T.scale 1 J)]
    congr 1
    rw [← hJImpl.2.2 1 zero_le_one, ← hI.2.2 1 zero_le_one, ← inf_assoc, inf_eq_left.mpr h]
  rw [hJ1, e2, hI1] at haddImpl
  have hrk : 0 ≤ T.localRank I := ENNReal.toReal_nonneg
  rw [ENNReal.ofReal_sub _ hrk, haddImpl, ENNReal.add_sub_cancel_right ENNReal.ofReal_ne_top]

theorem relEqENNReal_33 (T : ClosedSubmoduleSystem) {I J : T.Sub ι} (hI : I ∈ T.C ι) (hJImpl : T.IsPure J) (h : I ≤ J) :
    T.rel J (I ⊔ T.scale 1 J) = ENNReal.ofReal (T.localRank J - T.localRank I) := by
  classical
  have hJ1 := hJImpl.relEqENNReal (t := 1) zero_le_one
  rw [one_mul] at hJ1
  have haddImpl := T.rel_add (le_sup_right : T.scale 1 J ≤ I ⊔ T.scale 1 J) (sup_le h (T.scale_le 1 zero_le_one J hJImpl.1))
  have e2 : T.rel (I ⊔ T.scale 1 J) (T.scale 1 J) = T.rel I (T.scale 1 (T.o.pow ι)) := by
    have e0 := T.rel_map (1 : Matrix ι ι ℤ) I (T.scale 1 J)
    rw [SubmoduleSystem.Sub.matrixEqS, SubmoduleSystem.Sub.comapIffValuation_4] at e0
    rw [e0, ← T.rel_inf I (T.scale 1 J), ← T.rel_inf I (T.scale 1 (T.o.pow ι))]
    congr 1
    rw [← hJImpl.2.2 1 zero_le_one, ← inf_assoc, inf_eq_left.mpr h]
  rw [hJ1, e2] at haddImpl
  have hNeInProof : T.rel I (T.scale 1 (T.o.pow ι)) ≠ ⊤ := fun ht =>
    ENNReal.ofReal_ne_top (haddImpl.trans (by rw [ht]; exact add_top _))
  have hrk : ENNReal.ofReal (T.localRank I) = T.rel I (T.scale 1 (T.o.pow ι)) := ENNReal.ofReal_toReal hNeInProof
  have hENNRealIdentity_5 : 0 ≤ T.localRank I := ENNReal.toReal_nonneg
  rw [ENNReal.ofReal_sub _ hENNRealIdentity_5, haddImpl, hrk, ENNReal.add_sub_cancel_right hNeInProof]

theorem polynomialEqProd {σ : Type} [Fintype σ] (ddImpl : σ → ℤ) (hd : ∀ s, ddImpl s ≠ 0) (n : σ → ℕ)
    (b : ℕ) : ∃ f' : ℤ[X], ∀ i < b,
      ((∏ s, (Polynomial.X + Polynomial.C (ddImpl s)) ^ n s) * f').coeff i =
        if i = 0 then ∏ s, ddImpl s ^ (n s + b) else 0 := by
  classical
  set q := Ideal.Quotient.mk (Ideal.span {(Polynomial.X : ℤ[X]) ^ b}) with hq
  have hx : q (Polynomial.X ^ b) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
  have hs : ∀ s, q ((Polynomial.X + Polynomial.C (ddImpl s)) ^ n s) ∣ q (Polynomial.C (ddImpl s ^ (n s + b))) := by
    intro s
    have hmem : (q (Polynomial.X + Polynomial.C (ddImpl s)) + -q Polynomial.X) ^ (n s + b) ∈
        Ideal.span {q ((Polynomial.X + Polynomial.C (ddImpl s)) ^ n s)} := by
      apply Ideal.add_pow_mem_of_pow_mem_of_le (m := n s) (n := b)
      · rw [← map_pow]
        exact Ideal.mem_span_singleton_self _
      · rw [neg_pow, ← map_pow q, hx, mul_zero]
        exact Ideal.zero_mem _
      · omega
    rw [Ideal.mem_span_singleton] at hmem
    convert hmem using 1
    rw [← map_neg, ← map_add, ← map_pow]
    congr 1
    rw [map_pow]
    ring
  obtain ⟨w, hw⟩ : q (∏ s, (Polynomial.X + Polynomial.C (ddImpl s)) ^ n s) ∣
      q (Polynomial.C (∏ s, ddImpl s ^ (n s + b))) := by
    rw [map_prod q, map_prod Polynomial.C, map_prod q]
    exact Finset.prod_dvd_prod_of_dvd _ _ fun s _ => hs s
  obtain ⟨f', rfl⟩ := Ideal.Quotient.mk_surjective w
  refine ⟨f', fun i hi => ?_⟩
  have hmem := Ideal.Quotient.eq.mp (show q ((∏ s, (Polynomial.X + Polynomial.C (ddImpl s)) ^ n s) * f') =
      q (Polynomial.C (∏ s, ddImpl s ^ (n s + b))) by rw [map_mul]; exact hw.symm)
  rw [Ideal.mem_span_singleton, Polynomial.X_pow_dvd_iff] at hmem
  have hi' := hmem i hi
  rw [Polynomial.coeff_sub, Polynomial.coeff_C, sub_eq_zero] at hi'
  exact hi'

theorem relIdentity_8 (T : ClosedSubmoduleSystem) {A' B : T.Sub ι} (hA : A' ∈ T.C ι) (hB : B ∈ T.C ι) (h : B ≤ A')
    (r : Matrix κ ι ℤ) :
    T.rel A' B = T.rel (A'.map r : T.Sub κ) (B.map r) +
      T.rel (A' ⊓ SubmoduleSystem.Sub.comap r ⊥) (B ⊓ SubmoduleSystem.Sub.comap r ⊥) := by
  classical
  have hKA : A' ⊓ SubmoduleSystem.Sub.comap r ⊥ ≤ A' := inf_le_left
  have hmodImpl : A' ⊓ (B ⊔ SubmoduleSystem.Sub.comap r ⊥) = B ⊔ (A' ⊓ SubmoduleSystem.Sub.comap r ⊥) := by
    rw [inf_comm, sup_inf_assoc_of_le _ h, inf_comm]
  have h1 : T.rel (A'.map r : T.Sub κ) (B.map r) = T.rel A' (B ⊔ (A' ⊓ SubmoduleSystem.Sub.comap r ⊥)) := by
    have e0 := T.rel_map r A' (B.map r)
    rw [← SubmoduleSystem.Sub.subDirectSumSubmodules, sup_eq_left.mpr h, SubmoduleSystem.Sub.algebraMapEqI] at e0
    rw [e0, ← T.rel_inf A' (B ⊔ SubmoduleSystem.Sub.comap r ⊥), hmodImpl]
  have h2 : T.rel (B ⊔ (A' ⊓ SubmoduleSystem.Sub.comap r ⊥)) B =
      T.rel (A' ⊓ SubmoduleSystem.Sub.comap r ⊥) (B ⊓ SubmoduleSystem.Sub.comap r ⊥) := by
    have e0 := T.rel_map (1 : Matrix ι ι ℤ) (A' ⊓ SubmoduleSystem.Sub.comap r ⊥) B
    rw [SubmoduleSystem.Sub.matrixEqS, SubmoduleSystem.Sub.comapIffValuation_4, sup_comm] at e0
    rw [e0, ← T.rel_inf (A' ⊓ SubmoduleSystem.Sub.comap r ⊥) B, ← T.rel_inf (A' ⊓ SubmoduleSystem.Sub.comap r ⊥) (B ⊓ _)]
    congr 1
    exact le_antisymm (le_inf inf_le_left (le_inf inf_le_right (inf_le_left.trans inf_le_right)))
      (inf_le_inf_left _ inf_le_left)
  rw [T.rel_add (le_sup_left : B ≤ B ⊔ (A' ⊓ SubmoduleSystem.Sub.comap r ⊥)) (sup_le h hKA), h1, h2]

end ArtinLSeries.NodeInterpolation
