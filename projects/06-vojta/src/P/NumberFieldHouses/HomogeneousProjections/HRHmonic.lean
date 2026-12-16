import P.NumberFieldHouses.HomogeneousProjections.ArithmeticSubmoduleMatrixCondition

noncomputable section
namespace Arithmetic.IntegralPoints
open Polynomial
open D (MatrixDetCondition mvPolynomialInProof_77 submoduleInProof_3 aevalIdentity_25 vandermondeGtDet)

namespace PrimeCharPCondition_142

section
variable {K : Type} [Field K]

theorem submoduleNatDegree (a : ℕ) (h : K[X]) : submoduleInProof_3 a (h.natDegree : ℤ) (C h : K[X][X]) := by
  intro i hi
  rcases i with _ | i
  · simp
  · simp at hi

theorem submoduleInProof_224 {a : ℕ} {n : ℤ} {u : K[X][X]} (hu : submoduleInProof_3 a n u) (k : ℕ) : submoduleInProof_3 a (k * n) (u ^ k) := by
  induction k with
  | zero => simpa using submoduleNatDegree a (1 : K[X])
  | succ k ih =>
    rw [pow_succ]
    have := (D.submoduleMono_3 K a).1 _ _ _ _ ih hu
    push_cast
    convert this using 1
    ring

theorem leadInProof_6 (a N p n : ℕ) (v : Fin 3) :
    (lead (K := K) p n v).IsWeightedHomogeneous (subMembership (subMembership_5 a N) p) (p * (subMembership_5 a N v + 1)) := by
  unfold lead
  have hX : ∀ (u : Fin 3 × Fin 2) (k : ℕ), ((MvPolynomial.X u : MatrixDetCondition K) ^ k).IsWeightedHomogeneous
      (subMembership (subMembership_5 a N) p) (k * subMembership (subMembership_5 a N) p u) := fun u k => (MvPolynomial.isWeightedHomogeneous_X K _ u).pow k
  have wt : ∀ {φ : MatrixDetCondition K} {m m' : ℕ}, m = m' → φ.IsWeightedHomogeneous (subMembership (subMembership_5 a N) p) m →
      φ.IsWeightedHomogeneous (subMembership (subMembership_5 a N) p) m' := fun h hφ => h ▸ hφ
  rw [← map_natCast (MvPolynomial.C : K →+* MatrixDetCondition K) n, ← pow_one (MvPolynomial.X (v, 1) : MatrixDetCondition K),
    ← pow_one (MvPolynomial.X ((2 : Fin 3), (1 : Fin 2)) : MatrixDetCondition K)]
  exact (wt (by simp [subMembership, subMembership_5]; ring) ((hX (2, 0) p).mul (hX (v, 1) 1))).sub
    (wt (by simp [subMembership, subMembership_5]; ring) (((MvPolynomial.isWeightedHomogeneous_C _ _).mul (hX (v, 0) p)).mul (hX (2, 1) 1)))

theorem submoduleInProof_594 {a N : ℕ} {n : ℤ} {G u h : K[X][X]} (hG : G.Monic) (hd : G.natDegree = N) (hw : submoduleInProof_3 a (a * N) G)
    (hu : submoduleInProof_3 a n u) (hh : u = G * h) : submoduleInProof_3 a (n - a * N) h := by
  have := ((D.submoduleMono_3 K a).2.2.2.2.2.1 N n G u hG hd hw hu).2
  rwa [hh, Polynomial.mul_divByMonic_cancel_left _ hG] at this

end

end PrimeCharPCondition_142

open PrimeCharPCondition_142 in
set_option maxHeartbeats 1000000 in
theorem hRHmonic : PrimeCharPCondition_142 := by
  intro p _ K _ _ a N G b Δ C0 hA hC hp q qs cardLeIntermediateField ρ R R' hValuationIdentity_2 hq hqs hqt hρ h1 h2 h3
  obtain ⟨hR, hR'⟩ := hValuationIdentity_2
  have ha1Impl := hA.a1
  have hmonic := hA.monic
  have hdegImpl := hA.deg
  have hwG := hA.mvPolynomialEval_5
  have hwc := hA.analyticAtEqDet
  have hp1 : 1 ≤ p := (Fact.out : p.Prime).one_lt.le
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 2 := ⟨N - 2, by have := hA.N2; omega⟩
  set δ := Δ.natDegree with hδ
  set k := k1Impl p (n + 2) with hk
  set o := subringIdentity p (n + 2) with ho
  have hAdjoinMembership_3 : D.arithmeticInProof_3 p a (n + 2) = p * (a * (n + 2) + 2) := rfl
  have hDw : arithmeticInProof_3 p a (n + 2) = p * (a * (n + 2) * (n + 1) + a + 2) := by simp [arithmeticInProof_3]
  have hom' : p * (2 * (n + 2) + 1) ≤ 2 * (n + 2) * o := by
    have h5 := Nat.div_add_mod (p + 2 * (n + 2) - 1) (2 * (n + 2))
    have h6Impl := Nat.mod_lt (p + 2 * (n + 2) - 1) (show 2 * (n + 2) > 0 by omega)
    have h7 : o = p + (p + 2 * (n + 2) - 1) / (2 * (n + 2)) := rfl
    have h8Impl : p + 2 * (n + 2) - 1 = p + 2 * n + 3 := by omega
    rw [h7]
    rw [h8Impl] at h5 h6Impl ⊢
    generalize (p + 2 * n + 3) / (2 * (n + 2)) = q0 at h5 ⊢
    generalize (p + 2 * n + 3) % (2 * (n + 2)) = tendstoGtAtTop at h5 h6Impl
    nlinarith
  have hap : a * (n + 2) ≤ p := by nlinarith
  set naturalInProof_97 := arithmeticInProof_3 p a (n + 2) with hDw'
  set E := 2 * (n + 2) * (a * (n + 2)) with hE
  set M := 2 * (n + 2) * (p * δ) + 2 * (n + 2) * naturalInProof_97 with hM
  have conjInProof_42 : p * (2 * (n + 2) * a + 1) ≤ 2 * (n + 2) * naturalInProof_97 := by rw [hDw]; ring_nf; omega
  have hAddIdentity_367 : p * (2 * (n + 2) + 1) ≤ 2 * (n + 2) * naturalInProof_97 := by rw [hDw]; ring_nf; omega
  have hh := Nat.mul_le_mul_right (a * (n + 2) * (n + 2)) hp1
  have hAddIdentity_435 : E + p * (2 * (n + 2) * a + 1) ≤ M := by rw [hM, hE, hDw]; ring_nf at hh ⊢; omega
  have hAddIdentity_232 : E + p * (2 * (n + 2) + 1) ≤ M := by rw [hM, hE, hDw]; ring_nf at hh ⊢; omega
  have hAddIdentity_409 : p + p * E ≤ M := by rw [hM, hE, hDw]; ring_nf; omega
  have onePosImp : 2 * (n + 2) * a ≤ E := by rw [hE]; nlinarith
  have intermediateFieldInProof_27 : 2 * (n + 2) ≤ E := by rw [hE]; nlinarith
  have hpz : (1 : ℤ) ≤ p := by exact_mod_cast hp1
  have hHouseEqBy : (1 : ℤ) ≤ a := by exact_mod_cast ha1Impl
  have hnz : (0 : ℤ) ≤ n := by positivity
  have hOneIdentity_20 : (0 : ℤ) ≤ δ := by positivity
  have hLogLeZ_2 : (0 : ℤ) ≤ k := by positivity
  have hAevalMembershipLeOne : (p : ℤ) * (2 * (n + 2) + 1) ≤ 2 * (n + 2) * o := by exact_mod_cast hom'
  have hAddIdentity_272 : (a : ℤ) * (n + 2) ≤ p := by exact_mod_cast hap
  have hArithmeticEqAdd : ((D.arithmeticInProof_3 p a (n + 2) : ℕ) : ℤ) = p * (a * (n + 2) + 2) := by rw [hAdjoinMembership_3]; push_cast; ring
  have hAddIdentity_218 : ((naturalInProof_97 : ℕ) : ℤ) = p * (a * (n + 2) * (n + 1) + a + 2) := by rw [hDw]; push_cast; ring
  have hpa : (0 : ℤ) ≤ p * a * n := by positivity
  have hMulEqAbsMul : (0 : ℤ) ≤ p * δ := by positivity
  have m1 : (0 : ℤ) ≤ p * a * (n + 2) * n := by positivity
  have prodEqMul : (0 : ℤ) ≤ p * a := by positivity
  have modelInProof : (0 : ℤ) ≤ p * a * (n + 2) * (n + 1) := by positivity
  have hAevalMembershipNonneg : (0 : ℤ) ≤ o := by positivity
  obtain ⟨hmul, haddImpl, hmono, hdt, hderImpl, -, -, -⟩ := D.submoduleMono_3 K a
  have hMvPolynomialIdentity_20 : submoduleInProof_3 a ((p * δ : ℕ) : ℤ) (C (Δ ^ p)) := by
    have := submoduleNatDegree a (Δ ^ p)
    rwa [natDegree_pow] at this
  have hg : submoduleInProof_3 a (a * (n + 2 : ℕ) - a) (derivative G) := hderImpl _ _ hwG
  have hgt : submoduleInProof_3 a (a * (n + 2 : ℕ) - 1) (vandermondeGtDet G) := hdt _ _ hwG
  obtain ⟨k1', hk1Impl⟩ := h1
  obtain ⟨matrixIdentity_41, hk2Impl⟩ := h2
  obtain ⟨hK1InProof_5, hk3⟩ := h3
  have w1Impl : submoduleInProof_3 a (((p * δ : ℕ) : ℤ) + naturalInProof_97 - a * (n + 2 : ℕ)) k1' := by
    refine submoduleInProof_594 hmonic hdegImpl hwG (haddImpl _ _ _ (hmono _ _ _ ?_ (hmul _ _ _ _ hMvPolynomialIdentity_20 hq))
      (haddImpl _ _ _ (hmono _ _ _ ?_ hR) (hmono _ _ _ ?_ (hmul _ _ _ _ hwc hρ))).1).2 hk1Impl
    · rw [hArithmeticEqAdd, hAddIdentity_218]; push_cast; linarith
    · rw [hAddIdentity_218]; push_cast; linarith
    · rw [hAddIdentity_218]; push_cast; linarith
  have w2Impl : submoduleInProof_3 a (((p * δ : ℕ) : ℤ) + naturalInProof_97 - (a + 1) * p - a * (n + 2 : ℕ)) matrixIdentity_41 := by
    refine submoduleInProof_594 hmonic hdegImpl hwG (haddImpl _ _ _ (hmono _ _ _ ?_ (hmul _ _ _ _ hMvPolynomialIdentity_20 hqs))
      (hmono _ _ _ ?_ (hmul _ _ _ _ (submoduleInProof_224 hg p) hρ))).2 hk2Impl
    · rw [hArithmeticEqAdd, hAddIdentity_218]; push_cast; linarith
    · rw [hAddIdentity_218]; push_cast; linarith
  have submoduleExpSym : submoduleInProof_3 a (((p * δ : ℕ) : ℤ) + naturalInProof_97 - 2 * p - a * (n + 2 : ℕ)) hK1InProof_5 := by
    refine submoduleInProof_594 hmonic hdegImpl hwG (haddImpl _ _ _ (hmono _ _ _ ?_ (hmul _ _ _ _ hMvPolynomialIdentity_20 hqt))
      (haddImpl _ _ _ (hmono _ _ _ ?_ hR') (hmono _ _ _ ?_ (hmul _ _ _ _ (submoduleInProof_224 hgt p) hρ))).1).2 hk3
    · rw [hArithmeticEqAdd, hAddIdentity_218]; push_cast; linarith
    · rw [hAddIdentity_218]; push_cast; linarith
    · rw [hAddIdentity_218]; push_cast; linarith
  have hArithmeticIdentity_45 : D.arithmeticInProof_3 p a (n + 2) ≤ naturalInProof_97 := by rw [hAdjoinMembership_3, hDw]; ring_nf; omega
  have hArithmeticEqBy_5 : (2 : ℤ) * (n + 2) * (D.arithmeticInProof_3 p a (n + 2) : ℕ) ≤ 2 * (n + 2) * (naturalInProof_97 : ℕ) := by
    have := Nat.mul_le_mul_left (2 * (n + 2)) hArithmeticIdentity_45
    exact_mod_cast this
  have hnp : (0 : ℤ) ≤ n * p := by positivity
  set ι := algebraMap (MatrixDetCondition K) (ArithmeticSubmoduleMatrixCondition K) with hι
  set W := ι (MvPolynomial.X (2, 0)) with hWdef
  have hW : W ≠ 0 := algebraMapNeZero_17 (2, 0)
  set τ := ι (MvPolynomial.X (0, 0)) / W ^ (2 * (n + 2)) with hτ
  set σ := ι (MvPolynomial.X (1, 0)) / W ^ (2 * (n + 2) * a) with hσ
  obtain ⟨χ, linearMapCharpoly⟩ : ∃ χ : K[X][X] →+* ArithmeticSubmoduleMatrixCondition K, χ = (Polynomial.evalRingHom τ).comp
      ((Polynomial.evalRingHom (Polynomial.C σ)).comp
        (Polynomial.mapRingHom (Polynomial.mapRingHom (ι.comp MvPolynomial.C)))) := ⟨_, rfl⟩
  have hχ : ∀ {e : ℕ} {m : ℤ} {u : K[X][X]}, submoduleInProof_3 a m u → 2 * ((n + 2 : ℕ) : ℤ) * m ≤ e →
      ι (hom a (n + 2) e u) = W ^ e * χ u := fun hu he => by
    rw [linearMapCharpoly]
    exact mvPolynomialIdentity_275 ι hu he hW
  have r1 : χ (C Δ) ^ p * χ q - (χ R + χ (mvPolynomialAeval_21 C0) * χ ρ) = χ G * χ k1' := by
    have := congrArg χ hk1Impl
    simp only [map_sub, map_add, map_mul, map_pow] at this
    exact this
  have r2 : χ (C Δ) ^ p * χ qs - χ (derivative G) ^ p * χ ρ = χ G * χ matrixIdentity_41 := by
    have := congrArg χ hk2Impl
    simp only [map_sub, map_mul, map_pow] at this
    exact this
  have addBound : χ (C Δ) ^ p * χ cardLeIntermediateField - (χ R' + χ (vandermondeGtDet G) ^ p * χ ρ) = χ G * χ hK1InProof_5 := by
    have := congrArg χ hk3
    simp only [map_sub, map_add, map_mul, map_pow] at this
    exact this
  have hPolynomialGtAlgebraMap : ι (mvPolynomialInProof_77 K (mvPolynomialInProof_125 a (n + 2) G)) = W ^ E * χ G := by
    rw [mvPolynomialEqMul_10]
    exact hχ hwG (le_of_eq (by push_cast [hE]; ring))
  set L1 := lead (K := K) p (2 * (n + 2) * a) 1 with leadInProof_18
  set hLNonneg := lead (K := K) p (2 * (n + 2)) 0 with maxInProof_120
  set S1 := ι L1 / W ^ (p * (2 * (n + 2) * a + 1)) with hS1
  set T1 := ι hLNonneg / W ^ (p * (2 * (n + 2) + 1)) with coefficientNormInProof
  set Vleft := ι (uniformPointsIffValuationSubring p a (n + 2) G C0) / W ^ (p * E) with hV1
  set v1 := ι (MvPolynomial.X (2, 1)) / W ^ p with hv1
  have hFieldSimpIdentity_3 : ι L1 = W ^ (p * (2 * (n + 2) * a + 1)) * S1 := by rw [hS1]; field_simp
  have hCoefficientNormIdentity_11 : ι hLNonneg = W ^ (p * (2 * (n + 2) + 1)) * T1 := by rw [coefficientNormInProof]; field_simp
  have hDivisorsImageIdentity_9 : ι (uniformPointsIffValuationSubring p a (n + 2) G C0) = W ^ (p * E) * Vleft := by rw [hV1]; field_simp
  have aevalEqOptionEquivLeft : ι (MvPolynomial.X (2, 1)) = W ^ p * v1 := by rw [hv1]; field_simp
  have squarefreeInProof_10 : MvPolynomial.X (2, 0) ^ p * uniformPointsIffValuationSubring p a (n + 2) G C0 - (E : MatrixDetCondition K) * MvPolynomial.X (2, 1) *
      mvPolynomialInProof_77 K (mvPolynomialInProof_125 a (n + 2) G) ^ p = MvPolynomial.X (2, 0) ^ p * mvPolynomialInProof_77 K C0 +
        mvPolynomialInProof_77 K (MvPolynomial.pderiv 1 (mvPolynomialInProof_125 a (n + 2) G)) ^ p * L1 +
        mvPolynomialInProof_77 K (MvPolynomial.pderiv 0 (mvPolynomialInProof_125 a (n + 2) G)) ^ p * hLNonneg :=
    mvPolynomialIdentity_47 C0 (isWeightedHomogeneous_15 (by exact_mod_cast hwG))
  have hC0Impl : mvPolynomialInProof_77 K C0 = hom a (n + 2) (p * E) (mvPolynomialAeval_21 C0) :=
    mvPolynomialIdentity_288 hC.hom hwc (le_of_eq (by push_cast [hE]; ring))
  rw [hC0Impl, mvPolynomialEqDerivative_3, mvPolynomialEqMul_11] at squarefreeInProof_10
  have hK1InProof_4 := congrArg ι squarefreeInProof_10
  simp only [map_sub, map_add, map_mul, map_pow, map_natCast] at hK1InProof_4
  have hAddIdentity_248 : 2 * (n + 2) * a ≤ 2 * (n + 2) * (a * (n + 2)) := onePosImp
  have hAddEqIntermediateField : 2 * (n + 2) ≤ 2 * (n + 2) * (a * (n + 2)) := intermediateFieldInProof_27
  rw [hPolynomialGtAlgebraMap, hχ (e := p * E) hwc (le_of_eq (by push_cast [hE]; ring)),
    hχ (e := 2 * (n + 2) * (a * (n + 2)) - 2 * (n + 2) * a) hg (le_of_eq (by push_cast [Nat.cast_sub hAddIdentity_248]; ring)),
    hχ (e := 2 * (n + 2) * (a * (n + 2)) - 2 * (n + 2)) hgt (le_of_eq (by push_cast [Nat.cast_sub hAddEqIntermediateField]; ring)),
    hFieldSimpIdentity_3, hCoefficientNormIdentity_11, hDivisorsImageIdentity_9, aevalEqOptionEquivLeft] at hK1InProof_4
  have hPowIdentity_798 : (W ^ (2 * (n + 2) * (a * (n + 2)) - 2 * (n + 2) * a)) ^ p * W ^ (p * (2 * (n + 2) * a + 1)) =
      W ^ (p + p * E) := by
    obtain ⟨r, hr⟩ : ∃ r, 2 * (n + 2) * (a * (n + 2)) = 2 * (n + 2) * a + r := ⟨_, (Nat.add_sub_cancel' hAddIdentity_248).symm⟩
    rw [hE, ← pow_mul, ← pow_add, hr, Nat.add_sub_cancel_left]
    ring_nf
  have hPowIdentity_568 : (W ^ (2 * (n + 2) * (a * (n + 2)) - 2 * (n + 2))) ^ p * W ^ (p * (2 * (n + 2) + 1)) =
      W ^ (p + p * E) := by
    obtain ⟨r, hr⟩ : ∃ r, 2 * (n + 2) * (a * (n + 2)) = 2 * (n + 2) + r := ⟨_, (Nat.add_sub_cancel' hAddEqIntermediateField).symm⟩
    rw [hE, ← pow_mul, ← pow_add, hr, Nat.add_sub_cancel_left]
    ring_nf
  have hVleftIdentity : Vleft - (E : ArithmeticSubmoduleMatrixCondition K) * v1 * χ G ^ p =
      χ (mvPolynomialAeval_21 C0) + χ (derivative G) ^ p * S1 + χ (vandermondeGtDet G) ^ p * T1 := by
    apply mul_left_cancel₀ (pow_ne_zero (p + p * E) hW)
    linear_combination hK1InProof_4 + χ (derivative G) ^ p * S1 * hPowIdentity_798 + χ (vandermondeGtDet G) ^ p * T1 * hPowIdentity_568
  have hK1InProof_3 : E ≤ M := by omega
  have hAddIdentity_374 : p * (2 * (n + 2) * a + 1) ≤ M - E := by omega
  have hAddIdentity_293 : p * (2 * (n + 2) + 1) ≤ M - E := by omega
  have hAddIdentity_216 : p * (2 * (n + 2) + 1) ≤ M := by omega
  have hMulIdentity_385 : p * E ≤ M := by omega
  have hArithmeticEqConj : p * (2 * (n + 2) * a + 1) ≤ 2 * (n + 2) * arithmeticInProof_3 p a (n + 2) := conjInProof_42
  have hArithmeticIdentity_25 : p * (2 * (n + 2) + 1) ≤ 2 * (n + 2) * arithmeticInProof_3 p a (n + 2) := hAddIdentity_367
  have hArithmeticIdentity_15 : (2 : ℤ) * (n + 2) * (D.arithmeticInProof_3 p a (n + 2) : ℕ) ≤ 2 * (n + 2) * ((arithmeticInProof_3 p a (n + 2) : ℕ) : ℤ) := hArithmeticEqBy_5
  have hnk : (0 : ℤ) ≤ n * k := by positivity
  have hK1InProof : (0 : ℤ) ≤ (naturalInProof_97 : ℕ) := by positivity
  have hMulIdentity_418 : (0 : ℤ) ≤ n * (naturalInProof_97 : ℕ) := by positivity
  have hb1 : (0 : ℤ) ≤ 2 * (n + 2) * (p * a * (n + 2) * n + p * a + p - a * (n + 1)) :=
    mul_nonneg (by positivity) (by linarith)
  have isAdicCompleteIdeal : 2 * ((n + 2 : ℕ) : ℤ) * (D.arithmeticInProof_3 p a (n + 2) : ℕ) ≤ ((2 * (n + 2) * arithmeticInProof_3 p a (n + 2) : ℕ) : ℤ) := by
    push_cast; linarith
  have hArithmeticBound_4 : 2 * ((n + 2 : ℕ) : ℤ) * (((D.arithmeticInProof_3 p a (n + 2) : ℕ) : ℤ) - (a + 1) * p) ≤
      ((2 * (n + 2) * arithmeticInProof_3 p a (n + 2) - p * (2 * (n + 2) * a + 1) : ℕ) : ℤ) := by
    push_cast [Nat.cast_sub hArithmeticEqConj]; linarith
  have hArithmeticBound_5 : 2 * ((n + 2 : ℕ) : ℤ) * (((D.arithmeticInProof_3 p a (n + 2) : ℕ) : ℤ) - 2 * p) ≤
      ((2 * (n + 2) * arithmeticInProof_3 p a (n + 2) - p * (2 * (n + 2) + 1) : ℕ) : ℤ) := by
    push_cast [Nat.cast_sub hArithmeticIdentity_25]; linarith
  have matrixInProof_11 : 2 * ((n + 2 : ℕ) : ℤ) * (((p * δ : ℕ) : ℤ) - k) ≤ (M : ℕ) := by
    rw [hM]; push_cast; linarith
  have hMatrixIdentity_22 : 2 * ((n + 2 : ℕ) : ℤ) * (((p * δ : ℕ) : ℤ) - k - o) ≤ ((M - p * (2 * (n + 2) + 1) : ℕ) : ℤ) := by
    push_cast [Nat.cast_sub hAddIdentity_216]; rw [hM]; push_cast; linarith
  have c1 : 2 * ((n + 2 : ℕ) : ℤ) * (((p * δ : ℕ) : ℤ) + naturalInProof_97 - a * (n + 2 : ℕ)) ≤ ((M - E : ℕ) : ℤ) := by
    push_cast [Nat.cast_sub hK1InProof_3]; rw [hM, hE]; push_cast; linarith
  have c2 : 2 * ((n + 2 : ℕ) : ℤ) * (((p * δ : ℕ) : ℤ) + naturalInProof_97 - (a + 1) * p - a * (n + 2 : ℕ)) ≤
      ((M - E - p * (2 * (n + 2) * a + 1) : ℕ) : ℤ) := by
    push_cast [Nat.cast_sub hK1InProof_3, Nat.cast_sub hAddIdentity_374]; rw [hM, hE]; push_cast; linarith
  have c3Impl : 2 * ((n + 2 : ℕ) : ℤ) * (((p * δ : ℕ) : ℤ) + naturalInProof_97 - 2 * p - a * (n + 2 : ℕ)) ≤
      ((M - E - p * (2 * (n + 2) + 1) : ℕ) : ℤ) := by
    push_cast [Nat.cast_sub hK1InProof_3, Nat.cast_sub hAddIdentity_293]; rw [hM, hE]; push_cast; linarith
  have hAddEqBy_226 : 2 * ((n + 2 : ℕ) : ℤ) * (((p * δ : ℕ) : ℤ) + a * (((n + 2 : ℕ) : ℤ) - 1)) ≤ ((M - p * E : ℕ) : ℤ) := by
    push_cast [Nat.cast_sub hMulIdentity_385]; rw [hM, hE, hDw]; push_cast; linarith
  have hAddBound_53 : 2 * ((n + 2 : ℕ) : ℤ) * (((p * δ : ℕ) : ℤ) + a * (((n + 2 : ℕ) : ℤ) - 1)) ≤
      ((M - p - p * E : ℕ) : ℤ) := by
    rw [Nat.sub_sub]; push_cast [Nat.cast_sub hAddIdentity_409]; rw [hM, hE, hDw]; push_cast; linarith
  set submoduleInProof_24 := mvPolynomialInProof_77 K (mvPolynomialInProof_125 a (n + 2) G) with submodulePairIdentity
  set k1InProof_3 := uniformPointsIffValuationSubring p a (n + 2) G C0 with hLogHeight_17
  have hEvalEqBy : ι (hom a (n + 2) (2 * (n + 2) * δ) (C Δ) ^ p * rangeCast p a (n + 2) q qs cardLeIntermediateField) =
      W ^ M * (χ (C Δ) ^ p * (χ q + χ qs * S1 + χ cardLeIntermediateField * T1)) := by
    simp only [rangeCast, map_mul, map_add, map_pow]
    rw [hχ (e := 2 * (n + 2) * δ) (submoduleNatDegree a Δ) (le_of_eq (by push_cast; ring)),
      hχ (e := 2 * (n + 2) * arithmeticInProof_3 p a (n + 2)) hq isAdicCompleteIdeal,
      hχ (e := 2 * (n + 2) * arithmeticInProof_3 p a (n + 2) - p * (2 * (n + 2) * a + 1)) hqs hArithmeticBound_4,
      hχ (e := 2 * (n + 2) * arithmeticInProof_3 p a (n + 2) - p * (2 * (n + 2) + 1)) hqt hArithmeticBound_5, hFieldSimpIdentity_3, hCoefficientNormIdentity_11]
    have ptsImage : (W ^ (2 * (n + 2) * δ)) ^ p * W ^ (2 * (n + 2) * arithmeticInProof_3 p a (n + 2)) = W ^ M := by
      rw [hM, hDw', ← pow_mul, ← pow_add]; ring_nf
    have algebraMapIdentity_5 := pow_sub_mul_pow W hArithmeticEqConj
    have finiteTypeEqSpec := pow_sub_mul_pow W hArithmeticIdentity_25
    linear_combination χ (C Δ) ^ p * (χ q + χ qs * S1 + χ cardLeIntermediateField * T1) * ptsImage +
      (W ^ (2 * (n + 2) * δ)) ^ p * χ (C Δ) ^ p * χ qs * S1 * algebraMapIdentity_5 +
      (W ^ (2 * (n + 2) * δ)) ^ p * χ (C Δ) ^ p * χ cardLeIntermediateField * T1 * finiteTypeEqSpec
  have spanInsert : ι (hom a (n + 2) M R) = W ^ M * χ R := hχ hR matrixInProof_11
  have hAddEqPow_5 : ι (hom a (n + 2) (M - p * (2 * (n + 2) + 1)) R' * hLNonneg) = W ^ M * (χ R' * T1) := by
    rw [map_mul, hχ hR' hMatrixIdentity_22, hCoefficientNormIdentity_11]
    linear_combination χ R' * T1 * pow_sub_mul_pow W hAddIdentity_216
  have t1 : ι (submoduleInProof_24 * hom a (n + 2) (M - E) k1') = W ^ M * (χ G * χ k1') := by
    rw [map_mul, hPolynomialGtAlgebraMap, hχ w1Impl c1]
    linear_combination χ G * χ k1' * pow_sub_mul_pow W hK1InProof_3
  have t2 : ι (submoduleInProof_24 * hom a (n + 2) (M - E - p * (2 * (n + 2) * a + 1)) matrixIdentity_41 * L1) =
      W ^ M * (χ G * χ matrixIdentity_41 * S1) := by
    rw [map_mul, map_mul, hPolynomialGtAlgebraMap, hχ w2Impl c2, hFieldSimpIdentity_3]
    linear_combination χ G * χ matrixIdentity_41 * S1 * (W ^ E * pow_sub_mul_pow W hAddIdentity_374 + pow_sub_mul_pow W hK1InProof_3)
  have t3Impl : ι (submoduleInProof_24 * hom a (n + 2) (M - E - p * (2 * (n + 2) + 1)) hK1InProof_5 * hLNonneg) =
      W ^ M * (χ G * χ hK1InProof_5 * T1) := by
    rw [map_mul, map_mul, hPolynomialGtAlgebraMap, hχ submoduleExpSym c3Impl, hCoefficientNormIdentity_11]
    linear_combination χ G * χ hK1InProof_5 * T1 * (W ^ E * pow_sub_mul_pow W hAddIdentity_293 + pow_sub_mul_pow W hK1InProof_3)
  have hAddEqVleft : ι (k1InProof_3 * hom a (n + 2) (M - p * E) ρ) = W ^ M * (Vleft * χ ρ) := by
    rw [map_mul, hDivisorsImageIdentity_9, hχ hρ hAddEqBy_226]
    linear_combination Vleft * χ ρ * pow_sub_mul_pow W hMulIdentity_385
  have hSubmoduleIdentity_94 : ι (submoduleInProof_24 ^ p * ((E : MatrixDetCondition K) * MvPolynomial.X (2, 1) * hom a (n + 2) (M - p - p * E) ρ)) =
      W ^ M * (χ G ^ p * (E : ArithmeticSubmoduleMatrixCondition K) * v1 * χ ρ) := by
    rw [map_mul, map_pow, hPolynomialGtAlgebraMap, map_mul, map_mul, map_natCast, aevalEqOptionEquivLeft, hχ hρ hAddBound_53]
    have f : W ^ (M - p - p * E) * W ^ (p + p * E) = W ^ M := by rw [Nat.sub_sub]; exact pow_sub_mul_pow W hAddIdentity_409
    linear_combination χ G ^ p * (E : ArithmeticSubmoduleMatrixCondition K) * v1 * χ ρ * f
  have key : hom a (n + 2) (2 * (n + 2) * δ) (C Δ) ^ p * rangeCast p a (n + 2) q qs cardLeIntermediateField =
      hom a (n + 2) M R + hom a (n + 2) (M - p * (2 * (n + 2) + 1)) R' * hLNonneg +
        submoduleInProof_24 * hom a (n + 2) (M - E) k1' + submoduleInProof_24 * hom a (n + 2) (M - E - p * (2 * (n + 2) * a + 1)) matrixIdentity_41 * L1 +
        submoduleInProof_24 * hom a (n + 2) (M - E - p * (2 * (n + 2) + 1)) hK1InProof_5 * hLNonneg + k1InProof_3 * hom a (n + 2) (M - p * E) ρ -
        submoduleInProof_24 ^ p * ((E : MatrixDetCondition K) * MvPolynomial.X (2, 1) * hom a (n + 2) (M - p - p * E) ρ) := by
    apply injectiveAlgebraMap_13
    rw [hEvalEqBy]
    simp only [map_add, map_sub]
    rw [spanInsert, hAddEqPow_5, t1, t2, t3Impl, hAddEqVleft, hSubmoduleIdentity_94]
    linear_combination W ^ M * (r1 + S1 * r2 + T1 * addBound - χ ρ * hVleftIdentity)
  refine ⟨?_, ?_, ?_⟩
  ·
    have wt : ∀ {φ : MatrixDetCondition K} {m m' : ℕ}, m = m' → φ.IsWeightedHomogeneous (subMembership (subMembership_5 a (n + 2)) p) m →
        φ.IsWeightedHomogeneous (subMembership (subMembership_5 a (n + 2)) p) m' := fun h hφ => h ▸ hφ
    have e1 := isWeightedHomogeneousSubMembership (K := K) p hq isAdicCompleteIdeal
    have e2 := (isWeightedHomogeneousSubMembership (K := K) p hqs hArithmeticBound_4).mul
      (leadInProof_6 (K := K) a (n + 2) p (2 * (n + 2) * a) 1)
    have e3Impl := (isWeightedHomogeneousSubMembership (K := K) p hqt hArithmeticBound_5).mul
      (leadInProof_6 (K := K) a (n + 2) p (2 * (n + 2)) 0)
    unfold rangeCast
    exact (e1.add (wt (by simp [subMembership_5]; omega) e2)).add (wt (by simp [subMembership_5]; omega) e3Impl)
  ·
    have inrGt : 2 * ((n + 2 : ℕ) : ℤ) * (((p * δ : ℕ) : ℤ) - k) +
        ((2 * (n + 2) * arithmeticInProof_3 p a (n + 2) + 2 * (n + 2) * k1Impl p (n + 2) : ℕ) : ℤ) ≤ (M : ℕ) := by
      rw [hM, hDw', hk]; push_cast; linarith
    have hDegreeLeEqInrGt : 2 * ((n + 2 : ℕ) : ℤ) * (((p * δ : ℕ) : ℤ) - k - o) +
        ((2 * (n + 2) * arithmeticInProof_3 p a (n + 2) + 2 * (n + 2) * k1Impl p (n + 2) : ℕ) : ℤ) ≤
          ((M - p * (2 * (n + 2) + 1) : ℕ) : ℤ) := by
      push_cast [Nat.cast_sub hAddIdentity_216]; rw [hM, hDw', hk]; push_cast; linarith
    obtain ⟨A, hA'⟩ := mvPolynomialDivisibility_3 (K := K) hR inrGt
    obtain ⟨B, hB⟩ := mvPolynomialDivisibility_3 (K := K) hR' hDegreeLeEqInrGt
    have m0 : (MvPolynomial.X (2, 0) : MatrixDetCondition K) ^ (2 * (n + 2) * arithmeticInProof_3 p a (n + 2) + 2 * (n + 2) * k1Impl p (n + 2)) ∈
        Ideal.span {MvPolynomial.X (2, 0) ^ (2 * (n + 2) * arithmeticInProof_3 p a (n + 2) + 2 * (n + 2) * k1Impl p (n + 2)), submoduleInProof_24, k1InProof_3} :=
      Ideal.subset_span (Set.mem_insert _ _)
    have hSubgroupMemIdeal : submoduleInProof_24 ∈ Ideal.span {(MvPolynomial.X (2, 0) : MatrixDetCondition K) ^ (2 * (n + 2) * arithmeticInProof_3 p a (n + 2) +
        2 * (n + 2) * k1Impl p (n + 2)), submoduleInProof_24, k1InProof_3} := Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
    have hMvPolynomialMemIdeal : k1InProof_3 ∈ Ideal.span {(MvPolynomial.X (2, 0) : MatrixDetCondition K) ^ (2 * (n + 2) * arithmeticInProof_3 p a (n + 2) +
        2 * (n + 2) * k1Impl p (n + 2)), submoduleInProof_24, k1InProof_3} :=
      Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl))
    rw [key, hA', hB]
    exact sub_mem (add_mem (add_mem (add_mem (add_mem (add_mem (Ideal.mul_mem_right _ _ m0)
      (Ideal.mul_mem_right _ _ (Ideal.mul_mem_right _ _ m0))) (Ideal.mul_mem_right _ _ hSubgroupMemIdeal))
      (Ideal.mul_mem_right _ _ (Ideal.mul_mem_right _ _ hSubgroupMemIdeal))) (Ideal.mul_mem_right _ _ (Ideal.mul_mem_right _ _ hSubgroupMemIdeal)))
      (Ideal.mul_mem_right _ _ hMvPolynomialMemIdeal)) (Ideal.mul_mem_right _ _ (Ideal.pow_mem_of_mem _ hSubgroupMemIdeal p (by omega)))
  ·
    intro ξ h0 h1Impl hw hNeInProof hQ
    apply hNeInProof
    have hk' := congrArg (MvPolynomial.eval ξ) key
    rw [maxInProof_120] at hk'
    simp only [map_add, map_sub, map_mul, map_pow, hQ, h0, h1Impl, mul_zero, zero_mul, add_zero, sub_zero,
      zero_pow (show p ≠ 0 by omega)] at hk'
    rw [mvPolynomialEqProd_2 hR matrixInProof_11 ξ hw, mvPolynomialEqProd_2 hR' hMatrixIdentity_22 ξ hw] at hk'
    have f := pow_sub_mul_pow (ξ (2, 0)) hAddIdentity_216
    have h6Impl : ξ (2, 0) ^ (p * (2 * (n + 2) + 1)) * aevalIdentity_25 R (ξ (0, 0) / ξ (2, 0) ^ (2 * (n + 2)))
        (ξ (1, 0) / ξ (2, 0) ^ (2 * (n + 2) * a)) + aevalIdentity_25 R' (ξ (0, 0) / ξ (2, 0) ^ (2 * (n + 2)))
        (ξ (1, 0) / ξ (2, 0) ^ (2 * (n + 2) * a)) * MvPolynomial.eval ξ (lead p (2 * (n + 2)) 0) = 0 := by
      apply mul_left_cancel₀ (pow_ne_zero (M - p * (2 * (n + 2) + 1)) hw)
      linear_combination aevalIdentity_25 R (ξ (0, 0) / ξ (2, 0) ^ (2 * (n + 2))) (ξ (1, 0) / ξ (2, 0) ^ (2 * (n + 2) * a)) * f - hk'
    field_simp
    linear_combination h6Impl

end Arithmetic.IntegralPoints
