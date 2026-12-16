module
public import P.SmallPlaneModels.ChartEquations.Isomorphic2
public import P.SmallPlaneModels.ChartEquations.FinrankIdentity

@[expose] public section

noncomputable section

open AlgebraicFunctionFields.V FunctionFieldDifferentials Polynomial IntermediateField Module
open scoped WithZero Polynomial.Bivariate

namespace Arithmetic.CurveReduction

section aevalAevalInProof_11

variable {R S A : Type} [CommRing R] [CommRing S] [CommRing A] [Algebra R A]

private def arithmeticInProof_320 (N n : ℕ) (a : Fin N × Fin n → R) : R[X][Y] :=
  ∑ j : Fin n, C (∑ i : Fin N, C (a (i, j)) * X ^ (i : ℕ)) * Y ^ (j : ℕ)

private theorem aevalAevalEqAlgebraMap_6 (x y : A) (N n : ℕ) (a : Fin N × Fin n → R) :
    aevalAeval x y (arithmeticInProof_320 N n a) =
      ∑ p, algebraMap R A (a p) * (x ^ (p.1 : ℕ) * y ^ (p.2 : ℕ)) := by
  simp [arithmeticInProof_320, Fintype.sum_prod_type_right, Finset.sum_mul, mul_assoc]

private theorem mapRingHomIdentity_38 (f : R →+* S) (N n : ℕ) (a : Fin N × Fin n → R) :
    (arithmeticInProof_320 N n a).map (mapRingHom f) = arithmeticInProof_320 N n (f ∘ a) := by
  simp [arithmeticInProof_320, Polynomial.map_sum]

private theorem degreeLtN_6 (N n : ℕ) (a : Fin N × Fin n → R) :
    (arithmeticInProof_320 N n a).degree < n :=
  degree_sum_fin_lt _

private theorem coeffEqR {T : Type} [CommRing T] {r : T[X]} {m : ℕ}
    (h : r.degree < m) :
    ∑ i : Fin m, C (r.coeff i) * X ^ (i : ℕ) = r :=
  (sum_fin (fun i a => C a * X ^ i) (fun _ => by simp) h).trans (sum_C_mul_X_pow_eq r)

private theorem qEqCoeff_3 (q : R[X][Y]) {n : ℕ} (hq : q.degree < n) :
    ∃ N, q = arithmeticInProof_320 N n fun p => (q.coeff p.2).coeff p.1 := by
  refine ⟨q.support.sup (fun j => (q.coeff j).natDegree) + 1, ?_⟩
  have hN (j : ℕ) :
      (q.coeff j).degree < ((q.support.sup fun j => (q.coeff j).natDegree) + 1 : ℕ) := by
    by_cases hj : q.coeff j = 0
    · simp [hj]
    · refine degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.2 (Nat.lt_succ_of_le ?_))
      exact Finset.le_sup (f := fun j => (q.coeff j).natDegree) (mem_support_iff.2 hj)
  calc q = ∑ j : Fin n, C (q.coeff j) * Y ^ (j : ℕ) := (coeffEqR hq).symm
    _ = _ := by simp only [arithmeticInProof_320, coeffEqR (hN _)]

end aevalAevalInProof_11

variable {F K k L : Type} [Field F] [Field K] [Field k] [Field L] [Algebra F K] [Algebra F k]
  [Algebra F L] [Algebra K L] [Algebra k L] [IsScalarTower F K L] [IsScalarTower F k L]
  [Algebra.IsPushout F K k L] {x y : K} {G : k[X][Y]}

theorem TranscendentalTranscendentalMonic.existsBaseChangeToAffine
    (h : TranscendentalTranscendentalMonic (algebraMap K L x) (algebraMap K L y) G) {q : k[X][Y]}
    (hq : q.degree < G.natDegree) {w : K}
    (hw : aevalAeval (algebraMap K L x) (algebraMap K L y) q = algebraMap K L w) :
    ∃ q₀ : F[X][Y], q₀.map (mapRingHom (algebraMap F k)) = q ∧ aevalAeval x y q₀ = w := by
  obtain ⟨N, hNatDegreeBound⟩ := qEqCoeff_3 q hq
  let m : Fin N × Fin G.natDegree → K := fun p => x ^ (p.1 : ℕ) * y ^ (p.2 : ℕ)
  let u : Option (Fin N × Fin G.natDegree) → K := fun o => o.elim w m
  let c : Option (Fin N × Fin G.natDegree) → k :=
    fun o => o.elim (-1) fun p => (q.coeff p.2).coeff p.1
  have hvImpl : aevalAeval (algebraMap K L x) (algebraMap K L y) q =
      ∑ p : Fin N × Fin G.natDegree, algebraMap k L ((q.coeff p.2).coeff p.1) *
        (algebraMap K L x ^ (p.1 : ℕ) * algebraMap K L y ^ (p.2 : ℕ)) := by
    conv_lhs => rw [hNatDegreeBound]
    rw [aevalAevalEqAlgebraMap_6]
  have hc : ∑ i, c i • algebraMap K L (u i) = 0 := by
    rw [Fintype.sum_option]
    simp only [c, u, m, Option.elim, map_mul, map_pow, Algebra.smul_def]
    rw [← hvImpl, hw, map_neg, map_one, neg_one_mul, neg_add_cancel]
  have hmem := algebraMapIdentity_201 (F := F) (k := k) (L := L) u hc
  obtain ⟨a, ha, ha0⟩ :
      ∃ a : Option (Fin N × Fin G.natDegree) → F, ∑ i, a i • u i = 0 ∧ a none ≠ 0 := by
    by_contra hNeInProof
    push Not at hNeInProof
    have hle : Submodule.span k
        ((fun (a : Option (Fin N × Fin G.natDegree) → F) i => algebraMap F k (a i)) ''
          {a | ∑ i, a i • u i = 0}) ≤
        LinearMap.ker (LinearMap.proj (R := k) (φ := fun _ => k) none) := by
      rw [Submodule.span_le]
      rintro _ ⟨a, ha, rfl⟩
      simp [hNeInProof a ha]
    simpa [c] using hle hmem
  set b : Fin N × Fin G.natDegree → F := fun p => -(a none)⁻¹ * a (some p)
  have hw₀ : aevalAeval x y (arithmeticInProof_320 N G.natDegree b) = w := by
    rw [Fintype.sum_option] at ha
    have hA : algebraMap F K (a none) ≠ 0 := by simpa using ha0
    simp only [u, m, Option.elim, Algebra.smul_def] at ha
    simp only [aevalAevalEqAlgebraMap_6, b, map_mul, map_neg, map_inv₀, neg_mul, mul_assoc,
      Finset.sum_neg_distrib, ← Finset.mul_sum]
    rw [eq_neg_of_add_eq_zero_right ha]
    field_simp
  refine ⟨arithmeticInProof_320 N G.natDegree b, sub_eq_zero.1 (h.uEqZero ?_ ?_), hw₀⟩
  · rw [mapRingHomIdentity_38]
    exact (degree_sub_le _ _).trans_lt (max_lt (degreeLtN_6 _ _ _) hq)
  · rw [map_sub, mapRingHomIdentity_38, aevalAevalEqAlgebraMap_6, hw, ← hw₀, aevalAevalEqAlgebraMap_6]
    simp [map_sum, ← IsScalarTower.algebraMap_apply]

theorem TranscendentalTranscendentalMonic.algebraicIndependentGtIdeal [Algebra.IsAlgebraic F k]
    (h : TranscendentalTranscendentalMonic (algebraMap K L x) (algebraMap K L y) G) :
    ∃ G₀ : F[X][Y], G₀.map (mapRingHom (algebraMap F k)) = G ∧ TranscendentalTranscendentalMonic x y G₀ := by
  have hdegImpl : (G - Y ^ G.natDegree).degree < (G.natDegree : WithBot ℕ) := by
    have hG := h.monic
    rw [← degree_eq_natDegree hG.ne_zero]
    exact degree_sub_lt_left (by rw [degree_X_pow, degree_eq_natDegree hG.ne_zero]) hG.ne_zero
      (by rw [hG.leadingCoeff, leadingCoeff_X_pow])
  obtain ⟨q₀, hmapImpl, hq₀⟩ :=
    h.existsBaseChangeToAffine (F := F) (q := G - Y ^ G.natDegree) hdegImpl (w := -y ^ G.natDegree)
    (by rw [map_sub, h.aeval_eq_zero]; simp)
  have hinj : Function.Injective (mapRingHom (algebraMap F k)) :=
    Polynomial.map_injective _ (algebraMap F k).injective
  have hG₀ : (q₀ + Y ^ G.natDegree).map (mapRingHom (algebraMap F k)) = G := by
    simp [Polynomial.map_add, hmapImpl]
  have hx := (transcendentalIff_2 (F := F) k L).1 h.transcendental
  refine ⟨_, hG₀, ⟨hx, ?_, ?_, ?_, ?_⟩⟩
  · apply hinj
    rw [← leadingCoeff_map_of_injective hinj, hG₀, h.monic.leadingCoeff, map_one]
  · rw [map_add, hq₀]
    simp
  · apply adjoinEqTop_20 (k := k) (L := L)
    rw [Set.image_pair]
    exact h.intermediateFieldEqTop
  · rw [← natDegree_map_eq_of_injective hinj, hG₀, h.natDegree_eq,
      finrankIdentity_19 k L hx]

end Arithmetic.CurveReduction
