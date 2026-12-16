module
public import P.SmallPlaneModels.FunctionFieldReduction.MinpolyEqPolynomial

@[expose] public section

noncomputable section

namespace Arithmetic.CurveReduction

open AlgebraicFunctionFields.V FunctionFieldDifferentials IntermediateField Module Polynomial

namespace NumberFieldFinrankCondition

variable {k L cardFactorial FrameCondition : Type} [Field k] [Field L] [Algebra k L] [Field cardFactorial] [Field FrameCondition] [Algebra cardFactorial FrameCondition]
  {R : NumberFieldFinrankCondition k L cardFactorial FrameCondition}
variable [IsAlgClosed k] [submoduleInProof_4 k L] [IsAlgClosed cardFactorial] [submoduleInProof_4 cardFactorial FrameCondition]

omit [IsAlgClosed k] [submoduleInProof_4 k L] [IsAlgClosed cardFactorial] [submoduleInProof_4 cardFactorial FrameCondition] in
theorem hdAevalMem {x : L} (hx : Transcendental cardFactorial (R.existsPresheafStalk x)) (d : Derivation k L L)
    (hd : d x ∈ R.W) {c : L} (hc : c ∈ k⟮x⟯) (hW : c ∈ R.W) : d c ∈ R.W := by
  obtain ⟨a, b, hb, rfl⟩ := aevalIdentity_265 hx hc hW
  have hxW : x ∈ R.W := iffValuationLeOneIff.mpr (oneIdentity_37 hx).le
  have hd' : ∀ p : R.valuationSubringInProof_11[X], d (aeval x p) ∈ R.W := fun p => by
    rw [← aeval_map_algebraMap k, Derivation.map_aeval, derivative_map, aeval_map_algebraMap, smul_eq_mul]
    exact mul_mem (isLocalRingEqEval hxW _).1 hd
  have hAevalEqMapInv : (aeval x b)⁻¹ ∈ R.W := iffValuationLeOneIff.mpr (by rw [map_inv₀, hb, inv_one])
  rw [Derivation.leibniz_div, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  exact mul_mem (pow_mem hAevalEqMapInv 2) (sub_mem (mul_mem (isLocalRingEqEval hxW b).1 (hd' a))
    (mul_mem (isLocalRingEqEval hxW a).1 (hd' b)))

omit [IsAlgClosed k] [submoduleInProof_4 k L] [IsAlgClosed cardFactorial] [submoduleInProof_4 cardFactorial FrameCondition] in
private theorem mIdentity_37 (m : ℕ) : (m : L) ∈ R.W ∧ R.existsPresheafStalk (m : L) = m := by
  refine ⟨natCast_mem R.W m, ?_⟩
  rw [show (m : L) = ((m : R.W) : L) by simp, zModIdentity_43, map_natCast]

omit [IsAlgClosed k] [IsAlgClosed cardFactorial] [submoduleInProof_4 cardFactorial FrameCondition] in
theorem OrthonormalCondition.transcendentalPowMemMem {x y : L} {n : ℕ} (h : R.OrthonormalCondition x fun j : Fin n => y ^ (j : ℕ)) (hy : y ∈ R.W)
    (hs : CoeffSubfieldCondition cardFactorial (R.existsPresheafStalk x)) (d : Derivation k L L) (hd : d x ∈ R.W) {f : L} (hf : f ∈ R.W) :
    d f ∈ R.W := by
  classical
  have hxTImpl := h.spanEqTop_2.transcendental
  have hyWImpl : ∀ j : ℕ, y ^ j ∈ R.W := fun j => pow_mem hy j
  obtain ⟨g, hgW, hgy⟩ := h.powEqSum (pow_mem hy n)
  have hPowEqSum : y ^ n = ∑ j : Fin n, (g j : L) * y ^ (j : ℕ) := by
    rw [hgy]
    simp only [Algebra.smul_def]
    rfl
  have torsionPoints : ∀ j, d (g j : L) ∈ R.W := fun j => hdAevalMem hxTImpl d hd (g j).2 (hgW j)
  set u : L := (n : L) * y ^ (n - 1) - ∑ j : Fin n, (g j : L) * ((j : ℕ) : L) * y ^ ((j : ℕ) - 1) with hu
  have key : u * d y = ∑ j : Fin n, y ^ (j : ℕ) * d (g j : L) := by
    have e := congrArg d hPowEqSum
    simp only [Derivation.leibniz_pow, map_sum, Derivation.leibniz, smul_eq_mul, nsmul_eq_mul,
      Finset.sum_add_distrib] at e
    rw [hu, sub_mul, Finset.sum_mul, Finset.sum_congr rfl fun j _ =>
      show (g j : L) * ((j : ℕ) : L) * y ^ ((j : ℕ) - 1) * d y = (g j : L) * (((j : ℕ) : L) * (y ^ ((j : ℕ) - 1) * d y))
        by ring]
    linear_combination e
  set K := cardFactorial⟮R.existsPresheafStalk x⟯
  let gb : Fin n → K := fun j => ⟨R.existsPresheafStalk (g j), letIInProof_20 hxTImpl (g j).2⟩
  have hgb : ∀ j, algebraMap K FrameCondition (gb j) = R.existsPresheafStalk (g j) := fun _ => rfl
  let G : K[X] := X ^ n - ∑ j : Fin n, C (gb j) * X ^ (j : ℕ)
  have monicInProof_33 : G.Monic := monic_X_pow_sub (degree_sum_fin_lt _)
  have hRenameIdentity : G.natDegree ≤ n := natDegree_le_of_degree_le
    ((degree_sub_le _ _).trans (max_le (degree_X_pow_le n) (degree_sum_fin_lt _).le))
  have hRootsEqSum : ∀ j : Fin n, (g j : L) * y ^ (j : ℕ) ∈ R.W := fun j => mul_mem (hgW j) (hyWImpl j)
  have polynomialEval_19 : aeval (R.existsPresheafStalk y) G = 0 := by
    have h0 : R.existsPresheafStalk (y ^ n - ∑ j : Fin n, (g j : L) * y ^ (j : ℕ)) = 0 := by
      rw [← hPowEqSum, sub_self, coeffEqZero_4]
    rw [subIdentity_44 (hyWImpl n) (R.W.sum_mem fun j _ => hRootsEqSum j), powIdentity_31,
      sumIdentity_50 fun j _ => hRootsEqSum j] at h0
    simp only [G, map_sub, map_pow, aeval_X, map_sum, map_mul, aeval_C, hgb]
    rw [← h0]
    congr 1
    exact Finset.sum_congr rfl fun j _ => by rw [huHcardIdentity_2 (hgW j) (hyWImpl j), powIdentity_31]
  let b := Basis.mk h.linearIndependent h.span_eq_top.ge
  have : FiniteDimensional K FrameCondition := Module.Finite.of_basis b
  have hint : IsIntegral K (R.existsPresheafStalk y) := .of_finite K _
  have htop : K⟮R.existsPresheafStalk y⟯ = ⊤ := by
    refine eq_top_iff.mpr fun z _ => ?_
    have hle : Submodule.span K (Set.range fun j : Fin n => R.existsPresheafStalk (y ^ (j : ℕ))) ≤
        Subalgebra.toSubmodule (K⟮R.existsPresheafStalk y⟯).toSubalgebra := by
      rw [Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      show R.existsPresheafStalk (y ^ (j : ℕ)) ∈ K⟮R.existsPresheafStalk y⟯
      rw [powIdentity_31]
      exact pow_mem (mem_adjoin_simple_self K _) _
    exact hle (h.span_eq_top ▸ Submodule.mem_top)
  have hminImpl : (minpoly K (R.existsPresheafStalk y)).natDegree = n := by
    rw [← adjoin.finrank hint, htop, finrank_top', finrank_eq_card_basis b, Fintype.card_fin]
  have hGeq : G = minpoly K (R.existsPresheafStalk y) :=
    eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hint) monicInProof_33 (minpoly.dvd K _ polynomialEval_19) (hRenameIdentity.trans hminImpl.ge)
  have := hs.2
  have hsep : G.Separable := by
    rw [hGeq]
    exact Algebra.IsSeparable.isSeparable K (R.existsPresheafStalk y)
  have hderImpl : aeval (R.existsPresheafStalk y) (derivative G) ≠ 0 := hsep.aeval_derivative_ne_zero polynomialEval_19
  have htermImpl : ∀ j : Fin n, (g j : L) * ((j : ℕ) : L) * y ^ ((j : ℕ) - 1) ∈ R.W := fun j =>
    mul_mem (mul_mem (hgW j) (mIdentity_37 _).1) (hyWImpl _)
  have hAevalIdentity_142 : R.existsPresheafStalk u = aeval (R.existsPresheafStalk y) (derivative G) := by
    rw [hu, subIdentity_44 (mul_mem (mIdentity_37 n).1 (hyWImpl _)) (R.W.sum_mem fun j _ => htermImpl j),
      huHcardIdentity_2 (mIdentity_37 n).1 (hyWImpl _), (mIdentity_37 n).2, powIdentity_31,
      sumIdentity_50 fun j _ => htermImpl j]
    simp only [G, derivative_X_pow, derivative_C_mul_X_pow, map_sub, map_mul,
      aeval_C, aeval_X_pow, map_sum, map_natCast, hgb]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [huHcardIdentity_2 (mul_mem (hgW j) (mIdentity_37 _).1) (hyWImpl _),
      huHcardIdentity_2 (hgW j) (mIdentity_37 _).1, (mIdentity_37 _).2, powIdentity_31]
  have hu1 : R.valuationValueGroup u = 1 := isLocalRingIff.mp (hAevalIdentity_142 ▸ hderImpl)
  have hu0 : u ≠ 0 := fun h0 => by simp [h0] at hu1
  have hdy : d y ∈ R.W := by
    have hS : ∑ j : Fin n, y ^ (j : ℕ) * d (g j : L) ∈ R.W := R.W.sum_mem fun j _ => mul_mem (hyWImpl _) (torsionPoints j)
    have e : d y = (∑ j : Fin n, y ^ (j : ℕ) * d (g j : L)) / u :=
      eq_div_of_mul_eq hu0 (by rw [mul_comm]; exact key)
    rw [e]
    exact (mapInvInvOneMem hS hu1).1
  obtain ⟨c, hcWImpl, rfl⟩ := h.powEqSum hf
  rw [map_sum]
  refine R.W.sum_mem fun j _ => ?_
  rw [Algebra.smul_def, Derivation.leibniz, Derivation.leibniz_pow, smul_eq_mul, smul_eq_mul, nsmul_eq_mul,
    smul_eq_mul]
  exact add_mem (mul_mem (hcWImpl j) (mul_mem (mIdentity_37 _).1 (mul_mem (hyWImpl _) hdy)))
    (mul_mem (hyWImpl _) (hdAevalMem hxTImpl d hd (c j).2 (hcWImpl j)))

end NumberFieldFinrankCondition

end Arithmetic.CurveReduction
