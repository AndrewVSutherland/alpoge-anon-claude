import P.SpecialClosureComplexity.HilbertFunctionBounds.SubgroupZModEqSingle

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace PureShimura.SpecialClosureComplexity.PrimrecPredEncCondition
open Matrix MvPolynomial PureShimura.L PureShimura.AdelicGaloisAction
variable {D : Dt} {V : CoeffConstantZeroCondition D.n} {y : MatrixMvPolynomialCondition D.n ℝ}

theorem submoduleSpanInProof_4 (o : D.SubSubmoduleCondition V y) {N B : ℕ} (inlInr_2 : 0 < N) {v : FlipCondition D.n ℤ} (b : ∀ i j, |v i j| ≤ B)
    (h : ∀ a, zeroLocusGt (v *ᵥ a) ∈ V ∧ ∀ x ∈ V, ((N : ℚ) • zeroLocusGt a - zeroLocusGt (v *ᵥ a)) ⬝ᵥ isKillingDistinct D.L ℚ *ᵥ x = 0) : SubmoduleSpanCondition V B := fun a ha => by
  have e1 : (N : ℚ) • a = ∑ j, a j • (N : ℚ) • zeroLocusGt (Pi.single j 1) :=
    ((congrArg ((N : ℚ) • ·) (pi_eq_sum_univ' a)).trans Finset.smul_sum).trans
      (Finset.sum_congr rfl fun j _ => by rw [singleIdentity_25, smul_comm])
  have z := TorCondition.wEqZero o (sub_mem (V.smul_mem (N : ℚ) ha) (sum_mem fun j (_ : j ∈ Finset.univ) =>
    V.smul_mem (a j) (h (Pi.single j 1)).1)) fun x hx => by
      rw [e1, ← Finset.sum_sub_distrib, sum_dotProduct]
      exact Finset.sum_eq_zero fun j _ => by rw [← smul_sub, smul_dotProduct, (h _).2 x hx, smul_zero]
  rw [← inv_smul_smul₀ (Nat.cast_ne_zero.2 inlInr_2.ne' : (N : ℚ) ≠ 0) a, sub_eq_zero.1 z]
  exact Submodule.smul_mem _ _ (sum_mem fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨(h _).1, _, rfl, fun i => by
    rw [mulVec_single_one]; exact b i j⟩))

theorem fieldEqCorollaries (existsLeNatAbs : topInProof_5) : ∃ c₁ c₂ : ℕ, ∀ (V : CoeffConstantZeroCondition D.n) y (B : ℕ), D.SubSubmoduleCondition V y → SubmoduleSpanCondition V B → ∃ (m : ℕ) (a : Fin m → MatrixMvPolynomialCondition D.n ℤ), m ≤ D.n ∧
    (∀ l, zeroLocusGt (a l) ∈ V ∧ (∀ i, |a l i| ≤ ((B + 3) ^ c₁ : ℕ)) ∧ ∃ G q μ, AlgebraMapCondition_12 D (a l) (((B + 3) ^ c₁ + 2) ^ c₂) G q μ) ∧
    LinearIndependent ℚ (fun l => zeroLocusGt (a l)) ∧ V ≤ Submodule.span ℚ (Set.range fun l => zeroLocusGt (a l)) := by
  obtain ⟨c₁, h1⟩ := subgroupZModEqSingle D
  obtain ⟨c₂, h2⟩ := existsLeNatAbs D
  refine ⟨c₁, c₂, fun V y B o sp => linearIndependentMemSubmodule (fun t => zeroLocusGt t ∈ V ∧ (∀ i, |t i| ≤ ((B + 3) ^ c₁ : ℕ)) ∧
    ∃ G q μ, AlgebraMapCondition_12 D t (((B + 3) ^ c₁ + 2) ^ c₂) G q μ) fun x hx => by_contra fun n => ?_⟩
  obtain ⟨f, f1, f2⟩ := Submodule.exists_dual_map_eq_bot_of_notMem n inferInstance
  have e : ∀ w, eval w (existsDifferentiableOnMetric (0 : Unit → ℚ) (fun i _ => f fun j => if i = j then 1 else 0) (X ())) = f w := fun w => by
    rw [evalIdentity_124, eval_X, zero_add, Finset.sum_apply]
    exact (f.pi_apply_eq_sum_univ w).symm
  obtain ⟨t, p, p1, p2, p3Impl, primrecGtPair⟩ := h1 V y B 1 _ o sp ((totalDegreeBound_9 _ _ _).trans (totalDegree_X _).le) ⟨x, hx, (e x).trans_ne f1⟩
  have s : ∀ i, |t i| ≤ ((B + 3) ^ c₁ : ℕ) := fun i => (primrecGtPair i).trans_eq (by push_cast; ring)
  exact p3Impl ((e _).trans (f2.le (Submodule.mem_map_of_mem (Submodule.subset_span
    ⟨t, ⟨p2.1, s, (h2 p p1.1 t _ (p2.2 _ p2.1 (valueEqZero_5 _))).1 s⟩, rfl⟩))))

end PureShimura.SpecialClosureComplexity.PrimrecPredEncCondition
