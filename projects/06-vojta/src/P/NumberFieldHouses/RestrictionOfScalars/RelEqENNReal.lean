import P.NumberFieldHouses.RestrictionOfScalars.MapSupOrderIso

open scoped BigOperators ENNReal
noncomputable section
namespace Arithmetic.AllDegreesForm
open ArithmeticProofFramework NumberField Module modularFormCard

namespace NumberFieldBasisFinrankActData
variable {A : ArithmeticGaussianGeometry} {𝔽 : Type} [Field 𝔽] [NumberField 𝔽] {ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽)}
  (E : NumberFieldBasisFinrankActData A.toGaussianGeometry 𝔽 ω) (ℓ : Nat.Primes) {T' : ClosedSubmoduleSystem}
  (h : ClosedSubMatrixActData (A.pl ℓ).T T' (Fin (finrank ℚ 𝔽)))

private theorem matrixIdentity_519 (c : 𝓞 𝔽) (hc : c ≠ 0) (S : E.B.M.Sub Unit) :
    (E.st.e Unit S).map (intMatrixCast ℚ (funcGtCardIdentity ω (Matrix.of fun _ _ : Unit => c))) = E.st.e Unit S := by
  have hc' : (algebraMap (𝓞 𝔽) 𝔽 c) ≠ 0 := by simpa using hc
  have ht : mvPolynomialFractionRing (Matrix.of fun _ _ : Unit => c) = (algebraMap (𝓞 𝔽) 𝔽 c) • (1 : Matrix Unit Unit 𝔽) := by
    ext i j
    simp [mvPolynomialFractionRing]
  rw [← matrixOfApplyEq E.b_eq, ← E.st.map, ht, matrixEqS_2 hc']

private theorem grpOverBound_15 (c : 𝓞 𝔽) (hc : c ≠ 0) (S : E.B.M.Sub Unit) :
    (A.realize ℓ (E.st.e Unit S)).map (funcGtCardIdentity ω (Matrix.of fun _ _ : Unit => c)) ≤ A.realize ℓ (E.st.e Unit S) := by
  have key := A.map_realize_le ℓ (funcGtCardIdentity ω (Matrix.of fun _ _ : Unit => c)) (E.st.e Unit S)
  rwa [matrixIdentity_519 E c hc S] at key

private theorem grpOverIdentity_23 (a : 𝓞 𝔽) (ha : a ≠ 0) (S : E.B.M.Sub Unit) :
    A.realize ℓ (E.st.e Unit S) ⊓ ((A.pl ℓ).T.o.pow (Unit × Fin (finrank ℚ 𝔽))).map (funcGtCardIdentity ω (Matrix.of fun _ _ : Unit => a)) =
      (A.realize ℓ (E.st.e Unit S)).map (funcGtCardIdentity ω (Matrix.of fun _ _ : Unit => a)) := by
  classical
  set T := (A.pl ℓ).T
  set CoeffConstantZeroCondition := A.realize ℓ (E.st.e Unit S)
  set O := T.o.pow (Unit × Fin (finrank ℚ 𝔽))
  set R := funcGtCardIdentity ω (Matrix.of fun _ _ : Unit => a)
  have hpure := (A.isPure_and_localRank_eq_rank ℓ (E.st.e Unit S)).1
  have hC : CoeffConstantZeroCondition ∈ T.C _ := hpure.1
  have hordBound_2 : O ∈ T.C _ := ClosedSubmoduleSystem.hSSIdentityMem
  refine le_antisymm ?_ (le_inf (grpOverBound_15 E ℓ a ha S) (SubmoduleSystem.Sub.monoIdentity _ hpure.2.1))
  set Y := CoeffConstantZeroCondition ⊓ O.map R
  have hY : Y ∈ T.C _ := (T.C _).inf_mem hC (T.map_mem_C R O hordBound_2)
  set Z := O ⊓ Y.comap R
  have hZImpl : Z ∈ T.C _ := T.inf_comap_mem_C R O hordBound_2 Y hY
  have algebraMapInProof_154 : Z.map R = Y := by
    rw [SubmoduleSystem.Sub.comapSubmoduleIdentity_2]
    exact inf_eq_right.2 inf_le_right
  obtain ⟨a', ha'⟩ : a ∣ (((Algebra.norm ℤ a).natAbs : ℕ) : 𝓞 𝔽) := by
    have key := Ideal.absNorm_mem (Ideal.span {a})
    rw [Ideal.absNorm_span_singleton] at key
    exact Ideal.mem_span_singleton.1 key
  set q : ℤ := ((Algebra.norm ℤ a).natAbs : ℤ)
  have hN : Algebra.norm ℤ a ≠ 0 := Algebra.norm_ne_zero_iff.2 ha
  have hq : q ≠ 0 := by simpa [q] using hN
  have hSubtypeDistinct : a' ≠ 0 := by
    rintro rfl
    rw [mul_zero, Nat.cast_eq_zero, Int.natAbs_eq_zero] at ha'
    exact hN ha'
  set R' := funcGtCardIdentity ω (Matrix.of fun _ _ : Unit => a')
  have hCardLeR : R' * R = q • (1 : Matrix (Unit × Fin (finrank ℚ 𝔽)) (Unit × Fin (finrank ℚ 𝔽)) ℤ) := by
    have e1 : (Matrix.of fun _ _ : Unit => a') * (Matrix.of fun _ _ : Unit => a) =
        intMatrixCast (𝓞 𝔽) (q • (1 : Matrix Unit Unit ℤ)) := by
      refine Matrix.ext fun i j => ?_
      simp only [Matrix.mul_apply, Matrix.of_apply, Finset.univ_unique, Finset.sum_singleton, intMatrixCast,
        Matrix.map_apply, Matrix.smul_apply, Subsingleton.elim i j, Matrix.one_apply_eq, smul_eq_mul, mul_one]
      rw [mul_comm, ← ha']
      exact (Int.cast_natCast _).symm
    show funcGtCardIdentity ω _ * funcGtCardIdentity ω _ = _
    rw [← mulIdentity_348, e1, matrixOfApplyEq_2, matrixIdentity_357]
    exact Matrix.ext fun i j => by simp only [intMatrixCast, Matrix.map_apply, Int.cast_id]
  have h1 : Z.map (q • 1) = T.scale (padicValInt ℓ q) Z := A.subgroupEquivProd ℓ Z hZImpl q hq
  have h2 : CoeffConstantZeroCondition ⊓ O.map (q • 1) = T.scale (padicValInt ℓ q) CoeffConstantZeroCondition := by
    rw [A.subgroupEquivProd ℓ O hordBound_2 q hq]
    exact hpure.2.2 _ (Nat.cast_nonneg _)
  have h3 : Z.map (q • 1) ≤ CoeffConstantZeroCondition ⊓ O.map (q • 1) := by
    rw [← hCardLeR, ← SubmoduleSystem.Sub.hIdentity, ← SubmoduleSystem.Sub.hIdentity, algebraMapInProof_154]
    exact le_inf ((SubmoduleSystem.Sub.monoIdentity _ inf_le_left).trans (grpOverBound_15 E ℓ a' hSubtypeDistinct S))
      (SubmoduleSystem.Sub.monoIdentity _ inf_le_right)
  rw [h1, h2] at h3
  rw [← algebraMapInProof_154]
  exact SubmoduleSystem.Sub.monoIdentity _ ((ClosedSubmoduleSystem.monotoneInProof _ hZImpl hC).1 h3)

theorem relEqENNReal_15 (hs : E.PrimesSubCondition_9 fun _ _ _ => True) (a : 𝓞 𝔽) (S : E.B.M.Sub Unit) (ha : a ≠ 0) :
    T'.rel (E.subInProof_84 ℓ h Unit S) (h.subInProof_88 ω (Matrix.of fun _ _ : Unit => a) T'.o) =
      ENNReal.ofReal (padicValInt ℓ (Algebra.norm ℤ a) / finrank ℚ 𝔽 * FiniteMassSubmoduleSystem.rank S) := by
  classical
  have hidx := hs ℓ Unit S a trivial ha
  have e1 : (a • (1 : Matrix Unit Unit (𝓞 𝔽))) = Matrix.of fun _ _ => a := by
    ext i j
    simp
  rw [e1] at hidx
  simp only [ArithmeticGaussianGeometry.localImageDefectENNReal] at hidx
  rw [matrixIdentity_519 E a ha S] at hidx
  have hrel := h.rel (E.subInProof_84 ℓ h Unit S) (h.subInProof_88 ω (Matrix.of fun _ _ : Unit => a) T'.o)
  have hopImpl : h.e Unit (h.subInProof_88 ω (Matrix.of fun _ _ : Unit => a) T'.o) =
      ((A.pl ℓ).T.o.pow (Unit × Fin (finrank ℚ 𝔽))).map (funcGtCardIdentity ω (Matrix.of fun _ _ : Unit => a)) := by
    rw [ClosedSubMatrixActData.subInProof_88, OrderIso.apply_symm_apply, h.submoduleSystemSubEq_3]
  rw [E.grpOverIdentity_10, hopImpl, ← (A.pl ℓ).T.rel_inf,
    grpOverIdentity_23 E ℓ a ha S, hidx, Fintype.card_fin] at hrel
  have hd : (0 : ℝ) < finrank ℚ 𝔽 := by exact_mod_cast Module.finrank_pos
  rw [show (padicValInt ℓ (Algebra.norm ℤ a) : ℝ) / finrank ℚ 𝔽 * FiniteMassSubmoduleSystem.rank S =
      padicValInt ℓ (Algebra.norm ℤ a) * FiniteMassSubmoduleSystem.rank S / finrank ℚ 𝔽 by ring, ENNReal.ofReal_div_of_pos hd,
    ENNReal.ofReal_natCast, ENNReal.eq_div_iff (by exact_mod_cast hd.ne') (ENNReal.natCast_ne_top _)]
  exact hrel

end NumberFieldBasisFinrankActData
end Arithmetic.AllDegreesForm
