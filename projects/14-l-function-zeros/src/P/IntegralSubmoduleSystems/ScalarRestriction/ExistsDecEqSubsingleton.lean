module
public import P.IntegralSubmoduleSystems.ScalarRestriction.SubCondition

@[expose] public section

noncomputable section
open scoped BigOperators ENNReal
namespace ZeroFreeHalfPlane.Field
open ArithmeticProofFramework

variable {O : Type} [CommRing O] {D : Type} [Fintype D] (T : ClosedSubmoduleSystem) (ω : Module.Basis D ℤ O)
  {κ κ' : Type} [Fintype κ] [Fintype κ'] [DecidableEq κ] [DecidableEq κ']

omit [Fintype D] in
theorem addIdentity_764 {ι μ : Type} (t s : Matrix μ ι O) : idealMemAdjoin ω (t + s) = idealMemAdjoin ω t + idealMemAdjoin ω s := by
  ext p q
  simp [idealMemAdjoin, add_mul]

omit [Fintype D] in
theorem matrixSmulApplyEq_4 {ι μ : Type} (m : ℤ) (t : Matrix μ ι O) :
    idealMemAdjoin ω ((m : O) • t) = m • idealMemAdjoin ω t := by
  ext p q
  simp only [idealMemAdjoin, Matrix.smul_apply, smul_eq_mul, mul_assoc]
  rw [← zsmul_eq_mul, map_zsmul]
  rfl

theorem addBound_671 {R : Type} [CommRing R] {M : SubmoduleSystem R} {ι μ : Type} [Fintype ι] [Fintype μ]
    (t s : Matrix μ ι R) (S : M.Sub ι) : S.map (t + s) ≤ S.map t ⊔ S.map s := by
  rw [SubmoduleSystem.Sub.iffIffConst, SubmoduleSystem.Sub.subMatrixEq_2, SubmoduleSystem.Sub.arithmeticActionIdentity_14, SubmoduleSystem.Sub.arithmeticActionIdentity_14, SubmoduleSystem.Sub.arithmeticActionIdentity_14]
  rintro y ⟨x, hx, rfl⟩
  rw [arithmeticActionIdentity_26, LinearMap.add_apply]
  exact Submodule.add_mem_sup (Submodule.mem_map_of_mem hx) (Submodule.mem_map_of_mem hx)

theorem submoduleSystemSubLe_12 {R : Type} [CommRing R] {M : SubmoduleSystem R} {ι μ : Type} [Fintype ι] [Fintype μ]
    (g : Matrix μ ι R) {U : M.Sub Unit} {S : M.Sub ι} (h : S ≤ U.pow ι) : S.map g ≤ U.pow μ := by
  rw [SubmoduleSystem.Sub.iffIffConst] at h ⊢
  rw [SubmoduleSystem.Sub.arithmeticActionIdentity_14]
  rintro y ⟨x, hx, rfl⟩
  have hx' := SubmoduleSystem.Sub.aevalMemSubmodule_3.1 (h hx)
  refine SubmoduleSystem.Sub.aevalMemSubmodule_3.2 fun k => ?_
  have hsum : (fun _ : Unit => arithmeticAction M.W g x k) = ∑ i, g k i • (fun _ : Unit => x i) := by
    funext u
    simp [arithmeticActionEqSum, Finset.sum_apply]
  rw [hsum]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hx' i)

theorem leRflLe_5 (a : O) : subInProof_36 T ω a (T.o.pow (κ × D)) ≤ T.o.pow (κ × D) :=
  submoduleSystemSubLe_12 _ le_rfl

theorem matrixClosedMem (a : O) : subInProof_36 T ω a (T.o.pow (κ × D)) ∈ T.C (κ × D) :=
  T.map_mem_C _ _ ClosedSubmoduleSystem.hSSIdentityMem

theorem powBoundInProof_1458 {P : Nat.Primes} (hT : T.SubmoduleSystemSubCondition P) (N : ℕ) (a c : O) :
    subInProof_36 T ω (a + (((P : ℕ) : ℤ) ^ N : ℤ) * c) (T.o.pow (κ × D)) ≤
      subInProof_36 T ω a (T.o.pow (κ × D)) ⊔ T.scale (N : ℝ) (T.o.pow (κ × D)) := by
  classical
  have hsum : subInProof_36 T ω (a + (((P : ℕ) : ℤ) ^ N : ℤ) * c) (T.o.pow (κ × D)) ≤
      subInProof_36 T ω a (T.o.pow (κ × D)) ⊔ subInProof_36 T ω ((((P : ℕ) : ℤ) ^ N : ℤ) * c) (T.o.pow (κ × D)) := by
    unfold subInProof_36 subInProof_33
    rw [add_smul, addIdentity_764]
    exact addBound_671 _ _ _
  refine hsum.trans (sup_le_sup_left ?_ _)
  have hm : ((P : ℕ) : ℤ) ^ N ≠ 0 := pow_ne_zero _ (by exact_mod_cast P.2.ne_zero)
  have hmat : subInProof_36 T ω ((((P : ℕ) : ℤ) ^ N : ℤ) * c) (T.o.pow (κ × D)) =
      SubmoduleSystem.Sub.map ((((P : ℕ) : ℤ) ^ N) • (1 : Matrix (κ × D) (κ × D) ℤ)) (subInProof_36 T ω c (T.o.pow (κ × D))) := by
    unfold subInProof_36 subInProof_33
    rw [SubmoduleSystem.Sub.hIdentity, mul_smul, matrixSmulApplyEq_4, Matrix.smul_mul, Matrix.one_mul]
  have hvalImpl : padicValInt P (((P : ℕ) : ℤ) ^ N) = N := by
    have : Fact (P : ℕ).Prime := ⟨P.2⟩
    simp [padicValInt, Int.natAbs_pow]
  rw [hmat, hT _ (matrixClosedMem T ω c) _ hm, hvalImpl]
  exact (ClosedSubmoduleSystem.monotoneInProof _ (matrixClosedMem T ω c) ClosedSubmoduleSystem.hSSIdentityMem).2 (leRflLe_5 T ω c)

theorem existsHstepIdeal {P : Nat.Primes} (hT : T.SubmoduleSystemSubCondition P) {ε : ℕ → O} (hε : IdealSpanCondition_2 P ε) :
    ∃ U ∈ T.C (κ × D), ∀ N : ℕ, U ⊔ T.scale (N : ℝ) (T.o.pow (κ × D)) =
      subInProof_36 T ω (ε N) (T.o.pow (κ × D)) ⊔ T.scale (N : ℝ) (T.o.pow (κ × D)) := by
  set o := T.o.pow (κ × D) with ho
  have hstepImpl : ∀ N : ℕ, subInProof_36 T ω (ε (N + 1)) o ⊔ T.scale (N : ℝ) o = subInProof_36 T ω (ε N) o ⊔ T.scale (N : ℝ) o := by
    intro N
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 (hε N).2
    have h1 : ε (N + 1) = ε N + (((P : ℕ) : ℤ) ^ N : ℤ) * c := by
      push_cast; rw [mul_comm, hc]; ring
    have h2 : ε N = ε (N + 1) + (((P : ℕ) : ℤ) ^ N : ℤ) * (-c) := by
      push_cast; rw [mul_neg, mul_comm, hc]; ring
    apply le_antisymm
    · exact sup_le (h1 ▸ powBoundInProof_1458 T ω hT N _ _) le_sup_right
    · refine sup_le ?_ le_sup_right
      rw [h2]
      exact powBoundInProof_1458 T ω hT N _ _
  obtain ⟨U, hU, hlim⟩ := T.limit (fun N : ℕ => subInProof_36 T ω (ε N) o ⊔ T.scale (N : ℝ) o)
    (fun N => T.sup_scale_mem_L _ _ (matrixClosedMem T ω (ε N)))
    (fun N => by
      have hle : T.scale ((N + 1 : ℕ) : ℝ) o ≤ T.scale (N : ℝ) o :=
        ClosedSubmoduleSystem.subAddCancelSubNonnegLe (by push_cast; linarith) ClosedSubmoduleSystem.hSSIdentityMem
      show _ = subInProof_36 T ω (ε (N + 1)) o ⊔ T.scale ((N + 1 : ℕ) : ℝ) o ⊔ T.scale (N : ℝ) o
      rw [sup_assoc, sup_eq_right.2 hle, hstepImpl])
  exact ⟨U, hU, hlim⟩

theorem existsDecEqSubsingleton {P : Nat.Primes} (hT : T.SubmoduleSystemSubCondition P) {ε : ℕ → O} (hε : IdealSpanCondition_2 P ε) :
    ∃ u, SubCondition T ω ε u := by
  refine ⟨fun κ _ => Classical.choose
    (@existsHstepIdeal O _ D _ T ω κ _ (Classical.decEq κ) P hT ε hε), ?_⟩
  intro κ _ inst
  have hspImpl := Classical.choose_spec (@existsHstepIdeal O _ D _ T ω κ _ (Classical.decEq κ) P hT ε hε)
  obtain rfl : inst = Classical.decEq κ := Subsingleton.elim _ _
  exact ⟨hspImpl.1, hspImpl.2⟩

end ZeroFreeHalfPlane.Field
