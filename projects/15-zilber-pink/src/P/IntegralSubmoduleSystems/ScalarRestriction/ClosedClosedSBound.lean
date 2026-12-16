module
public import P.IntegralSubmoduleSystems.ScalarRestriction.SubCondition
public import P.GaloisGeometryBaseChange.BaseChangeData.ToFCast

@[expose] public section

noncomputable section
open scoped BigOperators ENNReal
namespace ZeroFreeHalfPlane.Field
open ArithmeticProofFramework

variable {O : Type} [CommRing O] {D : Type} [Fintype D] (T : ClosedSubmoduleSystem) (ω : Module.Basis D ℤ O)
  {κ κ' : Type} [Fintype κ] [Fintype κ'] [DecidableEq κ] [DecidableEq κ']

theorem submoduleSystemSubLe_11 {ι μ : Type} [Fintype ι] [Fintype μ] (g : Matrix μ ι ℤ) :
    (T.o.pow ι).map g ≤ T.o.pow μ := by
  rw [SubmoduleSystem.Sub.iffIffConst]
  intro y hy
  obtain ⟨x, hx, rfl⟩ := SubmoduleSystem.Sub.specIffTop.1 hy
  rw [SubmoduleSystem.Sub.aevalMemSubmodule_3] at hx ⊢
  intro k
  convert Submodule.sum_mem _ fun i (_ : i ∈ Finset.univ) => Submodule.smul_mem _ (g k i) (hx i) using 1
  funext v
  simp [arithmeticActionEqSum, Finset.sum_apply]

theorem sIdentity_81 (S : T.Sub (κ × D)) : subInProof_36 T ω 1 S = S := by
  classical
  show SubmoduleSystem.Sub.map _ _ = _
  rw [one_smul, matrixEqOne_12, SubmoduleSystem.Sub.matrixEqS]

theorem addBound_488 {R : Type} [CommRing R] {M : SubmoduleSystem R} {ι μ : Type} [Fintype ι] [Fintype μ]
    (s t : Matrix μ ι R) (A : M.Sub ι) : A.map (s + t) ≤ A.map s ⊔ A.map t := by
  rw [SubmoduleSystem.Sub.iffIffConst, SubmoduleSystem.Sub.subMatrixEq_2]
  intro y hy
  obtain ⟨x, hx, rfl⟩ := SubmoduleSystem.Sub.specIffTop.1 hy
  rw [arithmeticActionIdentity_5]
  exact Submodule.add_mem_sup (SubmoduleSystem.Sub.specIffTop.2 ⟨x, hx, rfl⟩) (SubmoduleSystem.Sub.specIffTop.2 ⟨x, hx, rfl⟩)

theorem addBound_687 (a b : O) (S : T.Sub (κ × D)) :
    subInProof_36 T ω (a + b) S ≤ subInProof_36 T ω a S ⊔ subInProof_36 T ω b S := by
  classical
  show SubmoduleSystem.Sub.map _ _ ≤ SubmoduleSystem.Sub.map _ _ ⊔ SubmoduleSystem.Sub.map _ _
  rw [add_smul, dimInProof_7]
  exact addBound_488 _ _ S

theorem mulIdentity_1100 (a b : O) (S : T.Sub (κ × D)) :
    subInProof_36 T ω a (subInProof_36 T ω b S) = subInProof_36 T ω (a * b) S := by
  classical
  show SubmoduleSystem.Sub.map _ (SubmoduleSystem.Sub.map _ _) = SubmoduleSystem.Sub.map _ _
  rw [SubmoduleSystem.Sub.hIdentity, ← polynomialIdentity_5]
  congr 2
  rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul]

omit [Fintype κ] in
theorem matrixIdentity_1134 [DecidableEq D] (q : ℤ) :
    idealMemAdjoin ω ((q : O) • (1 : Matrix κ κ O)) = q • (1 : Matrix (κ × D) (κ × D) ℤ) := by
  have h : ((q : O) • (1 : Matrix κ κ O)) = q • (1 : Matrix κ κ O) := Int.cast_smul_eq_zsmul O q 1
  rw [h, ← matrixEqOne_12 ω]
  exact map_zsmul (AddMonoidHom.mk' (idealMemAdjoin ω (ι := κ) (κ := κ)) (dimInProof_7 ω)) q 1

theorem closedSubmoduleSystemLe (a : O) (r : ℝ) :
    subInProof_36 T ω a (T.scale r (T.o.pow (κ × D))) ≤ T.scale r (T.o.pow (κ × D)) := by
  have hPrimrecSuccIdentity_3 : T.o.pow (κ × D) ∈ T.C (κ × D) := ClosedSubmoduleSystem.hSSIdentityMem
  show SubmoduleSystem.Sub.map _ _ ≤ _
  rw [← ClosedSubmoduleSystem.mapMatrixEqUnits r _ hPrimrecSuccIdentity_3]
  exact (ClosedSubmoduleSystem.monotoneInProof r (T.map_mem_C _ _ hPrimrecSuccIdentity_3) hPrimrecSuccIdentity_3).2 (submoduleSystemSubLe_11 T _)

theorem idealMemSpanSingletonLe_3 {p : ℕ} (hp : p.Prime) (hT : T.SubmoduleSystemSubCondition p) (N : ℕ) {c : O}
    (hc : c ∈ Ideal.span {((p : ℕ) : O) ^ N}) :
    subInProof_36 T ω c (T.o.pow (κ × D)) ≤ T.scale (N : ℝ) (T.o.pow (κ × D)) := by
  classical
  obtain ⟨d, rfl⟩ := Ideal.mem_span_singleton'.1 hc
  have hPrimrecSuccIdentity_3 : T.o.pow (κ × D) ∈ T.C (κ × D) := ClosedSubmoduleSystem.hSSIdentityMem
  have hMvPolynomialIdentity_5 : subInProof_36 T ω d (T.o.pow (κ × D)) ∈ T.C (κ × D) := T.map_mem_C _ _ hPrimrecSuccIdentity_3
  have hq : ((p : ℤ) ^ N) ≠ 0 := pow_ne_zero _ (by exact_mod_cast hp.ne_zero)
  have key := hT _ hMvPolynomialIdentity_5 _ hq
  have hvImpl : padicValInt p ((p : ℤ) ^ N) = N := by
    have : Fact p.Prime := ⟨hp⟩
    have h2 : padicValInt p ((p : ℤ) ^ N) = padicValNat p (p ^ N) := by
      simp [padicValInt, Int.natAbs_pow]
    rw [h2, padicValNat.prime_pow]
  have hP : ((p : ℕ) : O) ^ N = (((p : ℤ) ^ N : ℤ) : O) := by push_cast; rfl
  have e1 : subInProof_36 T ω (((p : ℤ) ^ N : ℤ) : O) (subInProof_36 T ω d (T.o.pow (κ × D))) =
      T.scale (N : ℝ) (subInProof_36 T ω d (T.o.pow (κ × D))) := by
    show SubmoduleSystem.Sub.map _ _ = _
    rw [matrixIdentity_1134, key, hvImpl]
  rw [mul_comm, ← mulIdentity_1100, hP, e1]
  exact (ClosedSubmoduleSystem.monotoneInProof _ hMvPolynomialIdentity_5 hPrimrecSuccIdentity_3).2 (submoduleSystemSubLe_11 T _)

theorem leSupLeftLe {ε : ℕ → O} {u : ∀ (κ : Type) [Fintype κ], T.Sub (κ × D)}
    (hu : SubCondition T ω ε u) (N : ℕ) :
    u κ ≤ subInProof_36 T ω (ε N) (T.o.pow (κ × D)) ⊔ T.scale (N : ℝ) (T.o.pow (κ × D)) :=
  le_sup_left.trans ((hu κ).2 N).le

theorem closedCastZeroLe {ε : ℕ → O} {u : ∀ (κ : Type) [Fintype κ], T.Sub (κ × D)} (hu : SubCondition T ω ε u) :
    u κ ≤ T.o.pow (κ × D) := by
  have hPrimrecSuccIdentity_3 : T.o.pow (κ × D) ∈ T.C (κ × D) := ClosedSubmoduleSystem.hSSIdentityMem
  have hOneDivPosIdentity_2 : T.scale ((0 : ℕ) : ℝ) (T.o.pow (κ × D)) = T.o.pow (κ × D) := by
    rw [Nat.cast_zero]; exact ClosedSubmoduleSystem.sIdentity hPrimrecSuccIdentity_3
  exact (leSupLeftLe T ω hu 0).trans (sup_le (submoduleSystemSubLe_11 T _) hOneDivPosIdentity_2.le)

theorem closedSBound {ε : ℕ → O} {u : ∀ (κ : Type) [Fintype κ], T.Sub (κ × D)}
    (hu : SubCondition T ω ε u) : SubCondition_2 T ω (u κ) := by
  intro a
  have hContDiffAtIdentity_4 : u κ ∈ T.C (κ × D) := (hu κ).1
  refine ClosedSubmoduleSystem.sBound (T.map_mem_C _ _ hContDiffAtIdentity_4) hContDiffAtIdentity_4 fun n => ?_
  show _ ≤ u κ ⊔ T.scale (n : ℝ) (T.o.pow (κ × D))
  rw [(hu κ).2 n]
  have h1 : subInProof_36 T ω a (u κ) ≤ subInProof_36 T ω a (subInProof_36 T ω (ε n) (T.o.pow (κ × D))) ⊔
      subInProof_36 T ω a (T.scale (n : ℝ) (T.o.pow (κ × D))) :=
    (SubmoduleSystem.Sub.monoIdentity _ (leSupLeftLe T ω hu n)).trans (SubmoduleSystem.Sub.subDirectSumSubmodules _ _ _).le
  refine h1.trans (sup_le_sup ?_ (closedSubmoduleSystemLe T ω a _))
  rw [mulIdentity_1100, mul_comm, ← mulIdentity_1100]
  exact SubmoduleSystem.Sub.monoIdentity _ (submoduleSystemSubLe_11 T _)

theorem closedClosedSBound {P : Nat.Primes} (hT : T.SubmoduleSystemSubCondition P) {ε : ℕ → O} (hε : IdealSpanCondition_2 P ε)
    {u : ∀ (κ : Type) [Fintype κ], T.Sub (κ × D)} (hu : SubCondition T ω ε u) :
    T.IsPure (u κ) ∧ SubCondition_2 T ω (u κ) := by
  have hPrimrecSuccIdentity_3 : T.o.pow (κ × D) ∈ T.C (κ × D) := ClosedSubmoduleSystem.hSSIdentityMem
  have hContDiffAtIdentity_4 : u κ ∈ T.C (κ × D) := (hu κ).1
  have huo : u κ ≤ T.o.pow (κ × D) := closedCastZeroLe T ω hu
  refine ⟨⟨hContDiffAtIdentity_4, huo, fun t ht => ?_⟩, closedSBound T ω hu⟩
  have hValueEqZero_37 : T.scale t (T.o.pow (κ × D)) ∈ T.C (κ × D) := T.scale_mem_C t _ hPrimrecSuccIdentity_3
  have hSC : u κ ⊓ T.scale t (T.o.pow (κ × D)) ∈ T.C (κ × D) := (T.C (κ × D)).infClosed hContDiffAtIdentity_4 hValueEqZero_37
  have injectiveAlgebraMap_27 : T.scale t (u κ) ∈ T.C (κ × D) := T.scale_mem_C t _ hContDiffAtIdentity_4
  refine le_antisymm ?_ (le_inf (T.scale_le t ht _ hContDiffAtIdentity_4) ((ClosedSubmoduleSystem.monotoneInProof t hContDiffAtIdentity_4 hPrimrecSuccIdentity_3).2 huo))
  refine ClosedSubmoduleSystem.sBound hSC injectiveAlgebraMap_27 fun n => ?_
  show _ ≤ T.scale t (u κ) ⊔ T.scale (n : ℝ) (T.o.pow (κ × D))
  set S := u κ ⊓ T.scale t (T.o.pow (κ × D)) with hS
  have hnCImpl : T.scale (n : ℝ) (T.o.pow (κ × D)) ∈ T.C (κ × D) := T.scale_mem_C _ _ hPrimrecSuccIdentity_3
  have hECImpl : subInProof_36 T ω (ε n) (T.o.pow (κ × D)) ∈ T.C (κ × D) := T.map_mem_C _ _ hPrimrecSuccIdentity_3
  have hPowIdentity_9 : ε n * (1 - ε n) ∈ Ideal.span {((P : ℕ) : O) ^ n} := by
    rw [show ε n * (1 - ε n) = -(ε n * ε n - ε n) by ring]
    exact neg_mem (hε n).1
  have hB : subInProof_36 T ω (1 - ε n) S ≤ T.scale (n : ℝ) (T.o.pow (κ × D)) := by
    refine (SubmoduleSystem.Sub.monoIdentity _ (inf_le_left.trans (leSupLeftLe T ω hu n))).trans ?_
    refine (SubmoduleSystem.Sub.subDirectSumSubmodules _ _ _).le.trans (sup_le ?_ (closedSubmoduleSystemLe T ω _ _))
    show subInProof_36 T ω (1 - ε n) (subInProof_36 T ω (ε n) (T.o.pow (κ × D))) ≤ _
    rw [mulIdentity_1100, mul_comm]
    exact idealMemSpanSingletonLe_3 T ω P.prop hT n hPowIdentity_9
  have hA : subInProof_36 T ω (ε n) S ≤ T.scale t (u κ) ⊔ T.scale (n : ℝ) (T.o.pow (κ × D)) := by
    have h1 : subInProof_36 T ω (ε n) S ≤ T.scale t (subInProof_36 T ω (ε n) (T.o.pow (κ × D))) := by
      refine (SubmoduleSystem.Sub.monoIdentity _ inf_le_right).trans (le_of_eq ?_)
      exact (ClosedSubmoduleSystem.mapMatrixEqUnits t _ hPrimrecSuccIdentity_3).symm
    have h2 : T.scale t (subInProof_36 T ω (ε n) (T.o.pow (κ × D))) ≤
        T.scale t (u κ ⊔ T.scale (n : ℝ) (T.o.pow (κ × D))) :=
      (ClosedSubmoduleSystem.monotoneInProof t hECImpl ((T.C (κ × D)).supClosed hContDiffAtIdentity_4 hnCImpl)).2
        (le_sup_left.trans ((hu κ).2 n).symm.le)
    have h3 : T.scale t (u κ ⊔ T.scale (n : ℝ) (T.o.pow (κ × D))) ≤
        T.scale t (u κ) ⊔ T.scale (n : ℝ) (T.o.pow (κ × D)) := by
      rw [ClosedSubmoduleSystem.supMemHSEq t hContDiffAtIdentity_4 hnCImpl, ← ClosedSubmoduleSystem.singleEqMul t _ hPrimrecSuccIdentity_3]
      exact sup_le_sup_left (ClosedSubmoduleSystem.subAddCancelSubNonnegLe (by linarith) hPrimrecSuccIdentity_3) _
    exact h1.trans (h2.trans h3)
  have hsplit : S ≤ subInProof_36 T ω (ε n) S ⊔ subInProof_36 T ω (1 - ε n) S := by
    have h1 : ε n + (1 - ε n) = 1 := by ring
    calc S = subInProof_36 T ω (ε n + (1 - ε n)) S := by rw [h1, sIdentity_81]
      _ ≤ _ := addBound_687 T ω _ _ S
  exact hsplit.trans (sup_le hA (hB.trans le_sup_right))

end ZeroFreeHalfPlane.Field
