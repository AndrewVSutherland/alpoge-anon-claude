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

theorem submoduleSystemSubLe_13 {ι μ : Type} [Fintype ι] [Fintype μ] (g : Matrix μ ι ℤ) :
    (T.o.pow ι).map g ≤ T.o.pow μ := by
  rw [SubmoduleSystem.Sub.iffIffConst]
  intro y hy
  obtain ⟨x, hx, rfl⟩ := SubmoduleSystem.Sub.specIffTop.1 hy
  rw [SubmoduleSystem.Sub.aevalMemSubmodule_3] at hx ⊢
  intro k
  convert Submodule.sum_mem _ fun i (_ : i ∈ Finset.univ) => Submodule.smul_mem _ (g k i) (hx i) using 1
  funext v
  simp [arithmeticActionEqSum, Finset.sum_apply]

theorem sIdentity_73 (S : T.Sub (κ × D)) : subInProof_36 T ω 1 S = S := by
  classical
  show SubmoduleSystem.Sub.map _ _ = _
  rw [one_smul, matrixEqOne_12, SubmoduleSystem.Sub.matrixEqS]

theorem addBound_474 {R : Type} [CommRing R] {M : SubmoduleSystem R} {ι μ : Type} [Fintype ι] [Fintype μ]
    (s t : Matrix μ ι R) (A : M.Sub ι) : A.map (s + t) ≤ A.map s ⊔ A.map t := by
  rw [SubmoduleSystem.Sub.iffIffConst, SubmoduleSystem.Sub.subMatrixEq_2]
  intro y hy
  obtain ⟨x, hx, rfl⟩ := SubmoduleSystem.Sub.specIffTop.1 hy
  rw [arithmeticActionIdentity_5]
  exact Submodule.add_mem_sup (SubmoduleSystem.Sub.specIffTop.2 ⟨x, hx, rfl⟩) (SubmoduleSystem.Sub.specIffTop.2 ⟨x, hx, rfl⟩)

theorem addBound_597 (a b : O) (S : T.Sub (κ × D)) :
    subInProof_36 T ω (a + b) S ≤ subInProof_36 T ω a S ⊔ subInProof_36 T ω b S := by
  classical
  show SubmoduleSystem.Sub.map _ _ ≤ SubmoduleSystem.Sub.map _ _ ⊔ SubmoduleSystem.Sub.map _ _
  rw [add_smul, dimInProof_7]
  exact addBound_474 _ _ S

theorem mulIdentity_1529 (a b : O) (S : T.Sub (κ × D)) :
    subInProof_36 T ω a (subInProof_36 T ω b S) = subInProof_36 T ω (a * b) S := by
  classical
  show SubmoduleSystem.Sub.map _ (SubmoduleSystem.Sub.map _ _) = SubmoduleSystem.Sub.map _ _
  rw [SubmoduleSystem.Sub.hIdentity, ← polynomialIdentity_5]
  congr 2
  rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul]

omit [Fintype κ] in
theorem matrixIdentity_1160 [DecidableEq D] (q : ℤ) :
    idealMemAdjoin ω ((q : O) • (1 : Matrix κ κ O)) = q • (1 : Matrix (κ × D) (κ × D) ℤ) := by
  have h : ((q : O) • (1 : Matrix κ κ O)) = q • (1 : Matrix κ κ O) := Int.cast_smul_eq_zsmul O q 1
  rw [h, ← matrixEqOne_12 ω]
  exact map_zsmul (AddMonoidHom.mk' (idealMemAdjoin ω (ι := κ) (κ := κ)) (dimInProof_7 ω)) q 1

theorem closedSubmoduleSystemLe_2 (a : O) (r : ℝ) :
    subInProof_36 T ω a (T.scale r (T.o.pow (κ × D))) ≤ T.scale r (T.o.pow (κ × D)) := by
  have hPrimrecSuccIdentity_3 : T.o.pow (κ × D) ∈ T.C (κ × D) := ClosedSubmoduleSystem.hSSIdentityMem
  show SubmoduleSystem.Sub.map _ _ ≤ _
  rw [← ClosedSubmoduleSystem.mapMatrixEqUnits r _ hPrimrecSuccIdentity_3]
  exact (ClosedSubmoduleSystem.monotoneInProof r (T.map_mem_C _ _ hPrimrecSuccIdentity_3) hPrimrecSuccIdentity_3).2 (submoduleSystemSubLe_13 T _)

theorem idealMemSpanSingletonLe_4 {p : ℕ} (hp : p.Prime) (hT : T.SubmoduleSystemSubCondition p) (N : ℕ) {c : O}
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
    rw [matrixIdentity_1160, key, hvImpl]
  rw [mul_comm, ← mulIdentity_1529, hP, e1]
  exact (ClosedSubmoduleSystem.monotoneInProof _ hMvPolynomialIdentity_5 hPrimrecSuccIdentity_3).2 (submoduleSystemSubLe_13 T _)

theorem submoduleSystemSubLe_9 {P : Nat.Primes} (hT : T.SubmoduleSystemSubCondition P) (N : ℕ) {a b : O}
    (hab : a * b ∈ Ideal.span {((P : ℕ) : O) ^ N}) :
    subInProof_36 T ω a (subInProof_36 T ω b (T.o.pow (κ × D)) ⊔ T.scale (N : ℝ) (T.o.pow (κ × D))) ≤
      T.scale (N : ℝ) (T.o.pow (κ × D)) := by
  have hsup : subInProof_36 T ω a (subInProof_36 T ω b (T.o.pow (κ × D)) ⊔ T.scale (N : ℝ) (T.o.pow (κ × D))) =
      subInProof_36 T ω a (subInProof_36 T ω b (T.o.pow (κ × D))) ⊔ subInProof_36 T ω a (T.scale (N : ℝ) (T.o.pow (κ × D))) :=
    SubmoduleSystem.Sub.subDirectSumSubmodules _ _ _
  rw [hsup, mulIdentity_1529]
  exact sup_le (idealMemSpanSingletonLe_4 T ω P.prop hT N hab) (closedSubmoduleSystemLe_2 T ω a _)

theorem botIdentity_40 {P : Nat.Primes} (hT : T.SubmoduleSystemSubCondition P) {ε : ℕ → O} (hε : IdealSpanCondition_2 P ε)
    {u u' : ∀ (κ : Type) [Fintype κ], T.Sub (κ × D)} (hu : SubCondition T ω ε u)
    (hu' : SubCondition T ω (fun N => 1 - ε N) u') :
    u κ ⊔ u' κ = T.o.pow (κ × D) ∧ u κ ⊓ u' κ = ⊥ := by
  have hPrimrecSuccIdentity_3 : T.o.pow (κ × D) ∈ T.C (κ × D) := ClosedSubmoduleSystem.hSSIdentityMem
  obtain ⟨hContDiffAtIdentity_4, huw⟩ := hu κ
  obtain ⟨hHu_15, hHu_14⟩ := hu' κ
  have hPowIdentity_9 : ∀ N : ℕ, ε N * (1 - ε N) ∈ Ideal.span {((P : ℕ) : O) ^ N} := by
    intro N
    have h : ε N * (1 - ε N) = -(ε N * ε N - ε N) := by ring
    rw [h]
    exact neg_mem (hε N).1
  have hIdealIdentity_67 : ∀ N : ℕ, (1 - ε N) * ε N ∈ Ideal.span {((P : ℕ) : O) ^ N} := fun N => by
    rw [mul_comm]; exact hPowIdentity_9 N
  have hwu : ∀ N : ℕ, u κ ≤ subInProof_36 T ω (ε N) (T.o.pow (κ × D)) ⊔ T.scale (N : ℝ) (T.o.pow (κ × D)) :=
    fun N => le_sup_left.trans (huw N).le
  have hSubIdentity_7 : ∀ N : ℕ, u' κ ≤ subInProof_36 T ω (1 - ε N) (T.o.pow (κ × D)) ⊔ T.scale (N : ℝ) (T.o.pow (κ × D)) :=
    fun N => le_sup_left.trans (hHu_14 N).le
  have hOneDivPosIdentity_2 : T.scale ((0 : ℕ) : ℝ) (T.o.pow (κ × D)) = T.o.pow (κ × D) := by
    rw [Nat.cast_zero]; exact ClosedSubmoduleSystem.sIdentity hPrimrecSuccIdentity_3
  have hule : u κ ≤ T.o.pow (κ × D) :=
    (hwu 0).trans (sup_le (submoduleSystemSubLe_13 T _) hOneDivPosIdentity_2.le)
  have hSubInProof_6 : u' κ ≤ T.o.pow (κ × D) :=
    (hSubIdentity_7 0).trans (sup_le (submoduleSystemSubLe_13 T _) hOneDivPosIdentity_2.le)
  have hsplit : ∀ (N : ℕ) (S : T.Sub (κ × D)),
      S ≤ subInProof_36 T ω (ε N) S ⊔ subInProof_36 T ω (1 - ε N) S := by
    intro N S
    have h1 : ε N + (1 - ε N) = 1 := by ring
    calc S = subInProof_36 T ω (ε N + (1 - ε N)) S := by rw [h1, sIdentity_73]
      _ ≤ _ := addBound_597 T ω _ _ S
  refine ⟨le_antisymm (sup_le hule hSubInProof_6) ?_, ?_⟩
  · refine ClosedSubmoduleSystem.sBound hPrimrecSuccIdentity_3 ((T.C (κ × D)).supClosed hContDiffAtIdentity_4 hHu_15) fun n => ?_
    show _ ≤ (u κ ⊔ u' κ) ⊔ T.scale (n : ℝ) (T.o.pow (κ × D))
    refine (hsplit n _).trans (sup_le ?_ ?_)
    · exact le_sup_left.trans ((huw n).symm.le.trans (sup_le_sup_right le_sup_left _))
    · exact le_sup_left.trans ((hHu_14 n).symm.le.trans (sup_le_sup_right le_sup_right _))
  · have hXC : u κ ⊓ u' κ ∈ T.C (κ × D) := (T.C (κ × D)).infClosed hContDiffAtIdentity_4 hHu_15
    refine le_antisymm (ClosedSubmoduleSystem.sBound hXC (T.bot_mem' (κ × D)) fun n => ?_) bot_le
    show _ ≤ ⊥ ⊔ T.scale (n : ℝ) (T.o.pow (κ × D))
    rw [bot_sup_eq]
    refine (hsplit n _).trans (sup_le ?_ ?_)
    · exact (SubmoduleSystem.Sub.monoIdentity _ (inf_le_right.trans (hSubIdentity_7 n))).trans
        (submoduleSystemSubLe_9 T ω hT n (hPowIdentity_9 n))
    · exact (SubmoduleSystem.Sub.monoIdentity _ (inf_le_left.trans (hwu n))).trans
        (submoduleSystemSubLe_9 T ω hT n (hIdealIdentity_67 n))

end ZeroFreeHalfPlane.Field
