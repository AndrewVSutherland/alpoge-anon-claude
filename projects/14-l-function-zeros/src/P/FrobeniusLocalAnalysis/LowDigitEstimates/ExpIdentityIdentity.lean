module

public import P.GaloisPrimeEstimates.ResidueCoordinates.SubmoduleExpIdentity2

@[expose] public section

noncomputable section
open scoped BigOperators NumberField
namespace ArtinLSeries.MulDvdMulRightIndexNonemptyTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]
  {b : Module.Basis D ℤ (𝓞 L)} {c : ℝ}

theorem reprIdentity_6 (N : ℕ) (y : 𝓞 L) (j : D) : b.repr ((N : 𝓞 L) * y) j = (N : ℤ) * b.repr y j := by
  rw [← nsmul_eq_mul, map_nsmul, Finsupp.smul_apply, nsmul_eq_mul]

theorem expIdentityIdentity_30 (G : BasisPrimesNeZeroData b c) (M' : ℕ) [NeZero M'] [NeZero ((G.q₀ : ℕ) ^ G.n)]
    (hM : G.M 0 = (G.q₀ : ℕ) ^ G.n * M') (a : expIdentity D ((G.q₀ : ℕ) ^ G.n)) (h : expIdentity D M') :
    CoeAddRightZifyTheory.expIdentity_23 G M' hM (a, h) =
      expIdentity_2 b (G.M 0) (lieLeNorm b a + ((G.q₀ : ℕ) ^ G.n : 𝓞 L) * lieLeNorm b h) := by
  funext j
  rw [CoeAddRightZifyTheory.expIdentity_23, RingEquivCongrModEqOfLtTheory.expIdentityEqZMod]
  have e : ((G.q₀ : ℕ) ^ G.n : 𝓞 L) = (((G.q₀ : ℕ) ^ G.n : ℕ) : 𝓞 L) := by push_cast; rfl
  simp only [expIdentity_2, e, map_add, Finsupp.add_apply, reprIdentity_6, reprIdentity]
  push_cast
  rfl

theorem expIdentityEqZMod_4 (G : BasisPrimesNeZeroData b c) (M' : ℕ) [NeZero M'] [NeZero ((G.q₀ : ℕ) ^ G.n)]
    (hM : G.M 0 = (G.q₀ : ℕ) ^ G.n * M') (y : expIdentity D (G.M 0)) (j : D) :
    ((CoeAddRightZifyTheory.expIdentity_23 G M' hM).symm y).1 j =
      ZMod.castHom (hM ▸ dvd_mul_right _ _ : (G.q₀ : ℕ) ^ G.n ∣ G.M 0) _ (y j) := by
  set p := (CoeAddRightZifyTheory.expIdentity_23 G M' hM).symm y
  have hy : y = CoeAddRightZifyTheory.expIdentity_23 G M' hM p := (Equiv.apply_symm_apply _ y).symm
  rw [hy, CoeAddRightZifyTheory.expIdentity_23, RingEquivCongrModEqOfLtTheory.expIdentityEqZMod, map_natCast, Nat.cast_add, Nat.cast_mul,
    ZMod.natCast_self, zero_mul, add_zero, ZMod.natCast_zmod_val]

theorem equivPermIdentity_33 (G : BasisPrimesNeZeroData b c) (hπ : ∀ k, G.π k = ((G.q₀ : ℕ) : 𝓞 L)) :
    ∃ B : ℕ, (G.q₀ : ℕ) ^ G.n ∣ B ∧ G.equivPerm_2 = (B : 𝓞 L) := by
  refine ⟨∑ k ∈ Finset.range G.n, G.s ^ k * (G.q₀ : ℕ) ^ (G.n - k), Finset.dvd_sum fun k hk => ?_, ?_⟩
  · have hk : k ≤ G.n := (Finset.mem_range.1 hk).le
    have h1 : (G.q₀ : ℕ) ^ k ∣ G.s ^ k := by
      rw [BasisPrimesNeZeroData.s, ← pow_mul]
      exact Nat.pow_dvd_pow _ (Nat.le_mul_of_pos_left k (by have := G.oneBound_16; omega))
    have h2 : (G.q₀ : ℕ) ^ G.n = (G.q₀ : ℕ) ^ k * (G.q₀ : ℕ) ^ (G.n - k) := by
      rw [← pow_add, Nat.add_sub_cancel' hk]
    rw [h2]
    exact mul_dvd_mul_right h1 _
  · unfold BasisPrimesNeZeroData.equivPerm_2 BasisPrimesNeZeroData.icoInProof
    push_cast
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [hπ, Finset.prod_const, Nat.card_Ico]

theorem expIdentityIdentity_27 (G : BasisPrimesNeZeroData b c) (hπ : ∀ k, G.π k = ((G.q₀ : ℕ) : 𝓞 L)) (M' : ℕ) [NeZero M']
    [NeZero ((G.q₀ : ℕ) ^ G.n)] (hM : G.M 0 = (G.q₀ : ℕ) ^ G.n * M') (j : ℕ) (ω : MixedSampleSpace) :
    ((CoeAddRightZifyTheory.expIdentity_23 G M' hM).symm (BasisLamTheory.top G j ω)).1 =
      ((CoeAddRightZifyTheory.expIdentity_23 G M' hM).symm (BasisLamTheory.top G 0 ω)).1 := by
  obtain ⟨B, hB, hbe⟩ := equivPermIdentity_33 G hπ
  have hS : (G.q₀ : ℕ) ^ G.n ∣ G.S :=
    Nat.pow_dvd_pow _ (Nat.le_mul_of_pos_left G.n (by have := G.oneBound_16; omega))
  have key : ∀ i : ℕ, ∀ d : D, ((CoeAddRightZifyTheory.expIdentity_23 G M' hM).symm (BasisLamTheory.top G i ω)).1 d =
      ((b.repr (BasisLamTheory.lam G ω) d : ℤ) : ZMod ((G.q₀ : ℕ) ^ G.n)) := by
    intro i d
    rw [expIdentityEqZMod_4]
    simp only [BasisLamTheory.top, expIdentity_2, map_intCast, hbe, map_add, Finsupp.add_apply, reprIdentity_6]
    rw [Int.cast_add, Int.cast_add, Int.cast_mul, Int.cast_mul, Int.cast_natCast, Int.cast_natCast,
      (ZMod.natCast_eq_zero_iff _ _).2 hB, (ZMod.natCast_eq_zero_iff _ _).2 hS]
    ring
  funext d
  rw [key j d, key 0 d]

theorem expIdentityIdentity_4 (G : BasisPrimesNeZeroData b c) (hπ : ∀ k, G.π k = ((G.q₀ : ℕ) : 𝓞 L)) (hN : G.N = 2) (hn : 0 < G.n)
    (M' : ℕ) [NeZero M'] [NeZero ((G.q₀ : ℕ) ^ G.n)] (hM : G.M 0 = (G.q₀ : ℕ) ^ G.n * M') :
    ∃ (g : ℕ → mixedRenamingGroup) (E : MixedSampleSpace → expIdentity D ((G.q₀ : ℕ) ^ G.n)) (H : Fin 2 → MixedSampleSpace → expIdentity D M'),
      (∀ j < G.N, (∀ k < G.n, moveVar (g j) (G.X k) = fun ω => expIdentity_3 b (G.X k ω) (G.icoInProof k * lieLeNorm b (G.unpairPair j ω))) ∧
        moveVar (g j) G.Z = G.ZcImpl j) ∧
      IsUniformLocal (fun ω => (E ω, H 0 ω, H 1 ω, fun k : {k : Fin G.n // 1 ≤ k.1} => G.X k.1 ω)) ∧
      ∀ j : Fin 2, eventProbability (fun ω => moveVar (g j.1) (fun ω => expIdentity_2 b (G.M 0) (G.factorialBound 0 ω)) ω ≠
        expIdentity_2 b (G.M 0) (lieLeNorm b (E ω) + ((G.q₀ : ℕ) ^ G.n : 𝓞 L) * lieLeNorm b (H j ω))) ≤
        2 * G.n * Fintype.card D / G.u := by
  classical
  have hg : ∀ j : ℕ, ∃ g : mixedRenamingGroup, j < G.N →
      (∀ k < G.n, moveVar g (G.X k) = fun ω => expIdentity_3 b (G.X k ω) (G.icoInProof k * lieLeNorm b (G.unpairPair j ω))) ∧
        moveVar g G.Z = G.ZcImpl j := by
    intro j
    by_cases hj : j < G.N
    · obtain ⟨g, hg⟩ := BasisLamTheory.logBound_8 G hj
      exact ⟨g, fun _ => hg⟩
    · exact ⟨1, fun h => absurd h hj⟩
  choose g hg using hg
  refine ⟨g, CoeAddRightZifyTheory.submoduleExpIdentity_28 G M' hM, fun j => CoeAddRightZifyTheory.submoduleExpIdentity_27 G M' hM j.1,
    fun j hj => hg j hj, CoeAddRightZifyTheory.finrankBoundKey G hπ hN hn M' hM, ?_⟩
  intro j
  have hj : j.1 < G.N := by rw [hN]; exact j.2
  have hu : (0 : ℝ) < G.u := by exact_mod_cast pow_pos G.q₀.2.pos _
  have hd : (1 : ℝ) ≤ Fintype.card D := by
    have : Nonempty D := b.index_nonempty
    exact_mod_cast Fintype.card_pos
  calc eventProbability (fun ω => moveVar (g j.1) (fun ω => expIdentity_2 b (G.M 0) (G.factorialBound 0 ω)) ω ≠
        expIdentity_2 b (G.M 0) (lieLeNorm b (CoeAddRightZifyTheory.submoduleExpIdentity_28 G M' hM ω) +
          ((G.q₀ : ℕ) ^ G.n : 𝓞 L) * lieLeNorm b (CoeAddRightZifyTheory.submoduleExpIdentity_27 G M' hM j.1 ω)))
      ≤ eventProbability (fun ω => ∃ k ∈ Finset.range G.n, lieLeNorm b (expIdentity_3 b (G.X k ω) (G.icoInProof k * lieLeNorm b (G.unpairPair j.1 ω))) ≠
          lieLeNorm b (G.X k ω) + G.icoInProof k * lieLeNorm b (G.unpairPair j.1 ω)) := by
        refine AbsSubLeExpectEqSumDivCardTheory.measureRealMonoSubmoduleLe fun ω hNeInProof => ?_
        by_contra hno
        push_neg at hno
        apply hNeInProof
        have hX : ∀ k ∈ Finset.range G.n, (G.s : 𝓞 L) ^ k * lieLeNorm b (G.X k ((g j.1).1.symm ω)) =
            (G.s : 𝓞 L) ^ k * lieLeNorm b (G.X k ω) + (G.s : 𝓞 L) ^ k * G.icoInProof k * lieLeNorm b (G.unpairPair j.1 ω) := by
          intro k hk
          have h1 : G.X k ((g j.1).1.symm ω) = expIdentity_3 b (G.X k ω) (G.icoInProof k * lieLeNorm b (G.unpairPair j.1 ω)) :=
            congrFun ((hg j.1 hj).1 k (Finset.mem_range.1 hk)) ω
          rw [h1, hno k hk]
          ring
        have hZImpl : G.Z ((g j.1).1.symm ω) = G.ZcImpl j.1 ω := congrFun (hg j.1 hj).2 ω
        have hsum : BasisLamTheory.lam G ((g j.1).1.symm ω) + (G.S : 𝓞 L) * lieLeNorm b (G.Z ((g j.1).1.symm ω)) =
            BasisLamTheory.lam G ω + G.equivPerm_2 * lieLeNorm b (G.unpairPair j.1 ω) + (G.S : 𝓞 L) * lieLeNorm b (G.ZcImpl j.1 ω) := by
          unfold BasisLamTheory.lam
          rw [Finset.sum_congr rfl hX, Finset.sum_add_distrib, hZImpl]
          unfold BasisPrimesNeZeroData.equivPerm_2
          rw [Finset.sum_mul]
        show expIdentity_2 b (G.M 0) (G.factorialBound 0 ((g j.1).1.symm ω)) = _
        rw [BasisLamTheory.factorialBoundEqLam G, zModIdentity_2, hsum, ← expIdentityIdentity_30 G M' hM]
        have hp : (CoeAddRightZifyTheory.submoduleExpIdentity_28 G M' hM ω, CoeAddRightZifyTheory.submoduleExpIdentity_27 G M' hM j.1 ω) =
            (CoeAddRightZifyTheory.expIdentity_23 G M' hM).symm (BasisLamTheory.top G j.1 ω) :=
          Prod.ext (expIdentityIdentity_27 G hπ M' hM j.1 ω).symm rfl
        rw [hp, Equiv.apply_symm_apply]
        rfl
    _ ≤ ∑ k ∈ Finset.range G.n, 1 / (G.u : ℝ) :=
        (BasisLamTheory.sumBound_3 _ _).trans
          (Finset.sum_le_sum fun k hk => BasisLamTheory.addBound_222 G hj (Finset.mem_range.1 hk))
    _ = (G.n : ℝ) / G.u := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
    _ ≤ 2 * G.n * Fintype.card D / G.u := by
        rw [div_le_div_iff_of_pos_right hu]
        have : (0 : ℝ) ≤ G.n := Nat.cast_nonneg _
        nlinarith

end ArtinLSeries.MulDvdMulRightIndexNonemptyTheory

end
