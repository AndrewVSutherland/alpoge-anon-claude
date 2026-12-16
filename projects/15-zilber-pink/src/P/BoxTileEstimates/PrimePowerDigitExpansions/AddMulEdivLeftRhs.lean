module
public import P.BoxTileEstimates.PrimePowerDigitExpansions.Small
public import P.BoxTileEstimates.PrimePowerDigitExpansions.FactorialBoundEqRange
public import P.BoxTileEstimates.PrimePowerDigitExpansions.ToJToX

@[expose] public section

open scoped BigOperators
namespace ZeroFreeHalfPlane
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry

namespace PrimesSubmoduleZModTopData
variable (L : PrimesSubmoduleZModTopData)

theorem unfoldMeasureRealMonoLe_8 {A B : MixedSampleSpace → Prop} (h : ∀ ω, A ω → B ω) : eventProbability A ≤ eventProbability B := by
  unfold eventProbability
  exact MeasureTheory.measureReal_mono fun ω hω => h ω hω

theorem sumBound_3 (s : Finset ℕ) (A : ℕ → MixedSampleSpace → Prop) :
    eventProbability (fun ω => ∃ k ∈ s, A k ω) ≤ ∑ k ∈ s, eventProbability (A k) := by
  unfold eventProbability
  have h : {ω | ∃ k ∈ s, A k ω} = ⋃ k ∈ s, {ω | A k ω} := by
    ext ω
    simp
  rw [h]
  exact MeasureTheory.measureReal_biUnion_finset_le _ _

theorem mulIdentity_1275 (a : ℤ) {c d : ℤ} (hc : 0 < c) (hd : 0 < d) : a % (c * d) / c = a / c % d := by
  conv_rhs => rw [← Int.mul_ediv_add_emod a (c * d)]
  rw [show c * d * (a / (c * d)) + a % (c * d) = a % (c * d) + c * (d * (a / (c * d))) by ring,
    Int.add_mul_ediv_left _ _ hc.ne', Int.add_mul_emod_self_left]
  have h0 : 0 ≤ a % (c * d) / c := Int.ediv_nonneg (Int.emod_nonneg _ (mul_pos hc hd).ne') hc.le
  have h1 : a % (c * d) / c < d := by
    apply Int.ediv_lt_of_lt_mul hc
    have := Int.emod_lt_of_pos a (mul_pos hc hd)
    linarith [mul_comm c d]
  exact (Int.emod_eq_of_lt h0 h1).symm

theorem logBound_8 {j : ℕ} (hj : j < L.N) : ∃ g : mixedRenamingGroup,
    (∀ k < L.n, moveVar g (L.X k) = mvPolynomialPolynomial_2 (L.X k) (fun ω => (L.q₀ : ℤ) ^ (L.n - k) * lieLeNorm (L.unpairPair j) ω)) ∧
      moveVar g L.Z = L.ZcImpl j := by
  let V' : MixedSampleSpace → L.IsCompactIsOpenCondition × L.ZModCarrier_6 := fun ω =>
    ((fun k : Fin L.n => mvPolynomialPolynomial_2 (L.X k) (fun ω => (L.q₀ : ℤ) ^ (L.n - k) * lieLeNorm (L.unpairPair j) ω) ω), L.ZcImpl j ω)
  have hV := L.valuationIdentityToX_2
  have hV' : IsUniformLocal V' := by
    obtain ⟨hE, -, hi⟩ := indepIff.mp (L.unpairPair_4 hj)
    have := (Indep.mvPolynomialDvdAeval hE hi fun r : L.ZModZModCarrierCarrier => Equiv.addRight
      ((fun k : Fin L.n => (((L.q₀ : ℤ) ^ (L.n - k) * (r.val : ℤ) : ℤ) :
        ZMod ((L.q₀ : ℕ) ^ (L.b + 2 * L.b * (L.n - k - 1) + L.b₀)))), (0 : L.ZModCarrier_6))).1
    convert this using 1
    funext ω
    refine Prod.ext ?_ ?_
    · rfl
    · exact (add_zero _).symm
  obtain ⟨g, hg⟩ := conj' hV.1 hV'.1 (ExportDependsOnTheory.bothInProof hV hV')
  refine ⟨g, fun k hk => ?_, ?_⟩
  · funext ω
    exact congrFun (congrArg Prod.fst (congrFun hg ω)) ⟨k, hk⟩
  · funext ω
    exact congrArg Prod.snd (congrFun hg ω)

def V (j k : ℕ) : MixedSampleSpace → ℤ := fun ω => (L.q₀ : ℤ) ^ (L.n - k) * lieLeNorm (L.unpairPair j) ω

theorem mulIdentity_254 : (L.s : ℤ) = (L.aevalIdentity_2 : ℤ) * (L.q₀ : ℤ) := by
  have := L.oneLeB
  simp only [s, aevalIdentity_2]
  push_cast
  rw [← pow_succ]
  congr 1
  omega

theorem powEqAevalIdentity_2 {k : ℕ} (hk : k ≤ L.n) :
    (L.s : ℤ) ^ k * (L.q₀ : ℤ) ^ (L.n - k) = (L.q₀ : ℤ) ^ L.n * (L.aevalIdentity_2 : ℤ) ^ k := by
  rw [L.mulIdentity_254, mul_pow, mul_assoc, ← pow_add, show k + (L.n - k) = L.n by omega]
  ring

theorem powIdentity_490 : (L.M 0 : ℤ) = (L.q₀ : ℤ) ^ L.n * (L.toJInProof : ℤ) := by
  have h2 : L.n ≤ 2 * L.b * L.n := Nat.le_mul_of_pos_left _ (by have := L.oneLeB; omega)
  have he : 2 * L.b * (L.n - 0) + L.b₀ = L.n + (2 * L.b * L.n + L.b₀ - L.n) := by
    rw [Nat.sub_zero]
    omega
  simp only [M, toJInProof]
  rw [he, pow_add]
  push_cast
  ring

theorem topEqSubmoduleSize {j : ℕ} {g : mixedRenamingGroup} (hg : (∀ k < L.n, moveVar g (L.X k) = mvPolynomialPolynomial_2 (L.X k) (L.V j k)) ∧ moveVar g L.Z = L.ZcImpl j)
    (ω : MixedSampleSpace) (hω : ∀ k ∈ Finset.range L.n, lieLeNorm (mvPolynomialPolynomial_2 (L.X k) (L.V j k)) ω = lieLeNorm (L.X k) ω + L.V j k ω) :
    moveVar g (fun ω => L.factorialBound 0 ω / (L.q₀ : ℤ) ^ L.n) ω = lieLeNorm (L.Yv j) ω := by
  have hq0Impl : (0 : ℤ) < (L.q₀ : ℤ) := by exact_mod_cast L.q₀.2.pos
  have hX : ∀ k ∈ Finset.range L.n, (L.s : ℤ) ^ k * lieLeNorm (L.X k) (g.1.symm ω) =
      (L.s : ℤ) ^ k * lieLeNorm (L.X k) ω + (L.q₀ : ℤ) ^ L.n * ((L.aevalIdentity_2 : ℤ) ^ k * lieLeNorm (L.unpairPair j) ω) := by
    intro k hk
    have h1 := congrFun (hg.1 k (Finset.mem_range.mp hk)) ω
    have h2 : lieLeNorm (L.X k) (g.1.symm ω) = lieLeNorm (mvPolynomialPolynomial_2 (L.X k) (L.V j k)) ω := by
      simp only [lieLeNorm]
      rw [← h1]
      rfl
    rw [h2, hω k hk]
    simp only [V]
    rw [mul_add, ← mul_assoc, L.powEqAevalIdentity_2 (Finset.mem_range.mp hk).le]
    ring
  have hZImpl : lieLeNorm L.Z (g.1.symm ω) = lieLeNorm (L.ZcImpl j) ω := by
    have h1 := congrFun hg.2 ω
    simp only [lieLeNorm]
    rw [← h1]
    rfl
  show L.factorialBound 0 (g.1.symm ω) / (L.q₀ : ℤ) ^ L.n = _
  have hsum : ∑ k ∈ Finset.range L.n, (L.s : ℤ) ^ k * lieLeNorm (L.X k) (g.1.symm ω) +
      (L.s : ℤ) ^ L.n * lieLeNorm L.Z (g.1.symm ω) =
      ∑ k ∈ Finset.range L.n, (L.s : ℤ) ^ k * lieLeNorm (L.X k) ω +
        (L.q₀ : ℤ) ^ L.n * (L.ρ * lieLeNorm (L.unpairPair j) ω + (L.aevalIdentity_2 : ℤ) ^ L.n * lieLeNorm (L.ZcImpl j) ω) := by
    rw [Finset.sum_congr rfl hX, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, hZImpl]
    have hs := L.powEqAevalIdentity_2 (le_refl L.n)
    rw [Nat.sub_self, pow_zero, mul_one] at hs
    rw [hs]
    simp only [ρ]
    ring
  set W := ∑ k ∈ Finset.range L.n, (L.s : ℤ) ^ k * lieLeNorm (L.X k) ω with hWdef
  have hPosOfNeZeroIdentity_13 : (0 : ℤ) < (L.toJInProof : ℤ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne L.toJInProof)
  have lhs : L.factorialBound 0 (g.1.symm ω) / (L.q₀ : ℤ) ^ L.n =
      (W / (L.q₀ : ℤ) ^ L.n + (L.ρ * lieLeNorm (L.unpairPair j) ω + (L.aevalIdentity_2 : ℤ) ^ L.n * lieLeNorm (L.ZcImpl j) ω)) % (L.toJInProof : ℤ) := by
    rw [L.factorialBoundEqRange, hsum, L.powIdentity_490, mulIdentity_1275 _ (pow_pos hq0Impl _) hPosOfNeZeroIdentity_13,
      Int.add_mul_ediv_left _ _ (pow_pos hq0Impl _).ne']
  have hW : L.matrixSubmodule (L.submoduleZModEqCol ω) = W / (L.q₀ : ℤ) ^ L.n := by
    unfold matrixSubmodule
    congr 1
    exact Fin.sum_univ_eq_sum_range (fun i => (L.s : ℤ) ^ i * lieLeNorm (L.X i) ω) L.n
  have rhs : lieLeNorm (L.Yv j) ω =
      (W / (L.q₀ : ℤ) ^ L.n + (L.ρ * lieLeNorm (L.unpairPair j) ω + (L.aevalIdentity_2 : ℤ) ^ L.n * lieLeNorm (L.ZcImpl j) ω)) % (L.toJInProof : ℤ) := by
    show (((L.Yv j ω).val : ℕ) : ℤ) = _
    rw [show L.Yv j ω = ((L.matrixSubmodule (L.submoduleZModEqCol ω) + L.ρ * lieLeNorm (L.unpairPair j) ω + (L.aevalIdentity_2 : ℤ) ^ L.n * lieLeNorm (L.ZcImpl j) ω : ℤ) :
      ZMod L.toJInProof) from rfl, ZMod.val_intCast, hW, add_assoc]
  exact lhs.trans rhs.symm

theorem addBound_222 {j k : ℕ} (hj : j < L.N) (hk : k < L.n) :
    eventProbability (fun ω => lieLeNorm (mvPolynomialPolynomial_2 (L.X k) (L.V j k)) ω ≠ lieLeNorm (L.X k) ω + L.V j k ω) ≤ 1 / (L.u : ℝ) := by
  obtain ⟨algebraicClosureInProof_18, -, hi⟩ := indepIff.mp L.valuationIdentityToX
  have hU : IsUniformLocal (L.X k) := (iffCardSubmoduleIndep.mp algebraicClosureInProof_18).1 ⟨k, hk⟩
  have hI : Indep (L.X k) (L.V j k) := hi.mono (fun ω ω' h => congrFun h ⟨k, hk⟩) fun ω ω' h => by
    have := congrFun h ⟨j, hj⟩
    simp only [MvPolynomialTotalDegreeCondition, Prod.mk.injEq] at this
    simp only [V, lieLeNorm, this.1]
  have hq1Impl : (1 : ℝ) ≤ ((L.q₀ : ℕ) : ℝ) := by exact_mod_cast L.q₀.2.one_lt.le
  have hCastPosIdentity : (0 : ℝ) < ((L.q₀ : ℕ) : ℝ) := by linarith
  have hb : ∀ ω, |((L.V j k ω : ℤ) : ℝ)| ≤ ((L.q₀ : ℕ) : ℝ) ^ (L.n - k) * ((L.q₀ : ℕ) : ℝ) ^ L.b₁ := by
    intro ω
    have h := valueNonneg_245 (L.unpairPair j) ω
    have h0 : (0 : ℝ) ≤ (lieLeNorm (L.unpairPair j) ω : ℝ) := by exact_mod_cast h.1
    have h1 : (lieLeNorm (L.unpairPair j) ω : ℝ) ≤ ((L.q₀ : ℕ) : ℝ) ^ L.b₁ := by exact_mod_cast h.2.le
    simp only [V]
    push_cast
    rw [abs_of_nonneg (mul_nonneg (pow_nonneg hCastPosIdentity.le _) h0)]
    exact mul_le_mul_of_nonneg_left h1 (pow_nonneg hCastPosIdentity.le _)
  refine (submoduleZModLePow hU hI hb).trans ?_
  have h2 : L.n ≤ 2 * L.b * L.n := Nat.le_mul_of_pos_left _ (by have := L.oneLeB; omega)
  have h3 := L.hAddBound_2
  rw [div_le_div_iff₀ (by push_cast; exact pow_pos hCastPosIdentity _) (by push_cast; exact pow_pos hCastPosIdentity _), one_mul]
  push_cast
  rw [← pow_add, ← pow_add]
  exact pow_le_pow_right₀ hq1Impl (by omega)

theorem locLeAdd_2 {j : ℕ} (hj : j < L.N) {g : mixedRenamingGroup}
    (hg : (∀ k < L.n, moveVar g (L.X k) = mvPolynomialPolynomial_2 (L.X k) (L.V j k)) ∧ moveVar g L.Z = L.ZcImpl j) :
    eventProbability (fun ω => moveVar g (fun ω => L.factorialBound 0 ω / (L.q₀ : ℤ) ^ L.n) ω ≠ lieLeNorm (L.Yv j) ω) ≤
      ((L.n : ℝ) + 2) / L.u := by
  have h1 : eventProbability (fun ω => moveVar g (fun ω => L.factorialBound 0 ω / (L.q₀ : ℤ) ^ L.n) ω ≠ lieLeNorm (L.Yv j) ω) ≤
      eventProbability (fun ω => ∃ k ∈ Finset.range L.n, lieLeNorm (mvPolynomialPolynomial_2 (L.X k) (L.V j k)) ω ≠ lieLeNorm (L.X k) ω + L.V j k ω) := by
    refine unfoldMeasureRealMonoLe_8 fun ω hNeInProof => ?_
    by_contra hno
    push_neg at hno
    exact hNeInProof (L.topEqSubmoduleSize hg ω hno)
  refine h1.trans ((sumBound_3 _ _).trans ?_)
  calc ∑ k ∈ Finset.range L.n, eventProbability (fun ω => lieLeNorm (mvPolynomialPolynomial_2 (L.X k) (L.V j k)) ω ≠ lieLeNorm (L.X k) ω + L.V j k ω)
      ≤ ∑ _k ∈ Finset.range L.n, 1 / (L.u : ℝ) :=
        Finset.sum_le_sum fun k hk => L.addBound_222 hj (Finset.mem_range.mp hk)
    _ = (L.n : ℝ) / L.u := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
    _ ≤ ((L.n : ℝ) + 2) / L.u := by gcongr <;> linarith

theorem integralEqSum : ∃ (g : ℕ → mixedRenamingGroup) (Y : ℕ → MixedSampleSpace → ZMod ((L.q₀ : ℕ) ^ (2 * L.b * L.n + L.b₀ - L.n))),
    (∀ j < L.N, (∀ k < L.n, moveVar (g j) (L.X k) =
        mvPolynomialPolynomial_2 (L.X k) (fun ω => (L.q₀ : ℤ) ^ (L.n - k) * lieLeNorm (L.unpairPair j) ω)) ∧ moveVar (g j) L.Z = L.ZcImpl j) ∧
      IsUniformLocal (fun ω (j : Fin L.N) => Y j ω) ∧
      ∀ j < L.N, eventProbability (fun ω => moveVar (g j) (fun ω => L.factorialBound 0 ω / (L.q₀ : ℤ) ^ L.n) ω ≠ lieLeNorm (Y j) ω) ≤
        ((L.n : ℝ) + 2) / L.u := by
  have hg : ∀ j : ℕ, ∃ g : mixedRenamingGroup, j < L.N →
      (∀ k < L.n, moveVar g (L.X k) = mvPolynomialPolynomial_2 (L.X k) (L.V j k)) ∧ moveVar g L.Z = L.ZcImpl j := by
    intro j
    by_cases hj : j < L.N
    · obtain ⟨g, hg⟩ := L.logBound_8 hj
      exact ⟨g, fun _ => hg⟩
    · exact ⟨1, fun h => absurd h hj⟩
  choose g hg using hg
  exact ⟨g, L.Yv, fun j hj => hg j hj, L.indepIffSubmoduleZModGt, fun j hj => L.locLeAdd_2 hj (hg j hj)⟩

end PrimesSubmoduleZModTopData
end ZeroFreeHalfPlane
