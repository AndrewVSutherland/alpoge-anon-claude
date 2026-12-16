module
public import P.GaloisPrimeEstimates.TruncatedTowers.TruncEqZero
public import P.GaloisPrimeEstimates.TruncatedTowers.Trunc
public import P.GaloisPrimeEstimates.ScaleParameters.LamCondition
public import P.GaloisPrimeEstimates.TruncatedTowers.ZModIntermediateField
public import P.GaloisPrimeEstimates.TruncatedTowers.IteEqRightOfEqFalseEqFalse

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace ZeroFreeHalfPlane
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction

namespace PrimesSubmoduleZModTopData
variable (L : PrimesSubmoduleZModTopData)

def inlInr_16 (k : ℕ) : Option (Fin k ⊕ Fin (L.n - k)) → ℕ
  | none => k
  | some (.inl a) => a
  | some (.inr b) => k + 1 + b

def truncInlInr {g : TendstoFinsetSumCondition} {Lp : ℕ} (t : TowerConstantsImpl g Lp) (k : ℕ) : Option (Fin k ⊕ Fin (L.n - k)) → ℕ → ℝ → ℝ≥0 :=
  fun α => (t.trunc (L.n - L.inlInr_16 k α)).of_applyInProof

def submoduleInProof_266 (k : ℕ) (v : MixedSampleSpace → ℤ) : Option (Fin k ⊕ Fin (L.n - k)) → MixedSampleSpace → ℤ :=
  fun α => α.elim v fun β => L.submoduleInProof_84 k (L.inlInr_16 k (some β))

def submoduleInProof_253 (c : ℤ) (k : ℕ) (v : MixedSampleSpace → ℤ) : Option (Fin k ⊕ Fin (L.n - k)) → MixedSampleSpace → ℤ :=
  fun α => α.elim v fun β => L.submoduleInProof_97 c k (L.inlInr_16 k (some β))


private theorem submoduleEqElim_3 (k : ℕ) (hk : k < L.n) (v : MixedSampleSpace → ℤ) :
    L.submoduleInProof_266 k v = fun α => α.elim v fun β => lieLeNorm (ZeroHomSizeLeTheory.submoduleZMod_28 L k β) := by
  funext α
  rcases α with _ | a | b
  · rfl
  · exact (ZeroHomSizeLeTheory.submoduleIdentity_17 L k hk (.inl a)).symm
  · exact (ZeroHomSizeLeTheory.submoduleIdentity_17 L k hk (.inr b)).symm

private theorem submoduleEqElim_7 {c : ℤ} (hc : c = 0 ∨ c = 1) (k : ℕ) (hk : k < L.n) (v : MixedSampleSpace → ℤ) :
    L.submoduleInProof_253 c k v = fun α => α.elim v fun β => lieLeNorm (ZeroHomSizeLeTheory.submoduleZMod_32 L c k β) := by
  funext α
  rcases α with _ | a | b
  · rfl
  · exact (ZeroHomSizeLeTheory.submoduleIdentity_16 L hc k hk (.inl a)).symm
  · exact (ZeroHomSizeLeTheory.submoduleIdentity_16 L hc k hk (.inr b)).symm

theorem submoduleIdentity_26 (hR : PrimesCardCondition) : ∃ c : ℕ, ∀ (w : PairMemDomUpperData) (sc : UltrafilterTendstoAtTopRepData) (g : TendstoFinsetSumCondition) (Lp : ℕ) (t : TowerConstantsImpl g Lp)
    (L : PrimesSubmoduleZModTopData) (G₀ e₀ ε₀ : ℝ), L.SignIdentityWittVectorCondition c sc g t G₀ e₀ ε₀ → ∀ k < L.n,
    (∀ x x' : w.A.M.F, w.SubmoduleZModCondition sc (L.truncInlInr t k) (L.submoduleInProof_266 k (lieLeNorm (L.X k))) x →
      w.SubmoduleZModCondition sc (L.truncInlInr t k) (L.submoduleInProof_266 k (L.factorialBound k)) x' →
      dist ((w.A.pl L.q₀).isUnitIffEval (g.β.toNNReal • x')) ((w.A.pl L.q₀).isUnitIffEval (g.β.toNNReal • x)) ≤ g.β / sc.T) ∧
    ∀ c' : ℤ, (c' = 0 ∨ c' = 1) →
    ∀ x x' : w.A.M.F, w.SubmoduleZModCondition sc (L.truncInlInr t k) (L.submoduleInProof_253 c' k (lieLeNorm (L.X k))) x →
      w.SubmoduleZModCondition sc (L.truncInlInr t k) (L.submoduleInProof_253 c' k (L.small (L.submoduleInProof_73 c') k)) x' →
      dist ((w.A.pl L.q₀).isUnitIffEval (g.β.toNNReal • x')) ((w.A.pl L.q₀).isUnitIffEval (g.β.toNNReal • x)) ≤ g.β / sc.T := by
  classical
  obtain ⟨c₀, H⟩ := hR
  refine ⟨c₀, fun w sc g Lp t L G₀ e₀ ε₀ hF k hk => ?_⟩
  have hq : ∀ e, NeZero ((L.q₀ : ℕ) ^ e) := ZeroHomSizeLeTheory.neZeroInProof_9 L
  have hτ := sc.valuePos_2
  have hT := sc.tEqLeSelfPowLe
  obtain ⟨j0Impl, hj0⟩ : ∃ j : Fin (L.n - k), (j : ℕ) = 0 := ⟨⟨0, by omega⟩, rfl⟩
  obtain ⟨l, hl1Impl, hl2Impl⟩ := t.truncIdentity_7 (r := L.n - k) (by omega) (by rw [hF.n_eq]; omega)
  have e1 : L.n - L.inlInr_16 k (some (.inr j0Impl)) = L.n - k - 1 := by simp only [inlInr_16, hj0]; omega
  have hw1 : ∀ i, l ≤ i → i < l + Lp → (t.trunc (L.n - L.inlInr_16 k none)).f i =
      (t.trunc (L.n - L.inlInr_16 k (some (.inr j0Impl)))).f i + 1 := by
    rw [e1]
    exact hl1Impl
  have hw2Impl : ∀ i, (i < l ∨ l + Lp ≤ i) → (t.trunc (L.n - L.inlInr_16 k none)).f i =
      (t.trunc (L.n - L.inlInr_16 k (some (.inr j0Impl)))).f i := by
    rw [e1]
    exact hl2Impl
  have hf : ∀ (α : Option (Fin k ⊕ Fin (L.n - k))) i, (t.trunc (L.n - L.inlInr_16 k α)).f i ≤ sc.n :=
    fun α i => (t.truncLeR _ i).trans ((Nat.sub_le _ _).trans hF.addBound_6)
  have hcard : (Fintype.card (Option (Fin k ⊕ Fin (L.n - k))) : ℝ) ≤ sc.T := by
    rw [Fintype.card_option, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin,
      show k + (L.n - k) + 1 = L.n + 1 by omega]
    push_cast
    linarith [hF.card_le]
  have hlowImpl : (Fintype.card ((ZeroHomSizeLeTheory.ZModCarrier_2 L k)) : ℝ) ≤ Real.exp sc.T :=
    (Nat.cast_le.mpr (ZeroHomSizeLeTheory.univLeAdd_2 L k)).trans (ZeroHomSizeLeTheory.powLeExp_14 L hF (by nlinarith))
  have hAddBound_17 : (Fintype.card ((ZeroHomSizeLeTheory.ZModCarrier_3 L k)) : ℝ) ≤ Real.exp sc.T :=
    (Nat.cast_le.mpr (ZeroHomSizeLeTheory.univLeK L k)).trans (ZeroHomSizeLeTheory.powLeExp_14 L hF (by nlinarith))
  have hN : ((L.submoduleInProof_18 k : ℕ) : ℝ) ≤ Real.exp sc.T := by
    have : 2 * L.b * (L.n - k - 1) ≤ 2 * L.b * L.n := Nat.mul_le_mul_left _ (by omega)
    exact (ZeroHomSizeLeTheory.powLeExp_12 L hF (e := L.b + 2 * L.b * (L.n - k - 1) + L.b₀) (by have := L.hAddBound_2; omega)
      (by omega)).2
  have hPowIdentity_10 : 1 / (L.u : ℝ) ≤ sc.τ / 4 := by
    have h := hF.hCardBound_4
    have hu : (0 : ℝ) < L.u := Nat.cast_pos.mpr (pow_pos L.q₀.2.pos _)
    have hn : (0 : ℝ) ≤ L.n := by positivity
    rw [div_le_iff₀ hu] at h ⊢
    nlinarith
  have hq2Impl : (2 : ℝ) ≤ (L.q₀ : ℕ) := by exact_mod_cast L.q₀.2.two_le
  have hLogNonneg : Real.log (1 + ((|(0 : ℤ)| : ℤ) : ℝ)) ≤ sc.T := by simp; linarith
  have hClosedBallMembership : ∀ Y : MixedSampleSpace → ℤ, eventProbability (fun ω => lieLeNorm (L.X k) ω ≠ lieLeNorm (L.X k) ω + (0 : ℤ) * Y ω) ≤ sc.τ / 4 := by
    intro Y
    rw [ExportDependsOnTheory.valueEqZero_26 fun ω h => h (by simp)]
    linarith
  have hLowIdentity_9 : ∀ a : Fin k, IsDeterminedBy (L.X a) ((ZeroHomSizeLeTheory.low L k)) := fun a ω ω' e =>
    congrFun e ⟨⟨a, by have := a.2; omega⟩, a.2⟩
  have hCoeffIdentity : ∀ a : Fin k, sc.Y ^ sc.n * (g.β * sc.T) ^ c₀ ≤ ((L.submoduleInProof_18 a : ℕ) : ℝ) ∧
      ((L.submoduleInProof_18 a : ℕ) : ℝ) ≤ Real.exp sc.T := fun a => by
    have := a.2
    have : 2 * L.b * (L.n - a - 1) ≤ 2 * L.b * L.n := Nat.mul_le_mul_left _ (by omega)
    exact ZeroHomSizeLeTheory.powLeExp_12 L hF (by have := L.hAddBound_2; omega) (by omega)
  refine ⟨fun x x' hx hx' => ?_, fun c' hc' x x' hx hx' => ?_⟩
  · have := ZeroHomSizeLeTheory.neZeroElimSubmodule_2 L k
    rw [dist_comm]
    refine H w sc g hF.logBound L.q₀ hF.hSubalgebraBound (Fin k) (Fin (L.n - k)) j0Impl hcard
      (fun α => t.trunc (L.n - L.inlInr_16 k α)) (fun _ _ => rfl) hf l Lp hw1 hw2Impl hF.logPos
      (L.submoduleInProof_18 k) ((ZeroHomSizeLeTheory.ZModCarrier_2 L k)) ((ZeroHomSizeLeTheory.ZModCarrier_3 L k)) (L.X k) ((ZeroHomSizeLeTheory.low L k)) ((ZeroHomSizeLeTheory.high L k)) hlowImpl hAddBound_17 ((ZeroHomSizeLeTheory.posGt_2 L k hk))
      ((ZeroHomSizeLeTheory.elimSubmodule_3 L k)) ((ZeroHomSizeLeTheory.submoduleZMod_28 L k)) ?_ hLowIdentity_9 ?_ ?_ ?_ ?_ hN 0 (L.s : ℤ) ?_ hLogNonneg ?_ (lieLeNorm (L.X k)) (L.factorialBound k)
      (ZeroHomSizeLeTheory.locInProof_32 (ZeroHomSizeLeTheory.indepIffBlank L hk)) ?_ (hClosedBallMembership _) ?_ x x' ?_ ?_
    · rintro (a | b)
      · exact ZeroHomSizeLeTheory.indepIffBlank L (by have := a.2; omega)
      · exact L.factorialBoundGt (by have := b.2; omega)
    · intro b ω ω' e
      have := b.2
      refine ZeroHomSizeLeTheory.submoduleInProof_275 (L.factorialBoundGt_2 (k := k + 1 + b) (by omega)) ω ω' ?_
      simp only [ZeroHomSizeLeTheory.high, Prod.mk.injEq] at e
      exact Prod.ext (funext fun j => congrFun e.1 ⟨j.1, by have := j.2; omega⟩) e.2.1
    · rintro (a | b)
      · exact hCoeffIdentity a
      · have : 2 * L.b * (L.n - (k + 1 + b)) ≤ 2 * L.b * L.n := Nat.mul_le_mul_left _ (by omega)
        exact ZeroHomSizeLeTheory.powLeExp_12 L hF (by have := L.hAddBound_2; omega) (by omega)
    · intro P hP
      have : NeZero ((P : ℕ) ^ sc.n) := ⟨pow_ne_zero _ P.2.ne_zero⟩
      obtain ⟨E, hE, hpr⟩ := L.expIdentityLeCard hk.le ((P : ℕ) ^ sc.n)
      refine ZeroHomSizeLeTheory.zModLeR L k hk ((ZeroHomSizeLeTheory.submoduleZMod_28 L k)) (L.submoduleInProof_84 k) ((ZeroHomSizeLeTheory.submoduleIdentity_17 L k hk)) _ E hE (hpr.trans ?_)
      have := ZeroHomSizeLeTheory.powBoundInProof_358 L hF hP
      have : (0 : ℝ) ≤ 2 * (((P : ℕ) ^ sc.n : ℕ) : ℝ) / ((L.q₀ : ℕ) : ℝ) ^ L.b₁ := by positivity
      linarith
    · refine ZeroHomSizeLeTheory.powBoundInProof_336 L hF ?_
      rw [hj0, add_zero, Nat.sub_sub]
      omega
    · refine Int.modEq_iff_dvd.mpr ?_
      simp only [s]
      push_cast
      rw [sub_zero]
      exact dvd_pow_self _ (by have := L.oneLeB; omega)
    · rw [Int.cast_abs]
      have hs : (1 : ℝ) + |((L.s : ℤ) : ℝ)| ≤ (((L.q₀ : ℕ) ^ (2 * L.b + 1) : ℕ) : ℝ) := by
        simp only [s]
        push_cast
        rw [abs_of_nonneg (by positivity), pow_succ]
        have : (1 : ℝ) ≤ ((L.q₀ : ℕ) : ℝ) ^ (2 * L.b) := one_le_pow₀ (by linarith)
        nlinarith
      have hE : 2 * L.b + 1 ≤ 2 * L.b * L.n + L.b + L.b₀ + L.b₁ := by
        have := L.hAddBound_10
        have := L.oneLeB
        omega
      rw [Real.log_le_iff_le_exp (by positivity)]
      exact hs.trans (ZeroHomSizeLeTheory.powLeExp_14 L hF (hE.trans (Nat.le_mul_of_pos_left _ (by omega))))
    · rw [← L.factorialBoundIdentity_2 hk.le]
      exact ZeroHomSizeLeTheory.locInProof_32 (L.factorialBoundGt hk.le)
    · have e : lieLeNorm ((ZeroHomSizeLeTheory.submoduleZMod_28 L k) (.inr j0Impl)) = L.factorialBound (k + 1) := by
        rw [ZeroHomSizeLeTheory.submoduleIdentity_17 L k hk]
        simp only [Sum.elim_inr, hj0, add_zero]
        exact ite_eq_right_of_eq_false _ _ (eq_false (by omega))
      rw [e]
      exact (L.factorialBoundLeCard hk).trans hPowIdentity_10
    · rw [L.submoduleEqElim_3 k hk] at hx
      exact hx
    · rw [L.submoduleEqElim_3 k hk] at hx'
      exact hx'
  · have := ZeroHomSizeLeTheory.neZeroElimSubmodule L k
    rw [dist_comm]
    refine H w sc g hF.logBound L.q₀ hF.hSubalgebraBound (Fin k) (Fin (L.n - k)) j0Impl hcard
      (fun α => t.trunc (L.n - L.inlInr_16 k α)) (fun _ _ => rfl) hf l Lp hw1 hw2Impl hF.logPos
      (L.submoduleInProof_18 k) ((ZeroHomSizeLeTheory.ZModCarrier_2 L k)) ((ZeroHomSizeLeTheory.ZModCarrier_3 L k)) (L.X k) ((ZeroHomSizeLeTheory.low L k)) ((ZeroHomSizeLeTheory.high L k)) hlowImpl hAddBound_17 ((ZeroHomSizeLeTheory.posGt_2 L k hk))
      ((ZeroHomSizeLeTheory.elimSubmodule_2 L k)) ((ZeroHomSizeLeTheory.submoduleZMod_32 L c' k)) ?_ hLowIdentity_9 ?_ ?_ ?_ ?_ hN 0
      (if k + 1 < L.n then (L.q₀ : ℤ) else (L.q₀ : ℤ) * c') ?_ hLogNonneg ?_ (lieLeNorm (L.X k))
      (L.small (L.submoduleInProof_73 c') k) (ZeroHomSizeLeTheory.locInProof_32 (ZeroHomSizeLeTheory.indepIffBlank L hk)) ?_ (hClosedBallMembership _) ?_ x x' ?_ ?_
    · rintro (a | b)
      · exact ZeroHomSizeLeTheory.indepIffBlank L (by have := a.2; omega)
      · have := b.2
        show IsUniformLocal (submoduleInProof_2 _ (L.submoduleInProof_97 c' k (k + 1 + b)))
        by_cases h : k + 1 + (b : ℕ) < L.n
        · refine ZeroHomSizeLeTheory.submoduleInProof_248 (m := L.submoduleInProof_18 (k + 1 + b)) (by simp [ZeroHomSizeLeTheory.elimSubmodule_2, h]) ?_
          rw [ZeroHomSizeLeTheory.submoduleEqSmall_2 L c' (by omega) h]
          exact L.submoduleGt_9 hc' h
        · refine ZeroHomSizeLeTheory.submoduleInProof_248 (m := (L.q₀ : ℕ) ^ L.b₁) (by simp [ZeroHomSizeLeTheory.elimSubmodule_2, h]) ?_
          rw [show k + 1 + (b : ℕ) = L.n by omega, ZeroHomSizeLeTheory.submoduleIdentity_35 L c' hk, ZeroHomSizeLeTheory.submoduleIdentity_73 L]
          exact ZeroHomSizeLeTheory.indepIffValuationIdentity L
    · intro b ω ω' e
      have := b.2
      show submoduleInProof_2 _ (L.submoduleInProof_97 c' k (k + 1 + b)) ω = submoduleInProof_2 _ (L.submoduleInProof_97 c' k (k + 1 + b)) ω'
      simp only [ZeroHomSizeLeTheory.high, Prod.mk.injEq] at e
      by_cases h : k + 1 + (b : ℕ) < L.n
      · rw [ZeroHomSizeLeTheory.submoduleEqSmall_2 L c' (by omega) h]
        refine ZeroHomSizeLeTheory.submoduleInProof_275 (L.smallGt c' (k := k + 1 + b) (by omega)) ω ω' ?_
        exact Prod.ext (funext fun j => congrFun e.1 ⟨j.1, by have := j.2; omega⟩) e.2.2
      · rw [show k + 1 + (b : ℕ) = L.n by omega, ZeroHomSizeLeTheory.submoduleIdentity_35 L c' hk]
        simp only [submoduleInProof_2, lieLeNorm, e.2.2]
    · rintro (a | b)
      · exact hCoeffIdentity a
      · have := b.2
        simp only [ZeroHomSizeLeTheory.elimSubmodule_2, Sum.elim_inr]
        split_ifs with h
        · have : 2 * L.b * (L.n - (k + 1 + b) - 1) ≤ 2 * L.b * L.n := Nat.mul_le_mul_left _ (by omega)
          exact ZeroHomSizeLeTheory.powLeExp_12 L hF (by have := L.hAddBound_2; omega) (by omega)
        · exact ZeroHomSizeLeTheory.powLeExp_12 L hF le_rfl (by have := L.hAddBound_2; omega)
    · intro P hP
      have : NeZero ((P : ℕ) ^ sc.n) := ⟨pow_ne_zero _ P.2.ne_zero⟩
      obtain ⟨E, hE, hpr⟩ := L.expIdentityLeCard_2 hc' hk.le ((P : ℕ) ^ sc.n)
      exact ZeroHomSizeLeTheory.zModLeR L k hk ((ZeroHomSizeLeTheory.submoduleZMod_32 L c' k)) (L.submoduleInProof_97 c' k) ((ZeroHomSizeLeTheory.submoduleIdentity_16 L hc' k hk)) _ E hE
        (hpr.trans (ZeroHomSizeLeTheory.powBoundInProof_358 L hF hP))
    · simp only [ZeroHomSizeLeTheory.elimSubmodule_2, Sum.elim_inr]
      rw [hj0, add_zero]
      split_ifs with h
      · refine ZeroHomSizeLeTheory.powBoundInProof_336 L hF ?_
        have : 2 * L.b * (L.n - k - 1) = 2 * L.b * (L.n - (k + 1) - 1) + 2 * L.b := by
          rw [show L.n - k - 1 = L.n - (k + 1) - 1 + 1 by omega, mul_add, mul_one]
        omega
      · refine ZeroHomSizeLeTheory.powBoundInProof_336 L hF ?_
        have := L.hAddBound_2
        rw [show L.n - k - 1 = 0 by omega]
        omega
    · refine Int.modEq_iff_dvd.mpr ?_
      split_ifs <;> simp
    · have hab : |((if k + 1 < L.n then (L.q₀ : ℤ) else (L.q₀ : ℤ) * c' : ℤ) : ℝ)| ≤ (L.q₀ : ℕ) := by
        split_ifs
        · simp
        · rcases hc' with rfl | rfl <;> simp
      rw [Int.cast_abs, Real.log_le_iff_le_exp (by positivity)]
      refine le_trans ?_ (ZeroHomSizeLeTheory.powLeExp_14 L hF (e := 2) ?_)
      · rw [Nat.cast_pow]
        nlinarith
      · exact le_trans (by norm_num : 2 ≤ 2 * 1) (Nat.mul_le_mul (by omega) (by have := L.oneLeB; omega))
    · rw [← L.submoduleEqSmall hc' hk]
      exact ZeroHomSizeLeTheory.locInProof_32 (L.submoduleGt_9 hc' hk)
    · have e : lieLeNorm ((ZeroHomSizeLeTheory.submoduleZMod_32 L c' k) (.inr j0Impl)) = L.submoduleInProof_97 c' k (k + 1) := by
        rw [ZeroHomSizeLeTheory.submoduleIdentity_16 L hc' k hk]
        simp only [Sum.elim_inr, hj0, add_zero]
      rw [e]
      refine le_trans (ZeroHomSizeLeTheory.unfoldMeasureRealMonoLe_5 fun ω h => ?_) ((L.smallBound_2 hc' hk).trans hPowIdentity_10)
      split_ifs at h with h1
      · rwa [ZeroHomSizeLeTheory.submoduleEqSmall_2 L c' (by omega) h1] at h
      · have h2 : k + 1 = L.n := by omega
        have e2 : L.small (L.submoduleInProof_73 c') L.n = L.submoduleInProof_73 c' := by
          simp only [small, Nat.sub_self]
          rfl
        rw [h2, ZeroHomSizeLeTheory.submoduleIdentity_35      L c' hk] at h
        rw [h2, e2]
        intro h'
        apply h
        rw [h']
        simp only [submoduleInProof_73]
        ring
    · rw [L.submoduleEqElim_7 hc' k hk] at hx
      exact hx
    · rw [L.submoduleEqElim_7 hc' k hk] at hx'
      exact hx'

end PrimesSubmoduleZModTopData
end ZeroFreeHalfPlane
