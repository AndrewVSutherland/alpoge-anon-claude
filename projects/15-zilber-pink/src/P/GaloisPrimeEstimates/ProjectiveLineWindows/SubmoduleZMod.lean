module

public import P.GaloisPrimeEstimates.ProjectiveLineWindows.SubringLamCondition

namespace ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.ExportDependsOnTheory
export _root_.ArithmeticProofFramework.ResidueGeometry.ExportDependsOnTheory (submoduleInjective submoduleInjective_2 submoduleSubmoduleHA submoduleHASubmodule)
end ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.ExportDependsOnTheory
namespace ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.ShareDistSmulTheory
export _root_.ArithmeticProofFramework.ResidueGeometry.ShareDistSmulTheory (zIdentity_8)
end ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.ShareDistSmulTheory
namespace ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry
export _root_.ArithmeticProofFramework.ResidueGeometry (submoduleInProof_12 subIff_2 lamBound cBound nLeLam aevalIdentity_9)
export _root_.ArithmeticProofFramework.ResidueGeometry (cLeLam evalEqDep arithmeticSubIff submoduleZModLePow submoduleInProof_2)
end ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry
namespace ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.Sc
export _root_.ArithmeticProofFramework.ResidueGeometry.Sc (t)
end ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.Sc
namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.ShareDistSmulTheory
open _root_.ArithmeticProofFramework _root_.ArithmeticProofFramework.ResidueGeometry _root_.ArithmeticProofFramework.ResidueGeometry.ShareDistSmulTheory
open RadialMetricAction ENNRealIsDenseTheory

structure PairFilterLogUpdateCommData (s : Sc) (m q q' : ℕ) [NeZero m] [NeZero q] [NeZero q'] : Prop where
  two : 2 ≤ q
  vIdentity_2 : 2 ≤ q'
  mulEqCard : ∀ X : MixedSampleSpace → ZMod q, IsUniformLocal X → ∃ E : MixedSampleSpace → ZMod m, IsUniformLocal E ∧
    eventProbability (fun ω => E ω ≠ submoduleInProof_2 m (lieLeNorm X) ω) ≤ 2 * s.J⁻¹ ^ 5
  subMemQ : ∀ Y : MixedSampleSpace → ZMod q', IsUniformLocal Y → ∃ E : MixedSampleSpace → ZMod m, IsUniformLocal E ∧
    eventProbability (fun ω => E ω ≠ submoduleInProof_2 m (lieLeNorm Y) ω) ≤ 2 * s.J⁻¹ ^ 5
  wrap : (6 * q' : ℝ) / q ≤ s.J⁻¹ ^ 5
  share : 8 * s.J⁻¹ ^ 5 ≤ s.J⁻¹ ^ 4

theorem shareInProof {q : ℕ} (X : MixedSampleSpace → ZMod q) : IsDeterminedBy (lieLeNorm X) X :=
  fun _ _ e => congrArg (fun x : ZMod q => (x.val : ℤ)) e

theorem locInProof_7 {s : Sc} {m : ℕ} [NeZero m] {E : MixedSampleSpace → ZMod m} {V : MixedSampleSpace → ℤ} (h : FilterPrimesPrimesCondition s E V)
    {Δ : Type} {Z : MixedSampleSpace → Δ} (hZImpl : Loc Z) (hV : IsDeterminedBy V Z) {g : mixedRenamingGroup} (hg : moveVar g Z = Z) :
    FilterPrimesPrimesCondition s (moveVar g E) V :=
  vIdentity hg hV ▸ h.locInProof (hZImpl.rootSharpMordellConjecture hV) g

section Box
variable {s : Sc} {m q q' : ℕ} [NeZero m] [NeZero q] [NeZero q'] (B : Box q q')
abbrev submoduleZMod_4 (v : ℕ) : MixedSampleSpace → ZMod q := moveVar (B.g v) B.X
omit [NeZero q] [NeZero q'] in
theorem submoduleZMod_62 {Δ : Type} {Z : MixedSampleSpace → Δ} (hX : IsDeterminedBy B.X Z) (hY : IsDeterminedBy B.Y Z) (v : ℕ) :
    IsDeterminedBy (submoduleZMod_4 B v) Z := by
  rw [submoduleZMod_4, B.mvPolynomialInl v]
  exact fun ω ω' e => congrArg₂ (fun x (y : ZMod q') => x + ((v * y.val : ℤ) : ZMod q))
    (hX ω ω' e) (hY ω ω' e)

omit [NeZero q] [NeZero q'] in
theorem submoduleZMod_47 (v : ℕ) : IsDeterminedBy (pairVariables B.X B.Y) (pairVariables B.Y (submoduleZMod_4 B v)) := by
  intro ω ω' e
  have e₁ : coordVar q' B.naturalInProof_2 ω = coordVar q' B.naturalInProof_2 ω' := congrArg Prod.fst e
  have e₂ : submoduleZMod_4 B v ω = submoduleZMod_4 B v ω' := congrArg Prod.snd e
  rw [submoduleZMod_4, B.mvPolynomialInl v] at e₂
  simp only [mvPolynomialPolynomial_2, lieLeNorm, e₁] at e₂
  exact Prod.ext (add_right_cancel e₂) e₁

omit [NeZero q] [NeZero q'] in
theorem smulMono {X : Type} [MulAction mixedRenamingGroup X] {z : X} (hz : IsFixedByStabilizer (pairVariables B.X B.Y) z) (v : ℕ) :
    IsFixedByStabilizer (pairVariables B.X B.Y) (B.g v • z) := by
  refine (hz.smul (B.g v)).mono fun ω ω' e => Prod.ext
    (submoduleZMod_62 B (ExportDependsOnTheory.submoduleInjective _ _) (ExportDependsOnTheory.submoduleInjective_2 _ _) v ω ω' e) ?_
  have hY := congrFun (B.mvPolynomialInl_2 v)
  exact (hY ω).trans ((congrArg Prod.snd e).trans (hY ω').symm)

omit [NeZero q] [NeZero q'] in
theorem submoduleZModIdentity_6 {g : mixedRenamingGroup} {X₀ : MixedSampleSpace → ZMod q} (hX : moveVar g B.X = fun ω => B.X ω + X₀ ω)
    (hY : moveVar g B.Y = B.Y) (v : ℕ) : moveVar g (submoduleZMod_4 B v) = fun ω => submoduleZMod_4 B v ω + X₀ ω := by
  funext ω
  have e := congrFun (B.mvPolynomialInl v)
  have hY' : coordVar q' B.naturalInProof_2 (g.1.symm ω) = coordVar q' B.naturalInProof_2 ω := congrFun hY ω
  have hX' : coordVar q B.naturalInProof_3 (g.1.symm ω) = coordVar q B.naturalInProof_3 ω + X₀ ω := congrFun hX ω
  change moveVar (B.g v) (coordVar q B.naturalInProof_3) (g.1.symm ω) = moveVar (B.g v) (coordVar q B.naturalInProof_3) ω + X₀ ω
  rw [e, e]
  simp only [mvPolynomialPolynomial_2, lieLeNorm, hY', hX']
  ring

variable (h : PairFilterLogUpdateCommData s m q q')
include h
theorem PairFilterLogUpdateCommData.submoduleZMod_18 (v : ℕ) : IsUniformLocal (pairVariables (submoduleZMod_4 B v) B.Y) := by
  have e : pairVariables (submoduleZMod_4 B v) B.Y = moveVar (B.g v) (pairVariables B.X B.Y) :=
    funext fun ω => Prod.ext rfl (congrFun (B.mvPolynomialInl_2 v) ω).symm
  exact e ▸ (B.valuationIdentity_2 h.two h.vIdentity_2).locInProof (B.g v)

theorem PairFilterLogUpdateCommData.powNonneg : 0 ≤ s.J⁻¹ ^ 5 := le_trans (by positivity) h.wrap

theorem PairFilterLogUpdateCommData.submoduleZModLePow {v : ℕ} (hvImpl : v ≤ 6) :
    eventProbability (fun ω => lieLeNorm (submoduleZMod_4 B v) ω ≠ lieLeNorm B.X ω + v * lieLeNorm B.Y ω) ≤ s.J⁻¹ ^ 5 := by
  obtain ⟨hX, -, hi⟩ := indepIff.1 (B.valuationIdentity_2 h.two h.vIdentity_2)
  have hb : ∀ ω, |((v * lieLeNorm B.Y ω : ℤ) : ℝ)| ≤ 6 * q' := fun ω => by
    push_cast; rw [abs_mul, Nat.abs_cast]
    exact mul_le_mul (by exact_mod_cast hvImpl) (qBound _ _) (abs_nonneg _) (by norm_num)
  rw [submoduleZMod_4, B.mvPolynomialInl v]
  exact (ResidueGeometry.submoduleZModLePow hX (indepInProof_2 hi fun _ _ e => by simp only [lieLeNorm, e]) hb).trans h.wrap

theorem PairFilterLogUpdateCommData.submoduleLePow_3 {E₁ E₂ : MixedSampleSpace → ZMod m} {a b : ℝ} (h₁ : eventProbability (fun ω => E₁ ω ≠ submoduleInProof_2 m (lieLeNorm B.X) ω) ≤ a)
    (h₂ : eventProbability (fun ω => E₂ ω ≠ submoduleInProof_2 m (lieLeNorm B.Y) ω) ≤ b) {v : ℕ} (hvImpl : v ≤ 6) :
    eventProbability (fun ω => isHomogeneousMemAlgebraMap E₁ E₂ v ω ≠ submoduleInProof_2 m (lieLeNorm (submoduleZMod_4 B v)) ω) ≤ a + b + s.J⁻¹ ^ 5 := by
  refine addBound_5 (addBound_10 h₁ h₂) (h.submoduleZModLePow B hvImpl) fun ω n₁ n₂ => ?_
  push Not at n₁ n₂ ⊢
  simp only [isHomogeneousMemAlgebraMap, n₁.1, n₁.2, submoduleInProof_2, n₂]; push_cast; ring

theorem PairFilterLogUpdateCommData.submoduleLePow {E E₂ : MixedSampleSpace → ZMod m} {a b : ℝ}
    (h₁ : eventProbability (fun ω => E ω ≠ submoduleInProof_2 m (lieLeNorm (submoduleZMod_4 B 6)) ω) ≤ a)
    (h₂ : eventProbability (fun ω => E₂ ω ≠ submoduleInProof_2 m (lieLeNorm B.Y) ω) ≤ b) :
    eventProbability (fun ω => isHomogeneousMemAlgebraMap E E₂ (-6) ω ≠ submoduleInProof_2 m (lieLeNorm B.X) ω) ≤ a + b + s.J⁻¹ ^ 5 := by
  refine addBound_5 (addBound_10 h₁ h₂) (h.submoduleZModLePow B le_rfl) fun ω n₁ n₂ => ?_
  push Not at n₁ n₂ ⊢
  simp only [isHomogeneousMemAlgebraMap, n₁.1, n₁.2, submoduleInProof_2, n₂]; push_cast; ring

theorem PairFilterLogUpdateCommData.submoduleZModLoc {E : MixedSampleSpace → ZMod m} {v : ℕ} (hE : FilterPrimesPrimesCondition s E (lieLeNorm (submoduleZMod_4 B v))) :
    FilterPrimesPrimesCondition s (moveVar (B.g v)⁻¹ E) (lieLeNorm B.X) := by
  have := hE.locInProof ((ExportDependsOnTheory.submoduleSubmoduleHA (h.submoduleZMod_18 B v)).1.comp fun x => (x.val : ℤ)) (B.g v)⁻¹
  rwa [show moveVar (B.g v)⁻¹ (lieLeNorm (submoduleZMod_4 B v)) = lieLeNorm (moveVar (B.g v)⁻¹ (submoduleZMod_4 B v)) from rfl, zIdentity_8] at this

theorem PairFilterLogUpdateCommData.locInProof_22 : Loc (lieLeNorm B.Y) :=
  (ExportDependsOnTheory.submoduleHASubmodule (B.valuationIdentity_2 h.two h.vIdentity_2)).1.comp fun x => (x.val : ℤ)

theorem PairFilterLogUpdateCommData.locBox {E : MixedSampleSpace → ZMod m} (hE : FilterPrimesPrimesCondition s E (lieLeNorm B.Y)) (v : ℕ) :
    FilterPrimesPrimesCondition s (moveVar (B.g v)⁻¹ E) (lieLeNorm B.Y) :=
  locInProof_7 hE (ExportDependsOnTheory.submoduleHASubmodule (B.valuationIdentity_2 h.two h.vIdentity_2)).1 (shareInProof _)
    ((congrArg (moveVar (B.g v)⁻¹) (B.mvPolynomialInl_2 v).symm).trans (zIdentity_8 _ _))

end Box

theorem revertNeZeroLe (v : Fin 3) : toNNRealSubmodule v ≤ 6 := by
  fin_cases v <;> simp [toNNRealSubmodule]

theorem powBoundInProof_59 {s : Sc} {m : ℕ} [NeZero m] {E E' : MixedSampleSpace → ZMod m} {V : MixedSampleSpace → ℤ} (h : FilterPrimesPrimesCondition s E V)
    (h' : FilterPrimesPrimesCondition s E' V) : eventProbability (fun ω => E ω ≠ E' ω) ≤ 2 * s.J⁻¹ ^ 4 := by
  refine (addBound_5 h.2 h'.2 fun ω n₁ n₂ (n : E ω ≠ E' ω) => ?_).trans_eq (by ring)
  exact n ((not_not.1 n₁).trans (not_not.1 n₂).symm)

theorem arithmeticSubIff_9 {C₀ : ℕ} (h₀ : 10 ≤ C₀) : ∀ᶠ s : Sc in subIff_2, ∀ p : submoduleInProof_12 C₀ s.J, 7 ≤ (p.1 : ℕ) := by
  filter_upwards [cBound 7] with s hJImpl p
  exact_mod_cast hJImpl.trans ((le_self_pow₀ (by linarith) (by omega)).trans p.2.1)

private theorem expBound_86 {l S : ℝ} (hl : 5 ≤ l) (hS0 : 0 ≤ S) (h : l ^ 2 * S ≤ l⁻¹ ^ 2) :
    4 * S ≤ (20 * l)⁻¹ := by
  have h4 := mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ l ^ 2)
  rw [← mul_assoc, ← pow_add, ← mul_pow, mul_inv_cancel₀ (by positivity), one_pow] at h4
  rw [← one_div, le_div_iff₀ (by positivity)]
  have hAlgebraMapNeZero := mul_nonneg hS0 (by linarith : 0 ≤ l)
  have realInProof_36 := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) hl 3) hAlgebraMapNeZero
  norm_num at realInProof_36 h4
  nlinarith

theorem arithmeticSubIff_10 (n C₀ : ℕ) : ∀ᶠ s : Sc in subIff_2, ∀ p : submoduleInProof_12 C₀ s.J,
    SubringLamCondition ((p.1 : ℕ) ^ n) s.lam s.subringMembership (2 * s.J⁻¹ ^ 4) (20 * s.lam)⁻¹ s.t := by
  filter_upwards [nLeLam 2, cBound 2, cLeLam 5, evalEqDep (n * (C₀ + 1) + 1), aevalIdentity_9 1 2,
    lamBound 1 1] with s hF hJImpl hl ht hlt hJlImpl p
  have hi : 2 * s.J⁻¹ ≤ 1 := by rw [← div_eq_mul_inv, div_le_one (by linarith)]; exact hJImpl
  have hi0Impl : 0 ≤ s.J⁻¹ := by positivity
  have hτ : 2 * s.J⁻¹ ^ 4 ≤ s.J⁻¹ ^ 3 := by nlinarith [pow_nonneg hi0Impl 3]
  have ht0Impl : (0 : ℝ) ≤ n * (C₀ + 1) := by positivity
  have h1 : 1 ≤ Real.log s.J := by unfold Sc.t at ht; linarith
  have hN : Real.log (Fintype.card (ZMod ((p.1 : ℕ) ^ n))) ≤ s.t ^ 2 := by
    have := Real.log_le_log (by exact_mod_cast p.1.2.pos)
      (p.2.2.trans (by rw [pow_succ']; gcongr) : ((p.1 : ℕ) : ℝ) ≤ s.J ^ (C₀ + 1))
    rw [Real.log_pow] at this
    rw [ZMod.card, Nat.cast_pow, Real.log_pow, sq]; unfold Sc.t at *
    push_cast at this ⊢
    nlinarith [mul_le_mul_of_nonneg_left this (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  refine ⟨by linarith, sq_nonneg _,
    pow_le_one₀ (inv_nonneg.2 (by linarith)) (inv_le_one_of_one_le₀ h1),
    ⟨by nlinarith [pow_le_of_le_one hi0Impl (by linarith) (show 3 ≠ 0 by norm_num)], expBound_86 hl
    (Real.sqrt_nonneg _) (hF _ _ (by positivity) hτ (hN.trans (by linarith)))⟩,
    Real.sqrt_le_iff.2 ⟨by linarith, hN⟩⟩

theorem mulLeLam_2 (n : ℕ) {C₀ : ℕ} (h₀ : 10 ≤ C₀) : ∀ᶠ s : Sc in subIff_2, ∀ (p : submoduleInProof_12 C₀ s.J) (k k' : ℕ),
    1 ≤ k → k < k' → PairFilterLogUpdateCommData s ((p.1 : ℕ) ^ n) (s.logHeightLeFinrank_2 n C₀ k') (s.logHeightLeFinrank_2 n C₀ k) := by
  filter_upwards [arithmeticSubIff n (by omega : 1 ≤ C₀), cBound 8] with s hs hJImpl p k k' hk hk'
  have hJ0Impl : 0 < s.J := by linarith
  have hb : ∀ j, j ≠ 0 → s.algebraMapIdentity n C₀ ≤ s.logHeightLeFinrank_2 n C₀ j := fun j hj =>
    (Nat.le_self_pow hj _).trans (Nat.le_add_right _ 2)
  have hB : s.J ^ 20 ≤ (s.algebraMapIdentity n C₀ : ℝ) :=
    (pow_le_pow_right₀ (by linarith) (by nlinarith)).trans (Nat.le_ceil _)
  have hB1 : (1 : ℝ) ≤ s.algebraMapIdentity n C₀ := (one_le_pow₀ (by linarith)).trans hB
  have hq : (s.algebraMapIdentity n C₀ : ℝ) * (s.algebraMapIdentity n C₀ : ℝ) ^ k ≤ (s.algebraMapIdentity n C₀ : ℝ) ^ k' := by
    rw [← pow_succ']; exact pow_le_pow_right₀ hB1 hk'
  have hc : 18 ≤ s.J⁻¹ ^ 5 * s.algebraMapIdentity n C₀ := by
    rw [inv_pow, ← div_eq_inv_mul, le_div_iff₀ (by positivity)]
    nlinarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 8) hJImpl 15, pow_pos hJ0Impl 5]
  refine ⟨s.leAddLeftLamIdentityLe _ _ _, s.leAddLeftLamIdentityLe _ _ _, fun X hX => (hs _ X (hb k' (by omega)) hX).2 p,
    fun Y hY => (hs _ Y (hb k (by omega)) hY).2 p, ?_, ?_⟩
  · simp only [Sc.logHeightLeFinrank_2]; push_cast
    rw [div_le_iff₀ (by positivity)]
    linarith [mul_le_mul_of_nonneg_left hq (by positivity : 0 ≤ s.J⁻¹ ^ 5),
      mul_le_mul_of_nonneg_right hc (by positivity : (0 : ℝ) ≤ (s.algebraMapIdentity n C₀ : ℝ) ^ k),
      one_le_pow₀ (n := k) hB1, (by positivity : 0 ≤ s.J⁻¹ ^ 5)]
  · have h8Impl : 8 * s.J⁻¹ ≤ 1 := by rw [← div_eq_mul_inv, div_le_one hJ0Impl]; exact hJImpl
    rw [pow_succ]; nlinarith [pow_nonneg (inv_nonneg.2 hJ0Impl.le) 4]

end ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.ShareDistSmulTheory
