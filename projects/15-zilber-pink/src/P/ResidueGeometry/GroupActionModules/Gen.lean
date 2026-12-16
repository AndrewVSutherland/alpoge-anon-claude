module
public import P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.Cone
public import P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.LinearEquivDilatransvection

@[expose] public section
open Filter
open scoped BigOperators
noncomputable section
namespace ArithmeticProofFramework.PrimePowerModules.ValuationSubringMatrixCondition
open ResidueGeometry
variable {p m d : ℕ}

theorem relationReflTransGen_2 {L : Type} [PartialOrder L] {a b : L} (fin : (Set.Icc a b).Finite)
    (le : a ≤ b) : Relation.ReflTransGen (· ⋖ ·) a b := by
  classical
  have := fin.fintype
  let := Fintype.toLocallyFiniteOrder (α := Set.Icc a b)
  refine ((le_iff_reflTransGen_covBy (x := (⟨a, le_rfl, le⟩ : Set.Icc a b))
    (y := ⟨b, le, le_rfl⟩)).1 le).lift Subtype.val fun x y h => ⟨h.1, fun c hx hy => ?_⟩
  exact h.2 (c := ⟨c, x.2.1.trans hx.le, hy.le.trans y.2.2⟩) hx hy
def gen (g : stableGLModPow p m) (j : Fin d → ℕ) (l : Fin d) : VectorModPow p m :=
  (p : ZMod (p ^ (m + 1))) ^ (m + 1 - j l) • column g l
theorem evalNeZero_2 (g : stableGLModPow p m) (j : Fin d → ℕ) (l : Fin d) : gen g j l ∈ wittVector_3 g j :=
  le_iSup (fun l : Fin d => isHomogeneousMemAlgebraMap (column g l) (j l)) l (Submodule.mem_span_singleton_self _)
theorem mulLeTrace {g : stableGLModPow p m} {j : Fin d → ℕ} {N : subringInProof_5 p m} : wittVector_3 g j ≤ N ↔ ∀ l, gen g j l ∈ N := by
  simp only [wittVector_3, isHomogeneousMemAlgebraMap, iSup_le_iff, Submodule.span_singleton_le_iff_mem]; rfl
theorem zModEqZero_14 : (p : ZMod (p ^ (m + 1))) ^ (m + 1) = 0 := by
  rw [← Nat.cast_pow, ZMod.natCast_self]
theorem locIdentity_5 (l₀ : Fin d) (c : Fin d → ZMod (p ^ (m + 1))) (h₀ : c l₀ = 0) :
    ∃ h : stableGLModPow p m, stableGL.ActsBelow h d ∧ ∀ l : Fin d, column h l = basisVec l - c l • basisVec l₀ := by
  classical
  let ψ : Module.Dual _ (VectorModPow p m) := -∑ k : Fin d, c k • Finsupp.lapply (k : ℕ)
  have signIdentity : ∀ l : ℕ, d ≤ l → ψ (basisVec l) = 0 := fun l hl => by
    simp only [ψ, LinearMap.neg_apply, neg_eq_zero, LinearMap.sum_apply]
    exact Finset.sum_eq_zero fun (k : Fin d) _ => by simp [(k.2.trans_le hl).ne']
  have isOpenMemTarget : ∀ l : Fin d, ψ (basisVec l) = -c l := fun l => by
    simp [ψ, Finsupp.single_apply, Fin.val_inj]
  refine ⟨SupportSingleSubsetIsDenseTheory.linearEquivDilatransvection ψ (basisVec l₀) (by rw [isOpenMemTarget, h₀, neg_zero, add_zero]; exact isUnit_one)
    (eventually_atTop.2 ⟨d, signIdentity⟩), SupportSingleSubsetIsDenseTheory.subalgebraInProof_42 _ _ signIdentity
    (SupportSingleSubsetIsDenseTheory.singleMemAevalIdentity (Finset.mem_range.2 l₀.2)), fun l => ?_⟩
  rw [column, SupportSingleSubsetIsDenseTheory.addIdentity_81, isOpenMemTarget, neg_smul, ← sub_eq_add_neg]
theorem subgroupEqGen (g : stableGLModPow p m) {j : Fin d → ℕ} (hj : ∀ l, j l ≤ m + 1) (l₀ : Fin d)
    (χ : Fin d → ZMod (p ^ (m + 1))) (h₀ : χ l₀ = 0) (hχ : ∀ l, χ l = 0 ∨ j l₀ ≤ j l) :
    ∃ h : stableGLModPow p m, stableGL.ActsBelow h d ∧ ∀ l, gen (g * h) j l = gen g j l - χ l • gen g j l₀ := by
  classical
  obtain ⟨h, hinImpl, hh⟩ := locIdentity_5 l₀
    (fun l => if j l₀ ≤ j l then χ l * (p : ZMod (p ^ (m + 1))) ^ (j l - j l₀) else 0)
    (by simp [h₀])
  refine ⟨h, hinImpl, fun l => ?_⟩
  change _ • g.1 (column h l) = _
  rw [hh, map_sub, map_smul, smul_sub, smul_smul, gen, gen, smul_smul]
  split_ifs with hl
  · rw [mul_left_comm, ← pow_add, tsub_add_tsub_cancel (hj l) hl]
  · simp [(hχ l).resolve_right hl]

variable [Fact p.Prime]

theorem isUnitDvdC (c : ZMod (p ^ (m + 1))) : IsUnit c ∨ (p : ZMod (p ^ (m + 1))) ∣ c := by
  have hp : p.Prime := Fact.out
  have : NeZero (p ^ (m + 1)) := ⟨pow_ne_zero _ hp.ne_zero⟩
  rw [← ZMod.natCast_zmod_val c]
  by_cases h : p ∣ c.val
  · exact Or.inr (Nat.cast_dvd_cast h)
  · exact Or.inl ((ZMod.isUnit_iff_coprime _ _).2
      (Nat.Coprime.pow_right _ ((Nat.Prime.coprime_iff_not_dvd hp).2 h).symm))

section Cover
variable {N₁ N : subringInProof_5 p m} {v : VectorModPow p m}
omit [Fact p.Prime]

theorem existsNatDegreeDiscr (evalEqFderiv : N₁ ⋖ N) (hvImpl : v ∈ N) (hv₁ : v ∉ N₁) {x : VectorModPow p m} (hx : x ∈ N) :
    ∃ c : ZMod (p ^ (m + 1)), x - c • v ∈ N₁ := by
  have top : N₁ ⊔ Submodule.span _ {v} = N :=
    (evalEqFderiv.wcovBy.eq_or_eq le_sup_left
      (sup_le evalEqFderiv.le ((Submodule.span_singleton_le_iff_mem _ _).2 hvImpl))).resolve_left
      fun e => hv₁ (e.le (Submodule.mem_sup_right (Submodule.mem_span_singleton_self v)))
  obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 (top.ge hx)
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hz
  exact ⟨c, by rwa [add_sub_cancel_right]⟩
theorem zModMembership_6 (evalEqFderiv : N₁ ⋖ N) (hvImpl : v ∈ N) : (p : ZMod (p ^ (m + 1))) • v ∈ N₁ := by
  by_contra h
  obtain ⟨c, hc⟩ := existsNatDegreeDiscr evalEqFderiv (N.smul_mem _ hvImpl) h hvImpl
  have hu : IsUnit (1 - c * p) :=
    IsNilpotent.isUnit_one_sub ⟨m + 1, by rw [mul_pow, zModEqZero_14, mul_zero]⟩
  rw [smul_smul, ← one_smul (ZMod (p ^ (m + 1))) v, smul_smul, mul_one, ← sub_smul] at hc
  exact h (N₁.smul_mem _ ((N₁.smul_mem_iff' hu.unit).1 hc))

end Cover
theorem wittVectorIdentity_138 {g : stableGLModPow p m} {j : Fin d → ℕ} (hj : ∀ l, j l ≤ m + 1) {N₁ : subringInProof_5 p m}
    (evalEqFderiv : N₁ ⋖ wittVector_3 g j) {l₀ : Fin d} (h₀ : gen g j l₀ ∉ N₁) (h : ∀ l, l ≠ l₀ → gen g j l ∈ N₁) :
    0 < j l₀ ∧ N₁ = wittVector_3 g (Function.update j l₀ (j l₀ - 1)) := by
  classical
  have pos : 0 < j l₀ := Nat.pos_of_ne_zero fun e => h₀ (by
    rw [gen, e, Nat.sub_zero, zModEqZero_14, zero_smul]; exact N₁.zero_mem)
  have hg : ∀ l, gen g (Function.update j l₀ (j l₀ - 1)) l =
      if l = l₀ then (p : ZMod (p ^ (m + 1))) • gen g j l₀ else gen g j l := fun l => by
    split_ifs with hl
    · subst hl
      rw [gen, gen, Function.update_self, smul_smul, ← pow_succ',
        show m + 1 - (j l - 1) = m + 1 - j l + 1 by have := hj l; omega]
    · rw [gen, gen, Function.update_of_ne hl]
  have low : wittVector_3 g (Function.update j l₀ (j l₀ - 1)) ≤ N₁ := mulLeTrace.2 fun l => by
    rw [hg]
    split_ifs with hl
    exacts [zModMembership_6 evalEqFderiv (evalNeZero_2 g j l₀), h l hl]
  refine ⟨pos, le_antisymm (fun x hx => ?_) low⟩
  have up : wittVector_3 g j ≤ wittVector_3 g (Function.update j l₀ (j l₀ - 1)) ⊔ Submodule.span _ {gen g j l₀} :=
    mulLeTrace.2 fun l => by
      by_cases hl : l = l₀
      · exact hl ▸ Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
      · exact Submodule.mem_sup_left
          (by simpa [hg, hl] using evalNeZero_2 g (Function.update j l₀ (j l₀ - 1)) l)
  obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 (up (evalEqFderiv.le hx))
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hz
  refine add_mem hy ?_
  rcases isUnitDvdC c with hc | ⟨k, rfl⟩
  · exact (h₀ ((N₁.smul_mem_iff' hc.unit).1 (by simpa using N₁.sub_mem hx (low hy)))).elim
  · rw [mul_comm, ← smul_smul]
    exact Submodule.smul_mem _ k
      (by simpa [hg] using evalNeZero_2 g (Function.update j l₀ (j l₀ - 1)) l₀)
theorem subgroupEqWittVector {g : stableGLModPow p m} {j : Fin d → ℕ} (hj : ∀ l, j l ≤ m + 1) {N₁ : subringInProof_5 p m}
    (evalEqFderiv : N₁ ⋖ wittVector_3 g j) :
    ∃ (h : stableGLModPow p m) (l₀ : Fin d), stableGL.ActsBelow h d ∧ 0 < j l₀ ∧ wittVector_3 g j = wittVector_3 (g * h) j ∧
      N₁ = wittVector_3 (g * h) (Function.update j l₀ (j l₀ - 1)) := by
  classical
  have hS : ∃ l, gen g j l ∉ N₁ := by
    by_contra hc
    exact lt_irrefl _ (evalEqFderiv.lt.trans_le (mulLeTrace.2 fun l => not_not.1 fun h => hc ⟨l, h⟩))
  obtain ⟨l₀, hl₀, hminImpl⟩ := (Finset.univ.filter fun l => gen g j l ∉ N₁).exists_min_image j
    (let ⟨l, hl⟩ := hS; ⟨l, by simpa using hl⟩)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl₀ hminImpl
  choose c hc using fun l => existsNatDegreeDiscr evalEqFderiv (evalNeZero_2 g j l₀) hl₀ (evalNeZero_2 g j l)
  obtain ⟨h, hinImpl, hh⟩ := subgroupEqGen g hj l₀
    (fun l => if l = l₀ ∨ gen g j l ∈ N₁ then 0 else c l) (by simp) fun l => by
      split_ifs with hl
      exacts [Or.inl rfl, Or.inr (hminImpl l (not_or.1 hl).2)]
  have e0 : gen (g * h) j l₀ = gen g j l₀ := by simp [hh]
  have heq : wittVector_3 g j = wittVector_3 (g * h) j := by
    refine le_antisymm (mulLeTrace.2 fun l => ?_) (mulLeTrace.2 fun l => ?_)
    · rw [← sub_add_cancel (gen g j l) ((if l = l₀ ∨ gen g j l ∈ N₁ then 0 else c l) • gen g j l₀),
        ← hh, ← e0]
      exact add_mem (evalNeZero_2 _ _ _) (Submodule.smul_mem _ _ (evalNeZero_2 _ _ _))
    · rw [hh]
      exact sub_mem (evalNeZero_2 _ _ _) (Submodule.smul_mem _ _ (evalNeZero_2 _ _ _))
  obtain ⟨pos, hN⟩ := wittVectorIdentity_138 hj (heq ▸ evalEqFderiv) (by rwa [e0]) fun l hl => by
    rw [hh]
    split_ifs with h'
    exacts [by simpa using h'.resolve_left hl, hc l]
  exact ⟨h, l₀, hinImpl, pos, heq, hN⟩

end ArithmeticProofFramework.PrimePowerModules.ValuationSubringMatrixCondition
