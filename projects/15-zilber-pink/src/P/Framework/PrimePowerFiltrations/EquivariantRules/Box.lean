module

public import P.ResidueGeometry.ScaleRegimes.GoodLam
public import P.GaloisReductionEstimates.UniformModularVariables.FoundationsLemmas
import P.Framework.PrimePowerFiltrations.EquivariantRules.LocLeAdd

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry
open RadialMetricAction

variable {Γ Δ : Type}

def lieLeNorm {q : ℕ} (X : MixedSampleSpace → ZMod q) : MixedSampleSpace → ℤ := fun ω => ((X ω).val : ℤ)
def submoduleInProof_2 (m : ℕ) (V : MixedSampleSpace → ℤ) : MixedSampleSpace → ZMod m := fun ω => (V ω : ZMod m)
def mvPolynomialPolynomial_2 {q : ℕ} (X : MixedSampleSpace → ZMod q) (V : MixedSampleSpace → ℤ) : MixedSampleSpace → ZMod q := fun ω => X ω + (V ω : ZMod q)
def FilterPrimesPrimesCondition (s : Sc) {m : ℕ} [NeZero m] (E : MixedSampleSpace → ZMod m) (V : MixedSampleSpace → ℤ) : Prop :=
  IsUniformLocal E ∧ eventProbability (fun ω => E ω ≠ submoduleInProof_2 m V ω) ≤ s.J⁻¹ ^ 4
instance (p : Nat.Primes) : Fact (p : ℕ).Prime := ⟨p.2⟩
instance (p : Nat.Primes) : NeZero (p : ℕ) := ⟨p.2.ne_zero⟩
def MatrixPosCardBitsData (s : Sc) (n C₀ : ℕ) (V : MixedSampleSpace → ℤ) : Prop := Loc V ∧ ∀ p : submoduleInProof_12 C₀ s.J,
  ∃ E : MixedSampleSpace → ZMod ((p.1 : ℕ) ^ n), IsUniformLocal E ∧ eventProbability (fun ω => E ω ≠ submoduleInProof_2 _ V ω) ≤ 2 * s.J⁻¹ ^ 5
open Classical in
def MeasureUniformOnCondition (J z : ℝ) (L : MixedSampleSpace → ℤ) : Prop :=
  ∃ I, SamplePartition.IsSupportedOn (Setoid.ker L) I ∧ ∀ A : Set ℤ, |sizeInProof_3 I (fun ω => L ω ∈ A) -
    (((Finset.Icc (-⌊Real.exp z⌋) ⌊Real.exp z⌋).filter (· ∈ A)).card : ℝ) /
      (2 * ⌊Real.exp z⌋ + 1)| ≤ J⁻¹ ^ 5
def submoduleInProof_60 (z : ℝ) (l : ℕ) : MixedSampleSpace → ℤ :=
  fun ω => lieLeNorm (coordVar (2 * ⌊Real.exp z⌋₊ + 1) l) ω - ⌊Real.exp z⌋₊
def expInProof_36 (z : ℝ) (l : ℕ) : MixedAlphabetIndex := coordIndex (2 * ⌊Real.exp z⌋₊ + 1) l

structure Box (q q' : ℕ) where
  naturalInProof_3 : ℕ
  naturalInProof_2 : ℕ
  ne : coordIndex q naturalInProof_3 ≠ coordIndex q' naturalInProof_2
  g : ℕ → mixedRenamingGroup
  g_add : ∀ v v', g (v + v') = g v * g v'
  supportEqAlgebraMap : ∀ v, Renaming (g v).1 {coordIndex q naturalInProof_3, coordIndex q' naturalInProof_2}
  mvPolynomialInl : ∀ v : ℕ, moveVar (g v) (coordVar q naturalInProof_3) = mvPolynomialPolynomial_2 (coordVar q naturalInProof_3) fun ω => v * lieLeNorm (coordVar q' naturalInProof_2) ω
  mvPolynomialInl_2 : ∀ v, moveVar (g v) (coordVar q' naturalInProof_2) = coordVar q' naturalInProof_2
namespace Box
variable {q q' : ℕ} (B : Box q q')
abbrev X : MixedSampleSpace → ZMod q := coordVar q B.naturalInProof_3
abbrev Y : MixedSampleSpace → ZMod q' := coordVar q' B.naturalInProof_2
abbrev I : Finset MixedAlphabetIndex := {coordIndex q B.naturalInProof_3, coordIndex q' B.naturalInProof_2}
theorem valuationIdentity_2 [NeZero q] [NeZero q'] (h : 2 ≤ q) (h' : 2 ≤ q') : IsUniformLocal (pairVariables B.X B.Y) := by
  exact indepIff.2 ⟨AbsSubLeExpectEqSumDivCardTheory.coordInProof_2 h _, AbsSubLeExpectEqSumDivCardTheory.coordInProof_2 h' _, AbsSubLeExpectEqSumDivCardTheory.indepCoord B.ne⟩
theorem submoduleSize_2 (h : 2 ≤ q) (h' : 2 ≤ q') :
    IsDeterminedBy (pairVariables B.X B.Y) (submoduleSize B.I) ∧ IsDeterminedBy (submoduleSize B.I) (pairVariables B.X B.Y) := by
  haveI : NeZero q := ⟨by omega⟩
  haveI : NeZero q' := ⟨by omega⟩
  refine ⟨fun ω ω' e => ?_, fun ω ω' e => funext fun ⟨n, hn⟩ => ?_⟩
  · exact Prod.ext
      (congrArg (fun x => (Fin.val x : ZMod q)) (congrFun e ⟨_, Finset.mem_insert_self _ _⟩))
      (congrArg (fun x => (Fin.val x : ZMod q'))
        (congrFun e ⟨_, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩))
  · rcases Finset.mem_insert.1 hn with rfl | hn
    · exact (AbsSubLeExpectEqSumDivCardTheory.sizeZMod h B.naturalInProof_3).injective (congrArg Prod.fst e)
    · obtain rfl := Finset.mem_singleton.1 hn
      exact (AbsSubLeExpectEqSumDivCardTheory.sizeZMod h' B.naturalInProof_2).injective (congrArg Prod.snd e)
end Box
set_option linter.unusedVariables false in
theorem jStrictBound {q q' : ℕ} (h : 2 ≤ q) (h' : 2 ≤ q') {naturalInProof_3 naturalInProof_2 : ℕ} (ne : coordIndex q naturalInProof_3 ≠ coordIndex q' naturalInProof_2) :
    ∃ B : Box q q', B.naturalInProof_3 = naturalInProof_3 ∧ B.naturalInProof_2 = naturalInProof_2 := by
  haveI : NeZero q := ⟨by omega⟩
  exact ⟨⟨naturalInProof_3, naturalInProof_2, ne, fun v => AbsSubLeExpectEqSumDivCardTheory.equivPermSubtype h ne v,
    fun v v' => by rw [Nat.cast_add, AbsSubLeExpectEqSumDivCardTheory.addEqMul_21], fun v => AbsSubLeExpectEqSumDivCardTheory.renamingEquivPerm_2 h ne v,
    fun v => AbsSubLeExpectEqSumDivCardTheory.coordIdentity_8 h ne v, fun v => AbsSubLeExpectEqSumDivCardTheory.coordIdentity_4 h ne v⟩, rfl, rfl⟩
theorem iNotMem (q : ℕ) (I : Finset MixedAlphabetIndex) : ∃ l, coordIndex q l ∉ I := by
  exact (Infinite.exists_notMem_finset (I.image Prod.snd)).imp fun l hl h =>
    hl (Finset.mem_image_of_mem Prod.snd h)
theorem dependsOnCoord (q l : ℕ) :
    DependsOn (coordVar q l) (({coordIndex q l} : Finset MixedAlphabetIndex) : Set MixedAlphabetIndex) := by
  exact AbsSubLeExpectEqSumDivCardTheory.dependsOnCoord q l
theorem locEqCoord (q l : ℕ) (I : Finset MixedAlphabetIndex) :
    ∃ (g : mixedRenamingGroup) (l' : ℕ), coordIndex q l' ∉ I ∧ moveVar g (coordVar q l) = coordVar q l' := by
  obtain ⟨g, I', hd, τ, hg, -, hI, -⟩ := existsDisjoint {coordIndex q l} I
  have hm : equivPerm_4 τ (coordIndex q l) ∈ I' := hI ▸ Finset.mem_image_of_mem _ (Finset.mem_singleton_self _)
  refine ⟨g, τ (q - 2) l, fun h => Finset.disjoint_left.1 hd hm (Finset.mem_union_right _ h),
    funext fun ω => ?_⟩
  show ((g.1.symm ω (coordIndex q l) : ℕ) : ZMod q) = _
  rw [hg]
  rfl
theorem disjointBound [Fintype Γ] {Z : MixedSampleSpace → Δ} {V E₀ : MixedSampleSpace → Γ} (hV : Loc V) (h₀ : IsUniformLocal E₀)
    (hi : Indep E₀ Z)
    (I : Finset MixedAlphabetIndex) : ∃ (E : MixedSampleSpace → Γ) (U : Finset MixedAlphabetIndex), Disjoint I U ∧ IsUniformLocal E ∧ Indep E Z ∧
      eventProbability (fun ω => E ω ≠ V ω) ≤ eventProbability (fun ω => E₀ ω ≠ V ω) ∧ IsDeterminedBy E (pairVariables (pairVariables Z V) (submoduleSize U)) := by
  exact AbsSubLeExpectEqSumDivCardTheory.disjointBound hV h₀ hi I
theorem FilterPrimesPrimesCondition.locInProof {s : Sc} {m : ℕ} [NeZero m] {E : MixedSampleSpace → ZMod m} {V : MixedSampleSpace → ℤ} (h : FilterPrimesPrimesCondition s E V)
    (hV : Loc V) (g : mixedRenamingGroup) :
    FilterPrimesPrimesCondition s (moveVar g E) (moveVar g V) := by
  exact ⟨h.1.locInProof g, (locIdentity_2 g (A := fun ω => E ω ≠ submoduleInProof_2 m V ω)
    (AbsSubLeExpectEqSumDivCardTheory.locGt h.1.1 (hV.comp _) Ne)).trans_le h.2⟩
theorem submoduleZModLePow {q : ℕ} [NeZero q] {X : MixedSampleSpace → ZMod q} {V : MixedSampleSpace → ℤ} (hX : IsUniformLocal X) (hi : Indep X V)
    {m : ℝ}
    (hm : ∀ ω, |(V ω : ℝ)| ≤ m) : eventProbability (fun ω => lieLeNorm (mvPolynomialPolynomial_2 X V) ω ≠ lieLeNorm X ω + V ω) ≤ m / q := by
  exact AbsSubLeExpectEqSumDivCardTheory.submoduleZModLePow hX hi hm
theorem fEqCoeff {q m : ℕ} [NeZero q] [NeZero m] (hm : m ≤ q) {X : MixedSampleSpace → ZMod q} {Z : MixedSampleSpace → Δ}
    (hX : IsUniformLocal X) (hi : Indep X Z) : ∃ (E : MixedSampleSpace → ZMod m) (Q : MixedSampleSpace → Fin (q / m)), IsUniformLocal (pairVariables E Q) ∧
      Indep (pairVariables E Q) Z ∧
      eventProbability (fun ω => lieLeNorm X ω ≠ lieLeNorm E ω + m * (Q ω : ℕ)) ≤ m / q := by
  have : NeZero (q / m) := ⟨(Nat.div_pos hm (NeZero.pos m)).ne'⟩
  obtain ⟨E, K, hE, hi', hτ⟩ := AbsSubLeExpectEqSumDivCardTheory.expBound_5 (m := m) rfl hX hi
  let e := (Equiv.refl (ZMod m)).prodCongr (AbsSubLeExpectEqSumDivCardTheory.zMod_35 (q / m)).symm
  exact ⟨E, fun ω => (AbsSubLeExpectEqSumDivCardTheory.zMod_35 _).symm (K ω), hE.comp (uniqueApplySymmApply e),
    AbsSubLeExpectEqSumDivCardTheory.indepInProof_3 hi' fun _ _ h => congrArg e h, hτ⟩
private theorem oneBound_58 (n : ℕ) {C₀ : ℕ} (h : 1 ≤ C₀) : ∀ᶠ s : Sc in subIff_2, s.J ^ 20 ≤ s.algebraMapIdentity n C₀ ∧
    ∀ p : submoduleInProof_12 C₀ s.J, (((p.1 : ℕ) ^ n : ℕ) : ℝ) * s.J ^ 20 ≤ s.algebraMapIdentity n C₀ := by
  filter_upwards [mulLePow_2 n h, cBound 1] with s hs hJImpl
  have h1 : 1 ≤ 2 * s.J ^ C₀ := by nlinarith [one_le_pow₀ (n := C₀) hJImpl]
  refine ⟨le_trans (le_mul_of_one_le_left (by positivity) (one_le_pow₀ h1)) hs.2.2,
    fun p => le_trans ?_ hs.2.2⟩
  gcongr
  push_cast
  exact (pow_le_pow_left₀ (by positivity) p.2.2 n).trans (pow_le_pow_right₀ h1 (by omega))
private theorem aLePow_2 {J a q : ℝ} (hJImpl : 2 ≤ J) (ha : 0 ≤ a) (h : a * J ^ 15 ≤ q)
    (hq : 0 < q) :
    a ≤ q ∧ 64 * (a / q) ≤ J⁻¹ ^ 5 := by
  have h10Impl : 64 * J ^ 5 ≤ J ^ 15 := by
    nlinarith [pow_le_pow_left₀ (by norm_num) hJImpl 10, pow_pos (by linarith : (0 : ℝ) < J) 5]
  refine ⟨by nlinarith [one_le_pow₀ (n := 15) (by linarith : (1 : ℝ) ≤ J)], ?_⟩
  rw [inv_pow, ← one_div, mul_div_assoc',
    div_le_div_iff₀ hq (pow_pos (show (0 : ℝ) < J by linarith) 5)]
  linarith [mul_le_mul_of_nonneg_left h10Impl ha]
private theorem zModLeFinrankBound (n : ℕ) {C₀ : ℕ} (h : 1 ≤ C₀) : ∀ᶠ s : Sc in subIff_2, ∀ (q : ℕ) [NeZero q]
    (X : MixedSampleSpace → ZMod q)
    (c : ℤ), s.algebraMapIdentity n C₀ ≤ q → IsUniformLocal X → ∀ p : submoduleInProof_12 C₀ s.J, ∃ E : MixedSampleSpace → ZMod ((p.1 : ℕ) ^ n), IsUniformLocal E ∧
      eventProbability (fun ω => E ω ≠ submoduleInProof_2 _ (fun ω => lieLeNorm X ω - c) ω) ≤ s.J⁻¹ ^ 5 := by
  filter_upwards [oneBound_58 n h, cBound 2] with s hb hJImpl q _ X c hq hX p
  have hq' : (0 : ℝ) < q := Nat.cast_pos.2 (NeZero.pos q)
  have m0 := Nat.cast_nonneg (α := ℝ) ((p.1 : ℕ) ^ n)
  have hm := aLePow_2 hJImpl m0 (q := q) ((mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (by linarith) (by norm_num)) m0).trans
      ((hb.2 p).trans (by exact_mod_cast hq))) hq'
  obtain ⟨E, hE, -, hτ⟩ := AbsSubLeExpectEqSumDivCardTheory.subgroupEquivEqApp (m := (p.1 : ℕ) ^ n) (by exact_mod_cast hm.1) hX
    (AbsSubLeExpectEqSumDivCardTheory.indepGt hX.1)
  refine ⟨fun ω => E ω - c, hE.comp (uniqueApplySymmApply (Equiv.subRight (c : ZMod ((p.1 : ℕ) ^ n)))),
    (AbsSubLeExpectEqSumDivCardTheory.propextSubmoduleEq fun ω => ?_).trans_le (hτ.trans ?_)⟩
  · simp only [submoduleInProof_2, lieLeNorm, Int.cast_sub, Int.cast_natCast, ne_eq, sub_left_inj]
  · linarith [div_nonneg m0 hq'.le]
theorem arithmeticSubIff (n : ℕ) {C₀ : ℕ} (h : 1 ≤ C₀) : ∀ᶠ s : Sc in subIff_2, ∀ (q : ℕ) [NeZero q]
    (X : MixedSampleSpace → ZMod q),
    s.algebraMapIdentity n C₀ ≤ q → IsUniformLocal X → MatrixPosCardBitsData s n C₀ (lieLeNorm X) := by
  filter_upwards [zModLeFinrankBound n h, cBound 0] with s hs hJImpl q _ X hq hX
  refine ⟨hX.1.comp fun x => (x.val : ℤ), fun p => ?_⟩
  obtain ⟨E, hE, hτ⟩ := hs q X 0 hq hX p
  simp only [sub_zero] at hτ
  exact ⟨E, hE, hτ.trans (by linarith [pow_nonneg (inv_nonneg.2 hJImpl) 5])⟩
theorem MatrixPosCardBitsData.hat : ∀ᶠ s : Sc in subIff_2, ∀ {n C₀ : ℕ} {V : MixedSampleSpace → ℤ}, MatrixPosCardBitsData s n C₀ V → ∀ p : submoduleInProof_12 C₀ s.J,
    ∃ E : MixedSampleSpace → ZMod ((p.1 : ℕ) ^ n), FilterPrimesPrimesCondition s E V := by
  filter_upwards [cBound 2] with s hJImpl n C₀ V hV p
  obtain ⟨E, hE, hτ⟩ := hV.2 p
  exact ⟨E, hE, hτ.trans (by
    nlinarith [inv_anti₀ two_pos hJImpl, pow_nonneg (inv_nonneg.2 (by linarith : (0 : ℝ) ≤ s.J)) 4])⟩
theorem nLeLam (c : ℕ) : ∀ᶠ s : Sc in subIff_2, ∀ τ N : ℝ, 0 ≤ τ → τ ≤ s.J⁻¹ ^ 3 → N ≤ s.J →
    s.lam ^ c * √(Real.binEntropy τ + τ * N) ≤ s.tiImpl c := by
  filter_upwards [lamBound_2, lamBound 3 (c * (2 * 2))] with s ⟨h2, h3, h4⟩ hJImpl τ N h0 hτ hN
  have J0Impl : 0 < s.J := by linarith
  have analyticAtInProof := pow_pos (by linarith : 0 < s.lam) c
  have i0 := inv_nonneg.2 J0Impl.le
  have i1Impl : s.J⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have hτ1 : τ ≤ s.J⁻¹ ^ 2 := hτ.trans (pow_le_pow_of_le_one i0 i1Impl (by norm_num))
  have := AbsSubLeExpectEqSumDivCardTheory.binEntropyLeMul h0 (hτ1.trans (pow_le_one₀ i0 i1Impl))
  have := Real.sqrt_le_iff.2 ⟨i0, hτ1⟩
  have := mul_le_mul_of_nonneg_right hτ1 J0Impl.le
  have : s.J⁻¹ ^ 2 * s.J = s.J⁻¹ := by rw [pow_two, mul_assoc, inv_mul_cancel₀ J0Impl.ne', mul_one]
  have : 3 * s.J⁻¹ ≤ (s.tiImpl c ^ 2) ^ 2 := by
    rw [Sc.tiImpl, ← pow_mul, ← pow_mul, inv_pow, ← div_eq_mul_inv, div_le_iff₀ J0Impl, inv_mul_eq_div,
      le_div_iff₀ (pow_pos (by linarith) _)]
    exact hJImpl
  calc _ ≤ s.lam ^ c * s.tiImpl c ^ 2 := mul_le_mul_of_nonneg_left (Real.sqrt_le_iff.2
        ⟨by positivity, by linarith [mul_le_mul_of_nonneg_left hN h0]⟩) analyticAtInProof.le
    _ = s.tiImpl c := by rw [Sc.tiImpl, inv_pow, pow_two, ← mul_assoc, mul_inv_cancel₀ analyticAtInProof.ne', one_mul]
theorem MeasureUniformOnCondition.detLog {J z : ℝ} {L : MixedSampleSpace → ℤ} (h : MeasureUniformOnCondition J z L) : Loc L := by
  exact h.imp fun _ h => dependsOnIffElimInr.2 h.1
open Classical in
private theorem locIff_2 {J z : ℝ} {L : MixedSampleSpace → ℤ} : MeasureUniformOnCondition J z L ↔ Loc L ∧
    ∀ A : Set ℤ, |eventProbability (fun ω => L ω ∈ A) -
      𝔼 a ∈ Finset.Icc (-⌊Real.exp z⌋₊ : ℤ) ⌊Real.exp z⌋₊, if a ∈ A then (1 : ℝ) else 0| ≤
        J⁻¹ ^ 5 := by
  have e : ∀ A : Set ℤ, (((Finset.Icc (-⌊Real.exp z⌋) ⌊Real.exp z⌋).filter (· ∈ A)).card : ℝ) /
      (2 * ⌊Real.exp z⌋ + 1) = 𝔼 a ∈ Finset.Icc (-⌊Real.exp z⌋₊ : ℤ) ⌊Real.exp z⌋₊,
        if a ∈ A then (1 : ℝ) else 0 := fun A => by
    rw [Finset.expect_eq_sum_div_card, Finset.sum_boole, Int.card_Icc,
      ← Int.natCast_floor_eq_floor (Real.exp_pos z).le]
    congr 1
    norm_cast
    omega
  constructor
  · rintro ⟨I, hI, h⟩
    refine ⟨⟨I, dependsOnIffElimInr.2 hI⟩, fun A => ?_⟩
    rw [← e, submoduleSizeUnivEq fun _ _ e' => congrArg (· ∈ A) (dependsOnIffElimInr.2 hI e')]
    exact h A
  · rintro ⟨⟨I, hI⟩, h⟩
    refine ⟨I, dependsOnIffElimInr.1 hI, fun A => ?_⟩
    rw [e, ← submoduleSizeUnivEq fun _ _ e' => congrArg (· ∈ A) (hI e')]
    exact h A
private theorem sizeBound_4 {z : ℝ} (hz : 0 ≤ z) : 2 ≤ 2 * ⌊Real.exp z⌋₊ + 1 := by
  have : 1 ≤ ⌊Real.exp z⌋₊ := Nat.le_floor (by simpa using Real.one_le_exp hz)
  omega
open Classical in
private theorem iccIdentity {z : ℝ} (hz : 0 ≤ z) (l : ℕ) (A : Set ℤ) : eventProbability (fun ω => submoduleInProof_60 z l ω ∈ A) =
    𝔼 a ∈ Finset.Icc (-⌊Real.exp z⌋₊ : ℤ) ⌊Real.exp z⌋₊, if a ∈ A then (1 : ℝ) else 0 := by
  have hX := AbsSubLeExpectEqSumDivCardTheory.coordInProof_2 (sizeBound_4 hz) l
  simp only [submoduleInProof_60, lieLeNorm, sub_eq_add_neg]
  rw [AbsSubLeExpectEqSumDivCardTheory.rangeIdentity_24 hX (AbsSubLeExpectEqSumDivCardTheory.indepGt hX.1) (-⌊Real.exp z⌋₊) fun _ a => a ∈ A]
  refine Finset.expect_congr ?_ fun a _ => by by_cases ha : a ∈ A <;> simp [eventProbability, ha]
  ext a
  simp only [Finset.mem_Icc, Finset.mem_Ico]
  push_cast
  omega
private theorem locInProof_9 (z : ℝ) (l : ℕ) : Loc (submoduleInProof_60 z l) := by
  exact Loc.comp ⟨_, AbsSubLeExpectEqSumDivCardTheory.dependsOnCoord _ l⟩ fun x : ZMod (2 * ⌊Real.exp z⌋₊ + 1) =>
    (x.val : ℤ) - ⌊Real.exp z⌋₊
theorem submoduleInProof_83 {J z : ℝ} (hJImpl : 0 ≤ J) (hz : 0 ≤ z) (l : ℕ) : MeasureUniformOnCondition J z (submoduleInProof_60 z l) := by
  exact locIff_2.2 ⟨locInProof_9 z l, fun A => by
    rw [iccIdentity hz, sub_self, abs_zero]; exact pow_nonneg (inv_nonneg.2 hJImpl) 5⟩
set_option linter.unusedVariables false in
theorem submoduleLeExp {z : ℝ} (hz : 0 ≤ z) (l : ℕ) (ω : MixedSampleSpace) : |(submoduleInProof_60 z l ω : ℝ)| ≤ Real.exp z := by
  have h₁ : ((coordVar (2 * ⌊Real.exp z⌋₊ + 1) l ω).val : ℝ) ≤ 2 * ⌊Real.exp z⌋₊ := by
    exact_mod_cast Nat.lt_succ_iff.1 (ZMod.val_lt _)
  have h₂ := Nat.floor_le (Real.exp_pos z).le
  simp only [submoduleInProof_60, lieLeNorm, Int.cast_sub, Int.cast_natCast, abs_le]
  constructor <;> linarith [Nat.cast_nonneg (α := ℝ) (coordVar (2 * ⌊Real.exp z⌋₊ + 1) l ω).val]
theorem dependsOnSubmodule (z : ℝ) (l : ℕ) :
    DependsOn (submoduleInProof_60 z l) (({expInProof_36 z l} : Finset MixedAlphabetIndex) : Set MixedAlphabetIndex) := by
  exact fun _ _ e => congrArg (fun x : ZMod (2 * ⌊Real.exp z⌋₊ + 1) => (x.val : ℤ) - ⌊Real.exp z⌋₊)
    (AbsSubLeExpectEqSumDivCardTheory.dependsOnCoord _ l e)
theorem MeasureUniformOnCondition.mulEqCard (n : ℕ) {C₀ : ℕ} (h : 1 ≤ C₀) : ∀ᶠ s : Sc in subIff_2, ∀ (z : ℝ) (L : MixedSampleSpace → ℤ),
    s.logSubIff n C₀ ≤ z → MeasureUniformOnCondition s.J z L → MatrixPosCardBitsData s n C₀ L := by
  filter_upwards [zModLeFinrankBound n h] with s hs z L hz hL
  obtain ⟨hl, hL⟩ := locIff_2.1 hL
  have z0 := (Real.log_natCast_nonneg _).trans hz
  have hq : s.algebraMapIdentity n C₀ ≤ 2 * ⌊Real.exp z⌋₊ + 1 := by
    have := Nat.le_floor ((Real.le_exp_log _).trans (Real.exp_le_exp.2 hz))
    omega
  refine ⟨hl, fun p => ?_⟩
  obtain ⟨E, hE, hτ⟩ := hs _ (coordVar _ 0) ⌊Real.exp z⌋₊ hq (AbsSubLeExpectEqSumDivCardTheory.coordInProof_2 (sizeBound_4 z0) 0) p
  exact (AbsSubLeExpectEqSumDivCardTheory.disjointIdentity (AbsSubLeExpectEqSumDivCardTheory.locGtC ()) (V := submoduleInProof_2 ((p.1 : ℕ) ^ n) L)
    (hl.comp _) (τ := 2 * s.J⁻¹ ^ 5) fun A => by
      have a := hL {a | ((), (a : ZMod _)) ∈ A}
      have b := AbsSubLeExpectEqSumDivCardTheory.addDistinctNeComm E (submoduleInProof_2 _ (submoduleInProof_60 z 0)) fun c => ((), c) ∈ A
      rw [← iccIdentity z0 0] at a
      rw [AbsSubLeExpectEqSumDivCardTheory.sumIdentityLocGtGt hE (AbsSubLeExpectEqSumDivCardTheory.indepGt hE.1) fun _ c => ((), c) ∈ A] at b
      simp only [submoduleInProof_2, submoduleInProof_60, Set.mem_setOf_eq] at a b hτ ⊢
      linarith [(abs_le.1 a).2, (abs_le.1 b).1]).imp fun _ h => ⟨h.1, h.2.2⟩
theorem MeasureUniformOnCondition.conj {J z : ℝ} {L L' : MixedSampleSpace → ℤ} (h : MeasureUniformOnCondition J z L) (h' : MeasureUniformOnCondition J z L') :
    ∃ g : mixedRenamingGroup, eventProbability (fun ω => moveVar g L ω ≠ L' ω) ≤ 2 * J⁻¹ ^ 5 := by
  obtain ⟨hL, h₁⟩ := locIff_2.1 h
  obtain ⟨hL', h₂⟩ := locIff_2.1 h'
  exact (AbsSubLeExpectEqSumDivCardTheory.existsHIHV (AbsSubLeExpectEqSumDivCardTheory.locGtC ()) hL' hL (τ := 2 * J⁻¹ ^ 5) fun A => by
    have a := h₁ {a | ((), a) ∈ A}
    have b := h₂ {a | ((), a) ∈ A}
    simp only [Set.mem_setOf_eq] at a b ⊢
    linarith [(abs_le.1 a).1, (abs_le.1 b).2]).imp fun _ h => h.2
def expSubIff (z : ℝ) : ℕ := ⌊Real.exp (z / 2)⌋₊
theorem addNeLog (n : ℕ) {C₀ : ℕ} (h : 1 ≤ C₀) : ∀ᶠ s : Sc in subIff_2, ∀ (z : ℝ) (l l' : ℕ),
    30 * s.logSubIff n C₀ ≤ z →
    expInProof_36 (z / 2 + s.logSubIff n C₀) l ≠ expInProof_36 (z - Real.log (expSubIff z)) l' →
    let X := submoduleInProof_60 (z / 2 + s.logSubIff n C₀) l
    let Y := submoduleInProof_60 (z - Real.log (expSubIff z)) l'
    let L := fun ω => X ω + expSubIff z * Y ω
    MeasureUniformOnCondition s.J z L ∧
    (∀ v : ℤ, |(v : ℝ)| ≤ s.lam → ∃ g : mixedRenamingGroup,
      eventProbability (fun ω => moveVar g (pairVariables X Y) ω ≠ (X ω + v * Y ω, Y ω)) ≤ s.J⁻¹ ^ 5) ∧
    ∀ p : submoduleInProof_12 C₀ s.J, ∃ E : MixedSampleSpace → ZMod ((p.1 : ℕ) ^ n), IsUniformLocal E ∧ Indep E L ∧
      eventProbability (fun ω => E ω ≠ submoduleInProof_2 _ Y ω) ≤ s.J⁻¹ ^ 5 := by
  filter_upwards [oneBound_58 n h, mulLePow_2 n h, lamBound_2] with s hb hD ⟨t2, tendstoGtCoeff, comapSubtype⟩ z l l' hz hNeInProof
  intro X Y L
  have NumberFieldIsCMCondition : (2 : ℝ) ≤ s.J := by linarith
  have hLamEqPowLePowRight_2 : (2 : ℝ) ≤ s.J ^ 20 := NumberFieldIsCMCondition.trans (le_self_pow₀ (by linarith) (by norm_num))
  have hPowEqPowLePowRight_217 : s.J ^ 15 ≤ s.J ^ 20 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have constantZeroImpl : (0 : ℝ) < s.algebraMapIdentity n C₀ := by linarith [hb.1]
  have eD : Real.exp (s.logSubIff n C₀) = s.algebraMapIdentity n C₀ := Real.exp_log constantZeroImpl
  have hx2 : Real.exp (z / 2) ^ 2 = Real.exp z := by rw [← Real.exp_nat_mul]; ring_nf
  have hDx : (s.algebraMapIdentity n C₀ : ℝ) ^ 2 ≤ Real.exp (z / 2) := by
    rw [← eD, ← Real.exp_nat_mul]; exact Real.exp_le_exp.2 (by push_cast; linarith [hD.1])
  have : NeZero (expSubIff z) := ⟨(Nat.floor_pos.2 (by nlinarith)).ne'⟩
  obtain ⟨k, hk⟩ : ∃ k, (2 * ⌊Real.exp (z / 2 + s.logSubIff n C₀)⌋₊ + 1) / expSubIff z = k := ⟨_, rfl⟩
  obtain ⟨⟨A1, B1Impl, h₁, h₂⟩, primeWittVector, f1, f2, f3Impl, f4⟩ := AbsSubLeExpectEqSumDivCardTheory.addBound_70 (D := s.algebraMapIdentity n C₀) (Q := expSubIff z)
    (B := ⌊Real.exp (z - Real.log (expSubIff z))⌋₊) (M := ⌊Real.exp z⌋₊) (by linarith [hb.1]) hDx
    (by rw [Real.exp_add, eD]) rfl
    (by rw [Real.exp_sub, Real.exp_log (Nat.cast_pos.2 (NeZero.pos _)), hx2]) (by rw [hx2]) hk
  have : NeZero k := ⟨Nat.one_le_iff_ne_zero.1 ((Nat.one_le_cast (α := ℝ)).1 (by linarith [hb.1]))⟩
  have hu := indepIff.2
    ⟨AbsSubLeExpectEqSumDivCardTheory.coordInProof_2 (by omega) l, AbsSubLeExpectEqSumDivCardTheory.coordInProof_2 (by omega) l', AbsSubLeExpectEqSumDivCardTheory.indepCoord hNeInProof⟩
  have s1 := (aLePow_2 NumberFieldIsCMCondition zero_le_one (q := s.algebraMapIdentity n C₀) (by linarith [hb.1]) constantZeroImpl).2
  have d0 : 0 ≤ 1 / (s.algebraMapIdentity n C₀ : ℝ) := one_div_nonneg.2 constantZeroImpl.le
  simp only [div_eq_mul_inv] at f1 f2 f3Impl f4 s1 d0
  refine ⟨locIff_2.2 ⟨AbsSubLeExpectEqSumDivCardTheory.locGt (locInProof_9 _ l) (locInProof_9 _ l') fun a b => a + expSubIff z * b,
    fun S => (AbsSubLeExpectEqSumDivCardTheory.iccLeAdd hk hu h₁ h₂ S).trans ?_⟩, fun v hvImpl => ?_, fun p => ?_⟩
  · simp only [div_eq_mul_inv]
    linarith
  · obtain ⟨g, hg⟩ := AbsSubLeExpectEqSumDivCardTheory.locLeAdd hu v
    have s2 := (aLePow_2 NumberFieldIsCMCondition (by linarith : (0 : ℝ) ≤ s.J) (q := s.algebraMapIdentity n C₀)
      (by nlinarith [pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ s.J) (by norm_num : 16 ≤ 20),
                hb.1]) constantZeroImpl).2
    have := mul_le_mul (hvImpl.trans comapSubtype) f4 (by positivity) (by linarith)
    refine ⟨g, hg.trans ?_⟩
    simp only [div_eq_mul_inv, mul_assoc] at this s2 ⊢
    linarith
  · have m0 := Nat.cast_nonneg (α := ℝ) ((p.1 : ℕ) ^ n)
    have s3Impl := (aLePow_2 NumberFieldIsCMCondition m0 (q := s.algebraMapIdentity n C₀)
      (by nlinarith [hb.2 p, mul_le_mul_of_nonneg_left hPowEqPowLePowRight_217 m0]) constantZeroImpl).2
    obtain ⟨E, hE, hi, hτ⟩ := AbsSubLeExpectEqSumDivCardTheory.zModLeAdd hk
      ((Nat.cast_le (α := ℝ)).1 (by nlinarith [hb.2 p, mul_le_mul_of_nonneg_left hLamEqPowLePowRight_2 m0])) hu
    refine ⟨E, hE, hi, hτ.trans ?_⟩
    have := div_le_div_of_nonneg_left m0 (by linarith) primeWittVector
    rw [div_div_eq_mul_div] at this
    simp only [div_eq_mul_inv] at this s3Impl ⊢
    linarith
end ArithmeticProofFramework.ResidueGeometry
