module

public import P.Framework.BinaryFormFiltrations.SaturatedFamilies.IntegralFinsetSumMeasureBotUnique
public import P.Framework.BinaryFormFiltrations.SaturatedFamilies.SubIsCompl
import P.Framework.BinaryFormFiltrations.SaturatedFamilies.SummableGtStep
@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry
open RadialMetricAction IsCompleteCAT0 BinaryForms
variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K}
def integrableGtNorm (f : M.toSubmoduleSystem.subalgebraEnd) : M.Sub Unit := SubmoduleSystem.Sub.subInProof_3 f ⊤
def Stab (f : M.toSubmoduleSystem.subalgebraEnd) (S : M.Sub Unit) : Prop := S.subInProof_3 f ≤ S
theorem appIdentitySubalgebraEnd (u : M.toSubmoduleSystem.subalgebraEndˣ) {ι : Type} [Fintype ι] (S : M.Sub ι) :
    FiniteMassSubmoduleSystem.rank (M := M) (S.subInProof_3 u.1) = FiniteMassSubmoduleSystem.rank S := by
  obtain ⟨φ, hφ, happ⟩ := FiniteMassSubmoduleSystem.appIdentity_12 u; rw [← happ]; exact hφ ι S
theorem subIdentity_157 (u : M.toSubmoduleSystem.subalgebraEndˣ) : ∃ φ : M.toSubmoduleSystem.Hom M.toSubmoduleSystem,
    ∀ (ι : Type) [Fintype ι] (S : M.Sub ι), φ.app ι S = S.subInProof_3 u.1 := by
  obtain ⟨φ, -, happ⟩ := FiniteMassSubmoduleSystem.appIdentity_12 u; exact ⟨φ, fun ι _ S => happ ι S⟩
def subIdentitySubalgebraEnd (u : M.toSubmoduleSystem.subalgebraEndˣ) : M.toSubmoduleSystem.Hom M.toSubmoduleSystem := (subIdentity_157 u).choose
theorem appIdentity_44 (u : M.toSubmoduleSystem.subalgebraEndˣ) (ι : Type) [Fintype ι] (S : M.Sub ι) : (subIdentitySubalgebraEnd u).app ι S =
    S.subInProof_3 u.1 := (subIdentity_157 u).choose_spec ι S
theorem appAppIdentity_2 (u : M.toSubmoduleSystem.subalgebraEndˣ) (S : M.Sub Unit) : FiniteMassSubmoduleSystem.rank (M := M) ((subIdentitySubalgebraEnd u).app Unit S)
    = FiniteMassSubmoduleSystem.rank S := by
  rw [appIdentity_44]; exact appIdentitySubalgebraEnd u S
def subalgebraEndStep (u : M.toSubmoduleSystem.subalgebraEndˣ) (x : M.F) : M.F := FiniteMassSubmoduleSystem.mapFiltration (subIdentitySubalgebraEnd u) (appAppIdentity_2 u) x
theorem stepIdentity_6 (u : M.toSubmoduleSystem.subalgebraEndˣ) (x : M.F) (a : ℝ) : (subalgebraEndStep u x).step a = (x.step a).subInProof_3
    u.1 := appIdentity_44 u Unit (x.step a)
theorem mulIdentity_313 (u u' : M.toSubmoduleSystem.subalgebraEndˣ) (x : M.F) : subalgebraEndStep (u * u') x = subalgebraEndStep u (subalgebraEndStep u' x) := by
  refine L2Filtration.ext (funext fun a => ?_)
  rw [stepIdentity_6, stepIdentity_6, stepIdentity_6, Units.val_mul, SubmoduleSystem.Sub.mulIdentity_15]
theorem subalgebraEndMatrixEq_2 (u : M.toSubmoduleSystem.subalgebraEndˣ) (x y : M.F) : subalgebraEndStep u (x ⊞₂ y) = subalgebraEndStep u x ⊞₂ subalgebraEndStep u y :=
  FiniteMassSubmoduleSystem.coneIdentity _ _ x y
theorem subalgebraEndMatrixEq (u : M.toSubmoduleSystem.subalgebraEndˣ) (c : ℝ≥0) (x : M.F) : subalgebraEndStep u (c • x) = c • subalgebraEndStep u x :=
  FiniteMassSubmoduleSystem.coneIdentity_2 _ _ c x
theorem matrixIdentity_219 (u : M.toSubmoduleSystem.subalgebraEndˣ) (x y : M.F) : conePairing (subalgebraEndStep u x) (subalgebraEndStep u y) = conePairing x y :=
  matrixIdentity_120 (FiniteMassSubmoduleSystem.isometryCone _ _) (FiniteMassSubmoduleSystem.coneEqZero _ _) x y
theorem xIdentity_29 {u : M.toSubmoduleSystem.subalgebraEndˣ} {x : M.F} (h : ∀ a, Stab u.1 (x.step a)) : subalgebraEndStep u x = x := by
  refine L2Filtration.ext (funext fun a => ?_); rw [stepIdentity_6]
  exact FiniteMassSubmoduleSystem.aEqB_4 (h a) (appIdentitySubalgebraEnd u _).ge
section Calculus
variable {e f g : M.toSubmoduleSystem.subalgebraEnd} {S : M.Sub Unit}
theorem mulIdentity_48 (f g : M.toSubmoduleSystem.subalgebraEnd) : integrableGtNorm (f * g) = (integrableGtNorm g).subInProof_3 f := SubmoduleSystem.Sub.mulIdentity_15 f g ⊤
theorem mulBoundInProof_24 (f g : M.toSubmoduleSystem.subalgebraEnd) : integrableGtNorm (f * g) ≤ integrableGtNorm f := SubmoduleSystem.Sub.subBound_9 f g
theorem addBound_309 (f g : M.toSubmoduleSystem.subalgebraEnd) : integrableGtNorm (f + g) ≤ integrableGtNorm f ⊔ integrableGtNorm g := SubmoduleSystem.Sub.addBound_11 f g ⊤
theorem botIff : integrableGtNorm f = ⊥ ↔ f = 0 := SubmoduleSystem.Sub.subIff_8
theorem mulIff (he : e * e = e) : integrableGtNorm f ≤ integrableGtNorm e ↔ e * f = f := SubmoduleSystem.Sub.subIffMul he
theorem submoduleSystemSubLe (f : M.toSubmoduleSystem.subalgebraEnd) (S : M.Sub Unit) : S.subInProof_3 f ≤ integrableGtNorm f :=
  SubmoduleSystem.Sub.monotoneLLe f le_top
theorem stabEq (f : M.toSubmoduleSystem.subalgebraEnd) : FiniteMassSubmoduleSystem.rank (integrableGtNorm f) = FiniteMassSubmoduleSystem.finrankLeMinpoly f := rfl
theorem Stab.aevalIff (S : M.Sub Unit) : Stab 0 S := (SubmoduleSystem.Sub.botIdentity S).trans_le bot_le
theorem Stab.ackMembership (S : M.Sub Unit) : Stab 1 S := (SubmoduleSystem.Sub.aIdentity_4 S).le
theorem Stab.mul (hf : Stab f S) (hg : Stab g S) : Stab (f * g) S :=
  (SubmoduleSystem.Sub.mulIdentity_15 f g S).trans_le ((SubmoduleSystem.Sub.monotoneLLe f hg).trans hf)
theorem Stab.add (hf : Stab f S) (hg : Stab g S) : Stab (f + g) S :=
  (SubmoduleSystem.Sub.addBound_11 f g S).trans (sup_le hf hg)
theorem Stab.intermediateFieldGt (hf : Stab f S) (hg : Stab g S) : Stab (f - g) S :=
  (SubmoduleSystem.Sub.sBound_3 f g S).trans (sup_le hf hg)
theorem Stab.smul (c : K) (hf : Stab f S) : Stab (c • f) S := (SubmoduleSystem.Sub.smulMemLe c f S).trans hf
theorem Stab.mprInProof {J : Type*} {s : Finset J} {a : J → M.toSubmoduleSystem.subalgebraEnd} (h : ∀ j ∈ s, Stab (a j) S) :
    Stab (∑ j ∈ s, a j) S := SubmoduleSystem.Sub.sumLeB h
theorem fEqZero_3 {α : Type*} {l : Filter α} [l.NeBot] {r : α → ℝ} (hr : Tendsto r l (𝓝 0))
    (h : ∀ᶠ n in l, FiniteMassSubmoduleSystem.finrankLeMinpoly f ≤ r n) : f = 0 :=
  FiniteMassSubmoduleSystem.iffSubIffSub_2.1 (le_antisymm (ge_of_tendsto hr h) (FiniteMassSubmoduleSystem.valueNonneg_36 f))
end Calculus
structure SubalgebraEndIdemSupportIdentityData_2 (M : FiniteMassSubmoduleSystem.{0} K) where
  π : ℤ → M.toSubmoduleSystem.subalgebraEnd
  idem : ∀ i, π i * π i = π i
  supportIdentity : ∀ i j, i ≠ j → π i * π j = 0
  total : ⨆ i, integrableGtNorm (π i) = ⊤
  sq : Summable fun i : ℤ => (i : ℝ) ^ 2 * FiniteMassSubmoduleSystem.rank (integrableGtNorm (π i))
namespace SubalgebraEndIdemSupportIdentityData_2
variable (G : SubalgebraEndIdemSupportIdentityData_2 M)
def oneLeFinrank (i : ℤ) : M.Sub Unit := ⨆ l ≥ i, integrableGtNorm (G.π l)
def valuationStrictBound_2 (i : ℤ) : M.Sub Unit := ⨆ l < i, integrableGtNorm (G.π l)
def lamInProof_5 (n : ℕ) : Prop := ∀ i : ℤ, i < -n ∨ n ≤ i → G.π i = 0
theorem mulIdentity_76 (i j : ℤ) : G.π i * G.π j = if i = j then G.π i else 0 := by
  split_ifs with h
  · subst h; exact G.idem i
  · exact G.supportIdentity i j h
theorem sumEqMul_3 (a : ℤ → M.toSubmoduleSystem.subalgebraEnd) {s : Finset ℤ} {i : ℤ} (hi : i ∈ s) :
    (∑ j ∈ s, a j * G.π j) * G.π i = a i * G.π i := by
  rw [Finset.sum_mul, Finset.sum_eq_single_of_mem i hi]
  · rw [mul_assoc, G.idem]
  · intro j _ hj; rw [mul_assoc, G.supportIdentity j i hj, mul_zero]
theorem sumIdentity_191 {s : Finset ℤ} {i : ℤ} (hi : i ∈ s) : (∑ j ∈ s, G.π j) * G.π i = G.π i := by
  simpa using G.sumEqMul_3 (fun _ => 1) hi
theorem sumIdentity_370 {s t : Finset ℤ} (h : s ⊆ t) : (∑ j ∈ t, G.π j) * ∑ j ∈ s, G.π j = ∑ j ∈ s,
    G.π j := by
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i hi => G.sumIdentity_191 (h hi)
private theorem sumIdentity_842 (s : Finset ℤ) :
    FiniteMassSubmoduleSystem.finrankLeMinpoly (∑ i ∈ s, G.π i) = ∑ i ∈ s, FiniteMassSubmoduleSystem.rank (integrableGtNorm (G.π i)) := by
  induction s using Finset.induction_on with
  | empty => simp [FiniteMassSubmoduleSystem.iffSubIffSub_2]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]
    refine FiniteMassSubmoduleSystem.addIdentity_145 (G.idem a) (G.sumIdentity_370 subset_rfl) ?_ ?_
    · rw [Finset.mul_sum]
      exact Finset.sum_eq_zero fun j hj => G.supportIdentity a j (by rintro rfl; exact ha hj)
    · rw [Finset.sum_mul]
      exact Finset.sum_eq_zero fun j hj => G.supportIdentity j a (by rintro rfl; exact ha hj)
theorem summableGt_2 : Summable fun i : ℤ => FiniteMassSubmoduleSystem.rank (integrableGtNorm (G.π i)) := by
  refine summable_of_sum_le (c := M.mass) (fun _ => FiniteMassSubmoduleSystem.valueNonneg_5 _) fun s => ?_; rw [← G.sumIdentity_842]
  exact FiniteMassSubmoduleSystem.powLePowLeftSuccLeSuccLe le_top
theorem tendstoGtAtTop_14 : Tendsto (fun s : Finset ℤ => FiniteMassSubmoduleSystem.finrankLeMinpoly (1 - ∑ i ∈ s, G.π i)) atTop (𝓝
    0) := by
  have htop : M.mass ≤ ∑' i, FiniteMassSubmoduleSystem.rank (integrableGtNorm (G.π i)) := by
    have := CompleteRankLattice.sumBound_49 (L := M.Sub Unit) (a := fun i => integrableGtNorm (G.π i)) G.summableGt_2
    rwa [G.total] at this
  have hle : ∑' i, FiniteMassSubmoduleSystem.rank (integrableGtNorm (G.π i)) ≤ M.mass :=
    G.summableGt_2.tsum_le_of_sum_le fun s => by rw [← G.sumIdentity_842]; exact FiniteMassSubmoduleSystem.powLePowLeftSuccLeSuccLe le_top
  have key : ∀ s : Finset ℤ,
      FiniteMassSubmoduleSystem.finrankLeMinpoly (1 - ∑ i ∈ s, G.π i) = M.mass - ∑ i ∈ s, FiniteMassSubmoduleSystem.rank (integrableGtNorm (G.π i)) := fun s => by
    have h := FiniteMassSubmoduleSystem.addIdentity_64
      (SubmoduleSystem.Sub.isComplSub (ι := Unit) (G.sumIdentity_370 (subset_refl s)))
    rw [← G.sumIdentity_842]; simp only [FiniteMassSubmoduleSystem.finrankLeMinpoly]; linarith
  simp_rw [key]
  have := (tendsto_const_nhds (x := M.mass)).sub G.summableGt_2.hasSum
  rwa [le_antisymm hle htop, sub_self] at this
theorem summableGtPow_4 (t : ℝ) : Summable fun i : ℤ => (i + t) ^ 2 * FiniteMassSubmoduleSystem.rank (integrableGtNorm (G.π i)) := by
  refine Summable.of_nonneg_of_le (fun i => mul_nonneg (sq_nonneg _) (FiniteMassSubmoduleSystem.valueNonneg_5 _))
    (fun i => ?_) ((G.sq.mul_left 2).add (G.summableGt_2.mul_left (2 * t ^ 2)))
  have := FiniteMassSubmoduleSystem.valueNonneg_5 (integrableGtNorm (G.π i)); nlinarith [sq_nonneg ((i : ℝ) - t)]
theorem mulIdentity_406 (f : M.toSubmoduleSystem.subalgebraEnd) : integrableGtNorm f = ⨆ i, integrableGtNorm (f * G.π i) := by
  refine le_antisymm ?_ (iSup_le fun i => mulBoundInProof_24 f _)
  refine FiniteMassSubmoduleSystem.aLeB_4 (l := atTop)
    (T := fun s : Finset ℤ => integrableGtNorm (f * (1 - ∑ i ∈ s, G.π i))) ?_ (Eventually.of_forall fun s => ?_)
  · exact squeeze_zero (fun _ => FiniteMassSubmoduleSystem.valueNonneg_5 _) (fun s => (FiniteMassSubmoduleSystem.mulBoundInProof_19 _ _).2)
      G.tendstoGtAtTop_14
  · calc integrableGtNorm f = integrableGtNorm (∑ i ∈ s, f * G.π i + f * (1 - ∑ i ∈ s, G.π i)) := by
          rw [← Finset.mul_sum, ← mul_add, add_sub_cancel, mul_one]
      _ ≤ integrableGtNorm (∑ i ∈ s, f * G.π i) ⊔ integrableGtNorm (f * (1 - ∑ i ∈ s, G.π i)) := addBound_309 _ _
      _ ≤ (⨆ i, integrableGtNorm (f * G.π i)) ⊔ integrableGtNorm (f * (1 - ∑ i ∈ s, G.π i)) :=
          sup_le_sup_right (SubmoduleSystem.Sub.sumLeB fun i _ => le_iSup (fun i => integrableGtNorm (f * G.π i)) i) _
theorem fEqG {f g : M.toSubmoduleSystem.subalgebraEnd} (h : ∀ i, f * G.π i = g * G.π i) : f = g := by
  rw [← sub_eq_zero]
  refine fEqZero_3 G.tendstoGtAtTop_14 (Eventually.of_forall fun s => ?_)
  have : f - g = (f - g) * (1 - ∑ i ∈ s, G.π i) := by
    rw [mul_sub, mul_one, Finset.mul_sum, Finset.sum_eq_zero fun i _ => ?_, sub_zero]
    rw [sub_mul, h, sub_self]
  rw [this]; exact (FiniteMassSubmoduleSystem.mulBoundInProof_19 _ _).2
theorem fEqG_2 {f g : M.toSubmoduleSystem.subalgebraEnd} (h : ∀ i, G.π i * f = G.π i * g) : f = g := by
  rw [← sub_eq_zero]
  refine fEqZero_3 G.tendstoGtAtTop_14 (Eventually.of_forall fun s => ?_)
  have : f - g = (1 - ∑ i ∈ s, G.π i) * (f - g) := by
    rw [sub_mul, one_mul, Finset.sum_mul, Finset.sum_eq_zero fun i _ => ?_, sub_zero]
    rw [mul_sub, h, sub_self]
  rw [this]; exact (FiniteMassSubmoduleSystem.mulBoundInProof_19 _ _).1
theorem existsSpanUniv (a : ℤ → M.toSubmoduleSystem.subalgebraEnd) : ∃ u : M.toSubmoduleSystem.subalgebraEnd, ∀ i, u * G.π i = a i * G.π i := by
  obtain ⟨u, hu⟩ := FiniteMassSubmoduleSystem.tendstoGtAtTop_16 (fun i => a i * G.π i)
    (Summable.of_nonneg_of_le (fun _ => FiniteMassSubmoduleSystem.valueNonneg_36 _) (fun i => (FiniteMassSubmoduleSystem.mulBoundInProof_19 _ _).2)
        G.summableGt_2)
  refine ⟨u, fun i => sub_eq_zero.1 (fEqZero_3 hu ?_)⟩
  filter_upwards [Filter.eventually_ge_atTop {i}] with s hs
  have : u * G.π i - a i * G.π i = -((∑ j ∈ s, a j * G.π j - u) * G.π i) := by
    rw [sub_mul, G.sumEqMul_3 a (hs (Finset.mem_singleton_self i))]; abel
  rw [this, FiniteMassSubmoduleSystem.subBoundSubmoduleSystemEq]; exact (FiniteMassSubmoduleSystem.mulBoundInProof_19 _ _).1
def instMulIdentityCard (f : ℤ → K) : M.toSubmoduleSystem.subalgebraEnd := (G.existsSpanUniv fun i => f i • 1).choose
theorem mulIdentity_39 (f : ℤ → K) (i : ℤ) : G.instMulIdentityCard f * G.π i = f i • G.π i := by
  have := (G.existsSpanUniv fun i => f i • (1 : M.toSubmoduleSystem.subalgebraEnd)).choose_spec i
  rw [smul_mul_assoc, one_mul] at this; exact this
theorem mulIdentity_78 (f : ℤ → K) (i : ℤ) : G.π i * G.instMulIdentityCard f = f i • G.π i := by
  refine G.fEqG fun j => ?_
  rw [mul_assoc, G.mulIdentity_39, mul_smul_comm, smul_mul_assoc, G.mulIdentity_76]; split_ifs with h
  · rw [h]
  · simp
theorem mulIdentity_91 (f g : ℤ → K) : G.instMulIdentityCard (f * g) = G.instMulIdentityCard f * G.instMulIdentityCard g := by
  refine G.fEqG fun i => ?_
  rw [G.mulIdentity_39, mul_assoc, G.mulIdentity_39, mul_smul_comm, G.mulIdentity_39, smul_smul, Pi.mul_apply,
      mul_comm]
theorem addIdentity_109 (f g : ℤ → K) : G.instMulIdentityCard (f + g) = G.instMulIdentityCard f + G.instMulIdentityCard g := by
  refine G.fEqG fun i => ?_
  rw [G.mulIdentity_39, add_mul, G.mulIdentity_39, G.mulIdentity_39, Pi.add_apply, add_smul]
theorem smulMulAssocMulIdentityEq (c : K) (f : ℤ → K) : G.instMulIdentityCard (c • f) = c • G.instMulIdentityCard f := by
  refine G.fEqG fun i => ?_
  rw [G.mulIdentity_39, smul_mul_assoc, G.mulIdentity_39, smul_smul, Pi.smul_apply, smul_eq_mul]
theorem oneIdentity_22 : G.instMulIdentityCard 1 = 1 := by
  refine G.fEqG fun i => ?_; rw [G.mulIdentity_39, one_mul, Pi.one_apply, one_smul]
theorem stabInProof_6 {f : M.toSubmoduleSystem.subalgebraEnd} {S : M.Sub Unit} (h : ∀ i j, Stab (G.π i * f * G.π j)
    S) :
    Stab f S := by
  refine FiniteMassSubmoduleSystem.aLeB_4 (l := atTop)
    (T := fun s : Finset ℤ => integrableGtNorm (f - (∑ i ∈ s, G.π i) * f * ∑ i ∈ s, G.π i)) ?_
    (Eventually.of_forall fun s => ?_)
  · refine squeeze_zero (fun _ => FiniteMassSubmoduleSystem.valueNonneg_5 _) (fun s => ?_)
      (by simpa using G.tendstoGtAtTop_14.const_mul 2)
    set e := ∑ i ∈ s, G.π i; have : f - e * f * e = (1 - e) * f + e * f * (1 - e) := by noncomm_ring
    change FiniteMassSubmoduleSystem.finrankLeMinpoly _ ≤ _; rw [this]
    linarith [FiniteMassSubmoduleSystem.addLeS ((1 - e) * f) (e * f * (1 - e)), (FiniteMassSubmoduleSystem.mulBoundInProof_19 (1 - e) f).1,
      (FiniteMassSubmoduleSystem.mulBoundInProof_19 (e * f) (1 - e)).2]
  · set e := ∑ i ∈ s, G.π i
    have hS : Stab (e * f * e) S := by
      simp only [e, Finset.sum_mul, Finset.mul_sum]
      exact Stab.mprInProof fun i _ => Stab.mprInProof fun j _ => h _ _
    calc S.subInProof_3 f = S.subInProof_3 (e * f * e + (f - e * f * e)) := by rw [add_sub_cancel]
      _ ≤ S.subInProof_3 (e * f * e) ⊔ S.subInProof_3 (f - e * f * e) := SubmoduleSystem.Sub.addBound_11 _ _ _
      _ ≤ S ⊔ integrableGtNorm (f - e * f * e) := sup_le_sup hS (submoduleSystemSubLe _ _)
theorem stabInProof_21 {f : M.toSubmoduleSystem.subalgebraEnd} {S : M.Sub Unit} (h : ∀ i j, Stab (G.π i * f * G.π j) S)
    (stabInProof_29 : ∀ i, Stab (G.π i) S) : Stab f S := G.stabInProof_6 h
theorem stabInProof {S : M.Sub Unit} (hS : ∀ i, Stab (G.π i) S) (f : ℤ → K) : Stab (G.instMulIdentityCard f) S := by
  refine G.stabInProof_6 fun i j => ?_; rw [G.mulIdentity_78, smul_mul_assoc]
  exact ((hS i).mul (hS j)).smul _
def degreeOfEqMinpoly (s : Set ℤ) : M.toSubmoduleSystem.subalgebraEnd := G.instMulIdentityCard (s.indicator 1)
open Classical in
theorem mulIdentity_88 (s : Set ℤ) (i : ℤ) : G.degreeOfEqMinpoly s * G.π i = if i ∈ s then G.π i else 0 := by
  rw [degreeOfEqMinpoly, G.mulIdentity_39]; by_cases h : i ∈ s <;> simp [h]
theorem mulEqInter (s t : Set ℤ) : G.degreeOfEqMinpoly s * G.degreeOfEqMinpoly t = G.degreeOfEqMinpoly (s ∩ t) := by
  rw [degreeOfEqMinpoly, degreeOfEqMinpoly, degreeOfEqMinpoly, ← G.mulIdentity_91, Set.inter_indicator_one]
theorem mulIdentity_67 (s : Set ℤ) : G.degreeOfEqMinpoly s * G.degreeOfEqMinpoly s = G.degreeOfEqMinpoly s := by rw [mulEqInter, Set.inter_self]
theorem subIdentity_163 (s : Set ℤ) : 1 -                  G.degreeOfEqMinpoly s = G.degreeOfEqMinpoly sᶜ := by
  refine G.fEqG fun i => ?_; rw [sub_mul, one_mul, G.mulIdentity_88,             G.mulIdentity_88]
  by_cases h : i ∈ s <;> simp [h]
theorem inlIdentitySumEqSingleEq (i : ℤ) : G.degreeOfEqMinpoly {i} =                G.π i := by
  refine G.fEqG fun j => ?_; rw [G.mulIdentity_88, G.mulIdentity_76];                   by_cases h : j = i
  · subst h; simp
  · simp [h, Ne.symm h]
theorem iciIdentity_2 (i : ℤ) : G.degreeOfEqMinpoly (Set.Ici i) - G.degreeOfEqMinpoly (Set.Ici (i + 1)) = G.π i := by
  refine G.fEqG fun j => ?_; rw [sub_mul, G.mulIdentity_88, G.mulIdentity_88, G.mulIdentity_76]
  simp only [Set.mem_Ici]; by_cases h1 : i = j
  · subst h1; simp
  · by_cases h2 : i + 1 ≤ j
    · simp [h1, h2, show i ≤ j by omega]
    · simp [h1, h2, show ¬i ≤ j by omega]
theorem mulIdentity_451 (f : M.toSubmoduleSystem.subalgebraEnd) (s : Set ℤ) : (integrableGtNorm (G.degreeOfEqMinpoly s)).subInProof_3 f = ⨆ l ∈ s, integrableGtNorm (f *
    G.π l) := by
  rw [← mulIdentity_48, G.mulIdentity_406]; refine iSup_congr fun l => ?_; rw [mul_assoc, G.mulIdentity_88]
  by_cases h : l ∈ s
  · rw [iSup_pos h]; simp only [h, ↓reduceIte]
  · rw [iSup_neg h]; simp only [h, ↓reduceIte, mul_zero]; exact botIff.2 rfl
theorem framePreIdentity_3 (s : Set ℤ) : integrableGtNorm (G.degreeOfEqMinpoly s) = ⨆ l ∈ s, integrableGtNorm (G.π l) := by
  simpa [SubmoduleSystem.Sub.aIdentity_4] using G.mulIdentity_451 1 s
theorem iciIdentity (i : ℤ) : G.oneLeFinrank i = integrableGtNorm (G.degreeOfEqMinpoly (Set.Ici i)) := (G.framePreIdentity_3 _).symm
theorem iioIdentity (i : ℤ) : G.valuationStrictBound_2 i = integrableGtNorm (G.degreeOfEqMinpoly (Set.Iio i)) := (G.framePreIdentity_3 _).symm
theorem antitoneInProof_7 : Antitone G.oneLeFinrank := fun i j h => iSup₂_mono' fun l hl => ⟨l, h.trans hl, le_rfl⟩
theorem monotoneInProof_21 : Monotone G.valuationStrictBound_2 :=
  fun i j h => iSup₂_mono' fun l hl => ⟨l, lt_of_lt_of_le hl h, le_rfl⟩
theorem leISupOfLeLe {i l : ℤ} (h : i ≤ l) : integrableGtNorm (G.π l) ≤ G.oneLeFinrank i := le_iSup₂_of_le l h le_rfl
theorem leISupOfLeLe_2 {i l : ℤ} (h : l < i) : integrableGtNorm (G.π l) ≤ G.valuationStrictBound_2 i := le_iSup₂_of_le l h le_rfl
theorem isComplLinearMap (i : ℤ) : IsCompl (G.oneLeFinrank i) (G.valuationStrictBound_2 i) := by
  rw [G.iciIdentity, G.iioIdentity, ← Set.compl_Ici, ← G.subIdentity_163]; exact SubmoduleSystem.Sub.isComplSub (G.mulIdentity_67 _)
theorem mulIdentity_142 (f : M.toSubmoduleSystem.subalgebraEnd) (i : ℤ) : (G.oneLeFinrank i).subInProof_3 f = ⨆ l ≥ i, integrableGtNorm (f * G.π l) := by
  rw [G.iciIdentity]; exact G.mulIdentity_451 f _
theorem mulIdentity_339 (f : M.toSubmoduleSystem.subalgebraEnd) (i : ℤ) : (G.valuationStrictBound_2 i).subInProof_3 f = ⨆ l < i, integrableGtNorm (f * G.π l) := by
  rw [G.iioIdentity]; exact G.mulIdentity_451 f _
theorem stabIff_2 (S : M.Sub Unit) : (∀ i, Stab (G.π i) S) ↔ ∀ i, S = S ⊓ G.oneLeFinrank i ⊔ S ⊓ G.valuationStrictBound_2 i
    := by
  have key : ∀ i, Stab (G.degreeOfEqMinpoly (Set.Ici i)) S ↔ S = S ⊓ G.oneLeFinrank i ⊔ S ⊓ G.valuationStrictBound_2 i := fun i => by
    rw [G.iciIdentity, G.iioIdentity, ← Set.compl_Ici, ← G.subIdentity_163]; exact SubmoduleSystem.subIff_10 (G.mulIdentity_67 _) S
  simp only [← key]
  exact ⟨fun h i => G.stabInProof h _, fun h i => G.iciIdentity_2 i ▸ (h i).intermediateFieldGt (h (i + 1))⟩
def evalEqZero_8 : SubalgebraEndIdemSupportIdentityData_2 M where
  π i := G.π (-i - 1)
  idem _ := G.idem _
  supportIdentity i j h := G.supportIdentity _ _ (by omega)
  total := top_le_iff.1 (G.total.ge.trans (iSup_le fun i => le_iSup_of_le (-i - 1) (by simp)))
  sq := by
    have inj : Function.Injective fun i : ℤ => -i - 1 := fun i j (h : -i - 1 = -j - 1) => by omega
    simpa [Function.comp_def] using (G.summableGtPow_4 1).comp_injective inj
theorem leAntisymmISupEq (i : ℤ) : G.evalEqZero_8.oneLeFinrank i = G.valuationStrictBound_2 (-i) := by
  refine le_antisymm (iSup₂_le fun l hl => G.leISupOfLeLe_2 (by omega)) (iSup₂_le fun l hl => ?_)
  refine le_iSup₂_of_le (-l - 1) (by omega) ?_
  show integrableGtNorm (G.π l) ≤ integrableGtNorm (G.π (-(-l - 1) - 1)); rw [show -(-l - 1) - 1 = l by omega]
theorem indicatorBound_2 (s : Set ℤ) : FiniteMassSubmoduleSystem.rank (integrableGtNorm (G.degreeOfEqMinpoly s)) ≤ ∑' l, s.indicator (fun l => FiniteMassSubmoduleSystem.rank (integrableGtNorm
    (G.π l))) l := by
  have ha : ∀ l, FiniteMassSubmoduleSystem.rank (⨆ (_ : l ∈ s), integrableGtNorm (G.π l)) = s.indicator (fun l => FiniteMassSubmoduleSystem.rank (integrableGtNorm (G.π l)))
      l := by
    intro l; by_cases h : l ∈ s
    · rw [iSup_pos h, Set.indicator_of_mem h]
    · rw [iSup_neg h, FiniteMassSubmoduleSystem.rank_bot]; exact (Set.indicator_apply_eq_zero.2 fun h' => absurd h' h).symm
  have hs : Summable fun l => FiniteMassSubmoduleSystem.rank (⨆ (_ : l ∈ s), integrableGtNorm (G.π l)) :=
    (G.summableGt_2.indicator s).congr fun l => (ha l).symm
  rw [G.framePreIdentity_3, ← tsum_congr ha]
  exact CompleteRankLattice.sumBound_49 (L := M.Sub Unit) (a := fun l => ⨆ (_ : l ∈ s), integrableGtNorm (G.π l)) hs
theorem tendstoGtAtTop_44 : Tendsto (fun n : ℕ => (n : ℝ) * FiniteMassSubmoduleSystem.rank (G.oneLeFinrank n)) atTop (𝓝 0) := by
  set c := fun l : ℤ => (l : ℝ) ^ 2 * FiniteMassSubmoduleSystem.rank (integrableGtNorm (G.π l))
  have c0 : ∀ l, 0 ≤ c l := fun l => mul_nonneg (sq_nonneg _) (FiniteMassSubmoduleSystem.valueNonneg_5 _)
  have tail : Tendsto (fun n : ℕ => ∑' l, (Set.Ici (n : ℤ)).indicator c l) atTop (𝓝 0) := by
    have := tendsto_tsum_of_dominated_convergence (𝓕 := atTop)
      (f := fun (n : ℕ) l => (Set.Ici (n : ℤ)).indicator c l) (g := fun _ => (0 : ℝ)) (bound := c)
          G.sq
      (fun l => tendsto_const_nhds.congr' ?_) (Eventually.of_forall fun n l => ?_)
    · simpa using this
    · filter_upwards [eventually_gt_atTop l.toNat] with n hn
      exact (Set.indicator_apply_eq_zero.2 fun h => absurd (Set.mem_Ici.1 h) (by omega)).symm
    · rw [Real.norm_eq_abs, abs_of_nonneg (Set.indicator_nonneg (fun l _ => c0 l) l)]
      exact Set.indicator_le_self' (fun l _ => c0 l) l
  refine squeeze_zero (fun n => mul_nonneg n.cast_nonneg (FiniteMassSubmoduleSystem.valueNonneg_5 _)) (fun n => ?_) tail
  rw [G.iciIdentity]; refine (mul_le_mul_of_nonneg_left (G.indicatorBound_2 _) n.cast_nonneg).trans ?_
  rw [← tsum_mul_left]
  refine Summable.tsum_le_tsum (fun l => ?_) ((G.summableGt_2.indicator _).mul_left _)
      (G.sq.indicator _)
  by_cases h : l ∈ Set.Ici (n : ℤ)
  · have hn : (n : ℤ) ≤ l ^ 2 := by
      rcases (show l = 0 ∨ 1 ≤ l by have := Set.mem_Ici.1 h; omega) with rfl | hl
      · have := Set.mem_Ici.1 h; simp; omega
      · nlinarith [Set.mem_Ici.1 h]
    simp only [Set.indicator_of_mem h, c]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hn) (FiniteMassSubmoduleSystem.valueNonneg_5 _)
  · simp [h]
theorem topIdentity_18 : ⨆ i, G.oneLeFinrank i = ⊤ :=
  top_le_iff.1 (G.total.ge.trans (iSup_le fun i => (G.leISupOfLeLe le_rfl).trans (le_iSup G.oneLeFinrank i)))
theorem botIdentity_15 : ⨅ i, G.oneLeFinrank i = ⊥ := by
  have hl : Tendsto (fun n : ℕ => FiniteMassSubmoduleSystem.rank (G.oneLeFinrank n)) atTop (𝓝 0) :=
    squeeze_zero' (Eventually.of_forall fun _ => FiniteMassSubmoduleSystem.valueNonneg_5 _)
      ((eventually_ge_atTop 1).mono fun n hn =>
        le_mul_of_one_le_left (FiniteMassSubmoduleSystem.valueNonneg_5 _) (by exact_mod_cast hn)) G.tendstoGtAtTop_44
  have h0 : FiniteMassSubmoduleSystem.rank (⨅ i, G.oneLeFinrank i) ≤ 0 :=
    ge_of_tendsto hl (Eventually.of_forall fun n => FiniteMassSubmoduleSystem.powLePowLeftSuccLeSuccLe (iInf_le _ _))
  exact (FiniteMassSubmoduleSystem.aEqB_4 bot_le (h0.trans FiniteMassSubmoduleSystem.rank_bot.ge)).symm
private theorem integrableOnGtIoi_12 : IntegrableOn (fun a : ℝ => a * FiniteMassSubmoduleSystem.rank (G.oneLeFinrank ⌈a - 1 / 2⌉))
    (Set.Ioi 0) := by
  have anti : Antitone fun a : ℝ => FiniteMassSubmoduleSystem.rank (G.oneLeFinrank ⌈a - 1 / 2⌉) := fun a b h =>
    FiniteMassSubmoduleSystem.powLePowLeftSuccLeSuccLe (G.antitoneInProof_7 (Int.ceil_mono (by linarith)))
  refine integrableOnGtIoi_2 (r := fun l : ℤ => (l : ℝ) + 1 / 2) (fun l => FiniteMassSubmoduleSystem.valueNonneg_5 (integrableGtNorm
      (G.π l)))
    (G.summableGtPow_4 (1 / 2)) anti (fun _ => FiniteMassSubmoduleSystem.valueNonneg_5 _) fun a _ => ?_
  rw [G.iciIdentity]; refine (ENNReal.ofReal_le_ofReal (G.indicatorBound_2 _)).trans (le_of_eq ?_)
  rw [ENNReal.ofReal_tsum_of_nonneg (fun _ => Set.indicator_nonneg (fun _ _ => FiniteMassSubmoduleSystem.valueNonneg_5 _) _)
    (G.summableGt_2.indicator _)]
  refine tsum_congr fun l => ?_; by_cases h : a ≤ (l : ℝ) + 1 / 2
  · have hl : l ∈ Set.Ici ⌈a - 1 / 2⌉ := Set.mem_Ici.2 (Int.ceil_le.2 (by linarith))
    rw [Set.indicator_of_mem hl, Set.indicator_of_mem (Set.mem_Iic.2 h)]
  · have hl : l ∉ Set.Ici ⌈a - 1 / 2⌉ := fun hl => h (by linarith [Int.ceil_le.1 (Set.mem_Ici.1
      hl)])
    rw [Set.indicator_apply_eq_zero.2 fun h' => absurd h' hl, ENNReal.ofReal_zero,
      Set.indicator_apply_eq_zero.2 fun h' => absurd (Set.mem_Iic.1 h') h]
theorem subGt_16 : IsL2Filtration fun a : ℝ => G.oneLeFinrank ⌈a - 1 / 2⌉ := by
  have anti : Antitone fun a : ℝ => G.oneLeFinrank ⌈a - 1 / 2⌉ := fun a b h =>
    G.antitoneInProof_7 (Int.ceil_mono (by linarith))
  refine ⟨anti, fun a => ?_, ?_, ?_, G.integrableOnGtIoi_12, ?_⟩
  · refine le_antisymm (le_iInf₂ fun b hb => anti (le_of_lt hb)) ?_
    have hc : (⌈a - 1 / 2⌉ : ℝ) - 1 / 2 < a := by linarith [Int.ceil_lt_add_one (a - 1 / 2)]
    obtain ⟨b, hb1, hb2⟩ := exists_between hc
    exact iInf₂_le_of_le b hb2 (G.antitoneInProof_7 (Int.le_ceil_iff.2 (by linarith)))
  · refine top_le_iff.1 (G.topIdentity_18.ge.trans (iSup_le fun i : ℤ => ?_))
    refine le_iSup_of_le ((i : ℝ) + 1 / 2) ?_
    simp only [add_sub_cancel_right, Int.ceil_intCast, le_refl]
  · refine le_bot_iff.1 ((le_iInf fun i : ℤ => ?_).trans G.botIdentity_15.le)
    refine iInf_le_of_le ((i : ℝ) + 1 / 2) ?_
    simp only [add_sub_cancel_right, Int.ceil_intCast, le_refl]
  ·
    have hr : IntegrableOn (fun a : ℝ => -a * FiniteMassSubmoduleSystem.rank (G.evalEqZero_8.oneLeFinrank ⌈-a - 1 / 2⌉)) (Set.Iio 0) :=
      IntegrableOn.comp_neg_Iio (f := fun a : ℝ => a * FiniteMassSubmoduleSystem.rank (G.evalEqZero_8.oneLeFinrank ⌈a - 1 / 2⌉))
        (by rw [neg_zero]; exact G.evalEqZero_8.integrableOnGtIoi_12)
    have hAddEqZero : Antitone fun a : ℝ => val (G.oneLeFinrank ⌈a - 1 / 2⌉) := fun a b h => FiniteMassSubmoduleSystem.powLePowLeftSuccLeSuccLe (anti h)
    refine hr.mono' (measurable_id.mul (measurable_const.sub hAddEqZero.measurable)).aestronglyMeasurable
      (ae_restrict_of_forall_mem measurableSet_Iio fun a ha => ?_)
    have hc := FiniteMassSubmoduleSystem.addIdentity_64 (G.isComplLinearMap ⌈a - 1 / 2⌉)
    have hle : FiniteMassSubmoduleSystem.rank (G.valuationStrictBound_2 ⌈a - 1 / 2⌉) ≤ FiniteMassSubmoduleSystem.rank (G.evalEqZero_8.oneLeFinrank ⌈-a - 1 / 2⌉) := by
      rw [leAntisymmISupEq]; refine FiniteMassSubmoduleSystem.powLePowLeftSuccLeSuccLe (G.monotoneInProof_21 ?_); rw [le_neg, Int.ceil_le]; push_cast
      linarith [Int.ceil_lt_add_one (a - 1 / 2)]
    rw [FiniteMassSubmoduleSystem.matrixEqRange, FiniteMassSubmoduleSystem.subCardEq, norm_mul, Real.norm_of_nonpos ha.le,
      Real.norm_of_nonneg (sub_nonneg.2 (show FiniteMassSubmoduleSystem.rank _ ≤ M.mass from FiniteMassSubmoduleSystem.powLePowLeftSuccLeSuccLe le_top))]
    exact mul_le_mul_of_nonneg_left (by linarith) (neg_nonneg.2 ha.le)
theorem subGt_25 : IsL2Filtration fun a : ℝ => G.valuationStrictBound_2 (-⌈a - 1 / 2⌉) := by
  simpa only [leAntisymmISupEq] using G.evalEqZero_8.subGt_16
def valuationInProof_2 : M.F := G.subGt_16.toL2Filtration
def w' : M.F := G.subGt_25.toL2Filtration
theorem valuationEqSub (a : ℝ) : G.valuationInProof_2.step a = G.oneLeFinrank ⌈a - 1 / 2⌉ := rfl
theorem stepEqSub (a : ℝ) : G.w'.step a = G.valuationStrictBound_2 (-⌈a - 1 / 2⌉) := rfl
theorem valuationInProof_9 : L2Filtration.IsOpposite G.valuationInProof_2 G.w' := by
  have dense : Dense (Set.range fun i : ℤ => (i : ℝ) + 1 / 2)ᶜ := (Set.countable_range
      _).dense_compl ℝ
  refine L2Filtration.matrixInProof_166 dense fun a ha => ?_
  have hNeInProof : ∀ i : ℤ, a ≠ i + 1 / 2 := fun i h => ha ⟨i, h.symm⟩
  have key : ⌈-a - 1 / 2⌉ = -⌈a - 1 / 2⌉ := by
    have h1 := Int.ceil_lt_add_one (a - 1 / 2)
    have h2 : a - 1 / 2 < ⌈a - 1 / 2⌉ :=
      lt_of_le_of_ne (Int.le_ceil _) fun h => hNeInProof ⌈a - 1 / 2⌉ (by linarith)
    rw [Int.ceil_eq_iff]; push_cast; constructor <;> linarith
  rw [valuationEqSub, stepEqSub, key, neg_neg]; exact G.isComplLinearMap _
theorem sEqStep_2 (S : M.Sub Unit) : L2Filtration.PairingsCancelAt G.valuationInProof_2 G.w' S ↔ ∀ i, Stab (G.π i) S := by
  rw [stabIff_2]; constructor
  · intro h i; have hs := G.valuationInProof_9.sEqStep_3 h ((i : ℝ) + 1 / 2)
    rw [valuationEqSub, add_sub_cancel_right, Int.ceil_intCast] at hs
    refine le_antisymm (hs.le.trans (sup_le_sup_left (inf_le_inf_left S (iSup₂_le fun b hb => ?_))
        _))
      (sup_le inf_le_left inf_le_left)
    rw [stepEqSub]; refine G.monotoneInProof_21 ?_; rw [neg_le, Int.le_ceil_iff]; push_cast
    linarith [Set.mem_Ioi.1 hb]
  · intro h
    refine (G.valuationInProof_9.sEqStep_2 S).2 fun a _ => le_antisymm ?_ (sup_le inf_le_left inf_le_left)
    rw [valuationEqSub, stepEqSub]
    refine (h ⌈a - 1 / 2⌉).le.trans (sup_le_sup_left (inf_le_inf_left S (G.monotoneInProof_21 ?_)) _)
    rw [le_neg, Int.ceil_le]; push_cast; linarith [Int.ceil_lt_add_one (a - 1 / 2)]
theorem lamInProof_5.botIdentity_30 {G : SubalgebraEndIdemSupportIdentityData_2 M} {n : ℕ} (h : G.lamInProof_5 n) {i : ℤ} (hi : n ≤ i) : G.oneLeFinrank i = ⊥ :=
  iSup₂_eq_bot.2 fun l hl => by rw [h l (Or.inr (by omega)), botIff.2 rfl]
theorem lamInProof_5.botIdentity_37 {G : SubalgebraEndIdemSupportIdentityData_2 M} {n : ℕ} (h : G.lamInProof_5 n) {i : ℤ} (hi : i ≤ -n) : G.valuationStrictBound_2 i = ⊥ :=
  iSup₂_eq_bot.2 fun l hl => by rw [h l (Or.inl (by omega)), botIff.2 rfl]
theorem lamInProof_5.topIdentity_65 {G : SubalgebraEndIdemSupportIdentityData_2 M} {n : ℕ} (h : G.lamInProof_5 n) {i : ℤ} (hi : i ≤ -n) : G.oneLeFinrank i = ⊤ := by
  simpa [h.botIdentity_37 hi] using (G.isComplLinearMap i).sup_eq_top
theorem lamInProof_5.mulGeValuation {G : SubalgebraEndIdemSupportIdentityData_2 M} {n : ℕ} (h : G.lamInProof_5 n) (m : ℕ) : IsIntegerStepWithin (((2 * m : ℕ) : ℝ≥0) • G.valuationInProof_2)
    (2 * m * n) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simpa using IsIntegerStepWithin.aevalIff
  have pos : (0 : ℝ) < 2 * m := by positivity
  have step : ∀ a, (((2 * m : ℕ) : ℝ≥0) • G.valuationInProof_2).step a = G.oneLeFinrank ⌈a / (2 * m) - 1 / 2⌉ := fun a => by
    rw [L2Filtration.stepBoundInProof (by positivity), valuationEqSub]
    simp
  have ceil : ∀ (a : ℝ) (k : ℤ), ⌈a / (2 * m) - 1 / 2⌉ ≤ k ↔ a ≤ (2 * m * k + m : ℤ) := fun a k =>
      by
    rw [Int.ceil_le, sub_le_iff_le_add, div_le_iff₀ pos]; push_cast
    constructor <;> intro h <;> linarith
  simp only [IsIntegerStepWithin, step]
  refine ⟨fun a => congrArg G.oneLeFinrank (eq_of_forall_ge_iff fun k => ?_), h.topIdentity_65 ?_, h.botIdentity_30 ?_⟩
  · rw [ceil, ceil, ← Int.ceil_le, Int.cast_le]
  · rw [ceil]; push_cast; linarith
  · rw [← Int.sub_one_lt_iff, ← not_le, ceil, not_le]; push_cast; linarith
section Chain
variable {A : Type*} [Ring A] {e : ℤ → A} (mul : ∀ i j, e i * e j = e (max i j))
include mul
private theorem addIdentity_601 (i l : ℤ) : e i * (e l - e (l + 1)) = if i ≤ l then e l - e (l + 1)
    else 0 := by
  rw [mul_sub, mul, mul]; split_ifs with h
  · rw [max_eq_right h, max_eq_right (by omega)]
  · rw [max_eq_left (by omega), max_eq_left (by omega), sub_self]
private theorem addIdentity_363 (i j : ℤ) :
    (e i - e (i + 1)) * (e j - e (j + 1)) = if i = j then e j - e (j + 1) else 0 := by
  rw [sub_mul, addIdentity_601 mul, addIdentity_601 mul]; by_cases h : i = j
  · subst h; simp
  · by_cases h' : i ≤ j
    · simp [h, h', show i + 1 ≤ j by omega]
    · simp [h, h', show ¬i + 1 ≤ j by omega]
private theorem addEqZero_12 (i : ℤ) : (e i - e (i + 1)) * e (i + 1) = 0 := by
  rw [sub_mul, mul, mul, max_eq_right (by omega), max_self, sub_self]
end Chain
private theorem evalEqTotalDegree {A C : ℤ → M.Sub Unit} (hA : Antitone A) (hC : Monotone C)
    (h : ∀ i, IsCompl (A i) (C i)) : ∃ e : ℤ → M.toSubmoduleSystem.subalgebraEnd, (∀ i j, e i * e j = e (max i j)) ∧
      (∀ i, integrableGtNorm (e i) = A i) ∧ ∀ i, integrableGtNorm (1 - e i) = C i := by
  choose e idem idemImC imC using fun i => SubmoduleSystem.mulEqSub (h i)
  refine ⟨e, fun i j => ?_, idemImC, imC⟩; rcases le_total i j with hij | hij
  · rw [max_eq_right hij]
    exact (mulIff (idem i)).1 ((idemImC j).trans_le ((hA hij).trans (idemImC i).ge))
  · rw [max_eq_left hij]
    have h1 := (mulIff (f := 1 - e j) (IsIdempotentElem.one_sub (idem i))).1
      ((imC j).trans_le ((hC hij).trans (imC i).ge))
    have h2 : (1 - e i) * (1 - e j) = 1 - e j - e i + e i * e j := by noncomm_ring
    rw [h2] at h1
    calc e i * e j = (1 - e j - e i + e i * e j) - (1 - e j) + e i := by abel
      _ = e i := by rw [h1]; abel
private theorem addBound_446 {e : ℤ → M.toSubmoduleSystem.subalgebraEnd} (small : Tendsto (fun k => FiniteMassSubmoduleSystem.rank (integrableGtNorm (e
    k))) atTop (𝓝 0))
    (i : ℤ) : integrableGtNorm (e i) ≤ ⨆ l ≥ i, integrableGtNorm (e l - e (l + 1)) := by
  refine FiniteMassSubmoduleSystem.aLeB_4 small ((eventually_ge_atTop i).mono fun k hk => ?_)
  induction k, hk using Int.leInduction with
  | base => exact le_sup_right
  | succ k hik ih =>
    have hk : integrableGtNorm (e k) ≤ integrableGtNorm (e k - e (k + 1)) ⊔ integrableGtNorm (e (k + 1)) := by
      simpa using addBound_309 (e k - e (k + 1)) (e (k + 1))
    exact ih.trans (sup_le le_sup_left (hk.trans (sup_le_sup_right (le_iSup₂ (f := fun l (_ : l ≥
        i) => integrableGtNorm (e l - e (l + 1))) k hik) _)))
theorem existsImCIdem {A C : ℤ → M.Sub Unit} (hA : Antitone A) (hC : Monotone C) (h : ∀ i,
    IsCompl (A i) (C i))
    (top : ⨆ i, A i = ⊤) (bot : ⨅ i, A i = ⊥)
    (sq : Summable fun i : ℤ => (i : ℝ) ^ 2 * (FiniteMassSubmoduleSystem.rank (A i) - FiniteMassSubmoduleSystem.rank (A (i + 1)))) :
    ∃ G : SubalgebraEndIdemSupportIdentityData_2 M, (∀ i, G.oneLeFinrank i = A i) ∧ ∀ i, G.valuationStrictBound_2 i = C i := by
  obtain ⟨e, mul, idemImC, imC⟩ := evalEqTotalDegree hA hC h
  have idem : ∀ i, e i * e i = e i := fun i => by rw [mul, max_self]
  have hAddIdentity_358 : ∀ i, (e i - e (i + 1)) * (e i - e (i + 1)) = e i - e (i + 1) := fun i =>
    (addIdentity_363 mul i i).trans (ite_eq_left rfl)
  have hAddIdentity_280 : ∀ i j, i ≠ j → (e i - e (i + 1)) * (e j - e (j + 1)) = 0 := fun i j hij =>
    (addIdentity_363 mul i j).trans (ite_eq_right hij)
  have powIdentity_261 : ∀ i, FiniteMassSubmoduleSystem.rank (integrableGtNorm (e i - e (i + 1))) = FiniteMassSubmoduleSystem.rank (A i) - FiniteMassSubmoduleSystem.rank (A (i + 1)) := fun i =>
      by
    have := FiniteMassSubmoduleSystem.addIdentity_145 (hAddIdentity_358 i) (idem (i + 1)) (addEqZero_12 mul i)
      ((addIdentity_601 mul _ _).trans (ite_eq_right (by omega)))
    rw [sub_add_cancel] at this; rw [← idemImC i, ← idemImC (i + 1)]; simp only [FiniteMassSubmoduleSystem.finrankLeMinpoly] at this; unfold integrableGtNorm
    linarith
  have small : Tendsto (fun k => FiniteMassSubmoduleSystem.rank (integrableGtNorm (e k))) atTop (𝓝 0) := by
    simpa only [bot, FiniteMassSubmoduleSystem.subCardEq, FiniteMassSubmoduleSystem.rank_bot, idemImC] using CompleteRankLattice.tendstoGtAtTop_6 hA
  have le : ∀ i, A i ≤ ⨆ l ≥ i, integrableGtNorm (e l - e (l + 1)) := fun i =>
    (idemImC i).ge.trans (addBound_446 small i)
  let G : SubalgebraEndIdemSupportIdentityData_2 M := ⟨fun i => e i - e (i + 1), hAddIdentity_358, hAddIdentity_280,
    top_le_iff.1 (top.ge.trans (iSup_le fun i => (le i).trans (iSup₂_le fun l _ => le_iSup_of_le l
        le_rfl))),
    by simpa only [powIdentity_261] using sq⟩
  have ge : ∀ i, G.oneLeFinrank i = A i := fun i => by
    refine le_antisymm (iSup₂_le fun l hl => ?_) (le i); rw [← idemImC i]
    exact (mulIff (idem i)).2 ((addIdentity_601 mul i l).trans (ite_eq_left hl))
  refine ⟨G, ge, fun i => FiniteMassSubmoduleSystem.aEqB_4 (iSup₂_le fun l hl => ?_) ?_⟩
  · rw [← imC i]; refine (mulIff (IsIdempotentElem.one_sub (idem i))).2 ?_
    rw [sub_mul, one_mul, sub_eq_self]
    exact (addIdentity_601 mul i l).trans (ite_eq_right (by omega))
  · have h1 := FiniteMassSubmoduleSystem.addIdentity_64 (h i); have h2 := FiniteMassSubmoduleSystem.addIdentity_64 (G.isComplLinearMap i)
    rw [ge] at h2; linarith
end SubalgebraEndIdemSupportIdentityData_2
theorem existsStepStab {n n' : M.F} (h : L2Filtration.IsOpposite n n') {δ : ℝ} (hδ : 0 < δ) : ∃ G : SubalgebraEndIdemSupportIdentityData_2 M,
    (∀ i : ℤ, G.oneLeFinrank i = n.step (i * δ)) ∧ (∀ i : ℤ, n.rankMeasure {i * δ} = 0 → G.valuationStrictBound_2 i = n'.step (-(i * δ)))
        ∧
      ∀ S, L2Filtration.PairingsCancelAt n n' S → ∀ i, Stab (G.π i) S := by
  have mono : Monotone fun i : ℤ => (i : ℝ) * δ := fun i j hij =>
    mul_le_mul_of_nonneg_right (Int.cast_le.2 hij) hδ.le
  have top : ⨆ i : ℤ, n.step (i * δ) = ⊤ := by
    refine top_le_iff.1 (n.top.ge.trans (iSup_le fun a => le_iSup_of_le ⌊a / δ⌋ (n.anti ?_)))
    exact (le_div_iff₀ hδ).1 (Int.floor_le _)
  have bot : ⨅ i : ℤ, n.step (i * δ) = ⊥ := by
    refine le_bot_iff.1 ((le_iInf fun a => iInf_le_of_le ⌈a / δ⌉ (n.anti ?_)).trans n.bot.le)
    exact (div_le_iff₀ hδ).1 (Int.le_ceil _)
  obtain ⟨G, ge, lt⟩ := SubalgebraEndIdemSupportIdentityData_2.existsImCIdem (A := fun i => n.step (i * δ))
    (C := fun i => ⨆ b ∈ Set.Ioi (-(i * δ)), n'.step b) (n.anti.comp_monotone mono)
    (fun i j hij => biSup_mono fun b hb => (neg_le_neg (mono hij)).trans_lt hb) (fun i =>
        h.isComplMemIoi _)
    top bot (n.summableGtStep hδ)
  refine ⟨G, ge, fun i hi => FiniteMassSubmoduleSystem.aEqB_4 ?_ ?_, fun S hS => (G.stabIff_2 S).2 fun i
      => ?_⟩
  · exact (lt i).trans_le (iSup₂_le fun b hb => n'.anti (le_of_lt hb))
  · have h1 := FiniteMassSubmoduleSystem.addIdentity_64 (h.isComplLinearMap hi)
    have h2 := FiniteMassSubmoduleSystem.addIdentity_64 (G.isComplLinearMap i); rw [ge] at h2; linarith
  · rw [ge, lt]; exact h.sEqStep_3 hS _
end ArithmeticProofFramework.ResidueGeometry
