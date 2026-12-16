module
public import P.Framework.BinaryFormFiltrations.SaturatedFamilies.OneLeValuation

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
open RadialMetricAction SubmoduleSystem SubmoduleSystem.Sub
namespace BinaryForms.LeISupIdemTheory
variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K} {ι κ : Type} [Fintype ι] [Fintype κ]

def iteratedPreimage (z z' : M.F) (m : ℤ) (S : M.Sub ι) : M.Sub ι :=
  ((S ⊓ piSubspace fun _ => z.step m) ⊔ piSubspace fun _ => z.step (m + 1)) ⊓ piSubspace fun _ => z'.step (-m)
def grImpl (z z' : M.F) (S : M.Sub ι) : M.Sub ι := ⨆ m : ℤ, iteratedPreimage z z' m S

variable {z z' : M.F} {R : ℕ} {e : ℤ → M.toSubmoduleSystem.subalgebraEnd}

theorem monotoneSub : Monotone (grImpl z z' : M.Sub ι → M.Sub ι) := fun _ _ h =>
  iSup_mono fun _ => inf_le_inf_right _ (sup_le_sup_right (inf_le_inf_right _ h) _)

theorem iteratedPreimageBound (m : ℤ) (S : M.Sub ι) : iteratedPreimage z z' m S ≤ grImpl z z' S := le_iSup (iteratedPreimage z z' · S) m

theorem uIdentity (U : M.Sub Unit) : (piSubspace fun _ : Unit => U) = U :=
  SubmoduleSystem.Sub.ext fun x => (iffEquivIdentity _ x).trans ⟨fun h => h (), fun h _ => h⟩

theorem linearMapCongrFunEq_5 {f g k : M.toSubmoduleSystem.subalgebraEnd} (h : f * g = k) (w : M.W) : f.1 (g.1 w) = k.1 w := by
  subst h; rfl

theorem addIdentity_567 (m : ℤ) (w : M.W) : (oneLeValuation e m).1 w = (e m).1 w - (e (m + 1)).1 w := rfl

namespace SubalgebraEndTopIntIdemData
variable (c : SubalgebraEndTopIntIdemData z z' R e)
include c

theorem aevalMemSubmodule_3 {m : ℤ} {x : ι → M.W} : x ∈ (piSubspace fun _ : ι => z.step m).1 ↔ ∀ i, (e m).1 (x i) = x i := by
  simp only [iffEquivIdentity, ← c.evalDistinct m, subIff_15 (c.idem m)]
  exact forall_congr' fun _ => ⟨fun h => h (), fun h _ => h⟩

theorem stepIffAdd_2 {m : ℤ} {x : ι → M.W} :
    x ∈ (piSubspace fun _ : ι => z.step (m + 1)).1 ↔ ∀ i, (e (m + 1)).1 (x i) = x i := by
  simpa using c.aevalMemSubmodule_3 (m := m + 1)

theorem stepIffAdd_3 {m : ℤ} {x : ι → M.W} : x ∈ (piSubspace fun _ : ι => z'.step (-m)).1 ↔ ∀ i, (e (m + 1)).1 (x i) = 0 := by
  simp only [iffEquivIdentity, ← c.topEqStep m, subIff_15 (c.mulEqSub_2 (m + 1))]
  exact forall_congr' fun _ => ⟨fun h => by simpa using h (), fun h _ => by simp [h]⟩

private theorem equivIdentity_4 (m : ℤ) : (piSubspace fun _ : ι => z.step m) = (⊤ : M.Sub ι).subInProof_3 (e m) :=
  SubmoduleSystem.Sub.ext fun _ => c.aevalMemSubmodule_3.trans (subIff_15 (c.idem m)).symm

omit [Fintype ι] in
theorem iccEqX_2 (x : ι → M.W) : ∑ m ∈ Finset.Icc (-(R : ℤ)) R, (fun i => (oneLeValuation e m).1 (x i)) = x := by
  funext i
  rw [Finset.sum_apply, ← LinearMap.sum_apply, ← AddSubmonoidClass.coe_finsetSum, c.iccEqOne]
  rfl

theorem iteratedPreimageIff_2 {m : ℤ} {S : M.Sub ι} {x : ι → M.W} : x ∈ (iteratedPreimage z z' m S).1 ↔
    ∃ s ∈ S.1, (∀ i, (e m).1 (s i) = s i) ∧ (fun i => (oneLeValuation e m).1 (s i)) = x := by
  have idem := linearMapCongrFunEq_5 (c.idem (m + 1))
  simp only [iteratedPreimage, iffIff, addIff_3, c.aevalMemSubmodule_3, c.stepIffAdd_2, c.stepIffAdd_3]
  constructor
  · rintro ⟨⟨s, ⟨hs, fix⟩, d, hd, rfl⟩, kill⟩
    refine ⟨s, hs, fix, funext fun i => ?_⟩
    have := kill i
    rw [Pi.add_apply, map_add, hd i] at this
    rw [addIdentity_567, fix i, Pi.add_apply, eq_neg_of_add_eq_zero_left this, sub_eq_add_neg, neg_neg]
  · rintro ⟨s, hs, fix, rfl⟩
    exact ⟨⟨s, ⟨hs, fix⟩, fun i => -(e (m + 1)).1 (s i), fun i => by simp [idem],
      funext fun i => by simp [addIdentity_567, fix, sub_eq_add_neg]⟩, fun i => by simp [addIdentity_567, fix, idem]⟩

theorem iteratedPreimageEqStep (m : ℤ) (S : M.Sub ι) : iteratedPreimage z z' m S = (S ⊓ piSubspace fun _ => z.step m).subInProof_3 (oneLeValuation e m) :=
  SubmoduleSystem.Sub.ext fun _ => c.iteratedPreimageIff_2.trans (by simp only [Sub.iffIffSub, iffIff, c.aevalMemSubmodule_3, and_assoc])

theorem iffInjIsLocalHom {S : M.Sub ι} {x : ι → M.W} :
    x ∈ (grImpl z z' S).1 ↔ ∀ m, (fun i => (oneLeValuation e m).1 (x i)) ∈ (iteratedPreimage z z' m S).1 := by
  refine ⟨fun hx m =>
    (iSup_le fun l => ?_ : grImpl z z' S ≤ (iteratedPreimage z z' m S).subInProof_18 (oneLeValuation e m)) hx, fun h => ?_⟩
  · intro _ hy
    obtain ⟨s, hs, fix, rfl⟩ := c.iteratedPreimageIff_2.1 hy
    obtain rfl | hl := eq_or_ne l m
    · exact c.iteratedPreimageIff_2.2 ⟨s, hs, fix, funext fun i => (linearMapCongrFunEq_5 (c.mulIdentity_187 l) _).symm⟩
    · simp only [Sub.iffIffSub_2, linearMapCongrFunEq_5 (c.mulEqZero_12 hl.symm)]
      exact zero_mem _
  · rw [← c.iccEqX_2 x]
    exact (grImpl z z' S).1.sum_mem fun m _ => iteratedPreimageBound m S (h m)

theorem iteratedPreimageIdentity_2 (m : ℤ) (S : M.Sub ι) : iteratedPreimage z z' m (grImpl z z' S) = iteratedPreimage z z' m S := by
  refine SubmoduleSystem.Sub.ext fun x => ⟨fun hx => ?_, fun hx => ?_⟩ <;> obtain ⟨s, hs, fix, rfl⟩ := c.iteratedPreimageIff_2.1 hx
  · exact c.iffInjIsLocalHom.1 hs m
  · exact c.iteratedPreimageIff_2.2 ⟨_, iteratedPreimageBound m S hx, fun i => linearMapCongrFunEq_5 (c.mulIdentity_273 le_rfl) _,
      funext fun i => linearMapCongrFunEq_5 (c.mulIdentity_187 m) _⟩

theorem iteratedPreimageEqAdd (m : ℤ) (S : M.Sub ι) : FiniteMassSubmoduleSystem.rank (M := M) (S ⊓ piSubspace fun _ => z.step m) =
    FiniteMassSubmoduleSystem.rank (iteratedPreimage z z' m S) + FiniteMassSubmoduleSystem.rank (M := M) (S ⊓ piSubspace fun _ => z.step (m + 1 : ℤ)) := by
  have ker : (S ⊓ piSubspace fun _ => z.step m) ⊓ Sub.subInProof_18 (oneLeValuation e m) ⊥ = S ⊓ piSubspace fun _ => z.step (m + 1 : ℤ) := by
    refine SubmoduleSystem.Sub.ext fun x => ?_
    simp only [iffIff, Sub.iffIffSub_2, subIff_3, c.aevalMemSubmodule_3, funext_iff, Pi.zero_apply, addIdentity_567, sub_eq_zero]
    refine ⟨fun ⟨⟨hs, fix⟩, h⟩ => ⟨hs, fun i => (h i).symm.trans (fix i)⟩, fun ⟨hs, fix⟩ => ?_⟩
    have fix' : ∀ i, (e m).1 (x i) = x i := fun i => by
      rw [← fix i, linearMapCongrFunEq_5 (c.mulIdentity_260 (le_add_of_nonneg_right zero_le_one))]
    exact ⟨⟨hs, fix'⟩, fun i => (fix' i).trans (fix i).symm⟩
  rw [c.iteratedPreimageEqStep, ← ker]
  exact FiniteMassSubmoduleSystem.subIdentity_6 _ _

theorem stepInt (m : ℤ) (S : M.Sub ι) :
    FiniteMassSubmoduleSystem.rank (M := M) (grImpl z z' S ⊓ piSubspace fun _ => z.step m) = FiniteMassSubmoduleSystem.rank (M := M) (S ⊓ piSubspace fun _ => z.step m) := by
  have zero : ∀ (T : M.Sub ι) (n : ℤ), (R : ℤ) < n → FiniteMassSubmoduleSystem.rank (M := M) (T ⊓ piSubspace fun _ => z.step n) = 0 :=
    fun T n h => by rw [stepEqBot_7 c.int h, subEqBot_6, inf_bot_eq, FiniteMassSubmoduleSystem.rank_bot]
  obtain h | h := lt_or_ge (R : ℤ) m
  · rw [zero _ _ h, zero _ _ h]
  induction m, h using Int.leInductionDown with
  | base =>
    rw [c.iteratedPreimageEqAdd _ (grImpl z z' S), c.iteratedPreimageEqAdd _ S, c.iteratedPreimageIdentity_2, zero _ _ (lt_add_one _),
      zero _ _ (lt_add_one _)]
  | pred n _ ih => rw [c.iteratedPreimageEqAdd _ (grImpl z z' S), c.iteratedPreimageEqAdd _ S, c.iteratedPreimageIdentity_2, sub_add_cancel, ih]

theorem intLeRflEq (S : M.Sub ι) : FiniteMassSubmoduleSystem.rank (grImpl z z' S) = FiniteMassSubmoduleSystem.rank S := by
  have := c.stepInt (-R) S
  rwa [stepEqTop_5 c.int le_rfl, subEqTop, inf_top_eq, inf_top_eq] at this

theorem topEqFinrankIdentity : grImpl z z' (⊤ : M.Sub ι) = ⊤ := FiniteMassSubmoduleSystem.aEqB_4 le_top (c.intLeRflEq ⊤).ge

theorem subEqBot_9 : grImpl z z' (⊥ : M.Sub ι) = ⊥ := (FiniteMassSubmoduleSystem.aEqB_4 bot_le (c.intLeRflEq ⊥).le).symm

theorem fixLe (t : Matrix κ ι K) (A : M.Sub ι) : (grImpl z z' A).map t ≤ grImpl z z' (A.map t) := by
  rw [grImpl, grImpl, FiniteMassSubmoduleSystem.submoduleSystemEqSub]
  refine iSup_mono fun m => ?_
  rw [c.iteratedPreimageEqStep, c.iteratedPreimageEqStep, ← Sub.subtypeSubmoduleEq]
  refine Sub.monotoneLLe _ ((leInfInfLeLeftLe _ _ _).trans (inf_le_inf_left _ ?_))
  rw [c.equivIdentity_4, c.equivIdentity_4, ← Sub.subtypeSubmoduleEq]
  exact Sub.monotoneLLe _ le_top

theorem comapSubmoduleBound_6 (t : Matrix κ ι K) (B : M.Sub κ) : grImpl z z' (B.comap t) ≤ (grImpl z z' B).comap t :=
  comapSubmoduleIff.1 ((c.fixLe t _).trans (monotoneSub (comapSubmoduleIff.2 le_rfl)))

theorem directSumSubmodulesIdentity_8 (m : ℤ) (A : M.Sub ι) (B : M.Sub κ) :
    iteratedPreimage z z' m (A.directSum B) = (iteratedPreimage z z' m A).directSum (iteratedPreimage z z' m B) := by
  refine SubmoduleSystem.Sub.ext fun x => ?_
  simp only [c.iteratedPreimageIff_2, Sub.directSumSubmodulesIffInl]
  constructor
  · rintro ⟨s, ⟨ha, hb⟩, fix, rfl⟩
    exact ⟨⟨_, ha, fun _ => fix _, rfl⟩, _, hb, fun _ => fix _, rfl⟩
  · rintro ⟨⟨a, ha, fa, singleIdentity⟩, b, hb, fb, evalIdentity⟩
    refine ⟨Sum.elim a b, ⟨ha, hb⟩, fun j => ?_, funext fun j => ?_⟩ <;> rcases j with i | k
    exacts [fa i, fb k, congrFun singleIdentity i, congrFun evalIdentity k]

theorem directSumSubmodulesIdentity_4 (A : M.Sub ι) (B : M.Sub κ) : grImpl z z' (A.directSum B) = (grImpl z z' A).directSum (grImpl z z' B) :=
  SubmoduleSystem.Sub.ext fun _ => by simp only [c.iffInjIsLocalHom, c.directSumSubmodulesIdentity_8, Sub.directSumSubmodulesIffInl, forall_and]

theorem iffSub_3 (S : M.Sub Unit) : L2Filtration.PairingsCancelAt z z' (grImpl z z' S) :=
  (c.sEqStep_2 _).2 fun m => Sub.iffSub_2.2 fun _ hx => iteratedPreimageBound m S (c.iffInjIsLocalHom.1 hx m)

theorem sIdentity_35 {S : M.Sub Unit} (h : L2Filtration.PairingsCancelAt z z' S) : grImpl z z' S = S := by
  refine FiniteMassSubmoduleSystem.aEqB_4 (iSup_le fun m => ?_) (c.intLeRflEq S).ge
  rw [c.iteratedPreimageEqStep]
  exact (Sub.monotoneLLe _ inf_le_left).trans ((c.sEqStep_2 S).1 h m)

theorem stepUIdentity (S : M.Sub Unit) (b : ℝ) :
    FiniteMassSubmoduleSystem.rank (M := M) (grImpl z z' S ⊓ z.step b) = FiniteMassSubmoduleSystem.rank (M := M) (S ⊓ z.step b) := by
  have := c.stepInt ⌈b⌉ S
  rwa [uIdentity, ← c.int.1 b] at this
end SubalgebraEndTopIntIdemData

end BinaryForms.LeISupIdemTheory
end ArithmeticProofFramework
