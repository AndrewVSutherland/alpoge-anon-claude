module

public import P.Framework.TensorValuations.LabelledTensors.Trans

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace ArithmeticProofFramework.FlatRealization.TensorFamilyValuation
set_option linter.unusedSectionVars false
variable {B P Z W V Z' W' V' A M : Type} {X : V → Type} {X' : V' → Type}
variable [Fintype B] [DecidableEq B] [Fintype Z] [Fintype W] [Fintype V] [DecidableEq V]
  [∀ v, Fintype (X v)] [Fintype Z'] [Fintype W'] [Fintype V'] [DecidableEq V']
  [∀ v, Fintype (X' v)] {G : ℝ}
variable (ψ : FamNodeData P B G)


private theorem pushNeZero_2 {T : FamImpl B Z W V X} (h : V → V') (hT : T ≠ 0) : T.push h ≠ 0 := by
  obtain ⟨z, w, x, hx⟩ := iffNeIffZeroApply.1 hT
  exact iffNeIffZeroApply.2 ⟨z, w, fun _ => x, hx⟩

theorem resolveLeftFamZLe {S : FamImpl B Z' W' V' X'} {T : FamImpl B Z W V X} {y' : V' → P} {y : V → P}
    (h : ZXCondition S y' T y) (h0 : S ≠ 0) : ψ.val S y' ≤ ψ.val T y := by
  classical
  rcases h with h | ⟨f, κ, c, K, hK, rfl⟩
  · exact absurd h h0
  have hs : famZ f κ c T ≠ 0 := fun e => h0 (by rw [e, kerRangeEqZero])
  obtain ⟨-, -, x₀, -⟩ := iffNeIffZeroApply.1 hs
  obtain ⟨s, α, β, L, hα, hβ, hL⟩ := hK.xMemC x₀
  subst hα hβ
  exact (ψ.push α _ h0).symm.trans_le
    ((ψ.res _ (by exact ⟨L, fun _ _ x => hL _ x⟩) (pushNeZero_2 α h0)).trans
    ((ψ.push β _ hs).trans_le (ψ.step _ (famZ_2 f κ c T) hs)))

def submoduleMemSubring (B : Type) (c : ℚ) : FamImpl B Unit Unit Empty fun _ => Unit := FamImpl.famInProof_6 B fun _ => c

theorem valueEqZero_321 (c : ℚ) (y : Empty → P) : ψ.val (submoduleMemSubring B c) y = 0 :=
  ψ.rulesCondition _ y fun u => u.elim

theorem zXCondition_8 (T : FamImpl B Z W V X) (y : V → P) (y₀ : Empty → P) (z w x) :
    ZXCondition (submoduleMemSubring B (T z w x)) y₀ T y := by
  classical
  refine ZXCondition.trans (ZXCondition.zXConditionY (Equiv.refl _) id (g := fun _ => x) (fun _ _ _ _ => rfl)
    fun _ _ _ => ?_)
    (ZXCondition.fderivEqMul (fun b _ => w b) fun b a => if a = z b then 1 else 0)
  simp [submoduleMemSubring, FamImpl.famInProof_6, FamImpl.fderivEqMul, prod_ite_zero, ← funext_iff]

open Classical in
def evalIdentity_2 (i : (B → Z) × (B → W) × ∀ v, X v) (c : ℚ) : FamImpl B Z W V X :=
  fun z w x => if (z, w, x) = i then c else 0

theorem tEqEvalIdentity (T : FamImpl B Z W V X) : T = ∑ i, evalIdentity_2 i (T i.1 i.2.1 i.2.2) := by
  funext z w x
  simp [evalIdentity_2, Finset.sum_apply]

theorem zXConditionEvalIdentity (i : (B → Z) × (B → W) × ∀ v, X v) (c : ℚ) (y : V → P) (y₀ : Empty → P) :
    ZXCondition (evalIdentity_2 i c) y (submoduleMemSubring B c) y₀ := by
  classical
  refine Or.inr ⟨fun b _ => i.1 b, fun _ _ _ => (), fun b _ a => if a = i.2.1 b then 1 else 0,
    fun a _ => ∏ v, if a v = i.2.2 v then 1 else 0,
    Loc.inlMemInr univ fun v _ => ProdCoeSortCondition.detLog (p := y v) fun a a' _ _ ha _ => by simp only [ha v rfl], ?_⟩
  funext z w x
  obtain ⟨z₀, w₀, x₀⟩ := i
  simp only [evalIdentity_2, kerRange, detIdentity_4, famZ, submoduleMemSubring, FamImpl.famInProof_6, Fintype.sum_unique,
    prod_ite_zero, prod_const_one,
    mem_univ, forall_const, Prod.mk.injEq]
  simp only [← funext_iff]
  split_ifs <;> simp_all [eq_comm]

theorem valueNonneg_3 (T : FamImpl B Z W V X) (y : V → P) : 0 ≤ ψ.val T y := by
  by_cases hT : T = 0
  · rw [hT, ψ.zero]
  obtain ⟨z, w, x, hx⟩ := iffNeIffZeroApply.1 hT
  simpa [valueEqZero_321] using resolveLeftFamZLe ψ (zXCondition_8 T y (fun e => e.elim) z w x)
    (famIff.2 (Function.ne_iff.2 ⟨fun e => e.elim, hx⟩))

theorem valueNonnegLe {S : FamImpl B Z' W' V' X'} {T : FamImpl B Z W V X} {y' : V' → P} {y : V → P}
    (h : ZXCondition S y' T y) :
    ψ.val S y' ≤ ψ.val T y := by
  by_cases hS : S = 0
  · rw [hS, ψ.zero]
    exact valueNonneg_3 ψ T y
  · exact resolveLeftFamZLe ψ h hS

theorem supportMonomialEqStep {S : FamImpl B Z' W' V' X'} {T : FamImpl B Z W V X} {y' : V' → P} {y : V → P}
    (h : ZXCondition S y' T y) (h' : ZXCondition T y S y') : ψ.val S y' = ψ.val T y :=
  le_antisymm (valueNonnegLe ψ h) (valueNonnegLe ψ h')

theorem famBound (T : FamImpl B Z W V X) (y : V → P) (u : B → Z → W) (θ : B → Z → ℚ) :
    ψ.val (FamImpl.famInProof_6 B (T.fderivEqMul u θ)) y ≤ ψ.val T y :=
  valueNonnegLe ψ (ZXCondition.fderivEqMul u θ)

theorem expBound_30 {ι : Type} (t : Finset ι) (T : ι → FamImpl B Z W V X) (y : V → P) {e : ℝ}
    (he : 0 ≤ e)
    (h : ∀ i ∈ t, T i ≠ 0 → Real.exp (ψ.val (T i) y / G) ≤ e) (h0 : ∑ i ∈ t, T i ≠ 0) :
    Real.exp (ψ.val (∑ i ∈ t, T i) y / G) ≤ t.card * e := by
  classical
  induction t using Finset.induction_on with
  | empty => simp at h0
  | insert a s ha ih =>
    have ih := fun h0 => ih (fun i hi => h i (mem_insert_of_mem hi)) h0
    rw [sum_insert ha] at h0 ⊢
    rw [card_insert_of_notMem ha, Nat.cast_succ]
    by_cases hA : T a = 0
    · rw [hA, zero_add] at h0 ⊢
      linarith [ih h0]
    by_cases hR : ∑ i ∈ s, T i = 0
    · rw [hR, add_zero]
      linarith [h a (mem_insert_self a s) hA, mul_nonneg s.card.cast_nonneg he]
    linarith [ψ.add y hA hR h0, h a (mem_insert_self a s) hA, ih hR]

theorem infinitePlaceLeLogHeight (hG : 0 < G) {ι : Type} [Fintype ι] (T : ι → FamImpl B Z W V X) (y : V → P) {s : ℝ}
    (h : ∀ i, T i ≠ 0 → ψ.val (T i) y ≤ s) (h0 : ∑ i, T i ≠ 0) :
    ψ.val (∑ i, T i) y ≤ s + G * Real.log (Fintype.card ι) := by
  obtain ⟨i, -, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero h0
  have hc : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos_iff.2 ⟨i⟩
  have := expBound_30 ψ univ T y (Real.exp_pos (s / G)).le
    (fun i _ hi => Real.exp_le_exp.2 (div_le_div_of_nonneg_right (h i hi) hG.le)) h0
  rw [card_univ, ← Real.exp_log hc, ← Real.exp_add, Real.exp_le_exp, div_le_iff₀ hG, add_mul,
    div_mul_cancel₀ s hG.ne'] at this
  linarith

theorem valuationLeMul_2 (hG : 0 < G) (T : FamImpl B Z W V X) (y : V → P) :
    ψ.val T y ≤ G * Real.log (Fintype.card ((B → Z) × (B → W) × (∀ v, X v))) := by
  by_cases hT : T = 0
  · rw [hT, ψ.zero]
    exact mul_nonneg hG.le (Real.log_natCast_nonneg _)
  rw [tEqEvalIdentity T] at hT ⊢
  simpa using infinitePlaceLeLogHeight ψ hG _ y (s := 0)
    (fun i _ => (valueNonnegLe ψ (zXConditionEvalIdentity i _ y fun e => e.elim)).trans (valueEqZero_321 ψ _ _).le) hT

theorem valueNeZero_9 {Y : V → Type} {S : FamImpl B Z W V X} {T : FamImpl B Z' W' V Y}
    (hS : S ≠ 0) (hT : T ≠ 0) : S.kroneckerMapEqTrace T ≠ 0 := by
  obtain ⟨z, w, x, hx⟩ := iffNeIffZeroApply.1 hS
  obtain ⟨z', w', x', hx'⟩ := iffNeIffZeroApply.1 hT
  exact iffNeIffZeroApply.2 ⟨fun b => (z b, z' b), fun b => (w b, w' b), fun v => (x v, x' v),
    mul_ne_zero hx hx'⟩

theorem zXConditionFam_4 {Y : V → Type} [∀ v, Fintype (Y v)] (S : FamImpl B Z W V X) (T : FamImpl B Z' W' V Y)
    (y : V → P) :
    ZXCondition (S.kroneckerMapEqTrace T) y (famInProof_8 S T) (Sum.elim y y) :=
  ZXCondition.zXConditionY (Equiv.refl _) id (g := fun a => linearIndependentIdentity (fun v => (a v).1) fun v => (a v).2)
    (by rintro (v | v) a a' H <;> simp only [linearIndependentIdentity, H v rfl]) fun _ _ _ => rfl

theorem zXConditionFam_3 {Y : V → Type} [∀ v, Fintype (Y v)] (S : FamImpl B Z W V X) (T : FamImpl B Z' W' V Y)
    (y : V → P) :
    ZXCondition (famInProof_8 S T) (Sum.elim y y) (S.kroneckerMapEqTrace T) y :=
  ZXCondition.zXConditionY (Equiv.refl _) id (g := fun a v => (a (.inl v), a (.inr v)))
    (fun v _ _ H => Prod.ext (H (.inl v) rfl) (H (.inr v) rfl)) fun _ _ _ => rfl

theorem zXConditionPush (h : V → V') (T : FamImpl B Z W V X) (y : V' → P) : ZXCondition (T.push h) y T (y ∘ h) :=
  ZXCondition.zXConditionY (Equiv.refl _) id (ProdCoeSortCondition_2.keyMvPolynomial (fun _ => rfl) fun v (a : ∀ v, X v) => a v)
    fun _ _ _ => rfl

theorem pushInProof_3 (h : V → V') (T : FamImpl B Z W V X) (y : V' → P) : ZXCondition T (y ∘ h) (T.push h) y := by
  by_cases hT : T = 0
  · exact Or.inl hT
  obtain ⟨-, -, x₀, -⟩ := iffNeIffZeroApply.1 hT
  refine ZXCondition.zXConditionY (Equiv.refl _) id (g := cardBound h x₀) (fun v a a' H => funext fun u => ?_)
    fun _ _ x => ?_
  · unfold cardBound
    split_ifs with e
    exacts [H u (by simp [e]), rfl]
  · simp [FamImpl.push, ArithmeticProofFramework.push, cardBound]

theorem famEqAdd {S : FamImpl B Z W V X} {T : FamImpl B Z' W' V' X'} (hS : S ≠ 0) (hT : T ≠ 0)
    (y : V → P) (y' : V' → P) : ψ.val (famInProof_8 S T) (Sum.elim y y') = ψ.val S y + ψ.val T y' := by
  have := ψ.mul (Sum.elim y y') (pushNeZero_2 Sum.inl hS) (pushNeZero_2 Sum.inr hT)
  rw [ψ.push _ _ hS, ψ.push _ _ hT] at this
  exact (supportMonomialEqStep ψ (((pushInProof_3 Sum.inl S _).zXConditionFam.trans
    (pushInProof_3 Sum.inr T _).zXConditionFam_2).trans
    (zXConditionFam_3 _ _ _)) ((zXConditionFam_4 _ _ _).trans ((zXConditionPush Sum.inr T _).zXConditionFam_2.trans
    (zXConditionPush Sum.inl S _).zXConditionFam))).trans this

def existsFamCard {n : ℕ} (T : Fin n → FamImpl B Z W V X) :
    FamImpl B (Fin n → Z) (Fin n → W) V fun v => Fin n → X v :=
  fun z w x => ∏ i, T i (fun b => z b i) (fun b => w b i) fun v => x v i

theorem valueNeZero_110 {n : ℕ} {T : Fin n → FamImpl B Z W V X} (h : ∀ i, T i ≠ 0) : existsFamCard T ≠ 0 := by
  choose z w x hx using fun i => iffNeIffZeroApply.1 (h i)
  exact iffNeIffZeroApply.2 ⟨fun b i => z i b, fun b i => w i b, fun v i => x i v,
    prod_ne_zero_iff.2 fun i _ => hx i⟩

theorem sumIdentity_149 {n : ℕ} (T : Fin n → FamImpl B Z W V X) (h : ∀ i, T i ≠ 0) (y : V → P) :
    ψ.val (existsFamCard T) y = ∑ i, ψ.val (T i) y := by
  induction n with
  | zero =>
    rw [Fin.sum_univ_zero]
    refine le_antisymm ((valueNonnegLe ψ (ZXCondition.zXConditionY (Equiv.ofUnique _ Unit) (fun _ => ())
      (g := fun _ e => e.elim) (fun v => v.elim) fun _ _ _ => ?_
      : ZXCondition _ _ (submoduleMemSubring B 1) fun e => e.elim)).trans
      (valueEqZero_321 ψ 1 _).le) (valueNonneg_3 ψ _ y)
    simp [existsFamCard, submoduleMemSubring, FamImpl.famInProof_6]
  | succ n ih =>
    rw [Fin.sum_univ_succ, ← ih _ fun i => h _, ← ψ.mul y (h 0) (valueNeZero_110 fun i => h _)]
    refine supportMonomialEqStep ψ (ZXCondition.zXConditionY (Fin.consEquiv fun _ => Z).symm (fun a => (a 0, Fin.tail a))
      (ProdCoeSortCondition_2.keyMvPolynomial (h := id) (fun _ => rfl) fun v (a : Fin (n + 1) → X v) => (a 0, Fin.tail a))
      fun _ _ _ => ?_)
      (ZXCondition.zXConditionY (Fin.consEquiv fun _ => Z) (fun a => Fin.cons a.1 a.2)
      (ProdCoeSortCondition_2.keyMvPolynomial (h := id) (fun _ => rfl) fun v (a : X v × (Fin n → X v)) =>
        (Fin.cons a.1 a.2 : Fin (n + 1) → X v)) fun _ _ _ => ?_) <;>
    simp [existsFamCard, FamImpl.kroneckerMapEqTrace, ArithmeticProofFramework.tensorKroneckerProduct, Fin.prod_univ_succ, Fin.consEquiv, Fin.tail]

theorem pow (T : FamImpl B Z W V X) (y : V → P) (n : ℕ) : ψ.val (T.finrankEqSubmodule n) y = n * ψ.val T y := by
  by_cases hT : T = 0
  · subst hT
    rcases n with _ | n
    · exact (sumIdentity_149 ψ (fun _ => (0 : FamImpl B Z W V X)) Fin.elim0 y).trans (by simp)
    · have : (0 : FamImpl B Z W V X).finrankEqSubmodule (n + 1) = 0 := by
        funext z w x
        simp [FamImpl.finrankEqSubmodule, Fin.prod_univ_succ]
      simp [this, ψ.zero]
  · rw [show T.finrankEqSubmodule n = existsFamCard fun _ => T from rfl, sumIdentity_149 ψ _ fun _ => hT]
    simp

theorem existsLimSig {ι : Type} (hG : 0 < G) (𝒰 : Ultrafilter ι) (Ψ : ι → FamNodeData P B G) :
    ∃ ψ : FamNodeData P B G,
    ∀ {Z W V : Type} {X : V → Type} [Fintype Z] [Fintype W] [Fintype V] [DecidableEq V]
    [∀ v, Fintype (X v)] (T : FamImpl B Z W V X)
      (y : V → P), Tendsto (fun i => (Ψ i).val T y) 𝒰 (𝓝 (ψ.val T y)) := by
  have key : ∀ {Z W V : Type} {X : V → Type} [Fintype Z] [Fintype W] [Fintype V] [DecidableEq V]
      [∀ v, Fintype (X v)] (T : FamImpl B Z W V X) (y : V → P),
      Tendsto (fun i => (Ψ i).val T y) 𝒰 (𝓝 (limUnder 𝒰 fun i => (Ψ i).val T y)) := fun T y => by
    obtain ⟨L, -, hL⟩ := isCompact_Icc.ultrafilter_le_nhds' (𝒰.map fun i => (Ψ i).val T y)
      (Ultrafilter.mem_map.2 (Filter.univ_mem' fun i => ⟨valueNonneg_3 (Ψ i) T y, valuationLeMul_2 (Ψ i) hG T y⟩))
    exact tendsto_nhds_limUnder ⟨L, by rwa [Ultrafilter.coe_map] at hL⟩
  refine ⟨⟨fun T y => limUnder 𝒰 fun i => (Ψ i).val T y, fun y => ?_, fun y hr h0 => ?_,
    fun y hr h0 => ?_, fun y hS hT => ?_, fun h T y hT => ?_, fun T y hy => ?_,
    fun y hS hT h0 => ?_⟩, key⟩
  · exact tendsto_nhds_unique (key 0 y) (tendsto_const_nhds.congr fun i => ((Ψ i).zero y).symm)
  · exact le_of_tendsto_of_tendsto' (key _ y) (key _ y) fun i => (Ψ i).res y hr h0
  · exact le_of_tendsto_of_tendsto' (key _ y) (key _ y) fun i => (Ψ i).step y hr h0
  · exact tendsto_nhds_unique (key _ y)
      (((key _ y).add (key _ y)).congr fun i => ((Ψ i).mul y hS hT).symm)
  · exact tendsto_nhds_unique (key _ y)
      ((key _ (y ∘ h)).congr fun i => ((Ψ i).push h y hT).symm)
  · exact tendsto_nhds_unique (key _ y)
      (tendsto_const_nhds.congr fun i => ((Ψ i).rulesCondition T y hy).symm)
  · exact le_of_tendsto_of_tendsto' ((key _ y).div_const G).rexp
      (((key _ y).div_const G).rexp.add ((key _ y).div_const G).rexp)
      fun i => (Ψ i).add y hS hT h0

end ArithmeticProofFramework.FlatRealization.TensorFamilyValuation
