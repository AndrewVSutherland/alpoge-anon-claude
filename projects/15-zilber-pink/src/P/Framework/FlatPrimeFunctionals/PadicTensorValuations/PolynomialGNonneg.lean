module

public import P.Framework.FlatPrimeFunctionals.PadicTensorValuations.GNonnegSSup
import P.Framework.FlatPrimeFunctionals.PadicTensorValuations.IteApplyRes

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace ArithmeticProofFramework.FlatRealization
variable {V P : Type} {X Y : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v,
    Fintype (Y v)]

set_option linter.unusedSectionVars false

section polynomialGNonneg
variable (F : TensorValuation P) (y : V → P)

theorem polynomialInProof_71 {M : Type} [Fintype M] [DecidableEq M] [Nonempty M] {T : (∀ v, X v) → ℚ} (S :
    Finset V)
    (h0 : T ≠ 0) : F.val (labelledTensor (tensorKroneckerProduct T (equalityTensor (A := M) S)) y) =
      F.val (labelledTensor T y) + (F.g fun v : S => y v) * Real.log (Fintype.card M) := by
  rw [F.mul _ _ _ h0 (neIffArbitrary _), F.logCard_2]

def polynomialGNonneg : GNonnegMonoGNonnegData V where
  val T := F.val (labelledTensor T y)
  G := F.g y
  g S := F.g fun v : S => y v
  g_nonneg _ := F.valueNonneg_17 _
  subalgebraBound_2 _ := F.isEmptyOrNonemptyZeroDivLe (by rintro _ ⟨v, rfl⟩; exact ⟨v, rfl⟩)
  mono h h0 := F.mono _ _ y h.finrankBound h0
  leAntisymmKerEq hS hT := (F.mul _ _ y hS hT).le
  pow n _ := F.pow _ y n
  sum_le T _ h h0 := F.infinitePlaceLeLogHeight T y h h0
  valueNonnegPolynomialLe h _ := F.valueNonnegPolynomialLe h y
  unit := polynomialInProof_71 F y

@[simp] theorem polynomialGNonnegEqPolynomial (T : (∀ v, X v) → ℚ) : (polynomialGNonneg F y).val T = F.val (labelledTensor T y) := rfl
@[simp] theorem polynomialGNonnegIdentity : (polynomialGNonneg F y).G = F.g y := rfl
@[simp] theorem polynomialGNonnegIdentity_3 (S : Finset V) : (polynomialGNonneg F y).g S = F.g fun v : S => y v := rfl
end polynomialGNonneg

namespace GNonnegMonoGNonnegData
variable (φ : GNonnegMonoGNonnegData V) {Λ : V → Type} [∀ v, Fintype (Λ v)]

theorem addLeSSup (c : ∀ v, X v → Λ v) (β : ∀ v, Λ v → ℝ) (T : (∀ v, X v) → ℚ) (n : ℕ) (τ : ∀ v,
    Λ v → ℕ)
    (h : zMemRange c T n τ ≠ 0) :
    φ.val (zMemRange c T n τ) + gNonneg β τ ≤ n * φ.sSupInProof_2 T fun v a => β v (c v a) :=
  φ.addLeMul_5 (PolynomialCondition.zMemRange c β (PolynomialCondition.reflImpl _ _)) h

theorem sSupIdentity_2 {T : (∀ v, X v) → ℚ} (h0 : T ≠ 0) : φ.sSupInProof_2 T 0 = φ.val T := by
  refine le_antisymm (φ.sBound_5 h0 fun n τ hp => by simpa [gNonneg] using φ.mulBoundInProof_107 hp) ?_
  simpa using φ.addLeMul_3 (n := 1) (w := 0) (wt := 0) (fun v a _ => a) (fun _ _ => True)
    (fun x _ => by simp [tensorPower]) (fun x h => absurd (fun _ => trivial) h) (fun _ _ => by simp) h0

theorem sSupBound_3 {T : (∀ v, X v) → ℚ} (h0 : T ≠ 0) {wt maxAbsoluteValue : ∀ v, X v → ℝ} {c : ℝ}
    (h : ∀ x, T x ≠ 0 → ∑ v, wt v (x v) ≤ ∑ v, maxAbsoluteValue v (x v) + c) : φ.sSupInProof_2 T wt ≤ φ.sSupInProof_2 T maxAbsoluteValue + c :=
        by
  refine φ.sBound_5 h0 fun n τ hp => ?_
  obtain ⟨z, hz⟩ := Function.ne_iff.1 hp
  have ht := finProdFinEquivEq hz
  have hT : ∀ i, T (fun v => z v i) ≠ 0 := fun i =>
    prod_ne_zero_iff.1 (valueNeZero_54 hz) i (mem_univ _)
  have e1 : gNonneg wt τ = ∑ v, ∑ i, wt v (z v i) := sumIdentity_38 wt ht
  have e2 : gNonneg maxAbsoluteValue τ = ∑ v, ∑ i, maxAbsoluteValue v (z v i) := sumIdentity_38 maxAbsoluteValue ht
  have := φ.addLeSSup (fun _ a => a) maxAbsoluteValue T n τ hp
  have key : ∑ v, ∑ i, wt v (z v i) ≤ ∑ v, ∑ i, maxAbsoluteValue v (z v i) + n * c :=
    calc _ = ∑ i, ∑ v, wt v (z v i) := sum_comm
      _ ≤ ∑ i : Fin n, (∑ v, maxAbsoluteValue v (z v i) + c) := sum_le_sum fun i _ => h _ (hT i)
      _ = _ := by rw [sum_add_distrib, sum_comm]; simp
  rw [mul_add]; linarith

private theorem sSupBound_17 {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} {ws : ∀ v, X v → ℝ} {wt : ∀
    v, Y v → ℝ}
    (h : PolynomialCondition S (fun x => ∑ v, ws v (x v)) T fun z => ∑ v, wt v (z v)) (h0 : S ≠ 0) : φ.sSupInProof_2 S ws ≤
        φ.sSupInProof_2 T wt := by
  refine φ.sBound_5 h0 fun n τ hp => ?_
  obtain ⟨A, e, hl, hw⟩ := h.finrankEqSubmodule n
  have h' : PolynomialCondition (tensorPower n S) (fun z => ∑ v, ∑ i, ws v (z v i)) (tensorPower n T) fun z => ∑ v, ∑ i, wt v (z v i)
      :=
    ⟨A, e, hl, fun x z hz hA => (sum_comm.trans_le (hw x z hz hA)).trans_eq sum_comm⟩
  exact φ.addLeMul_5 (PolynomialCondition.zMemRange (fun _ a => a) ws h') hp

theorem sSupBound {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (A : ∀ v, X v → Y v → ℤ)
    (h : ∀ x, S x = applyTensorMaps (fun v a b => (A v a b : ℚ)) T x) (h0 : S ≠ 0)
    {ws : ∀ v, X v → ℝ} {wt : ∀ v, Y v → ℝ}
    (hw : ∀ (x : ∀ v, X v) (z : ∀ v, Y v), T z ≠ 0 → (∀ v, A v (x v) (z v) ≠ 0) → ∑ v, ws v (x v) ≤
        ∑ v, wt v (z v)) :
    φ.sSupInProof_2 S ws ≤ φ.sSupInProof_2 T wt :=
  φ.sSupBound_17 (PolynomialCondition.logIdentity_26 A h hw) h0

theorem sSupBound_4 {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} {A : ∀ v, X v → Y v → Polynomial ℤ} {e
    : ℕ}
    (h : CastRingHomCondition A e S T) (h0 : S ≠ 0) {ws : ∀ v, X v → ℝ} {wt : ∀ v, Y v → ℝ}
    (hw : ∀ (x : ∀ v, X v) (z : ∀ v, Y v), T z ≠ 0 → (∀ v, A v (x v) (z v) ≠ 0) → ∑ v, ws v (x v) ≤
        ∑ v, wt v (z v)) :
    φ.sSupInProof_2 S ws ≤ φ.sSupInProof_2 T wt :=
  φ.sSupBound_17 ⟨A, e, h, hw⟩ h0

theorem sSupBound_2 {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (f : ∀ v, X v → Y v) (h : ∀ x, S x = T
    fun v => f v (x v))
    (h0 : S ≠ 0) {ws : ∀ v, X v → ℝ} {wt : ∀ v, Y v → ℝ} (hw : ∀ v a, ws v a ≤ wt v (f v a)) :
    φ.sSupInProof_2 S ws ≤ φ.sSupInProof_2 T wt :=
  φ.sSupBound_17 ((PolynomialCondition.reflImpl T _).comapSubmodule f (fun _ _ => True) (fun x _ => h x) (fun _ hx => absurd
      (fun _ => trivial) hx)
    fun x _ => sum_le_sum fun v _ => hw v (x v)) h0

theorem sSupBound_12 {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (hS : S ≠ 0) (hT : T ≠ 0) (ws : ∀ v, X
    v → ℝ)
    (wt : ∀ v, Y v → ℝ) : φ.sSupInProof_2 (tensorKroneckerProduct S T) (fun v a => ws v a.1 + wt v a.2) ≤ φ.sSupInProof_2 S ws + φ.sSupInProof_2 T
        wt := by
  refine φ.sBound_5 (valueNeZero_9 hS hT) fun n σ hp => ?_
  obtain ⟨z, hz⟩ := Function.ne_iff.1 hp
  have hσ := finProdFinEquivEq hz
  set τ := fun v => logLeFinrank Prod.fst (z v)
  set τ' := fun v => logLeFinrank Prod.snd (z v)
  have heq : ∀ x : ∀ v, Fin n → X v × Y v, (∀ v, logLeFinrank (fun a => a) (x v) = σ v) →
      zMemRange (fun _ a => a) (tensorKroneckerProduct S T) n σ x =
        zMemRange (fun _ a => a) S n τ (fun v i => (x v i).1) * zMemRange (fun _ a => a) T n τ' (fun v i => (x
            v i).2) := by
    intro x hx
    have h1 : ∀ v, logLeFinrank (fun a => a) (fun i => (x v i).1) = τ v := fun v =>
      keySumIdentityEq Prod.fst ((hx v).trans (hσ v).symm)
    have h2 : ∀ v, logLeFinrank (fun a => a) (fun i => (x v i).2) = τ' v := fun v =>
      keySumIdentityEq Prod.snd ((hx v).trans (hσ v).symm)
    rw [iteEqLeftEq _ _ hx, iteEqLeftEq _ _ h1, iteEqLeftEq _ _ h2]
    simp only [tensorPower, tensorKroneckerProduct, prod_mul_distrib]
  have hR : MaxCondition (zMemRange (fun _ a => a) (tensorKroneckerProduct S T) n σ)
      (tensorKroneckerProduct (zMemRange (fun _ a => a) S n τ) (zMemRange (fun _ a => a) T n τ')) :=
    notForallProdEqZero (fun v a => (fun i => (a i).1, fun i => (a i).2)) (fun v a => logLeFinrank (fun a => a) a =
        σ v)
      heq fun x hx => valueEqZero_70 _ _ hx
  have hS' : zMemRange (fun _ a => a) S n τ ≠ 0 := fun h => hz (by rw [heq z hσ, h]; simp)
  have hT' : zMemRange (fun _ a => a) T n τ' ≠ 0 := fun h => hz (by rw [heq z hσ, h]; simp)
  have t1 : gNonneg ws τ = ∑ v, ∑ i, ws v (z v i).1 := sumIdentity_38 (c := fun _ a => a) (z := fun v i =>
      (z v i).1) ws
    fun v => rfl
  have t2 : gNonneg wt τ' = ∑ v, ∑ i, wt v (z v i).2 := sumIdentity_38 (c := fun _ a => a) (z := fun v i
      => (z v i).2) wt
    fun v => rfl
  have mapDomainEqDegree : gNonneg (fun v a => ws v a.1 + wt v a.2) σ = gNonneg ws τ + gNonneg wt τ' := by
    rw [sumIdentity_38 _ hσ, t1, t2]; simp [sum_add_distrib]
  rw [mapDomainEqDegree, mul_add]
  linarith [φ.mono hR hp, φ.leAntisymmKerEq hS' hT', φ.addLeSSup (fun _ a => a) ws S n τ hS',
    φ.addLeSSup (fun _ a => a) wt T n τ' hT']

private theorem sSupBound_15 {M : Type} (T : M → (∀ v, X v) → ℚ) (wt : ∀ v, X v → ℝ) {n : ℕ} (u :
    Fin n → M)
    (hu : ∀ i, T (u i) ≠ 0) : φ.sSupInProof_2 (integralInProof fun i => T (u i)) (fun v a => ∑ i, wt v (a i)) ≤
      ∑ i, φ.sSupInProof_2 (T (u i)) wt := by
  induction n with
  | zero =>
    have e1 : (integralInProof fun i : Fin 0 => T (u i)) = tensorPower 0 (0 : (∀ v, X v) → ℚ) := by funext z; simp
        [integralInProof, tensorPower]
    have e2 : (fun v (a : Fin 0 → X v) => ∑ i, wt v (a i)) = 0 := by funext v a; simp
    rw [e2, φ.sSupIdentity_2 (integralNeZero hu), e1, φ.valueEqZero_222]; simp
  | succ n ih =>
    have h1 : φ.sSupInProof_2 (integralInProof fun i => T (u i)) (fun v a => ∑ i, wt v (a i)) ≤
        φ.sSupInProof_2 (tensorKroneckerProduct (T (u 0)) (integralInProof fun i : Fin n => T (u i.succ))) (fun v a => wt v a.1 + ∑ i, wt v
            (a.2 i)) :=
      φ.sSupBound_2 (fun v a => (a 0, fun i => a i.succ)) (fun x => by simp only [integralInProof, tensorKroneckerProduct,
          Fin.prod_univ_succ])
        (integralNeZero hu) fun v a => (Fin.sum_univ_succ _).le
    have h2 := φ.sSupBound_12 (hu 0) (integralNeZero fun i : Fin n => hu i.succ) wt fun v a => ∑ i, wt v
        (a i)
    have h3 := ih (fun i : Fin n => u i.succ) fun i : Fin n => hu i.succ
    rw [Fin.sum_univ_succ]; linarith

theorem sSupIdentity_3 {T : (∀ v, X v) → ℚ} (h0 : T ≠ 0) (wt : ∀ v, X v → ℝ) (n : ℕ) :
    φ.sSupInProof_2 (tensorPower n T) (fun v a => ∑ i, wt v (a i)) = n * φ.sSupInProof_2 T wt := by
  refine le_antisymm ?_ ?_
  · rw [integralIdentity_4]; exact (φ.sSupBound_15 (fun _ : Unit => T) wt (fun _ => ()) fun _ =>
      h0).trans_eq (by simp)
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have : (fun v (a : Fin 0 → X v) => ∑ i, wt v (a i)) = 0 := by funext v a; simp
    rw [this, φ.sSupIdentity_2 (valueNeZero_8 h0 0), φ.valueEqZero_222]; simp
  rw [← le_div_iff₀' (by exact_mod_cast hn : (0 : ℝ) < n)]
  refine φ.sBound_5 h0 fun m τ hp => ?_
  have := φ.addLeMul_3 (n := m) (T := tensorPower n T) (wt := fun v a => ∑ i, wt v (a i)) (w := n *
      gNonneg wt τ)
    (R := tensorPower n (zMemRange (fun _ a => a) T m τ)) (fun v a j i => a i j) (fun v a => ∀ i, logLeFinrank (fun x => x)
        (a i) = τ v)
    (fun x hx => ?_) (fun x hx => ?_) (fun x hx => ?_) (valueNeZero_8 hp n)
  · rw [φ.pow n hp] at this
    rw [mul_div_assoc', le_div_iff₀ (by exact_mod_cast hn)]; linarith
  · simp only [tensorPower, iteEqLeftEq _ _ (fun v => hx v _)]; exact prod_comm
  · push Not at hx; obtain ⟨v, i, hi⟩ := hx
    exact prod_eq_zero (mem_univ i) (valueEqZero_70 _ _ fun h => hi (h v))
  · have e : ∀ i, gNonneg wt τ = ∑ v, ∑ j, wt v (x v i j) := fun i =>
      sumIdentity_38 (c := fun _ a => a) (z := fun v => x v i) wt fun v => hx v i
    refine le_of_eq ?_
    calc (n : ℝ) * gNonneg wt τ = ∑ i : Fin n, ∑ v, ∑ j, wt v (x v i j) := by simp [← e]
      _ = _ := sum_comm.trans (sum_congr rfl fun v _ => sum_comm)

theorem sSupBound_7 (ψ : GNonnegMonoGNonnegData V) {T : (∀ v, X v) → ℚ} (h0 : T ≠ 0) (wt : ∀ v, X v → ℝ)
    (h : ∀ n τ, zMemRange (fun _ a => a) T n τ ≠ 0 →
      φ.val (zMemRange (fun _ a => a) T n τ) ≤ ψ.val (zMemRange (fun _ a => a) T n τ)) :
    φ.sSupInProof_2 T wt ≤ ψ.sSupInProof_2 T wt :=
  φ.sBound_5 h0 fun n τ hp => by linarith [h n τ hp, ψ.addLeSSup (fun _ a => a) wt T n τ hp]

private theorem addLeSSup_3 {M : Type} [Fintype M] (T : M → (∀ v, X v) → ℚ) (wt : ∀ v, X v → ℝ) (n
    : ℕ)
    (τ : ∀ v, X v → ℕ) : ∃ W : (Fin n → M) → (∀ v, Fin n → X v) → ℚ,
      zMemRange (fun _ a => a) (∑ m, T m) n τ = ∑ u, W u ∧
      ∀ u, W u ≠ 0 → (∀ i, T (u i) ≠ 0) ∧ φ.val (W u) + gNonneg wt τ ≤ ∑ i, φ.sSupInProof_2 (T (u i)) wt := by
  classical
  refine ⟨fun u z => if ∀ v, logLeFinrank (fun a => a) (z v) = τ v then integralInProof (fun i => T (u i)) z else 0, ?_,
      fun u hu => ?_⟩
  · funext z
    by_cases hz : ∀ v, logLeFinrank (fun a => a) (z v) = τ v
    · simp [iteEqLeftEq _ _ hz, Finset.sum_apply, hz, tensorPower, integralInProof, Fintype.prod_sum]
    · simp only [valueEqZero_70 _ _ hz, Finset.sum_apply, hz, ↓reduceIte, sum_const_zero]
  obtain ⟨z, hz⟩ := Function.ne_iff.1 hu
  have hz' : ∀ v, logLeFinrank (fun a => a) (z v) = τ v := by by_contra h; exact hz (by simp only [h,
      ↓reduceIte, Pi.zero_apply])
  have hT : ∀ i, T (u i) ≠ 0 := fun i h => hz (by
    simp only [hz', implies_true, ↓reduceIte, integralInProof]; exact prod_eq_zero (mem_univ i) (congrFun h _))
  refine ⟨hT, le_trans ?_ (φ.sSupBound_15 T wt u hT)⟩
  simpa using φ.addLeMul_3 (n := 1) (T := integralInProof fun i => T (u i)) (wt := fun v a => ∑ i, wt v
      (a i))
    (fun v a _ => a) (fun v a => logLeFinrank (fun a => a) a = τ v) (fun x hx => by simp [tensorPower, hx])
    (fun x hx => by simp only [hx, ↓reduceIte]) (fun x hx => by rw [sumIdentity_38 wt hx]; simp) hu

theorem sSupLeLog_2 {M : Type} [Fintype M] (T : M → (∀ v, X v) → ℚ) (wt : ∀ v, X v → ℝ) {s : ℝ}
    (h : ∀ m, T m ≠ 0 → φ.sSupInProof_2 (T m) wt ≤ s) (hs : ∑ m, T m ≠ 0) :
    φ.sSupInProof_2 (∑ m, T m) wt ≤ s + φ.G * Real.log (Fintype.card M) := by
  refine φ.sBound_5 hs fun n τ hp => ?_
  obtain ⟨W, hW, hb⟩ := φ.addLeSSup_3 T wt n τ
  rw [hW] at hp ⊢
  have := φ.sum_le W (s := n * s - gNonneg wt τ) (fun u hu => by
    obtain ⟨hT, hle⟩ := hb u hu
    have : ∑ i, φ.sSupInProof_2 (T (u i)) wt ≤ ∑ _i : Fin n, s := sum_le_sum fun i _ => h _ (hT i)
    simp at this; linarith) hp
  simp only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Real.log_pow] at this
  nlinarith

private theorem sumLeLog_8 {U K : Type} [Fintype U] [Fintype K] (W : U → (∀ v, X v) → ℚ) (cl : U
    → K)
    {s : U → ℝ} {w G : ℝ} (hG : φ.G ≤ G) (h0 : 0 < G) (hs : ∀ u u', cl u = cl u' → s u = s u')
    (h : ∀ u, W u ≠ 0 → φ.val (W u) + w ≤ s u) (hW : ∑ u, W u ≠ 0) :
    φ.val (∑ u, W u) + w ≤ G * Real.log (∑ u, Real.exp (s u / G)) + φ.G * Real.log (Fintype.card K)
        := by
  classical
  rw [← Fintype.sum_fiberwise cl W] at hW ⊢
  have := φ.sum_le (fun k => ∑ u : {u // cl u = k}, W u) (s := G * Real.log (∑ u, Real.exp (s u /
      G)) - w)
    (fun k hk => ?_) hW
  · linarith
  obtain ⟨⟨u₀, minimalPeriodInProof⟩, -, hPolynomialGtAlgebraMap⟩ := exists_ne_zero_of_sum_ne_zero hk
  have hinImpl := φ.sum_le (fun u : {u // cl u = k} => W u) (s := s u₀ - w) (fun u hu => by
    have := h u hu; rw [hs u u₀ (u.2.trans minimalPeriodInProof.symm)] at this; linarith) hk
  have hc : (1 : ℝ) ≤ Fintype.card {u // cl u = k} := Nat.one_le_cast.2 (Fintype.card_pos_iff.2
      ⟨⟨u₀, minimalPeriodInProof⟩⟩)
  have e1 : (Fintype.card {u // cl u = k} : ℝ) * Real.exp (s u₀ / G) ≤ ∑ u, Real.exp (s u / G) :=
    calc _ = ∑ u ∈ univ.filter (cl · = k), Real.exp (s u / G) := by
          rw [Fintype.card_subtype, ← nsmul_eq_mul, ← sum_const]
          exact sum_congr rfl fun u hu => by rw [hs u u₀ ((mem_filter.1 hu).2.trans minimalPeriodInProof.symm)]
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => (Real.exp_pos _).le
  have e2 := Real.log_le_log (by positivity) e1
  rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp] at e2
  have e3Impl := mul_le_mul_of_nonneg_left e2 h0.le
  rw [mul_add, mul_div_cancel₀ _ h0.ne'] at e3Impl
  have e4 := mul_le_mul_of_nonneg_right hG (Real.log_nonneg hc)
  linarith

private theorem sSupLeLog {M : Type} [Fintype M] (T : M → (∀ v, X v) → ℚ) (wt : ∀ v, X v → ℝ)
    {G : ℝ}
    (hG : φ.G ≤ G) (h0 : 0 < G) (hs : ∑ m, T m ≠ 0) :
    φ.sSupInProof_2 (∑ m, T m) wt ≤ G * Real.log (∑ m, Real.exp (φ.sSupInProof_2 (T m) wt / G)) := by
  classical
  refine LogCondition_17.sBound_5 (C := G * Fintype.card M) (fun n τ hp => ?_) hs
  obtain ⟨W, hW, hb⟩ := φ.addLeSSup_3 T wt n τ
  rw [hW] at hp ⊢
  have := φ.sumLeLog_8 W (fun u m => (⟨logLeFinrank (fun a => a) u m, addStrictBound_3 _ _ _⟩ : Fin (n + 1))) hG h0
    (s := fun u => ∑ i, φ.sSupInProof_2 (T (u i)) wt) (w := gNonneg wt τ) (fun u u' he => ?_) (fun u hu => (hb
        u hu).2) hp
  · have e : ∑ u : Fin n → M, Real.exp ((∑ i, φ.sSupInProof_2 (T (u i)) wt) / G) =
        (∑ m, Real.exp (φ.sSupInProof_2 (T m) wt / G)) ^ n := by
      rw [Fintype.sum_pow]; simp [sum_div, Real.exp_sum]
    rw [e, Real.log_pow, Fintype.card_fun, Fintype.card_fin] at this
    push_cast at this
    rw [Real.log_pow] at this
    have := mul_le_mul_of_nonneg_right hG
      (mul_nonneg (Nat.cast_nonneg (Fintype.card M)) (Real.log_nonneg (le_add_of_nonneg_left
          n.cast_nonneg)))
    linarith
  · have hc : logLeFinrank (fun a => a) u = logLeFinrank (fun a => a) u' := funext fun m => congrArg Fin.val (congrFun
      he m)
    exact (sumIdentity_28 (fun a => a) u fun m => φ.sSupInProof_2 (T m) wt).trans
      (by rw [hc]; exact (sumIdentity_28 (fun a => a) u' fun m => φ.sSupInProof_2 (T m) wt).symm)

theorem expDistinct {M : Type} [Fintype M] (T : M → (∀ v, X v) → ℚ) (wt : ∀ v, X v → ℝ) {G : ℝ} (hG
    : φ.G ≤ G)
    (h0 : 0 < G) (hs : ∑ m, T m ≠ 0) :
    Real.exp (φ.sSupInProof_2 (∑ m, T m) wt / G) ≤
      open Classical in ∑ m with T m ≠ 0, Real.exp (φ.sSupInProof_2 (T m) wt / G) := by
  classical
  have e : ∑ m, T m = ∑ m : {m // T m ≠ 0}, T m :=
    (sum_filter_ne_zero _).symm.trans (sum_subtype _ (p := fun m => T m ≠ 0) (fun _ => by simp) _)
  have := φ.sSupLeLog (fun m : {m // T m ≠ 0} => T m) wt hG h0 (e ▸ hs)
  rw [← e] at this
  obtain ⟨m, -, hm⟩ := exists_ne_zero_of_sum_ne_zero hs
  have hpos : 0 < ∑ m : {m // T m ≠ 0}, Real.exp (φ.sSupInProof_2 (T m) wt / G) :=
    sum_pos (fun _ _ => Real.exp_pos _) ⟨⟨m, hm⟩, mem_univ _⟩
  calc _ ≤ ∑ m : {m // T m ≠ 0}, Real.exp (φ.sSupInProof_2 (T m) wt / G) := by
        rw [← Real.le_log_iff_exp_le hpos, div_le_iff₀' h0]; exact this
    _ = _ := by convert (sum_subtype (univ.filter fun m => T m ≠ 0) (p := fun m => T m ≠ 0) (fun _
        => by simp) _).symm; rfl

theorem coeffDistinct (c : ∀ v, X v → Λ v) (β : ∀ v, Λ v → ℝ) {T : (∀ v, X v) → ℚ} (h0 : T ≠ 0) (n : ℕ)
    :
    ∃ τ, zMemRange c T n τ ≠ 0 ∧ n * (φ.sSupInProof_2 T fun v a => β v (c v a)) ≤ φ.val (zMemRange c T n τ) + gNonneg β
        τ +
      φ.G * ((∑ v, (Fintype.card (Λ v) : ℝ)) * Real.log (n + 1)) := by
  classical
  have hs : ∑ τ : ∀ v, Λ v → Fin (n + 1), zMemRange c T n (fun v l => τ v l) ≠ 0 := by
    rw [logEqNegMulLog]; exact valueNeZero_8 h0 n
  obtain ⟨τ, hτ, hmax⟩ := exists_max_image (univ.filter fun τ : ∀ v, Λ v → Fin (n + 1) =>
    zMemRange c T n (fun v l => τ v l) ≠ 0) (fun τ => φ.val (zMemRange c T n (fun v l => τ v l)) + gNonneg β
        (fun v l => τ v l))
    (by obtain ⟨τ, -, h⟩ := exists_ne_zero_of_sum_ne_zero hs; exact ⟨τ, by simpa⟩)
  refine ⟨fun v l => τ v l, (mem_filter.1 hτ).2, ?_⟩
  have hB := φ.sSupLeLog_2 (s := φ.val (zMemRange c T n fun v l => τ v l) + gNonneg β fun v l => τ v l) _
    (fun v a => ∑ i, β v (c v (a i))) (fun τ' hτ' => ?_) hs
  · rw [logEqNegMulLog, addEqCard, φ.sSupIdentity_3 h0 (fun v a => β v (c v a))] at hB
    linarith
  refine (φ.sSupBound_3 hτ' (maxAbsoluteValue := 0) (c := gNonneg β fun v l => τ' v l) fun x hx => ?_).trans
      ?_
  · simp [sumIdentity_38 β (finProdFinEquivEq hx)]
  · rw [φ.sSupIdentity_2 hτ']; exact hmax τ' (mem_filter.2 ⟨mem_univ _, hτ'⟩)

end GNonnegMonoGNonnegData
end ArithmeticProofFramework.FlatRealization
