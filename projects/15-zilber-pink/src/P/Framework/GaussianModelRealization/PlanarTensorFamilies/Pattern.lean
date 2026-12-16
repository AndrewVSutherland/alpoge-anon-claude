module

public import P.Framework.GaussianModelRealization.PlanarTensorFamilies.ProdOrderEmb
public import P.Framework.GaussianModelRealization.PlanarTensorFamilies.FamBox

@[expose] public section

open Finset
noncomputable section
namespace ArithmeticProofFramework.FlatRealization.IteNeRightIffFlatTheory
open kroneckerMapTraceEnd
open Flat (Vleft)
variable (F : Flat) (a : kroneckerMapTraceEnd) {M : Type} (v₀ : a.V) (c : a.X v₀ → M)

open Classical in
theorem iteNeRightIffNe {a : kroneckerMapTraceEnd} {v₀ : a.V} {c : a.X v₀ → M} {n : ℕ} {k : M → ℕ}
    {z : ∀ v, Fin n → a.X v} (hz : (lab a v₀ c n k).T z ≠ 0) : logLeFinrank c (z v₀) = k ∧ tensorPower n a.T z ≠ 0 :=
        by
  dsimp only [lab] at hz
  split_ifs at hz with h
  exacts [⟨h, hz⟩, absurd rfl hz]

theorem labLeZMod (ha : a.T ≠ 0) {n : ℕ} {k : M → ℕ} (h : (lab a v₀ c n k).T ≠ 0) :
    (lab a v₀ c n k).zMod_7 F ≤ n * a.zMod_7 F :=
  (MatrixTranslateIsSymmPhaseCases.zModBound F (MatrixTranslateIsSymmPhaseCases.finiteRangeBddAbove (a := lab a v₀ c n k) (b := pow a n) id (fun _ => rfl)
    (fun v x => ∀ h : v = v₀, logLeFinrank c (h ▸ x) = k) (fun _ x => x) (fun _ hz => ite_eq_left (hz v₀
        rfl))
    (fun _ hz v hvImpl => by subst v; exact (iteNeRightIffNe hz).1) fun _ _ => le_rfl) h).trans (mulIdentity_327 F
        ha n).le

theorem addIdentity_138 (g : a.X v₀ → ℝ) (x : ∀ v, a.X v) : (a.recInProof_3 v₀ g).supportLeUniv x = a.supportLeUniv x + g (x v₀) :=
    by
  show ∑ v, (a.wt v (x v) + if h : v = v₀ then g (h ▸ x v) else 0) + a.finsuppStrictBound = ∑ v, a.wt v (x v) +
      a.finsuppStrictBound + _
  rw [sum_add_distrib, sum_dite_eq', ite_eq_left (mem_univ _)]
  ring

variable [Fintype M]

theorem labIdentity_16 (g : M → ℝ) {n : ℕ} {k : M → ℕ} (h : (lab a v₀ c n k).T ≠ 0) :
    (lab (a.recInProof_3 v₀ fun x => g (c x)) v₀ c n k).zMod_7 F = (lab a v₀ c n k).zMod_7 F + ∑ m, k m * g m := by
  have e (z : ∀ v, Fin n → a.X v) (hz : (lab a v₀ c n k).T z ≠ 0) :
      (lab (a.recInProof_3 v₀ fun x => g (c x)) v₀ c n k).supportLeUniv z = ((lab a v₀ c n k).up (∑ m, k m * g
          m)).supportLeUniv z := by
    rw [show ((lab a v₀ c n k).up _).supportLeUniv z = (pow a n).supportLeUniv z + _ from (add_assoc _ _ _).symm]
    change (pow (a.recInProof_3 v₀ fun x => g (c x)) n).supportLeUniv z = _
    rw [sumIdentity_138]
    refine (sumIdentity_138 (a.recInProof_3 v₀ fun x => g (c x)) n z).trans ?_
    refine (sum_congr rfl fun i _ => addIdentity_138 a v₀ (fun x => g (c x)) fun v => z v i).trans ?_
    rw [sum_add_distrib, sumIdentity_28 c (z v₀) g, (iteNeRightIffNe hz).1]
    simp only [mul_comm]
  have s₁ : (lab (a.recInProof_3 v₀ fun x => g (c x)) v₀ c n k).MatrixTranslateIsSymmPhaseCases ((lab a v₀ c n k).up (∑ m, k m * g
      m)) :=
    MatrixTranslateIsSymmPhaseCases.finiteRangeBddAbove id (fun _ => rfl) (fun _ _ => True) (fun _ x => x) (fun _ _ => rfl) (fun _ _ _ =>
        ⟨⟩)
      fun z hz => (e z hz).le
  have s₂ : ((lab a v₀ c n k).up (∑ m, k m * g m)).MatrixTranslateIsSymmPhaseCases (lab (a.recInProof_3 v₀ fun x => g (c x)) v₀ c n
      k) :=
    MatrixTranslateIsSymmPhaseCases.finiteRangeBddAbove id (fun _ => rfl) (fun _ _ => True) (fun _ x => x) (fun _ _ => rfl) (fun _ _ _ =>
        ⟨⟩)
      fun z hz => (e z hz).ge
  exact le_antisymm ((MatrixTranslateIsSymmPhaseCases.zModBound F s₁ h).trans_eq (add_assoc _ _ _).symm)
    ((add_assoc _ _ _).trans_le (MatrixTranslateIsSymmPhaseCases.zModBound F s₂ h))

variable (Y : M → kroneckerMapTraceEnd)

theorem inlIdentity_14 (z : ∀ v, (a.recInl_2 v₀ c Y).X v) : (a.recInl_2 v₀ c Y).supportLeUniv z =
    a.supportLeUniv (fun v => z (.inl v)) +
      ((Y (c (z (.inl v₀)))).finsuppStrictBound + ∑ p : Σ m, (Y m).V, (z (.inr p)).elim 0 ((Y p.1).wt p.2)) := by
  have e := addIdentity_138 a v₀ (fun x => (Y (c x)).finsuppStrictBound) fun v => z (.inl v)
  refine (congrArg (· + a.finsuppStrictBound) (Fintype.sum_sum_type fun v => (a.recInl_2 v₀ c Y).wt v (z v))).trans ?_
  exact (add_right_comm _ _ _).trans ((congrArg (· + _) e).trans (add_assoc _ _ _))

variable {a v₀ c Y} {n : ℕ} {k : M → ℕ} {z : ∀ v, Fin n → (a.recInl_2 v₀ c Y).X v}

theorem pattern (hz : (lab (a.recInl_2 v₀ c Y) (.inl v₀) c n k).T z ≠ 0) :
    (∀ m, #(ringHomBound (fun i => c (z (.inl v₀) i)) m) = k m) ∧
      ∀ (p : Σ m, (Y m).V) i, z (.inr p) i ≠ none ↔ i ∈ ringHomBound (fun i => c (z (.inl v₀) i)) p.1 := by
  obtain ⟨h1, h2⟩ := iteNeRightIffNe hz
  refine ⟨congrFun h1, fun p i => ?_⟩
  exact (iffIteNeRightIffExistsNeZeroOfSumNe (right_ne_zero_of_mul (prod_ne_zero_iff.1 h2 i (mem_univ _)))
      p).trans
    (iffOrderEmbOfFin (ω := fun i => c (z (.inl v₀) i))).symm

private theorem patternInProof {A n k} {P P' : Finset (Fin n)} {h : #P = k} {h' : #P' = k} {η : _ →
    Option A}
    {ξ} (e : P = P') (hc : OrderEmbOfFinCondition P h η ξ) : OrderEmbOfFinCondition P' h' η ξ := by
  subst e; exact hc

private theorem univIdentity_5 (hz : (lab (a.recInl_2 v₀ c Y) (.inl v₀) c n k).T z ≠ 0) {ω : Fin n → M}
    (hω : ∀ i, c (z (.inl v₀) i) = ω i) {p P} {hP : #P = k p.1} {ξ}
    (hc : OrderEmbOfFinCondition P hP (z (.inr p)) ξ) : P = ringHomBound ω p.1 := by
  ext i
  exact (hc.iffSomeNeNone i).symm.trans (((pattern hz).2 p i).trans (by simp only [iffOrderEmbOfFin, hω]))

variable (h : ∀ m, #(ringHomBound (fun i => c (z (.inl v₀) i)) m) = k m)
  {ξ : ∀ p : Σ m, (Y m).V, Fin (k p.1) → (Y p.1).X p.2}
  (hc : ∀ p, OrderEmbOfFinCondition (ringHomBound (fun i => c (z (.inl v₀) i)) p.1) (h p.1) (z (.inr p)) (ξ p))
include hc

theorem labIdentity_14 : (lab (a.recInl_2 v₀ c Y) (.inl v₀) c n k).T z =
    (lab a v₀ c n k).T (fun v => z (.inl v)) * (productSubmodules fun m => pow (Y m) (k m)).T ξ := by
  have hk : logLeFinrank c (z (.inl v₀)) = k := funext h
  simp only [tensorPower, ite_eq_left hk, kroneckerMapTraceEnd.recInl_2, prod_mul_distrib]
  congr 1
  exact productSubmodulesProdFiberwise Y h hc

theorem labIdentity_23 : (lab (a.recInl_2 v₀ c Y) (.inl v₀) c n k).supportLeUniv z =
    (lab a v₀ c n k).supportLeUniv (fun v => z (.inl v)) + (productSubmodules fun m => pow (Y m) (k m)).supportLeUniv ξ := by
  refine (sumIdentity_138 (a.recInl_2 v₀ c Y) n z).trans ((sum_congr rfl fun i _ => inlIdentity_14 a v₀ c Y
      _).trans ?_)
  exact sum_add_distrib.trans (congrArg₂ (· + ·) (sumIdentity_138 a n _).symm (elimEqProductSubmodules Y h hc))

omit hc
variable (a v₀ c Y n k)

theorem labGt_6 :
    ((lab a v₀ c n k).mul (productSubmodules fun m => pow (Y m) (k m))).MatrixTranslateIsSymmPhaseCases (lab (a.recInl_2 v₀ c Y) (.inl v₀) c n
        k) := by
  refine MatrixTranslateIsSymmPhaseCases.eqvInProof_13 ⟨(a.recInl_2 v₀ c Y).V, (a.recInl_2 v₀ c Y).y, id, id, fun _ => rfl, fun _ => rfl,
    fun s x x' => match s with
      | .inl v => x (.inl v) = x' (.inl v)
      | .inr p => ∃ P h, OrderEmbOfFinCondition P h (x' (.inr p)) (x (.inr p)),
    by rintro (v | p) x₁ x₂ x₁' x₂' h h' <;> dsimp only <;> rw [h _ rfl, h' _ rfl]⟩ ?_ ?_ ?_
  · intro x x' hx' hA
    have hc p : OrderEmbOfFinCondition (ringHomBound (fun i => c (x' (.inl v₀) i)) p.1) ((pattern hx').1 p.1) (x' (.inr p)) (x
        (.inr p)) := by
      obtain ⟨P, hP, hc⟩ := hA (.inr p)
      exact patternInProof (univIdentity_5 hx' (fun _ => rfl) hc) hc
    have e : (fun v => x' (.inl v)) = fun v => x (.inl v) := funext fun v => (hA (.inl v)).symm
    rw [labIdentity_14 _ hc, labIdentity_23 _ hc, e, inlIdentity_4]
    exact ⟨rfl, le_rfl⟩
  · intro x x₁ x₂ h₁ h₂ hA₁ hA₂
    have e₁ : ∀ v, x (.inl v) = x₁ (.inl v) := fun v => hA₁ (.inl v)
    have e₂ : ∀ v, x (.inl v) = x₂ (.inl v) := fun v => hA₂ (.inl v)
    funext v
    rcases v with v | p
    · rw [← e₁, ← e₂]
    · obtain ⟨P₁, hP₁, hc₁⟩ := hA₁ (.inr p)
      obtain ⟨P₂, hP₂, hc₂⟩ := hA₂ (.inr p)
      obtain rfl := univIdentity_5 (ω := fun i => c (x (.inl v₀) i)) h₁ (fun i => by rw [e₁]) hc₁
      obtain rfl := univIdentity_5 (ω := fun i => c (x (.inl v₀) i)) h₂ (fun i => by rw [e₂]) hc₂
      exact hc₁.hcEq_2 hc₂
  · intro x hx
    have hk : ∀ m, #(ringHomBound (fun i => c (x (.inl v₀) i)) m) = k m :=
      congrFun (iteNeRightIffNe (left_ne_zero_of_mul hx)).1
    choose η hη using fun p : Σ m, (Y m).V => existsExtendOrderEmbOfFin (hk p.1) (x (.inr p))
    let x' : ∀ v, Fin n → (a.recInl_2 v₀ c Y).X v := fun s => match s with
      | .inl v => x (.inl v)
      | .inr p => η p
    refine ⟨x', ?_, fun s => ?_⟩
    · rw [labIdentity_14 (z := x') hk hη]; exact hx
    · rcases s with v | p
      exacts [rfl, ⟨_, _, hη p⟩]

open Classical in
def recGt_6 : kroneckerMapTraceEnd := a.recGt v₀ c fun p : Σ m, (Y m).V => (Y p.1).y p.2

variable {a v₀ c Y n k} in
theorem inrEqInl_3 {x : ∀ v, Fin n → (recGt_6 a v₀ c Y).X v}
    (hx : (lab (recGt_6 a v₀ c Y) (.inl v₀) c n k).T x ≠ 0) (p : Σ m, (Y m).V) :
    x (.inr p) = fun i => c (x (.inl v₀) i) := by
  funext i
  by_contra hNeInProof
  exact prod_ne_zero_iff.1 (iteNeRightIffNe hx).2 i (mem_univ _) (ite_eq_right fun h' => hNeInProof (h' p))

variable {a v₀ c Y n k} in
theorem labIdentity_17 {x : ∀ v, Fin n → (recGt_6 a v₀ c Y).X v}
    (hx : ∀ p, x (.inr p) = fun i => c (x (.inl v₀) i)) :
    (lab (recGt_6 a v₀ c Y) (.inl v₀) c n k).T x = (lab a v₀ c n k).T fun v => x (.inl v) := by
  dsimp only [lab]
  congr 1
  exact prod_congr rfl fun i _ => ite_eq_left fun p => congrFun (hx p) i

open Classical in
theorem labIdentity_15 (x : ∀ v, Fin n → (recGt_6 a v₀ c Y).X v) :
    (lab (recGt_6 a v₀ c Y) (.inl v₀) c n k).supportLeUniv x = (lab a v₀ c n k).supportLeUniv fun v => x (.inl v) :=
  (sumIdentity_138 (recGt_6 a v₀ c Y) n x).trans ((sum_congr rfl fun _ _ => inlIdentity_6 a v₀ c _ _).trans
    (sumIdentity_138 a n _).symm)

theorem labGt_7 : (lab (a.recInl_2 v₀ c Y) (.inl v₀) c n k).MatrixTranslateIsSymmPhaseCases
    ((lab (recGt_6 a v₀ c Y) (.inl v₀) c n k).mul (productSubmodules fun m => pow (Y m) (k m))) := by
  refine MatrixTranslateIsSymmPhaseCases.eqvInProof_13 ⟨(a.recInl_2 v₀ c Y).V, (a.recInl_2 v₀ c Y).y, id, Sum.elim id Sum.inr, fun _ =>
      rfl,
    by rintro ((v | p) | p) <;> rfl,
    fun s x x' => match s with
      | .inl v => x (.inl v) = x' (.inl (.inl v))
      | .inr p => ∃ h, OrderEmbOfFinCondition (ringHomBound (x' (.inl (.inr p))) p.1) h (x (.inr p)) (x' (.inr p)),
    by
      rintro (v | p) x₁ x₂ x₁' x₂' h h' <;> dsimp only
      · rw [h _ rfl, h' (.inl (.inl v)) rfl]
      · rw [h _ rfl, h' (.inl (.inr p)) rfl, h' (.inr p) rfl]⟩ ?_ ?_ ?_
  · intro x x' hx' hA
    have e : ∀ v, x (.inl v) = x' (.inl (.inl v)) := fun v => hA (.inl v)
    have hs := inrEqInl_3 (left_ne_zero_of_mul hx')
    have hk : ∀ m, #(ringHomBound (fun i => c (x (.inl v₀) i)) m) = k m :=
      congrFun ((e v₀).symm ▸ (iteNeRightIffNe (left_ne_zero_of_mul hx')).1)
    have hc p : OrderEmbOfFinCondition (ringHomBound (fun i => c (x (.inl v₀) i)) p.1) (hk p.1) (x (.inr p)) (x' (.inr p)) :=
        by
      obtain ⟨h, hc⟩ := hA (.inr p)
      refine patternInProof ?_ hc
      rw [hs p, ← e]
      rfl
    have e' := funext e
    refine ⟨?_, ?_⟩
    · rw [labIdentity_14 hk hc, e']
      exact congrArg (· * _) (labIdentity_17 (x := fun v => x' (.inl v)) hs).symm
    · rw [labIdentity_23 hk hc, inlIdentity_4, e']
      exact (congrArg (· + _) (labIdentity_15 a v₀ c Y n k fun v => x' (.inl v)).symm).le
  · intro x x₁ x₂ h₁ h₂ hA₁ hA₂
    have e₁ : ∀ v, x (.inl v) = x₁ (.inl (.inl v)) := fun v => hA₁ (.inl v)
    have e₂ : ∀ v, x (.inl v) = x₂ (.inl (.inl v)) := fun v => hA₂ (.inl v)
    have s₁ := inrEqInl_3 (left_ne_zero_of_mul h₁)
    have s₂ := inrEqInl_3 (left_ne_zero_of_mul h₂)
    funext v
    rcases v with (v | p) | p
    · rw [← e₁, ← e₂]
    · rw [s₁, s₂, ← e₁, ← e₂]
    · obtain ⟨h₁', hc₁⟩ := hA₁ (.inr p)
      obtain ⟨h₂', hc₂⟩ := hA₂ (.inr p)
      have ePImpl : ringHomBound (x₁ (.inl (.inr p))) p.1 = ringHomBound (x₂ (.inl (.inr p))) p.1 := by
        rw [s₁ p, s₂ p, ← e₁, ← e₂]
      exact (patternInProof ePImpl hc₁).someInjectiveHcEq hc₂
  · intro x hx
    obtain ⟨hk, hpat⟩ := pattern hx
    choose ξ hξ using fun p : Σ m, (Y m).V => existsNeNoneIffExistsOrderEmbOfFin (hk p.1) (hpat p)
    let x' : ∀ v, ((lab (recGt_6 a v₀ c Y) (.inl v₀) c n k).mul (productSubmodules fun m => pow (Y m) (k m))).X v
        :=
      fun s => match s with
        | .inl (.inl v) => x (.inl v)
        | .inl (.inr _) => fun i => c (x (.inl v₀) i)
        | .inr p => ξ p
    refine ⟨x', ?_, fun s => ?_⟩
    · have := labIdentity_14 hk hξ ▸ hx
      exact (congrArg (· * _) (labIdentity_17 (x := fun v => x' (.inl v)) fun _ => rfl)).trans_ne this
    · rcases s with v | p
      exacts [rfl, ⟨hk p.1, hξ p⟩]

private theorem valueNeZero_474 {b : kroneckerMapTraceEnd} (hb : b.T ≠ 0) (m : ℕ) : (pow b m).T ≠ 0 := by
  obtain ⟨x, hx⟩ := Function.ne_iff.1 hb
  exact Function.ne_iff.2 ⟨fun v _ => x v, by simp only [tensorPower, prod_const]; exact pow_ne_zero _ hx⟩

private theorem valueNeZero_457 {b b' : kroneckerMapTraceEnd} (h : (b.mul b').T ≠ 0) : b.T ≠ 0 := fun h0 =>
  h (funext fun x => show b.T _ * _ = 0 by rw [h0]; exact zero_mul _)

variable {a Y} (ha : a.T ≠ 0) (hY : ∀ m, (Y m).T ≠ 0)
include hY

theorem productSubmodulesNeZero_2 : (productSubmodules fun m => pow (Y m) (k m)).T ≠ 0 :=
  productSubmodulesNeZero fun m => valueNeZero_474 (hY m) _

theorem productSubmodulesEqZMod : (productSubmodules fun m => pow (Y m) (k m)).zMod_7 F = ∑ m, k m * (Y m).zMod_7 F :=
  (productSubmodulesEqSum_2 F _ fun m => valueNeZero_474 (hY m) _).trans (sum_congr rfl fun m _ => mulIdentity_327 F (hY m) _)

include ha

theorem valueNeZero_149 : (a.recInl_2 v₀ c Y).T ≠ 0 := by
  obtain ⟨x, hx⟩ := Function.ne_iff.1 ha
  choose y hy using fun m => Function.ne_iff.1 (hY m)
  classical
  refine Function.ne_iff.2 ⟨fun s => match s with
    | .inl v => x v
    | .inr p => if p.1 = c (x v₀) then some (y p.1 p.2) else none, ?_⟩
  exact (congrArg (a.T x * ·) (arithmeticActionIdentity_21 (x := y _) (fun j l hj => ite_eq_right hj)
    fun l => ite_eq_left rfl)).trans_ne (_root_.mul_ne_zero hx (hy _))

theorem zModBound_14 : (a.recInProof_3 v₀ fun x => (Y (c x)).zMod_7 F).zMod_7 F ≤ (a.recInl_2 v₀ c Y).zMod_7 F := by
  refine sBound_14 F (a := a.recInProof_3 v₀ fun x => (Y (c x)).zMod_7 F) ha v₀ c fun n k h => ?_
  replace h : (lab a v₀ c n k).T ≠ 0 := h
  have hm := IteNeRightIffFlatTheory.valueNeZero_20 h (productSubmodulesNeZero_2 k hY)
  have hs := labGt_6 a v₀ c Y n k
  refine (labIdentity_16 F a v₀ c (fun m => (Y m).zMod_7 F) h).trans_le ?_
  rw [← productSubmodulesEqZMod F k hY, ← submatrixIdentity_7 F h (productSubmodulesNeZero_2 k hY)]
  exact (MatrixTranslateIsSymmPhaseCases.zModBound F hs hm).trans
    (labLeZMod F (a.recInl_2 v₀ c Y) (.inl v₀) c (valueNeZero_149 v₀ c ha hY) (MatrixTranslateIsSymmPhaseCases.lamNeZero hs hm))

theorem zModLeRecGt :
    (a.recInl_2 v₀ c Y).zMod_7 F ≤ ((recGt_6 a v₀ c Y).recInProof_3 (.inl v₀) fun x => (Y (c x)).zMod_7 F).zMod_7 F := by
  refine sBound_14 F (valueNeZero_149 v₀ c ha hY) (.inl v₀) c fun n k h => ?_
  have hs := labGt_7 a v₀ c Y n k
  have hl := valueNeZero_457 (MatrixTranslateIsSymmPhaseCases.lamNeZero hs h)
  refine (MatrixTranslateIsSymmPhaseCases.zModBound F hs h).trans ?_
  rw [submatrixIdentity_7 F hl (productSubmodulesNeZero_2 k hY), productSubmodulesEqZMod F k hY, ← labIdentity_16 F (recGt_6 a v₀ c Y)
      (.inl v₀) c (fun m => (Y m).zMod_7 F) hl]
  have ht : (recGt_6 a v₀ c Y).T ≠ 0 := by classical exact MatrixTranslateIsSymmPhaseCases.lamNeZero (inrInlUniv a v₀ c _) ha
  exact labLeZMod F ((recGt_6 a v₀ c Y).recInProof_3 (.inl v₀) fun x => (Y (c x)).zMod_7 F) (.inl v₀) c ht hl

omit ha hY in
theorem recGtInl {Q : Type} [Fintype Q] [DecidableEq Q] (q : Q → EuclideanPlane) (g : a.X v₀ → ℝ) :
    ((a.recGt v₀ c q).recInProof_3 (.inl v₀) g).MatrixTranslateIsSymmPhaseCases ((a.recInProof_3 v₀ g).recGt v₀ c q) :=
  MatrixTranslateIsSymmPhaseCases.finiteRangeBddAbove id (fun _ => rfl) (fun _ _ => True) (fun _ x => x) (fun _ _ => rfl) (fun _ _ _ =>
      trivial)
    fun z _ => ((addIdentity_138 (a.recGt v₀ c q) (.inl v₀) g z).trans ((congrArg (· + _) (inlIdentity_6 a v₀ c
        q z)).trans
      ((addIdentity_138 a v₀ g _).symm.trans (inlIdentity_6 (a.recInProof_3 v₀ g) v₀ c q z).symm))).le

end ArithmeticProofFramework.FlatRealization.IteNeRightIffFlatTheory
