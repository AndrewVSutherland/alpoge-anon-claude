module

public import P.Framework.GaussianModelRealization.PlanarTensorFamilies.CardBound
public import P.Framework.FlatPrimeFunctionals.PadicTensorValuations.IteApplyRes

@[expose] public section

open Finset
noncomputable section
namespace ArithmeticProofFramework.FlatRealization.IteNeRightIffFlatTheory
open kroneckerMapTraceEnd
open Flat (Vleft)
variable (F : Flat) {a b : kroneckerMapTraceEnd}

theorem vleftIdentity {V : Type} [Fintype V] [DecidableEq V] (y : V → EuclideanPlane) : F.g y = Vleft y := by
  rcases isEmpty_or_nonempty V with hV | hV
  · obtain rfl : y = fun _ => 0 := funext hV.elim
    rw [vleftEqZero, TensorValuation.g, F.const _ _ fun u => hV.elim u, zero_div]
  · exact F.vleftIdentity y

theorem subsingletonElimEq (hV : IsEmpty a.V) (ha : a.T ≠ 0) : a.zMod_7 F = a.finsuppStrictBound := by
  have hw : a.wt = 0 := funext hV.elim
  rw [zMod_7, hw, GNonnegMonoGNonnegData.sSupIdentity_2 _ ha]
  simp [polynomialGNonneg, F.const _ _ fun u => hV.elim u]

theorem valueNeZero_20 (ha : a.T ≠ 0) (hb : b.T ≠ 0) : (a.mul b).T ≠ 0 := by
  obtain ⟨x, hx⟩ := Function.ne_iff.1 ha
  obtain ⟨x', hx'⟩ := Function.ne_iff.1 hb
  exact Function.ne_iff.2 ⟨Sum.rec (motive := (a.mul b).X) x x', _root_.mul_ne_zero hx hx'⟩

theorem submatrixIdentity_7 (ha : a.T ≠ 0) (hb : b.T ≠ 0) : (a.mul b).zMod_7 F = a.zMod_7 F + b.zMod_7 F := by
  obtain ⟨x, hx⟩ := Function.ne_iff.1 ha
  obtain ⟨x', hx'⟩ := Function.ne_iff.1 hb
  have e := le_antisymm
    (GNonnegMonoGNonnegData.sSupBound_2 (polynomialGNonneg F.toTensorValuation (a.mul b).y) (T := tensorKroneckerProduct (push Sum.inl a.T) (push Sum.inr b.T))
      (Sum.rec (motive := fun v => (a.mul b).X v → _) (fun v z => (Function.update x v z, x'))
        fun v z => (x, Function.update x' v z))
      (fun z => by
        simp only [tensorKroneckerProduct, push, kroneckerMapTraceEnd.mul]
        congr 1 <;> congr 1 <;> funext v
        exacts [(Function.update_self (β := a.X) v (z (.inl v)) x).symm,
          (Function.update_self (β := b.X) v (z (.inr v)) x').symm])
      (valueNeZero_20 ha hb) (ws := (a.mul b).wt) fun v z => by
        cases v with
        | inl v => simpa [kroneckerMapTraceEnd.mul, filter_eq'] using
            (congrArg (a.wt v) (Function.update_self v z x)).ge
        | inr v => simpa [kroneckerMapTraceEnd.mul, filter_eq'] using
            (congrArg (b.wt v) (Function.update_self v z x')).ge)
    (GNonnegMonoGNonnegData.sSupBound_2 (polynomialGNonneg F.toTensorValuation (a.mul b).y) (T := (a.mul b).T)
      (Sum.rec (motive := fun v => _ → (a.mul b).X v) (fun v p => p.1 v) fun v p => p.2 v)
      (fun _ => rfl) (Function.ne_iff.2 ⟨fun _ => (x, x'), _root_.mul_ne_zero hx hx'⟩)
      (ws := fun (v : a.V ⊕ b.V) p => (∑ u with Sum.inl u = v, a.wt u (p.1 u)) +
        ∑ u with Sum.inr u = v, b.wt u (p.2 u))
      fun v z => by cases v <;> simp [kroneckerMapTraceEnd.mul, filter_eq'])
  have k := sSupIdentity_11 F.toTensorValuation (a.mul b).y (S := push Sum.inl a.T)
    (T := push Sum.inr b.T) (Function.ne_iff.2 ⟨fun (_ : a.V ⊕ b.V) => x, hx⟩)
    (Function.ne_iff.2 ⟨fun (_ : a.V ⊕ b.V) => x', hx'⟩)
    (fun (v : a.V ⊕ b.V) q => ∑ u with Sum.inl u = v, a.wt u (q u))
    fun (v : a.V ⊕ b.V) q => ∑ u with Sum.inr u = v, b.wt u (q u)
  beta_reduce at k
  have := (e.trans k).trans (congrArg₂ (· + ·) (sSupIdentity_4 F.toTensorValuation Sum.inl ha (a.mul b).y a.wt)
    (sSupIdentity_4 F.toTensorValuation Sum.inr hb (a.mul b).y b.wt))
  change _ = (polynomialGNonneg F.toTensorValuation a.y).sSupInProof_2 a.T a.wt + (polynomialGNonneg F.toTensorValuation b.y).sSupInProof_2 b.T b.wt at this
  have h0 : (a.mul b).finsuppStrictBound = a.finsuppStrictBound + b.finsuppStrictBound := rfl
  rw [zMod_7, zMod_7, zMod_7]
  linarith

open Classical in
@[reducible] def productSubmodules {M : Type} [Fintype M] (Y : M → kroneckerMapTraceEnd) : kroneckerMapTraceEnd where
  V := Σ m, (Y m).V
  X p := (Y p.1).X p.2
  T z := ∏ m, (Y m).T fun l => z ⟨m, l⟩
  y p := (Y p.1).y p.2
  wt p := (Y p.1).wt p.2
  finsuppStrictBound := ∑ m, (Y m).finsuppStrictBound

theorem productSubmodulesEqSum {M : Type} [Fintype M] (Y : M → kroneckerMapTraceEnd) (z : ∀ p, (productSubmodules Y).X p) :
    (productSubmodules Y).supportLeUniv z = ∑ m, (Y m).supportLeUniv fun l => z ⟨m, l⟩ := by
  simp [supportLeUniv, Fintype.sum_sigma, sum_add_distrib]

theorem productSubmodulesNeZero {M : Type} [Fintype M] {Y : M → kroneckerMapTraceEnd} (h : ∀ m, (Y m).T ≠ 0) :
    (productSubmodules Y).T ≠ 0 := by
  choose x hx using fun m => Function.ne_iff.1 (h m)
  exact Function.ne_iff.2 ⟨fun p => x p.1 p.2, prod_ne_zero_iff.2 fun m _ => hx m⟩

theorem productSubmodulesGt_4 {M M' : Type} [Fintype M] [Fintype M'] (e : M' ≃ M) (Y : M → kroneckerMapTraceEnd) :
    (productSubmodules Y).MatrixTranslateIsSymmPhaseCases (productSubmodules fun m => Y (e m)) := by
  refine MatrixTranslateIsSymmPhaseCases.finiteRangeBddAbove (fun p => ⟨e p.1, p.2⟩) (fun _ => rfl) (fun _ _ => True) (fun _ x => x)
    (fun z _ => (e.prod_comp fun m => (Y m).T fun l => z ⟨m, l⟩).symm) (fun _ _ _ => trivial)
    fun z _ => ?_
  rw [productSubmodulesEqSum, productSubmodulesEqSum]
  exact (e.sum_comp fun m => (Y m).supportLeUniv fun l => z ⟨m, l⟩).ge

private def productSubmodules_4 {M : Type} [Fintype M] (Y : Option M → kroneckerMapTraceEnd) :
    (productSubmodules Y).V → ((Y none).mul (productSubmodules fun m => Y (some m))).V
  | ⟨none, l⟩ => .inl l
  | ⟨some m, l⟩ => .inr ⟨m, l⟩

private def productSubmodules_5 {M : Type} [Fintype M] (Y : Option M → kroneckerMapTraceEnd) :
    ∀ p, ((Y none).mul (productSubmodules fun m => Y (some m))).X (productSubmodules_4 Y p) → (productSubmodules Y).X p
  | ⟨none, _⟩, x => x
  | ⟨some _, _⟩, x => x

theorem productSubmodulesIdentity_4 {M : Type} [Fintype M] (Y : Option M → kroneckerMapTraceEnd) (h : ∀ m, (Y m).T ≠ 0) :
    (productSubmodules Y).zMod_7 F = ((Y none).mul (productSubmodules fun m => Y (some m))).zMod_7 F := by
  refine le_antisymm (MatrixTranslateIsSymmPhaseCases.zModBound F ?_ (productSubmodulesNeZero h))
    (MatrixTranslateIsSymmPhaseCases.zModBound F ?_ (valueNeZero_20 (h none) (productSubmodulesNeZero fun m => h (some m))))
  · refine MatrixTranslateIsSymmPhaseCases.finiteRangeBddAbove (Sum.elim (fun l => ⟨none, l⟩) fun p => ⟨some p.1, p.2⟩)
      (fun v => by cases v <;> rfl) (fun _ _ => True)
      (Sum.rec (motive := fun v => (productSubmodules Y).X (Sum.elim (fun l => ⟨none, l⟩)
        (fun p => ⟨some p.1, p.2⟩) v) → ((Y none).mul (productSubmodules fun m => Y (some m))).X v)
        (fun _ => id) fun _ => id)
      (fun z _ => Fintype.prod_option _) (fun _ _ _ => trivial) fun z _ => by
      rw [inlIdentity_4, productSubmodulesEqSum, Fintype.sum_option]
      exact add_le_add le_rfl (productSubmodulesEqSum (fun m => Y (some m)) fun p => z ⟨some p.1, p.2⟩).ge
  · refine MatrixTranslateIsSymmPhaseCases.finiteRangeBddAbove (productSubmodules_4 Y) (fun p => by rcases p with ⟨_ | m, l⟩ <;> rfl)
      (fun _ _ => True) (productSubmodules_5 Y) (fun z _ => (Fintype.prod_option fun o =>
        (Y o).T fun l => productSubmodules_5 Y ⟨o, l⟩ (z (productSubmodules_4 Y ⟨o, l⟩))).symm)
      (fun _ _ _ => trivial) fun z _ => by
      rw [inlIdentity_4, productSubmodulesEqSum Y, Fintype.sum_option]
      exact add_le_add le_rfl (productSubmodulesEqSum _ _).le

theorem productSubmodulesEqSum_2 {M : Type} [Fintype M] (Y : M → kroneckerMapTraceEnd) (h : ∀ m, (Y m).T ≠ 0) :
    (productSubmodules Y).zMod_7 F = ∑ m, (Y m).zMod_7 F := by
  revert Y
  refine Fintype.induction_empty_option
    (P := fun M _ => ∀ Y : M → kroneckerMapTraceEnd, (∀ m, (Y m).T ≠ 0) → (productSubmodules Y).zMod_7 F = ∑ m, (Y m).zMod_7 F)
    ?_ ?_ ?_ M
  · intro α β _ e ih Y h
    let : Fintype α := Fintype.ofEquiv β e.symm
    have h1 := MatrixTranslateIsSymmPhaseCases.zModBound F (productSubmodulesGt_4 e Y) (productSubmodulesNeZero h)
    have h2 := MatrixTranslateIsSymmPhaseCases.zModBound F (productSubmodulesGt_4 e.symm fun m => Y (e m)) (productSubmodulesNeZero fun _ => h _)
    simp only [Equiv.apply_symm_apply] at h2
    rw [le_antisymm h1 h2, ih _ fun _ => h _]
    exact Fintype.sum_equiv e _ _ fun _ => rfl
  · intro Y h
    rw [subsingletonElimEq (a := productSubmodules Y) F ⟨fun p => p.1.elim⟩ (productSubmodulesNeZero h)]
    simp
  · intro α _ ih Y h
    rw [productSubmodulesIdentity_4 F Y h, submatrixIdentity_7 F (h none) (productSubmodulesNeZero fun _ => h _), ih _ fun _ => h _,
      Fintype.sum_option]

@[reducible] def pow (a : kroneckerMapTraceEnd) (n : ℕ) : kroneckerMapTraceEnd where
  V := a.V
  X v := Fin n → a.X v
  T := tensorPower n a.T
  y := a.y
  wt v x := ∑ i, a.wt v (x i)
  finsuppStrictBound := n * a.finsuppStrictBound

theorem mulIdentity_327 (ha : a.T ≠ 0) (n : ℕ) : (pow a n).zMod_7 F = n * a.zMod_7 F := by
  simp only [zMod_7, pow, GNonnegMonoGNonnegData.sSupIdentity_3 _ ha]
  ring

theorem sumIdentity_138 (a : kroneckerMapTraceEnd) (n : ℕ) (z : ∀ v, (pow a n).X v) :
    (pow a n).supportLeUniv z = ∑ i, a.supportLeUniv fun v => z v i := by
  simp only [supportLeUniv, pow, sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [sum_comm]

open Classical in
@[reducible] def lab (a : kroneckerMapTraceEnd) (u : a.V) {M : Type} (c : a.X u → M) (n : ℕ) (k : M → ℕ) :
    kroneckerMapTraceEnd :=
  { pow a n with T := fun z => if logLeFinrank c (z u) = k then tensorPower n a.T z else 0 }

theorem sBound_14 (ha : a.T ≠ 0) (u : a.V) {M : Type} (c : a.X u → M) {s : ℝ}
    (h : ∀ n k, (lab a u c n k).T ≠ 0 → (lab a u c n k).zMod_7 F ≤ n * s) : a.zMod_7 F ≤ s := by
  rw [zMod_7, ← le_sub_iff_add_le]
  refine GNonnegMonoGNonnegData.sBound_5 _ ha fun n τ hP => ?_
  obtain ⟨z₀, hz₀⟩ := Function.ne_iff.1 hP
  have hτ := finProdFinEquivEq hz₀
  have hk : ∀ z : ∀ v, Fin n → a.X v, (∀ v, logLeFinrank (fun x => x) (z v) = τ v) →
      logLeFinrank c (z u) = logLeFinrank c (z₀ u) :=
    fun z hz => keySumIdentityEq c ((hz u).trans (hτ u).symm)
  generalize logLeFinrank c (z₀ u) = k at hk
  have key := GNonnegMonoGNonnegData.addLeMul_3 (polynomialGNonneg F.toTensorValuation a.y) (T := (lab a u c n k).T) (n := 1)
    (wt := (lab a u c n k).wt) (w := gNonneg a.wt τ) (fun _ x _ => x)
    (fun v x => logLeFinrank (fun x => x) x = τ v)
    (fun z hz => (iteEqLeftEq _ _ hz).trans ((ite_eq_left (hk z hz)).symm.trans
      (Fin.prod_univ_one fun _ => (lab a u c n k).T z).symm))
    (fun _ => valueEqZero_70 _ _) (fun z hz => by rw [sumIdentity_38 a.wt hz]; simp) hP
  have hL : (lab a u c n k).T ≠ 0 :=
    Function.ne_iff.2 ⟨z₀, by simpa [lab, hk z₀ hτ, iteEqLeftEq _ _ hτ] using hz₀⟩
  have h0 : (lab a u c n k).zMod_7 F = (polynomialGNonneg F.toTensorValuation a.y).sSupInProof_2 (lab a u c n k).T (lab a u c n k).wt +
    n * a.finsuppStrictBound := rfl
  rw [Nat.cast_one, one_mul] at key
  change (polynomialGNonneg F.toTensorValuation a.y).val (zMemRange (fun _ x => x) a.T n τ) + _ ≤ _ at key
  linarith [h n k hL]

end ArithmeticProofFramework.FlatRealization.IteNeRightIffFlatTheory
