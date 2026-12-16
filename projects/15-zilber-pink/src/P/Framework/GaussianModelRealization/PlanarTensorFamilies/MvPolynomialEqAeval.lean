module

public import P.Framework.GaussianModelRealization.PlanarTensorFamilies.IteNeRightIffReducible

@[expose] public section

open Finset
noncomputable section
namespace ArithmeticProofFramework.FlatRealization.BlankFlatTheory
open Flat (Vleft)

theorem iteCongrPropextEq {M : Type} [Fintype M] [DecidableEq M] (y : Fin 2 → EuclideanPlane) (z : Fin 2 → M) :
    (kroneckerMapTraceEnd.mvPolynomialIdentity M y).T z = if z 0 = z 1 then 1 else 0 := by
  simp only [kroneckerMapTraceEnd.mvPolynomialIdentity, Fin.forall_fin_two]; by_cases h : z 0 = z 1 <;> simp [h, eq_comm]

theorem valueEqZero_503 {M V : Type} [Fintype M] [Fintype V] [DecidableEq V] (y : V → EuclideanPlane) (z) :
    (kroneckerMapTraceEnd.mvPolynomialIdentity M y).supportLeUniv z = 0 := by
  simp [kroneckerMapTraceEnd.supportLeUniv, kroneckerMapTraceEnd.mvPolynomialIdentity]

theorem expIdentity_40 (F : Flat) (G : ℝ) (M : Type) [Fintype M] [Nonempty M] (p q : EuclideanPlane) :
    (kroneckerMapTraceEnd.mvPolynomialIdentity M ![p, q]).ex F G = Real.exp (dist p q * Real.log (Fintype.card M) / G) := by
  obtain ⟨m⟩ := ‹Nonempty M›
  have h1 : (kroneckerMapTraceEnd.mvPolynomialIdentity M ![p, q]).T (fun _ => m) = 1 := by simp [kroneckerMapTraceEnd.mvPolynomialIdentity]
  rw [kroneckerMapTraceEnd.expIdentity_20 F G fun h => by rw [h] at h1; exact zero_ne_one h1, kroneckerMapTraceEnd.zModEqVleft, vleftEqDist]

namespace subringInProof_5
variable {H : PostCarrier_2} {K K' : Type} [Fintype K] [Fintype K'] (F : Flat) {h s G : ℝ}

open Classical in
@[reducible] def existsMatrixDiagonal (J : Type) [Fintype J] (X : subringInProof_5 H K) : subringInProof_5 H K where
  O := J × X.O
  Z := J × X.Z
  T a b k x := if a.1 = b.1 then X.T a.2 b.2 k x else 0
  w a := X.w a.2

section existsMatrixDiagonal
variable {J J' : Type} [Fintype J] [Fintype J'] (X : subringInProof_5 H K)

omit [Fintype K] in
theorem iteCongrPropext (e : J → J') (he : Function.Injective e) : (existsMatrixDiagonal J X).MeasureSubgroupEquivCondition (existsMatrixDiagonal J' X) := by
  refine MeasureSubgroupEquivCondition.iteMulIteNeRightIff (Prod.map e id) (Prod.map e id) (fun a b => funext fun k => funext fun x => ?_)
    fun _ => le_rfl
  by_cases h : a.1 = b.1 <;> simp [h, he.eq_iff]

omit [Fintype K] in
theorem elimInl_7 : (existsMatrixDiagonal (Option J) X).MeasureSubgroupEquivCondition (X ⊞ existsMatrixDiagonal J X) := by
  refine MeasureSubgroupEquivCondition.iteMulIteNeRightIff (fun a => a.1.elim (.inl a.2) fun j => .inr (j, a.2))
    (fun b => b.1.elim (.inl b.2) fun j => .inr (j, b.2)) (fun a b => ?_) fun ⟨j, _⟩ => ?_
  · obtain ⟨_ | i, a⟩ := a <;> obtain ⟨_ | j, b⟩ := b <;> funext k x <;> simp
    by_cases h : i = j <;> simp [h]
  · cases j <;> exact le_rfl

omit [Fintype K] in
theorem elimExacts : (X ⊞ existsMatrixDiagonal J X).MeasureSubgroupEquivCondition (existsMatrixDiagonal (Option J) X) := by
  refine MeasureSubgroupEquivCondition.iteMulIteNeRightIff (Sum.elim (fun a => (none, a)) fun a => (some a.1, a.2))
    (Sum.elim (fun b => (none, b)) fun b => (some b.1, b.2)) (fun a b => ?_) fun a => ?_
  · rcases a with a | ⟨i, a⟩ <;> rcases b with b | ⟨j, b⟩ <;> funext k x <;> simp
    by_cases h : i = j <;> simp [h]
  · rcases a with a | a <;> exact le_rfl

theorem expIdentity_47 [Nonempty J] (hG : 0 < G) (hh : 0 ≤ h) :
    (existsMatrixDiagonal J X).ex F h s G = Real.exp (h * Real.log (Fintype.card J) / G) * X.ex F h s G := by
  classical
  let b := (kroneckerMapTraceEnd.mvPolynomialIdentity J ![(0 : EuclideanPlane), !₂[0, h]]).mul (X.recZMod h s)
  let r : (∀ v, ((existsMatrixDiagonal J X).recZMod h s).X v) → ∀ v, b.X v := fun x v => match v with
    | .inl i => ![(x weierstrassCurveSubmodule.o).1, (x weierstrassCurveSubmodule.z).1] i | .inr .o => (x weierstrassCurveSubmodule.o).2 | .inr .z => (x weierstrassCurveSubmodule.z).2
    | .inr .t => x weierstrassCurveSubmodule.t | .inr (.hidImpl l) => x (weierstrassCurveSubmodule.hidImpl l)
  have key := pushInj (a := (existsMatrixDiagonal J X).recZMod h s) (b := b) r ?_ ?_ ?_ ?_ ?_
  · have hb : b.ex F G = Real.exp (h * Real.log (Fintype.card J) / G) * X.ex F h s G := by
      rw [kroneckerMapTraceEnd.mulIdentity_46, expIdentity_40, distEqT hh]
    exact hb ▸ le_antisymm (key.1.sumLeCard F hG) (key.2.sumLeCard F hG)
  · rintro (i | (_ | _ | _ | l)) x₁ x₂ hx
    · fin_cases i <;> [exact congrArg (·.1) (hx weierstrassCurveSubmodule.o rfl); exact congrArg (·.1) (hx weierstrassCurveSubmodule.z rfl)]
    exacts [congrArg (·.2) (hx weierstrassCurveSubmodule.o rfl), congrArg (·.2) (hx weierstrassCurveSubmodule.z rfl), hx _ rfl, hx _ rfl]
  · intro x₁ x₂ hr; funext v; cases v
    exacts [Prod.ext (congrFun hr (.inl (0 : Fin 2))) (congrFun hr (.inr .o)),
      Prod.ext (congrFun hr (.inl (1 : Fin 2))) (congrFun hr (.inr .z)), congrFun hr (.inr .t),
      congrFun hr (.inr (.hidImpl _))]
  · intro x
    by_cases hx : (x weierstrassCurveSubmodule.o).1 = (x weierstrassCurveSubmodule.z).1 <;>
      simp [b, r, kroneckerMapTraceEnd.mul, kroneckerMapTraceEnd.mvPolynomialIdentity, Fin.forall_fin_two, hx, eq_comm]
  · intro x' _
    refine ⟨fun v => match v with
      | .o => (x' (.inl (0 : Fin 2)), x' (.inr .o)) | .z => (x' (.inl (1 : Fin 2)), x' (.inr .z))
      | .t => x' (.inr .t) | .hidImpl l => x' (.inr (.hidImpl l)), funext ?_⟩
    rintro (i | (_ | _ | _ | _)) <;> try fin_cases i
    all_goals rfl
  · intro x _
    simp only [kroneckerMapTraceEnd.supportLeUniv, b, kroneckerMapTraceEnd.mul]; erw [Fintype.sum_sum_type]; simp [kroneckerMapTraceEnd.mvPolynomialIdentity, r, weierstrassCurveSubmodule.sum_eq]
end existsMatrixDiagonal

theorem symDistinctLeExp [Nonempty K] (P : subringInProof_5 H K') (hG : 0 < G) (hs : h ≤ s) :
    (P.symDistinct K).ex F h s G ≤ P.ex F h h G * Real.exp ((s - h) * Real.log (Fintype.card K) / G) := by
  classical
  let b := (P.recZMod h h).mul (kroneckerMapTraceEnd.mvPolynomialIdentity K ![!₂[0, h], !₂[0, s]])
  let r : (∀ v, ((P.symDistinct K).recZMod h s).X v) → ∀ v, b.X v := fun x v => match v with
    | .inl .o => x weierstrassCurveSubmodule.o | .inl .z => (x weierstrassCurveSubmodule.z).1.1 | .inl .t => (x weierstrassCurveSubmodule.z).1.2
    | .inl (.hidImpl l) => x (weierstrassCurveSubmodule.hidImpl l) | .inr i => ![(x weierstrassCurveSubmodule.z).2, x weierstrassCurveSubmodule.t] i
  have hb : b.ex F G = P.ex F h h G * Real.exp ((s - h) * Real.log (Fintype.card K) / G) := by
    rw [kroneckerMapTraceEnd.mulIdentity_46, expIdentity_40, distEqSub hs]
  refine hb ▸ (keyProdIteZero (a := (P.symDistinct K).recZMod h s) (b := b) r ?_ (fun x => ?_)
    fun x _ => ?_).sumLeCard F hG
  · rintro ((_ | _ | _ | l) | i) x₁ x₂ hx
    pick_goal 5
    · fin_cases i <;> [exact congrArg (·.2) (hx weierstrassCurveSubmodule.z rfl); exact hx weierstrassCurveSubmodule.t rfl]
    exacts [hx weierstrassCurveSubmodule.o rfl, congrArg (·.1.1) (hx weierstrassCurveSubmodule.z rfl), congrArg (·.1.2) (hx weierstrassCurveSubmodule.z rfl),
      hx _ rfl]
  · by_cases hx : (x weierstrassCurveSubmodule.z).2 = x weierstrassCurveSubmodule.t <;>
      simp [b, r, kroneckerMapTraceEnd.mul, kroneckerMapTraceEnd.mvPolynomialIdentity, Fin.forall_fin_two, hx, eq_comm]
  · simp only [kroneckerMapTraceEnd.supportLeUniv, b, kroneckerMapTraceEnd.mul]; erw [Fintype.sum_sum_type]; simp [kroneckerMapTraceEnd.mvPolynomialIdentity, r, weierstrassCurveSubmodule.sum_eq]

open Classical in
@[reducible] def submoduleMembership_2 (H : PostCarrier_2) (K : Type) [Fintype K] : subringInProof_5 H K where
  O := K
  Z := Unit
  T a _ k x := if a = k ∧ x = H.blank then 1 else 0
  w _ := 0

theorem expLeSubmoduleMembership [Nonempty K] (hG : 0 < G) (hs : 0 ≤ s) :
    Real.exp (s * Real.log (Fintype.card K) / G) ≤ (submoduleMembership_2 H K).ex F h s G := by
  classical
  have hT : ∀ x : Fin 2 → K, (kroneckerMapTraceEnd.mvPolynomialIdentity K ![(0 : EuclideanPlane), !₂[0, s]]).T x =
      (submoduleMembership_2 H K).T (x 0) () (x 1) H.blank := fun x => by
    rw [iteCongrPropextEq]; by_cases hx : x 0 = x 1 <;> simp [hx]
  have := (keyProdIteZero (a := kroneckerMapTraceEnd.mvPolynomialIdentity K ![(0 : EuclideanPlane), !₂[0, s]]) (b := (submoduleMembership_2 H K).recZMod h s)
    (fun (x : Fin 2 → K) => weierstrassCurveSubmodule.recInProof_4 (x 0) () (x 1) H.blank) ?_ hT fun x _ => ?_).sumLeCard F hG
  · rwa [expIdentity_40, distEqT hs] at this
  · rintro (_ | _ | _ | _) x₁ x₂ hx
    exacts [hx (0 : Fin 2) rfl, rfl, hx (1 : Fin 2) rfl, rfl]
  · rw [valueEqZero_503]; exact (recZModIdentity (K := K) (submoduleMembership_2 H K) h s _ _ _).ge

open Classical in
@[reducible] def mvPolynomialEqAeval (H : PostCarrier_2) (k₀ : K) (g : ℝ) : subringInProof_5 H K where
  O := Unit
  Z := Unit
  T _ _ k x := if k = k₀ ∧ x = H.blank then 1 else 0
  w _ := g

theorem evalNeZero_6 (k₀ : K) (g : ℝ) (hG : 0 < G) : (mvPolynomialEqAeval H k₀ g).ex F h s G = Real.exp (g / G) := by
  let a := (kroneckerMapTraceEnd.mvPolynomialIdentity (V := Empty) Unit Empty.elim).up g
  have h1 : (kroneckerMapTraceEnd.mvPolynomialIdentity (V := Empty) Unit Empty.elim).T Empty.elim = 1 := by simp [kroneckerMapTraceEnd.mvPolynomialIdentity]
  have ha : a.ex F G = Real.exp (g / G) := by
    rw [kroneckerMapTraceEnd.expIdentity_8, kroneckerMapTraceEnd.expIdentity_20 F G fun h => by rw [h] at h1; exact zero_ne_one h1, kroneckerMapTraceEnd.zModEqVleft]
    simp
  have key : a.ZXCondition ((mvPolynomialEqAeval H k₀ g).recZMod h s) ∧ ((mvPolynomialEqAeval H k₀ g).recZMod h s).ZXCondition a := by
    refine pushInj (fun _ => weierstrassCurveSubmodule.recInProof_4 () () k₀ H.blank) (fun _ _ _ _ => rfl)
      (fun _ _ _ => funext (·.elim)) (fun x => by simp [a, kroneckerMapTraceEnd.up, kroneckerMapTraceEnd.mvPolynomialIdentity, weierstrassCurveSubmodule.recInProof_4])
      (fun x hx => ⟨Empty.elim, ?_⟩) fun x _ => ?_
    · obtain ⟨_, _, k, y, rfl⟩ := weierstrassCurveSubmodule.pointsNeMvPolynomial x
      have : k = k₀ ∧ y = H.blank := by by_contra hNeInProof; exact hx (by simp [weierstrassCurveSubmodule.recInProof_4, hNeInProof])
      rw [this.1, this.2]
    · rw [recZModIdentity]; simp [a, kroneckerMapTraceEnd.supportLeUniv, kroneckerMapTraceEnd.up, kroneckerMapTraceEnd.mvPolynomialIdentity]
  exact ha ▸ le_antisymm (key.2.sumLeCard F hG) (key.1.sumLeCard F hG)

theorem recZModLeRflLe (P : subringInProof_5 H K) [Subsingleton P.Z] (h h' s : ℝ) (hG : 0 < G) :
    P.ex F h s G ≤ P.ex F h' s G := by
  refine (keyProdIteZero (a := P.recZMod h s) (b := P.recZMod h' s) (fun x => x) ?_ (fun _ => rfl)
    fun _ _ => le_rfl).sumLeCard F hG
  rintro (_ | _ | _ | _) x₁ x₂ hx
  exacts [hx _ rfl, Subsingleton.elim _ _, hx _ rfl, hx _ rfl]

end subringInProof_5
end ArithmeticProofFramework.FlatRealization.BlankFlatTheory
