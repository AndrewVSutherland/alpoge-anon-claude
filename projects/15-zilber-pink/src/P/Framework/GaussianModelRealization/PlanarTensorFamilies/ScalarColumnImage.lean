module

public import P.Framework.GaussianModelRealization.PlanarTensorFamilies.Sym

@[expose] public section

open Finset
noncomputable section
namespace ArithmeticProofFramework.FlatRealization.ProdUnivSuccAboveSumUnivSuccAboveTheory

variable (F : Flat) {A B ι : Type}

open Classical in
theorem locGt_13 [Fintype ι] (E : mvPolynomialMatrix B) :
    (mvPolynomialMatrix.detEqFromCols fun _ : ι => E).Loc (E.lab Prod.snd Prod.fst fun o : Option E.L => o.elim 0 E.d) := by
  let n (i : ι) (y : ∀ v, E.X v) : ∀ v, (E.lab (Prod.snd : ι × B → B) Prod.fst
      fun o : Option E.L => o.elim 0 E.d).X v := Sum.rec y fun _ => i
  let φ (x : ∀ v, (E.lab (Prod.snd : ι × B → B) Prod.fst fun o : Option E.L => o.elim 0 E.d).X v) :
      ∀ o, (mvPolynomialMatrix.detEqFromCols fun _ : ι => E).X o :=
    Option.rec (x (.inr none)) fun p =>
      if x (.inr (some p.2)) = p.1 then some (x (.inl p.2)) else none
  have hφ (i y) : φ (n i y) = mvPolynomialMatrix.supIdentity (fun _ => E) i y :=
    (mvPolynomialMatrix.iffSupIdentity _).2 ⟨rfl, fun _ _ hj => ite_eq_right hj.symm, fun _ => ite_eq_left rfl⟩
  refine mvPolynomialMatrix.Loc.locInProof_5 (fun ω => n ω.1) (fun ω => E.T ω.2) (fun ω x' => ?_)
    (aevalIdentityMemSubmonoid (mvPolynomialMatrix.detEqFromCols fun _ : ι => E).d (fun o x x' => x o = φ x' o) (fun o _ _ x x' h h' => ?_)
      fun _ _ => funext_iff) (fun ω x => by simp only [hφ, mvPolynomialMatrix.supIdentityIdentity_2]) fun ω x y _ h => ?_
  · show aevalIdentity_3 _ * E.T ω.2 (fun l => x' (.inl l)) = _
    rw [← aevalIdentityIdentity_8 (fun l => x' (.inl l)) (E.T ω.2), mul_sum]
    refine sum_congr rfl fun y _ => (mul_assoc ..).symm.trans (congrArg (· * _) ?_)
    refine (aevalIdentityIdentity_4 _ _).symm.trans (congrArg aevalIdentity_3 (propext ⟨?_, ?_⟩))
    · rintro ⟨h, rfl⟩
      funext v
      cases v with
      | inl v => rfl
      | inr v => exact h v
    · rintro rfl
      exact ⟨fun _ => rfl, rfl⟩
  · suffices φ x o = φ x' o by simp only [this, h o rfl]
    cases o with
    | none => exact h' (.inr none) rfl
    | some p =>
      show ite _ _ _ = ite _ _ _
      rw [h' (.inr (some p.2)) rfl, h' (.inl p.2) rfl]
  · rw [(aevalIdentityIffP.1 h).trans (hφ _ _), mvPolynomialMatrix.supIdentityIdentity_3 (a := fun _ => E), mvPolynomialMatrix.labEqInl]

def split {n : ℕ} (i : Fin (n + 1)) (ω : Fin (n + 1) → A) : A × (Fin n → A) :=
  (ω i, fun p => ω (i.succAbove p))

theorem productSubmodulesGtSuccAbove {n : ℕ} (e : Fin (n + 1) → mvPolynomialMatrix A) (i : Fin (n + 1)) :
    (mvPolynomialMatrix.productSubmodules e).ZXCondition (((e i).mul (mvPolynomialMatrix.productSubmodules fun p => e (i.succAbove p))).comapSubmodule (split i)) := by
  refine (mvPolynomialMatrix.Loc.locInProof_10 (e' := ((e i).mul (mvPolynomialMatrix.productSubmodules fun p => e (i.succAbove p))).comapSubmodule (split i))
    (fun z => Sum.rec (fun v => z ⟨i, v⟩) fun p => z ⟨i.succAbove p.1, p.2⟩) ?_ (fun _ => 1)
    (submonoidMembership 1) (fun ω z => ?_) fun _ z _ => ?_).evalDistinct ?_
  · rintro (v | p) x₁ x₂ h
    · exact h ⟨i, v⟩ rfl
    · exact h ⟨i.succAbove p.1, p.2⟩ rfl
  · rw [one_mul]
    exact Fin.prod_univ_succAbove _ i
  · refine ge_of_eq ((mvPolynomialMatrix.inlIdentity_4 ..).trans ?_)
    rw [mvPolynomialMatrix.productSubmodulesEqSum, Fin.sum_univ_succAbove _ i]
    exact congrArg _ (mvPolynomialMatrix.productSubmodulesEqSum ..)
  · rintro ⟨j, v⟩
    cases j using i.succAboveCases with
    | x => exact Or.inr ⟨.inl v, rfl⟩
    | p p => exact Or.inr ⟨.inr ⟨p, v⟩, rfl⟩

variable [Fintype A] (c : mvPolynomialMatrix A) (n : ℕ) (l : ℝ)

open Classical in
abbrev scalarColumnImage (i : Fin (n + 1)) : mvPolynomialMatrix (Fin (n + 1) → A) :=
  mvPolynomialMatrix.productSubmodules fun p => if p = i then mvPolynomialMatrix.subInProof_9 A else c

abbrev productSubmodules_3 : mvPolynomialMatrix (A × (Fin n → A)) := (mvPolynomialMatrix.subInProof_9 A).mul (mvPolynomialMatrix.productSubmodules fun _ : Fin n => c)

theorem scalarColumnImageZXCondition (i : Fin (n + 1)) : (scalarColumnImage c n i).ZXCondition ((productSubmodules_3 c n).comapSubmodule (split i)) := by
  classical
  simpa only [ite_true, i.succAbove_ne, ite_false] using
    productSubmodulesGtSuccAbove (fun p => if p = i then mvPolynomialMatrix.subInProof_9 A else c) i

theorem inlNeZero [Nonempty A] (hc : ∃ ω, c.T ω ≠ 0) (i : Fin (n + 1)) : ∃ ω, (scalarColumnImage c n i).T ω ≠ 0 := by
  classical
  have h p : ∃ ω x, (if p = i then mvPolynomialMatrix.subInProof_9 A else c).T ω x ≠ 0 := by
    by_cases hp : p = i
    · rw [ite_eq_left hp]
      exact valueNeZero_43.imp fun _ => Function.ne_iff.1
    · rw [ite_eq_right hp]
      exact hc.imp fun _ => Function.ne_iff.1
  choose ω x hx using h
  exact ⟨ω, Function.ne_iff.2
    ⟨fun v => x v.1 v.2, (prod_ne_zero_iff (s := univ)).2 fun p _ => hx p⟩⟩

abbrev row : kroneckerMapTraceEnd :=
  adjoinIdentity l (fun _ : Unit => mvPolynomialMatrix.productSubmodules fun _ : Fin (n + 1) => mvPolynomialMatrix.subInProof_9 A) (scalarColumnImage c n) fun _ _ => 1

theorem rowNeZero [Nonempty A] (hc : ∃ ω, c.T ω ≠ 0) : (row c n l).T ≠ 0 := by
  have h := ((matrixInProof_132 (s := l) (mvPolynomialMatrix.productSubmodulesGt_2 fun _ : Fin (n + 1) => A).2 (mvPolynomialMatrix.ZXCondition.reflImpl _)).trans
    (zXConditionAdjoinIdentity (fun _ : Unit => mvPolynomialMatrix.productSubmodules fun _ : Fin (n + 1) => mvPolynomialMatrix.subInProof_9 A)
      (scalarColumnImage c n) () 0)).lamNeZero
    (valueNeZero_56 l (inlNeZero c n hc 0))
  obtain ⟨z, hz⟩ := Function.ne_iff.1 h
  rw [adjoinIdentityEqInl_2] at hz
  exact Function.ne_iff.2 ⟨z, right_ne_zero_of_mul hz⟩

abbrev productSubmodulesLab : mvPolynomialMatrix (Fin (n + 1) × (Fin (n + 1) → A)) :=
  ((productSubmodules_3 c n).lab Prod.snd Prod.fst fun o : Option (productSubmodules_3 c n).L =>
    o.elim 0 (productSubmodules_3 c n).d).comapSubmodule
    fun ω => (ω.1, split ω.1 ω.2)

abbrev aevalIdentity_329 : kroneckerMapTraceEnd := integralIdentityIdentity_2 l (mvPolynomialMatrix.subInProof_9 _) (productSubmodulesLab c n) fun β α => aevalIdentity_3 (β = α.2)

open Classical in
theorem zXConditionIdentity [Fintype ι] [Fintype B] (t : mvPolynomialMatrix B) (U : mvPolynomialMatrix (ι × B)) :
    (integralIdentityIdentity_2 l (mvPolynomialMatrix.detEqFromCols fun _ : Unit => t) U fun β α => if β.2 = α.2 then 1 else 0).ZXCondition
      (integralIdentityIdentity_2 l t U fun β α => aevalIdentity_3 (β = α.2)) := by
  rw [← comapSubmoduleIdentity_10 l (mvPolynomialMatrix.detEqFromCols fun _ : Unit => t) U (Prod.mk ()) id (k' := fun β α => aevalIdentity_3 (β = α.2))
    fun f => Fintype.sum_equiv (Equiv.uniqueProd B Unit).symm _ _ fun _ => rfl]
  exact (shiftUncurry (mvPolynomialMatrix.comapSubmoduleLoc _ ()) (mvPolynomialMatrix.Loc.reflImpl U) _).evalDistinct

theorem rowZXCondition : (row c n l).ZXCondition
    ((aevalIdentity_329 c n l).up (-(l * Real.log (Fintype.card (Fin (n + 1) → A))))) := by
  refine (matrixComapSubmodule (fun _ => (mvPolynomialMatrix.productSubmodulesGt_2 fun _ : Fin (n + 1) => A).1) (scalarColumnImageZXCondition c n) _).trans
    (kroneckerMapTraceEnd.ZXCondition.up ((shiftUncurry (mvPolynomialMatrix.Loc.reflImpl _) ?_ _).evalDistinct.trans (zXConditionIdentity l _ _)) _)
  exact (locGt_13 (productSubmodules_3 c n)).comapSubmodule
    fun ω : Fin (n + 1) × (Fin (n + 1) → A) => (ω.1, split ω.1 ω.2)

abbrev symRecGt : kroneckerMapTraceEnd :=
  (sym c (mvPolynomialMatrix.subInProof_9 A) n l 0).recGt (M := Fin (n + 1)) (symInProof_2 c (mvPolynomialMatrix.subInProof_9 A) n l 0)
  (fun i => i) (productSubmodules_3 c n).d

theorem aevalIdentityZXCondition : (aevalIdentity_329 c n l).ZXCondition (symRecGt c n l) := by
  let ψ (z : ∀ v, (aevalIdentity_329 c n l).X v) : ∀ v, (sym c (mvPolynomialMatrix.subInProof_9 A) n l 0).X v :=
    Sum.rec (Sum.rec (fun b => Bool.rec (z (.inr (.inr none))) (z (.inl ())) b)
      fun p => z (.inr (.inl (.inr ⟨p.1, p.2⟩)))) fun _ => z (.inr (.inl (.inl ())))
  refine keyProdIteZero (fun z => Sum.rec (ψ z) fun v => z (.inr (.inr (some v)))) ?_ (fun z => ?_)
    fun z _ => ?_
  · rintro ((((_ | _) | p) | v) | v) x₁ x₂ h
    · exact h (.inr (.inr none)) rfl
    · exact h (.inl ()) (zero_add _)
    · exact h (.inr (.inl (.inr ⟨p.1, p.2⟩))) rfl
    · exact h (.inr (.inl (.inl ()))) rfl
    · exact h (.inr (.inr (some v))) rfl
  · let g (α : Fin (n + 1) × (Fin (n + 1) → A)) : ℚ := (productSubmodulesLab c n).T α fun v => z (.inr v)
    have e : (aevalIdentity_329 c n l).T z = ∑ β, ∑ α, aevalIdentity_3 (β = α.2) * aevalIdentity_3 (top (ψ z) = β) * g α :=
      sum_congr rfl fun β _ => sum_congr rfl fun α _ => congrArg (_ * · * _) (aevalIdentityIdentity_24 ..)
    rw [e, sum_comm, Fintype.sum_prod_type]
    simp only [mul_assoc, aevalIdentityIdentity_8, aevalIdentityIdentity_7]
    refine (Fintype.sum_eq_single _ fun j hj =>
      mul_eq_zero_of_left (aevalIdentityEqZero_3 fun h => hj (h none).symm) _).trans (Eq.symm ?_)
    refine (aevalIdentityIdentity_5 _).trans (congrArg₂ (· * ·) (congrArg aevalIdentity_3 (propext ?_)) (symEqTop _))
    exact ⟨fun h o => o.rec rfl h, fun h v => h (some v)⟩
  · refine ((inlIdentity_5 ..).trans ((congrArg₂ (· + ·) (valueEqZero_217 _) (mvPolynomialMatrix.labEqInl ..)).trans
      ((zero_add _).trans ?_))).le
    refine (mvPolynomialMatrix.inlIdentity_4 ..).trans ((congrArg _ (mvPolynomialMatrix.productSubmodulesEqSum ..)).trans (Eq.symm ?_))
    exact (kroneckerMapTraceEnd.inlIdentity_6 ..).trans (symEqSum _)

variable {c} in
theorem rowLeSym [Nonempty A] (hc : ∃ ω, c.T ω ≠ 0) {R : ℝ} (hR : c.idealMembership ≤ R) :
    (row c n l).zMod_7 F + l * (n + 1) * Real.log (Fintype.card A) ≤
      (sym c (mvPolynomialMatrix.subInProof_9 A) n l 0).zMod_7 F + Real.pi * R * Real.log (n + 1) := by
  have h0 : 0 ≤ R := c.valueNonneg_30.trans hR
  have h₁ := ((rowZXCondition c n l).trans ((aevalIdentityZXCondition c n l).up _)).zModBound F (rowNeZero c n l hc)
  have h₂ := recGtLeZMod F (M := Fin (n + 1)) (sym c (mvPolynomialMatrix.subInProof_9 A) n l 0)
    (symNeZero n l 0 hc valueNeZero_43)
    (symInProof_2 c (mvPolynomialMatrix.subInProof_9 A) n l 0) (fun i => i) (productSubmodules_3 c n).d h0 fun
      | .inl _ => (dist_self _).trans_le h0
      | .inr ⟨_, v⟩ => (dist_zero_right _).trans_le ((c.normBoundInProof_6 v).trans hR)
  rw [kroneckerMapTraceEnd.zModIdentity_21, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Real.log_pow, Nat.cast_succ] at h₁
  rw [Fintype.card_fin, Nat.cast_succ] at h₂
  linarith

end ArithmeticProofFramework.FlatRealization.ProdUnivSuccAboveSumUnivSuccAboveTheory
