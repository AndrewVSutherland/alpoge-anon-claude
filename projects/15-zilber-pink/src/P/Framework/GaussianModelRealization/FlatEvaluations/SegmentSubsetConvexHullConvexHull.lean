module

public import P.Framework.GaussianModelRealization.PlanarTensorFamilies.TagKroneckerMap
public import P.Framework.GaussianModelRealization.PlanarTensorFamilies.ProductSubmodules2

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace ArithmeticProofFramework.FlatRealization.FlatRecTheory
open Flat (Vleft)

variable {A B : Type} [Fintype A] [Fintype B] (F : Flat) {s G : ℝ}

theorem expBound_123 {V : Type} [Fintype V] [DecidableEq V] (M : Type) [Fintype M] [Nonempty M]
    (y : V → EuclideanPlane) (hG : 0 < G) {v : ℝ} (hvImpl : Vleft y ≤ v) :
    (kroneckerMapTraceEnd.mvPolynomialIdentity M y).ex F G ≤ Real.exp (v * Real.log (Fintype.card M) / G) := by
  unfold kroneckerMapTraceEnd.ex
  split_ifs
  · positivity
  · rw [kroneckerMapTraceEnd.zModEqVleft F M y]
    gcongr
    all_goals exact Real.log_natCast_nonneg _

theorem shiftIdentity_6 (a : kroneckerMapTraceEnd) (c : EuclideanPlane) : (a.shift c).ex F G = a.ex F G := by
  unfold kroneckerMapTraceEnd.ex
  change (if a.T = 0 then _ else _) = _
  split_ifs with h
  · rfl
  · rw [kroneckerMapTraceEnd.shiftEqZMod F a h c]

theorem inlIdentity_58 (t u : mvPolynomialMatrix A) (z : ∀ v, (evalEqZero s t u).X v) :
    (evalEqZero s t u).T z = ∑ ω, t.T ω (fun l => z (.inl l)) * u.T ω fun l => z (.inr l) := by
  classical
  simp [evalEqZero, integralIdentityIdentity_2, kroneckerMapTraceEnd.up, ite_mul, sum_ite_eq]

theorem logIdentity_142 {t u : mvPolynomialMatrix A} (ht : ∀ l x, t.wt l x = 0) (hu : ∀ l x, u.wt l x = 0)
    (z : ∀ v, (evalEqZero s t u).X v) :
    (evalEqZero s t u).supportLeUniv z = t.finsuppStrictBound + u.finsuppStrictBound - s * Real.log (Fintype.card A) := by
  rw [kroneckerMapTraceEnd.supportLeUniv, sum_eq_zero fun v _ => ?_]
  · simp only [evalEqZero, integralIdentityIdentity_2, kroneckerMapTraceEnd.up]; ring
  · rcases v with l | l
    exacts [ht l _, hu l _]

open Classical in
def elimPos (M : Type) [Fintype M] {Q : Type} [Fintype Q] (q : Q → ℝ) (c : ℝ) : mvPolynomialMatrix M where
  L := Option Q
  X _ := M
  T ω z := if z = fun _ => ω then 1 else 0
  d o := o.elim 0 fun p => !₂[q p, 0]
  wt _ _ := 0
  finsuppStrictBound := c

theorem elimPosGt (M : Type) [Fintype M] {Q : Type} [Fintype Q] (q : Q → ℝ) (c : ℝ) :
    ImpCongrRightData (elimPos M q c) fun ω _ => ω :=
  ⟨fun _ => if_pos rfl, fun _ _ h => if_neg h, fun _ _ => rfl⟩

private theorem elimPosZXCondition {M Q Q' : Type} [Fintype M] [Fintype Q] [Fintype Q'] (q : Q → ℝ)
    (q' : Q' → ℝ) (c c' : ℝ) : (evalEqZero s (elimPos M q c) (elimPos M q' c')).ZXCondition
      ((kroneckerMapTraceEnd.mvPolynomialIdentity M (evalEqZero s (elimPos M q c) (elimPos M q' c')).y).up
        (c + c' - s * Real.log (Fintype.card M))) := by
  classical
  refine kroneckerMapTraceEnd.ZXCondition.locComapSubmodule id (fun _ => rfl) (fun _ _ => 1)
    (fun v => Sum.rec (fun _ => id) (fun _ => id) v) (fun z => ?_) (fun z _ => ?_)
  · have D := elimPosGt M q c
    have D' := elimPosGt M q' c'
    rw [inlIdentity_58]
    simp only [kroneckerMapTraceEnd.up, kroneckerMapTraceEnd.mvPolynomialIdentity, prod_const_one, one_mul]
    split_ifs with hz
    · set hSubringIdentityDistinct : M := z (.inl none)
      rw [sum_eq_single hSubringIdentityDistinct, show (fun l => z (.inl l)) = fun _ => hSubringIdentityDistinct from
          funext fun l => hz (.inl l) (.inl none),
        show (fun l => z (.inr l)) = fun _ => hSubringIdentityDistinct from funext fun l => hz (.inr l) (.inl none),
        D.one, D'.one, one_mul]
      · exact fun ω _ h => by
          rw [D.zero ω (fun l => z (.inl l)) fun e => h (congrFun e none).symm, zero_mul]
      · simp
    · refine sum_eq_zero fun ω _ => ?_
      by_cases h1 : (fun l => z (.inl l)) = fun _ => ω
      · by_cases h2 : (fun l => z (.inr l)) = fun _ => ω
        · exact (hz (by rintro (u | u) (v | v) <;> simp only [id, congrFun h1, congrFun h2])).elim
        · rw [D'.zero ω _ h2, mul_zero]
      · rw [D.zero ω _ h1, zero_mul]
  · rw [logIdentity_142 (t := elimPos M q c) (u := elimPos M q' c') (fun _ _ => rfl) (fun _ _ => rfl)]
    simp [kroneckerMapTraceEnd.supportLeUniv, kroneckerMapTraceEnd.up, kroneckerMapTraceEnd.mvPolynomialIdentity]
    exact le_rfl

private theorem segmentMembership {a α : ℝ} (h : a ∈ Set.Icc 0 α) (y : ℝ) :
    (!₂[a, y] : EuclideanPlane) ∈ segment ℝ !₂[0, y] !₂[α, y] := by
  obtain ⟨h0, h1⟩ := h
  rcases eq_or_lt_of_le (h0.trans h1) with hα | hα
  · obtain rfl : a = 0 := le_antisymm (h1.trans hα.symm.le) h0
    exact left_mem_segment ℝ _ _
  · refine ⟨1 - a / α, a / α, by rw [sub_nonneg, div_le_one hα]; exact h1,
      div_nonneg h0 hα.le, by ring, ?_⟩
    ext i
    fin_cases i <;> simp <;> field_simp <;> ring

theorem elimPosLeExp {M Q Q' : Type} [Fintype M] [Nonempty M] [Fintype Q] [Fintype Q']
    {q : Q → ℝ} {q' : Q' → ℝ} {γ α : ℝ} (hγ : 0 ≤ γ) (hα : 0 ≤ α) (hq : ∀ p, q p ∈ Set.Icc 0 γ)
    (hq' : ∀ p, q' p ∈ Set.Icc 0 α) (hs : 0 < s) (hG : 0 < G) :
    (evalEqZero s (elimPos M q (-(γ / 2 * Real.log (Fintype.card M))))
        (elimPos M q' (-(α / 2 * Real.log (Fintype.card M))))).ex F G ≤
      Real.exp ((α - γ) ^ 2 / (4 * s) * Real.log (Fintype.card M) / G) := by
  have hV : Vleft (evalEqZero s (elimPos M q (-(γ / 2 * Real.log (Fintype.card M))))
      (elimPos M q' (-(α / 2 * Real.log (Fintype.card M))))).y ≤
      s + (α + γ) / 2 + (α - γ) ^ 2 / (4 * s) := by
    set P : Fin 4 → EuclideanPlane := ![!₂[0, 0], !₂[α, 0], !₂[0, s], !₂[γ, s]] with hP
    have hS (i j) : segment ℝ (P i) (P j) ⊆ convexHull ℝ (Set.range P) :=
      segment_subset_convexHull ⟨i, rfl⟩ ⟨j, rfl⟩
    refine (vleftBound _ P fun v => ?_).trans ?_
    · rcases v with (_ | p) | (_ | p) <;> [convert hS 2 3 (segmentMembership ⟨le_rfl, hγ⟩ s) using 1;
        convert hS 2 3 (segmentMembership (hq p) s) using 1;
        convert hS 0 1 (segmentMembership ⟨le_rfl, hα⟩ 0) using 1;
        exact hS 0 1 (segmentMembership (hq' p) 0)] <;>
        ext i <;> fin_cases i <;> simp [evalEqZero, integralIdentityIdentity_2, elimPos, kroneckerMapTraceEnd.up]
    · rw [hP, vleftEqPow hα hγ hs.le]
      have h1 := (powBoundInProof_105 (x := 0 - 0) hs).2
      have h2 := (powBoundInProof_105 (x := α - γ) hs).2
      have h3 : (α - γ) ^ 2 / (2 * s) = 2 * ((α - γ) ^ 2 / (4 * s)) := by
        field_simp; ring
      have h4 : ((0 : ℝ) - 0) ^ 2 / (2 * s) = 0 := by simp
      linarith
  refine (kroneckerMapTraceEnd.ZXCondition.sumLeCard F (elimPosZXCondition q q' _ _) hG).trans ?_
  rw [kroneckerMapTraceEnd.expIdentity_8]
  refine (mul_le_mul_of_nonneg_left (expBound_123 F M _ hG hV) (Real.exp_pos _).le).trans_eq ?_
  rw [← Real.exp_add]
  congr 1
  field_simp
  ring

open Classical in
def elimInProof_75 (M : Type) [Fintype M] {Q : Type} [Fintype Q] (q : Q → EuclideanPlane) (c : ℝ) : mvPolynomialMatrix Unit where
  L := Option Q
  X _ := M
  T _ z := if ∀ u v, z u = z v then 1 else 0
  d o := o.elim 0 q
  wt _ _ := 0
  finsuppStrictBound := c

private theorem vleftLeMul_2 {V : Type} [Fintype V] (y : V → EuclideanPlane) (c : EuclideanPlane) {R : ℝ} (hR : 0 ≤ R)
    (h : ∀ v, ‖y v‖ ≤ R) : Vleft (fun v => y v + c) ≤ Real.pi * R := by
  rw [vleftIdentity_3]
  refine (vleftBound_2 y (fun _ => 0) hR fun v => ?_).trans ?_
  · rw [dist_zero_right]; exact h v
  · rw [vleftEqZero, zero_add]

theorem elimLeR {M Q : Type} [Fintype M] [Fintype Q] {q : Q → EuclideanPlane} {R : ℝ} (hR : 0 ≤ R)
    (hq : ∀ p, ‖q p‖ ≤ R) (c : ℝ) (l) : ‖(elimInProof_75 M q c).d l‖ ≤ R := by
  rcases l with _ | p
  · simpa [elimInProof_75] using hR
  · exact hq p

theorem elimLeExp {M Q : Type} [Fintype M] [Nonempty M] [Fintype Q] {q : Q → EuclideanPlane} {R : ℝ}
    (hR : 0 ≤ R) (hq : ∀ p, ‖q p‖ ≤ R) (c : ℝ) (hG : 0 < G) :
    (evalEqZero s (elimInProof_75 M q c) (elimInProof_75 M q c)).ex F G ≤
      Real.exp ((2 * c + 2 * Real.pi * R * Real.log (Fintype.card M)) / G) := by
  classical
  have hd := elimLeR (M := M) hR hq c
  have h1 : Vleft (fun l => (elimInProof_75 M q c).d l + !₂[0, s]) ≤ Real.pi * R := vleftLeMul_2 _ _ hR hd
  have h2 : Vleft (elimInProof_75 M q c).d ≤ Real.pi * R := by simpa using vleftLeMul_2 _ 0 hR hd
  have himgImpl : (evalEqZero s (elimInProof_75 M q c) (elimInProof_75 M q c)).ZXCondition
      (((kroneckerMapTraceEnd.mvPolynomialIdentity M fun l => (elimInProof_75 M q c).d l + !₂[0, s]).mul (kroneckerMapTraceEnd.mvPolynomialIdentity M (elimInProof_75 M q c).d)).up
        (2 * c)) := by
    refine kroneckerMapTraceEnd.ZXCondition.locComapSubmodule id (fun _ => rfl) (fun _ _ => 1)
      (fun v => Sum.rec (fun _ => id) (fun _ => id) v) (fun z => ?_) (fun z _ => ?_)
    · rw [inlIdentity_58, Fintype.sum_unique]
      simp only [prod_const_one, one_mul]
      rfl
    · rw [logIdentity_142 (t := elimInProof_75 M q c) (u := elimInProof_75 M q c) (fun _ _ => rfl) (fun _ _ => rfl), kroneckerMapTraceEnd.supportLeUniv,
        sum_eq_zero fun v _ => ?_]
      · simp [elimInProof_75, kroneckerMapTraceEnd.up, kroneckerMapTraceEnd.mul, kroneckerMapTraceEnd.mvPolynomialIdentity] <;> linarith
      · rcases v <;> rfl
  refine (kroneckerMapTraceEnd.ZXCondition.sumLeCard F himgImpl hG).trans ?_
  rw [kroneckerMapTraceEnd.expIdentity_8, kroneckerMapTraceEnd.mulIdentity_46]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul (expBound_123 F M _ hG h1) (expBound_123 F M _ hG h2)
    (kroneckerMapTraceEnd.valueNonneg_16 F G _) (Real.exp_pos _).le) (Real.exp_pos _).le).trans_eq ?_
  rw [← Real.exp_add, ← Real.exp_add]
  congr 1
  ring

theorem comapSubmoduleIdentity_34 (e : B ≃ A) (t u : mvPolynomialMatrix A) :
    (evalEqZero s (t.comapSubmodule e) (u.comapSubmodule e)).ex F G = (evalEqZero s t u).ex F G := by
  rw [← adjoinIdentityIdentity F s G (t.comapSubmodule e) (u.comapSubmodule e), ← adjoinIdentityIdentity F s G t u]
  exact comapSubmoduleIdentity_15 F e s G (fun _ => t) (fun _ => u) 1

private theorem productSubmodulesGtSucc {q : ℕ} {M : Fin (q + 1) → Type} {e : ∀ i, mvPolynomialMatrix (M i)}
    {ψ : ∀ i, M i → ∀ l, (e i).X l} (h : ∀ i, ImpCongrRightData (e i) (ψ i)) :
    (mvPolynomialMatrix.productSubmodules e).ZXCondition (((e 0).mul (mvPolynomialMatrix.productSubmodules fun i : Fin q => e i.succ)).comapSubmodule
      (Fin.consEquiv M).symm) := by
  refine zXCondition_3 (ImpCongrRightData.productSubmodules h) ((ImpCongrRightData.mul (h 0) (ImpCongrRightData.productSubmodules fun i => h i.succ)).comapSubmodule _) ?_ ?_
    (Fin.sum_univ_succ _).le
  · rintro ⟨i, l⟩
    right
    revert l
    exact Fin.cases (fun l => ⟨Sum.inl l, rfl⟩) (fun j l => ⟨Sum.inr ⟨j, l⟩, rfl⟩) i
  · rintro ⟨i, l⟩ β β' H
    revert l
    exact Fin.cases (fun l H => H (Sum.inl l) rfl) (fun j l H => H (Sum.inr ⟨j, l⟩) rfl) i

theorem productSubmodulesLeProd (hs : 0 ≤ s) (hG : 0 < G) {q : ℕ} {M : Fin q → Type} [∀ i, Fintype (M i)]
    {t u : ∀ i, mvPolynomialMatrix (M i)} {ψ : ∀ i, M i → ∀ l, (t i).X l} {ψ' : ∀ i, M i → ∀ l, (u i).X l}
    (ht : ∀ i, ImpCongrRightData (t i) (ψ i)) (hu : ∀ i, ImpCongrRightData (u i) (ψ' i)) :
    (evalEqZero s (mvPolynomialMatrix.productSubmodules t) (mvPolynomialMatrix.productSubmodules u)).ex F G ≤ ∏ i, (evalEqZero s (t i) (u i)).ex F G := by
  induction q with
  | zero =>
    haveI : Nonempty (∀ i : Fin 0, M i) := ⟨fun i => i.elim0⟩
    have hp : ∀ {e : ∀ i, mvPolynomialMatrix (M i)} {φ : ∀ i, M i → ∀ l, (e i).X l},
        (∀ i, ImpCongrRightData (e i) (φ i)) → (mvPolynomialMatrix.productSubmodules e).ZXCondition (mvPolynomialMatrix.subInProof_9 _) := fun h =>
      zXCondition_3 (ImpCongrRightData.productSubmodules h) (ImpCongrRightData.subInProof_9 _) (fun l => l.1.elim0) (fun l => l.1.elim0)
        (by simp [mvPolynomialMatrix.productSubmodules, mvPolynomialMatrix.subInProof_9])
    rw [Fin.prod_univ_zero]
    exact (kroneckerMapTraceEnd.ZXCondition.sumLeCard F (matrixInProof_132 (hp ht) (hp hu)) hG).trans (oneIdentity_13 F hs G).le
  | succ q ih =>
    rw [Fin.prod_univ_succ]
    refine (kroneckerMapTraceEnd.ZXCondition.sumLeCard F (matrixInProof_132 (productSubmodulesGtSucc ht) (productSubmodulesGtSucc hu)) hG).trans ?_
    rw [comapSubmoduleIdentity_34 F (Fin.consEquiv M).symm, mulIdentity_69 F s G]
    exact mul_le_mul_of_nonneg_left (ih (ht := fun i => ht i.succ) (hu := fun i => hu i.succ))
      (kroneckerMapTraceEnd.valueNonneg_16 F G _)

end ArithmeticProofFramework.FlatRealization.FlatRecTheory
