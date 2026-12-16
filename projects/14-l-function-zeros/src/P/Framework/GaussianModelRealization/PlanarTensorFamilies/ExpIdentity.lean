module

public import P.Framework.GaussianModelRealization.PlanarTensorFamilies.RecLoc
import P.Framework.GaussianModelRealization.PlanarTensorFamilies.Loc

@[expose] public section

open Finset
noncomputable section
namespace ArithmeticProofFramework.FlatRealization
open Flat (Vleft)
variable {A B M ι ι' κ κ' : Type} [Fintype A] [Fintype B] [Fintype M] [Fintype ι] [Fintype ι']
    [Fintype κ] [Fintype κ']
  (F : Flat) {s G R : ℝ}

theorem vleftLeAdd_3 (hs : 0 ≤ s) (t : mvPolynomialMatrix B) (u : mvPolynomialMatrix A) (k : B → A → ℚ) (hR : 0 ≤ R) (ht : ∀ l,
    ‖t.d l‖ ≤ R)
    (hu : ∀ l, ‖u.d l‖ ≤ R) : Vleft (integralIdentityIdentity_2 s t u k).y ≤ s + 4 * R := by
  have hy : ∀ v, dist ((integralIdentityIdentity_2 s t u k).y v) (Sum.elim (fun _ => !₂[0, s]) (fun _ => 0) v) ≤ R := by
    rintro (l | l)
    · simpa [integralIdentityIdentity_2, dist_eq_norm] using ht l
    · simpa [integralIdentityIdentity_2, dist_eq_norm] using hu l
  have h2 : Vleft (Sum.elim (fun _ : t.L => (!₂[0, s] : EuclideanPlane)) fun _ : u.L => (0 : EuclideanPlane)) ≤ Vleft ![(!₂[0,
      s] : EuclideanPlane), 0] :=
    vleftBound _ _ fun v => subset_convexHull ℝ _ (by rcases v with _ | _; exacts [⟨0,
        rfl⟩, ⟨1, rfl⟩])
  rw [vleftEqDist, dist_comm, BlankFlatTheory.distEqT hs] at h2
  have h1 : Vleft (integralIdentityIdentity_2 s t u k).y ≤
      Vleft (Sum.elim (fun _ : t.L => (!₂[0, s] : EuclideanPlane)) fun _ : u.L => (0 : EuclideanPlane)) + Real.pi * R :=
    vleftBound_2 _ _ hR hy
  linarith [mul_le_mul_of_nonneg_right Real.pi_le_four hR]

omit [Fintype A] in
theorem mvPolynomialMatrix.normLeR_3 {a : ι → mvPolynomialMatrix A} (hR : 0 ≤ R) (h : ∀ i l, ‖(a i).d l‖ ≤ R) (o) : ‖(detEqFromCols a).d
    o‖ ≤ R := by
  rcases o with _ | ⟨i, l⟩
  · simpa [mvPolynomialMatrix.detEqFromCols] using hR
  · exact h i l

variable (b : κ → mvPolynomialMatrix A) (a : ι → mvPolynomialMatrix A)

theorem adjoinIdentityEqInl_2 (s : ℝ) (m : Matrix κ ι ℚ) (z) : (adjoinIdentity s b a m).T z =
    m (z (.inl none)) (z (.inr none)) * (adjoinIdentity s b a fun _ _ => 1).T z := by
  simp only [adjoinIdentity, kroneckerMapTraceEnd.up, integralIdentityIdentity_2, Finset.mul_sum]
  refine Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun α _ => ?_
  rcases eq_or_ne (z (.inl none)) β.1 with hb | hb
  · rcases eq_or_ne (z (.inr none)) α.1 with ha | ha
    · rw [hb, ha]; split_ifs <;> ring
    · rw [mvPolynomialMatrix.valueEqZero_88 (z := fun l => z (.inr l)) ha]; ring
  · rw [mvPolynomialMatrix.valueEqZero_88 (z := fun l => z (.inl l)) hb]; ring

theorem adjoinIdentityIdentity_9 (s : ℝ) (m m' : Matrix κ ι ℚ) (T : (∀ v, (adjoinIdentity s b a m).X v) → ℚ)
    (h : ∀ z, m' (z (.inl none)) (z (.inr none)) * (adjoinIdentity s b a fun _ _ => 1).T z = T z) :
    adjoinIdentity s b a m' = (adjoinIdentity s b a m).evalIffShift T := by
  have e : adjoinIdentity s b a m' = (adjoinIdentity s b a m).evalIffShift (adjoinIdentity s b a m').T := rfl
  rw [e]; congr 1; funext z; exact (adjoinIdentityEqInl_2 b a s m' z).trans (h z)

theorem adjoinIdentityEqInl (s : ℝ) (m : Matrix κ ι ℚ) (z) : (adjoinIdentity s b a m).supportLeUniv z =
    (mvPolynomialMatrix.detEqFromCols b).supportLeUniv (fun l => z (.inl l)) + (mvPolynomialMatrix.detEqFromCols a).supportLeUniv (fun l => z (.inr l)) - s * Real.log
        (Fintype.card A) := by
  exact (kroneckerMapTraceEnd.addIdentity_55 _ _ z).trans ((congrArg (· + -(s * Real.log (Fintype.card A)))
    (inlIdentity_5 _ _ _ _ z)).trans (by ring))

theorem adjoinIdentityEqZero : (adjoinIdentity s b a 0).ex F G = 0 := by
  exact kroneckerMapTraceEnd.valueEqZero_84 F G (funext fun z => by rw [adjoinIdentityEqInl_2]; exact zero_mul _)

theorem adjoinIdentityBound_3 (hs : 0 ≤ s) (m : M → Matrix κ ι ℚ) (hR : 0 ≤ R) (hb : ∀ k l, ‖(b k).d l‖ ≤ R)
    (ha : ∀ i l, ‖(a i).d l‖ ≤ R) (hG : s + 4 * R ≤ G) (h0 : 0 < G) :
    (adjoinIdentity s b a (∑ j, m j)).ex F G ≤ ∑ j, (adjoinIdentity s b a (m j)).ex F G := by
  have hV : Vleft (adjoinIdentity s b a 0).y ≤ G := by
    refine le_trans ?_ hG
    exact vleftLeAdd_3 hs _ _ (fun _ _ => 0) hR (mvPolynomialMatrix.normLeR_3 hR hb) (mvPolynomialMatrix.normLeR_3 hR ha)
  have e : adjoinIdentity s b a (∑ j, m j) = (adjoinIdentity s b a 0).evalIffShift (∑ j, (adjoinIdentity s b a (m j)).T) :=
    adjoinIdentityIdentity_9 b a s 0 _ _ fun z =>
      ((congrArg (· * _) (Matrix.sum_apply _ _ _ _)).trans (Finset.sum_mul _ _ _)).trans
        ((Finset.sum_congr rfl fun j _ => (adjoinIdentityEqInl_2 b a s (m j) z).symm).trans (Finset.sum_apply _
            _ _).symm)
  rw [e]
  exact kroneckerMapTraceEnd.hasSumGtFactorial F (adjoinIdentity s b a 0) _ h0 hV

theorem adjoinIdentityBound_8 [Inhabited M] [dec : DecidableEq M] (m : Matrix κ ι ℚ) (ρ : κ → M) (γ : ι
    → M)
    (h : ∀ k i, m k i ≠ 0 → ρ k = γ i) (hs : 0 < s) :
    ∑ μ, (adjoinIdentity s b a fun k i => if ρ k = μ then m k i else 0).ex F s ≤ (adjoinIdentity s b a m).ex F s
        := by
  obtain rfl : dec = fun a b => Classical.propDecidable (a = b) := Subsingleton.elim _ _
  classical
  let c : ∀ v, (adjoinIdentity s b a m).X v → M := fun v => match v with
    | .inl none => fun k => ρ k
    | .inr none => fun i => γ i
    | _ => fun _ => default
  let S : Finset (adjoinIdentity s b a m).V := {.inl none, .inr none}
  have hc : (adjoinIdentity s b a m).ExpMulCondition_2 S c := by
    intro x hx u hu v hvImpl
    have hm := h _ _ (left_ne_zero_of_mul ((adjoinIdentityEqInl_2 b a s m x).symm.trans_ne hx))
    have key : ∀ w ∈ S, w = .inl none ∨ w = .inr none := fun w hw =>
      (Finset.mem_insert.1 hw).imp_right Finset.mem_singleton.1
    rcases key u hu with rfl | rfl <;> rcases key v hvImpl with rfl | rfl
    exacts [rfl, hm, hm.symm, rfl]
  have hV : s ≤ Vleft fun v : S => (adjoinIdentity s b a m).y v := by
    have h2 := vleftBound ![(!₂[0, s] : EuclideanPlane), 0] (fun v : S => (adjoinIdentity s b a m).y v) fun j =>
      subset_convexHull ℝ _ (by
        fin_cases j
        · exact ⟨⟨.inl none, Finset.mem_insert_self _ _⟩, by simp [adjoinIdentity, integralIdentityIdentity_2, kroneckerMapTraceEnd.up, mvPolynomialMatrix.detEqFromCols]⟩
        · exact ⟨⟨.inr none, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩, by simp
            [adjoinIdentity, integralIdentityIdentity_2, kroneckerMapTraceEnd.up, mvPolynomialMatrix.detEqFromCols]⟩)
    rwa [vleftEqDist, dist_comm, BlankFlatTheory.distEqT hs.le] at h2
  refine le_of_eq_of_le (Finset.sum_congr rfl fun μ _ => ?_)
    (kroneckerMapTraceEnd.sumBound_33 F _ S c hc (Finset.mem_insert_self (Sum.inl none) _) hs hV)
  congr 1
  exact adjoinIdentityIdentity_9 b a s m _ _ fun z => by
    have h2 := adjoinIdentityEqInl_2 b a s m z
    split_ifs with c1 c2 c2
    · exact h2.symm
    · exact absurd c1 c2
    · exact absurd c2 c1
    · exact zero_mul _

theorem adjoinIdentityBound_7 (m : Matrix κ ι ℚ) (ρ : κ → ℕ) (γ : ι → ℕ) (e : ℕ) (h : ∀ k i, m k i ≠ 0 →
    e ≤ ρ k + γ i)
    (hG : 0 < G) : (adjoinIdentity s b a fun k i => if ρ k + γ i = e then m k i else 0).ex F G ≤ (adjoinIdentity s
        b a m).ex F G := by
  let g : ∀ v, (adjoinIdentity s b a m).X v → ℕ := fun v => match v with
    | .inl none => fun k => ρ k
    | .inr none => fun i => γ i
    | _ => fun _ => 0
  have hg : ∀ x : (∀ v, (adjoinIdentity s b a m).X v), ∑ v, g v (x v) = ρ (x (.inl none)) + γ (x (.inr
      none)) := by
    intro x
    erw [Fintype.sum_sum_type, Fintype.sum_option, Fintype.sum_option]
    simp [g]
  have hD := BlankFlatTheory.sumIdentity_103 (adjoinIdentity s b a m) g e fun x hx => by
    rw [hg]; rw [adjoinIdentityEqInl_2] at hx; exact h _ _ (left_ne_zero_of_mul hx)
  have e' : adjoinIdentity s b a (fun k i => if ρ k + γ i = e then m k i else 0) =
      (adjoinIdentity s b a m).evalIffShift fun x => if ∑ v, g v (x v) = e then (adjoinIdentity s b a m).T x else 0 :=
    adjoinIdentityIdentity_9 b a s m _ _ fun z => by
      have h1 := hg z
      have h2 := adjoinIdentityEqInl_2 b a s m z
      simp only [h1]
      split_ifs
      exacts [h2.symm, zero_mul _]
  rw [e']; exact kroneckerMapTraceEnd.TotalDegreeTopCondition.sumLeCard F hD hG

omit [Fintype A] in
theorem mvPolynomialMatrix.addIdentity_224 (c : ℝ) (z) : (detEqFromCols fun i => (a i).up c).supportLeUniv z = (detEqFromCols a).supportLeUniv z + c := by
  classical
  simp only [mvPolynomialMatrix.supportLeUniv]
  have h : ∀ l, (detEqFromCols fun i => (a i).up c).wt l (z l) = (detEqFromCols a).wt l (z l) + if l = none then c
      else 0 := by
    rintro (_ | _) <;> simp [mvPolynomialMatrix.detEqFromCols, mvPolynomialMatrix.up]
  have hc : (∑ l : (detEqFromCols fun i => (a i).up c).L, if l = none then c else 0) = c := by
    erw [Fintype.sum_option]; simpa using fun h => (h rfl).elim
  rw [Finset.sum_congr rfl fun l _ => h l, Finset.sum_add_distrib, hc]
  simp [mvPolynomialMatrix.detEqFromCols]
  rfl

theorem adjoinIdentityEqExp (m : Matrix κ ι ℚ) (c c' : ℝ) :
    (adjoinIdentity s (fun k => (b k).up c) (fun i => (a i).up c') m).ex F G =
      Real.exp ((c + c') / G) * (adjoinIdentity s b a m).ex F G := by
  have ht : ∀ x, (((adjoinIdentity s b a m).up (c + c')).leftInvSourceEq ((adjoinIdentity s b a m).up (c + c')).y
      (fun v x => (adjoinIdentity s (fun k => (b k).up c) (fun i => (a i).up c') m).wt v x)
      (adjoinIdentity s (fun k => (b k).up c) (fun i => (a i).up c') m).finsuppStrictBound).supportLeUniv x =
        ((adjoinIdentity s b a m).up (c + c')).supportLeUniv x := by
    intro x
    refine (adjoinIdentityEqInl (fun k => (b k).up c) (fun i => (a i).up c') s m x).trans ?_
    refine Eq.trans ?_ (kroneckerMapTraceEnd.addIdentity_55 (adjoinIdentity s b a m) (c + c') x).symm
    refine Eq.trans ?_ (congrArg (· + (c + c')) (adjoinIdentityEqInl b a s m x).symm)
    erw [mvPolynomialMatrix.addIdentity_224, mvPolynomialMatrix.addIdentity_224]
    have key : ∀ P Q : ℝ, P + c + (Q + c') - s * Real.log (Fintype.card A) =
        P + Q - s * Real.log (Fintype.card A) + (c + c') := fun P Q => by ring
    exact key _ _
  exact (kroneckerMapTraceEnd.zXConditionEq F G _ _ _ ht).trans (kroneckerMapTraceEnd.expIdentity_8 F _ _)

theorem adjoinIdentityZXCondition (m : Matrix κ ι ℚ) (e : ι' ≃ ι) (f : κ' ≃ κ) :
    (adjoinIdentity s b a m).ZXCondition (adjoinIdentity s (b ∘ f) (a ∘ e) (m.submatrix f e)) := by
  classical
  have hl : integralIdentityIdentity_2 s (mvPolynomialMatrix.detEqFromCols b) (mvPolynomialMatrix.detEqFromCols a) (fun β α => if β.2 = α.2 then m β.1 α.1 else 0) =
      integralIdentityIdentity_2 s ((mvPolynomialMatrix.detEqFromCols b).comapSubmodule (Prod.map f id)) ((mvPolynomialMatrix.detEqFromCols a).comapSubmodule (Prod.map e id))
        (fun β α => if β.2 = α.2 then m.submatrix f e β.1 α.1 else 0) := by
    symm; apply comapSubmoduleIdentity_10; intro g
    refine Fintype.sum_equiv (Equiv.prodCongr f (Equiv.refl A)) _ _ fun β => ?_
    exact Fintype.sum_equiv (Equiv.prodCongr e (Equiv.refl A)) _ _ fun α => rfl
  unfold adjoinIdentity; rw [hl]
  exact kroneckerMapTraceEnd.ZXCondition.up (kroneckerMapTraceEnd.MatrixTranslateIsSymmPhaseCases.evalDistinct (shiftUncurry (mvPolynomialMatrix.comapSubmoduleGt b f) (mvPolynomialMatrix.comapSubmoduleGt a e) _)) _

theorem adjoinIdentityIdentity_2 (m : Matrix κ ι ℚ) (e : ι' ≃ ι) (f : κ' ≃ κ) :
    (adjoinIdentity s (b ∘ f) (a ∘ e) (m.submatrix f e)).ex F G = (adjoinIdentity s b a m).ex F G := by
  have h := adjoinIdentityZXCondition (b ∘ f) (a ∘ e) (s := s) (m.submatrix f e) e.symm f.symm
  simp [Function.comp_assoc, Matrix.submatrix_submatrix] at h
  exact kroneckerMapTraceEnd.notNotIteTrueEq F G h (adjoinIdentityZXCondition b a m e f)

theorem adjoinIdentityBound_2 (a' : ι' → mvPolynomialMatrix A) (m : Matrix κ ι ℚ) (q : Matrix ι ι' ℚ)
    (h : ∀ i i', q i i' ≠ 0 → (a' i').ZXCondition (a i)) (hR : 0 ≤ R) (ha : ∀ i l, ‖(a i).d l‖ ≤ R) (hG :
        0 < G) :
    (adjoinIdentity s b a' (m * q)).ex F G ≤
      (adjoinIdentity s b a m).ex F G * Real.exp (Real.pi * R * Real.log (Fintype.card (ι × ι')) / G) := by
  classical
  simp only [adjoinIdentity, kroneckerMapTraceEnd.expIdentity_8]
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left (le_of_eq_of_le ?_ (sumLeExp_2 F s _ a a' q h
    (fun (β : κ × A) (α : ι × A) => if β.2 = α.2 then m β.1 α.1 else 0) hR ha hG)) (Real.exp_pos
        _).le
  congr 2; funext β α; split_ifs <;> simp [Matrix.mul_apply, *]

theorem adjoinIdentityBound_6 (b' : κ' → mvPolynomialMatrix A) (m : Matrix κ ι ℚ) (p : Matrix κ' κ ℚ)
    (h : ∀ k' k, p k' k ≠ 0 → (b' k').ZXCondition (b k)) (hR : 0 ≤ R) (hb : ∀ k l, ‖(b k).d l‖ ≤ R) (hG :
        0 < G) :
    (adjoinIdentity s b' a (p * m)).ex F G ≤
      (adjoinIdentity s b a m).ex F G * Real.exp (Real.pi * R * Real.log (Fintype.card (κ × κ')) / G) := by
  classical
  simp only [adjoinIdentity, kroneckerMapTraceEnd.expIdentity_8, addZeroFinCasesGt F G s (mvPolynomialMatrix.detEqFromCols b'), addZeroFinCasesGt F G s (mvPolynomialMatrix.detEqFromCols b)]
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left (le_of_eq_of_le ?_ (sumLeExp_2 F (-s) _ b b' (fun k k' => p k'
      k)
    (fun k k' hp => h k' k hp) (fun (α : ι × A) (β : κ × A) => if β.2 = α.2 then m β.1 α.1 else 0)
        hR hb hG))
    (Real.exp_pos _).le
  congr 2; funext α β; split_ifs <;> simp [Matrix.mul_apply, mul_comm, *]

open Classical in
private theorem adjoinIdentityEqComapSubmodule (k : κ) (i : ι) (c : ℚ) : adjoinIdentity s b a (Matrix.single k i c) =
    (integralIdentityIdentity_2 s ((mvPolynomialMatrix.detEqFromCols b).comapSubmodule (Prod.mk k)) ((mvPolynomialMatrix.detEqFromCols a).comapSubmodule (Prod.mk i)) fun β α =>
      c * if β = α then 1 else 0).up (-(s * Real.log (Fintype.card A))) := by
  unfold adjoinIdentity
  congr 1
  symm
  apply comapSubmoduleIdentity_10
  intro f
  simp only [Fintype.sum_prod_type, Matrix.single_apply, ite_mul, zero_mul, ite_and]
  rw [Fintype.sum_eq_single k fun x hx => by simp [Ne.symm hx]]
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [Fintype.sum_eq_single i fun x hx => by simp [Ne.symm hx]]
  simp [Finset.sum_ite_eq]

open Classical in
theorem adjoinIdentityMatrix_2 (k : κ) (i : ι) (c : ℚ) : (adjoinIdentity s b a (Matrix.single k i c)).ZXCondition (evalEqZero
    s (b k) (a i)) := by
  rw [adjoinIdentityEqComapSubmodule]
  exact kroneckerMapTraceEnd.ZXCondition.up (kroneckerMapTraceEnd.ZXCondition.trans (zXConditionGt _ _ _ _ _)
    (kroneckerMapTraceEnd.MatrixTranslateIsSymmPhaseCases.evalDistinct (shiftUncurry (mvPolynomialMatrix.comapSubmoduleLoc b k) (mvPolynomialMatrix.comapSubmoduleLoc a i) _))) _

open Classical in
theorem zXConditionAdjoinIdentity (k : κ) (i : ι) : (evalEqZero s (b k) (a i)).ZXCondition (adjoinIdentity s b a (Matrix.single
    k i 1)) := by
  rw [adjoinIdentityEqComapSubmodule]
  simp only [one_mul]
  exact kroneckerMapTraceEnd.ZXCondition.up (kroneckerMapTraceEnd.MatrixTranslateIsSymmPhaseCases.evalDistinct (shiftUncurry (mvPolynomialMatrix.locComapSubmodule_2 b k) (mvPolynomialMatrix.locComapSubmodule_2 a i) _)) _

theorem adjoinIdentityLeSum (hs : 0 ≤ s) (m : Matrix κ ι ℚ) (hR : 0 ≤ R) (hb : ∀ k l, ‖(b k).d l‖ ≤
    R)
    (ha : ∀ i l, ‖(a i).d l‖ ≤ R) (hG : s + 4 * R ≤ G) (h0 : 0 < G) :
    (adjoinIdentity s b a m).ex F G ≤ ∑ k, ∑ i, (evalEqZero s (b k) (a i)).ex F G := by
  classical
  have hm : m = ∑ p : κ × ι, Matrix.single p.1 p.2 (m p.1 p.2) := by
    rw [Fintype.sum_prod_type]; exact Matrix.matrix_eq_sum_single m
  calc (adjoinIdentity s b a m).ex F G
      ≤ ∑ p : κ × ι, (adjoinIdentity s b a (Matrix.single p.1 p.2 (m p.1 p.2))).ex F G := by
        conv_lhs => rw [hm]
        exact adjoinIdentityBound_3 F b a hs _ hR hb ha hG h0
    _ ≤ ∑ p : κ × ι, (evalEqZero s (b p.1) (a p.2)).ex F G :=
        Finset.sum_le_sum fun p _ => kroneckerMapTraceEnd.ZXCondition.sumLeCard F (adjoinIdentityMatrix_2 b a p.1 p.2 _) h0
    _ = _ := Fintype.sum_prod_type _

theorem expIdentity_42 (t u : mvPolynomialMatrix A) (c c' : ℝ) :
    (evalEqZero s (t.up c) (u.up c')).ex F G = Real.exp ((c + c') / G) * (evalEqZero s t u).ex F G := by
  simp only [evalEqZero, addIdentity_217, kroneckerMapTraceEnd.expIdentity_8]; ring

end ArithmeticProofFramework.FlatRealization
