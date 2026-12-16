module

public import P.Framework.GaussianModelRealization.PlanarTensorFamilies.ExpMulReflTransGen
public import P.Framework.GaussianModelRealization.TaggedFunctionalRealization.Reindex
import P.Framework.GaussianModelRealization.PlanarTensorFamilies.ScalarColumnImage2
import P.Framework.GaussianModelRealization.PlanarTensorFamilies.AddIdentity

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace ArithmeticProofFramework.FlatRealization

variable {A B ι κ : Type} [Fintype A] [Fintype B] [Fintype ι] [Fintype κ] (F : Flat)

namespace mvPolynomialMatrix
section
theorem valueNonneg_30 (e : mvPolynomialMatrix A) : 0 ≤ e.idealMembership := Real.iSup_nonneg fun _ => norm_nonneg _
theorem normBoundInProof_6 (e : mvPolynomialMatrix A) (l) : ‖e.d l‖ ≤ e.idealMembership := le_ciSup (f := fun l => ‖e.d l‖)
    (Finite.bddAbove_range _) l
theorem maxIdentity_4 (e : mvPolynomialMatrix A) (e' : mvPolynomialMatrix B) : (e.mul e').idealMembership = max e.idealMembership e'.idealMembership := le_antisymm
    (Real.iSup_le (Sum.forall.2 ⟨fun l => (normBoundInProof_6 e l).trans (le_max_left _ _),
    fun l => (normBoundInProof_6 e' l).trans (le_max_right _ _)⟩) ((valueNonneg_30 e).trans (le_max_left _ _)))
    (max_le (Real.iSup_le (fun l => normBoundInProof_6 (e.mul e') (.inl l)) (valueNonneg_30 _))
      (Real.iSup_le (fun l => normBoundInProof_6 (e.mul e') (.inr l)) (valueNonneg_30 _)))
theorem productSubmodulesLeSum {P : Type} [Fintype P] {A : P → Type} (e : ∀ p, mvPolynomialMatrix (A p)) : (productSubmodules e).idealMembership ≤ ∑ p, (e
    p).idealMembership := by
  have h0 : ∀ p, 0 ≤ (e p).idealMembership := fun p => Real.iSup_nonneg fun _ => norm_nonneg _
  refine Real.iSup_le (fun l => ?_) (sum_nonneg fun p _ => h0 p)
  have h1 : ‖(e l.1).d l.2‖ ≤ (e l.1).idealMembership := le_ciSup (f := fun l' => ‖(e l.1).d l'‖)
      (Finite.bddAbove_range _) l.2
  exact h1.trans (single_le_sum (f := fun p => (e p).idealMembership) (fun p _ => h0 p) (mem_univ l.1))
theorem evalIffEqMul_3 (e : mvPolynomialMatrix A) {t : ℝ} (ht : 0 ≤ t) : (e.evalIff t).idealMembership = t * e.idealMembership := by
  simp only [idealMembership, evalIff, norm_smul, Real.norm_of_nonneg ht]
  exact (Real.mul_iSup_of_nonneg ht _).symm
theorem iSupCongrEuclideanSpaceEq (e : mvPolynomialMatrix A) : e.matrixGeneralLinearGroup.idealMembership = e.idealMembership := by simp [idealMembership, matrixGeneralLinearGroup, recInProof_2,
    EuclideanSpace.norm_eq]
omit [Fintype A] in
private theorem inrLoc (e : mvPolynomialMatrix A) : e.CramerGeneratesSolutionsGlobalData e := fun l => .inr ⟨l, rfl⟩
omit [Fintype A] in
private theorem locInProof_58 (e : mvPolynomialMatrix A) : e.Loc e :=
  Loc.locInProof_10 id (fun l' _ _ hx => hx l' rfl) (fun _ => 1) (submonoidMembership 1) (fun _ _ => (one_mul
      _).symm)
    fun _ _ _ => le_rfl
omit [Fintype A] [Fintype B] in
private theorem impRightInl {e e' : mvPolynomialMatrix A} {f f' : mvPolynomialMatrix B} (h : e.CramerGeneratesSolutionsGlobalData e') (h' : f.CramerGeneratesSolutionsGlobalData f') :
    (e.mul f).CramerGeneratesSolutionsGlobalData (e'.mul f') :=
  Sum.forall.2 ⟨fun l => (h l).imp_right fun ⟨l', h⟩ => ⟨.inl l', h⟩,
    fun l => (h' l).imp_right fun ⟨l', h⟩ => ⟨.inr l', h⟩⟩
omit [Fintype A] [Fintype B] in
private theorem locInProof_23 {e e' : mvPolynomialMatrix A} {f f' : mvPolynomialMatrix B} (h : e.Loc e') (h' : f.Loc f') :
    (e.mul f).Loc (e'.mul f') := by
  obtain ⟨K, hK, hT, hw⟩ := h; obtain ⟨K', hK', hT', hw'⟩ := h'
  refine ⟨fun x x' => K (fun l => x (.inl l)) (fun l => x' (.inl l)) * K' (fun l => x (.inr l))
      (fun l => x' (.inr l)),
    mulMemSubmonoid (submonoidMembership_2 hK id _ _ (fun v _ _ hx => hx (.inl v) rfl) (fun v _ _ hx => hx (.inl v)
        rfl))
      (submonoidMembership_2 hK' id _ _ (fun v _ _ hx => hx (.inr v) rfl) (fun v _ _ hx => hx (.inr v) rfl)),
    fun ω x => ?_, fun ω x x' h0 h1 => ?_⟩
  · exact (congrArg₂ (· * ·) (hT ω.1 _) (hT' ω.2 _)).trans ((inlEqSum (X := (e'.mul f').X)
      (fun y => K _ y * e'.T ω.1 y) fun y => K' _ y * f'.T ω.2 y).symm.trans
        (sum_congr rfl fun _ _ => mul_mul_mul_comm _ _ _ _))
  · rw [inlIdentity_4, inlIdentity_4]
    exact add_le_add (hw ω.1 _ _ (left_ne_zero_of_mul h0) (left_ne_zero_of_mul h1))
      (hw' ω.2 _ _ (right_ne_zero_of_mul h0) (right_ne_zero_of_mul h1))
omit [Fintype A] in
theorem ZXCondition.reflImpl (e : mvPolynomialMatrix A) : e.ZXCondition e := Relation.ReflTransGen.refl
omit [Fintype A] in
theorem ZXCondition.trans {e e' e'' : mvPolynomialMatrix A} (h : e.ZXCondition e') (h' : e'.ZXCondition e'') : e.ZXCondition e'' :=
    Relation.ReflTransGen.trans h h'
theorem ZXCondition.locComapSubmodule {e e' : mvPolynomialMatrix A} (h : e'.L → e.L) (hd : ∀ l, e'.d l = e.d (h l))
    (hn : ∀ l, e.d l = 0 ∨ ∃ l', e'.d l' = e.d l) (f : ∀ l, e.X l → ℚ) (r : ∀ l, e.X (h l) → e'.X l)
    (hT : ∀ ω z, e.T ω z = (∏ l, f l (z l)) * e'.T ω fun l => r l (z (h l)))
    (hw : ∀ ω z, e.T ω z ≠ 0 → e.supportLeUniv z ≤ e'.supportLeUniv fun l => r l (z (h l))) : e.ZXCondition e' := by
  refine .single (locIff.2 ⟨hn, Loc.locInProof_10 (fun x l => r l (x (h l))) ?_ (fun x => ∏ l, f l (x
      l)) ?_ hT hw⟩)
  · intro l' x₁ x₂ hx; rw [hx (h l') (hd l').symm]
  · exact prodMemSubmonoid _ fun l _ => ProdCoeSortCondition.zModIff (z := e.d l) fun x₁ x₂ _ _ h1 _ => by rw [h1 l rfl]
theorem ZXCondition.comapSubmodule {e e' : mvPolynomialMatrix A} (h : e.ZXCondition e') (f : B → A) : (e.comapSubmodule f).ZXCondition (e'.comapSubmodule f) :=
    h.lift (·.comapSubmodule f) fun _ _ ho ⟨K, hK, hT, hw⟩ => ⟨ho, K, hK, fun ω => hT (f ω), fun ω => hw (f
    ω)⟩
theorem ZXCondition.up {e e' : mvPolynomialMatrix A} (h : e.ZXCondition e') {c c' : ℝ} (hc : c ≤ c') : (e.up c).ZXCondition (e'.up c') :=
    (h.lift (·.up c) fun _ _ ho ⟨K, hK, hT, hw⟩ => ⟨ho, K, hK, hT, fun ω x x' h1 h2 => by
    simpa [addIdentity_55] using hw ω x x' h1 h2⟩).trans (.single (locIff.2 ⟨inrLoc _, Loc.locInProof_10 id
      (fun l' _ _ hx => hx l' rfl) (fun _ => 1) (submonoidMembership 1) (fun _ _ => (one_mul _).symm)
      fun _ x _ => by
        exact (addIdentity_55 e' c x).trans_le ((by linarith : e'.supportLeUniv x + c ≤ e'.supportLeUniv x + c').trans_eq
            (addIdentity_55 e' c' x).symm)⟩))
theorem ZXCondition.mul {e e' : mvPolynomialMatrix A} {f f' : mvPolynomialMatrix B} (h : e.ZXCondition e') (h' : f.ZXCondition f') : (e.mul f).ZXCondition
    (e'.mul f') := (h.lift (·.mul f) fun _ _ ho hl => ⟨impRightInl ho (inrLoc f), locInProof_23 hl
    (locInProof_58 f)⟩).trans
    (h'.lift (e'.mul ·) fun _ _ ho hl => ⟨impRightInl (inrLoc e') ho, locInProof_23 (locInProof_58 e') hl⟩)
theorem ZXCondition.matrixGeneralLinearGroup {e e' : mvPolynomialMatrix A} (h : e.ZXCondition e') : e.matrixGeneralLinearGroup.ZXCondition e'.matrixGeneralLinearGroup := h.lift (·.matrixGeneralLinearGroup) fun _ _ ho
    ⟨K, hK, hT, hw⟩ => ⟨fun l => (ho l).imp
    (fun h => (congrArg recInProof_2 h).trans valueEqZero_258) fun ⟨l', h⟩ => ⟨l', congrArg recInProof_2 h⟩, K,
      submonoidMembership_2 hK recInProof_2 id id (fun v _ _ hx => hx v rfl) (fun v _ _ hx => hx v rfl), hT, hw⟩
theorem ZXCondition.evalIff {e e' : mvPolynomialMatrix A} (h : e.ZXCondition e') {t : ℝ} (ht : 0 ≤ t) : (e.evalIff t).ZXCondition (e'.evalIff t)
    := h.lift (·.evalIff t) fun e₁ e₂ ho ⟨K, hK, hT, hw⟩ => ⟨fun l => (ho l).imp
    (fun h => (congrArg (t • ·) h).trans (smul_zero t)) fun ⟨l', h⟩ => ⟨l', congrArg (t • ·) h⟩, K,
      submonoidMembership_2 hK (t • ·) id id (fun v _ _ hx => hx v rfl) (fun v _ _ hx => hx v rfl), hT,
        fun ω x x' h1 h2 => (evalIffEqMul_5 e₁ t x).trans_le ((mul_le_mul_of_nonneg_left (hw ω x x' h1
            h2) ht).trans_eq
          (evalIffEqMul_5 e₂ t x').symm)⟩

private theorem mulOneHp (e : mvPolynomialMatrix A) (hd : ∀ l, e.d l = 0) (hw : ∀ x, e.supportLeUniv x = 0) (φ : (∀ l,
    e.X l) ≃ A)
    (hT : ∀ ω x, e.T ω x = aevalIdentity_3 (φ x = ω)) : e.MvPolynomialLenData := by
  refine ⟨.single (locIff.2 ⟨fun l => .inl (hd l), Loc.locInProof_10 (fun x _ => φ x) (fun _ x₁ x₂ hx
      => ?_)
    (fun _ => 1) (submonoidMembership 1) (fun ω x => by rw [hT, one_mul]; rfl) fun _ x _ => by rw [hw]; simp
        [supportLeUniv, subInProof_9]⟩),
    .single (locIff.2 ⟨fun _ => .inl rfl, Loc.locInProof_10 (fun z => φ.symm (z ())) (fun l' z₁ z₂ hz
        => ?_)
      (fun _ => 1) (submonoidMembership 1) (fun ω z => by rw [hT, one_mul]; erw [φ.apply_symm_apply]; rfl)
        fun _ z _ => by rw [hw]; simp [supportLeUniv, subInProof_9]⟩)⟩
  · rw [funext fun l => hx l (by simp [hd, subInProof_9])]
  · rw [hz () (by simp [hd, subInProof_9])]

theorem inlInr_58 : ((subInProof_9 A).mul (subInProof_9 B)).MvPolynomialLenData := mulOneHp _ (Sum.forall.2 ⟨fun _ =>
    rfl, fun _ => rfl⟩)
    (fun _ => by simp only [supportLeUniv]; rw [sum_eq_zero fun l _ => by cases l <;> rfl]; simp [mul, subInProof_9])
    ⟨fun x => (x (.inl ()), x (.inr ())), fun p => Sum.rec (fun _ => p.1) (fun _ => p.2),
      fun x => funext (Sum.forall.2 ⟨fun _ => rfl, fun _ => rfl⟩), fun _ => rfl⟩ fun ω x => by
    show _ = aevalIdentity_3 ((x (.inl ()), x (.inr ())) = ω)
    simp only [mul, subInProof_9, aevalIdentity_3, Prod.ext_iff]; split_ifs <;> simp_all [Prod.ext_iff]
theorem productSubmodulesGt_2 {P : Type} [Fintype P] [DecidableEq P] (A : P → Type) [∀ p, Fintype (A p)] :
    (productSubmodules fun p => subInProof_9 (A p)).MvPolynomialLenData := mulOneHp _ (fun _ => rfl) (fun _ => by simp [supportLeUniv, productSubmodules,
             subInProof_9])
    ⟨fun x p => x ⟨p, ()⟩, fun a l => a l.1, fun _ => rfl, fun _ => rfl⟩
    fun ω x => by
      show _ = aevalIdentity_3 ((fun p => x ⟨p, ()⟩) = ω); simp only [productSubmodules, subInProof_9, aevalIdentity_3, prod_boole]
      congr 1; exact propext ⟨fun h => funext fun i => h i (mem_univ i), fun h i _ => congrFun h i⟩
theorem addZeroSumConstZero : (subInProof_9 A).matrixGeneralLinearGroup.MvPolynomialLenData := mulOneHp _ (fun _ => valueEqZero_258) (fun _ => by
    simp [supportLeUniv, matrixGeneralLinearGroup, subInProof_9]) (Equiv.funUnique Unit A)
    fun _ _ => rfl
theorem evalIff_14 (t : ℝ) : ((subInProof_9 A).evalIff t).MvPolynomialLenData := mulOneHp _ (fun _ => smul_zero t)
    (fun _ => by simp [supportLeUniv, evalIff, subInProof_9])
    (Equiv.funUnique Unit A) fun _ _ => rfl
end
end mvPolynomialMatrix

theorem matrixInProof_132 {s : ℝ} {t t' u u' : mvPolynomialMatrix A} (h : t.ZXCondition t') (h' : u.ZXCondition u') : (evalEqZero s t u).ZXCondition
    (evalEqZero s t' u') := (zXCondition_4 h h' _).up _
theorem matrixComapSubmodule {s : ℝ} {b b' : κ → mvPolynomialMatrix A} {a a' : ι → mvPolynomialMatrix A} (h : ∀ k, (b k).ZXCondition (b' k))
    (h' : ∀ i, (a i).ZXCondition (a' i)) (m : Matrix κ ι ℚ) : (adjoinIdentity s b a m).ZXCondition (adjoinIdentity s b' a' m) :=
        (zXCondition_4 (mvPolynomialMatrix.relationReflTransGen h) (mvPolynomialMatrix.relationReflTransGen h') _).up _
theorem comapSubmoduleIdentity_15 (e : B ≃ A) (s G : ℝ) (b : κ → mvPolynomialMatrix A) (a : ι → mvPolynomialMatrix A) (m : Matrix κ ι ℚ) :
    (adjoinIdentity s (fun k => (b k).comapSubmodule e) (fun i => (a i).comapSubmodule e) m).ex F G = (adjoinIdentity s b a m).ex F G
        := by
  unfold adjoinIdentity
  rw [Fintype.card_congr e]
  congr 2
  refine comapSubmoduleIdentity_10 s (mvPolynomialMatrix.detEqFromCols b) (mvPolynomialMatrix.detEqFromCols a) (Prod.map id e) (Prod.map id e) fun f =>
    Fintype.sum_equiv ((Equiv.refl κ).prodCongr e) _ _ fun β =>
      Fintype.sum_equiv ((Equiv.refl ι).prodCongr e) _ _ fun α => ?_
  simp only [Prod.map, id]
  congr 2
  exact propext e.injective.eq_iff.symm
theorem adjoinIdentityIdentity (s G : ℝ) (t u : mvPolynomialMatrix A) :
    (adjoinIdentity s (fun _ : Unit => t) (fun _ : Unit => u) 1).ex F G = (evalEqZero s t u).ex F G := by
  convert kroneckerMapTraceEnd.notNotIteTrueEq F G (adjoinIdentityMatrix_2 (s := s) (fun _ : Unit => t) (fun _ : Unit => u)
      () () 1)
    (zXConditionAdjoinIdentity (s := s) (fun _ : Unit => t) (fun _ : Unit => u) () ()) using 3
  ext ⟨⟩ ⟨⟩; simp
theorem oneIdentity_13 [Nonempty A] {s : ℝ} (hs : 0 ≤ s) (G : ℝ) :
    (evalEqZero s (mvPolynomialMatrix.subInProof_9 A) (mvPolynomialMatrix.subInProof_9 A)).ex F G = 1 := by
  classical
  let y : Unit ⊕ Unit → EuclideanPlane := Sum.elim (fun _ => 0 + !₂[0, s]) fun _ => 0
  have hU (z : Unit ⊕ Unit → A) : (kroneckerMapTraceEnd.mvPolynomialIdentity A y).T z = if z (.inl ()) = z (.inr ()) then 1 else 0 :=
    if_congr ⟨fun h => h _ _, fun h => by rintro (_ | _) (_ | _) <;> simp [h]⟩ rfl rfl
  have hL (c c' : A) : ∑ β, ∑ α, (if β = α then (1 : ℚ) else 0) * (if c = β then 1 else 0) *
      (if c' = α then 1 else 0) = if c = c' then 1 else 0 := by simp [eq_comm]
  have hV : Flat.Vleft y = s := by
    rw [vleftIdentity_2 y ![!₂[0, s], 0] (by simp [y, Set.union_comm]), vleftEqDist]
    simp [EuclideanSpace.norm_eq, Real.sqrt_sq hs]
  have h0 : (kroneckerMapTraceEnd.mvPolynomialIdentity A y).T ≠ 0 := fun h => by
    have := (hU fun _ => Classical.arbitrary A).symm.trans (congrFun h _); simp at this
    exact one_ne_zero this
  rw [evalEqZero, kroneckerMapTraceEnd.expIdentity_8, kroneckerMapTraceEnd.notNotIteTrueEq F G (b := kroneckerMapTraceEnd.mvPolynomialIdentity A y), kroneckerMapTraceEnd.expIdentity_20 F G h0, kroneckerMapTraceEnd.zModEqVleft,
      hV,
    ← Real.exp_add, neg_div, neg_add_cancel, Real.exp_zero]
  all_goals
    refine .locComapSubmodule id (fun _ => rfl) (fun _ _ => 1) (Sum.rec (fun _ => id) fun _ => id)
      (fun z => ?_) fun z _ => by rw [inlIdentity_5]; simp [mvPolynomialMatrix.supportLeUniv, mvPolynomialMatrix.subInProof_9, kroneckerMapTraceEnd.mvPolynomialIdentity, kroneckerMapTraceEnd.supportLeUniv]
  · rw [prod_const_one, one_mul]; exact Eq.symm ((hU _).trans (hL _ _).symm)
  · rw [prod_const_one, one_mul]; exact (hU _).trans (hL _ _).symm
theorem evalIffIdentity_3 (hF : F.IsPositivelyHomogeneous) {t : ℝ} (ht : 0 < t) (s G : ℝ) (b : κ → mvPolynomialMatrix A) (a : ι → mvPolynomialMatrix
    A)
    (m : Matrix κ ι ℚ) : (adjoinIdentity (t * s) (fun k => (b k).evalIff t) (fun i => (a i).evalIff t) m).ex F
        (t * G) =
      (adjoinIdentity s b a m).ex F G := by
  rw [← kroneckerMapTraceEnd.evalIffIdentity_4 F hF (adjoinIdentity s b a m) ht]
  congr 1
  have e : (!₂[0, t * s] : EuclideanPlane) = t • !₂[0, s] := by ext i; fin_cases i <;> simp
  have key {y y' w w' c c'} (hy : y = y') (hw : w = w') (hc : c = c') :
      (adjoinIdentity s b a m).leftInvSourceEq y w c = (adjoinIdentity s b a m).leftInvSourceEq y' w' c' := by subst hy hw hc; rfl
  refine key (funext ?_) (funext ?_) ?_
  · rintro ((_ | l) | (_ | l))
    · show (0 : EuclideanPlane) + !₂[0, t * s] = t • ((0 : EuclideanPlane) + !₂[0, s]); rw [e, smul_add, smul_zero]
    · show t • _ + !₂[0, t * s] = t • (_ + !₂[0, s]); rw [e, smul_add]; rfl
    · exact (smul_zero t).symm
    · rfl
  · rintro ((_ | l) | (_ | l)) <;> first | rfl | exact funext fun o => o.rec (mul_zero t).symm fun
      _ => rfl
  · show 0 + 0 + -(t * s * _) = t * (0 + 0 + -(s * _))
    ring
omit [Fintype A] in
private theorem exactsFlatGt (a : ι → mvPolynomialMatrix A) : (mvPolynomialMatrix.detEqFromCols a).matrixGeneralLinearGroup = mvPolynomialMatrix.detEqFromCols fun i => (a i).matrixGeneralLinearGroup := by
  simp only [mvPolynomialMatrix.detEqFromCols, mvPolynomialMatrix.matrixGeneralLinearGroup]; congr 1; funext o; cases o <;> simp [mvPolynomialMatrix.valueEqZero_258]
theorem transposeIdentity {F F' : Flat} (h : ExpMulCondition F F') (s G : ℝ) (b : κ → mvPolynomialMatrix A) (a : ι → mvPolynomialMatrix A)
    (m : Matrix κ ι ℚ) : (adjoinIdentity s b a m).ex F' G =
      (adjoinIdentity s (fun i => (a i).matrixGeneralLinearGroup) (fun k => (b k).matrixGeneralLinearGroup) m.transpose).ex F G := by
  unfold adjoinIdentity
  rw [kroneckerMapTraceEnd.expIdentity_8, kroneckerMapTraceEnd.expIdentity_8, kroneckerMapTraceEnd.reflTransGenEq h, finCasesAddCommEq, exactsFlatGt, exactsFlatGt, addZeroFinCasesGt, neg_neg]
  congr 3; funext α β; congr 1; exact propext eq_comm
theorem sumBound_51 {s R G : ℝ} (hs : 0 ≤ s) (b : κ → mvPolynomialMatrix A) (a : ι → mvPolynomialMatrix A) (m : Matrix κ ι ℚ)
    (hb : ∀ k, (b k).idealMembership ≤ R) (ha : ∀ i, (a i).idealMembership ≤ R) (hR : 0 ≤ R) (hG : s + 4 * R ≤ G) (h0 : 0 <
        G) :
    (adjoinIdentity s b a m).ex F G ≤ ∑ k, ∑ i, (evalEqZero s (b k) (a i)).ex F G := adjoinIdentityLeSum F b a hs
        m hR (fun k l => (mvPolynomialMatrix.normBoundInProof_6 _ l).trans (hb k))
    (fun i l => (mvPolynomialMatrix.normBoundInProof_6 _ l).trans (ha i)) hG h0

variable {S C R : Type} {𝒜 : S → Type} [∀ σ, Fintype (𝒜 σ)]

theorem existsDataAtToNNReal (𝒰 : Ultrafilter S) {s : ℝ} (hs : 0 < s) (u : C → ∀ σ, mvPolynomialMatrix (𝒜 σ)) (t : R → ∀
    σ, mvPolynomialMatrix (𝒜 σ))
    (hu : TendstoIdealMembershipCondition (𝒰 : Filter S) u) (ht : TendstoIdealMembershipCondition (𝒰 : Filter S) t)
    (hb : ∀ c r, ∃ B : ℝ, ∀ᶠ σ in (𝒰 : Filter S), (evalEqZero s (t r σ) (u c σ)).ex F s ≤ B) :
    ∃ r : CardMonoCondition C R, TagMatrixCondition_3 F 𝒰 s u t r ∧ r.LocSubmoduleCondition_2 := by
  refine RpowSumBoolTheory.existsTagMatrix hs hu ht
    (fun b a m => (ultralimit 𝒰 fun σ => (RpowSumBoolTheory.dataAt s u t b a m σ).ex F s).toNNReal) fun b a m =>
        ?_
  obtain ⟨B, hB⟩ := RpowSumBoolTheory.dataAtLeB hs hu ht hb b a m
  have h := tendstoTendstoGt 𝒰 hB
  unfold RpowSumBoolTheory.subfieldInProof_3
  rwa [Real.coe_toNNReal _ (ge_of_tendsto h (Eventually.of_forall fun σ => kroneckerMapTraceEnd.valueNonneg_16 F s _))]

theorem TagMatrixCondition_3.ackMembership {𝒰 : Filter S} {s : ℝ} {u : C → ∀ σ, mvPolynomialMatrix (𝒜 σ)} {t : R → ∀ σ, mvPolynomialMatrix (𝒜 σ)} {r :
    CardMonoCondition C R}
    (h : TagMatrixCondition_3 F 𝒰 s u t r) (c : C) (k : R) :
    Tendsto (fun σ => (evalEqZero s (t k σ) (u c σ)).ex F s) 𝒰 (𝓝 (r.ackMembership ⟨k, 0⟩ ⟨c, 0⟩)) := by
  have h0 : ∀ {A} (e : mvPolynomialMatrix A), e.up 0 = e := fun e => by cases e; simp [mvPolynomialMatrix.up]
  have := h (fun _ : Unit => ⟨k, 0⟩) (fun _ : Unit => ⟨c, 0⟩) 1
  simp only [mul_zero, neg_zero, h0, adjoinIdentityIdentity] at this
  exact this

theorem TagMatrixCondition_3.congr {𝒰 : Filter S} {s : ℝ} (hs : 0 < s) {u u' : C → ∀ σ, mvPolynomialMatrix (𝒜 σ)} {t t' : R → ∀
    σ, mvPolynomialMatrix (𝒜 σ)}
    {r : CardMonoCondition C R} (h : TagMatrixCondition_3 F 𝒰 s u t r) (hu : ∀ c, ∀ᶠ σ in 𝒰, (u c σ).Eqv (u' c σ))
    (ht : ∀ k, ∀ᶠ σ in 𝒰, (t k σ).Eqv (t' k σ)) : TagMatrixCondition_3 F 𝒰 s u' t' r := by
  intro ι κ _ _ b a m
  refine (h b a m).congr' ?_
  filter_upwards [eventually_all.2 fun i => hu (a i).c, eventually_all.2 fun k => ht (b k).c] with
      σ h1 h2
  exact kroneckerMapTraceEnd.notNotIteTrueEq F s (matrixComapSubmodule (fun k => (h2 k).1.up le_rfl) (fun i => (h1 i).1.up le_rfl)
      m)
    (matrixComapSubmodule (fun k => (h2 k).2.up le_rfl) (fun i => (h1 i).2.up le_rfl) m)

def Tag.tagInProof {C C' : Type} (f : C → C') : Tag C →o Tag C' := ⟨Tag.map f, fun _ _ h => ⟨congrArg f
    h.1, h.2⟩⟩

theorem TagMatrixCondition_3.pull {𝒰 : Filter S} {s : ℝ} {u : C → ∀ σ, mvPolynomialMatrix (𝒜 σ)} {t : R → ∀ σ, mvPolynomialMatrix (𝒜 σ)} {r :
    CardMonoCondition C R}
    (h : TagMatrixCondition_3 F 𝒰 s u t r) {C' R' : Type} (f : C' → C) (g : R' → R) :
    TagMatrixCondition_3 F 𝒰 s (u ∘ f) (t ∘ g) (r.pull (Tag.tagInProof f) (Tag.tagInProof g)) := fun b a m => h (Tag.map g
        ∘ b) (Tag.map f ∘ a) m

theorem TagMatrixCondition_3.matrixGeneralLinearGroup {F F' : Flat} (hm : ExpMulCondition F F') {𝒰 : Filter S} {s : ℝ} {u : C → ∀ σ, mvPolynomialMatrix (𝒜
    σ)}
    {t : R → ∀ σ, mvPolynomialMatrix (𝒜 σ)} {r : CardMonoCondition C R} (h : TagMatrixCondition_3 F 𝒰 s u t r) :
    TagMatrixCondition_3 F' 𝒰 s (fun k σ => (t k σ).matrixGeneralLinearGroup) (fun c σ => (u c σ).matrixGeneralLinearGroup) r.matrixGeneralLinearGroup := by
  intro ι κ _ _ b a m
  rw [PreorderMatrixColTagData.tagIdentity]
  refine (h (Tag.existsCharZeroIsAlgClosed ∘ a) (Tag.existsCharZeroIsAlgClosed ∘ b) m.transpose).congr fun σ => ?_
  rw [transposeIdentity hm]
  simp [Tag.existsCharZeroIsAlgClosed, TagTransposeTransposeTheory.tagEq_3, mvPolynomialMatrix.eIdentity_4, mul_neg]

end ArithmeticProofFramework.FlatRealization
