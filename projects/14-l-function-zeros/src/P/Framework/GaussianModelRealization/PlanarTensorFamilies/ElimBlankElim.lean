module

public import P.Framework.GaussianModelRealization.PlanarTensorFamilies.MvPolynomialEqAeval
public import P.Framework.GaussianModelRealization.PlanarTensorFamilies.ComapSubmodule

@[expose] public section

open Finset
noncomputable section
namespace ArithmeticProofFramework.FlatRealization.BlankFlatTheory
variable {A ι ρ : Type} [Fintype A] [Fintype ι] [Fintype ρ]

open Classical in
@[reducible] def elimBlank (a : ι → mvPolynomialMatrix A) : PostCarrier_2 where
  L := Σ i, (a i).L
  X p := Option ((a p.1).X p.2)
  d p := (a p.1).d p.2
  wt p o := o.elim 0 ((a p.1).wt p.2)
  blank _ := none
  hBlankEqZero _ := rfl

@[reducible] def aevalIdentity_17 (a : ι → mvPolynomialMatrix A) (v : Matrix ρ ι ℚ) : subringInProof_5 (elimBlank a) (ρ × A) where
  O := ι
  Z := Unit
  T i _ k x := v k.1 i * kroneckerMapTraceEnd.recInProof (X := fun i => (a i).X) i ((a i).T k.2) x
  w i := (a i).finsuppStrictBound

def cardOrderEmbOfFin (ρ A : Type) [Fintype A] (c : ℝ) : ρ → mvPolynomialMatrix A := fun _ => (mvPolynomialMatrix.subInProof_9 A).up c

open Classical in
def recInProof_11 (c : ℝ) (k : ρ × A) : ∀ l, (mvPolynomialMatrix.detEqFromCols (cardOrderEmbOfFin ρ A c)).X l :=
  Option.rec k.1 fun p => if p.1 = k.1 then some k.2 else none

theorem injectiveRec (c : ℝ) : Function.Injective (recInProof_11 (ρ := ρ) (A := A) c) := by
  intro k k' h
  have h1 : k.1 = k'.1 := congrFun h none
  have h2 := congrFun h (some ⟨k.1, ()⟩)
  simp [recInProof_11, h1] at h2
  exact Prod.ext h1 (Option.some.inj h2)

theorem recEqOne (c : ℝ) (k : ρ × A) : (mvPolynomialMatrix.detEqFromCols (cardOrderEmbOfFin ρ A c)).T k (recInProof_11 c k) = 1 := by
  classical
  show (if k.1 = k.1 then _ else 0) = 1
  simp only [eq_self, ite_true]
  refine (arithmeticActionIdentity_21 (X := fun r => (cardOrderEmbOfFin ρ A c r).X) (i := k.1) (x := fun _ => k.2) ?_ ?_).trans
    ?_
  · intro j l hj
    simp [recInProof_11, hj]
  · intro l
    simp [recInProof_11]
  · simp [cardOrderEmbOfFin, mvPolynomialMatrix.up, mvPolynomialMatrix.subInProof_9]

theorem jIdentity_5 {c : ℝ} {k : ρ × A} {z} (h : (mvPolynomialMatrix.detEqFromCols (cardOrderEmbOfFin ρ A c)).T k z ≠ 0) :
    z = recInProof_11 c k := by
  classical
  change (if z none = k.1 then _ else 0) ≠ 0 at h
  split_ifs at h with h0
  · obtain ⟨h1, x, h2, h3⟩ := iteNeRightIffExistsNeZeroOfSumNeNe h
    simp [cardOrderEmbOfFin, mvPolynomialMatrix.up, mvPolynomialMatrix.subInProof_9] at h3
    funext l
    rcases l with _ | ⟨r, ⟨⟩⟩
    · exact h0
    · by_cases hr : r = k.1
      · subst hr
        exact (h2 ()).trans ((congrArg some h3).trans (ite_eq_left rfl).symm)
      · exact (h1 r () hr).trans (ite_eq_right hr).symm
  · exact absurd rfl h

private theorem elimEqZero_6 {α : Type} (o : Option α) : o.elim 0 (fun _ => (0 : ℝ)) = 0 := by
  cases o <;> rfl

private theorem recEqX {L O Z K : Type} {X : L → Type} (x : ∀ v, weierstrassCurveSubmodule.evalEqZero_3 O Z K X v) :
    weierstrassCurveSubmodule.recInProof_4 (x .o) (x .z) (x .t) (fun l => x (.hidImpl l)) = x := by
  funext v
  cases v <;> rfl

variable (s c : ℝ) (a : ι → mvPolynomialMatrix A) (v : Matrix ρ ι ℚ)

def adjoinIdentity_16 (i : ι) (k : ρ × A) (x : ∀ l, (elimBlank a).X l) :
    ∀ l, (adjoinIdentity s (cardOrderEmbOfFin ρ A c) a v).X l :=
  Sum.rec (recInProof_11 c k) (Option.rec i x)

theorem adjoinIdentityEqInl_2 (i k x) :
    (adjoinIdentity s (cardOrderEmbOfFin ρ A c) a v).T (adjoinIdentity_16 s c a v i k x) = (aevalIdentity_17 a v).T i () k x := by
  classical
  have hb : ∀ β, β ≠ k →
      (mvPolynomialMatrix.detEqFromCols (cardOrderEmbOfFin ρ A c)).T β (fun l => adjoinIdentity_16 s c a v i k x (.inl l)) = 0 := fun β hβ => by
    by_contra h
    exact hβ (injectiveRec c (a₁ := k) (jIdentity_5 h)).symm
  show ∑ β, ∑ α, _ = _
  rw [Finset.sum_eq_single k (fun β _ hβ => by simp [hb β hβ]) (by simp)]
  rw [Finset.sum_eq_single (i, k.2) ?_ (by simp)]
  · erw [recEqOne, mul_one]
    exact congrArg₂ (· * ·) (ite_eq_left rfl) (ite_eq_left rfl)
  · rintro ⟨j, ω⟩ _ hNeInProof
    by_cases hj : i = j
    · subst hj
      have : k.2 ≠ ω := fun e => hNeInProof (by rw [e])
      simp [this]
    · have : (mvPolynomialMatrix.detEqFromCols a).T (j, ω) (fun l => adjoinIdentity_16 s c a v i k x (.inr l)) = 0 := ite_eq_right hj
      simp [this]

theorem zEqAdjoinIdentity (z) (h : (adjoinIdentity s (cardOrderEmbOfFin ρ A c) a v).T z ≠ 0) :
    ∃ i k x, z = adjoinIdentity_16 s c a v i k x := by
  classical
  obtain ⟨β, -, hβ⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  obtain ⟨α, -, hα⟩ := Finset.exists_ne_zero_of_sum_ne_zero hβ
  have hr := jIdentity_5 (right_ne_zero_of_mul (left_ne_zero_of_mul hα))
  have ha := right_ne_zero_of_mul hα
  change (if z (.inr none) = α.1 then _ else 0) ≠ 0 at ha
  split_ifs at ha with h0
  · refine ⟨α.1, β, fun p => z (.inr (some p)), funext fun l => ?_⟩
    rcases l with l | _ | p
    · exact congrFun hr l
    · exact h0
    · rfl
  · exact absurd rfl ha

theorem adjoinIdentityEqElimBlank (i k x) : (adjoinIdentity s (cardOrderEmbOfFin ρ A c) a v).supportLeUniv (adjoinIdentity_16 s c a v i k x) =
    c + ((a i).finsuppStrictBound + ∑ l, (elimBlank a).wt l (x l)) - s * Real.log (Fintype.card A) := by
  simp only [kroneckerMapTraceEnd.supportLeUniv]
  erw [Fintype.sum_sum_type, Fintype.sum_option, Fintype.sum_option]
  simp [adjoinIdentity, integralIdentityIdentity_2, kroneckerMapTraceEnd.up, mvPolynomialMatrix.detEqFromCols, cardOrderEmbOfFin, mvPolynomialMatrix.up, mvPolynomialMatrix.subInProof_9, adjoinIdentity_16]
  erw [Finset.sum_eq_zero fun p _ => elimEqZero_6 (recInProof_11 c k (some p))]
  ring

theorem adjoinIdentityEqExp_2 (F : Flat) {c G : ℝ} (hc : c = 0) (hG : 0 < G) :
    (adjoinIdentity s (cardOrderEmbOfFin ρ A c) a v).ex F G =
      Real.exp (-(s * Real.log (Fintype.card A)) / G) * (aevalIdentity_17 a v).ex F s s G := by
  have hi := pushInj (a := ((aevalIdentity_17 a v).recZMod s s).up (-(s * Real.log (Fintype.card A))))
    (b := adjoinIdentity s (cardOrderEmbOfFin ρ A c) a v) (fun x => adjoinIdentity_16 s c a v (x .o) (x .t) fun l => x (.hidImpl l))
    ?_ ?_ ?_ ?_ ?_
  · rw [← le_antisymm (kroneckerMapTraceEnd.ZXCondition.sumLeCard F hi.1 hG) (kroneckerMapTraceEnd.ZXCondition.sumLeCard F hi.2 hG), kroneckerMapTraceEnd.expIdentity_8]
  · intro v' x₁ x₂ hx
    rcases v' with l | _ | p
    · have : x₁ .t = x₂ .t := hx .t (by
        cases l <;> simp [adjoinIdentity, integralIdentityIdentity_2, kroneckerMapTraceEnd.up, mvPolynomialMatrix.detEqFromCols, cardOrderEmbOfFin, mvPolynomialMatrix.up, mvPolynomialMatrix.subInProof_9, PostCarrier_2.surjectiveIffValuation]
        rfl)
      show recInProof_11 c (x₁ .t) l = recInProof_11 c (x₂ .t) l
      rw [this]
    · exact hx .o (by simp [adjoinIdentity, integralIdentityIdentity_2, kroneckerMapTraceEnd.up, mvPolynomialMatrix.detEqFromCols, PostCarrier_2.surjectiveIffValuation])
    · exact hx (.hidImpl p) rfl
  · intro x₁ x₂ h
    funext v
    rcases v with _ | _ | _ | l
    · exact congrFun h (.inr none)
    · rfl
    · exact injectiveRec c (funext fun l => congrFun h (.inl l))
    · exact congrFun h (.inr (some l))
  · intro x
    exact (adjoinIdentityEqInl_2 s c a v _ _ _).symm
  · intro x' hx'
    obtain ⟨i, k, x, rfl⟩ := zEqAdjoinIdentity s c a v x' hx'
    exact ⟨weierstrassCurveSubmodule.recInProof_4 i () k x, rfl⟩
  · intro x _
    obtain ⟨i, b, k, y, rfl⟩ : ∃ i b k y, x = weierstrassCurveSubmodule.recInProof_4 i b k y := ⟨_, _, _, _, (recEqX x).symm⟩
    show _ = (adjoinIdentity s (cardOrderEmbOfFin ρ A c) a v).supportLeUniv (adjoinIdentity_16 s c a v i k y)
    rw [adjoinIdentityEqElimBlank]
    have hu : (((aevalIdentity_17 a v).recZMod s s).up (-(s * Real.log (Fintype.card A)))).supportLeUniv
        (weierstrassCurveSubmodule.recInProof_4 i b k y) =
          ((aevalIdentity_17 a v).recZMod s s).supportLeUniv (weierstrassCurveSubmodule.recInProof_4 i b k y) - s * Real.log (Fintype.card A) := by
      simp only [kroneckerMapTraceEnd.supportLeUniv, kroneckerMapTraceEnd.up]
      rw [zero_add, add_zero, ← sub_eq_add_neg]
      rfl
    rw [hu, subringInProof_5.recZModEqSum, hc]
    ring

@[reducible] def subringElimBlank : subringInProof_5 (elimBlank a) (ρ × A) where
  O := ι ⊕ ρ × A
  Z := Unit
  T := Sum.elim (aevalIdentity_17 a v).T (subringInProof_5.submoduleMembership_2 (elimBlank a) (ρ × A)).T
  w := Sum.elim (aevalIdentity_17 a v).w fun _ => 0

theorem subringSubmoduleMembership : (subringInProof_5.submoduleMembership_2 (elimBlank a) (ρ × A)).MeasureSubgroupEquivCondition (subringElimBlank a v) :=
  subringInProof_5.MeasureSubgroupEquivCondition.iteMulIteNeRightIff Sum.inr id (fun _ _ => rfl) fun _ => le_rfl

theorem inlEqAevalIdentity : (subringElimBlank a v).intermediateFieldGt .inl = aevalIdentity_17 a v := rfl

def elimInProof_60 (ρ : Type) (a : ι → mvPolynomialMatrix A) : ι ⊕ ρ → mvPolynomialMatrix A := Sum.elim a (cardOrderEmbOfFin ρ A 0)

open Classical in
def elimBlankElim (o : ι ⊕ ρ × A) (x : ∀ l, (elimBlank a).X l) : ∀ l, (elimBlank (elimInProof_60 ρ a)).X l
  | ⟨.inl i, l⟩ => x ⟨i, l⟩
  | ⟨.inr r, _⟩ => o.elim (fun _ => none) fun k => if r = k.1 then some k.2 else none

theorem elimInl_12 (i : ι) (T : (∀ l, (a i).X l) → ℚ) (x) :
    kroneckerMapTraceEnd.recInProof (X := fun i => (a i).X) i T x =
      kroneckerMapTraceEnd.recInProof (X := fun j => (elimInProof_60 ρ a j).X) (.inl i) T (elimBlankElim a (.inl i) x) := by
  unfold kroneckerMapTraceEnd.recInProof
  congr 1
  refine propext
    ⟨fun h j l hj => ?_, fun h j l hj => h (.inl j) l fun e => hj (Sum.inl_injective e)⟩
  rcases j with j | r
  · exact h j l fun e => hj (congrArg _ e)
  · rfl

open Classical in
theorem elimInr_55 (k : ρ × A) (ω : A) (x) :
    kroneckerMapTraceEnd.recInProof (X := fun j => (elimInProof_60 ρ a j).X) (.inr k.1) ((mvPolynomialMatrix.subInProof_9 A).T ω)
        (elimBlankElim a (.inr k) x) =
      if k.2 = ω ∧ x = (elimBlank a).blank then 1 else 0 := by
  by_cases hx : x = (elimBlank a).blank
  · subst hx
    refine (arithmeticActionIdentity_21 (x := fun _ => k.2) ?_ ?_).trans ?_
    · rintro (j | r) l hj
      · rfl
      · exact ite_eq_right fun e => hj (by rw [e])
    · intro l
      exact ite_eq_left rfl
    · simp [mvPolynomialMatrix.subInProof_9]
  · rw [ite_eq_right fun h => hx h.2]
    by_contra h
    exact hx (funext fun ⟨i, l⟩ => (iteNeRightIffExistsNeZeroOfSumNeNe h).1 (.inl i) l Sum.inl_ne_inr)

theorem elimBlankIdentity (o : ι ⊕ ρ × A) (x) :
    ∑ l, (elimBlank (elimInProof_60 ρ a)).wt l (elimBlankElim a o x l) = ∑ l, (elimBlank a).wt l (x l) := by
  rw [Fintype.sum_sigma, Fintype.sum_sigma, Fintype.sum_sum_type]
  simp [elimBlankElim, elimInProof_60, cardOrderEmbOfFin, mvPolynomialMatrix.up, mvPolynomialMatrix.subInProof_9, elimEqZero_6]
  rfl

theorem recZModZXCondition [DecidableEq ρ] (h : ℝ) :
    ((subringElimBlank a v).recZMod h s).ZXCondition ((aevalIdentity_17 (elimInProof_60 ρ a) (Matrix.fromCols v 1)).recZMod h s) := by
  refine keyProdIteZero (fun x => weierstrassCurveSubmodule.recInProof_4 (Sum.map id Prod.fst (x .o)) () (x .t)
    (elimBlankElim a (x .o) fun l => x (.hidImpl l))) ?_ ?_ ?_
  · intro v' x₁ x₂ hx
    rcases v' with _ | _ | _ | ⟨j | r, l⟩
    · exact congrArg _ (hx .o rfl)
    · rfl
    · exact hx .t rfl
    · exact hx (.hidImpl ⟨j, l⟩) rfl
    · exact congrArg (fun o => elimBlankElim a o (fun l => x₁ (.hidImpl l)) ⟨.inr r, l⟩)
        (hx .o (by simp [PostCarrier_2.surjectiveIffValuation, elimInProof_60, cardOrderEmbOfFin, mvPolynomialMatrix.up, mvPolynomialMatrix.subInProof_9]))
  · intro x
    obtain ⟨o, b, k, y, rfl⟩ : ∃ o b k y, x = weierstrassCurveSubmodule.recInProof_4 o b k y := ⟨_, _, _, _, (recEqX x).symm⟩
    rcases o with i | k'
    · show v k.1 i * _ = Matrix.fromCols v 1 k.1 (.inl i) * _
      rw [Matrix.fromCols_apply_inl, elimInl_12 (ρ := ρ)]
      rfl
    · show (subringInProof_5.submoduleMembership_2 (elimBlank a) (ρ × A)).T k' () k y = (1 : Matrix ρ ρ ℚ) k.1 k'.1 *
          kroneckerMapTraceEnd.recInProof (X := fun j => (elimInProof_60 ρ a j).X) (.inr k'.1) ((mvPolynomialMatrix.subInProof_9 A).T k.2)
            (elimBlankElim a (.inr k') y)
      rw [Matrix.one_apply, elimInr_55]
      by_cases h1 : k'.1 = k.1 <;> by_cases h2 : k'.2 = k.2
      · obtain rfl : k' = k := Prod.ext h1 h2
        by_cases hy : y = fun _ => none
        · rw [ite_eq_left rfl, ite_eq_left ⟨rfl, hy⟩, one_mul]
          exact ite_eq_left ⟨rfl, hy⟩
        · rw [ite_eq_left rfl, ite_eq_right fun h => hy h.2, one_mul]
          exact ite_eq_right fun h => hy h.2
      all_goals simp [h1, h2, Prod.ext_iff, eq_comm (a := k.1)]
  · intro x _
    obtain ⟨o, b, k, y, rfl⟩ : ∃ o b k y, x = weierstrassCurveSubmodule.recInProof_4 o b k y := ⟨_, _, _, _, (recEqX x).symm⟩
    apply le_of_eq
    erw [subringInProof_5.recZModEqSum, subringInProof_5.recZModEqSum, elimBlankIdentity]
    rcases o with i | k'
    · rfl
    · simp [elimInProof_60, cardOrderEmbOfFin, mvPolynomialMatrix.up, mvPolynomialMatrix.subInProof_9, weierstrassCurveSubmodule.recInProof_4]

end ArithmeticProofFramework.FlatRealization.BlankFlatTheory
