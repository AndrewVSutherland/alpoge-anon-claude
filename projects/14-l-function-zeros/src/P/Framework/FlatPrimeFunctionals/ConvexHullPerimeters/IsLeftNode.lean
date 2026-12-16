module

public import P.Framework.FlatPrimeFunctionals.ConvexHullPerimeters.InlInr
public import P.Framework.FlatPrimeFunctionals.ConvexHullPerimeters.InsertUnionCondition

@[expose] public section

open Finset
noncomputable section
namespace ArithmeticProofFramework.FlatRealization.IsLeftNodeTheory
variable {B Z W V Z₀ W₀ : Type} {X X₀ : V → Type} [Fintype B] [DecidableEq B] [Fintype Z]
  [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (X₀ v)] [Fintype Z₀]
  [DecidableEq Z₀] [Fintype W₀]
  {D : NodePosSigmaData B} (t : SignTypeValCondition D Z W) (T : FamImpl B Z W V X) (T₀ : FamImpl B Z₀ W₀ V X₀) (s : B → Finset Z₀)

variable (Z₀ W₀) in
abbrev Lst : Type := W₀ × (Z₀ → t.FrameCondition) × Option Z₀

def isLeftInProof_3 (D : NodePosSigmaData B) (b : B) (ι : Z₀) : Option Z₀ := if D.pt b = true then some ι else none

variable (Z₀ W₀) in
def sumLePow_3 (b : B) : Finset (Lst Z₀ W₀ t) := univ ×ˢ univ ×ˢ if D.pt b = true then univ else {none}

def polynomialMvPolynomial_10 : (∀ p, setoidMembership (fun v => X v × X₀ v) (fun _ : D.A => Lst Z₀ W₀ t) p) → ℚ :=
  ((T.kroneckerMapEqTrace T₀).famSetoidMembership D.node (sumLePow_3 Z₀ W₀ t)).fderivEqMul (fun b z => (t.u b (z.2.2.1 z.1.2) z.1.1, z.2.1))
    fun b z => t.θ b (z.2.2.1 z.1.2) z.1.1 * adjoinEqTop (z.1.2 ∈ s b) * adjoinEqTop (z.2.2.2 = isLeftInProof_3 D b z.1.2)

variable (X X₀ Z₀ W₀) in
abbrev IsLeftCarrier : Type := ((∀ v, X v × X₀ v) × (B → Z₀) × (B → W₀)) × (B → Z₀ → t.FrameCondition)

def sizeZMod (h : IsLeftCarrier Z₀ W₀ X X₀ t) (b : B) : Lst Z₀ W₀ t :=
  (h.1.2.2 b, h.2 b, isLeftInProof_3 D b (h.1.2.1 b))

def isLeftInProof_4 (h : IsLeftCarrier Z₀ W₀ X X₀ t) : ℚ :=
  adjoinEqTop (∀ b, h.1.2.1 b ∈ s b) * (T₀ h.1.2.1 h.1.2.2 (fun v => (h.1.1 v).2) *
    postInProof t T (fun b => h.2 b (h.1.2.1 b)) fun v => (h.1.1 v).1)

def lst_3 : ∀ p, IsLeftCarrier Z₀ W₀ X X₀ t → setoidMembership (fun v => X v × X₀ v) (fun _ : Q D => Lst Z₀ W₀ t) p → ℚ
  | .inl v, h, x => adjoinEqTop (x = h.1.1 v)
  | .inr q, h, x => adjoinEqTop (q.isLeft → x = sizeZMod t h (mulEqZero D q))

def inlInProof_41 {Y : V → Type} {M : Type} : ∀ p : V ⊕ D.A,
    setoidMembership Y (fun _ : Q D => M) (Sum.map id Sum.inl p) → setoidMembership Y (fun _ : D.A => M) p
  | .inl _, x => x
  | .inr _, x => x

omit [Fintype B] [DecidableEq B] [Fintype Z] [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] in
theorem nodeEqInr {A M : Type} (node : A → B) (ArithmeticActionDenCondition : B → Finset M) (z : B → Z × M) (w : B → W)
    (x : ∀ p, setoidMembership X (fun _ : A => M) p) : T.famSetoidMembership node ArithmeticActionDenCondition z w x =
      adjoinEqTop ((∀ b, (z b).2 ∈ ArithmeticActionDenCondition b) ∧ ∀ a, x (.inr a) = (z (node a)).2) *
        T (fun b => (z b).1) w fun v => x (.inl v) := by
  simp only [FamImpl.famSetoidMembership, adjoinEqTop]
  split_ifs <;> simp

private theorem unfoldMem (b : B) (w : W₀) (l : Z₀ → t.FrameCondition) (ι : Z₀) :
    (w, l, isLeftInProof_3 D b ι) ∈ sumLePow_3 Z₀ W₀ t b := by
  unfold sumLePow_3 isLeftInProof_3; split_ifs <;> simp

theorem lstEqInl (x : ∀ p, setoidMembership (fun v => X v × X₀ v) (fun _ : Q D => Lst Z₀ W₀ t) p) :
    mvPowerSeriesDvdDiagonal (isLeftInProof_4 t T T₀ s) (lst_3 t) x =
      polynomialMvPolynomial_10 t T T₀ s fun p => inlInProof_41 p (x (Sum.map id Sum.inl p)) := by
  rw [polynomialMvPolynomial_10, FamImpl.fderivEqMul]
  refine Eq.trans ?_ (Fintype.sum_of_injective
    (fun (i : (((B → Z₀) × (B → W₀)) × (B → Z₀ → t.FrameCondition)) × (B → Z)) b =>
      ((i.2 b, i.1.1.1 b), i.1.1.2 b, i.1.2 b, isLeftInProof_3 D b (i.1.1.1 b))) (fun i j h => ?_) _ _
      (fun z hz => ?_) fun _ => rfl)
  · simp only [mvPowerSeriesDvdDiagonal, Fintype.sum_prod_type]
    rw [Fintype.sum_eq_single (fun v => x (.inl v)) fun nodeInProof hxv =>
      sum_eq_zero fun _ _ => sum_eq_zero fun _ _ => sum_eq_zero fun _ _ => by
        obtain ⟨v, hvImpl⟩ := Function.ne_iff.1 hxv
        rw [Fintype.prod_sum_type, prod_eq_zero (mem_univ v) (valueEqZero_9 fun e => hvImpl e.symm), zero_mul,
          mul_zero]]
    refine sum_congr rfl fun z0 _ => sum_congr rfl fun finsuppStrictBound _ => sum_congr rfl fun l _ => ?_
    simp only [isLeftInProof_4, postInProof, FamImpl.fderivEqMul, mul_sum, sum_mul]
    refine sum_congr rfl fun zzImpl _ => ?_
    simp [nodeEqInr, FamImpl.kroneckerMapEqTrace, ArithmeticProofFramework.tensorKroneckerProduct, inlInProof_41, unfoldMem, Fintype.prod_sum_type, lst_3, sizeZMod, mulEqZero,
      prod_mul_distrib, prodIdentity, Sum.forall]
    ring
  · obtain ⟨⟨⟨a, b⟩, c⟩, d⟩ := i
    obtain ⟨⟨⟨a', b'⟩, c'⟩, d'⟩ := j
    simp only [funext_iff, Prod.mk.injEq, forall_and] at h ⊢
    exact ⟨⟨⟨h.1.2, h.2.1⟩, h.2.2.1⟩, h.1.1⟩
  · obtain ⟨b, hb⟩ : ∃ b, (z b).2.2.2 ≠ isLeftInProof_3 D b (z b).1.2 := by
      by_contra! H
      exact hz ⟨(((fun b => (z b).1.2, fun b => (z b).2.1), fun b => (z b).2.2.1),
        fun b => (z b).1.1),
        funext fun b => Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (H b).symm))⟩
    rw [prod_eq_zero (mem_univ b) (by rw [valueEqZero_9 hb, mul_zero]), zero_mul]

omit [Fintype B] [DecidableEq B] [Fintype Z] in
theorem logBound_401 {b : B} (hb : ¬D.pt b = true) : Real.log (sumLePow_3 Z₀ W₀ t b).card ≤
    Real.log (Fintype.card W₀) + Fintype.card Z₀ * Real.log (Fintype.card t.FrameCondition) := by
  rw [sumLePow_3, if_neg hb]
  simp only [card_product, card_univ, card_singleton, mul_one, Fintype.card_fun, Nat.cast_mul,
    Nat.cast_pow]
  rcases (Fintype.card W₀).eq_zero_or_pos with h | h
  · rw [h, Nat.cast_zero, zero_mul, Real.log_zero, zero_add]
    exact mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg _)
  · rw [Real.log_mul (Nat.cast_pos.2 h).ne' (pow_ne_zero _ (Nat.cast_pos.2 Fintype.card_pos).ne'),
      Real.log_pow]

def inlInr_78 {Y : V → Type} {M : Type} : ∀ p : V ⊕ Q D, setoidMembership Y (fun _ : Q D => M) p → Option M
  | .inl _, _ => none
  | .inr _, x => some x

def lstInlInr (p : V ⊕ Q D) (h : IsLeftCarrier Z₀ W₀ X X₀ t)
    (x : setoidMembership (fun v => X v × X₀ v) (fun _ : Q D => Lst Z₀ W₀ t) p) : ℚ :=
  lst_3 t p h x * adjoinEqTop (∀ b, p ∈ inrInProof_4 V (fun q => mulEqZero D q = b) → inlInr_78 p x = some (sizeZMod t h b))

def mvPolynomialLeCard (Z₀ V : Type) [Fintype Z₀] [DecidableEq Z₀] [Fintype V] :
    (V ⊕ Q D → D.J → Z₀ → t.TrdegOverCondition) → ℚ :=
  inlGt (fun _ : D.J => Z₀ → t.TrdegOverCondition) fun j => inrInProof_4 V fun q : Q D => q = .inr (.inl j) ∨ q = .inr (.inr j)

def valuationConditionGt : PostCarrier_2 Z₀ W₀ X X₀ t ≃ IsLeftCarrier Z₀ W₀ X X₀ t × (D.J → Z₀ → t.TrdegOverCondition) where
  toFun h := ((h.1, fun b ι => (h.2 ι).1 b), fun j ι => (h.2 ι).2 j)
  invFun h := (h.1.1, fun ι => (fun b => h.1.2 b ι, fun j => h.2 j ι))
  left_inv _ := rfl
  right_inv _ := rfl

theorem inlGtMulOne :
    IsRationalTensorRestriction (submoduleInProof_149 t T T₀ s ∅) (tensorKroneckerProduct (mvPowerSeriesDvdDiagonal (isLeftInProof_4 t T T₀ s) (lstInlInr t)) (mvPolynomialLeCard t Z₀ V)) := by
  rw [mvPolynomialLeCard, inlGt, mulIdentity_84]
  refine mulSumSumComm (valuationConditionGt t) (fun h => (mul_one _).symm) ?_
  rintro (v | q)
  · exact Loc.locInProof_11 (fun y => (y, fun _ _ => Classical.arbitrary _)) fun h _ y => by
      simp [submoduleInProof_167, lstInlInr, lst_3, DistCondition_5, valuationConditionGt]
  refine Loc.locInProof_19 (equivalenceGt eq_equivalence (equivalenceDistCondition
    (fun j => inrInProof_4 V fun q : Q D => q = .inr (.inl j) ∨ q = .inr (.inr j)) (.inr q)))
    (fun h => (sizeZMod t (valuationConditionGt t h).1 (mulEqZero D q), (valuationConditionGt t h).2))
    (fun y o => adjoinEqTop (q.isLeft → o.1.2 = y.1.1) * adjoinEqTop (ValuationConditionConjCondition ∅ q → some o.1.1 = y.1.2.2) *
      adjoinEqTop (o.2.1 = fun ι => locInProof_2 t q (fun _ => y.1.2.1 ι, fun j => y.2 j ι))) ?_
    (fun h _ y => ?_) fun h _ o => ?_
  · rintro ⟨y, l⟩ ⟨y', l'⟩ ⟨h1, hl⟩
    simp only [DistCondition_5] at h1 hl
    subst h1
    rcases q with a | j | j <;> simp [locInProof_2, hl]
  · simp only [lstInlInr, lst_3, inlInr_78, inrIff, Option.some_inj, ← submoduleEqMul]
    exact propextExactsEq ⟨fun k => ⟨k.1.2 _ rfl, k.2⟩,
      fun k => ⟨⟨fun _ => k.1, fun b hb => hb ▸ k.1⟩, k.2⟩⟩
  · have hg : ValuationConditionConjCondition ∅ q → (sizeZMod t (valuationConditionGt t h).1 (mulEqZero D q)).2.2 = some (h.1.2.1 (mulEqZero D q)) :=
      fun hH => if_pos (hH.resolve_left (notElimCondition q)).2
    simp only [submoduleInProof_167, gen, exactsEq t (notElimCondition q)]
    exact congrArg₂ (· * ·) (congrArg₂ (· * ·) rfl (propextExactsEq (imp_congr_right fun hH => by
      rw [hg hH, Option.some_inj]))) (congrArg (fun k => adjoinEqTop (o.2.1 = k)) (funext fun ι => by
        rcases q with a | j | j <;> rfl))

variable {ε γ₀ Φ : ℝ} (hD : D.ValuationCondition ε γ₀) (F : Flat) (y : V → EuclideanPlane)
include hD

omit [Fintype B] [DecidableEq V] in
theorem isLeftIdentity (b : B) : (inrInProof_4 V fun q : Q D => q.isLeft ∧ mulEqZero D q = b).Nonempty := by
  obtain ⟨a, rfl⟩ := hD.gEqInl b
  exact ⟨.inr (.inl a), inrIff.2 ⟨rfl, rfl⟩⟩

theorem emptyLeLog [Fintype W]
    (hΦ : NodePolynomialCondition F.toTensorValuation (T.kroneckerMapEqTrace T₀) y D.node D.pos Φ fun b => sinInProof (D.valuationIdentity_11 b))
    (h0 : submoduleInProof_149 t T T₀ s ∅ ≠ 0) : F.val (labelledTensor (submoduleInProof_149 t T T₀ s ∅) (D.elimPos_2 y)) ≤
      Φ + (∑ b, sinInProof (D.valuationIdentity_11 b)) * Real.log (Fintype.card W₀) + Fintype.card Z₀ * ∑ b, t.sumSmallGt b := by
  have hres := inlGtMulOne t T T₀ s
  have hK : mvPowerSeriesDvdDiagonal (isLeftInProof_4 t T T₀ s) (lstInlInr t) ≠ 0 := fun h =>
    hres.lamNeZero h0 (by rw [h]; funext; simp [tensorKroneckerProduct])
  have hf : ∀ b, ∀ u ∈ inrInProof_4 V (fun q : Q D => q.isLeft ∧ mulEqZero D q = b), ∀ (h : IsLeftCarrier Z₀ W₀ X X₀ t) x,
      lst_3 t u h x ≠ 0 → inlInr_78 u x = some (sizeZMod t h b) := by
    rintro b (v | q) hu h x hx
    · exact absurd hu (inlNotMemInr v)
    · obtain ⟨hl, rfl⟩ := inrIff.1 hu
      exact congrArg some (equivalenceInProof hx hl)
  have hL : polynomialMvPolynomial_10 t T T₀ s ≠ 0 := fun h => valueNeZero_84 (isLeftIdentity hD)
    (fun b => inrInclusion fun q h => h.2) hf hK (funext fun z => by rw [lstEqInl, h]; rfl)
  obtain ⟨N, hN, v1⟩ : ∃ N ≤ (0 : ℝ), F.val (labelledTensor (mvPowerSeriesDvdDiagonal (isLeftInProof_4 t T T₀ s) (lstInlInr t)) (D.elimPos_2 y)) ≤
      F.val (labelledTensor (mvPowerSeriesDvdDiagonal (isLeftInProof_4 t T T₀ s) (lst_3 t)) (D.elimPos_2 y)) + N := by
    refine ⟨_, mul_nonpos_iff.2 (.inr ⟨sum_nonpos fun b _ => ?_, Real.log_natCast_nonneg _⟩),
      polynomialIdentity_21 F _ _ (fun _ => inlInr_78) (fun b h => some (sizeZMod t h b)) (isLeftIdentity hD)
        (fun b => inrInclusion fun q h => h.2) hf⟩
    rw [inrEqXIdentity, inrEqXIdentity, xIdentityIdentity]
    linarith [xIdentityBound hD (r := fun q => mulEqZero D q = b) fun _ h => h]
  have v3 := F.valueNonnegNeIffLe (Sum.map id Sum.inl) (mvPowerSeriesDvdDiagonal (isLeftInProof_4 t T T₀ s) (lst_3 t)) (polynomialMvPolynomial_10 t T T₀ s)
    (fun _ _ => 1) inlInProof_41 (fun z => by rw [lstEqInl]; simp) (D.elimPos_2 y)
  rw [show D.elimPos_2 y ∘ Sum.map id Sum.inl = Sum.elim y D.pos from
    funext fun p => by cases p <;> rfl] at v3
  have gLePow : F.val (labelledTensor (polynomialMvPolynomial_10 t T T₀ s) (Sum.elim y D.pos)) ≤
      Φ + ∑ b, sinInProof (D.valuationIdentity_11 b) * Real.log (sumLePow_3 Z₀ W₀ t b).card := hΦ _ _ _ _ hL
  have isDedekindDomainHeightOneSpectrum : ∑ b, sinInProof (D.valuationIdentity_11 b) * Real.log (sumLePow_3 Z₀ W₀ t b).card ≤
      ∑ b, (sinInProof (D.valuationIdentity_11 b) * Real.log (Fintype.card W₀) +
        Fintype.card Z₀ * (sinInProof (D.valuationIdentity_11 b) * Real.log (Fintype.card t.FrameCondition))) :=
    sum_le_sum fun b _ => by
      by_cases hb : D.pt b = true
      · simp [hD.onePointIdentity_7 b hb]
      · nlinarith [logBound_401 (Z₀ := Z₀) (W₀ := W₀) t hb, valueNonneg_37 (bornologyIsBounded_2 (D := D) b)]
  rw [sum_add_distrib] at isDedekindDomainHeightOneSpectrum
  have v6 : F.val (labelledTensor (mvPolynomialLeCard t Z₀ V) (D.elimPos_2 y)) =
      ∑ j, (Fintype.card Z₀ : ℝ) * (D.lengthInProof j * Real.log (Fintype.card t.TrdegOverCondition)) := by
    rw [mvPolynomialLeCard, polynomialEqLog]
    exact sum_congr rfl fun j _ => by
      rw [inrEqXIdentity, xIdentityIdentity_2, Fintype.card_fun, Nat.cast_pow, Real.log_pow]; ring
  rw [sumEqLog_3, sum_mul, mul_add, mul_sum, mul_sum]
  linarith [F.finrankBound hres (D.elimPos_2 y),
    F.mulLeMax (mvPowerSeriesDvdDiagonal (isLeftInProof_4 t T T₀ s) (lstInlInr t)) (mvPolynomialLeCard t Z₀ V) (D.elimPos_2 y)]

end ArithmeticProofFramework.FlatRealization.IsLeftNodeTheory
