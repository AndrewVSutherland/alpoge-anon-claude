module

public import P.Framework.FlatPrimeFunctionals.ConvexHullPerimeters.Shift
public import P.Framework.FlatPrimeFunctionals.ConvexHullPerimeters.ToFunInvFun
public import P.Framework.FlatPrimeFunctionals.ConvexHullPerimeters.LogPos

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace ArithmeticProofFramework.FlatRealization.UnusedSectionVarsConvexHullTheory
set_option linter.unusedSectionVars false
variable {B Z W V : Type} {X : V → Type} [Fintype B] [DecidableEq B] [Fintype Z] [Fintype W]
  [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] {D : NodePosSigmaData B} {ε γ₀ G : ℝ} {R : Set EuclideanPlane}
  (F : Flat) (hD : D.ValuationCondition ε γ₀) (hc : Convex ℝ R) (hR : ∀ b, D.valuationIdentity_11 b ⊆ R)

def elimPos_3 (y : V → R) : V ⊕ D.A ⊕ D.J ⊕ D.J → R :=
  Sum.elim y (Sum.elim (fun a => ⟨D.pos a, posMemR hR a⟩)
    (Sum.elim (fun j => ⟨D.pos (D.submatrixEqMul j), posMemR hR _⟩) fun j => ⟨D.normEqCastGt j, rMembership hD hc hR j⟩))

theorem subtypeIdentity_6 (y : V → R) : Subtype.val ∘ elimPos_3 hD hc hR y = D.elimPos_2 (Subtype.val ∘ y) := by
  funext p
  rcases p with v | a | j | j <;> rfl

theorem comapSubmoduleLeElimNode (hG : 0 < G) (ψ : FamNodeData (R ⊕ D.J) B G) {F' : TensorValuation (R ⊕ D.J)}
    (hF' : ψ.StrictDerivationCondition F' id id)
    (y : V → R) (t : D.J → Set.Icc (0 : ℝ) 1) :
    ∑ b, ((ψ.comapSubmodule .inl).I b fun h : {h // elimNode D h = b} => elimPos_5 hD hc hR t h) ≤
      (∑ b, ψ.I b fun h : {h // elimNode D h = b} => Sum.map (elimPos_3 hD hc hR y) id (hparImpl D h)) +
        ∑ j, F'.d (.inr j) (.inl (elimPos_5 hD hc hR t (.inr j))) := by
  let f : OptionCarrier D → R ⊕ D.J := fun h => Sum.map (elimPos_3 hD hc hR y) id (hparImpl D h)
  let g : OptionCarrier D → R ⊕ D.J := fun h => .inl (elimPos_5 hD hc hR t h)
  have key : ∀ b, ((ψ.comapSubmodule .inl).I b fun h : {h // elimNode D h = b} => elimPos_5 hD hc hR t h) ≤
      (ψ.I b fun h : {h // elimNode D h = b} => f h) + ∑ h : {h // elimNode D h = b}, F'.d (f h) (g h) :=
    fun b => le_of_eq_of_le rfl
      (ψ.posBound_2 hG hF' b (fun h : {h // elimNode D h = b} => f h) fun h => g h)
  refine (sum_le_sum fun b _ => key b).trans_eq ?_
  rw [sum_add_distrib, Fintype.sum_fiberwise (elimNode D) fun h => F'.d (f h) (g h),
    Fintype.sum_sum_type]
  simp [f, g, hparImpl, elimPos_3, elimPos_5, elimPos, TensorValuation.valueEqZero_35]

include hD in
theorem posNodeLeSum_2 (t : D.J → Set.Icc (0 : ℝ) 1) :
    posNode_2 D (fun j => t j) ≤ ∑ j, t j * D.γ j := by
  rw [posNode_2, ← Finset.sum_fiberwise univ D.nodeDist fun j => (t j : ℝ) * D.γ j]
  exact sum_le_sum fun b _ => by linarith [hD.lin (fun j => t j) (fun j => (t j).2) b]

variable {FrameCondition TrdegOverCondition : Type} {Dc : D.J → Type} [Fintype FrameCondition] [Nonempty FrameCondition] [Fintype TrdegOverCondition] [Nonempty TrdegOverCondition]
  [∀ j, Fintype (Dc j)] [∀ j, Nonempty (Dc j)]

theorem iccLeSchemeAt (hG : 0 < G) {T : FamImpl B Z W V X} (h0 : T ≠ 0) (y : V → R) {κ lam M ρ : ℝ}
    (hlam : Real.log (Fintype.card FrameCondition) = lam) (hM : Real.log (Fintype.card TrdegOverCondition) = M) (hκ : κ ≤ lam)
    (hρ : 0 < ρ)
    (ha : ∀ j, M + (lam - κ) * D.γ j / D.lengthInProof j - ρ ≤ Real.log (Fintype.card (Dc j)))
    (lamInProof_80 : ∀ j, ρ + lam * (D.lengthInProof j / (4 * ρ) + 1 / 2) ≤ M)
    (ψ : FamNodeData (R ⊕ D.J) B G) (hψ : ψ.StrictDerivationCondition F.toTensorValuation Subtype.val Sum.inl) :
    ∃ t : D.J → Set.Icc (0 : ℝ) 1,
      lam * ∑ b, sinInProof (D.valuationIdentity_11 b) + M * ∑ j, D.lengthInProof j +
        ((ψ.comapSubmodule .inl).val T y + lam * ∑ b, integralIdentityCoeffIdentity hD hc hR (ψ.comapSubmodule .inl) t b) -
        κ * posNode_2 D (fun j => t j) -
        ρ * ∑ j, (D.lengthInProof j + lam) ≤ ψ.val (schemeAt D FrameCondition TrdegOverCondition Dc T) (Sum.map (elimPos_3 hD hc hR y) id) := by
  obtain ⟨F', hF'⟩ := ψ.logIdentity_14 hG
  have hd : ∀ p q : R, F'.d (.inl p) (.inl q) = dist (p : EuclideanPlane) q := fun p q => by
    rw [← TensorValuation.comapSubmoduleIdentity_4 F' Sum.inl p q, show F'.comapSubmodule Sum.inl = F.comapSubmodule Subtype.val from
      TensorValuation.ext (funext fun x => by
        rcases x with ⟨V', X', T', y'⟩
        exact (hF' T' (Sum.inl ∘ y')).symm.trans (hψ T' y')), TensorValuation.comapSubmoduleIdentity_4, F.d_eq_dist]
  have hl : 0 ≤ lam := by rw [← hlam]; exact Real.log_natCast_nonneg _
  choose t ht using fun j => algebraMapEqMatrixDependent F' (.inl (elimPos_3 hD hc hR y (.inr (.inr (.inl j))))) (.inr j)
    (.inl (elimPos_3 hD hc hR y (.inr (.inr (.inr j)))))
    (fun s => .inl ⟨D.filterInProof_3 j s, hc.lineMap_mem (posMemR hR _) (rMembership hD hc hR j) s.2⟩)
    (hD.valuePos_39 j) (hd _ _) (fun s => ⟨(hd _ _).trans ((dist_left_lineMap _ _ _).trans
      (by rw [Real.norm_eq_abs, abs_of_nonneg s.2.1]; rfl)), (hd _ _).trans
      ((dist_lineMap_right _ _ _).trans
        (by rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 s.2.2)]; rfl))⟩)
    hρ (ha j) (mul_nonneg (sub_nonneg.2 hκ) (hD.hValueNonneg_12 j)) hρ.le hl (lamInProof_80 j)
  refine ⟨t, ?_⟩
  have hsum := sum_le_sum fun j (_ : j ∈ univ) => ht j
  have hobj := inlLeSchemeAt D FrameCondition TrdegOverCondition Dc hG ψ hF' h0 (Sum.map (elimPos_3 hD hc hR y) id)
  have homogeneousComponentMemMove := comapSubmoduleLeElimNode hD hc hR hG ψ hF' y t
  have hdefImpl := mul_le_mul_of_nonneg_left (posNodeLeSum_2 hD t) (sub_nonneg.2 hκ)
  rw [hlam, hM] at hobj
  simp only [integralIdentityCoeffIdentity, posNode_2, elimPos_5, elimPos, Sum.elim_inr, Sum.map_inl, Sum.map_inr, id_eq,
    sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul, mul_left_comm _ (lam - κ)]
    at hsum hobj homogeneousComponentMemMove hdefImpl ⊢
  have e : (ψ.comapSubmodule .inl).val T y = ψ.val T fun v => .inl (elimPos_3 hD hc hR y (.inl v)) := rfl
  linarith [mul_le_mul_of_nonneg_left homogeneousComponentMemMove hl]

theorem logStrictBound_10 (hD : D.ValuationCondition ε γ₀) {κ lam ρ : ℝ} (hκ : κ ≤ lam) (hρ : 0 < ρ) :
    ∃ m : ℕ, 0 < m ∧ (∀ j, ρ + lam * (D.lengthInProof j / (4 * ρ) + 1 / 2) ≤ Real.log m) ∧
      ∃ d : D.J → ℕ, ∀ j, 0 < d j ∧
      Real.log m + (lam - κ) * D.γ j / D.lengthInProof j - ρ ≤ Real.log (d j) ∧
      Real.log (d j) ≤ Real.log m + (lam - κ) * D.γ j / D.lengthInProof j := by
  have differentiableOnEqExp : ∀ c : ℝ, ∀ᶠ m : ℕ in atTop, c ≤ Real.log m := fun c =>
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop c
  obtain ⟨m, hm0, hm1, hm2Impl⟩ := ((eventually_gt_atTop 0).and ((eventually_all.2 fun j =>
    differentiableOnEqExp (ρ + lam * (D.lengthInProof j / (4 * ρ) + 1 / 2))).and (logPos_13 hρ))).exists
  choose d hd using fun j => hm2Impl ((lam - κ) * D.γ j / D.lengthInProof j)
    (div_nonneg (mul_nonneg (sub_nonneg.2 hκ) (hD.hValueNonneg_12 j)) (hD.valuePos_39 j).le)
  exact ⟨m, hm0, hm1, d, hd⟩

section inlGtEqToX
variable {n : ℕ} (u : B → (Fin n → Z × FrameCondition) → Fin n → W) (θ : B → (Fin n → Z × FrameCondition) → ℚ)
  (φ : D.J → (∀ p, Fin n → setoidMembership_2 D FrameCondition TrdegOverCondition Dc X p) → ℚ) (x₀ : ∀ p, Fin n → setoidMembership_2 D FrameCondition TrdegOverCondition Dc X p)

private theorem cardIdentity_38 (A : Type) [Fintype A] (n : ℕ) [inst : Fintype (Fin n → A)] :
    Real.log (Fintype.card (Fin n → A)) = n * Real.log (Fintype.card A) := by
  rw [Fintype.card_eq_nat_card, Nat.card_fun, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    Fintype.card_fin, Nat.cast_pow, Real.log_pow]

theorem updateInrEqLog : ∑ b, (updateInr u θ φ x₀).sumSmallGt b =
    n * (Real.log (Fintype.card FrameCondition) * ∑ b, sinInProof (D.valuationIdentity_11 b) +
      Real.log (Fintype.card TrdegOverCondition) * ∑ j, D.lengthInProof j) := by
  have h : ∀ b, (updateInr u θ φ x₀).sumSmallGt b = n * (Real.log (Fintype.card FrameCondition) * sinInProof (D.valuationIdentity_11 b) +
      Real.log (Fintype.card TrdegOverCondition) * ∑ j with D.nodeDist j = b, D.lengthInProof j) := fun b => by
    dsimp only [SignTypeValCondition.sumSmallGt, updateInr]
    rw [cardIdentity_38, cardIdentity_38]; ring
  rw [sum_congr rfl fun b _ => h b, ← mul_sum, sum_add_distrib, ← mul_sum, ← mul_sum,
    Finset.sum_fiberwise]

theorem mulLeUpdateInr (hD : D.ValuationCondition ε γ₀) {κ : ℝ} (ha : ∀ j, Real.log (Fintype.card (Dc j)) ≤
    Real.log (Fintype.card TrdegOverCondition) + (Real.log (Fintype.card FrameCondition) - κ) * D.γ j / D.lengthInProof j) (i : D.C) :
    κ * n * D.filterAffineMap i ≤ (updateInr u θ φ x₀).evalNeTop i := by
  dsimp only [SignTypeValCondition.evalNeTop, updateInr]
  rw [cardIdentity_38, cardIdentity_38, NodePosSigmaData.filterAffineMap, mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun j _ => ?_
  rw [cardIdentity_38]
  have hL := hD.valuePos_39 j
  have h1 : D.lengthInProof j * Real.log (Fintype.card (Dc j)) ≤
      D.lengthInProof j * Real.log (Fintype.card TrdegOverCondition) + (Real.log (Fintype.card FrameCondition) - κ) * D.γ j := by
    have := mul_le_mul_of_nonneg_left (ha j) hL.le
    rwa [mul_add, mul_div_assoc', mul_div_cancel_left₀ _ hL.ne'] at this
  nlinarith [mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (α := ℝ) n)]

end inlGtEqToX

theorem subtypeLeFlat (y : V → EuclideanPlane) (V' : Type) [Fintype V'] [DecidableEq V'] (y' : V' → zModGtAdd y) :
    F.g (Subtype.val ∘ y') ≤ Flat.Vleft y := by
  rcases isEmpty_or_nonempty V' with hV | hV
  · rw [TensorValuation.g, F.const _ _ fun u => isEmptyElim u, zero_div]
    exact vleftNonneg y
  · refine (F.vleftBound_3 _).trans ?_
    have hb := (Set.finite_range y).isBounded
    rw [vleftEqRange, vleftEqRange, ← convexHullIdentity hb]
    exact eqEmptyOrNonemptyValueNonnegLe (by rintro _ ⟨v, rfl⟩; exact (y' v).2) (isBounded_convexHull.2 hb)

theorem polynomialDistinct_3 {T : FamImpl B Z W V X} {y : V → EuclideanPlane} (h0 : T ≠ 0) (hy : 0 < Flat.Vleft y)
    (hD : D.ValuationCondition ε γ₀)
    (hγ : 0 < γ₀) (hR : ∀ b, D.valuationIdentity_11 b ⊆ zModGtAdd y) {κ e₀ : ℝ} (hκ : 0 ≤ κ)
    (h : ∀ (t : D.J → Set.Icc (0 : ℝ) 1) (ψ : FamNodeData (zModGtAdd y) B (Flat.Vleft y)),
      IntegralIdentityLogCondition F (fun b => convexHull ℝ (D.posNode (fun j => t j) b)) ψ →
        e₀ + κ * posNode_2 D (fun j => t j) ≤ ψ.val T (subsetConvexHull y)) {ε' : ℝ} (hε' : 0 < ε') :
    ∃ n > 0, ∃ t : SignTypeValCondition D (Fin n → Z) (Fin n → W), t.recInProof (T.finrankEqSubmodule n) ≠ 0 ∧
      (∀ i, κ * n * D.filterAffineMap i ≤ t.evalNeTop i) ∧
      ∑ b, t.sumSmallGt b + n * (e₀ - ε') ≤ F.val (labelledTensor (t.recInProof (T.finrankEqSubmodule n)) (D.elimPos_2 y)) := by
  have hc : Convex ℝ (zModGtAdd y) := convex_convexHull ℝ _
  obtain ⟨v₀⟩ : Nonempty V := by
    by_contra hNeInProof
    rw [not_nonempty_iff] at hNeInProof
    have : Flat.Vleft y = 0 := by simp [Flat.Vleft]
    linarith
  obtain ⟨l₀, hl₀⟩ :=
    addEqSym F hD hc hR hγ hy T (subsetConvexHull y) hκ (by positivity : (0 : ℝ) < ε' / 3) h
  obtain ⟨l, hAlgebraMapNeZero, hl⟩ := ((eventually_gt_atTop 0).and ((Real.tendsto_log_atTop.comp
    tendsto_natCast_atTop_atTop).eventually_ge_atTop (max κ (l₀ : ℝ)))).exists
  obtain ⟨hLamEqMulNonneg_2, hLogMaxLeIff⟩ : κ ≤ Real.log l ∧ (l₀ : ℝ) ≤ Real.log l := max_le_iff.1 hl
  obtain ⟨ρ, hρ, realInProof_79⟩ :=
    exists_pos_mul_lt (by positivity : (0 : ℝ) < ε' / 3) (∑ j, (D.lengthInProof j + Real.log l))
  obtain ⟨m, hm0, hm, d, hd⟩ := logStrictBound_10 hD hLamEqMulNonneg_2 hρ
  have : Nonempty (Fin l) := ⟨⟨0, hAlgebraMapNeZero⟩⟩
  have : Nonempty (Fin m) := ⟨⟨0, hm0⟩⟩
  have : ∀ j, Nonempty (Fin (d j)) := fun j => ⟨⟨0, (hd j).1⟩⟩
  by_contra hcon
  push Not at hcon
  obtain ⟨ψ, hψ, hvalImpl⟩ := inlLeS F.toTensorValuation Subtype.val hy
    (fun V' _ _ y' => subtypeLeFlat F y V' y') (subsetConvexHull y v₀)
    (schemeAtNeZero D (Fin l) (Fin m) (fun j => Fin (d j)) h0)
    (Sum.map (elimPos_3 hD hc hR (subsetConvexHull y)) id)
    (Real.log l * ∑ b, sinInProof (D.valuationIdentity_11 b) + Real.log m * ∑ j, D.lengthInProof j + (e₀ - ε')) (by
      intro n u θ φ hn hφ hNeInProof
      obtain ⟨x₀, -⟩ := Function.ne_iff.1 hNeInProof
      rw [funext (schemeAtEqUpdateInr T (elimPos_3 hD hc hR (subsetConvexHull y)) u θ hφ x₀)] at hNeInProof ⊢
      refine ((F.valueNonnegNeIffLe Sum.inl _ ((updateInr u θ φ x₀).recInProof (T.finrankEqSubmodule n)) (fun _ _ => 1)
        (inlUpdateInr u θ φ x₀) (fun z => by simp) _).trans_eq (congrArg (fun p => F.val (labelledTensor _ p))
        (subtypeIdentity_6 hD hc hR (subsetConvexHull y)))).trans ((hcon n hn (updateInr u θ φ x₀)
        (fun h => hNeInProof (by rw [h]; rfl)) fun i => mulLeUpdateInr u θ φ x₀ hD
        (fun j => by simpa only [Fintype.card_fin] using (hd j).2.2) i).le.trans_eq ?_)
      rw [updateInrEqLog]
      simp only [Fintype.card_fin]
      ring)
  have fIdentity : (ψ.comapSubmodule Sum.inl).StrictDerivationCondition F.toTensorValuation Subtype.val id := fun S z => hψ S z
  obtain ⟨t, ht⟩ := iccLeSchemeAt F hD hc hR hy h0 (subsetConvexHull y) (FrameCondition := Fin l) (TrdegOverCondition := Fin m)
    (Dc := fun j => Fin (d j)) (by rw [Fintype.card_fin]) (by rw [Fintype.card_fin]) hLamEqMulNonneg_2 hρ
    (fun j => by rw [Fintype.card_fin]; exact (hd j).2.1) hm ψ hψ
  linarith [hl₀ t (ψ.comapSubmodule Sum.inl) fIdentity, mul_le_mul_of_nonneg_right hLogMaxLeIff
    (sum_nonneg fun b (_ : b ∈ univ) => valueNonneg_65 F hD hc hR hγ fIdentity t b)]

theorem equivIdentity_7 (T : FamImpl B Z W V X) (n q : ℕ) (z : B → Fin n → Fin q → Z) (w : B → Fin n → Fin q → W)
    (x : ∀ v, Fin n → Fin q → X v) : (T.finrankEqSubmodule q).finrankEqSubmodule n z w x = T.finrankEqSubmodule (n * q)
      (fun b => ((Equiv.curry _ _ Z).symm.trans (finProdFinEquiv.arrowCongr (.refl Z))) (z b))
      (fun b k => w b (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2)
      fun v k => x v (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2 := by
  simp only [FamImpl.finrankEqSubmodule]
  rw [← (finProdFinEquiv (m := n) (n := q)).prod_comp, Fintype.prod_prod_type]
  simp

end ArithmeticProofFramework.FlatRealization.UnusedSectionVarsConvexHullTheory
