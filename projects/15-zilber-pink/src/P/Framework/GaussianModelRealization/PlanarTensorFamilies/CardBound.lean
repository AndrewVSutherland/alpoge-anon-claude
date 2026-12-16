module

public import P.Framework.GaussianModelRealization.PlanarTensorFamilies.ProductSubmodules3

@[expose] public section

open Finset
noncomputable section
namespace ArithmeticProofFramework.FlatRealization.IteNeRightIffFlatTheory
open kroneckerMapTraceEnd
variable {a b : kroneckerMapTraceEnd}

theorem polynomialGNonnegBound {V : Type} {X Y : V → Type} [Fintype V] [DecidableEq V]
    [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)] (F : Flat) (o : V) {S : (∀ v, X v) → ℚ}
    {T : (∀ v, Y v) → ℚ} (y : V → EuclideanPlane) (A : ∀ v, X v → Y v → Polynomial ℚ) (e : ℕ)
    (h : PolynomialCoeffCondition A e S T) (h0 : S ≠ 0) (hT : T ≠ 0) {ws : ∀ v, X v → ℝ} {wt : ∀ v, Y v → ℝ} {c : ℝ}
    (hw : ∀ (x : ∀ v, X v) (z : ∀ v, Y v), T z ≠ 0 → (∀ v, A v (x v) (z v) ≠ 0) →
      ∑ v, ws v (x v) ≤ ∑ v, wt v (z v) + c) :
    (polynomialGNonneg F.toTensorValuation y).sSupInProof_2 S ws ≤ (polynomialGNonneg F.toTensorValuation y).sSupInProof_2 T wt + c :=
  (sSupBound_5 F.toTensorValuation y A e h h0 (wt := fun v z => wt v z + if v = o then c else 0)
    fun x z hz hA => by simpa [sum_add_distrib] using hw x z hz hA).trans
    (GNonnegMonoGNonnegData.sSupBound_3 _ hT fun _ _ => by simp [sum_add_distrib])

section hInlIdentity_26
variable {K V V' : Type} {X : V → Type} {X' : V' → Type} {y : V → EuclideanPlane} {y' : V' → EuclideanPlane}
  (S : ZModPlaceHpRecData K X X' y y')

open Classical in
def mvPolynomialEqAeval_3 [Zero K] [One K] (x₀ : ∀ v, X' v) (o : Option S.Z) (α : ∀ v, X v) (β : ∀ v, X' v) : K :=
  if ∀ v, some (S.p' v) ≠ o → β v = x₀ v then o.elim 1 fun z => S.A z α β else 0

open Classical in
def cardBound (x₀ x' : ∀ v, X' v) (o : Option S.Z) (v : V') : X' v :=
  if some (S.p' v) = o then x' v else x₀ v

theorem cardBoundIdentity_8 (x₀ x' : ∀ v, X' v) (v : V') : cardBound S x₀ x' (some (S.p' v)) v = x' v :=
  if_pos rfl

theorem cardBoundIdentity_4 [Zero K] [One K] {x₀ : ∀ v, X' v} {ζ : Option S.Z → ∀ v, X v}
    {η : Option S.Z → ∀ v, X' v} (h : ∀ o, mvPolynomialEqAeval_3 S x₀ o (ζ o) (η o) ≠ 0) :
    η = cardBound S x₀ fun v => η (some (S.p' v)) v := by
  classical
  funext o v
  unfold cardBound
  split_ifs with hvImpl
  · subst hvImpl; rfl
  · exact (ite_ne_right_iff.1 (h o)).1 v hvImpl

theorem cardBoundEqElim_2 [Zero K] [One K] (x₀ x' : ∀ v, X' v) (ζ : Option S.Z → ∀ v, X v)
    (o : Option S.Z) : mvPolynomialEqAeval_3 S x₀ o (ζ o) (cardBound S x₀ x' o) =
      o.elim 1 fun z => S.A z (fun v => ζ (some (S.p v)) v) x' := by
  classical
  have hc : ∀ v, some (S.p' v) ≠ o → cardBound S x₀ x' o v = x₀ v := fun v hvImpl => if_neg hvImpl
  rw [mvPolynomialEqAeval_3, if_pos hc]
  cases o with
  | none => rfl
  | some z =>
    refine S.loc z _ _ _ _ (fun v hvImpl => by rw [hvImpl]) fun v hvImpl => ?_
    exact if_pos (congrArg some hvImpl)

theorem prodEqSum_6 [CommSemiring K] [Fintype V'] [DecidableEq V'] [DecidableEq S.Z]
    [∀ v, Fintype (X' v)] (x₀ : ∀ v, X' v) (ζ : Option S.Z → ∀ v, X v) (t : (∀ v, X' v) → K) :
    ∑ η : Option S.Z → ∀ v, X' v, (∏ o, mvPolynomialEqAeval_3 S x₀ o (ζ o) (η o)) *
        t (fun v => η (some (S.p' v)) v) =
      ∑ x', (∏ z, S.A z (fun v => ζ (some (S.p v)) v) x') * t x' := by
  refine (Fintype.sum_of_injective (cardBound S x₀) (fun x₁ x₂ hx => funext fun v => ?_) _ _
    (fun η hη => ?_) fun x' => ?_).symm
  · rw [← cardBoundIdentity_8 S x₀ x₁, hx, cardBoundIdentity_8]
  · by_contra hNeInProof
    exact hη ⟨_, (cardBoundIdentity_4 S fun o h0 => hNeInProof (by
      rw [prod_eq_zero (mem_univ o) h0, zero_mul])).symm⟩
  · simp only [cardBoundEqElim_2, cardBoundIdentity_8, Fintype.prod_option, Option.elim, one_mul]
end hInlIdentity_26

theorem TotalDegreeTopCondition.lamNeZero (h : a.TotalDegreeTopCondition b) (h0 : a.T ≠ 0) : b.T ≠ 0 := fun hb => by
  obtain ⟨S, e, hc, -⟩ := h
  exact h0 (funext fun x => by simpa [hb] using (hc x e le_rfl).symm)

theorem TotalDegreeTopCondition.zModBound (F : Flat) (h : a.TotalDegreeTopCondition b) (h0 : a.T ≠ 0) : a.zMod_7 F ≤ b.zMod_7 F := by
  classical
  have hb := TotalDegreeTopCondition.lamNeZero h h0
  obtain ⟨S, e, hc, hw⟩ := h
  have evalIdentityNeZero_4 : ∀ {W : Type} {Z : W → Type} {U : Type} (q : W → U) {R : (∀ v, Z v) → ℚ},
      R ≠ 0 → push q R ≠ 0 := by
    intro _ _ _ q R hR
    obtain ⟨x, hx⟩ := Function.ne_iff.1 hR
    exact Function.ne_iff.2 ⟨fun _ v => x v, hx⟩
  have fib : ∀ {W : Type} [Fintype W] {Z : W → Type} (q : W → S.Z) (w : ∀ v, Z v → ℝ)
      (ζ : Option S.Z → ∀ v, Z v),
      ∑ o, ∑ v with some (q v) = o, w v (ζ o v) = ∑ v, w v (ζ (some (q v)) v) := fun q w ζ => by
    rw [← sum_fiberwise univ fun v => some (q v)]
    exact sum_congr rfl fun o _ => sum_congr rfl fun v hvImpl => by rw [(mem_filter.1 hvImpl).2]
  obtain ⟨x₀, -⟩ := Function.ne_iff.1 hb
  let y : Option S.Z → EuclideanPlane := fun o => o.elim 0 S.place
  have singleIdentity := sSupIdentity_4 F.toTensorValuation (some ∘ S.p) h0 y a.wt
  have evalIdentity := sSupIdentity_4 F.toTensorValuation (some ∘ S.p') hb y b.wt
  rw [show y ∘ (some ∘ S.p) = a.y from (funext S.hp).symm] at singleIdentity
  rw [show y ∘ (some ∘ S.p') = b.y from (funext S.hp').symm] at evalIdentity
  unfold kroneckerMapTraceEnd.zMod_7
  rw [← singleIdentity, ← evalIdentity]
  have key := polynomialGNonnegBound (c := b.finsuppStrictBound - a.finsuppStrictBound) F none y
    (ws := fun o α => ∑ v with (some ∘ S.p) v = o, a.wt v (α v))
    (wt := fun o α => ∑ v with (some ∘ S.p') v = o, b.wt v (α v))
    (fun o α β => mvPolynomialEqAeval_3 S x₀ o α β) e ?_ (evalIdentityNeZero_4 (some ∘ S.p) h0)
    (evalIdentityNeZero_4 (some ∘ S.p') hb) ?_
  · linarith
  · intro ζ i hi
    simpa [push] using (congrArg (Polynomial.coeff · i)
      (prodEqSum_6 S _ ζ fun x' => Polynomial.C (b.T x'))).trans (hc _ i hi)
  · intro ζ η hη hA
    have hs := cardBoundIdentity_4 S hA
    have := hw (fun v => ζ (some (S.p v)) v) (fun v => η (some (S.p' v)) v) hη fun z => by
      have h1 := cardBoundEqElim_2 S x₀ (fun v => η (some (S.p' v)) v) ζ (some z)
      rw [← hs] at h1
      have h2 := hA (some z)
      rwa [h1] at h2
    simp only [Function.comp_apply, fib]
    simp only [kroneckerMapTraceEnd.supportLeUniv] at this
    linarith

theorem MatrixTranslateIsSymmPhaseCases.asIdealEqP (h : a.MatrixTranslateIsSymmPhaseCases b) : a.TotalDegreeTopCondition b := by
  obtain ⟨S, hT, hw⟩ := h
  refine ⟨⟨S.Z, S.place, S.p, S.p', S.hp, S.hp', fun z x x' => Polynomial.C (S.A z x x'),
    fun z x₁ x₂ x₁' x₂' h h' => by rw [S.loc z x₁ x₂ x₁' x₂' h h']⟩, 0,
    fun x i hi => ?_, fun x x' hb hA => hw x x' hb fun z => Polynomial.C_ne_zero.1 (hA z)⟩
  obtain rfl := Nat.le_zero.1 hi
  have : ∑ x', (∏ z, Polynomial.C (S.A z x x')) * Polynomial.C (b.T x') =
      Polynomial.C (a.T x) := by
    simp only [hT x, map_sum, map_mul, map_prod]
  simpa using congrArg (Polynomial.coeff · 0) this

theorem MatrixTranslateIsSymmPhaseCases.lamNeZero (h : a.MatrixTranslateIsSymmPhaseCases b) (h0 : a.T ≠ 0) : b.T ≠ 0 := TotalDegreeTopCondition.lamNeZero (MatrixTranslateIsSymmPhaseCases.asIdealEqP h) h0

theorem MatrixTranslateIsSymmPhaseCases.zModBound (F : Flat) (h : a.MatrixTranslateIsSymmPhaseCases b) (h0 : a.T ≠ 0) : a.zMod_7 F ≤ b.zMod_7 F :=
  TotalDegreeTopCondition.zModBound F (MatrixTranslateIsSymmPhaseCases.asIdealEqP h) h0

theorem ZXCondition.lamNeZero (h : a.ZXCondition b) (h0 : a.T ≠ 0) : b.T ≠ 0 := by
  induction h with
  | refl => exact h0
  | tail _ hs ih => exact MatrixTranslateIsSymmPhaseCases.lamNeZero hs ih

theorem ZXCondition.zModBound (F : Flat) (h : a.ZXCondition b) (h0 : a.T ≠ 0) : a.zMod_7 F ≤ b.zMod_7 F := by
  induction h with
  | refl => exact le_rfl
  | tail hab hs ih => exact ih.trans (MatrixTranslateIsSymmPhaseCases.zModBound F hs (ZXCondition.lamNeZero hab h0))

theorem MatrixTranslateIsSymmPhaseCases.eqvInProof_13 (S : ZModPlaceHpRecData Prop a.X b.X a.y b.y)
    (hT : ∀ x x', b.T x' ≠ 0 → (∀ z, S.A z x x') → a.T x = b.T x' ∧ a.supportLeUniv x ≤ b.supportLeUniv x')
    (huniq : ∀ x x₁ x₂, b.T x₁ ≠ 0 → b.T x₂ ≠ 0 → (∀ z, S.A z x x₁) → (∀ z, S.A z x x₂) →
      x₁ = x₂)
    (hex : ∀ x, a.T x ≠ 0 → ∃ x', b.T x' ≠ 0 ∧ ∀ z, S.A z x x') : a.MatrixTranslateIsSymmPhaseCases b := by
  classical
  refine ⟨⟨S.Z, S.place, S.p, S.p', S.hp, S.hp', fun z x x' => if S.A z x x' then 1 else 0,
    fun z x₁ x₂ x₁' x₂' h h' => by simp only [S.loc z x₁ x₂ x₁' x₂' h h']⟩,
    fun x => ?_, fun x x' hb hA => (hT x x' hb fun z => by simpa using hA z).2⟩
  simp only [Fintype.prod_boole, ite_mul, one_mul, zero_mul]
  by_cases hx : ∃ x', b.T x' ≠ 0 ∧ ∀ z, S.A z x x'
  · obtain ⟨x', hb, hr⟩ := hx
    rw [sum_eq_single x', if_pos hr, (hT x x' hb hr).1]
    · intro x₂ _ hNeInProof
      by_cases hb₂ : b.T x₂ = 0
      · simp [hb₂]
      · exact if_neg fun hr₂ => hNeInProof (huniq x x₂ x' hb₂ hb hr₂ hr)
    · simp
  · simp only [not_exists, not_and, not_forall] at hx
    rw [sum_eq_zero fun x' _ => ?_]
    · refine not_not.1 fun hNeInProof => ?_
      obtain ⟨x', hb, hr⟩ := hex x hNeInProof
      obtain ⟨z, hz⟩ := hx x' hb
      exact hz (hr z)
    · by_cases hb : b.T x' = 0
      · simp [hb]
      · obtain ⟨z, hz⟩ := hx x' hb
        exact if_neg fun h => hz (h z)

theorem MatrixTranslateIsSymmPhaseCases.locComapSubmodule (h : b.V → a.V) (hy : ∀ v, b.y v = a.y (h v)) (f : ∀ v, a.X v → ℚ)
    (r : ∀ v, a.X (h v) → b.X v) (hT : ∀ z, a.T z = (∏ v, f v (z v)) * b.T fun v => r v (z (h v)))
    (hw : ∀ z, a.T z ≠ 0 → a.supportLeUniv z ≤ b.supportLeUniv fun v => r v (z (h v))) : a.MatrixTranslateIsSymmPhaseCases b := by
  classical
  refine ⟨⟨a.V, a.y, id, h, fun _ => rfl, hy,
    fun u x x' => f u (x u) * if ∀ v, h v = u → x' v = r v (x (h v)) then 1 else 0,
    fun u x₁ x₂ x₁' x₂' e e' => ?_⟩, fun x => ?_, fun x x' hb hA => ?_⟩
  · rw [e u rfl, if_congr (forall_congr' fun v => imp_congr_right fun hvImpl => by
      rw [e' v hvImpl, e (h v) hvImpl]) rfl rfl]
  · have hi : ∀ x' : ∀ v, b.X v, (∏ u, if ∀ v, h v = u → x' v = r v (x (h v)) then 1 else 0) =
        if x' = fun v => r v (x (h v)) then (1 : ℚ) else 0 := fun x' => by
      rw [Fintype.prod_boole]
      exact if_congr ⟨fun H => funext fun v => H _ v rfl, fun H u v _ => H ▸ rfl⟩ rfl rfl
    simp only [prod_mul_distrib, hi]
    simp only [mul_ite, mul_one, mul_zero, ite_mul, zero_mul, sum_ite_eq', mem_univ, ite_true, hT x]
  · obtain rfl : x' = fun v => r v (x (h v)) := funext fun v =>
      (ite_ne_right_iff.1 (right_ne_zero_of_mul (hA (h v)))).1 v rfl
    exact hw x (by
      rw [hT x]
      exact mul_ne_zero (prod_ne_zero_iff.2 fun u _ => left_ne_zero_of_mul (hA u)) hb)

theorem MatrixTranslateIsSymmPhaseCases.finiteRangeBddAbove (h : b.V → a.V) (hy : ∀ v, b.y v = a.y (h v)) (p : ∀ v, a.X v → Prop)
    (r : ∀ v, a.X (h v) → b.X v) (hT : ∀ z, (∀ v, p v (z v)) → a.T z = b.T fun v => r v (z (h v)))
    (h0 : ∀ z, a.T z ≠ 0 → ∀ v, p v (z v))
    (hw : ∀ z, a.T z ≠ 0 → a.supportLeUniv z ≤ b.supportLeUniv fun v => r v (z (h v))) : a.MatrixTranslateIsSymmPhaseCases b := by
  classical
  refine MatrixTranslateIsSymmPhaseCases.locComapSubmodule h hy (fun v x => if p v x then 1 else 0) r (fun z => ?_) hw
  rw [Fintype.prod_boole]
  split_ifs with hp
  · rw [one_mul, hT z hp]
  · rw [zero_mul]
    exact not_not.1 fun hNeInProof => hp (h0 z hNeInProof)

theorem inlIdentity_4 (a b : kroneckerMapTraceEnd) (z : ∀ v, (a.mul b).X v) :
    (a.mul b).supportLeUniv z = a.supportLeUniv (fun v => z (.inl v)) + b.supportLeUniv fun v => z (.inr v) := by
  rw [kroneckerMapTraceEnd.supportLeUniv, show ∑ v, (a.mul b).wt v (z v) = _ from Fintype.sum_sum_type _]
  simp only [kroneckerMapTraceEnd.supportLeUniv, kroneckerMapTraceEnd.mul]
  ring

end ArithmeticProofFramework.FlatRealization.IteNeRightIffFlatTheory
