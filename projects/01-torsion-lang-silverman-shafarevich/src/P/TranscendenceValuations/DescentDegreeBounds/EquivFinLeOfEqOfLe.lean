import P.TranscendenceValuations.NumberFieldDescent.UncurryAck
import P.TranscendenceValuations.DescentDegreeBounds.UncurryTotalDegree
import P.TranscendenceValuations.DescentDegreeBounds.DPosBind
set_option autoImplicit false

namespace SmallPointsDescent.P
end SmallPointsDescent.P
namespace SmallPointsDescentNumberField.P
open SmallPointsDescent SmallPointsDescent.P
variable [matrixInProof_40]
open MvPolynomial ValuationHeightToolkit FunctionFieldHeights UniformBoundedness EffectiveElimination Arithmetic.V.EffectiveForm Sum
open Fintype (card)
noncomputable section
namespace LeOfAddLeRightLeOfAddLeLeftTheory
variable {σ K Λ A B : Type} {g : ℕ}
theorem aevalEqSupport [CommRing A] [CommRing B] [Algebra ℤ A] [Algebra ℤ B] (φ : A →+* B) (t : σ → A) (H : MvPolynomial σ ℤ) :
    φ (aeval t H) = aeval (fun i => φ (t i)) H := by
  rw [map_aeval, aeval_eq_eval₂Hom]
  exact congrArg (eval₂Hom · _ H) (Subsingleton.elim _ _)
theorem zModMatrix [Field A] [Fintype σ] [Fintype K] (O : ValuationSubring A) (y : σ → A) (e : K ≃ σ) : valueGroupInProof O (fun k => y (e k)) = valueGroupInProof O y :=
  le_antisymm (Finset.sup_le fun k _ => Finset.le_sup (f := fun i => O.valuation (y i)) (Finset.mem_univ _))
    (Finset.sup_le fun i _ => (congrArg (O.valuation <| y ·) (e.apply_symm_apply i)).ge.trans
      (Finset.le_sup (f := fun k => O.valuation (y (e k))) (Finset.mem_univ _)))
variable [Fintype σ] [DecidableEq σ]
def finsuppAntidiagIffDegree (μ : σ → Fin (g + 1)) : σ →₀ ℕ := Finsupp.equivFunOnFinite.symm fun i => μ i
def mvPolynomialIdentity_8 (e : σ → K) (i : (σ → Fin (g + 1)) → Λ) : MvPolynomial (K ⊕ Λ) ℤ := ∑ μ, X (inr (i μ)) * ∏ s, X (inl (e s)) ^ (μ s : ℕ)
theorem aevalEqSum_4 [CommRing A] [Algebra ℤ A] (e : σ → K) (i : (σ → Fin (g + 1)) → Λ) (w : K → A) (m : Λ → A) :
    aeval (Sum.elim w m) (mvPolynomialIdentity_8 e i) = ∑ μ, m (i μ) * ∏ s, w (e s) ^ (μ s : ℕ) := by simp [mvPolynomialIdentity_8]
theorem ex [Field A] [CharZero A] {π : MvPolynomial σ ℚ} (h : π.totalDegree ≤ g) (w : σ → A) :
    ∑ μ : σ → Fin (g + 1), (π.coeff (finsuppAntidiagIffDegree μ) : A) * ∏ s, w s ^ (μ s : ℕ) = aeval w π := by
  rw [aeval_def, eval₂_eq', Finset.sum_subset (s₂ := Finset.univ.image (finsuppAntidiagIffDegree (g := g))) (fun d m => Finset.mem_image.2 ⟨fun i => ⟨d i,
    Nat.lt_succ_of_le ((monomial_le_degreeOf i m).trans ((degreeOf_le_totalDegree π i).trans h))⟩, Finset.mem_univ _,
      Finsupp.ext fun _ => rfl⟩) fun d _ n => by rw [notMem_support_iff.1 n, map_zero, zero_mul],
    Finset.sum_image fun _ _ _ _ h => _root_.funext fun i => Fin.ext (DFunLike.congr_fun h i)]
  rfl
theorem contDiffAtEqFderiv (h : card σ ≤ g) : Le 3 (T 0 g) (card (σ → Fin (g + 1))) := by
  rw [Fintype.card_fun, Fintype.card_fin]
  exact ((Le.subInProof_2 (xBound_2 0 g)).add .ackBound).pow (.subInProof_2 (cardLeMinpoly 0 h))
theorem boundedDegree_61 (h : card σ ≤ g) (e : σ → K) (i : (σ → Fin (g + 1)) → Λ) : Bounded (T 4 g) (mvPolynomialIdentity_8 e i) :=
  have x : ∀ o, Bounded 1 (X o : MvPolynomial (K ⊕ Λ) ℤ) := (fromBlocksIdentity _ σ 0 0 0 0).2.2.1
  (fromBlocksIdentity _ σ _ _ _ 0).1 (cMFieldProperties 4 0 ((Le.add .ackBound ((Le.subInProof_2 (cardLeMinpoly 0 h)).mul (.subInProof_2 (xBound_2 0 g)))).add (contDiffAtEqFderiv h)))
    ((fromBlocksIdentity _ _ (1 + card σ * g) 0 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 _ _ fun μ _ => (fromBlocksIdentity _ σ _ _ _ _).2.2.2.2.2.2.1 (x _)
      ((fromBlocksIdentity _ σ g 0 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 _ _ fun s _ => (fromBlocksIdentity _ σ _ g _ 0).1 ((mul_one _).trans_le (μ s).is_le)
        ((fromBlocksIdentity _ σ 1 0 _ 0).2.2.2.2.2.2.2.1 (x _) _)).2).1
end LeOfAddLeRightLeOfAddLeLeftTheory
open LeOfAddLeRightLeOfAddLeLeftTheory
attribute [local irreducible] T W in
theorem cardLeOfAddLeRight (ht : AffineHeightInlIdentityCondition) : IsAlgClosedCharZeroCondition_7 := fun L κ B₀ A₁ A₂ ι 𝒜 τ ρ _ _ _ _ _ _ _ _ _ _ _ n g e D w S π₁ π₂ F p q s b dg cr evalEqZero_3 c e0 d₁ d₂ bindEqAlgebraMap bs hF hq coeffIffRange => by
  classical
  have c₂ : card (B₀ ⊕ κ) ≤ g := le_of_add_le_right evalEqZero_3.2.1
  have c₁ : card B₀ ≤ g := le_of_add_le_left (Fintype.card_sum.ge.trans c₂)
  have boundedDegreeRename_2 : ∀ {σ : Type} {a} {P : MvPolynomial σ ℤ}, Bounded a P → a ≤ T 9 g → Bounded (T 9 g) P := fun h l => (fromBlocksIdentity _ κ _ _ _ 0).1 l h
  let Λ := A₁ × (B₀ → Fin (g + 1)) ⊕ A₂ × (B₀ ⊕ κ → Fin (g + 1))
  let θ : (B₀ ⊕ κ) ⊕ A₁ ⊕ A₂ → MvPolynomial ((B₀ ⊕ κ) ⊕ Λ) ℤ :=
    Sum.elim (fun l => X (inl l)) (Sum.elim (fun a => mvPolynomialIdentity_8 inl fun μ => inl (a, μ)) fun a => mvPolynomialIdentity_8 id fun μ => inr (a, μ))
  have hMulLeMulOfNonnegLeftIdentity_12 : ∀ o, Bounded (T 4 g) (θ o) := by
    rintro (l | a | a)
    exacts [(fromBlocksIdentity _ κ _ _ _ 0).1 (le_trans (by decide) (containsSpecialLinear 4 g)) ((fromBlocksIdentity _ κ 0 0 0 0).2.2.1 _), boundedDegree_61 c₁ _ _, boundedDegree_61 c₂ _ _]
  let lam : Λ → ℚ := Sum.elim (fun a => (π₁ a.1).coeff (finsuppAntidiagIffDegree a.2)) fun a => (π₂ a.1).coeff (finsuppAntidiagIffDegree a.2)
  have e1 : ∀ o, aeval (Sum.elim w fun l => (lam l : L)) (θ o) =
      Sum.elim w (Sum.elim (fun a => aeval (w ∘ inl) (π₁ a)) fun a => aeval w (π₂ a)) o := by
    rintro (l | a | a)
    exacts [aeval_X _ _, (aevalEqSum_4 _ _ _ _).trans (ex (d₁ a) (w ∘ inl)), (aevalEqSum_4 _ _ _ _).trans (ex (d₂ a) w)]
  have G : ∀ {a} j, a ≤ g → Le j (T 0 g) a := fun _ h => .subInProof_2 (cardLeMinpoly 0 h)
  obtain ⟨mu, h1, h2⟩ := ht L _ Λ ι 𝒜 n (T 9 g) e D w S lam (fun a => aeval θ (F a)) (fun a => card (ρ a)) (fun _ => card τ)
    (fun a i => θ (inr (inr (p a ((Fintype.equivFin _).symm i))))) (θ (inr (inr q))) (fun a k => s a ((Fintype.equivFin τ).symm k)) cr
    ⟨evalEqZero_3.1, cardLeMinpoly 9 evalEqZero_3.2.1, fun l => (evalEqZero_3.2.2 l).imp fun _ h => ⟨h.1, boundedDegreeRename_2 h.2.1 (xBound_2 9 g), h.2.2⟩⟩ (by
      rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_prod, add_assoc _ e]
      exact cMFieldProperties 6 0 ((((G 3 (by omega)).mul (contDiffAtEqFderiv c₁)).add ((G 3 (by omega)).mul (contDiffAtEqFderiv c₂))).add (G 5 (by omega)))) e0
    (fun a => boundedDegreeRename_2 ((fromBlocksIdentity _ _ g _ _ 0).2.2.2.2.2.2.2.2.2.2.2.1 (bindEqAlgebraMap a) θ hMulLeMulOfNonnegLeftIdentity_12)
      (cMFieldProperties 2 4 ((Le.subInProof_2 (xBound_2 4 g)).add ((Le.subInProof_2 (xBound_2 4 g)).mul (.subInProof_2 le_rfl)))))
    (boundedDegreeRename_2 (hMulLeMulOfNonnegLeftIdentity_12 _) (unfoldContainsSpecialLinearLe (by omega) le_rfl)) (fun a => ⟨fun _ => boundedDegreeRename_2 (hMulLeMulOfNonnegLeftIdentity_12 _) (unfoldContainsSpecialLinearLe (by omega) le_rfl), fun _ => boundedDegreeRename_2 (bs _ _) (xBound_2 9 g)⟩)
    (fun a => by rw [comp_aeval_apply, _root_.funext e1]; exact hF a) ((e1 _).trans_ne hq) fun a i => by
      rw [e1, e1, _root_.funext fun O => zModMatrix O (fun k => aeval w (s a k)) (Fintype.equivFin τ).symm]
      exact coeffIffRange a _
  refine ⟨fun a => ∑ μ, mu (inl (a, μ)) * ∏ t, (b t : AlgebraicClosureCarrier) ^ (μ t : ℕ),
    fun x a => aeval (Sum.elim (fun l => ((Sum.elim b x l : NumberFieldFinrankCarrier) : AlgebraicClosureCarrier)) mu) (θ (inr (inr a))), fun x u hu sp => ?_⟩
  have e2 : ∀ a, aeval (Sum.elim (fun l => ((Sum.elim b x l : NumberFieldFinrankCarrier) : AlgebraicClosureCarrier)) mu) (aeval θ (F a)) = aeval u (F a) := fun a => by
    rw [comp_aeval_apply, hu]
    refine congrArg (aeval · _) (_root_.funext ?_)
    rintro (l | a | a)
    exacts [aeval_X _ _, aevalEqSum_4 _ _ _ _, rfl]
  subst hu
  refine ⟨fun a => (e2 _).symm.trans (h1 _ sp a), fun H H1 ne hH => ?_⟩
  obtain ⟨h3, h4⟩ := h2 matrixInProof_40.K (Sum.elim b x) H _ dg H1
    (fun f z => (map_eq_zero (algebraMap NumberFieldFinrankCarrier AlgebraicClosureCarrier)).1 ((aevalEqSupport _ _ f).trans (sp f z))) ne fun l =>
    (EffectiveElimination.C.ImpHidingTheory.affineHeightEqLogHeight_2 (algebraMap NumberFieldFinrankCarrier AlgebraicClosureCarrier) _).ge.trans (le_of_eq_of_le (b := affineHeightImpl ![1, ((Sum.elim b x l : NumberFieldFinrankCarrier) : AlgebraicClosureCarrier)])
      (congrArg affineHeightImpl (_root_.funext (Fin.forall_fin_two.2 ⟨map_one (algebraMap NumberFieldFinrankCarrier AlgebraicClosureCarrier), rfl⟩))) (hH l))
  refine ⟨(e2 _).symm.trans_ne h3, fun a hvImpl => ?_⟩
  have := h4 a (Finset.univ.map .inl) fun O o => (hvImpl O fun l => o _ (Finset.mem_map_of_mem _ (Finset.mem_univ l))).imp fun ξ =>
    (zModMatrix O (fun k => aeval (Sum.elim b x) (s a k)) (Fintype.equivFin τ).symm).trans
  rw [Finset.card_map] at this
  refine le_trans (mul_le_mul_of_nonneg_left (le_of_eq_of_le (congrArg affineHeightImpl (_root_.funext fun i => ?_))
    (UniformBoundedness.ModelEmbZetaZetaData.affineHeightBound _ (Fintype.equivFin (ρ a)))) e.cast_nonneg) (this.trans (add_le_add ((EffectiveElimination.C.ImpHidingTheory.affineHeightEqLogHeight_2 (algebraMap NumberFieldFinrankCarrier AlgebraicClosureCarrier) _).ge.trans
      (le_of_eq_of_le (congrArg affineHeightImpl (_root_.funext fun i => aevalEqSupport _ _ _)) (UniformBoundedness.ModelEmbZetaZetaData.affineHeightBound (fun k => aeval (fun l => ((Sum.elim b x l : NumberFieldFinrankCarrier) : AlgebraicClosureCarrier)) (s a k))
        (Fintype.equivFin τ).symm))) le_rfl))
  simp only [Function.comp_apply, Equiv.symm_apply_apply]

end
end SmallPointsDescentNumberField.P
