module

public import P.Framework.GaussianModelRealization.PlanarTensorFamilies.ComapSubmodule
import P.Framework.GaussianModelRealization.PlanarTensorFamilies.ProductSubmodulesGt
import P.Framework.GaussianModelRealization.PlanarTensorFamilies.ProdConstOneEmpty
import P.Framework.GaussianModelRealization.PlanarTensorFamilies.AddIdentity

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace ArithmeticProofFramework.FlatRealization

variable {A B ι κ ι' κ' : Type} [Fintype A] [Fintype B] [Fintype ι] [Fintype κ] [Fintype ι']
  [Fintype κ'] (F : Flat)

theorem adjoinIdentityMatrix {s R G : ℝ} (hG : 0 < G) (b : κ → mvPolynomialMatrix A) (a : ι → mvPolynomialMatrix A) (m : Matrix κ ι ℚ)
    (b' : κ' → mvPolynomialMatrix B) (a' : ι' → mvPolynomialMatrix B) (m' : Matrix κ' ι' ℚ) (hR : 0 ≤ R)
    (hb : ∀ k, (b k).idealMembership ≤ R) (ha : ∀ i, (a i).idealMembership ≤ R)
    (hb' : ∀ k, (b' k).idealMembership ≤ R) (ha' : ∀ i, (a' i).idealMembership ≤ R) [Nonempty A] [Nonempty B] :
    let P := (adjoinIdentity s (fun k : κ × κ' => (b k.1).mul (b' k.2))
      (fun i : ι × ι' => (a i.1).mul (a' i.2)) (Matrix.kroneckerMap (· * ·) m m')).ex F G
    let Q := (adjoinIdentity s b a m).ex F G * (adjoinIdentity s b' a' m').ex F G
    Q ≤ P ∧ P ≤ Q * Real.exp (7 * R *
      (Real.log (Fintype.card (ι × ι')) + Real.log (Fintype.card (κ × κ'))) / G) := by
  have n := mvPolynomialMatrix.normBoundInProof_6 (A := A)
  have n' := mvPolynomialMatrix.normBoundInProof_6 (A := B)
  refine ⟨ProdConstOnePropextTheory.adjoinIdentityBound F b a m b' a' m' hG, ?_⟩
  refine (ProdConstOnePropextTheory.adjoinIdentityBound_4 F b a m b' a' m' hG hR (fun k l => (n _ l).trans (hb k))
    (fun i l => (n _ l).trans (ha i)) (fun k l => (n' _ l).trans (hb' k))
    (fun i l => (n' _ l).trans (ha' i))).trans ?_
  have := Real.pi_le_four
  gcongr
  · exact mul_nonneg (kroneckerMapTraceEnd.valueNonneg_16 ..) (kroneckerMapTraceEnd.valueNonneg_16 ..)
  · linarith

theorem mulIdentity_69 (s G : ℝ) (t u : mvPolynomialMatrix A) (t' u' : mvPolynomialMatrix B) :
    (evalEqZero s (t.mul t') (u.mul u')).ex F G = (evalEqZero s t u).ex F G * (evalEqZero s t' u').ex F G :=
  ProdConstOnePropextTheory.mulIdentity_69 F s G t u t' u'
theorem adjoinIdentityEqExp_4 (s G c d : ℝ) (b : κ → mvPolynomialMatrix A) (a : ι → mvPolynomialMatrix A) (m : Matrix κ ι ℚ) :
    (adjoinIdentity s (fun k => (b k).up d) (fun i => (a i).up c) m).ex F G =
      Real.exp ((c + d) / G) * (adjoinIdentity s b a m).ex F G := by
  rw [adjoinIdentityEqExp, add_comm]
theorem productSubmodulesEqProd {P : Type} [Fintype P] [DecidableEq P] {A : P → Type} [∀ p, Fintype (A p)]
    (s G : ℝ) (t u : ∀ p, mvPolynomialMatrix (A p)) :
    (evalEqZero s (mvPolynomialMatrix.productSubmodules t) (mvPolynomialMatrix.productSubmodules u)).ex F G = ∏ p, (evalEqZero s (t p) (u p)).ex F G :=
  ProdConstOnePropextTheory.productSubmodulesEqProd F s G t u
theorem productSubmodulesGt {P : Type} [Fintype P] [DecidableEq P] (s : ℝ) {G : ℝ} (hG : 0 < G)
    (t : mvPolynomialMatrix A) (a : ι → mvPolynomialMatrix A) :
    (adjoinIdentity s (fun _ : Unit => t) a fun _ _ => 1).ex F G ^ Fintype.card P ≤
      (adjoinIdentity s (fun _ : Unit => mvPolynomialMatrix.productSubmodules fun _ : P => t) (fun f : P → ι => mvPolynomialMatrix.productSubmodules fun p => a (f p))
        fun _ _ => 1).ex F G :=
  ProdConstOnePropextTheory.productSubmodulesGt F hG t a
theorem zXConditionShift (s s' : ℝ) (t u : mvPolynomialMatrix A) : (evalEqZero (s + s') t u).ZXCondition
    ((evalEqZero s (mvPolynomialMatrix.subInProof_9 A) u).mul ((evalEqZero s' t (mvPolynomialMatrix.subInProof_9 A)).shift !₂[0, s])) :=
  ProdConstOnePropextTheory.zXConditionShift s s' t u

theorem zXConditionShift_2 (s : ℝ) (τ u : mvPolynomialMatrix A) : (evalEqZero s τ u).ZXCondition ((evalEqZero s (mvPolynomialMatrix.subInProof_9 A) u).mul
    ((evalEqZero 0 τ (mvPolynomialMatrix.subInProof_9 A)).shift !₂[0, s])) := by
  simpa using zXConditionShift s 0 τ u

variable {S C R C' R' : Type} {𝒜 ℬ : S → Type} [∀ σ, Fintype (𝒜 σ)] [∀ σ, Fintype (ℬ σ)]
  {𝒰 : Filter S} [𝒰.NeBot] {s : ℝ} {u : C → ∀ σ, mvPolynomialMatrix (𝒜 σ)} {t : R → ∀ σ, mvPolynomialMatrix (𝒜 σ)}
  {u' : C' → ∀ σ, mvPolynomialMatrix (ℬ σ)} {t' : R' → ∀ σ, mvPolynomialMatrix (ℬ σ)}

theorem TagMatrixCondition_3.mul (hs : 0 < s) {r : CardMonoCondition C R} {r' : CardMonoCondition C' R'} {r₂ : CardMonoCondition (C × C') (R × R')}
    (h : TagMatrixCondition_3 F 𝒰 s u t r) (h' : TagMatrixCondition_3 F 𝒰 s u' t' r')
    (h₂ : TagMatrixCondition_3 F 𝒰 s (fun c σ => (u c.1 σ).mul (u' c.2 σ)) (fun k σ => (t k.1 σ).mul (t' k.2 σ)) r₂)
    (hu : TendstoIdealMembershipCondition 𝒰 u) (ht : TendstoIdealMembershipCondition 𝒰 t) (hu' : TendstoIdealMembershipCondition 𝒰 u') (ht' : TendstoIdealMembershipCondition 𝒰 t')
    (hA : ∀ᶠ σ in 𝒰, Nonempty (𝒜 σ) ∧ Nonempty (ℬ σ))
    (b : κ → Tag R) (a : ι → Tag C) (m : Matrix κ ι ℚ) (b' : κ' → Tag R') (a' : ι' → Tag C')
    (m' : Matrix κ' ι' ℚ) :
    r₂.N (fun k : κ × κ' => (b k.1).mul (b' k.2)) (fun i : ι × ι' => (a i.1).mul (a' i.2))
      (Matrix.kroneckerMap (· * ·) m m') = r.N b a m * r'.N b' a' m' := by
  obtain ⟨ρ, hρ, h0, hIsUnitEqBy_3, hMaximalIdealEqIdeal⟩ := RpowSumBoolTheory.tendstoBound_14 hu ht (fun i => (a i).c) (b · |>.c)
  obtain ⟨ρ', hLamBound_4, h0Impl, hCone_6, hH0_3⟩ :=
    RpowSumBoolTheory.tendstoBound_14 hu' ht' (fun i => (a' i).c) (b' · |>.c)
  have l₂ := h₂ (fun k : κ × κ' => (b k.1).mul (b' k.2)) (fun i : ι × ι' => (a i.1).mul (a' i.2))
    (Matrix.kroneckerMap (· * ·) m m')
  simp only [Tag.mul, mul_add, neg_add, ← TagTransposeTransposeTheory.addIdentity_230] at l₂
  rw [← NNReal.coe_inj, NNReal.coe_mul]
  have l := (h b a m).mul (h' b' a' m')
  refine le_antisymm (le_of_tendsto_of_tendsto l₂ (RpowSumBoolTheory.tendstoGtExp (s := s) l
    (hρ.add hLamBound_4 |>.trans (by simp)) (Real.log (Fintype.card (ι × ι')) +
      Real.log (Fintype.card (κ × κ')))) ?_) (le_of_tendsto_of_tendsto l l₂ ?_) <;>
    filter_upwards [hA] with σ ⟨_, _⟩
  · exact ProdConstOnePropextTheory.adjoinIdentityBound_4 F (fun k => (t (b k).c σ).up (-(s * (b k).h)))
      (fun i => (u (a i).c σ).up (s * (a i).h)) m (fun k => (t' (b' k).c σ).up (-(s * (b' k).h)))
      (fun i => (u' (a' i).c σ).up (s * (a' i).h)) m' hs (add_nonneg (h0 σ) (h0Impl σ))
      (fun k l => (hMaximalIdealEqIdeal σ k l).trans (le_add_of_nonneg_right (h0Impl σ)))
      (fun i l => (hIsUnitEqBy_3 σ i l).trans (le_add_of_nonneg_right (h0Impl σ)))
      (fun k l => (hH0_3 σ k l).trans (le_add_of_nonneg_left (h0 σ)))
      (fun i l => (hCone_6 σ i l).trans (le_add_of_nonneg_left (h0 σ)))
  · exact ProdConstOnePropextTheory.adjoinIdentityBound F (fun k => (t (b k).c σ).up (-(s * (b k).h)))
      (fun i => (u (a i).c σ).up (s * (a i).h)) m (fun k => (t' (b' k).c σ).up (-(s * (b' k).h)))
      (fun i => (u' (a' i).c σ).up (s * (a' i).h)) m' hs

private theorem TagMatrixCondition_3.elimNNReal (hs : 0 < s) {r : CardMonoCondition C R} (h : TagMatrixCondition_3 F 𝒰 s u t r) {τ t₀ : R}
    {ρ : S → ℝ} (hρ : Tendsto ρ 𝒰 (𝓝 0)) (h0 : ∀ σ, 0 ≤ ρ σ)
    (hY : ∀ᶠ σ in 𝒰, ∃ Y : kroneckerMapTraceEnd, Y.T ≠ 0 ∧ Y.zMod_7 F ≤ 0 ∧ (∀ v, ‖Y.y v‖ ≤ ρ σ) ∧
      (t τ σ).ZXCondition (ProdConstOnePropextTheory.comapSubmodule_3 (t t₀ σ) Y)) : r.TagMatrixCondition_2 τ t₀ := by
  intro ι κ _ _ b a m c
  have e : ∀ (x : R) σ, (fun o : Option κ => (t (o.elim ⟨x, c⟩ b).c σ).up
      (-(s * (o.elim ⟨x, c⟩ b).h))) =
      fun o => o.elim ((t x σ).up (-(s * c))) fun k => (t (b k).c σ).up (-(s * (b k).h)) := by
    intro x σ; funext o; cases o <;> rfl
  have l := h (fun o => o.elim ⟨τ, c⟩ b) a m
  have l₀ := RpowSumBoolTheory.tendstoGtExp (s := s) (h (fun o => o.elim ⟨t₀, c⟩ b) a m) hρ
    (Real.log 2)
  simp only [e] at l l₀
  refine NNReal.coe_le_coe.1 (le_of_tendsto_of_tendsto l l₀ ?_)
  filter_upwards [hY] with σ ⟨Y, hT, hvImpl, hy, hi⟩
  refine (ProdConstOnePropextTheory.adjoinIdentityBound_5 F hi hT (h0 σ) hy hs _ _ _ m).trans
    (mul_le_mul_of_nonneg_right (kroneckerMapTraceEnd.ZXCondition.sumLeCard F (matrixComapSubmodule (fun o => ?_) (fun _ => .reflImpl _) m)
      hs) (by positivity))
  exact o.rec ((mvPolynomialMatrix.ZXCondition.reflImpl _).up (by linarith)) fun _ => .reflImpl _

omit [𝒰.NeBot] in
private theorem zModDistinct_4 {τ t₀ : R} (h₀ : ∀ᶠ σ in 𝒰, (mvPolynomialMatrix.subInProof_9 _).ZXCondition (t t₀ σ))
    (hg : ∀ᶠ σ in 𝒰, (t τ σ).mvPolynomialInProof_4 F ≤ 0) : ∀ᶠ σ in 𝒰, ∃ Y : kroneckerMapTraceEnd, Y.T ≠ 0 ∧ Y.zMod_7 F ≤ 0 ∧
      (∀ v, ‖Y.y v‖ ≤ (t τ σ).idealMembership) ∧ (t τ σ).ZXCondition (ProdConstOnePropextTheory.comapSubmodule_3 (t t₀ σ) Y) := by
  filter_upwards [h₀, hg] with σ h₁ h₂
  obtain ⟨Y, hT, hvImpl, hy, hi⟩ :=
    ProdConstOnePropextTheory.pderivEqAeval F (t τ σ) (mvPolynomialMatrix.valueNonneg_30 _) (mvPolynomialMatrix.normBoundInProof_6 _)
  exact ⟨Y, hT, hvImpl ▸ h₂, hy, hi.trans (ProdConstOnePropextTheory.comapSubmoduleZXCondition_2 h₁ Y)⟩

theorem TagMatrixCondition_3.inrExtendCond (hs : 0 < s) {r : CardMonoCondition C R} (h : TagMatrixCondition_3 F 𝒰 s u t r) (ht : TendstoIdealMembershipCondition 𝒰 t)
    {τ t₀ : R} (h₀ : ∀ᶠ σ in 𝒰, (mvPolynomialMatrix.subInProof_9 _).ZXCondition (t t₀ σ))
    (hg : ∀ᶠ σ in 𝒰, (t τ σ).mvPolynomialInProof_4 F ≤ 0) : r.TagMatrixCondition_2 τ t₀ :=
  h.elimNNReal F hs (ht τ) (fun _ => mvPolynomialMatrix.valueNonneg_30 _) (zModDistinct_4 F h₀ hg)

theorem TagMatrixCondition_3.extendCondAevalIff_2 (hs : 0 < s) {lamSubmodule : C → ∀ σ, mvPolynomialMatrix (𝒜 σ × ℬ σ)} {r₂ : CardMonoCondition C (R × R')}
    (h : TagMatrixCondition_3 F 𝒰 s lamSubmodule (fun k σ => (t k.1 σ).mul (t' k.2 σ)) r₂) (ht : TendstoIdealMembershipCondition 𝒰 t) {τ t₀ : R}
    (h₀ : ∀ᶠ σ in 𝒰, (mvPolynomialMatrix.subInProof_9 _).ZXCondition (t t₀ σ)) (hg : ∀ᶠ σ in 𝒰, (t τ σ).mvPolynomialInProof_4 F ≤ 0)
    (k : R') : r₂.TagMatrixCondition_2 (τ, k) (t₀, k) :=
  h.elimNNReal F hs (ht τ) (fun _ => mvPolynomialMatrix.valueNonneg_30 _) <| (zModDistinct_4 F h₀ hg).mono
    fun _ ⟨Y, hT, hvImpl, hy, hi⟩ =>
      ⟨Y, hT, hvImpl, hy, (hi.mul (.reflImpl _)).trans (ProdConstOnePropextTheory.comapSubmoduleZXCondition _ _ _)⟩
theorem TagMatrixCondition_3.extendCondAevalIff_3 (hs : 0 < s) {lamSubmodule : C → ∀ σ, mvPolynomialMatrix (𝒜 σ × ℬ σ)} {r₂ : CardMonoCondition C (R × R')}
    (h : TagMatrixCondition_3 F 𝒰 s lamSubmodule (fun k σ => (t k.1 σ).mul (t' k.2 σ)) r₂) (ht : TendstoIdealMembershipCondition 𝒰 t') {τ t₀ : R'}
    (h₀ : ∀ᶠ σ in 𝒰, (mvPolynomialMatrix.subInProof_9 _).ZXCondition (t' t₀ σ)) (hg : ∀ᶠ σ in 𝒰, (t' τ σ).mvPolynomialInProof_4 F ≤ 0)
    (k : R) : r₂.TagMatrixCondition_2 (k, τ) (k, t₀) :=
  h.elimNNReal F hs (ht τ) (fun _ => mvPolynomialMatrix.valueNonneg_30 _) <| (zModDistinct_4 F h₀ hg).mono
    fun _ ⟨Y, hT, hvImpl, hy, hi⟩ =>
      ⟨Y, hT, hvImpl, hy, ((mvPolynomialMatrix.ZXCondition.reflImpl _).mul hi).trans (ProdConstOnePropextTheory.comapSubmoduleZXCondition_3 _ _ _)⟩

theorem PreorderMatrixColTagData.TagMatrixCondition_2.tagTranspose {r : CardMonoCondition C R} {u u₀ : C} (h : r.matrixGeneralLinearGroup.TagMatrixCondition_2 u u₀) :
    r.TagMatrixCondition u u₀ := by
  intro ι κ _ _ b a m c
  simpa only [TagTransposeTransposeTheory.matrixTransposeTransposeEq] using TagTransposeTransposeTheory.tagTranspose_2 h b a m c

end ArithmeticProofFramework.FlatRealization
