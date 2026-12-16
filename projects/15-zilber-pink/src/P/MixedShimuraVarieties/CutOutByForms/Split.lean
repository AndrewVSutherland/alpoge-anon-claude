import P.MixedShimuraVarieties.CutOutByForms.CutOutInWeight
import P.MixedShimuraVarieties.MixedShimuraData.CenterInvariant3
import P.MixedShimuraVarieties.CutOutByForms.Forms

set_option autoImplicit false
noncomputable section
namespace MixedShimuraBounds.IsSaturatedImpl
open Matrix Complex PureShimura PureShimura.L MixedShimura MixedShimura.S Set SiegelModularVarieties.F
open MixedShimura.SeparatingForms (isUnitIffEval oneIdentity_76 EncArrTopEncData ValuationAlgebraMapCondition subNeZeroCastInjective sMembership_4 addLePow_6 comapIdentityMembership singleIdentity_9)
open OptimalSubvarieties (eeImpl)
open SubdomainZilberPink.DiffContDiffOnDifferentiableOnData (closedIffMvPolynomial wSubsetX)

section
variable {A : Type} {X : Set A} {𝓕 𝓖 : Set (A → ℂ)} {submoduleAddSubmonoid subalgebraInProof_3 : Set A → Prop} {c : ℕ}
theorem zInclusion_4 (cl : ∀ W, ClosedImpl X 𝓖 W → ClosedImpl X 𝓕 W) {W} (w : Subvariety X 𝓕 W) :
    ∃ W', Subvariety X 𝓖 W' ∧ W ⊆ W' ∧ ∀ Z, ClosedImpl X 𝓖 Z → W ⊆ Z → W' ⊆ Z := by
  have k : ∀ Z, ClosedImpl X 𝓖 Z → W ⊆ Z → {x ∈ X | ∀ f ∈ {f ∈ 𝓖 | ∀ y ∈ W, f y = 0}, f x = 0} ⊆ Z := by
    rintro _ ⟨T, t, rfl⟩ s x m
    exact ⟨m.1, fun f u => m.2 f ⟨t u, fun y v => (s v).2 f u⟩⟩
  have s : W ⊆ {x ∈ X | ∀ f ∈ {f ∈ 𝓖 | ∀ y ∈ W, f y = 0}, f x = 0} := fun x m => ⟨wSubsetX w.1 m, fun f u => u.2 x m⟩
  exact ⟨_, ⟨⟨_, fun _ u => u.1, rfl⟩, w.2.1.mono s, fun Y Z y z u =>
    (w.2.2 Y Z (cl Y y) (cl Z z) (s.trans u)).imp (k Y y) (k Z z)⟩, s, k⟩
theorem closedSInf (cl : ∀ W, ClosedImpl X 𝓖 W → ClosedImpl X 𝓕 W) (constantCoeffEqAdd : ∀ W, Subvariety X 𝓖 W → Subvariety X 𝓕 W)
    (zilberPinkConjectureEqToL : ∀ W, Subvariety X 𝓖 W → dim X 𝓕 W = dim X 𝓖 W + c ∧ BddAbove (chains X 𝓕 W)) (top : subalgebraInProof_3 X)
    (s1 : ∀ S, subalgebraInProof_3 S → submoduleAddSubmonoid S ∧ Subvariety X 𝓖 S) (s2 : ∀ S W, submoduleAddSubmonoid S → Subvariety X 𝓖 W → W ⊆ S → subalgebraInProof_3 S) {V W} (v : ClosedImpl X 𝓖 V)
    (o : Optimal X 𝓖 subalgebraInProof_3 V W) : Optimal X 𝓕 submoduleAddSubmonoid V W := by
  have sd : ∀ Y Y', W ⊆ Y → Y ⊆ Y' → Y' ⊆ X → (∀ Z, ClosedImpl X 𝓖 Z → Y ⊆ Z → Y' ⊆ Z) →
      sInf {n | ∃ S, submoduleAddSubmonoid S ∧ Y ⊆ S ∧ dim X 𝓕 S = n} = sInf {n | ∃ S, subalgebraInProof_3 S ∧ Y' ⊆ S ∧ dim X 𝓖 S = n} + c := fun Y Y' a b x k => by
    obtain ⟨S, p, q, e⟩ := Nat.sInf_mem (s := {n | ∃ S, subalgebraInProof_3 S ∧ Y' ⊆ S ∧ dim X 𝓖 S = n}) ⟨_, X, top, x, rfl⟩
    obtain ⟨S', p', q', e'⟩ := Nat.sInf_mem (s := {n | ∃ S, submoduleAddSubmonoid S ∧ Y ⊆ S ∧ dim X 𝓕 S = n}) ⟨_, X, (s1 X top).1, b.trans x, rfl⟩
    have t := s2 S' W p' o.1 (a.trans q')
    refine le_antisymm (Nat.sInf_le ⟨S, (s1 S p).1, b.trans q, by rw [(zilberPinkConjectureEqToL S (s1 S p).2).1, e]⟩) ?_
    rw [← e', (zilberPinkConjectureEqToL S' (s1 S' t).2).1]
    refine Nat.add_le_add_right (Nat.sInf_le ?_) c
    exact ⟨S', t, k S' (s1 S' t).2.1 q', rfl⟩
  refine ⟨constantCoeffEqAdd W o.1, o.2.1, fun W' w l m => ?_⟩
  obtain ⟨W'', u1, primrecGtUnpair, wittVector⟩ := zInclusion_4 cl w
  have := o.2.2 W'' u1 (l.trans_subset primrecGtUnpair) (wittVector V v m)
  have d : dim X 𝓕 W' ≤ dim X 𝓕 W'' := csSup_le_csSup' (zilberPinkConjectureEqToL _ u1).2 (SubdomainZilberPink.DiffContDiffOnDifferentiableOnData.monotoneInclusion primrecGtUnpair)
  unfold SiegelModularVarieties.F.defect at this ⊢
  rw [sd W W subset_rfl subset_rfl (wSubsetX o.1.1) fun _ _ => id, sd W' W'' l.1 primrecGtUnpair (wSubsetX u1.1) wittVector, (zilberPinkConjectureEqToL W o.1).1]
  rw [(zilberPinkConjectureEqToL _ u1).1] at d
  omega
end

variable {n k δ : ℕ} {D : Datum n} {μ₀ μ s : MatrixMvPolynomialCondition n ℂ} {Γ : Subgroup (memPts n)} {W Y Z S : Set (MatrixMvPolynomialCondition n ℂ)} {F : MatrixMvPolynomialCondition n ℂ → ℂ}
  {σ : Finset (MatrixMvPolynomialCondition n ℚ)} {f : MatrixMvPolynomialCondition n ℚ → MixedShimura.FrameMatrix D μ₀ → ℂ} {B : MixedShimura.FrameMatrix D μ₀}
abbrev submoduleInProof_74 (D : Datum n) : Submodule ℂ (MatrixMvPolynomialCondition n ℂ) := OptimalSubvarieties.submoduleInProof_88 ℂ (D.u : Set (MatrixMvPolynomialCondition n ℚ))
def arithmeticActionIdentity_3 (D : Datum n) (μ₀ : MatrixMvPolynomialCondition n ℂ) (Z : Set (MatrixMvPolynomialCondition n ℂ)) : Set (MatrixMvPolynomialCondition n ℂ) := {μ ∈ MixedShimura.hermitianDomain D μ₀ | ∀ s ∈ submoduleInProof_74 D, isUnitIffEval D (-s) *ᵥ μ ∈ Z}
theorem zInclusion_3 : arithmeticActionIdentity_3 D μ₀ Z ⊆ Z := fun μ m => by simpa [oneIdentity_76] using m.2 0 (zero_mem _)
theorem wInclusion_8 (w : W ⊆ MixedShimura.hermitianDomain D μ₀) (h : mvPolynomialInProof_2.SubmoduleMemPtsCondition D W) (l : W ⊆ Z) : W ⊆ arithmeticActionIdentity_3 D μ₀ Z :=
  fun μ m => ⟨w m, fun _ u => l (h _ (neg_mem u) μ m)⟩
theorem zNotMem (m : μ ∈ MixedShimura.hermitianDomain D μ₀) (h : μ ∉ arithmeticActionIdentity_3 D μ₀ Z) : ∃ s ∈ submoduleInProof_74 D, isUnitIffEval D (-s) *ᵥ μ ∉ Z := by
  by_contra! h'; exact h ⟨m, h'⟩
theorem starIdentity_3 {χ} {f : MixedShimura.FrameMatrix D μ₀ → ℂ} (h : MixedShimura.IsForm D.numberFieldEqOne μ₀ Γ k χ f) : MixedShimura.IsForm D μ₀ Γ k χ f := ⟨h.1, h.2, h.3, h.4, h.5⟩
theorem aevalEqZero_22 (h : CutOutInWeight D μ₀ Γ δ Z) : CutOutInWeight D.numberFieldEqOne μ₀ Γ δ Z := h.imp fun _ t => ⟨fun _ y =>
  let ⟨k, l, σ, f, p, q⟩ := t.1 y
  ⟨k, l, σ, f, fun χ o => ⟨(p χ o).1, ⟨(p χ o).2.1.1, (p χ o).2.1.2, (p χ o).2.1.3, (p χ o).2.1.4, (p χ o).2.1.5⟩, fun _ _ x v => by
    rw [(Submodule.mem_bot _).1 v, dotProduct_zero, dotProduct_zero]⟩, q⟩, t.2⟩
theorem mvPolynomialIdentity_20 (h : μ ∈ MixedShimura.pts D) (u : s ∈ G D ℂ 2) : ad D.L ℂ s *ᵥ μ = s := by
  obtain ⟨J, v, t, h, hvImpl, ht, rfl⟩ := h
  have v1 : comapIdentity v ∈ G D ℂ 1 := comapIdentityMembership hvImpl
  have e : (1 + ad D.L ℝ v + (2 : ℝ)⁻¹ • ad D.L ℝ v ^ 2).map ofReal =
      1 + ad D.L ℂ (comapIdentity v) + (2 : ℂ)⁻¹ • (ad D.L ℂ (comapIdentity v) * ad D.L ℂ (comapIdentity v)) := by
    have a : ofRealHom.mapMatrix (ad D.L ℝ v) = ad D.L ℂ (comapIdentity v) := MixedShimura.S.algebraMapIdentity_2 ofRealHom v
    show ofRealHom.mapMatrix _ = _
    rw [map_add, map_add, map_one, mapMatrixIdentity_17, map_pow, a, pow_two]
  have z : ∀ x, ad D.L ℂ s *ᵥ ad D.L ℂ (comapIdentity v) *ᵥ x = 0 := fun x => by
    rw [arithmeticEqMvPolynomial, valueEqZero_108 u v1, valueEqZero, zero_mulVec, valueEqZero_94 v1 (addLePow_6 u x), add_zero]
  have j : ad D.L ℂ s *ᵥ comapIdentity J = 0 := by
    have : ∀ x ∈ G D ℝ 2, ad D.L ℂ (comapIdentity J) *ᵥ comapIdentity x = 0 := fun x m => by
      have := congrArg (fun y : MatrixMvPolynomialCondition n ℝ => ofRealHom ∘ y) (h.2.2.2 x m)
      simp only [mvPolynomialInProof_2.ringHomMapMulVecEq, mvPolynomialInProof_2.algebraMapIdentity_2] at this
      exact this.trans (funext fun _ => ofReal_zero)
    obtain ⟨p, p1, q, q1Impl, rfl⟩ := MixedShimura.SeparatingForms.comapIdentityIdentity_15 u
    rw [mulVecDotProductEq, mulVec_add, mulVec_smul, this p p1, this q q1Impl, smul_zero, add_zero, neg_zero]
  rw [e, show (fun i => -I * J i - D.w i / 2 : MatrixMvPolynomialCondition n ℂ) = (-I) • comapIdentity J - (2 : ℂ)⁻¹ • ofRealIdentity_3 ℂ D.w from funext fun i => by
    simp [comapIdentity, MixedShimura.ofRealIdentity_3, div_eq_inv_mul], ← mulVec_mulVec, add_mulVec, one_mulVec, mulVec_add, valueEqZero_90 u (addLePow_6 ht _), add_zero, add_mulVec,
    add_mulVec, one_mulVec, smul_mulVec, ← mulVec_mulVec, mulVec_add, mulVec_add, mulVec_smul, z, z, smul_zero, add_zero, add_zero,
    mulVec_sub, mulVec_smul, mulVec_smul, j, toPIdentitySubgroupEquivEq u]
  simp [smul_smul]
theorem isIntegralElemInProof_2 (aut : MixedShimura.SubfieldCountableCondition) (p : μ₀ ∈ MixedShimura.pts D) (h : MixedShimura.Special D μ₀ Γ S) : MixedShimura.Special D.numberFieldEqOne μ₀ Γ S :=
  (mvPolynomialInProof_2.inrBoundIff_2 (D := D.numberFieldEqOne) aut p).2 (((mvPolynomialInProof_2.inrBoundIff_2 aut p).1 h).imp fun _ u => ⟨⟨u.1.1, bot_le⟩, u.2⟩)
theorem mvPolynomialAut (aut : MixedShimura.SubfieldCountableCondition) (p : μ₀ ∈ MixedShimura.pts D) (a : MixedShimura.DimCondition D μ₀ Γ) (h : MixedShimura.Special D.numberFieldEqOne μ₀ Γ S) (w : mvPolynomialInProof_2.SubmoduleMemPtsCondition D W) (m : μ ∈ W)
    (d : μ ∈ MixedShimura.hermitianDomain D μ₀) (l : W ⊆ S) : MixedShimura.Special D μ₀ Γ S := by
  obtain ⟨U, u, t, rfl⟩ := (mvPolynomialInProof_2.inrBoundIff_2 (D := D.numberFieldEqOne) aut p).1 h
  refine (mvPolynomialInProof_2.inrBoundIff_2 aut p).2 ⟨U, ⟨u.1, fun x v => ?_⟩, t, rfl⟩
  have x1 : ofRealIdentity_3 ℂ x ∈ submoduleInProof_74 D := Submodule.subset_span ⟨x, v, rfl⟩
  choose γ g y y1Impl y2 using fun t : ℂ => l (w _ (Submodule.smul_mem _ t x1) μ m)
  have : Countable (memPts n) := Function.Injective.countable (β := Fin n → Fin n → ℤ) (Units.val_injective (α := FlipCondition n ℤ))
  have : Uncountable ℂ := ofReal_injective.uncountable
  obtain ⟨t, t', e, ne⟩ := Function.not_injective_iff.1 (not_injective_uncountable_countable γ)
  have e2 : (t - t') • ofRealIdentity_3 ℂ x = y t - y t' := by
    have k : ∀ t, mvPolynomialInProof_2.ac (γ t) (y t) = μ + t • ofRealIdentity_3 ℂ x := fun t => by
      rw [← y2, add_mulVec, one_mulVec, mvPolynomialIdentity_20 (connectedComponentIn_subset _ _ d) (sMembership_4 (Submodule.smul_mem _ t x1))]
    have f := mvPolynomialInProof_2.valuationSubringArithmeticAction.aevalEqU (a.1 _ (inv_mem (g t))) (sMembership_4 x1)
    rw [← mvPolynomialInProof_2.mulIdentityInvMulCancelEq (γ t) (y t), ← mvPolynomialInProof_2.mulIdentityInvMulCancelEq (γ t') (y t'), k, k, ← e, mvPolynomialInProof_2.ac, mvPolynomialInProof_2.ac, ← mulVec_sub, add_sub_add_left_eq_sub,
      ← sub_smul, mulVec_smul, f]
  have x2Impl : ofRealIdentity_3 ℂ x ∈ OptimalSubvarieties.submoduleInProof_88 ℂ (U : Set (MatrixMvPolynomialCondition n ℚ)) :=
    (Submodule.smul_mem_iff _ (sub_ne_zero.2 ne)).1 (e2 ▸ sub_mem (y1Impl t).2 (y1Impl t').2)
  obtain ⟨φ, hφ⟩ := (Algebra.linearMap ℚ ℂ).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 (algebraMap ℚ ℂ).injective)
  have := submoduleIff_3.1 x2Impl φ
  rwa [show φ ∘ ofRealIdentity_3 ℂ x = x from funext fun i => LinearMap.congr_fun hφ (x i)] at this

variable (c : EncArrTopEncData D μ₀)
include c
theorem shift (p : ∀ χ ∈ σ, MixedShimura.IsForm D μ₀ Γ k χ (f χ)) (q : ∀ μ B, MixedShimura.IsFrame D μ₀ μ B → (F μ = 0 ↔ ∑ χ ∈ σ, f χ B = 0))
    (y : MixedShimura.IsFrame D μ₀ μ B) (u : s ∈ submoduleInProof_74 D) : F (isUnitIffEval D (-s) *ᵥ μ) = 0 ↔ ∑ χ ∈ σ, eeImpl (ofRealIdentity_3 ℂ χ ⬝ᵥ s) * f χ B = 0 :=
  (q _ _ (c.negMemMulVecMulVec (sMembership_4 u) y)).trans (Eq.to_iff (congrArg (· = 0) (Finset.sum_congr rfl fun χ v => (p χ v).index s (sMembership_4 u) _ _ y)))
theorem split (p : ∀ χ ∈ σ, MixedShimura.IsForm D μ₀ Γ k χ (f χ)) (q : ∀ μ B, MixedShimura.IsFrame D μ₀ μ B → (F μ = 0 ↔ ∑ χ ∈ σ, f χ B = 0))
    (m : μ ∈ MixedShimura.hermitianDomain D μ₀) (u : s ∈ submoduleInProof_74 D) (ne : F (isUnitIffEval D (-s) *ᵥ μ) ≠ 0) : ∃ σ' ⊆ σ, (∀ χ ∈ σ', ∀ χ' ∈ σ', ValuationAlgebraMapCondition D χ χ') ∧
      ∃ Φ : MatrixMvPolynomialCondition n ℂ → ℂ, (∀ μ B, MixedShimura.IsFrame D μ₀ μ B → (Φ μ = 0 ↔ ∑ χ ∈ σ', f χ B = 0)) ∧ Φ μ ≠ 0 ∧
        ∀ μ' ∈ MixedShimura.hermitianDomain D μ₀, (∀ s ∈ submoduleInProof_74 D, F (isUnitIffEval D (-s) *ᵥ μ') = 0) → Φ μ' = 0 := by
  classical
  obtain ⟨ψ, hψ⟩ : ∃ ψ : MatrixMvPolynomialCondition n ℚ → Multiplicative (submoduleInProof_74 D) →* ℂ, ∀ χ s, ψ χ s = eeImpl (ofRealIdentity_3 ℂ χ ⬝ᵥ s.toAdd.1) :=
    ⟨fun χ => ⟨⟨fun s => eeImpl (ofRealIdentity_3 ℂ χ ⬝ᵥ s.toAdd.1), by simp [eeImpl]⟩, fun s t => by simp [singleIdentity_9]⟩, fun _ _ => rfl⟩
  have smImpl : ∀ (t : Multiplicative (submoduleInProof_74 D)) B, ∑ χ ∈ σ, eeImpl (ofRealIdentity_3 ℂ χ ⬝ᵥ t.toAdd.1) * f χ B =
      ∑ j ∈ σ.image ψ, (∑ χ ∈ σ with ψ χ = j, f χ B) * j t := fun t B => by
    rw [← Finset.sum_fiberwise_of_maps_to (fun χ o => Finset.mem_image_of_mem ψ o : ∀ χ ∈ σ, ψ χ ∈ σ.image ψ)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun χ v => by rw [← (Finset.mem_filter.1 v).2, hψ, mul_comm]
  obtain ⟨B, y⟩ := c.ex μ m
  obtain ⟨j, o, ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero ((smImpl (.ofAdd ⟨s, u⟩) B).symm.trans_ne (mt (shift c p q y u).2 ne))
  have elimMono : ∀ χ ∈ σ.filter (ψ · = j), ∀ χ' ∈ σ.filter (ψ · = j), ValuationAlgebraMapCondition D χ χ' := fun χ v χ' v' => subNeZeroCastInjective fun s u =>
    (hψ χ (.ofAdd ⟨s, u⟩)).symm.trans (by rw [(Finset.mem_filter.1 v).2.trans (Finset.mem_filter.1 v').2.symm, hψ]; rfl)
  obtain ⟨χ₁, oneMemPow, e1⟩ := Finset.mem_image.1 o
  obtain ⟨Φ, -, a2⟩ := c.formsImpl (Γ := Γ) (k := k) (χ := χ₁) (F := ∑ χ ∈ σ with ψ χ = j, f χ) (sum_mem fun χ v =>
    Submodule.subset_span ⟨χ, p χ (Finset.mem_filter.1 v).1, elimMono χ v χ₁ (Finset.mem_filter.2 ⟨oneMemPow, e1⟩)⟩)
  simp only [Finset.sum_apply] at a2
  refine ⟨_, Finset.filter_subset _ _, elimMono, Φ, a2, mt (a2 μ B y).1 (left_ne_zero_of_mul ne), fun μ' m' z => ?_⟩
  obtain ⟨B', y'⟩ := c.ex μ' m'
  refine (a2 μ' B' y').2 (linearIndependent_iff'.1 (linearIndependent_monoidHom _ ℂ) _ (fun j => ∑ χ ∈ σ with ψ χ = j, f χ B')
    (funext fun t => ?_) _ o)
  rw [Finset.sum_apply]
  exact (smImpl t B').symm.trans ((shift c p q y' t.toAdd.2).1 (z _ t.toAdd.2))
theorem closedForms_2 (h : ClosedImpl (MixedShimura.hermitianDomain D μ₀) (MixedShimura.forms D.numberFieldEqOne μ₀ Γ) Z) : ClosedImpl (MixedShimura.hermitianDomain D μ₀) (MixedShimura.forms D μ₀ Γ) (arithmeticActionIdentity_3 D μ₀ Z) :=
  closedIffMvPolynomial.2 ⟨fun _ m => m.1, fun μ m z => by
    obtain ⟨s, u, t⟩ := zNotMem m z
    obtain ⟨F, ⟨k, σ, f, p, q⟩, b2Impl, b3Impl⟩ := (closedIffMvPolynomial.1 h).2 _ (c.complexInProof_5 μ m _ (neg_mem (sMembership_4 u))) t
    obtain ⟨σ', l, elimMono, Φ, a1, a2, a3⟩ := split (D := D) c (f := f) (fun χ v => starIdentity_3 (p χ v).1) q m u b2Impl
    exact ⟨Φ, ⟨k, σ', f, fun χ v => ⟨starIdentity_3 (p χ (l v)).1, elimMono χ v⟩, a1⟩, a2, fun μ' m' => a3 μ' m'.1 fun s u => b3Impl _ (m'.2 s u)⟩⟩
theorem cutOutInWeight_4 (h : CutOutInWeight D.numberFieldEqOne μ₀ Γ δ Z) : CutOutInWeight D μ₀ Γ δ (arithmeticActionIdentity_3 D μ₀ Z) :=
  (closedIffMvPolynomial (X := MixedShimura.hermitianDomain D μ₀) (𝓕 := formsLe D μ₀ Γ δ)).2 ⟨fun _ m => m.1, fun μ m z => by
    obtain ⟨s, u, t⟩ := zNotMem m z
    obtain ⟨F, ⟨k, kl, σ, f, p, q⟩, b2Impl, b3Impl⟩ := ((closedIffMvPolynomial (X := MixedShimura.hermitianDomain D μ₀) (𝓕 := formsLe D.numberFieldEqOne μ₀ Γ δ)).1 h).2 _
      (c.complexInProof_5 μ m _ (neg_mem (sMembership_4 u))) t
    obtain ⟨σ', l, elimMono, Φ, a1, a2, a3⟩ := split (D := D) c (f := f) (fun χ v => starIdentity_3 (p χ v).2.1) q m u b2Impl
    exact ⟨Φ, ⟨k, kl, σ', f, fun χ v => ⟨(p χ (l v)).1, starIdentity_3 (p χ (l v)).2.1, elimMono χ v⟩, a1⟩, a2,
      fun μ' m' => a3 μ' m'.1 fun s u => b3Impl _ (m'.2 s u)⟩⟩
theorem unionMembership (y : ClosedImpl (MixedShimura.hermitianDomain D μ₀) (MixedShimura.forms D.numberFieldEqOne μ₀ Γ) Y) (z : ClosedImpl (MixedShimura.hermitianDomain D μ₀) (MixedShimura.forms D.numberFieldEqOne μ₀ Γ) Z)
    (m : μ ∈ arithmeticActionIdentity_3 D μ₀ (Y ∪ Z)) : μ ∈ arithmeticActionIdentity_3 D μ₀ Y ∪ arithmeticActionIdentity_3 D μ₀ Z := by
  by_contra h
  obtain ⟨s, u, t⟩ := zNotMem m.1 (mt Or.inl h)
  obtain ⟨s', u', t'⟩ := zNotMem m.1 (mt Or.inr h)
  obtain ⟨B, b⟩ := c.ex μ m.1
  have L : ∀ t : ℂ, s + t • (s' - s) ∈ submoduleInProof_74 D := fun t => add_mem u (Submodule.smul_mem _ t (sub_mem u' u))
  have k : ∀ {Y}, ClosedImpl (MixedShimura.hermitianDomain D μ₀) (MixedShimura.forms D.numberFieldEqOne μ₀ Γ) Y → ∀ t₀ : ℂ, isUnitIffEval D (-(s + t₀ • (s' - s))) *ᵥ μ ∉ Y → ∃ φ : ℂ → ℂ,
      AnalyticOnNhd ℂ φ univ ∧ φ t₀ ≠ 0 ∧ ∀ t, isUnitIffEval D (-(s + t • (s' - s))) *ᵥ μ ∈ Y → φ t = 0 := fun y t₀ n => by
    obtain ⟨F, ⟨k, σ, f, p, q⟩, b2Impl, b3Impl⟩ := (closedIffMvPolynomial.1 y).2 _ (c.complexInProof_5 μ m.1 _ (neg_mem (sMembership_4 (L t₀)))) n
    have sh := fun t => shift (D := D) c (f := f) (fun χ v => starIdentity_3 (p χ v).1) q b (L t)
    refine ⟨fun t => ∑ χ ∈ σ, eeImpl (ofRealIdentity_3 ℂ χ ⬝ᵥ (s + t • (s' - s))) * f χ B, fun t _ => Differentiable.analyticAt ?_ t,
      mt (sh t₀).2 b2Impl, fun t v => (sh t).1 (b3Impl _ v)⟩
    simp only [eeImpl, dotProduct_add, dotProduct_smul, smul_eq_mul]
    fun_prop
  obtain ⟨φ, a1, a2, a3⟩ := k y 0 (by rwa [zero_smul, add_zero])
  obtain ⟨φ', b1Impl, b2Impl, b3Impl⟩ := k z 1 (by rwa [one_smul, add_sub_cancel])
  rcases a1.eq_zero_or_eq_zero_of_mul_eq_zero b1Impl (fun t _ => mul_eq_zero.2 ((m.2 _ (L t)).imp (a3 t) (b3Impl t))) isPreconnected_univ
    with o | o
  exacts [a2 (o 0 trivial), b2Impl (o 1 trivial)]
theorem valuationLeCard (a : MixedShimura.DimCondition D μ₀ Γ) (w : Subvariety (MixedShimura.hermitianDomain D μ₀) (MixedShimura.forms D μ₀ Γ) W) :
    Subvariety (MixedShimura.hermitianDomain D μ₀) (MixedShimura.forms D.numberFieldEqOne μ₀ Γ) W :=
  have h := (c.isIntegralInProof_9 a W).1 w.1
  ⟨h.1, w.2.1, fun _ _ y z l => (w.2.2 _ _ (closedForms_2 c y) (closedForms_2 c z) fun _ m =>
    unionMembership c y z (wInclusion_8 (wSubsetX w.1) (mvPolynomialInProof_2.oneMemMatrix h.2) l m)).imp (·.trans zInclusion_3) (·.trans zInclusion_3)⟩

end MixedShimuraBounds.IsSaturatedImpl
