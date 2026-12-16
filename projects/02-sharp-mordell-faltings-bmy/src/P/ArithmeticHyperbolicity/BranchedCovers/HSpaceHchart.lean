import P.ArithmeticHyperbolicity.BranchedCovers.Algebraic

noncomputable section

open Set Topology

namespace Arithmetic.MilnorWood.CoversAndRothBounds

open Hyperbolic (Space)

variable {k K : Type} [Field k] [Field K] [Algebra k K] [Algebra k ℂ]

private theorem unfoldEqInProof_43 {A : Subalgebra k K} (φ : MvPolynomialAevalCondition A) (a : A) :
    φ.val (a : K) = (show A →ₐ[k] ℂ from φ) a := by
  unfold MvPolynomialAevalCondition.val
  simp [a.2]

private theorem mvPolynomialIdentity_507 {A : Subalgebra k K} {σ : Type} (x : σ → K) (hx : ∀ s, x s ∈ A)
    (φ : MvPolynomialAevalCondition A) (P : MvPolynomial σ k) :
    MvPolynomial.aeval (MvPolynomialAevalCondition.inlIdentity x φ) P = φ.val (MvPolynomial.aeval x P) := by
  let xA : σ → A := fun s => ⟨x s, hx s⟩
  have h : MvPolynomial.aeval x P = ((MvPolynomial.aeval xA P : A) : K) := by
    rw [← A.val_apply, MvPolynomial.comp_aeval_apply]
    rfl
  rw [h, unfoldEqInProof_43, MvPolynomial.comp_aeval_apply]
  exact congrArg (fun v => MvPolynomial.aeval v P) (funext fun s => unfoldEqInProof_43 φ (xA s))

private theorem mvPolynomialGt_49 {σ : Type} [Fintype σ] [DecidableEq σ]
    (P : MvPolynomial σ k) (w : σ → ℂ) :
    HasStrictFDerivAt (fun u : σ → ℂ => MvPolynomial.aeval u P)
      (∑ s, MvPolynomial.aeval w (MvPolynomial.pderiv s P) • ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : σ => ℂ) s) w := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    simpa using hasStrictFDerivAt_const (algebraMap k ℂ a) w
  | add p q hp hq =>
    simp only [map_add, add_smul, Finset.sum_add_distrib]
    exact hp.add hq
  | mul_X p i hp =>
    have h := hp.mul (hasStrictFDerivAt_apply i w)
    convert h using 1
    · funext u
      simp
    · ext v
      simp [Derivation.leibniz, Pi.single_apply, mul_add, Finset.sum_add_distrib, Finset.mul_sum,
        apply_ite (MvPolynomial.aeval w), mul_left_comm, mul_comm]

private theorem isLocalHomeomorphInlIdentity {A : Subalgebra k K} {n M : ℕ} (z : Fin n → K)
    (x : Fin M → K) (hA : ∀ s, Sum.elim z x s ∈ A) (f : Fin M → MvPolynomial (Fin n ⊕ Fin M) k)
    (g : MvPolynomial (Fin n ⊕ Fin M) k)
    (hf : ∀ i, MvPolynomial.aeval (Sum.elim z x) (f i) = 0 ∧ ∀ j,
      MvPolynomial.aeval (Sum.elim z x) (MvPolynomial.pderiv (Sum.inr j) (f i)) = if i = j then 1 else 0)
    (hg : MvPolynomial.aeval (Sum.elim z x) g = 1)
    (hrel : ∀ h, MvPolynomial.aeval (Sum.elim z x) h = 0 → g * h ∈ Ideal.span (range f))
    (hembImpl : IsEmbedding (MvPolynomialAevalCondition.inlIdentity (Sum.elim z x) : MvPolynomialAevalCondition A → Fin n ⊕ Fin M → ℂ))
    (hrange : range (MvPolynomialAevalCondition.inlIdentity (Sum.elim z x) : MvPolynomialAevalCondition A → Fin n ⊕ Fin M → ℂ) =
      {v | ∀ h : MvPolynomial (Fin n ⊕ Fin M) k, MvPolynomial.aeval (Sum.elim z x) h = 0 →
        MvPolynomial.aeval v h = 0}) :
    IsLocalHomeomorph (MvPolynomialAevalCondition.inlIdentity z : MvPolynomialAevalCondition A → Space n) := by
  classical
  let e : MvPolynomialAevalCondition A → Fin n ⊕ Fin M → ℂ := MvPolynomialAevalCondition.inlIdentity (Sum.elim z x)
  have hvalImpl : ∀ (φ : MvPolynomialAevalCondition A) (P : MvPolynomial (Fin n ⊕ Fin M) k),
      MvPolynomial.aeval (e φ) P = φ.val (MvPolynomial.aeval (Sum.elim z x) P) :=
    fun φ P => mvPolynomialIdentity_507 _ hA φ P
  have hzeroImpl : ∀ φ : MvPolynomialAevalCondition A, φ.val 0 = 0 := fun φ =>
    (unfoldEqInProof_43 φ 0).trans (map_zero (show A →ₐ[k] ℂ from φ))
  have honeImpl : ∀ φ : MvPolynomialAevalCondition A, φ.val 1 = 1 := fun φ =>
    (unfoldEqInProof_43 φ 1).trans (map_one (show A →ₐ[k] ℂ from φ))
  have hmem : ∀ w : Fin n ⊕ Fin M → ℂ, (∀ j, MvPolynomial.aeval w (f j) = 0) →
      MvPolynomial.aeval w g ≠ 0 → w ∈ range e := by
    intro w hw hEvalEqZero
    rw [hrange]
    intro h hh
    have hkerImpl : Ideal.span (range f) ≤ RingHom.ker (MvPolynomial.aeval w : _ →ₐ[k] ℂ) := by
      rw [Ideal.span_le]
      rintro _ ⟨j, rfl⟩
      exact hw j
    have h0 := hkerImpl (hrel h hh)
    rw [RingHom.mem_ker, map_mul] at h0
    exact (mul_eq_zero.mp h0).resolve_left hEvalEqZero
  let F : (Fin n ⊕ Fin M → ℂ) → Fin n ⊕ Fin M → ℂ := fun u s =>
    Sum.elim (fun i => u (Sum.inl i)) (fun j => MvPolynomial.aeval u (f j)) s
  let ι : Space n → Fin n ⊕ Fin M → ℂ := fun ζ => Sum.elim ζ fun _ => 0
  have hι : Continuous ι := continuous_pi fun s => by
    rcases s with i | j
    · exact continuous_apply i
    · exact continuous_const
  have hSubIdentity_3 : ∀ φ : MvPolynomialAevalCondition A, F (e φ) = ι (MvPolynomialAevalCondition.inlIdentity z φ) := fun φ => by
    funext s
    rcases s with i | j
    · rfl
    · change MvPolynomial.aeval (e φ) (f j) = 0
      rw [hvalImpl, (hf j).1, hzeroImpl]
  have hgcImpl : Continuous fun u : Fin n ⊕ Fin M → ℂ => MvPolynomial.aeval u g :=
    continuous_iff_continuousAt.2 fun u => (mvPolynomialGt_49 g u).continuousAt
  refine IsLocalHomeomorph.mk _ fun p => ?_
  have : Nonempty (MvPolynomialAevalCondition A) := ⟨p⟩
  let L : Fin n ⊕ Fin M → (Fin n ⊕ Fin M → ℂ) →L[ℂ] ℂ := Sum.elim
    (fun i => ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n ⊕ Fin M => ℂ) (Sum.inl i))
    (fun j => ∑ s, MvPolynomial.aeval (e p) (MvPolynomial.pderiv s (f j)) •
      ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n ⊕ Fin M => ℂ) s)
  have hL : HasStrictFDerivAt F (ContinuousLinearMap.pi L) (e p) := by
    refine hasStrictFDerivAt_pi.2 fun s => ?_
    rcases s with i | j
    · exact hasStrictFDerivAt_apply (Sum.inl i) (e p)
    · exact mvPolynomialGt_49 (f j) (e p)
  have argumentInProof_46 : ∀ j l, MvPolynomial.aeval (e p) (MvPolynomial.pderiv (Sum.inr l) (f j)) =
      if j = l then 1 else 0 := by
    intro j l
    rw [hvalImpl, (hf j).2 l]
    split_ifs
    · exact honeImpl p
    · exact hzeroImpl p
  have hinj : Function.Injective (ContinuousLinearMap.pi L) := by
    rw [injective_iff_map_eq_zero]
    intro h hh
    have hl : ∀ i, h (Sum.inl i) = 0 := fun i => congrFun hh (Sum.inl i)
    funext s
    rcases s with i | j
    · exact hl i
    · have hj := congrFun hh (Sum.inr j)
      simpa [L, Fintype.sum_sum_type, hl, argumentInProof_46] using hj
  let Le := (LinearEquiv.ofInjectiveEndo (ContinuousLinearMap.pi L :
    (Fin n ⊕ Fin M → ℂ) →ₗ[ℂ] Fin n ⊕ Fin M → ℂ) hinj).toContinuousLinearEquiv
  have hLe : (Le : (Fin n ⊕ Fin M → ℂ) →L[ℂ] Fin n ⊕ Fin M → ℂ) = ContinuousLinearMap.pi L := by
    ext1 u
    rfl
  have hF : HasStrictFDerivAt F (Le : (Fin n ⊕ Fin M → ℂ) →L[ℂ] Fin n ⊕ Fin M → ℂ) (e p) :=
    hLe ▸ hL
  let Φ := hF.toOpenPartialHomeomorph F
  have hΦ : ∀ w, Φ w = F w := fun w => congrFun hF.toOpenPartialHomeomorph_coe w
  let S : Set (Fin n ⊕ Fin M → ℂ) := Φ.source ∩ {w | MvPolynomial.aeval w g ≠ 0}
  have hS : IsOpen S := Φ.open_source.inter (isOpen_ne_fun hgcImpl continuous_const)
  let W : Set (Space n) := ι ⁻¹' (Φ '' S)
  have hW : IsOpen W := (Φ.isOpen_image_of_subset_source hS inter_subset_left).preimage hι
  have hW' : ∀ ζ ∈ W, Φ.symm (ι ζ) ∈ S ∧ e (Function.invFun e (Φ.symm (ι ζ))) = Φ.symm (ι ζ) ∧
      F (Φ.symm (ι ζ)) = ι ζ := by
    rintro ζ ⟨w, hwS, hInfinitePlaceIdentity_3⟩
    have hContinuousIdentity : F w = ι ζ := by rw [← hΦ]; exact hInfinitePlaceIdentity_3
    rw [← hInfinitePlaceIdentity_3, Φ.left_inv hwS.1]
    exact ⟨hwS, Function.invFun_eq (hmem w (fun j => congrFun hContinuousIdentity (Sum.inr j)) hwS.2), (hΦ w).symm⟩
  let E : OpenPartialHomeomorph (MvPolynomialAevalCondition A) (Space n) :=
    { toFun := MvPolynomialAevalCondition.inlIdentity z
      invFun := fun ζ => Function.invFun e (Φ.symm (ι ζ))
      source := e ⁻¹' S
      target := W
      map_source' := fun φ hφ => ⟨e φ, hφ, by rw [hΦ, hSubIdentity_3]⟩
      map_target' := fun ζ hζ => by
        change e _ ∈ S
        rw [(hW' ζ hζ).2.1]
        exact (hW' ζ hζ).1
      left_inv' := fun φ hφ => by
        rw [← hSubIdentity_3, ← hΦ, Φ.left_inv hφ.1]
        exact Function.leftInverse_invFun hembImpl.injective φ
      right_inv' := fun ζ hζ => by
        obtain ⟨-, h1, h2⟩ := hW' ζ hζ
        funext i
        change e (Function.invFun e (Φ.symm (ι ζ))) (Sum.inl i) = ζ i
        rw [h1]
        exact congrFun h2 (Sum.inl i)
      open_source := hS.preimage hembImpl.continuous
      open_target := hW
      continuousOn_toFun :=
        (continuous_pi fun i => (continuous_apply (Sum.inl i)).comp hembImpl.continuous).continuousOn
      continuousOn_invFun := by
        rw [hembImpl.isInducing.continuousOn_iff]
        refine ContinuousOn.congr (Φ.continuousOn_symm.comp hι.continuousOn ?_) fun ζ hζ =>
          (hW' ζ hζ).2.1
        rintro ζ ⟨w, hw, hInfinitePlaceIdentity_3⟩
        rw [← hInfinitePlaceIdentity_3]
        exact Φ.map_source hw.1 }
  refine ⟨E, ⟨hF.mem_toOpenPartialHomeomorph_source, ?_⟩, fun _ _ => rfl⟩
  change MvPolynomial.aeval (e p) g ≠ 0
  rw [hvalImpl, hg, honeImpl]
  exact one_ne_zero

theorem hSpaceHchart : ContainsSpecialLinearMatrixCondition_7 := by
  intro hSpaceHchart_2 hSpace k K _ _ _ _ n d y A _ z a hfg hchart htbImpl
  have : CharZero k := (algebraMap k ℂ).charZero
  obtain ⟨t, ht⟩ := hfg
  let x : Fin t.card → K := fun j => (t.equivFin.symm j : K)
  have hrx : range x = (t : Set K) := by
    ext w
    constructor
    · rintro ⟨j, rfl⟩
      exact (t.equivFin.symm j).2
    · intro hw
      exact ⟨t.equivFin ⟨w, hw⟩, by simp [x]⟩
  have hzAImpl : ∀ i, z i ∈ A := fun i => (hchart.2.mem i).1
  have hxA : ∀ j, x j ∈ A := fun j => ht ▸ Algebra.subset_adjoin (t.equivFin.symm j).2
  have hadj : Algebra.adjoin k (range (Sum.elim z x)) = A := by
    rw [Set.Sum.elim_range, hrx]
    apply le_antisymm
    · rw [Algebra.adjoin_le_iff]
      rintro _ (⟨i, rfl⟩ | hw)
      · exact hzAImpl i
      · exact ht ▸ Algebra.subset_adjoin hw
    · rw [← ht]
      exact Algebra.adjoin_mono subset_union_right
  obtain ⟨f, g, hf, hg, hrel⟩ :=
    hSpaceHchart_2 k K n t.card A z x hadj hchart.1 htbImpl fun j => hchart.2.span (x j) (hxA j)
  obtain ⟨hembImpl, hrange⟩ := hSpace k K (Fin n ⊕ Fin t.card) A (Sum.elim z x) hadj
  exact isLocalHomeomorphInlIdentity z x (fun s => s.rec hzAImpl hxA) f g hf hg hrel
    hembImpl.isEmbedding hrange

end Arithmetic.MilnorWood.CoversAndRothBounds
